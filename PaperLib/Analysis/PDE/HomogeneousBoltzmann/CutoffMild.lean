/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffOp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Cutoff Mild Representation

$C^1([0, \infty); L^1(\mathbb{R}^3))$ Bochner mild representation, time-shift invariance, and $L^1$
difference bounds for cutoff hard-potential weak solutions under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoff_mild_representation`: lifts every cutoff weak
  solution $f \in C([0, \infty); L^1_2)$ to a $C^1([0, \infty); L^1(\mathbb{R}^3))$ trajectory with
  derivative $Q_{\gamma, b}(f(t), f(t))$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.isWeakHomogBoltzmannSol_shift`: time-shift invariance
  $\tau \mapsto f(t_0 + \tau)$ for every $t_0 \ge 0$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.integral_abs_sub_le_cutoff`: sharp $L^1$ difference
  bound in terms of $\int_0^s \|f + g\|_{L^1_2} \|f - g\|_{L^1_2}\,d\tau$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. $L^1$ mild representation, time-shift invariance, and $L^1$ difference bound -/

private lemma l1_norm_eq_integral_abs (x : Lp ℝ 1 (volume : Measure VelSpace3)) :
    ‖x‖ = ∫ v, |(x : VelSpace3 → ℝ) v| := by
  have hx : Integrable (x : VelSpace3 → ℝ) volume := L1.integrable_coeFn x
  rw [L1.norm_def, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ abs_nonneg _) hx.abs.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun v ↦ by simp [Real.eNorm_eq_ofReal_abs]

private def l1PairingCLM {φ : VelSpace3 → ℝ} (hφm : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM : ∀ v, |φ v| ≤ M) :
    Lp ℝ 1 (volume : Measure VelSpace3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ v, φ v * (x : VelSpace3 → ℝ) v
      map_add' := fun x y ↦ by
        have hx : Integrable (fun v ↦ φ v * (x : VelSpace3 → ℝ) v) :=
          (L1.integrable_coeFn x).bdd_mul hφm
            (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
        have hy : Integrable (fun v ↦ φ v * (y : VelSpace3 → ℝ) v) :=
          (L1.integrable_coeFn y).bdd_mul hφm
            (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
        have hxy : (fun v ↦ φ v * ((x + y : Lp ℝ 1 volume) : VelSpace3 → ℝ) v) =ᵐ[volume]
            fun v ↦ φ v * (x : VelSpace3 → ℝ) v + φ v * (y : VelSpace3 → ℝ) v := by
          filter_upwards [Lp.coeFn_add x y] with v hv
          rw [hv, Pi.add_apply, mul_add]
        rw [integral_congr_ae hxy, integral_add hx hy]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hcx : (fun v ↦ φ v * ((c • x : Lp ℝ 1 volume) : VelSpace3 → ℝ) v) =ᵐ[volume]
            fun v ↦ c * (φ v * (x : VelSpace3 → ℝ) v) := by
          filter_upwards [Lp.coeFn_smul c x] with v hv
          rw [hv, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcx, integral_const_mul] }
    M fun x ↦ by
      rw [Real.norm_eq_abs, l1_norm_eq_integral_abs]
      have hx_int : Integrable (fun v ↦ φ v * (x : VelSpace3 → ℝ) v) :=
        (L1.integrable_coeFn x).bdd_mul hφm
          (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM v)
      have habs : |∫ v, φ v * (x : VelSpace3 → ℝ) v| ≤
          ∫ v, |φ v * (x : VelSpace3 → ℝ) v| :=
        abs_integral_le_integral_abs (f := fun v ↦ φ v * (x : VelSpace3 → ℝ) v)
      calc
        |∫ v, φ v * (x : VelSpace3 → ℝ) v|
          ≤ ∫ v, |φ v * (x : VelSpace3 → ℝ) v| := habs
        _ ≤ ∫ v, M * |(x : VelSpace3 → ℝ) v| := by
            refine integral_mono_ae hx_int.abs
              ((L1.integrable_coeFn x).abs.const_mul M)
              (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hM v) (abs_nonneg _)
        _ = M * ∫ v, |(x : VelSpace3 → ℝ) v| := integral_const_mul _ _

private lemma l1PairingCLM_apply {φ : VelSpace3 → ℝ} (hφm : AEStronglyMeasurable φ volume)
    {M : ℝ} (hM : ∀ v, |φ v| ≤ M) (x : Lp ℝ 1 (volume : Measure VelSpace3)) :
    l1PairingCLM hφm hM x = ∫ v, φ v * (x : VelSpace3 → ℝ) v := rfl

private lemma memWeightedVelL1_sub {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v - w v) := by
  rw [memWeightedVelL1_iff]
  refine (((memWeightedVelL1_iff p u).mp hu).sub ((memWeightedVelL1_iff p w).mp hw)).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma memWeightedVelL1_add {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v + w v) := by
  rw [memWeightedVelL1_iff]
  refine (((memWeightedVelL1_iff p u).mp hu).add ((memWeightedVelL1_iff p w).mp hw)).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)

private lemma lipschitz_time_of_isBoundedC1TimeVel {ψ : ℝ → VelSpace3 → ℝ}
    (hψ_diff : ∀ v, DifferentiableOn ℝ (fun t ↦ ψ t v) (Ici 0))
    {D : ℝ} (hD : ∀ t ≥ (0 : ℝ), ∀ v, |deriv (fun τ ↦ ψ τ v) t| ≤ D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : VelSpace3) :
    |ψ b v - ψ a v| ≤ D * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun s ↦ ψ s v) (Icc a b) :=
      (hψ_diff v).continuousOn.mono fun x hx ↦ ha.trans hx.1
    have hder : ∀ x ∈ Ioo a b, HasDerivAt (fun s ↦ ψ s v) (deriv (fun s ↦ ψ s v) x) x := by
      intro x hx
      have hmem : Ici (0 : ℝ) ∈ 𝓝 x :=
        Filter.mem_of_superset (Ioi_mem_nhds (ha.trans_lt hx.1)) Ioi_subset_Ici_self
      exact ((hψ_diff v x (ha.trans hx.1.le)).differentiableAt hmem).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ψ s v)
      (fun s ↦ deriv (fun s ↦ ψ s v) s) hlt hcont hder
    have hsub : ψ b v - ψ a v = deriv (fun s ↦ ψ s v) c * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith
    rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hD c (ha.trans hc.1.le) v) (sub_nonneg.mpr hab)

/-- **$L^1$ mild representation and $C^1([0, \infty); L^1(\mathbb{R}^3))$ regularity**: every weak
solution $f \in C([0, \infty); L^1_2(\mathbb{R}^3))$ with cutoff hard-potential kernel $(\gamma, b)$
lifts to $F, G \colon \mathbb{R} \to L^1(\mathbb{R}^3)$ with $F(t) =_{\mathrm{a.e.}} f(t)$,
$G(t) =_{\mathrm{a.e.}} Q_{\gamma, b}(f(t), f(t))$, $G$ continuous on $[0, \infty)$,
$F(t) - F(s) = \int_s^t G(\tau)\,d\tau$ for all $0 \le s \le t$, and
$F'(t) = G(t)$ in $L^1(\mathbb{R}^3)$ on $[0, \infty)$. -/
theorem cutoff_mild_representation {γ : ℝ} {b : ℝ → ℝ} (hb : IsCutoffHardPotentialKernel γ b)
    {f₀ : VelSpace3 → ℝ} (hf₀ : MemWeightedVelL1 2 f₀) {f : ℝ → VelSpace3 → ℝ}
    (hf_cont : IsContWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f) :
    ∃ F G : ℝ → Lp ℝ 1 (volume : Measure VelSpace3),
      (∀ t ≥ (0 : ℝ), (F t : VelSpace3 → ℝ) =ᵐ[volume] f t) ∧
      (∀ t ≥ (0 : ℝ), (G t : VelSpace3 → ℝ) =ᵐ[volume] cutoffCollisionOp γ b (f t) (f t)) ∧
      ContinuousOn G (Ici 0) ∧
      (∀ s t, 0 ≤ s → s ≤ t → F t - F s = ∫ τ in s..t, G τ) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt F (G t) (Ici 0) t) := by
  let _ := hf₀
  let F : ℝ → Lp ℝ 1 (volume : Measure VelSpace3) := fun t ↦
    if ht : 0 ≤ t then ((hf_cont.1 t ht).integrable zero_le_two).toL1 (f t) else 0
  let G : ℝ → Lp ℝ 1 (volume : Measure VelSpace3) := fun t ↦
    if ht : 0 ≤ t then
      (integrable_cutoffCollisionOp hb (hf_cont.1 t ht) (hf_cont.1 t ht)).toL1
        (cutoffCollisionOp γ b (f t) (f t))
    else 0
  have hF_ae : ∀ t ≥ (0 : ℝ), (F t : VelSpace3 → ℝ) =ᵐ[volume] f t := fun t ht ↦ by
    simp only [F, ht, ↓reduceDIte]; exact Integrable.coeFn_toL1 _
  have hG_ae : ∀ t ≥ (0 : ℝ),
      (G t : VelSpace3 → ℝ) =ᵐ[volume] cutoffCollisionOp γ b (f t) (f t) := fun t ht ↦ by
    simp only [G, ht, ↓reduceDIte]; exact Integrable.coeFn_toL1 _
  have hG_cont : ContinuousOn G (Ici 0) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hnorm_t₀ : 0 ≤ weightedVelL1Norm 2 (f t₀) := weightedVelL1Norm_nonneg 2 (f t₀)
    have hC := cutoffSphMass_nonneg hb
    set M : ℝ := 2 * cutoffSphMass b * (2 * weightedVelL1Norm 2 (f t₀) + 1) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_cont.2 t₀ ht₀)
      (min 1 (ε / M)) (lt_min zero_lt_one (div_pos hε hM_pos))
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have hd := hδ ht hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at hd
    have hsub_le_one : weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < 1 :=
      hd.trans_le (min_le_left _ _)
    have hsub_le_eps : weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < ε / M :=
      hd.trans_le (min_le_right _ _)
    have hsub_m := memWeightedVelL1_sub (hf_cont.1 t ht) (hf_cont.1 t₀ ht₀)
    have hft_le : weightedVelL1Norm 2 (f t) ≤ weightedVelL1Norm 2 (f t₀) + 1 := by
      have h1 : ∀ v, |f t v| * velPolyWeight 2 v ≤
          |f t v - f t₀ v| * velPolyWeight 2 v + |f t₀ v| * velPolyWeight 2 v := fun v ↦ by
        have htr : |f t v| ≤ |f t v - f t₀ v| + |f t₀ v| := by
          simpa [sub_add_cancel] using abs_add_le (f t v - f t₀ v) (f t₀ v)
        nlinarith [velPolyWeight_pos 2 v]
      have hint_le := integral_mono_ae (hf_cont.1 t ht).integrable_abs
        (hsub_m.integrable_abs.add (hf_cont.1 t₀ ht₀).integrable_abs)
        (Filter.Eventually.of_forall h1)
      dsimp only [Pi.add_apply] at hint_le
      rw [← weightedVelL1Norm_def,
        integral_add hsub_m.integrable_abs (hf_cont.1 t₀ ht₀).integrable_abs,
        ← weightedVelL1Norm_def, ← weightedVelL1Norm_def] at hint_le
      linarith
    have hG_dist : dist (G t) (G t₀) =
        ∫ v, |cutoffCollisionOp γ b (f t) (f t) v - cutoffCollisionOp γ b (f t₀) (f t₀) v| := by
      rw [dist_eq_norm, l1_norm_eq_integral_abs]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (G t) (G t₀), hG_ae t ht, hG_ae t₀ ht₀] with v hv1 hv2 hv3
      rw [hv1, Pi.sub_apply, hv2, hv3]
    have hQ1 := integrable_cutoffCollisionOp hb hsub_m (hf_cont.1 t ht)
    have hQ2 := integrable_cutoffCollisionOp hb (hf_cont.1 t₀ ht₀) hsub_m
    have hQ_bound :
        ∫ v, |cutoffCollisionOp γ b (f t) (f t) v - cutoffCollisionOp γ b (f t₀) (f t₀) v| ≤
          2 * cutoffSphMass b *
            (weightedVelL1Norm 2 (f t) + weightedVelL1Norm 2 (f t₀)) *
            weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) := by
      have h_ae_le : (fun v ↦ |cutoffCollisionOp γ b (f t) (f t) v -
            cutoffCollisionOp γ b (f t₀) (f t₀) v|) ≤ᵐ[volume]
          fun v ↦ |cutoffCollisionOp γ b (fun x ↦ f t x - f t₀ x) (f t) v| +
            |cutoffCollisionOp γ b (f t₀) (fun x ↦ f t x - f t₀ x) v| := by
        filter_upwards [cutoffCollisionOp_sub_self_ae hb (hf_cont.1 t ht) (hf_cont.1 t₀ ht₀)]
          with v hv
        rw [hv]
        exact abs_add_le _ _
      have hint_lhs : Integrable (fun v ↦ |cutoffCollisionOp γ b (f t) (f t) v -
          cutoffCollisionOp γ b (f t₀) (f t₀) v|) :=
        ((integrable_cutoffCollisionOp hb (hf_cont.1 t ht) (hf_cont.1 t ht)).sub
          (integrable_cutoffCollisionOp hb (hf_cont.1 t₀ ht₀) (hf_cont.1 t₀ ht₀))).abs
      have h_mono := integral_mono_ae hint_lhs (hQ1.abs.add hQ2.abs) h_ae_le
      dsimp only [Pi.add_apply] at h_mono
      rw [integral_add hQ1.abs hQ2.abs] at h_mono
      have hb1 := integral_abs_cutoffCollisionOp_le hb hsub_m (hf_cont.1 t ht)
      have hb2 := integral_abs_cutoffCollisionOp_le hb (hf_cont.1 t₀ ht₀) hsub_m
      linarith
    rw [hG_dist]
    have h_step : 2 * cutoffSphMass b *
        (weightedVelL1Norm 2 (f t) + weightedVelL1Norm 2 (f t₀)) *
        weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) ≤
        M * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) := by
      refine mul_le_mul_of_nonneg_right ?_ (weightedVelL1Norm_nonneg 2 _)
      dsimp only [M]
      nlinarith
    have h_fin : M * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < ε := by
      calc M * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v)
          < M * (ε / M) := mul_lt_mul_of_pos_left hsub_le_eps hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    linarith
  have hFG_int : ∀ s t, 0 ≤ s → s ≤ t → F t - F s = ∫ τ in s..t, G τ := by
    intro s t hs hst
    have ht : 0 ≤ t := hs.trans hst
    have hG_int_st : IntervalIntegrable G volume s t :=
      (hG_cont.mono fun x (hx : x ∈ Icc s t) ↦ hs.trans hx.1).intervalIntegrable_of_Icc hst
    suffices hdiff : F t - F s - ∫ τ in s..t, G τ = 0 by exact sub_eq_zero.mp hdiff
    apply Lp.ext
    refine (ae_eq_zero_of_integral_mul_isBoundedC1Vel (L1.integrable_coeFn _) fun φ hφ ↦ ?_).trans
      (Lp.coeFn_zero ℝ 1 volume).symm
    obtain ⟨M, _, hM⟩ := hφ.2.1
    have hφm : AEStronglyMeasurable φ volume := hφ.1.continuous.aestronglyMeasurable
    let L := l1PairingCLM hφm hM
    change L (F t - F s - ∫ τ in s..t, G τ) = 0
    rw [map_sub, map_sub, ← L.intervalIntegral_comp_comm hG_int_st]
    have hLF : ∀ r ≥ (0 : ℝ), L (F r) = ∫ v, φ v * f r v := fun r hr ↦ by
      rw [l1PairingCLM_apply]
      exact integral_congr_ae ((hF_ae r hr).mono fun v hv ↦ by dsimp only; rw [hv])
    have hLG : ∀ τ ∈ Icc s t, L (G τ) =
        sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) φ := fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := hs.trans hτ.1
      rw [l1PairingCLM_apply,
        sigmaWeakCollisionForm_eq_integral_cutoffCollisionOp hb (hf_cont.1 τ hτ0) hφm hM]
      exact integral_congr_ae ((hG_ae τ hτ0).mono fun v hv ↦ congrArg (φ v * ·) hv)
    have h_int_eq : (∫ τ in s..t, L (G τ)) =
        ∫ τ in s..t, sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) φ :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le hst]; exact hLG)
    rw [hLF t ht, hLF s hs, h_int_eq]
    obtain ⟨h_int_0t, h_eq_t⟩ := hf_sol.eval_time_independent hφ ht
    obtain ⟨h_int_0s, h_eq_s⟩ := hf_sol.eval_time_independent hφ hs
    have h_int_st : IntervalIntegrable
        (fun τ ↦ sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ) φ) volume s t := by
      have hLG_int : IntervalIntegrable (fun τ ↦ L (G τ)) volume s t :=
        (L.continuous.comp_continuousOn
          (hG_cont.mono fun x (hx : x ∈ Icc s t) ↦ hs.trans hx.1)).intervalIntegrable_of_Icc hst
      refine hLG_int.congr fun τ hτ ↦ ?_
      rw [uIoc_of_le hst] at hτ
      exact hLG τ ⟨hτ.1.le, hτ.2⟩
    have h_adj := intervalIntegral.integral_add_adjacent_intervals h_int_0s h_int_st
    linarith
  have hFG_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt F (G t) (Ici 0) t := by
    intro t ht
    have hFeq : ∀ u ∈ Ici (0 : ℝ), F u = F 0 + ∫ τ in (0 : ℝ)..u, G τ := fun u hu ↦
      eq_add_of_sub_eq' (hFG_int 0 u le_rfl hu)
    have hG_int_0t : IntervalIntegrable G volume 0 t :=
      (hG_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hderiv_int : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, G τ) (G t) (Ici 0) t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have hsm : StronglyMeasurableAtFilter G (𝓝[>] (0 : ℝ)) volume :=
          ⟨Ioi 0, self_mem_nhdsWithin,
            (hG_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hG_int_0t hsm
          ((hG_cont 0 le_rfl).mono Ioi_subset_Ici_self)
      · have hmem : Ici (0 : ℝ) ∈ 𝓝 t :=
          Filter.mem_of_superset (Ioi_mem_nhds ht_pos) Ioi_subset_Ici_self
        have hcont_at : ContinuousAt G t := (hG_cont t ht).continuousAt hmem
        have hsm : StronglyMeasurableAtFilter G (𝓝 t) volume :=
          ⟨Ici 0, hmem, hG_cont.aestronglyMeasurable measurableSet_Ici⟩
        exact (intervalIntegral.integral_hasDerivAt_right hG_int_0t hsm hcont_at).hasDerivWithinAt
    have hderiv_add : HasDerivWithinAt (fun u ↦ F 0 + ∫ τ in (0 : ℝ)..u, G τ)
        (G t) (Ici 0) t := by
      have h := (hasDerivWithinAt_const t (Ici 0) (F 0)).add hderiv_int
      rwa [zero_add] at h
    exact hderiv_add.congr hFeq (hFeq t ht)
  exact ⟨F, G, hF_ae, hG_ae, hG_cont, hFG_int, hFG_deriv⟩

/-- **Time-shift invariance for cutoff weak solutions**: if $f \in C([0, \infty); L^1_2)$ is a weak
solution with cutoff hard-potential kernel $(\gamma, b)$ and initial datum $f_0 \in L^1_2$, then for
every $t_0 \ge 0$ the shifted trajectory $\tau \mapsto f(t_0 + \tau)$ is a weak solution with
initial datum $f(t_0)$. -/
theorem isWeakHomogBoltzmannSol_shift {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀ : MemWeightedVelL1 2 f₀) {f : ℝ → VelSpace3 → ℝ}
    (hf_cont : IsContWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) (f t₀) (fun τ ↦ f (t₀ + τ)) := by
  obtain ⟨F, G, hF_ae, hG_ae, hG_cont, _, hFG_deriv⟩ :=
    cutoff_mild_representation hb hf₀ hf_cont hf_sol
  intro ψ hψ t ht
  obtain ⟨hψ_vel, ⟨M, hM0, hM⟩, _, hψ_diff, hψ_dcont, ⟨D, hD0, hD⟩⟩ := hψ
  have hd_meas : ∀ τ ≥ (0 : ℝ), AEStronglyMeasurable (fun v ↦ deriv (fun r ↦ ψ r v) τ) volume :=
    fun τ hτ ↦ (continuousOn_univ.mp (hψ_dcont.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun v _ ↦ ⟨hτ, mem_univ v⟩))).aestronglyMeasurable
  have hd_int : ∀ τ ∈ Icc (0 : ℝ) t,
      Integrable (fun v ↦ deriv (fun r ↦ ψ r v) τ * f (t₀ + τ) v) := fun τ hτ ↦
    ((hf_cont.1 (t₀ + τ) (by linarith [hτ.1])).integrable zero_le_two).bdd_mul (hd_meas τ hτ.1)
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hD τ hτ.1 v)
  have hF_cont : ContinuousOn F (Ici 0) := fun r hr ↦ (hFG_deriv r hr).continuousWithinAt
  have h_pair_cont : ∀ (a : ℝ → VelSpace3 → ℝ) (B : ℝ),
      0 ≤ B → (∀ r ≥ (0 : ℝ), ∀ v, |a r v| ≤ B) →
      ContinuousOn (fun p : ℝ × VelSpace3 ↦ a p.1 p.2) (Ici 0 ×ˢ univ) →
      ∀ (H : ℝ → Lp ℝ 1 (volume : Measure VelSpace3)), ContinuousOn H (Ici 0) →
      ContinuousOn (fun r ↦ ∫ v, a r v * (H (t₀ + r) : VelSpace3 → ℝ) v) (Ici 0) := by
    intro a B hB0 hB ha_cont H hH_cont r₀ hr₀
    have ha_meas : ∀ r ≥ (0 : ℝ), AEStronglyMeasurable (a r) volume := fun r hr ↦
      (continuousOn_univ.mp (ha_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v _ ↦ ⟨hr, mem_univ v⟩))).aestronglyMeasurable
    have hH_shift : ContinuousWithinAt (fun r ↦ H (t₀ + r)) (Ici 0) r₀ :=
      (hH_cont (t₀ + r₀) (add_nonneg ht₀ hr₀)).comp
        (continuous_const.add continuous_id).continuousWithinAt
        (fun r hr ↦ add_nonneg ht₀ hr)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h_dom : Tendsto (fun r ↦ ∫ v, |a r v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v|)
        (𝓝[Ici (0 : ℝ)] r₀) (𝓝 0) := by
      have h_dom' : Tendsto (fun r ↦ ∫ v, |a r v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v|)
          (𝓝[Ici (0 : ℝ)] r₀) (𝓝 (∫ _ : VelSpace3, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun v ↦ (2 * B) * |(H (t₀ + r₀) : VelSpace3 → ℝ) v|)
          (eventually_nhdsWithin_of_forall fun r hr ↦
            ((ha_meas r hr).sub (ha_meas r₀ hr₀)).norm.mul
              (L1.integrable_coeFn (H (t₀ + r₀))).abs.aestronglyMeasurable)
          (eventually_nhdsWithin_of_forall fun r hr ↦ Filter.Eventually.of_forall fun v ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h1 := hB r hr v; have h2 := hB r₀ hr₀ v
            linarith [abs_sub (a r v) (a r₀ v)])
          ((L1.integrable_coeFn (H (t₀ + r₀))).abs.const_mul (2 * B))
          (Filter.Eventually.of_forall fun v ↦ ?_)
        have hcont_v : ContinuousWithinAt (fun r ↦ a r v) (Ici 0) r₀ :=
          ContinuousWithinAt.comp (g := fun p : ℝ × VelSpace3 ↦ a p.1 p.2)
            (f := fun r : ℝ ↦ (r, v))
            (ha_cont (r₀, v) ⟨hr₀, mem_univ v⟩)
            (continuous_id.prodMk continuous_const).continuousWithinAt
            (fun r hr ↦ ⟨hr, mem_univ v⟩)
        have hsub : Tendsto (fun r ↦ |a r v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v|)
            (𝓝[Ici (0 : ℝ)] r₀) (𝓝 (|a r₀ v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v|)) :=
          ((hcont_v.sub tendsto_const_nhds).abs).mul_const _
        simpa using hsub
      rwa [integral_zero] at h_dom'
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_dom (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hH_shift
      (ε / (2 * (B + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hdist ↦ ?_⟩
    have h1' := h1 hr (hdist.trans_le (min_le_left _ _))
    have h2' := h2 hr (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun v ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h1'
    have hint_r : Integrable (fun v ↦ a r v * (H (t₀ + r) : VelSpace3 → ℝ) v) :=
      (L1.integrable_coeFn (H (t₀ + r))).bdd_mul (ha_meas r hr)
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hB r hr v)
    have hint_mid : Integrable (fun v ↦ a r v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) :=
      (L1.integrable_coeFn (H (t₀ + r₀))).bdd_mul (ha_meas r hr)
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hB r hr v)
    have hint_r0 : Integrable (fun v ↦ a r₀ v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) :=
      (L1.integrable_coeFn (H (t₀ + r₀))).bdd_mul (ha_meas r₀ hr₀)
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hB r₀ hr₀ v)
    have hsplit : (∫ v, a r v * (H (t₀ + r) : VelSpace3 → ℝ) v) -
        (∫ v, a r₀ v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) =
        (∫ v, a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v)) +
        (∫ v, (a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v) := by
      have hsub1 : (∫ v, a r v * (H (t₀ + r) : VelSpace3 → ℝ) v) -
          (∫ v, a r v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) =
          ∫ v, a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v) := by
        rw [← integral_sub hint_r hint_mid]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
      have hsub2 : (∫ v, a r v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) -
          (∫ v, a r₀ v * (H (t₀ + r₀) : VelSpace3 → ℝ) v) =
          ∫ v, (a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v := by
        rw [← integral_sub hint_mid hint_r0]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
      linarith
    have hbnd1 : |∫ v, a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v -
        (H (t₀ + r₀) : VelSpace3 → ℝ) v)| ≤ B * dist (H (t₀ + r)) (H (t₀ + r₀)) := by
      rw [dist_eq_norm, l1_norm_eq_integral_abs]
      have hcongr : ∫ v, |(H (t₀ + r) - H (t₀ + r₀) : Lp ℝ 1 volume) v| =
          ∫ v, |(H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v| :=
        integral_congr_ae ((Lp.coeFn_sub (H (t₀ + r)) (H (t₀ + r₀))).mono fun v hv ↦ by
          dsimp only; rw [hv, Pi.sub_apply])
      rw [hcongr]
      have h_int_sub : Integrable (fun v ↦ a r v *
          ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v)) :=
        (hint_r.sub hint_mid).congr (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Pi.sub_apply]; ring)
      calc
        |∫ v, a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v)|
          ≤ ∫ v, |a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v, B * |(H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v| := by
            refine integral_mono_ae h_int_sub.abs
              (((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).abs.const_mul B)
              (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hB r hr v) (abs_nonneg _)
        _ = B * ∫ v, |(H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v| :=
            integral_const_mul _ _
    have hbnd2 : |∫ v, (a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v| ≤
        ∫ v, |a r v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v| := by
      calc |∫ v, (a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v|
          ≤ ∫ v, |(a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v| :=
            abs_integral_le_integral_abs
        _ = ∫ v, |a r v - a r₀ v| * |(H (t₀ + r₀) : VelSpace3 → ℝ) v| := by
            simp_rw [abs_mul]
    rw [Real.dist_eq, hsplit]
    have hB_lt : B * dist (H (t₀ + r)) (H (t₀ + r₀)) < ε / 2 := by
      have hstep : B * dist (H (t₀ + r)) (H (t₀ + r₀)) ≤
          (B + 1) * dist (H (t₀ + r)) (H (t₀ + r₀)) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have hstep2 : (B + 1) * dist (H (t₀ + r)) (H (t₀ + r₀)) <
          (B + 1) * (ε / (2 * (B + 1))) :=
        mul_lt_mul_of_pos_left h2' (by positivity)
      have hcancel : (B + 1) * (ε / (2 * (B + 1))) = ε / 2 := by
        field_simp [show B + 1 ≠ 0 by positivity]
      linarith
    linarith [abs_add_le
      (∫ v, a r v * ((H (t₀ + r) : VelSpace3 → ℝ) v - (H (t₀ + r₀) : VelSpace3 → ℝ) v))
      (∫ v, (a r v - a r₀ v) * (H (t₀ + r₀) : VelSpace3 → ℝ) v)]
  have hψ_jcont : ContinuousOn (fun p : ℝ × VelSpace3 ↦ ψ p.1 p.2) (Ici 0 ×ˢ univ) := by
    intro ⟨r₀, v₀⟩ ⟨hr₀, _⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hv_cont := (hψ_vel r₀ hr₀).1.continuous.continuousAt (x := v₀)
    obtain ⟨δv, hδv_pos, hδv⟩ := Metric.continuousAt_iff.mp hv_cont (ε / 2) (half_pos hε)
    refine ⟨min δv (ε / (2 * (D + 1))), lt_min hδv_pos (by positivity),
      fun ⟨r, v⟩ ⟨hr, _⟩ hdist ↦ ?_⟩
    have hdr : dist r r₀ < ε / (2 * (D + 1)) :=
      (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hdv : dist v v₀ < δv :=
      (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hv_est : |ψ r₀ v - ψ r₀ v₀| < ε / 2 := by simpa [Real.dist_eq] using hδv hdv
    have ht_est : |ψ r v - ψ r₀ v| ≤ D * |r - r₀| := by
      rcases le_total r r₀ with hle | hle
      · rw [abs_sub_comm, abs_sub_comm r r₀, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact lipschitz_time_of_isBoundedC1TimeVel hψ_diff hD hr hle v
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact lipschitz_time_of_isBoundedC1TimeVel hψ_diff hD hr₀ hle v
    have hD_lt : D * |r - r₀| < ε / 2 := by
      have h1 : |r - r₀| < ε / (2 * (D + 1)) := by simpa [Real.dist_eq] using hdr
      have h2 : D * |r - r₀| ≤ (D + 1) * |r - r₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h3 : (D + 1) * |r - r₀| < (D + 1) * (ε / (2 * (D + 1))) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h4 : (D + 1) * (ε / (2 * (D + 1))) = ε / 2 := by
        field_simp [show D + 1 ≠ 0 by positivity]
      linarith
    rw [Real.dist_eq]
    have htri : |ψ r v - ψ r₀ v₀| ≤ |ψ r v - ψ r₀ v| + |ψ r₀ v - ψ r₀ v₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (ψ r v - ψ r₀ v) (ψ r₀ v - ψ r₀ v₀)
    linarith
  let Φ : ℝ → ℝ := fun r ↦ ∫ v, ψ r v * (F (t₀ + r) : VelSpace3 → ℝ) v
  let Φ' : ℝ → ℝ := fun r ↦
    (∫ v, deriv (fun s ↦ ψ s v) r * (F (t₀ + r) : VelSpace3 → ℝ) v) +
      ∫ v, ψ r v * (G (t₀ + r) : VelSpace3 → ℝ) v
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    h_pair_cont ψ M hM0 hM hψ_jcont F hF_cont
  have hΦ'_cont : ContinuousOn Φ' (Ici 0) :=
    (h_pair_cont (fun r v ↦ deriv (fun s ↦ ψ s v) r) D hD0 hD hψ_dcont F hF_cont).add
      (h_pair_cont ψ M hM0 hM hψ_jcont G hG_cont)
  have hΦ_deriv : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt Φ (Φ' r) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hF_deriv_r : HasDerivAt (fun s ↦ F (t₀ + s)) (G (t₀ + r)) r := by
      have hmem : Ici (0 : ℝ) ∈ 𝓝 (t₀ + r) :=
        Filter.mem_of_superset (Ioi_mem_nhds (add_pos_of_nonneg_of_pos ht₀ hr.1))
          Ioi_subset_Ici_self
      have h1 : HasDerivAt F (G (t₀ + r)) (t₀ + r) :=
        (hFG_deriv (t₀ + r) (add_nonneg ht₀ hr0)).hasDerivAt hmem
      have h2 : HasDerivAt (fun s ↦ t₀ + s) 1 r := (hasDerivAt_id r).const_add t₀
      have h3 := h1.scomp r h2
      rwa [one_smul] at h3
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hpos_ev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), 0 < r + δ :=
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using hr.1)))
    have hslope_eq : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
        δ⁻¹ • (Φ (r + δ) - Φ r) =
          (∫ v, (δ⁻¹ * (ψ (r + δ) v - ψ r v)) * (F (t₀ + r) : VelSpace3 → ℝ) v) +
          (∫ v, ψ (r + δ) v *
            ((δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r) : Lp ℝ 1 volume) v)) +
          (∫ v, ψ (r + δ) v * (G (t₀ + r) : VelSpace3 → ℝ) v) := by
      filter_upwards [hpos_ev] with δ hδ_pos
      have hδ_nn : 0 ≤ r + δ := hδ_pos.le
      have hψ_m1 : AEStronglyMeasurable (ψ (r + δ)) volume :=
        (hψ_vel (r + δ) hδ_nn).1.continuous.aestronglyMeasurable
      have hψ_m0 : AEStronglyMeasurable (ψ r) volume :=
        (hψ_vel r hr0).1.continuous.aestronglyMeasurable
      let p1 : VelSpace3 → ℝ := fun v ↦ ψ (r + δ) v * (F (t₀ + (r + δ)) : VelSpace3 → ℝ) v
      let p2 : VelSpace3 → ℝ := fun v ↦ ψ (r + δ) v * (F (t₀ + r) : VelSpace3 → ℝ) v
      let p3 : VelSpace3 → ℝ := fun v ↦ ψ r v * (F (t₀ + r) : VelSpace3 → ℝ) v
      let pG : VelSpace3 → ℝ := fun v ↦ ψ (r + δ) v * (G (t₀ + r) : VelSpace3 → ℝ) v
      have hint1 : Integrable p1 := (L1.integrable_coeFn _).bdd_mul hψ_m1
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _ hδ_nn v)
      have hint2 : Integrable p2 := (L1.integrable_coeFn _).bdd_mul hψ_m1
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _ hδ_nn v)
      have hint3 : Integrable p3 := (L1.integrable_coeFn _).bdd_mul hψ_m0
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _ hr0 v)
      have hintG : Integrable pG := (L1.integrable_coeFn _).bdd_mul hψ_m1
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _ hδ_nn v)
      have h_ae_diff :
          (fun v ↦ ψ (r + δ) v *
            ((δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r) : Lp ℝ 1 volume) v)) =ᵐ[volume]
          fun v ↦ δ⁻¹ * (p1 - p2) v - pG v := by
        filter_upwards [Lp.coeFn_sub (δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r))) (G (t₀ + r)),
          Lp.coeFn_smul δ⁻¹ (F (t₀ + (r + δ)) - F (t₀ + r)),
          Lp.coeFn_sub (F (t₀ + (r + δ))) (F (t₀ + r))] with v h1 h2 h3
        dsimp only [Pi.sub_apply, p1, p2, pG]
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, smul_eq_mul]; ring
      rw [integral_congr_ae h_ae_diff,
        integral_sub ((hint1.sub hint2).const_mul δ⁻¹) hintG,
        integral_const_mul]
      dsimp only [Pi.sub_apply]
      rw [integral_sub hint1 hint2]
      have h_rew1 : (∫ v, (δ⁻¹ * (ψ (r + δ) v - ψ r v)) * (F (t₀ + r) : VelSpace3 → ℝ) v) =
          δ⁻¹ * ((∫ v, p2 v) - ∫ v, p3 v) := by
        rw [← integral_sub hint2 hint3, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Pi.sub_apply, p2, p3]; ring)
      rw [h_rew1]
      dsimp only [Φ, p1, p2, p3, pG, smul_eq_mul]
      ring
    have hlim1 : Tendsto
        (fun δ ↦ ∫ v, (δ⁻¹ * (ψ (r + δ) v - ψ r v)) * (F (t₀ + r) : VelSpace3 → ℝ) v)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (∫ v, deriv (fun s ↦ ψ s v) r * (F (t₀ + r) : VelSpace3 → ℝ) v)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v ↦ D * |(F (t₀ + r) : VelSpace3 → ℝ) v|)
        (hpos_ev.mono fun δ hδ_pos ↦
          ((((hψ_vel (r + δ) hδ_pos.le).1.continuous.aestronglyMeasurable.sub
            (hψ_vel r hr0).1.continuous.aestronglyMeasurable).const_mul δ⁻¹).mul
            (L1.integrable_coeFn _).aestronglyMeasurable))
        (hpos_ev.and self_mem_nhdsWithin |>.mono fun δ ⟨hδ_pos, hδ_ne⟩ ↦
          Filter.Eventually.of_forall fun v ↦ by
            have hmvt : |ψ (r + δ) v - ψ r v| ≤ D * |δ| := by
              rcases le_total 0 δ with hle | hle
              · have h1 := lipschitz_time_of_isBoundedC1TimeVel hψ_diff hD hr0
                  (show r ≤ r + δ by linarith) v
                simpa [abs_of_nonneg hle] using h1
              · have h1 := lipschitz_time_of_isBoundedC1TimeVel hψ_diff hD hδ_pos.le
                  (show r + δ ≤ r by linarith) v
                rw [abs_sub_comm, abs_of_nonpos hle]
                simpa [sub_add_cancel_left] using h1
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc |δ|⁻¹ * |ψ (r + δ) v - ψ r v|
                ≤ |δ|⁻¹ * (D * |δ|) := mul_le_mul_of_nonneg_left hmvt (by positivity)
              _ = D := by field_simp [abs_ne_zero.mpr hδ_ne])
        ((L1.integrable_coeFn _).abs.const_mul D)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      have hdv : HasDerivAt (fun s ↦ ψ s v) (deriv (fun s ↦ ψ s v) r) r :=
        ((hψ_diff v r hr0).differentiableAt
          (Filter.mem_of_superset (Ioi_mem_nhds hr.1) Ioi_subset_Ici_self)).hasDerivAt
      have hlim_v := hasDerivAt_iff_tendsto_slope_zero.mp hdv
      simpa only [smul_eq_mul] using hlim_v.mul_const ((F (t₀ + r) : VelSpace3 → ℝ) v)
    have hlim2 : Tendsto
        (fun δ ↦ ∫ v, ψ (r + δ) v *
          ((δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r) : Lp ℝ 1 volume) v))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h_norm_lim : Tendsto
          (fun δ ↦ M * ‖δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hF_deriv_r
        have h2 : Tendsto (fun δ ↦ ‖δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r)‖)
            (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa using (h1.sub (tendsto_const_nhds (x := G (t₀ + r)))).norm
        simpa using h2.const_mul M
      refine squeeze_zero_norm' ?_ h_norm_lim
      filter_upwards [hpos_ev] with δ hδ_pos
      let E_δ : Lp ℝ 1 (volume : Measure VelSpace3) :=
        δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r)
      have hψ_m : AEStronglyMeasurable (ψ (r + δ)) volume :=
        (hψ_vel (r + δ) hδ_pos.le).1.continuous.aestronglyMeasurable
      have hL := (l1PairingCLM hψ_m (hM (r + δ) hδ_pos.le)).le_opNorm E_δ
      have hop : ‖l1PairingCLM hψ_m (hM (r + δ) hδ_pos.le)‖ ≤ M :=
        LinearMap.mkContinuous_norm_le _ hM0 _
      exact hL.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have hlim3 : Tendsto (fun δ ↦ ∫ v, ψ (r + δ) v * (G (t₀ + r) : VelSpace3 → ℝ) v)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ v, ψ r v * (G (t₀ + r) : VelSpace3 → ℝ) v)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v ↦ M * |(G (t₀ + r) : VelSpace3 → ℝ) v|)
        (hpos_ev.mono fun δ hδ_pos ↦
          (hψ_vel (r + δ) hδ_pos.le).1.continuous.aestronglyMeasurable.mul
            (L1.integrable_coeFn _).aestronglyMeasurable)
        (hpos_ev.mono fun δ hδ_pos ↦ Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM (r + δ) hδ_pos.le v) (abs_nonneg _))
        ((L1.integrable_coeFn _).abs.const_mul M)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      have hcont_v : ContinuousAt (fun s ↦ ψ s v) r :=
        ((hψ_diff v r hr0).differentiableAt
          (Filter.mem_of_superset (Ioi_mem_nhds hr.1) Ioi_subset_Ici_self)).continuousAt
      have hadd : Tendsto (fun δ : ℝ ↦ r + δ) (𝓝[≠] (0 : ℝ)) (𝓝 r) := by
        simpa using ((continuous_const_add r).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      exact (hcont_v.tendsto.comp hadd).mul_const _
    have hsum : Tendsto (fun δ ↦
        (∫ v, (δ⁻¹ * (ψ (r + δ) v - ψ r v)) * (F (t₀ + r) : VelSpace3 → ℝ) v) +
        (∫ v, ψ (r + δ) v *
          ((δ⁻¹ • (F (t₀ + (r + δ)) - F (t₀ + r)) - G (t₀ + r) : Lp ℝ 1 volume) v)) +
        (∫ v, ψ (r + δ) v * (G (t₀ + r) : VelSpace3 → ℝ) v))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Φ' r)) := by
      simpa [Φ', add_zero] using (hlim1.add hlim2).add hlim3
    exact hsum.congr' (hslope_eq.mono fun δ hδ ↦ hδ.symm)
  have h1_int : IntervalIntegrable
      (fun τ ↦ ∫ v, deriv (fun s ↦ ψ s v) τ * f (t₀ + τ) v) volume 0 t := by
    have hcont1 := h_pair_cont (fun r v ↦ deriv (fun s ↦ ψ s v) r) D hD0 hD hψ_dcont F hF_cont
    refine ((hcont1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).congr
      fun τ hτ ↦ ?_
    rw [uIoc_of_le ht] at hτ
    exact integral_congr_ae ((hF_ae (t₀ + τ) (by linarith [hτ.1])).mono fun v hv ↦ by
      dsimp only; rw [hv])
  have h2_int : IntervalIntegrable
      (fun τ ↦ sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f (t₀ + τ)) (ψ τ))
      volume 0 t := by
    have hcont2 := h_pair_cont ψ M hM0 hM hψ_jcont G hG_cont
    refine ((hcont2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).congr
      fun τ hτ ↦ ?_
    rw [uIoc_of_le ht] at hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    rw [sigmaWeakCollisionForm_eq_integral_cutoffCollisionOp hb (hf_cont.1 (t₀ + τ) (by linarith))
      (hψ_vel τ hτ0).1.continuous.aestronglyMeasurable (hM τ hτ0)]
    exact integral_congr_ae ((hG_ae (t₀ + τ) (by linarith)).mono fun v hv ↦ by
      dsimp only; rw [hv])
  refine ⟨hd_int, h1_int, h2_int, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hΦ_cont.mono Icc_subset_Ici_self) hΦ_deriv
    ((hΦ'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  have hΦ_t : Φ t = ∫ v, ψ t v * f (t₀ + t) v :=
    integral_congr_ae ((hF_ae (t₀ + t) (by linarith)).mono fun v hv ↦ by dsimp only; rw [hv])
  have hΦ_0 : Φ 0 = ∫ v, ψ 0 v * f t₀ v := by
    dsimp only [Φ]
    rw [add_zero]
    exact integral_congr_ae ((hF_ae t₀ ht₀).mono fun v hv ↦ by dsimp only; rw [hv])
  have h_int_Φ' : (∫ τ in (0 : ℝ)..t, Φ' τ) =
      (∫ τ in (0 : ℝ)..t, ∫ v, deriv (fun s ↦ ψ s v) τ * f (t₀ + τ) v) +
        ∫ τ in (0 : ℝ)..t,
          sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f (t₀ + τ)) (ψ τ) := by
    have hcongr : ∀ τ ∈ uIcc (0 : ℝ) t, Φ' τ =
        (∫ v, deriv (fun s ↦ ψ s v) τ * f (t₀ + τ) v) +
          sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f (t₀ + τ)) (ψ τ) := fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ
      have hc1 : (∫ v, deriv (fun s ↦ ψ s v) τ * (F (t₀ + τ) : VelSpace3 → ℝ) v) =
          ∫ v, deriv (fun s ↦ ψ s v) τ * f (t₀ + τ) v :=
        integral_congr_ae ((hF_ae (t₀ + τ) (by linarith [hτ.1])).mono fun v hv ↦ by
          dsimp only; rw [hv])
      have hc2 : (∫ v, ψ τ v * (G (t₀ + τ) : VelSpace3 → ℝ) v) =
          sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f (t₀ + τ)) (ψ τ) := by
        rw [sigmaWeakCollisionForm_eq_integral_cutoffCollisionOp hb
          (hf_cont.1 (t₀ + τ) (by linarith [hτ.1]))
          (hψ_vel τ hτ.1).1.continuous.aestronglyMeasurable (hM τ hτ.1)]
        exact integral_congr_ae ((hG_ae (t₀ + τ) (by linarith [hτ.1])).mono fun v hv ↦ by
          dsimp only; rw [hv])
      dsimp only [Φ']
      rw [hc1, hc2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add h1_int h2_int]
  linarith

/-- **$L^1$ difference bound for cutoff weak solutions**: if $f, g \in C([0, \infty); L^1_2)$ are
two nonnegative weak solutions with cutoff hard-potential kernel $(\gamma, b)$ and identical
initial datum $f_0 \in L^1_2(\mathbb{R}^3)$, then for every $s \ge 0$,
$$\|f(s) - g(s)\|_{L^1} \le 2 C_b \int_0^s \|f(\tau) + g(\tau)\|_{L^1_2}
  \|f(\tau) - g(\tau)\|_{L^1_2}\,d\tau.$$ -/
theorem integral_abs_sub_le_cutoff {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀ : MemWeightedVelL1 2 f₀) {f g : ℝ → VelSpace3 → ℝ}
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hg_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] g t)
    (hf_cont : IsContWeightedVelL1 2 f)
    (hg_cont : IsContWeightedVelL1 2 g)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hg_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ g)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ v, |f s v - g s v|) ≤
      2 * cutoffSphMass b *
        ∫ τ in (0 : ℝ)..s,
          weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
            weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) := by
  obtain ⟨Ff, Gf, hFf_ae, hGf_ae, hGf_cont, hFf_int, _⟩ :=
    cutoff_mild_representation hb hf₀ hf_cont hf_sol
  obtain ⟨Fg, Gg, hFg_ae, hGg_ae, hGg_cont, hFg_int, _⟩ :=
    cutoff_mild_representation hb hf₀ hg_cont hg_sol
  have hF0_eq : Ff 0 = Fg 0 := by
    apply Lp.ext
    have hf0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hf_sol (hf₀.integrable zero_le_two)
      ((hf_cont.1 0 le_rfl).integrable zero_le_two)
    have hg0 := ae_eq_at_zero_of_isWeakHomogBoltzmannSol hg_sol (hf₀.integrable zero_le_two)
      ((hg_cont.1 0 le_rfl).integrable zero_le_two)
    exact (hFf_ae 0 le_rfl).trans (hf0.trans (hg0.symm.trans (hFg_ae 0 le_rfl).symm))
  have hGf_int : IntervalIntegrable Gf volume 0 s :=
    (hGf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  have hGg_int : IntervalIntegrable Gg volume 0 s :=
    (hGg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  have hdiff_eq : Ff s - Fg s = ∫ τ in (0 : ℝ)..s, (Gf τ - Gg τ) := by
    rw [intervalIntegral.integral_sub hGf_int hGg_int, ← hFf_int 0 s le_rfl hs,
      ← hFg_int 0 s le_rfl hs, hF0_eq]
    abel
  have hlhs_eq : (∫ v, |f s v - g s v|) = ‖Ff s - Fg s‖ := by
    rw [l1_norm_eq_integral_abs]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Ff s) (Fg s), hFf_ae s hs, hFg_ae s hs] with v hv1 hv2 hv3
    rw [hv1, Pi.sub_apply, hv2, hv3]
  have hnorm_le : ‖Ff s - Fg s‖ ≤ ∫ τ in (0 : ℝ)..s, ‖Gf τ - Gg τ‖ := by
    rw [hdiff_eq]
    exact intervalIntegral.norm_integral_le_integral_norm hs
  have hpt : ∀ τ ∈ Icc (0 : ℝ) s, ‖Gf τ - Gg τ‖ ≤
      2 * cutoffSphMass b *
        (weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
          weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1
    have hnorm_G : ‖Gf τ - Gg τ‖ =
        ∫ v, |cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v| := by
      rw [l1_norm_eq_integral_abs]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Gf τ) (Gg τ), hGf_ae τ hτ0, hGg_ae τ hτ0] with v hv1 hv2 hv3
      rw [hv1, Pi.sub_apply, hv2, hv3]
    rw [hnorm_G]
    have hsub_m := memWeightedVelL1_sub (hf_cont.1 τ hτ0) (hg_cont.1 τ hτ0)
    have hQ1 := integrable_cutoffCollisionOp hb hsub_m (hf_cont.1 τ hτ0)
    have hQ2 := integrable_cutoffCollisionOp hb (hg_cont.1 τ hτ0) hsub_m
    have hint_lhs : Integrable (fun v ↦ |cutoffCollisionOp γ b (f τ) (f τ) v -
        cutoffCollisionOp γ b (g τ) (g τ) v|) :=
      ((integrable_cutoffCollisionOp hb (hf_cont.1 τ hτ0) (hf_cont.1 τ hτ0)).sub
        (integrable_cutoffCollisionOp hb (hg_cont.1 τ hτ0) (hg_cont.1 τ hτ0))).abs
    have h_ae_le : (fun v ↦ |cutoffCollisionOp γ b (f τ) (f τ) v -
          cutoffCollisionOp γ b (g τ) (g τ) v|) ≤ᵐ[volume]
        fun v ↦ |cutoffCollisionOp γ b (fun x ↦ f τ x - g τ x) (f τ) v| +
          |cutoffCollisionOp γ b (g τ) (fun x ↦ f τ x - g τ x) v| := by
      filter_upwards [cutoffCollisionOp_sub_self_ae hb (hf_cont.1 τ hτ0) (hg_cont.1 τ hτ0)]
        with v hv
      rw [hv]; exact abs_add_le _ _
    have h_mono := integral_mono_ae hint_lhs (hQ1.abs.add hQ2.abs) h_ae_le
    dsimp only [Pi.add_apply] at h_mono
    rw [integral_add hQ1.abs hQ2.abs] at h_mono
    have hb1 := integral_abs_cutoffCollisionOp_le hb hsub_m (hf_cont.1 τ hτ0)
    have hb2 := integral_abs_cutoffCollisionOp_le hb (hg_cont.1 τ hτ0) hsub_m
    have hsum_eq : weightedVelL1Norm 2 (f τ) + weightedVelL1Norm 2 (g τ) =
        weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) := by
      rw [weightedVelL1Norm_def, weightedVelL1Norm_def, weightedVelL1Norm_def,
        ← integral_add (hf_cont.1 τ hτ0).integrable_abs (hg_cont.1 τ hτ0).integrable_abs]
      refine integral_congr_ae ?_
      filter_upwards [hf_nn τ hτ0, hg_nn τ hτ0] with v hfv hgv
      rw [abs_of_nonneg hfv, abs_of_nonneg hgv, abs_of_nonneg (add_nonneg hfv hgv)]; ring
    have hfac_eq :
        (2 * cutoffSphMass b * weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) *
            weightedVelL1Norm 2 (f τ) +
          2 * cutoffSphMass b * weightedVelL1Norm 2 (g τ) *
            weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) =
        2 * cutoffSphMass b *
          (weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
            weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) := by
      rw [← hsum_eq]; ring
    linarith [hnorm_G, h_mono, hb1, hb2, hfac_eq]
  have hrhs_cont : ContinuousOn (fun τ ↦
      weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
        weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) (Ici 0) := by
    have h_cont_sum : ContinuousOn (fun τ ↦
        weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v)) (Ici 0) := by
      intro τ₀ hτ₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_cont.2 τ₀ hτ₀)
        (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg_cont.2 τ₀ hτ₀)
        (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
      have h1' := h1 hτ (hdist.trans_le (min_le_left _ _))
      have h2' := h2 hτ (hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at h1' h2'
      have htri : |weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) -
          weightedVelL1Norm 2 (fun v ↦ f τ₀ v + g τ₀ v)| ≤
          weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
            weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
        have hm1 := memWeightedVelL1_add (hf_cont.1 τ hτ) (hg_cont.1 τ hτ)
        have hm0 := memWeightedVelL1_add (hf_cont.1 τ₀ hτ₀) (hg_cont.1 τ₀ hτ₀)
        have hmf := memWeightedVelL1_sub (hf_cont.1 τ hτ) (hf_cont.1 τ₀ hτ₀)
        have hmg := memWeightedVelL1_sub (hg_cont.1 τ hτ) (hg_cont.1 τ₀ hτ₀)
        rw [weightedVelL1Norm_def, weightedVelL1Norm_def,
          ← integral_sub hm1.integrable_abs hm0.integrable_abs]
        calc
          |∫ v, (|f τ v + g τ v| * velPolyWeight 2 v -
              |f τ₀ v + g τ₀ v| * velPolyWeight 2 v)|
            ≤ ∫ v, |(|f τ v + g τ v| * velPolyWeight 2 v -
                |f τ₀ v + g τ₀ v| * velPolyWeight 2 v)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ v, (|f τ v - f τ₀ v| * velPolyWeight 2 v +
                |g τ v - g τ₀ v| * velPolyWeight 2 v) := by
              refine integral_mono_ae (hm1.integrable_abs.sub hm0.integrable_abs).abs
                (hmf.integrable_abs.add hmg.integrable_abs) (Filter.Eventually.of_forall fun v ↦ ?_)
              dsimp only
              have hw := velPolyWeight_pos 2 v
              have h_ab : |(|f τ v + g τ v| - |f τ₀ v + g τ₀ v|)| ≤
                  |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := by
                calc |(|f τ v + g τ v| - |f τ₀ v + g τ₀ v|)|
                    ≤ |(f τ v + g τ v) - (f τ₀ v + g τ₀ v)| := abs_abs_sub_abs_le _ _
                  _ = |(f τ v - f τ₀ v) + (g τ v - g τ₀ v)| := by ring_nf
                  _ ≤ |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := abs_add_le _ _
              have hfac : |(|f τ v + g τ v| * velPolyWeight 2 v -
                  |f τ₀ v + g τ₀ v| * velPolyWeight 2 v)| =
                  |(|f τ v + g τ v| - |f τ₀ v + g τ₀ v|)| * velPolyWeight 2 v := by
                rw [← sub_mul, abs_mul, abs_of_pos hw]
              rw [hfac]; nlinarith
          _ = weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
              weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
              rw [integral_add hmf.integrable_abs hmg.integrable_abs,
                ← weightedVelL1Norm_def, ← weightedVelL1Norm_def]
      rw [Real.dist_eq]; linarith
    have h_cont_sub : ContinuousOn (fun τ ↦
        weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v)) (Ici 0) := by
      intro τ₀ hτ₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_cont.2 τ₀ hτ₀)
        (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg_cont.2 τ₀ hτ₀)
        (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
      have h1' := h1 hτ (hdist.trans_le (min_le_left _ _))
      have h2' := h2 hτ (hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at h1' h2'
      have htri : |weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) -
          weightedVelL1Norm 2 (fun v ↦ f τ₀ v - g τ₀ v)| ≤
          weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
            weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
        have hm1 := memWeightedVelL1_sub (hf_cont.1 τ hτ) (hg_cont.1 τ hτ)
        have hm0 := memWeightedVelL1_sub (hf_cont.1 τ₀ hτ₀) (hg_cont.1 τ₀ hτ₀)
        have hmf := memWeightedVelL1_sub (hf_cont.1 τ hτ) (hf_cont.1 τ₀ hτ₀)
        have hmg := memWeightedVelL1_sub (hg_cont.1 τ hτ) (hg_cont.1 τ₀ hτ₀)
        rw [weightedVelL1Norm_def, weightedVelL1Norm_def,
          ← integral_sub hm1.integrable_abs hm0.integrable_abs]
        calc
          |∫ v, (|f τ v - g τ v| * velPolyWeight 2 v -
              |f τ₀ v - g τ₀ v| * velPolyWeight 2 v)|
            ≤ ∫ v, |(|f τ v - g τ v| * velPolyWeight 2 v -
                |f τ₀ v - g τ₀ v| * velPolyWeight 2 v)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ v, (|f τ v - f τ₀ v| * velPolyWeight 2 v +
                |g τ v - g τ₀ v| * velPolyWeight 2 v) := by
              refine integral_mono_ae (hm1.integrable_abs.sub hm0.integrable_abs).abs
                (hmf.integrable_abs.add hmg.integrable_abs) (Filter.Eventually.of_forall fun v ↦ ?_)
              dsimp only
              have hw := velPolyWeight_pos 2 v
              have h_ab : |(|f τ v - g τ v| - |f τ₀ v - g τ₀ v|)| ≤
                  |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := by
                calc |(|f τ v - g τ v| - |f τ₀ v - g τ₀ v|)|
                    ≤ |(f τ v - g τ v) - (f τ₀ v - g τ₀ v)| := abs_abs_sub_abs_le _ _
                  _ = |(f τ v - f τ₀ v) - (g τ v - g τ₀ v)| := by ring_nf
                  _ ≤ |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := abs_sub _ _
              have hfac : |(|f τ v - g τ v| * velPolyWeight 2 v -
                  |f τ₀ v - g τ₀ v| * velPolyWeight 2 v)| =
                  |(|f τ v - g τ v| - |f τ₀ v - g τ₀ v|)| * velPolyWeight 2 v := by
                rw [← sub_mul, abs_mul, abs_of_pos hw]
              rw [hfac]; nlinarith
          _ = weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
              weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
              rw [integral_add hmf.integrable_abs hmg.integrable_abs,
                ← weightedVelL1Norm_def, ← weightedVelL1Norm_def]
      rw [Real.dist_eq]; linarith
    exact h_cont_sum.mul h_cont_sub
  have hrhs_int : IntervalIntegrable (fun τ ↦
      2 * cutoffSphMass b *
        (weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
          weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v))) volume 0 s :=
    ((hrhs_cont.const_mul (2 * cutoffSphMass b)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  have hmono := intervalIntegral.integral_mono_on hs
    (hGf_int.sub hGg_int).norm hrhs_int hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
