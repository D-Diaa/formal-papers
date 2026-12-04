module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.CrossSectionCover
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear Flow Shadowing and Fixed-Step Shadowing Cover

This module proves the uniform linear shadowing bound for pseudo-orbits and constructs the
Bowen (1973, §7) fixed small-step shadowing cover on a hyperbolic flow basic set `Λ` relative
to a cross-section family `𝒟 : CrossSectionFamily B`, with exact local-bracket splicing.

## Main declarations
- `Dynamics.FlowShadowingParams.shadow_norm_le_of_jump`: uniform linear shadowing coordinate,
  metric, and time-shift bounds for any `γ`-pseudo-orbit.
- `Dynamics.spliceMarkov`: bi-infinite SFT splicing matching `w` on `n ≥ 0` and `η` on `n ≤ 0`.
- `Dynamics.StepShadowCover` and `Dynamics.exists_stepShadowCover`: finite fixed-step
  (`tStep = τD / 8`) SFT shadowing cover of `Λ` with exact local-bracket splicing and negligible
  drift over `nMax` steps.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped BigOperators Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Linear Shadowing Bound and `transTimeShift` Lipschitz Control -/

section LinearShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Metric distance between two transverse flow-box points in the same chart is bounded by
`𝒜.CNorm * ‖v₁ - v₂‖`. -/
private lemma dist_flowBox_le_of_timeForm_zero
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {a : Fin 𝒜.L} {p : M}
    (hp : p ∈ Λ) (ha : Metric.ball p 𝒜.δAt ⊆ 𝒜.innerSet a)
    {v₁ v₂ : E} (hv₁0 : chartTimeForm h 𝒜 a p v₁ = 0)
    (hv₂0 : chartTimeForm h 𝒜 a p v₂ = 0)
    (hv₁r : ‖v₁‖ ≤ 𝒜.rCh) (hv₂r : ‖v₂‖ ≤ 𝒜.rCh) :
    dist (flowBox h 𝒜 a p v₁) (flowBox h 𝒜 a p v₂) ≤
      𝒜.CNorm * ‖v₁ - v₂‖ := by
  have hp_in : p ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hp_src : p ∈ (𝒜.chart a).source :=
    𝒜.midSet_sub_source a (𝒜.innerSet_sub_midSet a hp_in)
  have hm₁ : flowBox h 𝒜 a p v₁ ∈ 𝒜.midSet a := by
    rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₁0]
    exact ⟨𝒜.chart a p + v₁, 𝒜.add_mem_mid_of_inner hp_in hv₁r, rfl⟩
  have hm₂ : flowBox h 𝒜 a p v₂ ∈ 𝒜.midSet a := by
    rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₂0]
    exact ⟨𝒜.chart a p + v₂, 𝒜.add_mem_mid_of_inner hp_in hv₂r, rfl⟩
  have hc₁ : 𝒜.chart a (flowBox h 𝒜 a p v₁) = 𝒜.chart a p + v₁ := by
    rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₁0]
    exact (𝒜.chart a).right_inv
      (𝒜.closedBall_two_sub_target a (𝒜.add_mem_mid_of_inner hp_in hv₁r))
  have hc₂ : 𝒜.chart a (flowBox h 𝒜 a p v₂) = 𝒜.chart a p + v₂ := by
    rw [flowBox_of_timeForm_zero h 𝒜 hp hp_src hv₂0]
    exact (𝒜.chart a).right_inv
      (𝒜.closedBall_two_sub_target a (𝒜.add_mem_mid_of_inner hp_in hv₂r))
  have hb := (𝒜.dist_bounds_pts hm₁ hm₂).2
  rwa [hc₁, hc₂, add_sub_add_left_eq_sub] at hb

/-- Quantitative Lipschitz control for `transTimeShift` in the transverse coordinate `v`. -/
private lemma abs_transTimeShift_sub_le
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (Q : FlowShadowingParams h 𝒜 t₀ t₁)
    {a b : Fin 𝒜.L} {x z : M} {t Lsp : ℝ} {v₁ v₂ : E}
    (hx : x ∈ Λ) (ha : Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a)
    (hz : z ∈ Λ) (hb : Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b)
    (hv₁0 : chartTimeForm h 𝒜 a x v₁ = 0) (hv₂0 : chartTimeForm h 𝒜 a x v₂ = 0)
    (hv₁r : ‖v₁‖ ≤ 𝒜.rCh) (hv₂r : ‖v₂‖ ≤ 𝒜.rCh)
    (hLsp : 0 ≤ Lsp)
    (hφlip : dist (φ t (flowBox h 𝒜 a x v₁)) (φ t (flowBox h 𝒜 a x v₂)) ≤
      Lsp * dist (flowBox h 𝒜 a x v₁) (flowBox h 𝒜 a x v₂))
    (hball₁ : φ t (flowBox h 𝒜 a x v₁) ∈
      Metric.ball z (min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1))))
    (hball₂ : φ t (flowBox h 𝒜 a x v₂) ∈
      Metric.ball z (min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1)))) :
    |transTimeShift h 𝒜 Q.rBox a b x z t v₁ - transTimeShift h 𝒜 Q.rBox a b x z t v₂| ≤
      (2 * Q.BCh / 𝒜.cDist) * Lsp * 𝒜.CNorm * ‖v₁ - v₂‖ := by
  have hlip := (projToDisk_lipschitz_on_ball Q hz hb hball₁ hball₂).2.1
  have heq : transTimeShift h 𝒜 Q.rBox a b x z t v₁ -
      transTimeShift h 𝒜 Q.rBox a b x z t v₂ =
      -(timeToDisk h 𝒜 Q.rBox b z (φ t (flowBox h 𝒜 a x v₁)) -
        timeToDisk h 𝒜 Q.rBox b z (φ t (flowBox h 𝒜 a x v₂))) := by
    simp only [transTimeShift_eq, timeToDisk_eq]; ring
  rw [heq, abs_neg]
  have hd := dist_flowBox_le_of_timeForm_zero hx ha hv₁0 hv₂0 hv₁r hv₂r
  calc |timeToDisk h 𝒜 Q.rBox b z (φ t (flowBox h 𝒜 a x v₁)) -
          timeToDisk h 𝒜 Q.rBox b z (φ t (flowBox h 𝒜 a x v₂))|
      ≤ (2 * Q.BCh / 𝒜.cDist) *
          dist (φ t (flowBox h 𝒜 a x v₁)) (φ t (flowBox h 𝒜 a x v₂)) := hlip
    _ ≤ (2 * Q.BCh / 𝒜.cDist) *
          (Lsp * dist (flowBox h 𝒜 a x v₁) (flowBox h 𝒜 a x v₂)) :=
        mul_le_mul_of_nonneg_left hφlip (by positivity [Q.BCh_pos, 𝒜.cDist_pos])
    _ ≤ (2 * Q.BCh / 𝒜.cDist) * (Lsp * (𝒜.CNorm * ‖v₁ - v₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hLsp)
          (by positivity [Q.BCh_pos, 𝒜.cDist_pos])
    _ = (2 * Q.BCh / 𝒜.cDist) * Lsp * 𝒜.CNorm * ‖v₁ - v₂‖ := by ring

/-- **Linear Shadowing Bound**: along any `γ`-pseudo-orbit with `γ ≤ Q.δSh` and
`Lsp * γ < δProj(Q)`, the unique shadowing coordinate `v`, metric displacement, and step time
shift are bounded linearly in `γ`. -/
public theorem FlowShadowingParams.shadow_norm_le_of_jump
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (Q : FlowShadowingParams h 𝒜 t₀ t₁)
    {Lsp γ : ℝ} (hLsp1 : 1 ≤ Lsp) (hγ0 : 0 ≤ γ) (hγSh : γ ≤ Q.δSh)
    (hγProj : Lsp * γ < min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1)))
    (hLipBack : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (φ (-t) x) (φ (-t) y) ≤ Lsp * dist x y)
    {x : ℤ → M} {a : ℤ → Fin 𝒜.L} {t : ℤ → ℝ} {v : ℤ → E}
    (hx : ∀ n, x n ∈ Λ)
    (ha : ∀ n, Metric.ball (x n) 𝒜.δAt ⊆ 𝒜.innerSet (a n))
    (ht : ∀ n, t n ∈ Set.Icc t₀ t₁)
    (hjump : ∀ n, dist (φ (t n) (x n)) (x (n + 1)) ≤ γ)
    (hv_mem : ∀ n, chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 ∧
      chartAdapH h 𝒜 Q.μ Q.T (a n) (x n) (v n) ≤ Q.ρH)
    (hv_step : ∀ n, transStep h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n) =
      v (n + 1)) :
    let C0 : ℝ := Q.CE * (2 * Q.BCh / 𝒜.cDist) * Lsp
    let CshE : ℝ := C0 / (Q.cE * (1 - Q.θ))
    ∀ n : ℤ,
      chartAdapH h 𝒜 Q.μ Q.T (a n) (x n) (v n) ≤ (C0 / (1 - Q.θ)) * γ ∧
      ‖v n‖ ≤ CshE * γ ∧
      dist (flowBox h 𝒜 (a n) (x n) (v n)) (x n) ≤ (𝒜.CNorm * CshE) * γ ∧
      |transTimeShift h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n)| ≤
        Q.Cs * (CshE + 1) * γ := by
  intro C0 CshE
  have hLsp_pos : 0 < Lsp := lt_of_lt_of_le one_pos hLsp1
  have hCE_pos : 0 < Q.CE := Q.cE_pos.trans_le Q.cE_le_CE
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have h1θ_pos : 0 < 1 - Q.θ := by linarith [Q.θ_lt_one]
  have hδProj_pos : 0 < min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1)) :=
    lt_of_le_of_lt (mul_nonneg hLsp_pos.le hγ0) hγProj
  have hmid : ∀ n, x n ∈ 𝒜.midSet (a n) := fun n ↦
    𝒜.innerSet_sub_midSet (a n) (ha n (Metric.mem_ball_self 𝒜.δAt_pos))
  have hsrc : ∀ n, x n ∈ (𝒜.chart (a n)).source := fun n ↦
    𝒜.midSet_sub_source (a n) (hmid n)
  have hO : ∀ n, x n ∈ 𝒜.outerSet (a n) := fun n ↦ 𝒜.midSet_sub_outerSet (a n) (hmid n)
  have hself : ∀ n : ℤ, diskCoord h 𝒜 Q.rBox (a n) (x n) (x n) = 0 := fun n ↦ by
    have hpr := (projToDisk_flow_flowBox Q (hx n) (ha n) (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [Q.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [Q.rBox_pos])).1
    rwa [flowBox_zero h 𝒜 (hsrc n), h.1.zero_apply] at hpr
  have hP0_bd : ∀ n : ℤ,
      chartAdapS h 𝒜 Q.μ Q.T (a (n + 1)) (x (n + 1))
        (transStep h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) 0) ≤
        C0 * γ := fun n ↦ by
    have hdist : dist (φ (t n) (x n)) (x (n + 1)) ≤ Lsp * γ :=
      (hjump n).trans (le_mul_of_one_le_left hγ0 hLsp1)
    have hlip := (projToDisk_lipschitz_on_ball Q (hx (n + 1)) (ha (n + 1))
      (by rw [Metric.mem_ball]; exact hdist.trans_lt hγProj)
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself (n + 1), sub_zero] at hlip
    have hts : transStep h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) 0 =
        diskCoord h 𝒜 Q.rBox (a (n + 1)) (x (n + 1)) (φ (t n) (x n)) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc n), diskCoord_eq]
    rw [hts]
    calc chartAdapS h 𝒜 Q.μ Q.T (a (n + 1)) (x (n + 1)) _
        ≤ Q.CE * ‖diskCoord h 𝒜 Q.rBox (a (n + 1)) (x (n + 1)) (φ (t n) (x n))‖ :=
          (le_max_left _ _).trans ((Q.norm_bounds (a (n + 1)) (x (n + 1)) (hx (n + 1))
            (hO (n + 1))).2.1 _)
      _ ≤ Q.CE * ((2 * Q.BCh / 𝒜.cDist) * (Lsp * γ)) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hdist
              (by positivity [Q.BCh_pos, 𝒜.cDist_pos])))
            hCE_pos.le
      _ = C0 * γ := by dsimp only [C0]; ring
  have hQ0_bd : ∀ n : ℤ,
      chartAdapU h 𝒜 Q.μ Q.T (a n) (x n)
        (transStep h 𝒜 Q.rBox (a (n + 1)) (a n) (x (n + 1)) (x n) (-t n) 0) ≤
        C0 * γ := fun n ↦ by
    have hdist : dist (φ (-t n) (x (n + 1))) (x n) ≤ Lsp * γ := by
      have h1 : x n = φ (-t n) (φ (t n) (x n)) := by
        rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
      conv_lhs => rw [h1]
      rw [dist_comm (φ (-t n) (x (n + 1)))]
      exact (hLipBack (t n) (ht n) _ (h.mem_of_flow (t n) (hx n)) _ (hx (n + 1))).trans
        (mul_le_mul_of_nonneg_left (hjump n) hLsp_pos.le)
    have hlip := (projToDisk_lipschitz_on_ball Q (hx n) (ha n)
      (by rw [Metric.mem_ball]; exact hdist.trans_lt hγProj)
      (Metric.mem_ball_self hδProj_pos)).1
    rw [hself n, sub_zero] at hlip
    have hts : transStep h 𝒜 Q.rBox (a (n + 1)) (a n) (x (n + 1)) (x n) (-t n) 0 =
        diskCoord h 𝒜 Q.rBox (a n) (x n) (φ (-t n) (x (n + 1))) := by
      rw [transStep_eq, flowBox_zero h 𝒜 (hsrc (n + 1)), diskCoord_eq]
    rw [hts]
    calc chartAdapU h 𝒜 Q.μ Q.T (a n) (x n) _
        ≤ Q.CE * ‖diskCoord h 𝒜 Q.rBox (a n) (x n) (φ (-t n) (x (n + 1)))‖ :=
          (le_max_right _ _).trans ((Q.norm_bounds (a n) (x n) (hx n) (hO n)).2.1 _)
      _ ≤ Q.CE * ((2 * Q.BCh / 𝒜.cDist) * (Lsp * γ)) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hdist
              (by positivity [Q.BCh_pos, 𝒜.cDist_pos])))
            hCE_pos.le
      _ = C0 * γ := by dsimp only [C0]; ring
  let H : ℤ → ℝ := fun n ↦ chartAdapH h 𝒜 Q.μ Q.T (a n) (x n) (v n)
  have hBdd : BddAbove (Set.range H) := ⟨Q.ρH, by rintro _ ⟨n, rfl⟩; exact (hv_mem n).2⟩
  let Msup : ℝ := ⨆ n : ℤ, H n
  have hH_le_M : ∀ n : ℤ, H n ≤ Msup := fun n ↦ le_ciSup hBdd n
  have hH_step : ∀ n : ℤ, H n ≤ Q.θ * Msup + C0 * γ := fun n ↦ by
    refine max_le ?_ ?_
    · have hj1 : dist (φ (t (n - 1)) (x (n - 1))) (x n) ≤ γ := by
        simpa [sub_add_cancel] using hjump (n - 1)
      have hsp := Q.step_props (a (n - 1)) (a n) (x (n - 1)) (x n) (t (n - 1))
        (hx (n - 1)) (ha (n - 1)) (hx n) (ha n) (ht (n - 1)) (hj1.trans hγSh)
      let P0 := transStep h 𝒜 Q.rBox (a (n - 1)) (a n) (x (n - 1)) (x n) (t (n - 1)) 0
      have htri : chartAdapS h 𝒜 Q.μ Q.T (a n) (x n) (v n) ≤
          chartAdapS h 𝒜 Q.μ Q.T (a n) (x n) (v n - P0) +
          chartAdapS h 𝒜 Q.μ Q.T (a n) (x n) P0 := by
        have := chartAdapS_add_le h 𝒜 Q.μ Q.T_pos.le (a n) (x n) (v n - P0) P0
        rwa [sub_add_cancel] at this
      have hc := hsp.2.2.1 (v (n - 1)) 0 (hv_mem (n - 1)).1 (hv_mem (n - 1)).2
        (map_zero _) (by simp [Q.ρH_pos.le])
      have hvst : transStep h 𝒜 Q.rBox (a (n - 1)) (a n) (x (n - 1)) (x n) (t (n - 1))
          (v (n - 1)) = v n := by simpa [sub_add_cancel] using hv_step (n - 1)
      rw [hvst, sub_zero] at hc
      have hp0 : chartAdapS h 𝒜 Q.μ Q.T (a n) (x n) P0 ≤ C0 * γ := by
        simpa [P0, sub_add_cancel] using hP0_bd (n - 1)
      have hM := mul_le_mul_of_nonneg_left (hH_le_M (n - 1)) Q.θ_pos.le
      linarith
    · have hsp := Q.step_props (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
        (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) ((hjump n).trans hγSh)
      let Q0 := transStep h 𝒜 Q.rBox (a (n + 1)) (a n) (x (n + 1)) (x n) (-t n) 0
      have htri : chartAdapU h 𝒜 Q.μ Q.T (a n) (x n) (v n) ≤
          chartAdapU h 𝒜 Q.μ Q.T (a n) (x n) (v n - Q0) +
          chartAdapU h 𝒜 Q.μ Q.T (a n) (x n) Q0 := by
        have := chartAdapU_add_le h 𝒜 Q.μ Q.T_pos.le (a n) (x n) (v n - Q0) Q0
        rwa [sub_add_cancel] at this
      have hbv : transStep h 𝒜 Q.rBox (a (n + 1)) (a n) (x (n + 1)) (x n) (-t n) (v (n + 1)) =
          v n := by
        rw [← hv_step n]; exact (hsp.1 (v n) (hv_mem n).1 (hv_mem n).2).2.1
      have hc := hsp.2.2.2 (v (n + 1)) 0 (hv_mem (n + 1)).1 (hv_mem (n + 1)).2
        (map_zero _) (by simp [Q.ρH_pos.le])
      rw [hbv, sub_zero] at hc
      have hM := mul_le_mul_of_nonneg_left (hH_le_M (n + 1)) Q.θ_pos.le
      linarith [hQ0_bd n]
  have hM_le : Msup ≤ (C0 / (1 - Q.θ)) * γ := by
    have h1 : Msup ≤ Q.θ * Msup + C0 * γ := ciSup_le hH_step
    rw [div_mul_eq_mul_div, le_div_iff₀' h1θ_pos]
    linarith
  intro n
  have hHn : chartAdapH h 𝒜 Q.μ Q.T (a n) (x n) (v n) ≤ (C0 / (1 - Q.θ)) * γ :=
    (hH_le_M n).trans hM_le
  have hvn : ‖v n‖ ≤ CshE * γ := by
    have hlo := (Q.norm_bounds (a n) (x n) (hx n) (hO n)).1 (v n) (hv_mem n).1
    have h1 : ‖v n‖ ≤ chartAdapH h 𝒜 Q.μ Q.T (a n) (x n) (v n) / Q.cE :=
      (le_div_iff₀' Q.cE_pos).mpr hlo
    calc ‖v n‖ ≤ ((C0 / (1 - Q.θ)) * γ) / Q.cE :=
          h1.trans (div_le_div_of_nonneg_right hHn Q.cE_pos.le)
      _ = CshE * γ := by dsimp only [CshE]; field_simp [Q.cE_pos.ne', h1θ_pos.ne']
  have hvn_rCh : ‖v n‖ ≤ 𝒜.rCh := by
    have hlo := (Q.norm_bounds (a n) (x n) (hx n) (hO n)).1 (v n) (hv_mem n).1
    have h1 : ‖v n‖ ≤ Q.ρH / Q.cE :=
      (le_div_iff₀' Q.cE_pos).mpr (hlo.trans (hv_mem n).2)
    exact h1.trans (Q.ρE_le_rBox.trans (by linarith [Q.rBox_pos, Q.rBox_le_rCh]))
  have hdist : dist (flowBox h 𝒜 (a n) (x n) (v n)) (x n) ≤ (𝒜.CNorm * CshE) * γ := by
    have h1 := dist_flowBox_le_of_timeForm_zero (hx n) (ha n) (hv_mem n).1 (map_zero _)
      hvn_rCh (by rw [norm_zero]; exact 𝒜.rCh_pos.le)
    rw [flowBox_zero h 𝒜 (hsrc n), sub_zero] at h1
    calc dist (flowBox h 𝒜 (a n) (x n) (v n)) (x n) ≤ 𝒜.CNorm * ‖v n‖ := h1
      _ ≤ 𝒜.CNorm * (CshE * γ) := mul_le_mul_of_nonneg_left hvn hCNorm_pos.le
      _ = (𝒜.CNorm * CshE) * γ := by ring
  have hshift : |transTimeShift h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n)| ≤
      Q.Cs * (CshE + 1) * γ := by
    have hsp := Q.step_props (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
      (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) ((hjump n).trans hγSh)
    have hs := (hsp.1 (v n) (hv_mem n).1 (hv_mem n).2).2.2.1
    calc |transTimeShift h 𝒜 Q.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n)|
        ≤ Q.Cs * (‖v n‖ + dist (φ (t n) (x n)) (x (n + 1))) := hs
      _ ≤ Q.Cs * (CshE * γ + γ) :=
          mul_le_mul_of_nonneg_left (add_le_add hvn (hjump n)) Q.Cs_pos.le
      _ = Q.Cs * (CshE + 1) * γ := by ring
  exact ⟨hHn, hvn, hdist, hshift⟩

end LinearShadowing

/-! ### 2. SFT Splicing and Fixed Small-Step Shadowing Cover -/

section StepShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Bi-infinite SFT splicing of `w` and `η` sharing symbol `0`: matches `w` on `n ≥ 0` and
`η` on `n ≤ 0`. -/
@[expose] public def spliceMarkov {A : Type*} {T : A → A → Prop}
    (w η : TwoSidedMarkovSpace T) (h0 : w.1 0 = η.1 0) : TwoSidedMarkovSpace T :=
  ⟨fun n ↦ if 0 ≤ n then w.1 n else η.1 n, fun n ↦ by
    by_cases hnn : 0 ≤ n
    · have h1 : 0 ≤ n + 1 := by omega
      simp only [hnn, h1, ↓reduceIte]
      exact w.2 n
    · by_cases hm1 : n = -1
      · subst hm1
        simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, neg_add_cancel, le_rfl, ↓reduceIte, h0]
        simpa using η.2 (-1)
      · have h1 : ¬ (0 ≤ n + 1) := by omega
        simp only [hnn, h1, ↓reduceIte]
        exact η.2 n⟩

@[simp] public lemma spliceMarkov_apply {A : Type*} {T : A → A → Prop}
    (w η : TwoSidedMarkovSpace T) (h0 : w.1 0 = η.1 0) (n : ℤ) :
    (spliceMarkov w η h0).1 n = if 0 ≤ n then w.1 n else η.1 n := rfl

public lemma spliceMarkov_apply_nonneg {A : Type*} {T : A → A → Prop}
    (w η : TwoSidedMarkovSpace T) (h0 : w.1 0 = η.1 0) {n : ℤ} (hn : 0 ≤ n) :
    (spliceMarkov w η h0).1 n = w.1 n := by
  simp [hn]

public lemma spliceMarkov_apply_nonpos {A : Type*} {T : A → A → Prop}
    (w η : TwoSidedMarkovSpace T) (h0 : w.1 0 = η.1 0) {n : ℤ} (hn : n ≤ 0) :
    (spliceMarkov w η h0).1 n = η.1 n := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · simp [show ¬ (0 ≤ n) by omega]
  · simp [h0]

/-- Finite fixed small-step (`tStep = 𝒟.τD / 8`) SFT shadowing cover of `Λ` adapted to a
cross-section family `𝒟`, with exact local-bracket splicing and negligible drift over `nMax`
steps. -/
public structure StepShadowCover
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (𝒟 : CrossSectionFamily B) where
  /-- Fixed small shadowing step time `𝒟.τD / 8`. -/
  tStep : ℝ
  /-- Upper step-count bound covering `[0, 𝒟.α]`. -/
  nMax : ℕ
  /-- Number of finite-net shadowing centers. -/
  q : ℕ
  /-- Finite-net centers in `Λ`. -/
  center : Fin q → M
  /-- Chart index covering each center. -/
  chartIdx : Fin q → Fin 𝒜.L
  /-- SFT admissibility relation between centers. -/
  adj : Fin q → Fin q → Prop
  /-- Shadowing map `θ : Σ_adj → Λ`. -/
  shadow : TwoSidedMarkovSpace adj → M
  /-- Single-step flow time `stepTime w` from `shadow w` to `shadow (σ w)`. -/
  stepTime : TwoSidedMarkovSpace adj → ℝ
  /-- Metric radius of each shadowing rectangle `R_i`. -/
  rSh : ℝ
  /-- Uniform bound on step-time deviation `|stepTime w - tStep|` and covering shift. -/
  epsS : ℝ
  /-- Uniform bound `(4 * P.BCh * B.Lsp / 𝒜.cDist) * rSh` on projection spread. -/
  epsProj : ℝ
  tStep_eq : tStep = 𝒟.τD / 8
  nMax_ge : 𝒟.α / tStep + 2 ≤ (nMax : ℝ)
  center_mem : ∀ i, center i ∈ Λ
  chart_cover : ∀ i, Metric.ball (center i) 𝒜.δAt ⊆ 𝒜.innerSet (chartIdx i)
  rSh_pos : 0 < rSh
  epsS_pos : 0 < epsS
  epsProj_pos : 0 < epsProj
  epsProj_eq : epsProj = (4 * P.BCh * B.Lsp / 𝒜.cDist) * rSh
  drift_small : 2 * epsProj + 2 * (nMax : ℝ) * epsS < tStep / 10
  rSh_small_br : 2 * B.Lsp * rSh ≤ min (B.ρBrInner / 4) (B.δProj / 4)
  rSh_small_rad : ∀ k : Fin 𝒟.count, epsProj ≤ 𝒟.rad k / (8 * bracketFac B)
  shadow_mem : ∀ w, shadow w ∈ Λ
  shadow_dist : ∀ w, dist (shadow w) (center (w.1 0)) ≤ rSh
  shadow_continuous : Continuous shadow
  shadow_shift : ∀ w, shadow (twoSidedMarkovShift adj w) = φ (stepTime w) (shadow w)
  stepTime_close : ∀ w, |stepTime w - tStep| ≤ epsS
  cover_Lambda : ∀ y ∈ Λ, ∃ w : TwoSidedMarkovSpace adj, ∃ s : ℝ,
    |s| ≤ epsS ∧ φ s (shadow w) = y
  shadow_splice : ∀ (w η : TwoSidedMarkovSpace adj) (h0 : w.1 0 = η.1 0),
    shadow (spliceMarkov w η h0) =
      flowBracket P (chartIdx (w.1 0)) (center (w.1 0)) (shadow w) (shadow η)

private lemma tsum_geom_abs_le {f : ℕ → ℝ} {θ B0 : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hf : ∀ k : ℕ, |f k| ≤ B0 * θ ^ k) :
    Summable f ∧ |∑' k : ℕ, f k| ≤ B0 / (1 - θ) ∧
      ∀ n : ℕ, |∑' k : ℕ, f (n + k)| ≤ (B0 / (1 - θ)) * θ ^ n := by
  have hgeom : Summable (fun k : ℕ ↦ B0 * θ ^ k) :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_left B0
  have hsum : Summable f :=
    Summable.of_norm_bounded hgeom (fun k ↦ by simpa only [Real.norm_eq_abs] using hf k)
  have htail : ∀ n : ℕ, |∑' k : ℕ, f (n + k)| ≤ (B0 / (1 - θ)) * θ ^ n := fun n ↦ by
    have hsn : Summable (fun k : ℕ ↦ f (n + k)) := hsum.comp_injective (add_right_injective n)
    have hgn : Summable (fun k : ℕ ↦ (B0 * θ ^ n) * θ ^ k) :=
      (summable_geometric_of_lt_one hθ0.le hθ1).mul_left (B0 * θ ^ n)
    have h1 : ‖∑' k : ℕ, f (n + k)‖ ≤ ∑' k : ℕ, ‖f (n + k)‖ :=
      norm_tsum_le_tsum_norm hsn.norm
    have h2 : ∑' k : ℕ, ‖f (n + k)‖ ≤ ∑' k : ℕ, (B0 * θ ^ n) * θ ^ k :=
      hsn.norm.tsum_le_tsum (fun k ↦ by
        rw [Real.norm_eq_abs, mul_assoc, ← pow_add]
        exact hf (n + k)) hgn
    rw [Real.norm_eq_abs] at h1
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1] at h2
    calc |∑' k : ℕ, f (n + k)| ≤ (B0 * θ ^ n) * (1 - θ)⁻¹ := h1.trans h2
      _ = (B0 / (1 - θ)) * θ ^ n := by ring
  refine ⟨hsum, ?_, htail⟩
  simpa only [zero_add, pow_zero, mul_one] using htail 0

private lemma exists_nat_step_interval {step : ℕ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hlo : ∀ k, t₀ / 2 ≤ step k)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, (∑ k ∈ Finset.range n, step k) ≤ t ∧
      t ≤ (∑ k ∈ Finset.range (n + 1), step k) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, step k
  have hS_ge : ∀ n : ℕ, (n : ℝ) * (t₀ / 2) ≤ S n := fun n ↦ by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      simp only [S, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      linarith [hlo n]
  let N : ℕ := ⌈t / (t₀ / 2)⌉₊ + 1
  have hSN : t < S N := by
    have h1 : t / (t₀ / 2) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (t / (t₀ / 2))]
    have h2 : t < (N : ℝ) * (t₀ / 2) := (div_lt_iff₀ (half_pos ht₀)).mp h1
    exact h2.trans_le (hS_ge N)
  let F : Finset ℕ := (Finset.range (N + 1)).filter (fun n ↦ S n ≤ t)
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simp [S, ht]⟩⟩
  let n : ℕ := F.max' hFne
  have hn_mem : n ∈ F := Finset.max'_mem F hFne
  have hn_lt : n < N := by
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn_mem).1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hSn : S n ≤ t := (Finset.mem_filter.mp hn_mem).2
      rw [heq] at hSn
      linarith
  refine ⟨n, (Finset.mem_filter.mp hn_mem).2, ?_⟩
  by_contra hlt
  have hmem1 : n + 1 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), le_of_not_ge hlt⟩
  have hle1 : n + 1 ≤ n := Finset.le_max' F (n + 1) hmem1
  omega

/-- Auxiliary finite-net shadowing bundle used to modularize `exists_stepShadowCover`. -/
private structure StepShadowNet
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (𝒟 : CrossSectionFamily B) where
  t₀ : ℝ
  Q : FlowShadowingParams h 𝒜 t₀ t₀
  δProjQ : ℝ
  C0 : ℝ
  CshE : ℝ
  CshT : ℝ
  Cdt : ℝ
  Cme : ℝ
  CbrT : ℝ
  CbrD : ℝ
  δ : ℝ
  γ : ℝ
  rShE : ℝ
  rSh : ℝ
  epsS : ℝ
  q : ℕ
  p : Fin q → M
  a : Fin q → Fin 𝒜.L
  adj : Fin q → Fin q → Prop
  vCoord : TwoSidedMarkovSpace adj → ℤ → E
  shadow : TwoSidedMarkovSpace adj → M
  stepTime : TwoSidedMarkovSpace adj → ℝ
  ht₀_pos : 0 < t₀
  ht₀_le1 : t₀ ≤ 1
  ht₀_two_le1 : 2 * t₀ ≤ 1
  hδProjQ_eq : δProjQ = min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1))
  hδProjQ_pos : 0 < δProjQ
  hCshE_pos : 0 < CshE
  hCdt_eq : Cdt = (2 * Q.BCh / 𝒜.cDist) * B.Lsp * 𝒜.CNorm
  hCdt_pos : 0 < Cdt
  hCme_eq : Cme = (2 * Q.CE / Q.cE) * CshE
  hCme_pos : 0 < Cme
  hCbrT_eq : CbrT = Cdt * Cme / (1 - Q.θ)
  hCbrD_eq : CbrD = B.Lsp * (B.Ltm * Cdt / (1 - Q.θ) + 𝒜.CNorm) * Cme
  hδ_pos : 0 < δ
  hγ_eq : γ = δ / (B.Lsp + 1)
  hγ_pos : 0 < γ
  hγ_le_δ : γ ≤ δ
  hrShE_eq : rShE = CshE * δ
  hepsS_eq : epsS = CshT * δ
  hCshT_eq : CshT = Q.Cs * (CshE + 1) + 2 * Q.BCh / 𝒜.cDist
  heps_half : epsS ≤ t₀ / 2
  hδ_Sh : δ ≤ Q.δSh
  hδ_ball_step : B.Lsp * rSh + δ < δProjQ
  hδ_LspProj : B.Lsp * δ < δProjQ
  hrShE_rBox : rShE ≤ min (Q.rBox / 4) (P.rBox / 4)
  hγ_ρH : Q.CE * (2 * Q.BCh / 𝒜.cDist) * γ ≤ Q.ρH
  hγ_time : (4 * Q.BCh / 𝒜.cDist) * γ ≤ Q.rBox / (4 * max Q.BCh 1)
  hbrT_le : CbrT * δ ≤ min (B.δT / 2) (1 / 2)
  hbrD_le : CbrD * δ ≤ B.δSep / 4
  hrSh_sep : rSh ≤ min (B.δSep / 4) B.ρBr
  hpΛ : ∀ i, p i ∈ Λ
  hnet : ∀ y ∈ Λ, ∃ i, dist y (p i) < γ
  ha : ∀ i, Metric.ball (p i) 𝒜.δAt ⊆ 𝒜.innerSet (a i)
  hadj_eq : ∀ i j, adj i j ↔ dist (φ t₀ (p i)) (p j) ≤ δ
  hv_spec : ∀ w : TwoSidedMarkovSpace adj,
    (∀ n, chartTimeForm h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n) = 0 ∧
      chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (vCoord w n) ≤ Q.ρH) ∧
    (∀ n, transStep h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
      (p (w.1 (n + 1))) t₀ (vCoord w n) = vCoord w (n + 1))
  hv_uniq : ∀ (w : TwoSidedMarkovSpace adj) (u : ℤ → E),
    (∀ n, chartTimeForm h 𝒜 (a (w.1 n)) (p (w.1 n)) (u n) = 0 ∧
      chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (u n) ≤ Q.ρH) →
    (∀ n, transStep h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
      (p (w.1 (n + 1))) t₀ (u n) = u (n + 1)) →
    u = vCoord w
  hv_lin : ∀ (w : TwoSidedMarkovSpace adj) (n : ℤ),
    chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (vCoord w n) ≤ (C0 / (1 - Q.θ)) * δ ∧
    ‖vCoord w n‖ ≤ rShE ∧
    dist (flowBox h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n)) (p (w.1 n)) ≤ rSh ∧
    |transTimeShift h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
      (p (w.1 (n + 1))) t₀ (vCoord w n)| ≤ Q.Cs * (CshE + 1) * δ
  hv_Λ : ∀ (w : TwoSidedMarkovSpace adj) (n : ℤ),
    flowBox h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n) ∈ Λ
  hshadow_eq : ∀ w, shadow w = flowBox h 𝒜 (a (w.1 0)) (p (w.1 0)) (vCoord w 0)
  hstepTime_eq : ∀ w, stepTime w = t₀ - transTimeShift h 𝒜 Q.rBox
    (a (w.1 0)) (a (w.1 1)) (p (w.1 0)) (p (w.1 1)) t₀ (vCoord w 0)
  hshadow_shift : ∀ w, shadow (twoSidedMarkovShift adj w) = φ (stepTime w) (shadow w)
  hstep_close : ∀ w, |stepTime w - t₀| ≤ epsS

private lemma StepShadowNet.vr_le_rCh
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    {𝒟 : CrossSectionFamily B} (𝒩 : StepShadowNet 𝒟)
    (w : TwoSidedMarkovSpace 𝒩.adj) (n : ℤ) :
    ‖𝒩.vCoord w n‖ ≤ 𝒜.rCh :=
  (𝒩.hv_lin w n).2.1.trans ((𝒩.hrShE_rBox.trans (min_le_left _ _)).trans
    (by linarith [𝒩.Q.rBox_pos, 𝒩.Q.rBox_le_rCh]))

private lemma StepShadowNet.vc_zpow
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    {𝒟 : CrossSectionFamily B} (𝒩 : StepShadowNet 𝒟)
    (ζ : TwoSidedMarkovSpace 𝒩.adj) (m j : ℤ) :
    𝒩.vCoord ((twoSidedMarkovShift 𝒩.adj ^ m) ζ) j = 𝒩.vCoord ζ (j + m) := by
  have heq : (fun l : ℤ ↦ 𝒩.vCoord ζ (l + m)) =
      𝒩.vCoord ((twoSidedMarkovShift 𝒩.adj ^ m) ζ) :=
    𝒩.hv_uniq _ _
      (fun l ↦ by
        simpa only [twoSidedMarkovShift_zpow_coe_apply] using (𝒩.hv_spec ζ).1 (l + m))
      (fun l ↦ by
        simpa only [twoSidedMarkovShift_zpow_coe_apply, add_right_comm] using
          (𝒩.hv_spec ζ).2 (l + m))
  exact (congrFun heq j).symm

private lemma StepShadowNet.shadow_continuous
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    {𝒟 : CrossSectionFamily B} (𝒩 : StepShadowNet 𝒟) :
    Continuous 𝒩.shadow := by
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff']
  intro ε hε
  let Ksep : ℝ := 2 * 𝒜.CNorm * 𝒩.Q.ρH / 𝒩.Q.cE
  have hKsep_pos : 0 < Ksep := by positivity [hCNorm_pos, 𝒩.Q.ρH_pos, 𝒩.Q.cE_pos]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hKsep_pos) 𝒩.Q.θ_lt_one
  have hKN : Ksep * 𝒩.Q.θ ^ N < ε := by
    calc Ksep * 𝒩.Q.θ ^ N < Ksep * (ε / Ksep) := mul_lt_mul_of_pos_left hN hKsep_pos
      _ = ε := mul_div_cancel₀ ε hKsep_pos.ne'
  let U : Set (TwoSidedMarkovSpace 𝒩.adj) :=
    ⋂ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      {η : TwoSidedMarkovSpace 𝒩.adj | η.1 k = w.1 k}
  have hUo : IsOpen U := isOpen_biInter_finset fun k _ ↦ by
    change IsOpen (((fun f : ℤ → Fin 𝒩.q ↦ f k) ∘ Subtype.val) ⁻¹' {w.1 k})
    exact (isOpen_discrete {w.1 k}).preimage ((continuous_apply k).comp continuous_subtype_val)
  have hwU : w ∈ U := Set.mem_iInter₂.mpr fun _ _ ↦ rfl
  refine Filter.eventually_of_mem (hUo.mem_nhds hwU) fun η hηU ↦ ?_
  have hag : ∀ k : ℤ, |k| ≤ (N : ℤ) → η.1 k = w.1 k := fun k hk ↦
    Set.mem_iInter₂.mp hηU k (Finset.mem_Icc.mpr (abs_le.mp hk))
  have hsep := 𝒩.Q.two_sided_exp_sep (N := N) (x := fun k ↦ 𝒩.p (w.1 k))
    (a := fun k ↦ 𝒩.a (w.1 k)) (t := fun _ ↦ 𝒩.t₀) (v := 𝒩.vCoord η)
    (w := 𝒩.vCoord w) (fun k _ ↦ 𝒩.hpΛ (w.1 k)) (fun k _ ↦ 𝒩.ha (w.1 k))
    (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun k _ _ ↦ ((𝒩.hadj_eq _ _).mp (w.2 k)).trans 𝒩.hδ_Sh)
    (fun k hk ↦ by rw [← hag k hk]; exact (𝒩.hv_spec η).1 k)
    (fun k _ ↦ (𝒩.hv_spec w).1 k)
    (fun k hklo hkhi ↦ by
      have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨hklo, hkhi.le⟩
      have hk1 : |k + 1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      rw [← hag k hk, ← hag (k + 1) hk1]; exact (𝒩.hv_spec η).2 k)
    (fun k _ _ ↦ (𝒩.hv_spec w).2 k)
  have h0eq : η.1 0 = w.1 0 := hag 0 (by simp)
  have hO0 : 𝒩.p (w.1 0) ∈ 𝒜.outerSet (𝒩.a (w.1 0)) :=
    𝒜.midSet_sub_outerSet _
      (𝒜.innerSet_sub_midSet _ (𝒩.ha (w.1 0) (Metric.mem_ball_self 𝒜.δAt_pos)))
  have htf0 : chartTimeForm h 𝒜 (𝒩.a (w.1 0)) (𝒩.p (w.1 0))
      (𝒩.vCoord η 0 - 𝒩.vCoord w 0) = 0 := by
    have hη0 : chartTimeForm h 𝒜 (𝒩.a (w.1 0)) (𝒩.p (w.1 0)) (𝒩.vCoord η 0) = 0 := by
      rw [← h0eq]; exact ((𝒩.hv_spec η).1 0).1
    rw [map_sub, hη0, ((𝒩.hv_spec w).1 0).1, sub_self]
  have hnorm : ‖𝒩.vCoord η 0 - 𝒩.vCoord w 0‖ ≤
      (2 * 𝒩.Q.ρH / 𝒩.Q.cE) * 𝒩.Q.θ ^ N := by
    have hlo := (𝒩.Q.norm_bounds (𝒩.a (w.1 0)) (𝒩.p (w.1 0)) (𝒩.hpΛ _) hO0).1 _ htf0
    have h1 : 𝒩.Q.cE * ‖𝒩.vCoord η 0 - 𝒩.vCoord w 0‖ ≤
        𝒩.Q.θ ^ N * (2 * 𝒩.Q.ρH) := hlo.trans hsep
    rw [show (2 * 𝒩.Q.ρH / 𝒩.Q.cE) * 𝒩.Q.θ ^ N =
        (𝒩.Q.θ ^ N * (2 * 𝒩.Q.ρH)) / 𝒩.Q.cE by ring]
    exact (le_div_iff₀' 𝒩.Q.cE_pos).mpr h1
  have hd : dist (𝒩.shadow η) (𝒩.shadow w) ≤
      𝒜.CNorm * ‖𝒩.vCoord η 0 - 𝒩.vCoord w 0‖ := by
    rw [𝒩.hshadow_eq η, 𝒩.hshadow_eq w, h0eq]
    exact dist_flowBox_le_of_timeForm_zero (𝒩.hpΛ _) (𝒩.ha _)
      (by rw [← h0eq]; exact ((𝒩.hv_spec η).1 0).1) ((𝒩.hv_spec w).1 0).1
      (𝒩.vr_le_rCh η 0) (𝒩.vr_le_rCh w 0)
  calc dist (𝒩.shadow η) (𝒩.shadow w)
      ≤ 𝒜.CNorm * ((2 * 𝒩.Q.ρH / 𝒩.Q.cE) * 𝒩.Q.θ ^ N) :=
        hd.trans (mul_le_mul_of_nonneg_left hnorm hCNorm_pos.le)
    _ = Ksep * 𝒩.Q.θ ^ N := by dsimp only [Ksep]; ring
    _ < ε := hKN

private lemma StepShadowNet.cover_Lambda
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    {𝒟 : CrossSectionFamily B} (𝒩 : StepShadowNet 𝒟) :
    ∀ y ∈ Λ, ∃ w : TwoSidedMarkovSpace 𝒩.adj,
      ∃ s : ℝ, |s| ≤ 𝒩.epsS ∧ φ s (𝒩.shadow w) = y := by
  have hCE_pos : 0 < 𝒩.Q.CE := 𝒩.Q.cE_pos.trans_le 𝒩.Q.cE_le_CE
  intro y hy
  have hex_i : ∀ n : ℤ, ∃ i : Fin 𝒩.q,
      dist (φ ((n : ℝ) * 𝒩.t₀) y) (𝒩.p i) < 𝒩.γ :=
    fun n ↦ 𝒩.hnet _ (h.mem_of_flow _ hy)
  choose idx hidx using hex_i
  have hadm : IsTwoSidedMarkovAdmissible 𝒩.adj idx := fun n ↦ by
    rw [𝒩.hadj_eq]
    have h1 : φ 𝒩.t₀ (φ ((n : ℝ) * 𝒩.t₀) y) =
        φ (((n + 1 : ℤ) : ℝ) * 𝒩.t₀) y := by
      rw [← h.1.add_apply, show 𝒩.t₀ + (n : ℝ) * 𝒩.t₀ =
        ((n + 1 : ℤ) : ℝ) * 𝒩.t₀ by push_cast; ring]
    have hlip := B.flow_space_lip 𝒩.t₀ ⟨by linarith [𝒩.ht₀_pos], 𝒩.ht₀_le1⟩
      (𝒩.p (idx n)) (𝒩.hpΛ (idx n)) (φ ((n : ℝ) * 𝒩.t₀) y) (h.mem_of_flow _ hy)
    calc dist (φ 𝒩.t₀ (𝒩.p (idx n))) (𝒩.p (idx (n + 1)))
        ≤ dist (φ 𝒩.t₀ (𝒩.p (idx n))) (φ 𝒩.t₀ (φ ((n : ℝ) * 𝒩.t₀) y)) +
            dist (φ (((n + 1 : ℤ) : ℝ) * 𝒩.t₀) y) (𝒩.p (idx (n + 1))) := by
          rw [← h1]; exact dist_triangle _ _ _
      _ ≤ B.Lsp * dist (𝒩.p (idx n)) (φ ((n : ℝ) * 𝒩.t₀) y) + 𝒩.γ :=
          add_le_add hlip (hidx (n + 1)).le
      _ ≤ B.Lsp * 𝒩.γ + 𝒩.γ := by
          rw [dist_comm]
          exact add_le_add (mul_le_mul_of_nonneg_left (hidx n).le B.Lsp_pos.le) le_rfl
      _ = 𝒩.δ := by
          rw [𝒩.hγ_eq]
          field_simp [show B.Lsp + 1 ≠ 0 by linarith [B.Lsp_pos]]
  let w : TwoSidedMarkovSpace 𝒩.adj := ⟨idx, hadm⟩
  let yn : ℤ → M := fun n ↦ φ ((n : ℝ) * 𝒩.t₀) y
  have hy_ball : ∀ n : ℤ, yn n ∈ Metric.ball (𝒩.p (w.1 n)) 𝒩.δProjQ := fun n ↦ by
    rw [Metric.mem_ball]
    exact (hidx n).trans ((𝒩.hγ_le_δ.trans
      (le_mul_of_one_le_left 𝒩.hδ_pos.le B.Lsp_ge_one)).trans_lt 𝒩.hδ_LspProj)
  let u : ℤ → E := fun n ↦
    diskCoord h 𝒜 𝒩.Q.rBox (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (yn n)
  let s : ℤ → ℝ := fun n ↦
    timeToDisk h 𝒜 𝒩.Q.rBox (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (yn n)
  have hself_i : ∀ i : Fin 𝒩.q,
      diskCoord h 𝒜 𝒩.Q.rBox (𝒩.a i) (𝒩.p i) (𝒩.p i) = 0 ∧
      timeToDisk h 𝒜 𝒩.Q.rBox (𝒩.a i) (𝒩.p i) (𝒩.p i) = 0 := fun i ↦ by
    have hsrc := 𝒜.midSet_sub_source (𝒩.a i)
      (𝒜.innerSet_sub_midSet (𝒩.a i) (𝒩.ha i (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hpr := projToDisk_flow_flowBox 𝒩.Q (𝒩.hpΛ i) (𝒩.ha i) (v := 0) (map_zero _)
      (by rw [norm_zero]; positivity [𝒩.Q.rBox_pos]) (s := 0)
      (by rw [abs_zero]; positivity [𝒩.Q.rBox_pos])
    rw [flowBox_zero h 𝒜 hsrc, h.1.zero_apply, neg_zero] at hpr
    exact ⟨hpr.1, hpr.2.1⟩
  have hus_bd : ∀ n : ℤ,
      ‖u n‖ ≤ (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ ∧
      |s n| ≤ (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ := fun n ↦ by
    have hlip := projToDisk_lipschitz_on_ball 𝒩.Q (𝒩.hpΛ (w.1 n)) (𝒩.ha (w.1 n))
      (𝒩.hδProjQ_eq ▸ hy_ball n) (𝒩.hδProjQ_eq ▸ Metric.mem_ball_self 𝒩.hδProjQ_pos)
    rw [(hself_i _).1, (hself_i _).2, sub_zero, sub_zero] at hlip
    have h1 : (2 * 𝒩.Q.BCh / 𝒜.cDist) * dist (yn n) (𝒩.p (w.1 n)) ≤
        (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ :=
      mul_le_mul_of_nonneg_left (hidx n).le (by positivity [𝒩.Q.BCh_pos, 𝒜.cDist_pos])
    exact ⟨hlip.1.trans h1, hlip.2.1.trans h1⟩
  have hfp : ∀ n : ℤ,
      chartTimeForm h 𝒜 (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n) = 0 ∧
      φ (s n) (yn n) = flowBox h 𝒜 (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n) := fun n ↦ by
    have hΩ := ball_subset_flowBoxDomain 𝒜 𝒩.Q.rBox_pos 𝒩.Q.ηBox_le (𝒩.ha (w.1 n))
      (𝒩.hδProjQ_eq ▸ hy_ball n)
    have hp' := (flowBoxDomain_props 𝒩.Q (𝒩.hpΛ (w.1 n)) (𝒩.ha (w.1 n))).1 (yn n) hΩ
    exact ⟨hp'.1, hp'.2.2.2⟩
  have hu_mem : ∀ n : ℤ,
      chartTimeForm h 𝒜 (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n) = 0 ∧
      chartAdapH h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n) ≤ 𝒩.Q.ρH :=
    fun n ↦ by
    refine ⟨(hfp n).1, ?_⟩
    have hO := 𝒜.midSet_sub_outerSet _
      (𝒜.innerSet_sub_midSet _ (𝒩.ha (w.1 n) (Metric.mem_ball_self 𝒜.δAt_pos)))
    calc chartAdapH h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n)
        ≤ 𝒩.Q.CE * ‖u n‖ := (𝒩.Q.norm_bounds _ _ (𝒩.hpΛ _) hO).2.1 (u n)
      _ ≤ 𝒩.Q.CE * ((2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ) :=
          mul_le_mul_of_nonneg_left (hus_bd n).1 hCE_pos.le
      _ ≤ 𝒩.Q.ρH := by simpa only [mul_assoc] using 𝒩.hγ_ρH
  have hu_step : ∀ n : ℤ,
      transStep h 𝒜 𝒩.Q.rBox (𝒩.a (w.1 n)) (𝒩.a (w.1 (n + 1))) (𝒩.p (w.1 n))
        (𝒩.p (w.1 (n + 1))) 𝒩.t₀ (u n) = u (n + 1) := fun n ↦ by
    have horb : φ 𝒩.t₀ (flowBox h 𝒜 (𝒩.a (w.1 n)) (𝒩.p (w.1 n)) (u n)) =
        φ (s n - s (n + 1))
          (flowBox h 𝒜 (𝒩.a (w.1 (n + 1))) (𝒩.p (w.1 (n + 1))) (u (n + 1))) := by
      rw [← (hfp n).2, ← (hfp (n + 1)).2]
      dsimp only [yn]
      rw [← h.1.add_apply, ← h.1.add_apply, ← h.1.add_apply, ← h.1.add_apply,
        show 𝒩.t₀ + s n + (n : ℝ) * 𝒩.t₀ =
          s n - s (n + 1) + s (n + 1) + ((n + 1 : ℤ) : ℝ) * 𝒩.t₀ by
          push_cast; ring]
    have hun1 : ‖u (n + 1)‖ ≤ 𝒩.Q.rBox / 4 := by
      have h1 : ‖u (n + 1)‖ ≤ (4 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ := by
        have hpos : 0 ≤ (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ := by
          positivity [𝒩.Q.BCh_pos, 𝒜.cDist_pos, 𝒩.hγ_pos]
        have h4 : (4 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ =
            2 * ((2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ) := by ring
        linarith [(hus_bd (n + 1)).1]
      have h2 : 𝒩.Q.rBox / (4 * max 𝒩.Q.BCh 1) ≤ 𝒩.Q.rBox / 4 :=
        div_le_div_of_nonneg_left 𝒩.Q.rBox_pos.le (by norm_num)
          (by nlinarith [le_max_right 𝒩.Q.BCh 1])
      exact h1.trans (𝒩.hγ_time.trans h2)
    have hsdiff : |s n - s (n + 1)| ≤ 𝒩.Q.rBox / (4 * max 𝒩.Q.BCh 1) := by
      calc |s n - s (n + 1)| ≤ |s n| + |s (n + 1)| := abs_sub _ _
        _ ≤ (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ + (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ :=
            add_le_add (hus_bd n).2 (hus_bd (n + 1)).2
        _ = (4 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ := by ring
        _ ≤ 𝒩.Q.rBox / (4 * max 𝒩.Q.BCh 1) := 𝒩.hγ_time
    rw [transStep_eq, ← diskCoord_eq, horb]
    exact (projToDisk_flow_flowBox 𝒩.Q (𝒩.hpΛ _) (𝒩.ha _) (hfp (n + 1)).1 hun1 hsdiff).1
  have hu_eq : u = 𝒩.vCoord w := 𝒩.hv_uniq w u hu_mem hu_step
  refine ⟨w, -s 0, ?_, ?_⟩
  · rw [abs_neg]
    have h1 : (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.γ ≤ (2 * 𝒩.Q.BCh / 𝒜.cDist) * 𝒩.δ :=
      mul_le_mul_of_nonneg_left 𝒩.hγ_le_δ (by positivity [𝒩.Q.BCh_pos, 𝒜.cDist_pos])
    exact (hus_bd 0).2.trans (h1.trans (by
      rw [𝒩.hepsS_eq, 𝒩.hCshT_eq]
      have : 0 ≤ 𝒩.Q.Cs * (𝒩.CshE + 1) * 𝒩.δ := by
        positivity [𝒩.Q.Cs_pos, 𝒩.hCshE_pos, 𝒩.hδ_pos]
      linarith))
  · have h0 : flowBox h 𝒜 (𝒩.a (w.1 0)) (𝒩.p (w.1 0)) (u 0) = φ (s 0) y := by
      have h1 := (hfp 0).2.symm
      simpa only [yn, Int.cast_zero, zero_mul, h.1.zero_apply] using h1
    rw [𝒩.hshadow_eq w, ← hu_eq, h0, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply]

private lemma StepShadowNet.shadow_splice
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    {𝒟 : CrossSectionFamily B} (𝒩 : StepShadowNet 𝒟)
    (w η : TwoSidedMarkovSpace 𝒩.adj) (h0 : w.1 0 = η.1 0) :
    𝒩.shadow (spliceMarkov w η h0) =
      flowBracket P (𝒩.a (w.1 0)) (𝒩.p (w.1 0)) (𝒩.shadow w) (𝒩.shadow η) := by
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hCE_pos : 0 < 𝒩.Q.CE := 𝒩.Q.cE_pos.trans_le 𝒩.Q.cE_le_CE
  have h1θ_pos : 0 < 1 - 𝒩.Q.θ := by linarith [𝒩.Q.θ_lt_one]
  let ξ := spliceMarkov w η h0
  have hξ0 : ξ.1 0 = w.1 0 := spliceMarkov_apply_nonneg w η h0 le_rfl
  have hball_step : ∀ (ζ : TwoSidedMarkovSpace 𝒩.adj) (n : ℤ),
      φ 𝒩.t₀ (flowBox h 𝒜 (𝒩.a (ζ.1 n)) (𝒩.p (ζ.1 n)) (𝒩.vCoord ζ n)) ∈
        Metric.ball (𝒩.p (ζ.1 (n + 1))) 𝒩.δProjQ := fun ζ n ↦ by
    rw [Metric.mem_ball]
    have hlip := B.flow_space_lip 𝒩.t₀ ⟨by linarith [𝒩.ht₀_pos], 𝒩.ht₀_le1⟩
      _ (𝒩.hv_Λ ζ n) _ (𝒩.hpΛ (ζ.1 n))
    calc _ ≤ dist (φ 𝒩.t₀ (flowBox h 𝒜 (𝒩.a (ζ.1 n)) (𝒩.p (ζ.1 n))
            (𝒩.vCoord ζ n))) (φ 𝒩.t₀ (𝒩.p (ζ.1 n))) +
          dist (φ 𝒩.t₀ (𝒩.p (ζ.1 n))) (𝒩.p (ζ.1 (n + 1))) := dist_triangle _ _ _
      _ ≤ B.Lsp * 𝒩.rSh + 𝒩.δ := add_le_add
            (hlip.trans (mul_le_mul_of_nonneg_left (𝒩.hv_lin ζ n).2.2.1 B.Lsp_pos.le))
            ((𝒩.hadj_eq _ _).mp (ζ.2 n))
      _ < 𝒩.δProjQ := 𝒩.hδ_ball_step
  have hfwd_H := 𝒩.Q.forward_exp_decay
    (x := fun k : ℕ ↦ 𝒩.p (w.1 (k : ℤ))) (a := fun k : ℕ ↦ 𝒩.a (w.1 (k : ℤ)))
    (t := fun _ : ℕ ↦ 𝒩.t₀) (v := fun k : ℕ ↦ 𝒩.vCoord ξ (k : ℤ))
    (w := fun k : ℕ ↦ 𝒩.vCoord w (k : ℤ))
    (fun k ↦ 𝒩.hpΛ _) (fun k ↦ 𝒩.ha _) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun k ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((𝒩.hadj_eq _ _).mp (w.2 k)).trans 𝒩.hδ_Sh)
    (fun k ↦ by
      have hk := spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg k)
      rw [← hk]; exact (𝒩.hv_spec ξ).1 (k : ℤ))
    (fun k ↦ (𝒩.hv_spec w).1 (k : ℤ))
    (fun k ↦ by
      have hk := spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg k)
      have hk1 := spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg (k + 1))
      rw [← hk, ← hk1]
      simpa only [Nat.cast_add, Nat.cast_one] using (𝒩.hv_spec ξ).2 (k : ℤ))
    (fun k ↦ by simpa only [Nat.cast_add, Nat.cast_one] using (𝒩.hv_spec w).2 (k : ℤ))
  have hfwd_norm : ∀ k : ℕ,
      ‖𝒩.vCoord ξ (k : ℤ) - 𝒩.vCoord w (k : ℤ)‖ ≤
        𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by
    intro k
    have hk : ξ.1 (k : ℤ) = w.1 (k : ℤ) :=
      spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg k)
    have hOk : 𝒩.p (w.1 (k : ℤ)) ∈ 𝒜.outerSet (𝒩.a (w.1 (k : ℤ))) :=
      𝒜.midSet_sub_outerSet _
        (𝒜.innerSet_sub_midSet _ (𝒩.ha _ (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hO0 : 𝒩.p (w.1 0) ∈ 𝒜.outerSet (𝒩.a (w.1 0)) :=
      𝒜.midSet_sub_outerSet _
        (𝒜.innerSet_sub_midSet _ (𝒩.ha _ (Metric.mem_ball_self 𝒜.δAt_pos)))
    have htfk : chartTimeForm h 𝒜 (𝒩.a (w.1 (k : ℤ))) (𝒩.p (w.1 (k : ℤ)))
        (𝒩.vCoord ξ (k : ℤ) - 𝒩.vCoord w (k : ℤ)) = 0 := by
      have hξk : chartTimeForm h 𝒜 (𝒩.a (w.1 (k : ℤ))) (𝒩.p (w.1 (k : ℤ)))
          (𝒩.vCoord ξ (k : ℤ)) = 0 := by rw [← hk]; exact ((𝒩.hv_spec ξ).1 _).1
      rw [map_sub, hξk, ((𝒩.hv_spec w).1 _).1, sub_self]
    have hS0 : chartAdapS h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (w.1 0)) (𝒩.p (w.1 0))
        (𝒩.vCoord ξ 0 - 𝒩.vCoord w 0) ≤ 2 * 𝒩.Q.CE * 𝒩.rShE := by
      have h1 : chartAdapS h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (w.1 0)) (𝒩.p (w.1 0))
          (𝒩.vCoord ξ 0 - 𝒩.vCoord w 0) ≤
          𝒩.Q.CE * ‖𝒩.vCoord ξ 0 - 𝒩.vCoord w 0‖ :=
        (le_max_left _ _).trans ((𝒩.Q.norm_bounds _ _ (𝒩.hpΛ _) hO0).2.1 _)
      have h2 : ‖𝒩.vCoord ξ 0 - 𝒩.vCoord w 0‖ ≤ 2 * 𝒩.rShE :=
        (norm_sub_le _ _).trans (by linarith [(𝒩.hv_lin ξ 0).2.1, (𝒩.hv_lin w 0).2.1])
      nlinarith [hCE_pos]
    have hlo := (𝒩.Q.norm_bounds _ _ (𝒩.hpΛ _) hOk).1 _ htfk
    have hHk :
        chartAdapH h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (w.1 (k : ℤ))) (𝒩.p (w.1 (k : ℤ)))
          (𝒩.vCoord ξ (k : ℤ) - 𝒩.vCoord w (k : ℤ)) ≤
          𝒩.Q.θ ^ k * (2 * 𝒩.Q.CE * 𝒩.rShE) := by
      have hdec := hfwd_H k
      simp only [Nat.cast_zero] at hdec
      exact hdec.trans (mul_le_mul_of_nonneg_left hS0 (pow_nonneg 𝒩.Q.θ_pos.le k))
    calc ‖𝒩.vCoord ξ (k : ℤ) - 𝒩.vCoord w (k : ℤ)‖
        ≤ (𝒩.Q.θ ^ k * (2 * 𝒩.Q.CE * 𝒩.rShE)) / 𝒩.Q.cE :=
          (le_div_iff₀' 𝒩.Q.cE_pos).mpr (hlo.trans hHk)
      _ = 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by rw [𝒩.hCme_eq, 𝒩.hrShE_eq]; ring
  let dtF : TwoSidedMarkovSpace 𝒩.adj → ℕ → ℝ :=
    fun ζ k ↦ 𝒩.stepTime ((twoSidedMarkovShift 𝒩.adj ^ (k : ℤ)) ζ)
  have hdtF_bds : ∀ (ζ : TwoSidedMarkovSpace 𝒩.adj) (k : ℕ),
      𝒩.t₀ / 2 ≤ dtF ζ k ∧ dtF ζ k ≤ 2 * 𝒩.t₀ := fun ζ k ↦ by
    have hcl := abs_le.mp (𝒩.hstep_close ((twoSidedMarkovShift 𝒩.adj ^ (k : ℤ)) ζ))
    exact ⟨by linarith [𝒩.heps_half], by linarith [𝒩.heps_half]⟩
  have hφ_dtF : ∀ (ζ : TwoSidedMarkovSpace 𝒩.adj) (n : ℕ),
      φ (∑ k ∈ Finset.range n, dtF ζ k) (𝒩.shadow ζ) =
        flowBox h 𝒜 (𝒩.a (ζ.1 (n : ℤ))) (𝒩.p (ζ.1 (n : ℤ)))
          (𝒩.vCoord ζ (n : ℤ)) := by
    intro ζ n
    have hsh : ∀ m : ℕ, φ (∑ k ∈ Finset.range m, dtF ζ k) (𝒩.shadow ζ) =
        𝒩.shadow ((twoSidedMarkovShift 𝒩.adj ^ (m : ℤ)) ζ) := by
      intro m
      induction m with
      | zero => simp [h.1.zero_apply]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_comm, h.1.add_apply, ih, ← 𝒩.hshadow_shift]
        congr 1
        rw [Nat.cast_succ, add_comm, zpow_add, zpow_one]; rfl
    rw [hsh n, 𝒩.hshadow_eq, twoSidedMarkovShift_zpow_coe_apply,
      𝒩.vc_zpow ζ (n : ℤ) 0, zero_add]
  have hdtF_diff : ∀ k : ℕ,
      |dtF ξ k - dtF w k| ≤ 𝒩.Cdt * 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := fun k ↦ by
    have hk : ξ.1 (k : ℤ) = w.1 (k : ℤ) :=
      spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg k)
    have hk1 : ξ.1 ((k : ℤ) + 1) = w.1 ((k : ℤ) + 1) :=
      spliceMarkov_apply_nonneg w η h0 (by omega)
    have heq_sub : dtF ξ k - dtF w k =
        -(transTimeShift h 𝒜 𝒩.Q.rBox (𝒩.a (w.1 (k : ℤ)))
            (𝒩.a (w.1 ((k : ℤ) + 1))) (𝒩.p (w.1 (k : ℤ)))
            (𝒩.p (w.1 ((k : ℤ) + 1))) 𝒩.t₀ (𝒩.vCoord ξ (k : ℤ)) -
          transTimeShift h 𝒜 𝒩.Q.rBox (𝒩.a (w.1 (k : ℤ)))
            (𝒩.a (w.1 ((k : ℤ) + 1))) (𝒩.p (w.1 (k : ℤ)))
            (𝒩.p (w.1 ((k : ℤ) + 1))) 𝒩.t₀ (𝒩.vCoord w (k : ℤ))) := by
      dsimp only [dtF]
      rw [𝒩.hstepTime_eq, 𝒩.hstepTime_eq,
        twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        𝒩.vc_zpow ξ (k : ℤ) 0, 𝒩.vc_zpow w (k : ℤ) 0, zero_add,
        add_comm (1 : ℤ) (k : ℤ), hk, hk1]
      ring
    rw [heq_sub, abs_neg]
    have hlip := abs_transTimeShift_sub_le 𝒩.Q (𝒩.hpΛ (w.1 (k : ℤ)))
      (𝒩.ha (w.1 (k : ℤ))) (𝒩.hpΛ (w.1 ((k : ℤ) + 1))) (𝒩.ha (w.1 ((k : ℤ) + 1)))
      (by rw [← hk]; exact ((𝒩.hv_spec ξ).1 (k : ℤ)).1) ((𝒩.hv_spec w).1 (k : ℤ)).1
      (𝒩.vr_le_rCh ξ (k : ℤ)) (𝒩.vr_le_rCh w (k : ℤ)) B.Lsp_pos.le
      (B.flow_space_lip 𝒩.t₀ ⟨by linarith [𝒩.ht₀_pos], 𝒩.ht₀_le1⟩
        _ (by rw [← hk]; exact 𝒩.hv_Λ ξ (k : ℤ)) _ (𝒩.hv_Λ w (k : ℤ)))
      (by rw [← hk, ← hk1, ← 𝒩.hδProjQ_eq]; exact hball_step ξ (k : ℤ))
      (𝒩.hδProjQ_eq ▸ hball_step w (k : ℤ))
    calc _ ≤ 𝒩.Cdt * ‖𝒩.vCoord ξ (k : ℤ) - 𝒩.vCoord w (k : ℤ)‖ := by
            rw [𝒩.hCdt_eq]; exact hlip
      _ ≤ 𝒩.Cdt * (𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k) :=
          mul_le_mul_of_nonneg_left (hfwd_norm k) 𝒩.hCdt_pos.le
      _ = 𝒩.Cdt * 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by ring
  obtain ⟨hsumF, hs1_bd, hs1_tail⟩ := tsum_geom_abs_le 𝒩.Q.θ_pos 𝒩.Q.θ_lt_one hdtF_diff
  let s1 : ℝ := ∑' k : ℕ, (dtF ξ k - dtF w k)
  have hs1_le : |s1| ≤ B.δT / 2 :=
    hs1_bd.trans (by
      rw [show 𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ) = 𝒩.CbrT * 𝒩.δ by
        rw [𝒩.hCbrT_eq]; ring]
      exact 𝒩.hbrT_le.trans (min_le_left _ _))
  have hfwd_asymp : ∀ t : ℝ, 0 ≤ t →
      dist (φ (t + s1) (𝒩.shadow ξ)) (φ t (𝒩.shadow w)) ≤ B.δSep / 4 := by
    intro t ht
    obtain ⟨n, hn_lo, hn_hi⟩ :=
      exists_nat_step_interval 𝒩.ht₀_pos (fun k ↦ (hdtF_bds w k).1) ht
    let Sw : ℝ := ∑ k ∈ Finset.range n, dtF w k
    let Sξ : ℝ := ∑ k ∈ Finset.range n, dtF ξ k
    let u : ℝ := t - Sw
    have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
      have hstepn : dtF w n ≤ 2 * 𝒩.t₀ := (hdtF_bds w n).2
      have hsum1 : ∑ k ∈ Finset.range (n + 1), dtF w k = Sw + dtF w n :=
        Finset.sum_range_succ _ n
      dsimp only [u]; exact ⟨by linarith [𝒩.ht₀_pos], by linarith [𝒩.ht₀_two_le1]⟩
    have hsplit_s1 :
        Sw + s1 - Sξ = ∑' k : ℕ, (dtF ξ (n + k) - dtF w (n + k)) := by
      have hts := hsumF.sum_add_tsum_nat_add n
      simp_rw [add_comm _ n] at hts
      have hsub : ∑ k ∈ Finset.range n, (dtF ξ k - dtF w k) = Sξ - Sw := by
        simp only [Sξ, Sw, Finset.sum_sub_distrib]
      dsimp only [s1]; linarith
    have htail_n : |Sw + s1 - Sξ| ≤ 𝒩.CbrT * 𝒩.δ := by
      rw [hsplit_s1]
      calc |∑' k : ℕ, (dtF ξ (n + k) - dtF w (n + k))|
          ≤ (𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ)) * 𝒩.Q.θ ^ n := hs1_tail n
        _ ≤ (𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ 𝒩.Q.θ_pos.le 𝒩.Q.θ_lt_one.le)
              (by positivity [𝒩.hCdt_pos, 𝒩.hCme_pos, 𝒩.hδ_pos, h1θ_pos])
        _ = 𝒩.CbrT * 𝒩.δ := by rw [𝒩.hCbrT_eq]; ring
    have hn_eq : ξ.1 (n : ℤ) = w.1 (n : ℤ) :=
      spliceMarkov_apply_nonneg w η h0 (Int.natCast_nonneg n)
    have hdist_n : dist (φ Sξ (𝒩.shadow ξ)) (φ Sw (𝒩.shadow w)) ≤
        𝒜.CNorm * (𝒩.Cme * 𝒩.δ) := by
      rw [hφ_dtF ξ n, hφ_dtF w n, hn_eq]
      have hd := dist_flowBox_le_of_timeForm_zero (𝒩.hpΛ _) (𝒩.ha _)
        (by rw [← hn_eq]; exact ((𝒩.hv_spec ξ).1 _).1) ((𝒩.hv_spec w).1 _).1
        (𝒩.vr_le_rCh ξ _) (𝒩.vr_le_rCh w _)
      have hθ1 : 𝒩.Q.θ ^ n ≤ 1 := pow_le_one₀ 𝒩.Q.θ_pos.le 𝒩.Q.θ_lt_one.le
      calc _ ≤ 𝒜.CNorm * ‖𝒩.vCoord ξ (n : ℤ) - 𝒩.vCoord w (n : ℤ)‖ := hd
        _ ≤ 𝒜.CNorm * (𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ n) :=
            mul_le_mul_of_nonneg_left (hfwd_norm n) hCNorm_pos.le
        _ ≤ 𝒜.CNorm * (𝒩.Cme * 𝒩.δ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ1
              (mul_nonneg 𝒩.hCme_pos.le 𝒩.hδ_pos.le)) hCNorm_pos.le
        _ = 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) := by ring
    have hdist_base : dist (φ (Sw + s1) (𝒩.shadow ξ)) (φ Sw (𝒩.shadow w)) ≤
        (B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ := by
      calc dist (φ (Sw + s1) (𝒩.shadow ξ)) (φ Sw (𝒩.shadow w))
          ≤ dist (φ (Sw + s1) (𝒩.shadow ξ)) (φ Sξ (𝒩.shadow ξ)) +
              dist (φ Sξ (𝒩.shadow ξ)) (φ Sw (𝒩.shadow w)) := dist_triangle _ _ _
        _ ≤ B.Ltm * |Sw + s1 - Sξ| + 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) :=
            add_le_add (B.flow_time_lip _ (𝒩.hshadow_eq ξ ▸ 𝒩.hv_Λ ξ 0) _ _) hdist_n
        _ ≤ B.Ltm * (𝒩.CbrT * 𝒩.δ) + 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) :=
            add_le_add (mul_le_mul_of_nonneg_left htail_n B.Ltm_pos.le) le_rfl
        _ = (B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ := by
            rw [𝒩.hCbrT_eq]; ring
    have h1 : φ (t + s1) (𝒩.shadow ξ) = φ u (φ (Sw + s1) (𝒩.shadow ξ)) := by
      rw [← h.1.add_apply, show u + (Sw + s1) = t + s1 by dsimp only [u]; ring]
    have h2 : φ t (𝒩.shadow w) = φ u (φ Sw (𝒩.shadow w)) := by
      rw [← h.1.add_apply, show u + Sw = t by dsimp only [u]; ring]
    rw [h1, h2]
    calc dist (φ u (φ (Sw + s1) (𝒩.shadow ξ))) (φ u (φ Sw (𝒩.shadow w)))
        ≤ B.Lsp * dist (φ (Sw + s1) (𝒩.shadow ξ)) (φ Sw (𝒩.shadow w)) :=
          B.flow_space_lip u hu_icc _ (h.mem_of_flow _ (𝒩.hshadow_eq ξ ▸ 𝒩.hv_Λ ξ 0)) _
            (h.mem_of_flow _ (𝒩.hshadow_eq w ▸ 𝒩.hv_Λ w 0))
      _ ≤ B.Lsp * ((B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ) :=
          mul_le_mul_of_nonneg_left hdist_base B.Lsp_pos.le
      _ = 𝒩.CbrD * 𝒩.δ := by rw [𝒩.hCbrD_eq]; ring
      _ ≤ B.δSep / 4 := 𝒩.hbrD_le
  have hbwd_H := 𝒩.Q.backward_exp_decay
    (x := fun k : ℤ ↦ 𝒩.p (η.1 k)) (a := fun k : ℤ ↦ 𝒩.a (η.1 k))
    (t := fun _ : ℤ ↦ 𝒩.t₀) (v := 𝒩.vCoord ξ) (w := 𝒩.vCoord η)
    (fun k ↦ 𝒩.hpΛ _) (fun k ↦ 𝒩.ha _) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun k ↦ by
      have hstep : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [← hstep]; exact ((𝒩.hadj_eq _ _).mp (η.2 _)).trans 𝒩.hδ_Sh)
    (fun k ↦ by
      have hk := spliceMarkov_apply_nonpos w η h0 (by omega : -(k : ℤ) ≤ 0)
      rw [← hk]; exact (𝒩.hv_spec ξ).1 (-(k : ℤ)))
    (fun k ↦ (𝒩.hv_spec η).1 (-(k : ℤ)))
    (fun k ↦ by
      have hk := spliceMarkov_apply_nonpos w η h0 (by omega : -(k : ℤ) ≤ 0)
      have hk1 := spliceMarkov_apply_nonpos w η h0 (by omega : -((k + 1 : ℕ) : ℤ) ≤ 0)
      rw [← hk, ← hk1]
      have hstep : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [← hstep]; exact (𝒩.hv_spec ξ).2 _)
    (fun k ↦ by
      have hstep : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [← hstep]; exact (𝒩.hv_spec η).2 _)
  have hbwd_norm : ∀ k : ℕ,
      ‖𝒩.vCoord ξ (-(k : ℤ)) - 𝒩.vCoord η (-(k : ℤ))‖ ≤
        𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by
    intro k
    have hk : ξ.1 (-(k : ℤ)) = η.1 (-(k : ℤ)) :=
      spliceMarkov_apply_nonpos w η h0 (by omega)
    have hOk : 𝒩.p (η.1 (-(k : ℤ))) ∈ 𝒜.outerSet (𝒩.a (η.1 (-(k : ℤ)))) :=
      𝒜.midSet_sub_outerSet _
        (𝒜.innerSet_sub_midSet _ (𝒩.ha _ (Metric.mem_ball_self 𝒜.δAt_pos)))
    have hO0 : 𝒩.p (η.1 0) ∈ 𝒜.outerSet (𝒩.a (η.1 0)) :=
      𝒜.midSet_sub_outerSet _
        (𝒜.innerSet_sub_midSet _ (𝒩.ha _ (Metric.mem_ball_self 𝒜.δAt_pos)))
    have htfk : chartTimeForm h 𝒜 (𝒩.a (η.1 (-(k : ℤ)))) (𝒩.p (η.1 (-(k : ℤ))))
        (𝒩.vCoord ξ (-(k : ℤ)) - 𝒩.vCoord η (-(k : ℤ))) = 0 := by
      have hξk : chartTimeForm h 𝒜 (𝒩.a (η.1 (-(k : ℤ)))) (𝒩.p (η.1 (-(k : ℤ))))
          (𝒩.vCoord ξ (-(k : ℤ))) = 0 := by rw [← hk]; exact ((𝒩.hv_spec ξ).1 _).1
      rw [map_sub, hξk, ((𝒩.hv_spec η).1 _).1, sub_self]
    have hU0 : chartAdapU h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (η.1 0)) (𝒩.p (η.1 0))
        (𝒩.vCoord ξ 0 - 𝒩.vCoord η 0) ≤ 2 * 𝒩.Q.CE * 𝒩.rShE := by
      have h1 : chartAdapU h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (η.1 0)) (𝒩.p (η.1 0))
          (𝒩.vCoord ξ 0 - 𝒩.vCoord η 0) ≤
          𝒩.Q.CE * ‖𝒩.vCoord ξ 0 - 𝒩.vCoord η 0‖ :=
        (le_max_right _ _).trans ((𝒩.Q.norm_bounds _ _ (𝒩.hpΛ _) hO0).2.1 _)
      have h2 : ‖𝒩.vCoord ξ 0 - 𝒩.vCoord η 0‖ ≤ 2 * 𝒩.rShE :=
        (norm_sub_le _ _).trans (by linarith [(𝒩.hv_lin ξ 0).2.1, (𝒩.hv_lin η 0).2.1])
      nlinarith [hCE_pos]
    have hlo := (𝒩.Q.norm_bounds _ _ (𝒩.hpΛ _) hOk).1 _ htfk
    have hHk : chartAdapH h 𝒜 𝒩.Q.μ 𝒩.Q.T (𝒩.a (η.1 (-(k : ℤ))))
        (𝒩.p (η.1 (-(k : ℤ)))) (𝒩.vCoord ξ (-(k : ℤ)) - 𝒩.vCoord η (-(k : ℤ))) ≤
        𝒩.Q.θ ^ k * (2 * 𝒩.Q.CE * 𝒩.rShE) :=
      (hbwd_H k).trans (mul_le_mul_of_nonneg_left hU0 (pow_nonneg 𝒩.Q.θ_pos.le k))
    calc ‖𝒩.vCoord ξ (-(k : ℤ)) - 𝒩.vCoord η (-(k : ℤ))‖
        ≤ (𝒩.Q.θ ^ k * (2 * 𝒩.Q.CE * 𝒩.rShE)) / 𝒩.Q.cE :=
          (le_div_iff₀' 𝒩.Q.cE_pos).mpr (hlo.trans hHk)
      _ = 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by rw [𝒩.hCme_eq, 𝒩.hrShE_eq]; ring
  let dtB : TwoSidedMarkovSpace 𝒩.adj → ℕ → ℝ :=
    fun ζ k ↦ 𝒩.stepTime ((twoSidedMarkovShift 𝒩.adj ^ (-((k + 1 : ℕ) : ℤ))) ζ)
  have hdtB_bds : ∀ (ζ : TwoSidedMarkovSpace 𝒩.adj) (k : ℕ),
      𝒩.t₀ / 2 ≤ dtB ζ k ∧ dtB ζ k ≤ 2 * 𝒩.t₀ := fun ζ k ↦ by
    have hcl := abs_le.mp
      (𝒩.hstep_close ((twoSidedMarkovShift 𝒩.adj ^ (-((k + 1 : ℕ) : ℤ))) ζ))
    exact ⟨by linarith [𝒩.heps_half], by linarith [𝒩.heps_half]⟩
  have hφ_dtB : ∀ (ζ : TwoSidedMarkovSpace 𝒩.adj) (n : ℕ),
      φ (-(∑ k ∈ Finset.range n, dtB ζ k)) (𝒩.shadow ζ) =
        flowBox h 𝒜 (𝒩.a (ζ.1 (-(n : ℤ)))) (𝒩.p (ζ.1 (-(n : ℤ))))
          (𝒩.vCoord ζ (-(n : ℤ))) := by
    intro ζ n
    have hsh : ∀ m : ℕ, φ (-(∑ k ∈ Finset.range m, dtB ζ k)) (𝒩.shadow ζ) =
        𝒩.shadow ((twoSidedMarkovShift 𝒩.adj ^ (-(m : ℤ))) ζ) := by
      intro m
      induction m with
      | zero => simp [h.1.zero_apply]
      | succ m ih =>
        rw [Finset.sum_range_succ, neg_add, add_comm, h.1.add_apply, ih]
        have hstep1 :=
          𝒩.hshadow_shift ((twoSidedMarkovShift 𝒩.adj ^ (-((m + 1 : ℕ) : ℤ))) ζ)
        have hpow : twoSidedMarkovShift 𝒩.adj
            ((twoSidedMarkovShift 𝒩.adj ^ (-((m + 1 : ℕ) : ℤ))) ζ) =
            (twoSidedMarkovShift 𝒩.adj ^ (-(m : ℤ))) ζ := by
          change (twoSidedMarkovShift 𝒩.adj ^ (1 : ℤ))
              ((twoSidedMarkovShift 𝒩.adj ^ (-((m + 1 : ℕ) : ℤ))) ζ) = _
          rw [← Homeomorph.mul_apply, ← zpow_add]
          congr 2; omega
        rw [hpow] at hstep1
        have hinv := congrArg (φ (-dtB ζ m)) hstep1
        rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at hinv
        exact hinv
    rw [hsh n, 𝒩.hshadow_eq, twoSidedMarkovShift_zpow_coe_apply,
      𝒩.vc_zpow ζ (-(n : ℤ)) 0, zero_add]
  have hdtB_diff : ∀ k : ℕ,
      |dtB ξ k - dtB η k| ≤ 𝒩.Cdt * 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := fun k ↦ by
    let m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hm : ξ.1 m = η.1 m := spliceMarkov_apply_nonpos w η h0 (by dsimp only [m]; omega)
    have hm1 : ξ.1 (m + 1) = η.1 (m + 1) :=
      spliceMarkov_apply_nonpos w η h0 (by dsimp only [m]; omega)
    have heq_sub : dtB ξ k - dtB η k =
        -(transTimeShift h 𝒜 𝒩.Q.rBox (𝒩.a (η.1 m)) (𝒩.a (η.1 (m + 1)))
            (𝒩.p (η.1 m)) (𝒩.p (η.1 (m + 1))) 𝒩.t₀ (𝒩.vCoord ξ m) -
          transTimeShift h 𝒜 𝒩.Q.rBox (𝒩.a (η.1 m)) (𝒩.a (η.1 (m + 1)))
            (𝒩.p (η.1 m)) (𝒩.p (η.1 (m + 1))) 𝒩.t₀ (𝒩.vCoord η m)) := by
      dsimp only [dtB]
      rw [𝒩.hstepTime_eq, 𝒩.hstepTime_eq,
        twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply,
        𝒩.vc_zpow ξ m 0, 𝒩.vc_zpow η m 0, zero_add, add_comm (1 : ℤ) m, hm, hm1]
      ring
    rw [heq_sub, abs_neg]
    have hlip := abs_transTimeShift_sub_le 𝒩.Q (𝒩.hpΛ (η.1 m)) (𝒩.ha (η.1 m))
      (𝒩.hpΛ (η.1 (m + 1))) (𝒩.ha (η.1 (m + 1)))
      (by rw [← hm]; exact ((𝒩.hv_spec ξ).1 m).1) ((𝒩.hv_spec η).1 m).1
      (𝒩.vr_le_rCh ξ m) (𝒩.vr_le_rCh η m) B.Lsp_pos.le
      (B.flow_space_lip 𝒩.t₀ ⟨by linarith [𝒩.ht₀_pos], 𝒩.ht₀_le1⟩
        _ (by rw [← hm]; exact 𝒩.hv_Λ ξ m) _ (𝒩.hv_Λ η m))
      (by rw [← hm, ← hm1, ← 𝒩.hδProjQ_eq]; exact hball_step ξ m)
      (𝒩.hδProjQ_eq ▸ hball_step η m)
    have hθle : 𝒩.Q.θ ^ (k + 1) ≤ 𝒩.Q.θ ^ k := by
      rw [pow_succ]; nlinarith [pow_nonneg 𝒩.Q.θ_pos.le k, 𝒩.Q.θ_lt_one]
    calc _ ≤ 𝒩.Cdt * ‖𝒩.vCoord ξ m - 𝒩.vCoord η m‖ := by
            rw [𝒩.hCdt_eq]; exact hlip
      _ ≤ 𝒩.Cdt * (𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hbwd_norm (k + 1)) 𝒩.hCdt_pos.le
      _ ≤ 𝒩.Cdt * (𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθle
            (mul_nonneg 𝒩.hCme_pos.le 𝒩.hδ_pos.le)) 𝒩.hCdt_pos.le
      _ = 𝒩.Cdt * 𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ k := by ring
  obtain ⟨hsumB, hs2_bd, hs2_tail⟩ := tsum_geom_abs_le 𝒩.Q.θ_pos 𝒩.Q.θ_lt_one hdtB_diff
  let s2 : ℝ := -(∑' k : ℕ, (dtB ξ k - dtB η k))
  have hs2_le : |s2| ≤ B.δT / 2 := by
    dsimp only [s2]; rw [abs_neg]
    exact hs2_bd.trans (by
      rw [show 𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ) = 𝒩.CbrT * 𝒩.δ by
        rw [𝒩.hCbrT_eq]; ring]
      exact 𝒩.hbrT_le.trans (min_le_left _ _))
  have hbwd_asymp : ∀ t : ℝ, 0 ≤ t →
      dist (φ (-t + s2) (𝒩.shadow ξ)) (φ (-t) (𝒩.shadow η)) ≤ B.δSep / 4 := by
    intro t ht
    obtain ⟨n, hn_lo, hn_hi⟩ :=
      exists_nat_step_interval 𝒩.ht₀_pos (fun k ↦ (hdtB_bds η k).1) ht
    let Bη : ℝ := ∑ k ∈ Finset.range n, dtB η k
    let Bξ : ℝ := ∑ k ∈ Finset.range n, dtB ξ k
    let u : ℝ := -(t - Bη)
    have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := by
      have hstepn : dtB η n ≤ 2 * 𝒩.t₀ := (hdtB_bds η n).2
      have hsum1 : ∑ k ∈ Finset.range (n + 1), dtB η k = Bη + dtB η n :=
        Finset.sum_range_succ _ n
      dsimp only [u]; exact ⟨by linarith [𝒩.ht₀_two_le1], by linarith⟩
    have hsplit_s2 :
        (-Bη + s2) - (-Bξ) = -(∑' k : ℕ, (dtB ξ (n + k) - dtB η (n + k))) := by
      have hts := hsumB.sum_add_tsum_nat_add n
      simp_rw [add_comm _ n] at hts
      have hsub : ∑ k ∈ Finset.range n, (dtB ξ k - dtB η k) = Bξ - Bη := by
        simp only [Bξ, Bη, Finset.sum_sub_distrib]
      dsimp only [s2]; linarith
    have htail_n : |(-Bη + s2) - (-Bξ)| ≤ 𝒩.CbrT * 𝒩.δ := by
      rw [hsplit_s2, abs_neg]
      calc |∑' k : ℕ, (dtB ξ (n + k) - dtB η (n + k))|
          ≤ (𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ)) * 𝒩.Q.θ ^ n := hs2_tail n
        _ ≤ (𝒩.Cdt * 𝒩.Cme * 𝒩.δ / (1 - 𝒩.Q.θ)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ 𝒩.Q.θ_pos.le 𝒩.Q.θ_lt_one.le)
              (by positivity [𝒩.hCdt_pos, 𝒩.hCme_pos, 𝒩.hδ_pos, h1θ_pos])
        _ = 𝒩.CbrT * 𝒩.δ := by rw [𝒩.hCbrT_eq]; ring
    have hn_eq : ξ.1 (-(n : ℤ)) = η.1 (-(n : ℤ)) :=
      spliceMarkov_apply_nonpos w η h0 (by omega)
    have hdist_n :
        dist (φ (-Bξ) (𝒩.shadow ξ)) (φ (-Bη) (𝒩.shadow η)) ≤
          𝒜.CNorm * (𝒩.Cme * 𝒩.δ) := by
      rw [hφ_dtB ξ n, hφ_dtB η n, hn_eq]
      have hd := dist_flowBox_le_of_timeForm_zero (𝒩.hpΛ _) (𝒩.ha _)
        (by rw [← hn_eq]; exact ((𝒩.hv_spec ξ).1 _).1) ((𝒩.hv_spec η).1 _).1
        (𝒩.vr_le_rCh ξ _) (𝒩.vr_le_rCh η _)
      have hθ1 : 𝒩.Q.θ ^ n ≤ 1 := pow_le_one₀ 𝒩.Q.θ_pos.le 𝒩.Q.θ_lt_one.le
      calc _ ≤ 𝒜.CNorm * ‖𝒩.vCoord ξ (-(n : ℤ)) - 𝒩.vCoord η (-(n : ℤ))‖ := hd
        _ ≤ 𝒜.CNorm * (𝒩.Cme * 𝒩.δ * 𝒩.Q.θ ^ n) :=
            mul_le_mul_of_nonneg_left (hbwd_norm n) hCNorm_pos.le
        _ ≤ 𝒜.CNorm * (𝒩.Cme * 𝒩.δ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ1
              (mul_nonneg 𝒩.hCme_pos.le 𝒩.hδ_pos.le)) hCNorm_pos.le
        _ = 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) := by ring
    have hdist_base : dist (φ (-Bη + s2) (𝒩.shadow ξ)) (φ (-Bη) (𝒩.shadow η)) ≤
        (B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ := by
      calc dist (φ (-Bη + s2) (𝒩.shadow ξ)) (φ (-Bη) (𝒩.shadow η))
          ≤ dist (φ (-Bη + s2) (𝒩.shadow ξ)) (φ (-Bξ) (𝒩.shadow ξ)) +
              dist (φ (-Bξ) (𝒩.shadow ξ)) (φ (-Bη) (𝒩.shadow η)) := dist_triangle _ _ _
        _ ≤ B.Ltm * |(-Bη + s2) - (-Bξ)| + 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) :=
            add_le_add (B.flow_time_lip _ (𝒩.hshadow_eq ξ ▸ 𝒩.hv_Λ ξ 0) _ _) hdist_n
        _ ≤ B.Ltm * (𝒩.CbrT * 𝒩.δ) + 𝒜.CNorm * (𝒩.Cme * 𝒩.δ) :=
            add_le_add (mul_le_mul_of_nonneg_left htail_n B.Ltm_pos.le) le_rfl
        _ = (B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ := by
            rw [𝒩.hCbrT_eq]; ring
    have h1 : φ (-t + s2) (𝒩.shadow ξ) = φ u (φ (-Bη + s2) (𝒩.shadow ξ)) := by
      rw [← h.1.add_apply, show u + (-Bη + s2) = -t + s2 by dsimp only [u]; ring]
    have h2 : φ (-t) (𝒩.shadow η) = φ u (φ (-Bη) (𝒩.shadow η)) := by
      rw [← h.1.add_apply, show u + -Bη = -t by dsimp only [u]; ring]
    rw [h1, h2]
    calc dist (φ u (φ (-Bη + s2) (𝒩.shadow ξ))) (φ u (φ (-Bη) (𝒩.shadow η)))
        ≤ B.Lsp * dist (φ (-Bη + s2) (𝒩.shadow ξ)) (φ (-Bη) (𝒩.shadow η)) :=
          B.flow_space_lip u hu_icc _ (h.mem_of_flow _ (𝒩.hshadow_eq ξ ▸ 𝒩.hv_Λ ξ 0)) _
            (h.mem_of_flow _ (𝒩.hshadow_eq η ▸ 𝒩.hv_Λ η 0))
      _ ≤ B.Lsp * ((B.Ltm * 𝒩.Cdt / (1 - 𝒩.Q.θ) + 𝒜.CNorm) * 𝒩.Cme * 𝒩.δ) :=
          mul_le_mul_of_nonneg_left hdist_base B.Lsp_pos.le
      _ = 𝒩.CbrD * 𝒩.δ := by rw [𝒩.hCbrD_eq]; ring
      _ ≤ B.δSep / 4 := 𝒩.hbrD_le
  have hsrc0 : 𝒩.p (w.1 0) ∈ (𝒜.chart (𝒩.a (w.1 0))).source :=
    𝒜.midSet_sub_source _
      (𝒜.innerSet_sub_midSet _ (𝒩.ha _ (Metric.mem_ball_self 𝒜.δAt_pos)))
  have hξD : 𝒩.shadow ξ ∈
      transDisk h 𝒜 (𝒩.a (w.1 0)) (𝒩.p (w.1 0)) (P.rBox / 4) := by
    rw [mem_transDisk_iff_flowBox h 𝒜 (𝒩.hpΛ _) hsrc0]
    exact ⟨𝒩.vCoord ξ 0, by rw [← hξ0]; exact ((𝒩.hv_spec ξ).1 0).1,
      (𝒩.hv_lin ξ 0).2.1.trans (𝒩.hrShE_rBox.trans (min_le_right _ _)),
      by rw [𝒩.hshadow_eq ξ, hξ0]⟩
  exact B.eq_flowBracket_of_asymp (𝒩.hpΛ _) (𝒩.ha _)
    (𝒩.hshadow_eq w ▸ 𝒩.hv_Λ w 0) (𝒩.hshadow_eq η ▸ 𝒩.hv_Λ η 0)
    (𝒩.hshadow_eq w ▸ (𝒩.hv_lin w 0).2.2.1.trans (𝒩.hrSh_sep.trans (min_le_right _ _)))
    (by
      rw [h0, 𝒩.hshadow_eq η]
      exact (𝒩.hv_lin η 0).2.2.1.trans (𝒩.hrSh_sep.trans (min_le_right _ _)))
    (𝒩.hshadow_eq ξ ▸ 𝒩.hv_Λ ξ 0) hξD
    (by
      rw [← hξ0, 𝒩.hshadow_eq ξ]
      exact (𝒩.hv_lin ξ 0).2.2.1.trans (𝒩.hrSh_sep.trans (min_le_left _ _)))
    hs1_le hs2_le hfwd_asymp hbwd_asymp

/-- Existence of a fixed small-step shadowing cover adapted to any cross-section family `𝒟` on a
hyperbolic flow basic set `Λ`. -/
public theorem exists_stepShadowCover
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
    (𝒟 : CrossSectionFamily B) :
    Nonempty (StepShadowCover 𝒟) := by
  classical
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hLsp_pos : 0 < B.Lsp := B.Lsp_pos
  have hcDist_pos : 0 < 𝒜.cDist := 𝒜.cDist_pos
  let t₀ : ℝ := 𝒟.τD / 8
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity [𝒟.τD_pos]
  have ht₀_two_le1 : 2 * t₀ ≤ 1 := by
    have hα : 𝒟.α ≤ 1 / 4 := 𝒟.α_le.trans (min_le_left _ _)
    dsimp only [t₀]; linarith [𝒟.τD_le, 𝒟.α_pos]
  have ht₀_le1 : t₀ ≤ 1 := by linarith
  let nMax : ℕ := ⌈𝒟.α / t₀⌉₊ + 4
  have hnMax_ge : 𝒟.α / t₀ + 2 ≤ (nMax : ℝ) := by
    dsimp only [nMax]; push_cast; linarith [Nat.le_ceil (𝒟.α / t₀)]
  obtain ⟨Q⟩ := exists_flowShadowing_params hΛ h 𝒜 ht₀_pos le_rfl
  have hCE_pos : 0 < Q.CE := Q.cE_pos.trans_le Q.cE_le_CE
  have h1θ_pos : 0 < 1 - Q.θ := by linarith [Q.θ_lt_one]
  have hB1Q_pos : 0 < max Q.BCh 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBChQ_pos : 0 < Q.BCh := Q.BCh_pos
  let δProjQ : ℝ := min (𝒜.δAt / 2) (𝒜.cDist * Q.rBox / (4 * max Q.BCh 1))
  have hδProjQ_pos : 0 < δProjQ :=
    lt_min (half_pos 𝒜.δAt_pos) (div_pos (mul_pos hcDist_pos Q.rBox_pos) (by positivity))
  let C0 : ℝ := Q.CE * (2 * Q.BCh / 𝒜.cDist) * B.Lsp
  let CshE : ℝ := C0 / (Q.cE * (1 - Q.θ))
  let Csh : ℝ := 𝒜.CNorm * CshE
  let CshT : ℝ := Q.Cs * (CshE + 1) + 2 * Q.BCh / 𝒜.cDist
  let CprojP : ℝ := 4 * P.BCh * B.Lsp / 𝒜.cDist
  let Cdt : ℝ := (2 * Q.BCh / 𝒜.cDist) * B.Lsp * 𝒜.CNorm
  let Cme : ℝ := (2 * Q.CE / Q.cE) * CshE
  let CbrT : ℝ := Cdt * Cme / (1 - Q.θ)
  let CbrD : ℝ := B.Lsp * (B.Ltm * Cdt / (1 - Q.θ) + 𝒜.CNorm) * Cme
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  have hCshE_pos : 0 < CshE := div_pos hC0_pos (mul_pos Q.cE_pos h1θ_pos)
  have hCsh_pos : 0 < Csh := mul_pos hCNorm_pos hCshE_pos
  have hCshT_pos : 0 < CshT :=
    add_pos (mul_pos Q.Cs_pos (by linarith)) (by positivity)
  have hCprojP_pos : 0 < CprojP := by positivity [P.BCh_pos]
  have hCdt_pos : 0 < Cdt := by positivity
  have hCme_pos : 0 < Cme := by positivity [Q.cE_pos]
  have hCbrT_pos : 0 < CbrT := div_pos (mul_pos hCdt_pos hCme_pos) h1θ_pos
  have hCbrD_pos : 0 < CbrD := by positivity [B.Ltm_pos]
  have hrMin_ex : ∃ rMin : ℝ, 0 < rMin ∧ ∀ k : Fin 𝒟.count, rMin ≤ 𝒟.rad k := by
    let RS : Finset ℝ := insert 1 (Finset.univ.image 𝒟.rad)
    have hne : RS.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    refine ⟨RS.min' hne, ?_, fun k ↦ Finset.min'_le RS _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem 𝒟.rad (Finset.mem_univ k)))⟩
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr'
      exact 𝒟.rad_pos k
  obtain ⟨rMin, hrMin_pos, hrMin_le⟩ := hrMin_ex
  let b1 : ℝ := min Q.δSh (δProjQ / (2 * (B.Lsp * Csh + B.Lsp + 1)))
  let b2 : ℝ := min (min (Q.rBox / 4) (P.rBox / 4) / CshE)
    (min (Q.ρH / (2 * Q.CE * (2 * Q.BCh / 𝒜.cDist)))
      (Q.rBox / (4 * max Q.BCh 1) / (4 * Q.BCh / 𝒜.cDist)))
  let b3 : ℝ := min (min (B.ρBrInner / 4) (B.δProj / 4) / (2 * B.Lsp * Csh))
    (min (rMin / (8 * bracketFac B) / (CprojP * Csh))
      ((t₀ / 10) / (2 * CprojP * Csh + 2 * (nMax : ℝ) * CshT + 1)))
  let b4 : ℝ := min (min (B.δT / 2) (1 / 2) / CbrT)
    (min (B.δSep / 4 / CbrD) (min (B.δSep / 4) (B.ρBr) / Csh))
  have hb1_den : 0 < 2 * (B.Lsp * Csh + B.Lsp + 1) := by positivity
  have hb2_den1 : 0 < 2 * Q.CE * (2 * Q.BCh / 𝒜.cDist) := by positivity
  have hb2_den2 : 0 < 4 * Q.BCh / 𝒜.cDist := by positivity
  have hb3_den1 : 0 < 2 * B.Lsp * Csh := by positivity
  have hb3_den3 : 0 < 2 * CprojP * Csh + 2 * (nMax : ℝ) * CshT + 1 := by positivity
  have hb1_pos : 0 < b1 := lt_min Q.δSh_pos (div_pos hδProjQ_pos hb1_den)
  have hb2_pos : 0 < b2 :=
    lt_min (div_pos (lt_min (by positivity [Q.rBox_pos]) (by positivity [P.rBox_pos])) hCshE_pos)
      (lt_min (div_pos Q.ρH_pos hb2_den1)
        (div_pos (div_pos Q.rBox_pos (by positivity)) hb2_den2))
  have hb3_pos : 0 < b3 :=
    lt_min (div_pos (lt_min (by positivity [B.ρBrInner_pos]) (by positivity [B.δProj_pos]))
        hb3_den1)
      (lt_min (div_pos (div_pos hrMin_pos (by positivity [bracketFac_pos B])) (by positivity))
        (div_pos (by positivity) hb3_den3))
  have hb4_pos : 0 < b4 :=
    lt_min (div_pos (lt_min (by positivity [B.δT_pos]) (by norm_num)) hCbrT_pos)
      (lt_min (div_pos (by positivity [B.δSep_pos]) hCbrD_pos)
        (div_pos (lt_min (by positivity [B.δSep_pos]) B.ρBr_pos) hCsh_pos))
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < b1 ∧ δ < b2 ∧ δ < b3 ∧ δ < b4 := by
    have hb_pos : 0 < min (min b1 b2) (min b3 b4) :=
      lt_min (lt_min hb1_pos hb2_pos) (lt_min hb3_pos hb4_pos)
    have hlt : min (min b1 b2) (min b3 b4) / 2 < min (min b1 b2) (min b3 b4) :=
      half_lt_self hb_pos
    exact ⟨min (min b1 b2) (min b3 b4) / 2, half_pos hb_pos,
      hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨δ, hδ_pos, hδ_lt_b1, hδ_lt_b2, hδ_lt_b3, hδ_lt_b4⟩ := hδ_ex
  let γ : ℝ := δ / (B.Lsp + 1)
  have hγ_pos : 0 < γ := div_pos hδ_pos (by linarith)
  have hγ_le_δ : γ ≤ δ := div_le_self hδ_pos.le (by linarith [B.Lsp_ge_one])
  let rShE : ℝ := CshE * δ
  let rSh : ℝ := Csh * δ
  let epsS : ℝ := CshT * δ
  let epsProj : ℝ := CprojP * rSh
  have hδ_Sh : δ ≤ Q.δSh := hδ_lt_b1.le.trans (min_le_left _ _)
  have hδ_b1r : δ * (2 * (B.Lsp * Csh + B.Lsp + 1)) < δProjQ :=
    (lt_div_iff₀ hb1_den).mp (hδ_lt_b1.trans_le (min_le_right _ _))
  have hLspCsh_nn : 0 ≤ B.Lsp * Csh := mul_nonneg hLsp_pos.le hCsh_pos.le
  have hδ_ball_step : B.Lsp * rSh + δ < δProjQ := by
    calc B.Lsp * rSh + δ = δ * (B.Lsp * Csh + 1) := by dsimp only [rSh]; ring
      _ ≤ δ * (2 * (B.Lsp * Csh + B.Lsp + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ < δProjQ := hδ_b1r
  have hδ_LspProj : B.Lsp * δ < δProjQ := by
    calc B.Lsp * δ = δ * B.Lsp := mul_comm _ _
      _ ≤ δ * (2 * (B.Lsp * Csh + B.Lsp + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ < δProjQ := hδ_b1r
  have hrShE_rBox : rShE ≤ min (Q.rBox / 4) (P.rBox / 4) := by
    have h2 := (le_div_iff₀ hCshE_pos).mp (hδ_lt_b2.le.trans (min_le_left _ _))
    dsimp only [rShE]; linarith
  have hγ_ρH : Q.CE * (2 * Q.BCh / 𝒜.cDist) * γ ≤ Q.ρH := by
    have h2 : δ * (2 * Q.CE * (2 * Q.BCh / 𝒜.cDist)) ≤ Q.ρH :=
      (le_div_iff₀ hb2_den1).mp (hδ_lt_b2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 ≤ Q.CE * (2 * Q.BCh / 𝒜.cDist) := by positivity
    calc Q.CE * (2 * Q.BCh / 𝒜.cDist) * γ
        ≤ Q.CE * (2 * Q.BCh / 𝒜.cDist) * δ := mul_le_mul_of_nonneg_left hγ_le_δ hpos
      _ ≤ δ * (2 * Q.CE * (2 * Q.BCh / 𝒜.cDist)) := by
          have : 0 ≤ Q.CE * (2 * Q.BCh / 𝒜.cDist) * δ := mul_nonneg hpos hδ_pos.le
          linarith
      _ ≤ Q.ρH := h2
  have hγ_time : (4 * Q.BCh / 𝒜.cDist) * γ ≤ Q.rBox / (4 * max Q.BCh 1) := by
    have h2 : δ * (4 * Q.BCh / 𝒜.cDist) ≤ Q.rBox / (4 * max Q.BCh 1) :=
      (le_div_iff₀ hb2_den2).mp (hδ_lt_b2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc (4 * Q.BCh / 𝒜.cDist) * γ ≤ (4 * Q.BCh / 𝒜.cDist) * δ :=
          mul_le_mul_of_nonneg_left hγ_le_δ hb2_den2.le
      _ = δ * (4 * Q.BCh / 𝒜.cDist) := mul_comm _ _
      _ ≤ Q.rBox / (4 * max Q.BCh 1) := h2
  have hrSh_br : 2 * B.Lsp * rSh ≤ min (B.ρBrInner / 4) (B.δProj / 4) := by
    have h2 := (le_div_iff₀ hb3_den1).mp (hδ_lt_b3.le.trans (min_le_left _ _))
    calc 2 * B.Lsp * rSh = δ * (2 * B.Lsp * Csh) := by dsimp only [rSh]; ring
      _ ≤ min (B.ρBrInner / 4) (B.δProj / 4) := h2
  have hepsProj_rad : ∀ k : Fin 𝒟.count,
      epsProj ≤ 𝒟.rad k / (8 * bracketFac B) := fun k ↦ by
    have h2 : δ * (CprojP * Csh) ≤ rMin / (8 * bracketFac B) :=
      (le_div_iff₀ (mul_pos hCprojP_pos hCsh_pos)).mp
        (hδ_lt_b3.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : rMin / (8 * bracketFac B) ≤ 𝒟.rad k / (8 * bracketFac B) :=
      div_le_div_of_nonneg_right (hrMin_le k) (by positivity [bracketFac_pos B])
    calc epsProj = δ * (CprojP * Csh) := by dsimp only [epsProj, rSh]; ring
      _ ≤ rMin / (8 * bracketFac B) := h2
      _ ≤ 𝒟.rad k / (8 * bracketFac B) := h3
  have hdrift_small : 2 * epsProj + 2 * (nMax : ℝ) * epsS < t₀ / 10 := by
    have h2 : δ * (2 * CprojP * Csh + 2 * (nMax : ℝ) * CshT + 1) < t₀ / 10 :=
      (lt_div_iff₀ hb3_den3).mp
        (hδ_lt_b3.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h3 : 2 * epsProj + 2 * (nMax : ℝ) * epsS + δ =
        δ * (2 * CprojP * Csh + 2 * (nMax : ℝ) * CshT + 1) := by
      dsimp only [epsProj, rSh, epsS]; ring
    linarith
  have heps_half : epsS ≤ t₀ / 2 := by
    have hepsProj_pos : 0 < epsProj := mul_pos hCprojP_pos (mul_pos hCsh_pos hδ_pos)
    have hepsS_pos : 0 < epsS := mul_pos hCshT_pos hδ_pos
    have hn1 : (1 : ℝ) ≤ (nMax : ℝ) := by
      have : 0 ≤ 𝒟.α / t₀ := div_nonneg 𝒟.α_pos.le ht₀_pos.le
      linarith [hnMax_ge]
    have h2 : epsS ≤ (nMax : ℝ) * epsS := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hepsS_pos.le
    linarith [hdrift_small, hepsProj_pos, h2]
  have hbrT_le : CbrT * δ ≤ min (B.δT / 2) (1 / 2) := by
    have h2 := (le_div_iff₀ hCbrT_pos).mp (hδ_lt_b4.le.trans (min_le_left _ _))
    linarith
  have hbrD_le : CbrD * δ ≤ B.δSep / 4 := by
    have h2 := (le_div_iff₀ hCbrD_pos).mp
      (hδ_lt_b4.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hrSh_sep : rSh ≤ min (B.δSep / 4) B.ρBr := by
    have h2 := (le_div_iff₀ hCsh_pos).mp
      (hδ_lt_b4.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp only [rSh]; linarith
  have hcov : Λ ⊆ ⋃ p : Λ, Metric.ball p.1 γ :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hγ_pos⟩
  obtain ⟨Sfin, hSfin⟩ := h.2.1.elim_finite_subcover (fun p : Λ ↦ Metric.ball p.1 γ)
    (fun _ ↦ Metric.isOpen_ball) hcov
  let q : ℕ := Fintype.card Sfin
  let eFin : Fin q ≃ Sfin := (Fintype.equivFin Sfin).symm
  let p : Fin q → M := fun i ↦ (eFin i).1.1
  have hpΛ : ∀ i : Fin q, p i ∈ Λ := fun i ↦ (eFin i).1.2
  have hnet : ∀ y ∈ Λ, ∃ i : Fin q, dist y (p i) < γ := fun y hy ↦ by
    obtain ⟨u, huS, hyu⟩ := Set.mem_iUnion₂.mp (hSfin hy)
    refine ⟨eFin.symm ⟨u, huS⟩, ?_⟩
    simpa only [p, Equiv.apply_symm_apply, Metric.mem_ball] using hyu
  let a0 : Fin 𝒜.L := ⟨0, 𝒜.L_pos⟩
  let a : Fin q → Fin 𝒜.L := fun i ↦ atlasChartOf 𝒜 a0 (p i)
  have ha : ∀ i : Fin q, Metric.ball (p i) 𝒜.δAt ⊆ 𝒜.innerSet (a i) :=
    fun i ↦ atlasChartOf_spec 𝒜 a0 (hpΛ i)
  let adj : Fin q → Fin q → Prop := fun i j ↦ dist (φ t₀ (p i)) (p j) ≤ δ
  have hshad : ∀ w : TwoSidedMarkovSpace adj,
      ∃! v : ℤ → E,
        (∀ n, chartTimeForm h 𝒜 (a (w.1 n)) (p (w.1 n)) (v n) = 0 ∧
          chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (v n) ≤ Q.ρH) ∧
        (∀ n, transStep h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
          (p (w.1 (n + 1))) t₀ (v n) = v (n + 1)) := fun w ↦
    Q.shadowing (fun n ↦ p (w.1 n)) (fun n ↦ a (w.1 n)) (fun _ ↦ t₀)
      (fun n ↦ hpΛ (w.1 n)) (fun n ↦ ha (w.1 n)) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun n ↦ (w.2 n).trans hδ_Sh)
  let vCoord : TwoSidedMarkovSpace adj → ℤ → E :=
    fun w ↦ Classical.choose (hshad w).exists
  have hv_spec : ∀ w : TwoSidedMarkovSpace adj,
      (∀ n, chartTimeForm h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n) = 0 ∧
        chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (vCoord w n) ≤ Q.ρH) ∧
      (∀ n, transStep h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
        (p (w.1 (n + 1))) t₀ (vCoord w n) = vCoord w (n + 1)) :=
    fun w ↦ Classical.choose_spec (hshad w).exists
  have hv_uniq : ∀ (w : TwoSidedMarkovSpace adj) (u : ℤ → E),
      (∀ n, chartTimeForm h 𝒜 (a (w.1 n)) (p (w.1 n)) (u n) = 0 ∧
        chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (u n) ≤ Q.ρH) →
      (∀ n, transStep h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
        (p (w.1 (n + 1))) t₀ (u n) = u (n + 1)) →
      u = vCoord w := fun w u hu1 hu2 ↦ (hshad w).unique ⟨hu1, hu2⟩ (hv_spec w)
  have hLipBack : ∀ t ∈ Set.Icc t₀ t₀, ∀ x ∈ Λ, ∀ y ∈ Λ,
      dist (φ (-t) x) (φ (-t) y) ≤ B.Lsp * dist x y := fun t ht x hx y hy ↦
    B.flow_space_lip (-t)
      ⟨by linarith [ht.2, ht₀_le1], by linarith [ht.1, ht₀_pos]⟩ x hx y hy
  have hv_lin : ∀ (w : TwoSidedMarkovSpace adj) (n : ℤ),
      chartAdapH h 𝒜 Q.μ Q.T (a (w.1 n)) (p (w.1 n)) (vCoord w n) ≤
        (C0 / (1 - Q.θ)) * δ ∧
      ‖vCoord w n‖ ≤ rShE ∧
      dist (flowBox h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n)) (p (w.1 n)) ≤ rSh ∧
      |transTimeShift h 𝒜 Q.rBox (a (w.1 n)) (a (w.1 (n + 1))) (p (w.1 n))
        (p (w.1 (n + 1))) t₀ (vCoord w n)| ≤ Q.Cs * (CshE + 1) * δ := fun w n ↦
    Q.shadow_norm_le_of_jump B.Lsp_ge_one hδ_pos.le hδ_Sh hδ_LspProj hLipBack
      (fun k ↦ hpΛ (w.1 k)) (fun k ↦ ha (w.1 k)) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun k ↦ w.2 k) (hv_spec w).1 (hv_spec w).2 n
  have hv_Λ : ∀ (w : TwoSidedMarkovSpace adj) (n : ℤ),
      flowBox h 𝒜 (a (w.1 n)) (p (w.1 n)) (vCoord w n) ∈ Λ := fun w n ↦
    Q.shadow_mem_Lambda (fun k ↦ p (w.1 k)) (fun k ↦ a (w.1 k)) (fun _ ↦ t₀) (vCoord w)
      (fun k ↦ hpΛ (w.1 k)) (fun k ↦ ha (w.1 k)) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun k ↦ (w.2 k).trans hδ_Sh) (hv_spec w).1 (hv_spec w).2 n
  have hv_shift : ∀ (w : TwoSidedMarkovSpace adj) (n : ℤ),
      vCoord (twoSidedMarkovShift adj w) n = vCoord w (n + 1) := by
    intro w
    have heq : (fun n : ℤ ↦ vCoord w (n + 1)) = vCoord (twoSidedMarkovShift adj w) :=
      hv_uniq (twoSidedMarkovShift adj w) (fun n ↦ vCoord w (n + 1))
        (fun n ↦ by simpa only [twoSidedMarkovShift_coe_apply] using (hv_spec w).1 (n + 1))
        (fun n ↦ by
          simpa only [twoSidedMarkovShift_coe_apply, add_assoc] using (hv_spec w).2 (n + 1))
    intro n; exact (congrFun heq n).symm
  let shadow : TwoSidedMarkovSpace adj → M :=
    fun w ↦ flowBox h 𝒜 (a (w.1 0)) (p (w.1 0)) (vCoord w 0)
  let stepTime : TwoSidedMarkovSpace adj → ℝ := fun w ↦
    t₀ - transTimeShift h 𝒜 Q.rBox (a (w.1 0)) (a (w.1 1)) (p (w.1 0)) (p (w.1 1)) t₀
      (vCoord w 0)
  have hshadow_shift : ∀ w : TwoSidedMarkovSpace adj,
      shadow (twoSidedMarkovShift adj w) = φ (stepTime w) (shadow w) := fun w ↦ by
    have hsp := Q.step_props (a (w.1 0)) (a (w.1 1)) (p (w.1 0)) (p (w.1 1)) t₀
      (hpΛ _) (ha _) (hpΛ _) (ha _) ⟨le_rfl, le_rfl⟩ ((w.2 0).trans hδ_Sh)
    have h1 := (hsp.1 (vCoord w 0) ((hv_spec w).1 0).1 ((hv_spec w).1 0).2).1
    have h2 := (hv_spec w).2 0
    simp only [zero_add] at h2
    rw [h2] at h1
    simpa only [shadow, stepTime, twoSidedMarkovShift_coe_apply, zero_add, hv_shift w 0] using h1
  have hstep_close : ∀ w : TwoSidedMarkovSpace adj,
      |stepTime w - t₀| ≤ epsS := fun w ↦ by
    have h1 : stepTime w - t₀ =
        -transTimeShift h 𝒜 Q.rBox (a (w.1 0)) (a (w.1 1)) (p (w.1 0)) (p (w.1 1)) t₀
          (vCoord w 0) := by dsimp only [stepTime]; ring
    rw [h1, abs_neg]
    have h2 : |transTimeShift h 𝒜 Q.rBox (a (w.1 0)) (a (w.1 1)) (p (w.1 0)) (p (w.1 1)) t₀
        (vCoord w 0)| ≤ Q.Cs * (CshE + 1) * δ := by
      simpa only [zero_add] using (hv_lin w 0).2.2.2
    exact h2.trans (by
      dsimp only [epsS, CshT]
      have : 0 ≤ (2 * Q.BCh / 𝒜.cDist) * δ := by positivity
      linarith)
  let 𝒩 : StepShadowNet 𝒟 := {
    t₀ := t₀, Q := Q, δProjQ := δProjQ, C0 := C0, CshE := CshE, CshT := CshT,
    Cdt := Cdt, Cme := Cme, CbrT := CbrT, CbrD := CbrD, δ := δ, γ := γ,
    rShE := rShE, rSh := rSh, epsS := epsS, q := q, p := p, a := a, adj := adj,
    vCoord := vCoord, shadow := shadow, stepTime := stepTime,
    ht₀_pos := ht₀_pos, ht₀_le1 := ht₀_le1, ht₀_two_le1 := ht₀_two_le1,
    hδProjQ_eq := rfl, hδProjQ_pos := hδProjQ_pos, hCshE_pos := hCshE_pos,
    hCdt_eq := rfl, hCdt_pos := hCdt_pos, hCme_eq := rfl, hCme_pos := hCme_pos,
    hCbrT_eq := rfl, hCbrD_eq := rfl, hδ_pos := hδ_pos, hγ_eq := rfl,
    hγ_pos := hγ_pos, hγ_le_δ := hγ_le_δ, hrShE_eq := rfl, hepsS_eq := rfl,
    hCshT_eq := rfl, heps_half := heps_half, hδ_Sh := hδ_Sh,
    hδ_ball_step := hδ_ball_step, hδ_LspProj := hδ_LspProj, hrShE_rBox := hrShE_rBox,
    hγ_ρH := hγ_ρH, hγ_time := hγ_time, hbrT_le := hbrT_le, hbrD_le := hbrD_le,
    hrSh_sep := hrSh_sep, hpΛ := hpΛ, hnet := hnet, ha := ha,
    hadj_eq := fun _ _ ↦ Iff.rfl, hv_spec := hv_spec, hv_uniq := hv_uniq,
    hv_lin := hv_lin, hv_Λ := hv_Λ, hshadow_eq := fun _ ↦ rfl,
    hstepTime_eq := fun _ ↦ rfl, hshadow_shift := hshadow_shift,
    hstep_close := hstep_close }
  exact ⟨{
    tStep := t₀, nMax := nMax, q := q, center := p, chartIdx := a, adj := adj,
    shadow := shadow, stepTime := stepTime, rSh := rSh, epsS := epsS,
    epsProj := epsProj, tStep_eq := rfl, nMax_ge := hnMax_ge, center_mem := hpΛ,
    chart_cover := ha, rSh_pos := mul_pos hCsh_pos hδ_pos,
    epsS_pos := mul_pos hCshT_pos hδ_pos,
    epsProj_pos := mul_pos hCprojP_pos (mul_pos hCsh_pos hδ_pos), epsProj_eq := rfl,
    drift_small := hdrift_small, rSh_small_br := hrSh_br,
    rSh_small_rad := hepsProj_rad, shadow_mem := fun w ↦ hv_Λ w 0,
    shadow_dist := fun w ↦ (hv_lin w 0).2.2.1,
    shadow_continuous := 𝒩.shadow_continuous, shadow_shift := hshadow_shift,
    stepTime_close := hstep_close, cover_Lambda := 𝒩.cover_Lambda,
    shadow_splice := 𝒩.shadow_splice }⟩

end StepShadowing

end Dynamics
