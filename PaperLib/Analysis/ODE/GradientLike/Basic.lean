/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import PaperLib.Dynamics.TransientCenter.Basic

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Gradient-Like Flows, Orbital-Derivative Limit Vanishing, and Levinson Global Stability

Core theory of system limit sets, orbital-derivative vanishing along limit sets without properness
or integration, gradient-like flows, equilibrium and periodic-orbit characterizations, Levinson
dissipativity, and global stability.

## Main declarations

* `ODE.limitSet`, `ODE.limitSet_def`, `ODE.mem_limitSet_iff`, `ODE.omegaLimitSet_subset_limitSet`,
  `ODE.omegaLimitSet_comp_homeomorph`, `ODE.limitSet_congr_homeomorph`,
  `ODE.omegaLimitSet_comp_mul_pos`.
* `ODE.monotone_comp_of_isFlowOf_of_orbitalDeriv_nonneg`,
  `ODE.comp_le_of_mem_omegaLimitSet_of_isFlowOf`,
  `ODE.eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le`,
  `ODE.eq_zero_of_mem_limitSet_of_orbitalDeriv_le`,
  `ODE.eq_zero_of_mem_omegaLimitSet_of_le_inner_gradient`,
  `ODE.eq_zero_of_mem_limitSet_of_le_inner_gradient`.
* `ODE.IsGradientLike`, `ODE.isGradientLike_def`, `ODE.isGradientLike_iff`,
  `ODE.isGradientLike_iff_limitSet_subset`, `ODE.IsGradientLike.eq_zero_of_mem_omegaLimitSet`,
  `ODE.IsGradientLike.eq_zero_of_mem_limitSet`, `ODE.isGradientLike_congr_homeomorph`,
  `ODE.isGradientLike_of_norm_sq_le_orbitalDeriv`,
  `ODE.isGradientLike_of_norm_sq_le_inner_gradient`,
  `ODE.isStationaryPoint_flow_iff_forall_eq`, `ODE.eq_zero_of_isFlowOf_of_isStationaryPoint`,
  `ODE.forall_eq_of_isFlowOf_of_locallyLipschitz_of_eq_zero`,
  `ODE.isStationaryPoint_flow_iff_eq_zero_of_locallyLipschitz`,
  `ODE.isStationaryPoint_flow_iff_eq_zero`, `ODE.stationarySet_flow_eq_zeroSet`,
  `ODE.limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv`,
  `ODE.limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv_of_contDiff`,
  `ODE.limitSet_eq_zeroSet_of_norm_sq_le_inner_gradient`,
  `ODE.eq_const_of_isFlowOf_of_isGradientLike_of_isPeriod`.
* `ODE.IsLevinsonDissipative`, `ODE.isLevinsonDissipative_def`, `ODE.isLevinsonDissipative_iff`,
  `ODE.isLevinsonDissipative_of_isUltimatelyDissipative`,
  `ODE.IsLevinsonDissipative.isBounded_image_Ici_from`,
  `ODE.IsLevinsonDissipative.isBounded_image_Ici`,
  `ODE.IsLevinsonDissipative.isCompact_closure_image_Ici`,
  `ODE.IsGloballyStable`, `ODE.isGloballyStable_def`, `ODE.isGloballyStable_iff`,
  `ODE.IsGloballyStable.isGradientLike`, `ODE.IsGloballyStable.isBounded_image_Ici`,
  `ODE.isGloballyStable_of_isGradientLike_of_isLevinsonDissipative`,
  `ODE.IsGloballyStable.nonempty_omegaLimitSet`,
  `ODE.IsGloballyStable.tendsto_infDist_zeroSet_of_isCompact_closure`,
  `ODE.IsGloballyStable.tendsto_infDist_zeroSet`,
  `ODE.isGloballyStable_of_norm_sq_le_orbitalDeriv_of_isLevinsonDissipative`,
  `ODE.IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_orbitalDeriv`,
  `ODE.IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_inner_gradient`,
  `ODE.isGloballyStable_congr_homeomorph`, `ODE.isGloballyStable_congr_continuousLinearEquiv`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped InnerProductSpace

namespace ODE

/-! ### 1. System Limit Sets -/

section LimitSet

variable {X : Type*} [TopologicalSpace X]

/-- The **limit set** of a family of maps `φ : ℝ → X → X` on a topological space `X`, defined as
the union $\bigcup_{x \in X} \omega(x, \varphi)$ of all forward trajectory $\omega$-limit sets. -/
def limitSet (φ : ℝ → X → X) : Set X :=
  ⋃ x : X, omegaLimitSet (fun t ↦ φ t x)

/-- Definitional expansion of `ODE.limitSet`. -/
theorem limitSet_def (φ : ℝ → X → X) :
    limitSet φ = ⋃ x : X, omegaLimitSet (fun t ↦ φ t x) := rfl

/-- Pointwise membership characterization for `ODE.limitSet`. -/
@[simp, grind =]
theorem mem_limitSet_iff {φ : ℝ → X → X} {y : X} :
    y ∈ limitSet φ ↔ ∃ x : X, y ∈ omegaLimitSet (fun t ↦ φ t x) :=
  mem_iUnion

/-- Every trajectory $\omega$-limit set is contained in `ODE.limitSet`. -/
theorem omegaLimitSet_subset_limitSet (φ : ℝ → X → X) (x : X) :
    omegaLimitSet (fun t ↦ φ t x) ⊆ limitSet φ :=
  subset_iUnion (fun x ↦ omegaLimitSet (fun t ↦ φ t x)) x

/-- A homeomorphism `e : X ≃ₜ Y` transports trajectory $\omega$-limit sets via image. -/
theorem omegaLimitSet_comp_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (γ : ℝ → X) :
    omegaLimitSet (e ∘ γ) = e '' omegaLimitSet γ := by
  rw [omegaLimitSet_eq_iInter_closure, omegaLimitSet_eq_iInter_closure,
    Set.image_iInter e.bijective]
  refine iInter_congr fun t ↦ ?_
  rw [image_comp, ← e.image_closure]

/-- A topological conjugacy between flows transports `ODE.limitSet` via image. -/
theorem limitSet_congr_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {φ : Flow ℝ X} {ψ : Flow ℝ Y} (hconj : Flow.IsSemiconjugacy e φ ψ) :
    limitSet ψ = e '' limitSet φ := by
  ext y
  simp only [mem_limitSet_iff, mem_image]
  constructor
  · rintro ⟨z, hz⟩
    have hfun : (fun t ↦ ψ t z) = e ∘ fun t ↦ φ t (e.symm z) := by
      ext t
      simpa only [Function.comp_apply, e.apply_symm_apply] using
        (hconj.semiconj t (e.symm z)).symm
    rw [hfun, omegaLimitSet_comp_homeomorph] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, ⟨e.symm z, hw⟩, rfl⟩
  · rintro ⟨w, ⟨x, hx⟩, rfl⟩
    refine ⟨e x, ?_⟩
    have hfun : (fun t ↦ ψ t (e x)) = e ∘ fun t ↦ φ t x := by
      ext t
      exact (hconj.semiconj t x).symm
    rw [hfun, omegaLimitSet_comp_homeomorph]
    exact ⟨w, hx, rfl⟩

/-- Positive linear time-rescaling `t ↦ c * t` (`0 < c`) preserves `ODE.omegaLimitSet`. -/
theorem omegaLimitSet_comp_mul_pos (γ : ℝ → X) {c : ℝ} (hc : 0 < c) :
    omegaLimitSet (fun t ↦ γ (c * t)) = omegaLimitSet γ := by
  rw [omegaLimitSet_eq_iInter_closure, omegaLimitSet_eq_iInter_closure]
  refine Subset.antisymm (iInter_mono' fun t ↦ ⟨t / c, ?_⟩)
      (iInter_mono' fun t ↦ ⟨c * t, ?_⟩)
  · refine closure_mono ?_
    rintro y ⟨s, hs, rfl⟩
    refine ⟨c * s, ?_, rfl⟩
    calc
      t = c * (t / c) := by field_simp
      _ ≤ c * s := mul_le_mul_of_nonneg_left hs hc.le
  · refine closure_mono ?_
    rintro y ⟨s, hs, rfl⟩
    refine ⟨s / c, (le_div_iff₀' hc).mpr hs, ?_⟩
    have hmul : c * (s / c) = s := by field_simp
    dsimp only
    rw [hmul]

end LimitSet

/-! ### 2. Core Orbital-Derivative Vanishing Without Properness or Integrals -/

section OrbitalDerivVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any flow `φ` of `f`, if `V` is differentiable and has nonnegative orbital derivative
everywhere, then `t ↦ V (φ t x)` is monotone on `ℝ`. -/
theorem monotone_comp_of_isFlowOf_of_orbitalDeriv_nonneg {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hV : Differentiable ℝ V)
    (hnonneg : ∀ z, 0 ≤ Dynamics.orbitalDeriv f V z) (x : E) :
    Monotone (fun t : ℝ ↦ V (φ t x)) :=
  monotone_of_hasDerivAt_nonneg (fun t ↦ hφ.hasDerivAt_comp_orbitalDeriv (hV (φ t x)))
    (fun t ↦ hnonneg (φ t x))

/-- Along any flow `φ` of `f` with nonnegative orbital derivative of `V`, every point `y` in the
$\omega$-limit set of `x` satisfies `V (φ t x) ≤ V y` for all `t : ℝ`. -/
theorem comp_le_of_mem_omegaLimitSet_of_isFlowOf {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    {x y : E} (hφ : Dynamics.IsFlowOf φ f) (hV : Differentiable ℝ V)
    (hnonneg : ∀ z, 0 ≤ Dynamics.orbitalDeriv f V z)
    (hy : y ∈ omegaLimitSet (fun t ↦ φ t x)) (t : ℝ) :
    V (φ t x) ≤ V y := by
  have hmono : Monotone (fun s : ℝ ↦ V (φ s x)) :=
    monotone_comp_of_isFlowOf_of_orbitalDeriv_nonneg hφ hV hnonneg x
  have hmem : y ∈ closure ((fun s ↦ φ s x) '' Ici t) := by
    rw [omegaLimitSet_eq_iInter_closure] at hy
    exact mem_iInter.mp hy t
  have hsub : (fun s ↦ φ s x) '' Ici t ⊆ {z : E | V (φ t x) ≤ V z} := by
    rintro z ⟨s, hs, rfl⟩
    exact hmono hs
  have hclosed : IsClosed {z : E | V (φ t x) ≤ V z} :=
    isClosed_le continuous_const hV.continuous
  exact (closure_minimal hsub hclosed) hmem

private lemma stay_in_closedBall_of_isFlowOf {φ : Flow ℝ E} {f : E → E}
    (hφ : Dynamics.IsFlowOf φ f) {y x : E} {r M : ℝ} (hM : 0 < M)
    (hbound : ∀ z ∈ Metric.closedBall y r, ‖f z‖ ≤ M)
    {t₁ : ℝ} (ht₁ : φ t₁ x ∈ Metric.ball y (r / 2)) :
    ∀ s ∈ Icc t₁ (t₁ + r / (2 * M)), φ s x ∈ Metric.closedBall y r := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_out⟩ := hnot
  let T₀ : ℝ := r / (2 * M)
  let S : Set ℝ := {s ∈ Icc t₁ (t₁ + T₀) | r ≤ dist (φ s x) y}
  have hcont_dist : Continuous (fun s : ℝ ↦ dist (φ s x) y) :=
    continuous_dist.comp ((φ.continuous continuous_id continuous_const).prodMk continuous_const)
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((isClosed_Ici (a := r)).preimage hcont_dist)
  have hS_ne : S.Nonempty := by
    refine ⟨s₀, hs₀_mem, ?_⟩
    rw [Metric.mem_closedBall, not_le] at hs₀_out
    exact hs₀_out.le
  have hS_bdd : BddBelow S := bddBelow_Icc.mono fun _ h ↦ h.1
  let t₂ : ℝ := sInf S
  have ht₂_mem : t₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := by
    refine lt_of_le_of_ne ht₂_mem.1.1 ?_
    intro heq
    have h1 : dist (φ t₁ x) y < r / 2 := Metric.mem_ball.mp ht₁
    have h2 : r ≤ dist (φ t₁ x) y := by simpa only [← heq] using ht₂_mem.2
    linarith [dist_nonneg (x := φ t₁ x) (y := y)]
  have hlt_on_Ico : ∀ s ∈ Ico t₁ t₂, dist (φ s x) y < r := by
    intro s hs
    by_contra hge
    rw [not_lt] at hge
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hge⟩
    exact not_lt_of_ge (csInf_le hS_bdd hsS) hs.2
  have hle_on_Icc : ∀ s ∈ Icc t₁ t₂, φ s x ∈ Metric.closedBall y r := by
    have hclosed_le : IsClosed {s : ℝ | dist (φ s x) y ≤ r} :=
      (isClosed_Iic (a := r)).preimage hcont_dist
    have hsub_Ico : Ico t₁ t₂ ⊆ {s : ℝ | dist (φ s x) y ≤ r} := fun s hs ↦ (hlt_on_Ico s hs).le
    have hsub_Icc : Icc t₁ t₂ ⊆ {s : ℝ | dist (φ s x) y ≤ r} := by
      rw [← closure_Ico ht₁_lt_t₂.ne]
      exact closure_minimal hsub_Ico hclosed_le
    intro s hs
    exact Metric.mem_closedBall.mpr (hsub_Icc hs)
  have h_mvt : ‖φ t₂ x - φ t₁ x‖ ≤ M * ‖t₂ - t₁‖ := by
    refine (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hφ x s).hasDerivWithinAt) (fun s hs ↦ hbound _ (hle_on_Icc s hs))
      ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht₁_lt_t₂.le)] at h_mvt
  have hmvt_half : ‖φ t₂ x - φ t₁ x‖ ≤ r / 2 := by
    calc
      ‖φ t₂ x - φ t₁ x‖ ≤ M * (t₂ - t₁) := h_mvt
      _ ≤ M * T₀ := mul_le_mul_of_nonneg_left (by linarith [ht₂_mem.1.2]) hM.le
      _ = r / 2 := by dsimp [T₀]; field_simp
  have hdist_lt : dist (φ t₂ x) y < r := by
    calc
      dist (φ t₂ x) y ≤ dist (φ t₂ x) (φ t₁ x) + dist (φ t₁ x) y := dist_triangle _ _ _
      _ = ‖φ t₂ x - φ t₁ x‖ + dist (φ t₁ x) y := by rw [dist_eq_norm]
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt hmvt_half (Metric.mem_ball.mp ht₁)
      _ = r := add_halves r
  exact not_lt_of_ge ht₂_mem.2 hdist_lt

/-- **Core orbital-derivative vanishing theorem**: in an arbitrary real normed space `E` (without
properness, $C^1$ regularity, or Bochner integration), if `φ` is a flow of `f`, `V` is Fréchet
differentiable everywhere, `0 ≤ g z ≤ Dynamics.orbitalDeriv f V z` everywhere, `f` and `g` are
continuous at `y`, and `y ∈ ODE.omegaLimitSet (fun t ↦ φ t x)`, then `g y = 0`. -/
theorem eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le {φ : Flow ℝ E} {f : E → E} {V g : E → ℝ}
    {x y : E} (hφ : Dynamics.IsFlowOf φ f) (hf : ContinuousAt f y) (hV : Differentiable ℝ V)
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ Dynamics.orbitalDeriv f V z)
    (hg_cont : ContinuousAt g y) (hy : y ∈ omegaLimitSet (fun t ↦ φ t x)) :
    g y = 0 := by
  by_contra hne
  have hg_pos : 0 < g y := lt_of_le_of_ne (hg_nonneg y) (Ne.symm hne)
  obtain ⟨δ₁, hδ₁, hf_ball⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hg_ball⟩ := Metric.continuousAt_iff.mp hg_cont (g y / 2) (half_pos hg_pos)
  let r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  let M : ℝ := ‖f y‖ + 1
  have hM : 0 < M := by positivity
  have hbound : ∀ z ∈ Metric.closedBall y r, ‖f z‖ ≤ M := by
    intro z hz
    have hdz : dist z y < δ₁ := (Metric.mem_closedBall.mp hz).trans_lt
      (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left δ₁ δ₂))
    have hfz : ‖f z - f y‖ < 1 := by simpa only [dist_eq_norm] using hf_ball hdz
    calc
      ‖f z‖ = ‖(f z - f y) + f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - f y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ 1 + ‖f y‖ := by linarith [hfz]
      _ = M := add_comm _ _
  have hg_lower : ∀ z ∈ Metric.closedBall y r, g y / 2 < g z := by
    intro z hz
    have hdz : dist z y < δ₂ := (Metric.mem_closedBall.mp hz).trans_lt
      (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right δ₁ δ₂))
    have hgz : |g z - g y| < g y / 2 := by simpa only [Real.dist_eq] using hg_ball hdz
    linarith [(abs_lt.mp hgz).1]
  let T₀ : ℝ := r / (2 * M)
  have hT₀ : 0 < T₀ := by positivity
  let ε : ℝ := (g y / 2) * T₀
  have hε : 0 < ε := mul_pos (half_pos hg_pos) hT₀
  obtain ⟨δ₃, hδ₃, hV_ball⟩ := Metric.continuousAt_iff.mp hV.continuous.continuousAt (ε / 2)
    (half_pos hε)
  let ρ : ℝ := min (r / 2) δ₃
  have hρ : 0 < ρ := lt_min (half_pos hr) hδ₃
  have hy_cl : y ∈ closure ((fun t ↦ φ t x) '' Ici 0) := by
    rw [omegaLimitSet_eq_iInter_closure] at hy
    exact mem_iInter.mp hy 0
  obtain ⟨_, ⟨t₁, _, rfl⟩, ht₁_ball⟩ := Metric.mem_closure_iff.mp hy_cl ρ hρ
  rw [dist_comm] at ht₁_ball
  have ht₁_r : φ t₁ x ∈ Metric.ball y (r / 2) :=
    Metric.mem_ball.mpr (ht₁_ball.trans_le (min_le_left _ _))
  have ht₁_V : φ t₁ x ∈ Metric.ball y δ₃ :=
    Metric.mem_ball.mpr (ht₁_ball.trans_le (min_le_right _ _))
  have hstay : ∀ s ∈ Icc t₁ (t₁ + T₀), φ s x ∈ Metric.closedBall y r :=
    stay_in_closedBall_of_isFlowOf hφ hM hbound ht₁_r
  let W : ℝ → ℝ := fun s ↦ V (φ s x) - (g y / 2) * s
  have hW_deriv : ∀ s : ℝ,
      HasDerivAt W (Dynamics.orbitalDeriv f V (φ s x) - g y / 2) s := by
    intro s
    have h1 := hφ.hasDerivAt_comp_orbitalDeriv (hV (φ s x))
    have h2 : HasDerivAt (fun u : ℝ ↦ (g y / 2) * u) (g y / 2) s := by
      convert (hasDerivAt_id' s).const_mul (g y / 2)
      ring
    exact h1.sub h2
  have hW_mono : MonotoneOn W (Icc t₁ (t₁ + T₀)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ (t₁ + T₀))
      (fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hW_deriv s).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    have h1 := hg_lower _ (hstay s (interior_subset hs))
    have h2 := hg_le (φ s x)
    linarith
  have hW_le : W t₁ ≤ W (t₁ + T₀) :=
    hW_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hcomp_le : V (φ (t₁ + T₀) x) ≤ V y :=
    comp_le_of_mem_omegaLimitSet_of_isFlowOf hφ hV (fun z ↦ (hg_nonneg z).trans (hg_le z)) hy
      (t₁ + T₀)
  have hV_diff : |V (φ t₁ x) - V y| < ε / 2 := by
    simpa only [Real.dist_eq] using hV_ball (Metric.mem_ball.mp ht₁_V)
  have hV_lower : V y - V (φ t₁ x) < ε / 2 := by linarith [(abs_lt.mp hV_diff).1]
  have hW_expand : ε ≤ V (φ (t₁ + T₀) x) - V (φ t₁ x) := by
    dsimp only [W, ε] at hW_le ⊢
    linarith
  linarith

/-- System-limit-set form of `ODE.eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le`. -/
theorem eq_zero_of_mem_limitSet_of_orbitalDeriv_le {φ : Flow ℝ E} {f : E → E} {V g : E → ℝ}
    {y : E} (hφ : Dynamics.IsFlowOf φ f) (hf : ContinuousAt f y) (hV : Differentiable ℝ V)
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ Dynamics.orbitalDeriv f V z)
    (hg_cont : ContinuousAt g y) (hy : y ∈ limitSet φ) :
    g y = 0 := by
  obtain ⟨x, hx⟩ := mem_limitSet_iff.mp hy
  exact eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le hφ hf hV hg_nonneg hg_le hg_cont hx

end OrbitalDerivVanishing

section OrbitalDerivVanishingInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space specialization of `ODE.eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le`,
expressed via the inner product `⟪gradient V z, f z⟫_ℝ`. -/
theorem eq_zero_of_mem_omegaLimitSet_of_le_inner_gradient {φ : Flow ℝ E} {f : E → E}
    {V g : E → ℝ} {x y : E} (hφ : Dynamics.IsFlowOf φ f) (hf : ContinuousAt f y)
    (hV : Differentiable ℝ V) (hg_nonneg : ∀ z, 0 ≤ g z)
    (hg_le : ∀ z, g z ≤ ⟪gradient V z, f z⟫_ℝ) (hg_cont : ContinuousAt g y)
    (hy : y ∈ omegaLimitSet (fun t ↦ φ t x)) :
    g y = 0 :=
  eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le hφ hf hV hg_nonneg
    (fun z ↦ by simpa only [Dynamics.orbitalDeriv_eq_inner_gradient] using hg_le z) hg_cont hy

/-- Hilbert-space system-limit-set specialization of
`ODE.eq_zero_of_mem_omegaLimitSet_of_le_inner_gradient`. -/
theorem eq_zero_of_mem_limitSet_of_le_inner_gradient {φ : Flow ℝ E} {f : E → E} {V g : E → ℝ}
    {y : E} (hφ : Dynamics.IsFlowOf φ f) (hf : ContinuousAt f y) (hV : Differentiable ℝ V)
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ ⟪gradient V z, f z⟫_ℝ)
    (hg_cont : ContinuousAt g y) (hy : y ∈ limitSet φ) :
    g y = 0 := by
  obtain ⟨x, hx⟩ := mem_limitSet_iff.mp hy
  exact eq_zero_of_mem_omegaLimitSet_of_le_inner_gradient hφ hf hV hg_nonneg hg_le hg_cont hx

end OrbitalDerivVanishingInner

/-! ### 3. Gradient-Like Flows, Stationary Sets, and Periodic-Orbit Obstruction -/

section GradientLikeDefs

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- A continuous-time flow `φ : Flow ℝ E` is **gradient-like** for `f : E → E` if every
$\omega$-limit point of every forward trajectory is a zero (equilibrium) of `f`. -/
def IsGradientLike (φ : Flow ℝ E) (f : E → E) : Prop :=
  ∀ x : E, omegaLimitSet (fun t ↦ φ t x) ⊆ {y : E | f y = 0}

/-- Definitional expansion of `ODE.IsGradientLike`. -/
theorem isGradientLike_def (φ : Flow ℝ E) (f : E → E) :
    IsGradientLike φ f = ∀ x : E, omegaLimitSet (fun t ↦ φ t x) ⊆ {y : E | f y = 0} := rfl

/-- Characterization of `ODE.IsGradientLike`. -/
@[simp, grind =]
theorem isGradientLike_iff {φ : Flow ℝ E} {f : E → E} :
    IsGradientLike φ f ↔ ∀ x : E, omegaLimitSet (fun t ↦ φ t x) ⊆ {y : E | f y = 0} := Iff.rfl

/-- `φ` is gradient-like for `f` if and only if the full limit set `ODE.limitSet φ` is contained
in the zero set `{y | f y = 0}`. -/
theorem isGradientLike_iff_limitSet_subset {φ : Flow ℝ E} {f : E → E} :
    IsGradientLike φ f ↔ limitSet φ ⊆ {y : E | f y = 0} := by
  rw [isGradientLike_iff, limitSet_def, iUnion_subset_iff]

/-- Every $\omega$-limit point of a gradient-like flow is a zero of `f`. -/
theorem IsGradientLike.eq_zero_of_mem_omegaLimitSet {φ : Flow ℝ E} {f : E → E}
    (h : IsGradientLike φ f) {x y : E} (hy : y ∈ omegaLimitSet (fun t ↦ φ t x)) :
    f y = 0 :=
  h x hy

/-- Every point in `ODE.limitSet φ` of a gradient-like flow is a zero of `f`. -/
theorem IsGradientLike.eq_zero_of_mem_limitSet {φ : Flow ℝ E} {f : E → E}
    (h : IsGradientLike φ f) {y : E} (hy : y ∈ limitSet φ) :
    f y = 0 :=
  isGradientLike_iff_limitSet_subset.mp h hy

/-- Topological conjugacy invariance of `ODE.IsGradientLike` when `e` matches zero sets of `f`
and `g`. -/
theorem isGradientLike_congr_homeomorph {F : Type*} [TopologicalSpace F] [Zero F]
    (e : E ≃ₜ F) {φ : Flow ℝ E} {ψ : Flow ℝ F} {f : E → E} {g : F → F}
    (hconj : Flow.IsSemiconjugacy e φ ψ) (hzero : ∀ x : E, g (e x) = 0 ↔ f x = 0) :
    IsGradientLike ψ g ↔ IsGradientLike φ f := by
  simp only [isGradientLike_iff_limitSet_subset, limitSet_congr_homeomorph e hconj]
  constructor
  · intro h y hy
    exact (hzero y).mp (h ⟨y, hy, rfl⟩)
  · rintro h _ ⟨y, hy, rfl⟩
    exact (hzero y).mpr (h hy)

end GradientLikeDefs

section GradientLikeCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sufficient Lyapunov criterion for gradient-like flows**: if `φ` is a flow of a continuous
vector field `f` and `V` is Fréchet differentiable with `‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z`
everywhere, then `φ` is gradient-like for `f`. -/
theorem isGradientLike_of_norm_sq_le_orbitalDeriv {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z) :
    IsGradientLike φ f := by
  intro x y hy
  have hsq : ‖f y‖ ^ 2 = 0 :=
    eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le (g := fun z ↦ ‖f z‖ ^ 2)
      hφ hf.continuousAt hV (fun z ↦ sq_nonneg ‖f z‖) hle (hf.norm.pow 2).continuousAt hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every `Dynamics.Semigroup.IsStationaryPoint` of a flow `φ : Flow ℝ E` is fixed for all
positive and negative times `t : ℝ`. -/
theorem isStationaryPoint_flow_iff_forall_eq {X : Type*} [TopologicalSpace X]
    (φ : Flow ℝ X) (y : X) :
    Dynamics.Semigroup.IsStationaryPoint (φ : ℝ → X → X) y ↔ ∀ t : ℝ, φ t y = y := by
  rw [Dynamics.Semigroup.isStationaryPoint_iff]
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ h t⟩
  rcases le_total 0 t with ht | ht
  · exact h ht
  · have hneg : φ (-t) y = y := h (neg_nonneg.mpr ht)
    calc
      φ t y = φ t (φ (-t) y) := by rw [hneg]
      _ = y := φ.map_apply_map_neg t y

/-- Every stationary point of a flow `φ` generated by `f` is a zero of `f`. -/
theorem eq_zero_of_isFlowOf_of_isStationaryPoint {φ : Flow ℝ E} {f : E → E} {y : E}
    (hφ : Dynamics.IsFlowOf φ f)
    (hy : Dynamics.Semigroup.IsStationaryPoint (φ : ℝ → E → E) y) :
    f y = 0 := by
  have hall : (fun s : ℝ ↦ φ s y) = fun _ ↦ y :=
    funext ((isStationaryPoint_flow_iff_forall_eq φ y).mp hy)
  have h0 : HasDerivAt (fun s : ℝ ↦ φ s y) 0 0 := by
    rw [hall]
    exact hasDerivAt_const 0 y
  have h1 : HasDerivAt (fun s : ℝ ↦ φ s y) (f y) 0 := by
    simpa only [φ.map_zero_apply] using hφ y 0
  exact h1.unique h0

/-- For a locally Lipschitz vector field `f`, every equilibrium `f y = 0` is fixed by the flow
for all times `t : ℝ`. -/
theorem forall_eq_of_isFlowOf_of_locallyLipschitz_of_eq_zero {φ : Flow ℝ E} {f : E → E} {y : E}
    (hφ : Dynamics.IsFlowOf φ f) (hf : LocallyLipschitz f) (hy : f y = 0) :
    ∀ t : ℝ, φ t y = y := by
  let S : Set ℝ := {t : ℝ | φ t y = y}
  have hcont : Continuous (fun t : ℝ ↦ φ t y) := φ.continuous continuous_id continuous_const
  have hS_closed : IsClosed S := isClosed_eq hcont continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    change φ t₀ y = y at ht₀
    obtain ⟨K, U, hU_nhds, hLip⟩ := hf y
    have hφ_in : ∀ᶠ t in 𝓝 t₀, φ t y ∈ U := (hcont.continuousAt.tendsto.mono_right
      (by rw [ht₀])).eventually hU_nhds
    have huniq : (fun t ↦ φ t y) =ᶠ[𝓝 t₀] (fun _ ↦ y) := by
      refine ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ U) (K := K)
        (Eventually.of_forall fun _ ↦ hLip) ?_ ?_ ht₀
      · filter_upwards [hφ_in] with t ht
        exact ⟨hφ y t, ht⟩
      · exact Eventually.of_forall fun t ↦
          ⟨by simpa only [hy] using hasDerivAt_const t y, mem_of_mem_nhds hU_nhds⟩
    exact huniq
  have hS_ne : S.Nonempty := ⟨0, φ.map_zero_apply y⟩
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t
  exact (eq_univ_iff_forall.mp hS_univ) t

/-- Under local Lipschitz continuity of `f`, stationary points of a flow `φ` of `f` coincide with
zeros of `f`. -/
theorem isStationaryPoint_flow_iff_eq_zero_of_locallyLipschitz {φ : Flow ℝ E} {f : E → E}
    (hφ : Dynamics.IsFlowOf φ f) (hf : LocallyLipschitz f) (y : E) :
    Dynamics.Semigroup.IsStationaryPoint (φ : ℝ → E → E) y ↔ f y = 0 :=
  ⟨eq_zero_of_isFlowOf_of_isStationaryPoint hφ,
    fun hy ↦ (isStationaryPoint_flow_iff_forall_eq φ y).mpr
      (forall_eq_of_isFlowOf_of_locallyLipschitz_of_eq_zero hφ hf hy)⟩

/-- Under `ContDiff ℝ 1 f`, stationary points of a flow `φ` of `f` coincide with zeros of `f`. -/
theorem isStationaryPoint_flow_iff_eq_zero {φ : Flow ℝ E} {f : E → E}
    (hφ : Dynamics.IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (y : E) :
    Dynamics.Semigroup.IsStationaryPoint (φ : ℝ → E → E) y ↔ f y = 0 :=
  isStationaryPoint_flow_iff_eq_zero_of_locallyLipschitz hφ hf.locallyLipschitz y

/-- Under `ContDiff ℝ 1 f`, the stationary set of `φ` equals `{y | f y = 0}`. -/
theorem stationarySet_flow_eq_zeroSet {φ : Flow ℝ E} {f : E → E}
    (hφ : Dynamics.IsFlowOf φ f) (hf : ContDiff ℝ 1 f) :
    Dynamics.Semigroup.stationarySet (φ : ℝ → E → E) = {y : E | f y = 0} := by
  ext y
  rw [Dynamics.Semigroup.mem_stationarySet_iff]
  exact isStationaryPoint_flow_iff_eq_zero hφ hf y

/-- If `φ` is a flow of `f`, `‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z` everywhere, and every zero
of `f` is fixed by `φ`, then `ODE.limitSet φ = {y | f y = 0}`. -/
theorem limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z)
    (hstat : ∀ y, f y = 0 → ∀ t : ℝ, φ t y = y) :
    limitSet φ = {y : E | f y = 0} := by
  refine Subset.antisymm ?_ ?_
  · exact isGradientLike_iff_limitSet_subset.mp
      (isGradientLike_of_norm_sq_le_orbitalDeriv hφ hf hV hle)
  · intro y hy
    refine omegaLimitSet_subset_limitSet (φ : ℝ → E → E) y ?_
    refine mem_omegaLimitSet_of_tendsto ?_
    have hconst : (fun t : ℝ ↦ φ t y) = fun _ ↦ y := funext (hstat y hy)
    rw [hconst]
    exact tendsto_const_nhds

/-- `ContDiff ℝ 1 f` version of `ODE.limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv`. -/
theorem limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv_of_contDiff {φ : Flow ℝ E} {f : E → E}
    {V : E → ℝ} (hφ : Dynamics.IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z) :
    limitSet φ = {y : E | f y = 0} :=
  limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv hφ hf.continuous hV hle
    (fun _ hy ↦ forall_eq_of_isFlowOf_of_locallyLipschitz_of_eq_zero hφ hf.locallyLipschitz hy)

/-- **Periodic-orbit obstruction**: in a gradient-like flow `φ` generated by `f`, any periodic
trajectory (`φ T y = y` with `0 < T`) must be constant (`∀ t : ℝ, φ t y = y`). -/
theorem eq_const_of_isFlowOf_of_isGradientLike_of_isPeriod {φ : Flow ℝ E} {f : E → E}
    {T : ℝ} {y : E} (hφ : Dynamics.IsFlowOf φ f) (hgrad : IsGradientLike φ f)
    (hT : 0 < T) (hper : φ T y = y) :
    ∀ t : ℝ, φ t y = y := by
  have hnat : ∀ n : ℕ, φ ((n : ℝ) * T) y = y := by
    intro n
    induction n with
    | zero => simp [φ.map_zero_apply]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, add_comm, φ.map_add, ih, hper]
  have hf_zero : ∀ s : ℝ, f (φ s y) = 0 := by
    intro s
    refine hgrad.eq_zero_of_mem_omegaLimitSet (x := y) ?_
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun n : ℕ ↦ s + (n : ℝ) * T,
      tendsto_atTop_add_const_left atTop s (tendsto_natCast_atTop_atTop.atTop_mul_const hT), ?_⟩
    have hconst : ((fun t ↦ φ t y) ∘ fun n : ℕ ↦ s + (n : ℝ) * T) = fun _ ↦ φ s y := by
      ext n
      simp only [Function.comp_apply, φ.map_add, hnat n]
    rw [hconst]
    exact tendsto_const_nhds
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ φ u y) s = 0 := fun s ↦ by
    rw [(hφ y s).deriv, hf_zero s]
  intro t
  calc
    φ t y = φ 0 y := is_const_of_deriv_eq_zero (fun s ↦ (hφ y s).differentiableAt) hderiv t 0
    _ = y := φ.map_zero_apply y

end GradientLikeCriteria

section GradientLikeInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space sufficient condition for gradient-like flows via
`‖f z‖ ^ 2 ≤ ⟪gradient V z, f z⟫_ℝ`. -/
theorem isGradientLike_of_norm_sq_le_inner_gradient {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ ⟪gradient V z, f z⟫_ℝ) :
    IsGradientLike φ f :=
  isGradientLike_of_norm_sq_le_orbitalDeriv hφ hf hV
    (fun z ↦ by simpa only [Dynamics.orbitalDeriv_eq_inner_gradient] using hle z)

/-- Hilbert-space characterization of `ODE.limitSet φ = {y | f y = 0}` under `ContDiff ℝ 1 f`
and `‖f z‖ ^ 2 ≤ ⟪gradient V z, f z⟫_ℝ`. -/
theorem limitSet_eq_zeroSet_of_norm_sq_le_inner_gradient {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ ⟪gradient V z, f z⟫_ℝ) :
    limitSet φ = {y : E | f y = 0} :=
  limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv_of_contDiff hφ hf hV
    (fun z ↦ by simpa only [Dynamics.orbitalDeriv_eq_inner_gradient] using hle z)

end GradientLikeInner

/-! ### 4. Levinson Dissipativity and Global Stability -/

section LevinsonDissipative

variable {E : Type*} [NormedAddCommGroup E]

/-- A system `φ : ℝ → E → E` is **Levinson dissipative** (ultimately uniformly bounded) if there
exists `R : ℝ` such that every trajectory `t ↦ φ t x` eventually satisfies `‖φ t x‖ < R`. -/
def IsLevinsonDissipative (φ : ℝ → E → E) : Prop :=
  ∃ R : ℝ, ∀ x : E, ∀ᶠ t in atTop, ‖φ t x‖ < R

/-- Definitional expansion of `ODE.IsLevinsonDissipative`. -/
theorem isLevinsonDissipative_def (φ : ℝ → E → E) :
    IsLevinsonDissipative φ = ∃ R : ℝ, ∀ x : E, ∀ᶠ t in atTop, ‖φ t x‖ < R := rfl

/-- Characterization of `ODE.IsLevinsonDissipative`. -/
@[simp, grind =]
theorem isLevinsonDissipative_iff {φ : ℝ → E → E} :
    IsLevinsonDissipative φ ↔ ∃ R : ℝ, ∀ x : E, ∀ᶠ t in atTop, ‖φ t x‖ < R := Iff.rfl

/-- Every ultimately dissipative dynamical system in the semigroup sense
(`PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative`) is Levinson dissipative. -/
theorem isLevinsonDissipative_of_isUltimatelyDissipative {φ : ℝ → E → E}
    (h : PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative φ) :
    IsLevinsonDissipative φ := by
  obtain ⟨B₀, hB₀_bdd, hB₀_abs⟩ := PaperLib.Dynamics.Semigroup.isUltimatelyDissipative_iff.mp h
  obtain ⟨R₀, hR₀⟩ := hB₀_bdd.subset_closedBall 0
  refine ⟨R₀ + 1, fun x ↦ ?_⟩
  obtain ⟨t₀, _, ht₀⟩ := (PaperLib.Dynamics.Semigroup.isAbsorbingSet_iff.mp hB₀_abs) {x}
    Bornology.isBounded_singleton
  refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
  have hmem : φ t x ∈ Metric.closedBall (0 : E) R₀ := hR₀ (ht₀ ht ⟨x, rfl, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

/-- For a Levinson dissipative continuous flow `φ : Flow ℝ E`, every tail orbit `(φ · x) '' Ici t₀`
is bounded. -/
theorem IsLevinsonDissipative.isBounded_image_Ici_from {φ : Flow ℝ E}
    (hφ : IsLevinsonDissipative (φ : ℝ → E → E)) (t₀ : ℝ) (x : E) :
    Bornology.IsBounded ((fun t ↦ φ t x) '' Ici t₀) := by
  obtain ⟨R, hR⟩ := hφ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hR x)
  let T : ℝ := max t₀ T₀
  have hsub : Ici t₀ ⊆ Icc t₀ T ∪ Ici T := fun t ht ↦ by
    rcases le_total t T with hle | hge
    · exact Or.inl ⟨ht, hle⟩
    · exact Or.inr hge
  have hcomp : IsCompact ((fun t ↦ φ t x) '' Icc t₀ T) :=
    isCompact_Icc.image_of_continuousOn
      (φ.continuous continuous_id continuous_const).continuousOn
  have htail : (fun t ↦ φ t x) '' Ici T ⊆ Metric.closedBall (0 : E) R := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hT₀ t ((le_max_right t₀ T₀).trans ht)).le
  have hbdd_tail : Bornology.IsBounded ((fun t ↦ φ t x) '' Ici T) :=
    Metric.isBounded_closedBall.subset htail
  exact (hcomp.isBounded.union hbdd_tail).subset (by rw [← image_union]; exact image_mono hsub)

/-- Forward-orbit boundedness on `[0, ∞)` for a Levinson dissipative continuous flow `φ`. -/
theorem IsLevinsonDissipative.isBounded_image_Ici {φ : Flow ℝ E}
    (hφ : IsLevinsonDissipative (φ : ℝ → E → E)) (x : E) :
    Bornology.IsBounded ((fun t ↦ φ t x) '' Ici 0) :=
  hφ.isBounded_image_Ici_from 0 x

/-- Precompactness of forward-orbit closures in a proper normed space for a Levinson dissipative
flow. -/
theorem IsLevinsonDissipative.isCompact_closure_image_Ici [ProperSpace E] {φ : Flow ℝ E}
    (hφ : IsLevinsonDissipative (φ : ℝ → E → E)) (x : E) :
    IsCompact (closure ((fun t ↦ φ t x) '' Ici 0)) :=
  (hφ.isBounded_image_Ici x).isCompact_closure

end LevinsonDissipative

section GlobalStabilityDefs

variable {E : Type*} [PseudoMetricSpace E] [Zero E]

/-- A continuous-time flow `φ : Flow ℝ E` is **globally stable** for `f : E → E` (in the sense
of Kuznetsov–Leonov–Parker) if it is gradient-like for `f` and every forward trajectory
`t ↦ φ t x` ($t \ge 0$) is bounded. -/
def IsGloballyStable (φ : Flow ℝ E) (f : E → E) : Prop :=
  IsGradientLike φ f ∧ ∀ x : E, Bornology.IsBounded ((fun t ↦ φ t x) '' Ici 0)

/-- Definitional expansion of `ODE.IsGloballyStable`. -/
theorem isGloballyStable_def (φ : Flow ℝ E) (f : E → E) :
    IsGloballyStable φ f =
      (IsGradientLike φ f ∧ ∀ x : E, Bornology.IsBounded ((fun t ↦ φ t x) '' Ici 0)) := rfl

/-- Characterization of `ODE.IsGloballyStable`. -/
@[simp, grind =]
theorem isGloballyStable_iff {φ : Flow ℝ E} {f : E → E} :
    IsGloballyStable φ f ↔
      IsGradientLike φ f ∧ ∀ x : E, Bornology.IsBounded ((fun t ↦ φ t x) '' Ici 0) := Iff.rfl

/-- A globally stable flow is gradient-like. -/
theorem IsGloballyStable.isGradientLike {φ : Flow ℝ E} {f : E → E}
    (h : IsGloballyStable φ f) : IsGradientLike φ f := h.1

/-- Every forward trajectory of a globally stable flow is bounded on `[0, ∞)`. -/
theorem IsGloballyStable.isBounded_image_Ici {φ : Flow ℝ E} {f : E → E}
    (h : IsGloballyStable φ f) (x : E) :
    Bornology.IsBounded ((fun t ↦ φ t x) '' Ici 0) := h.2 x

/-- In a proper space, every trajectory $\omega$-limit set of a globally stable flow is nonempty. -/
theorem IsGloballyStable.nonempty_omegaLimitSet [ProperSpace E] {φ : Flow ℝ E} {f : E → E}
    (h : IsGloballyStable φ f) (x : E) :
    (omegaLimitSet (fun t ↦ φ t x)).Nonempty :=
  nonempty_omegaLimitSet_of_isCompact_closure (h.isBounded_image_Ici x).isCompact_closure

/-- Without properness, if a trajectory of a globally stable flow has compact tail closure, then
`Metric.infDist (φ t x) {y | f y = 0} → 0` as `t → ∞`. -/
theorem IsGloballyStable.tendsto_infDist_zeroSet_of_isCompact_closure {φ : Flow ℝ E} {f : E → E}
    (h : IsGloballyStable φ f) {x : E} {t₀ : ℝ}
    (hcomp : IsCompact (closure ((fun t ↦ φ t x) '' Ici t₀))) :
    Tendsto (fun t ↦ Metric.infDist (φ t x) {y : E | f y = 0}) atTop (𝓝 0) := by
  have hne : (omegaLimitSet (fun t ↦ φ t x)).Nonempty :=
    nonempty_omegaLimitSet_of_isCompact_closure hcomp
  have hsub : omegaLimitSet (fun t ↦ φ t x) ⊆ {y : E | f y = 0} := h.isGradientLike x
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ Metric.infDist_le_infDist_of_subset hsub hne)
    (tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp)

/-- In a proper space, every forward trajectory of a globally stable flow approaches the zero set
`{y | f y = 0}` in distance (`Metric.infDist (φ t x) {y | f y = 0} → 0`). -/
theorem IsGloballyStable.tendsto_infDist_zeroSet [ProperSpace E] {φ : Flow ℝ E} {f : E → E}
    (h : IsGloballyStable φ f) (x : E) :
    Tendsto (fun t ↦ Metric.infDist (φ t x) {y : E | f y = 0}) atTop (𝓝 0) :=
  h.tendsto_infDist_zeroSet_of_isCompact_closure (h.isBounded_image_Ici x).isCompact_closure

/-- Homeomorphic-bornological conjugacy invariance of `ODE.IsGloballyStable`. -/
theorem isGloballyStable_congr_homeomorph {F : Type*} [PseudoMetricSpace F] [Zero F]
    (e : E ≃ₜ F) {φ : Flow ℝ E} {ψ : Flow ℝ F} {f : E → E} {g : F → F}
    (hconj : Flow.IsSemiconjugacy e φ ψ) (hzero : ∀ x : E, g (e x) = 0 ↔ f x = 0)
    (hbdd_fwd : ∀ s : Set E, Bornology.IsBounded s → Bornology.IsBounded (e '' s))
    (hbdd_bwd : ∀ s : Set F, Bornology.IsBounded s → Bornology.IsBounded (e.symm '' s)) :
    IsGloballyStable ψ g ↔ IsGloballyStable φ f := by
  rw [isGloballyStable_iff, isGloballyStable_iff, isGradientLike_congr_homeomorph e hconj hzero]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have himg : (fun t ↦ φ t x) '' Ici 0 = e.symm '' ((fun t ↦ ψ t (e x)) '' Ici 0) := by
      ext z
      simp only [mem_image, mem_Ici]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ψ t (e x), ⟨t, ht, rfl⟩, by rw [← hconj.semiconj t x, e.symm_apply_apply]⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by rw [← hconj.semiconj t x, e.symm_apply_apply]⟩
    rw [himg]
    exact hbdd_bwd _ (h (e x))
  · have himg : (fun t ↦ ψ t y) '' Ici 0 = e '' ((fun t ↦ φ t (e.symm y)) '' Ici 0) := by
      ext z
      simp only [mem_image, mem_Ici]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨φ t (e.symm y), ⟨t, ht, rfl⟩, ?_⟩
        rw [hconj.semiconj t (e.symm y), e.apply_symm_apply]
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by rw [hconj.semiconj t (e.symm y), e.apply_symm_apply]⟩
    rw [himg]
    exact hbdd_fwd _ (h (e.symm y))

end GlobalStabilityDefs

section GlobalStabilityNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Combining gradient-like behavior with Levinson dissipativity yields global stability. -/
theorem isGloballyStable_of_isGradientLike_of_isLevinsonDissipative {φ : Flow ℝ E} {f : E → E}
    (hgrad : IsGradientLike φ f) (hdiss : IsLevinsonDissipative (φ : ℝ → E → E)) :
    IsGloballyStable φ f :=
  ⟨hgrad, hdiss.isBounded_image_Ici⟩

/-- **Lyapunov + Levinson global stability criterion**: if `φ` is a flow of a continuous vector
field `f`, `V` is differentiable with `‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z` everywhere, and
`φ` is Levinson dissipative, then `φ` is globally stable for `f`. -/
theorem isGloballyStable_of_norm_sq_le_orbitalDeriv_of_isLevinsonDissipative [NormedSpace ℝ E]
    {φ : Flow ℝ E} {f : E → E} {V : E → ℝ} (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f)
    (hV : Differentiable ℝ V) (hle : ∀ z, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z)
    (hdiss : IsLevinsonDissipative (φ : ℝ → E → E)) :
    IsGloballyStable φ f :=
  isGloballyStable_of_isGradientLike_of_isLevinsonDissipative
    (isGradientLike_of_norm_sq_le_orbitalDeriv hφ hf hV hle) hdiss

/-- **Global convergence to equilibria**: in a proper real normed space, under
`‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z` and Levinson dissipativity, every trajectory converges
in distance to the equilibrium set `{y | f y = 0}`. -/
theorem IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_orbitalDeriv
    [NormedSpace ℝ E] [ProperSpace E] {φ : Flow ℝ E} {f : E → E} {V : E → ℝ}
    (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f) (hV : Differentiable ℝ V)
    (hle : ∀ z, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z)
    (hdiss : IsLevinsonDissipative (φ : ℝ → E → E)) :
    ∀ x : E, Tendsto (fun t ↦ Metric.infDist (φ t x) {y : E | f y = 0}) atTop (𝓝 0) :=
  (isGloballyStable_of_norm_sq_le_orbitalDeriv_of_isLevinsonDissipative hφ hf hV hle
    hdiss).tendsto_infDist_zeroSet

/-- Hilbert-space version of
`ODE.IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_orbitalDeriv`. -/
theorem IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_inner_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [ProperSpace H]
    {φ : Flow ℝ H} {f : H → H} {V : H → ℝ} (hφ : Dynamics.IsFlowOf φ f) (hf : Continuous f)
    (hV : Differentiable ℝ V) (hle : ∀ z, ‖f z‖ ^ 2 ≤ ⟪gradient V z, f z⟫_ℝ)
    (hdiss : IsLevinsonDissipative (φ : ℝ → H → H)) :
    ∀ x : H, Tendsto (fun t ↦ Metric.infDist (φ t x) {y : H | f y = 0}) atTop (𝓝 0) :=
  IsGloballyStable.forall_tendsto_zeroSet_of_norm_sq_le_orbitalDeriv hφ hf hV
    (fun z ↦ by simpa only [Dynamics.orbitalDeriv_eq_inner_gradient] using hle z) hdiss

/-- Invariance of `ODE.IsGloballyStable` under simultaneous spatial `ContinuousLinearEquiv`
change of coordinates and positive linear time-rescaling `t ↦ c * t` (`0 < c`). -/
theorem isGloballyStable_congr_continuousLinearEquiv
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {c : ℝ} (hc : 0 < c) {φ : Flow ℝ E} {ψ : Flow ℝ F}
    {f : E → E} {g : F → F} (hconj : ∀ (t : ℝ) (x : E), ψ t (e x) = e (φ (c * t) x))
    (hzero : ∀ x : E, g (e x) = 0 ↔ f x = 0) :
    IsGloballyStable ψ g ↔ IsGloballyStable φ f := by
  have himg_time : ∀ x : E, (fun t ↦ φ (c * t) x) '' Ici 0 = (fun t ↦ φ t x) '' Ici 0 := by
    intro x
    ext z
    simp only [mem_image, mem_Ici]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨c * t, mul_nonneg hc.le ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / c, div_nonneg ht hc.le, ?_⟩
      have hm : c * (t / c) = t := by field_simp
      rw [hm]
  have hω_conj : ∀ x : E,
      omegaLimitSet (fun t ↦ ψ t (e x)) = e '' omegaLimitSet (fun t ↦ φ t x) := by
    intro x
    have hfun : (fun t ↦ ψ t (e x)) = e.toHomeomorph ∘ fun t ↦ φ (c * t) x :=
      funext fun t ↦ hconj t x
    rw [hfun, omegaLimitSet_comp_homeomorph, omegaLimitSet_comp_mul_pos (fun t ↦ φ t x) hc]
    rfl
  constructor
  · rintro ⟨hgrad, hbdd⟩
    refine ⟨fun x y hy ↦ ?_, fun x ↦ ?_⟩
    · have hyψ : e y ∈ omegaLimitSet (fun t ↦ ψ t (e x)) := by
        rw [hω_conj x]
        exact ⟨y, hy, rfl⟩
      exact (hzero y).mp (hgrad (e x) hyψ)
    · have himg : (fun t ↦ φ t x) '' Ici 0 = e.symm '' ((fun t ↦ ψ t (e x)) '' Ici 0) := by
        rw [← himg_time x]
        ext z
        simp only [mem_image, mem_Ici]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨ψ t (e x), ⟨t, ht, rfl⟩, by rw [hconj t x, e.symm_apply_apply]⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t, ht, by rw [hconj t x, e.symm_apply_apply]⟩
      rw [himg]
      exact e.symm.lipschitzWith.isBounded_image (hbdd (e x))
  · rintro ⟨hgrad, hbdd⟩
    refine ⟨fun z y hy ↦ ?_, fun z ↦ ?_⟩
    · rw [← e.apply_symm_apply z, hω_conj (e.symm z)] at hy
      rcases hy with ⟨w, hw, rfl⟩
      exact (hzero w).mpr (hgrad (e.symm z) hw)
    · have himg : (fun t ↦ ψ t z) '' Ici 0 = e '' ((fun t ↦ φ t (e.symm z)) '' Ici 0) := by
        rw [← himg_time (e.symm z)]
        ext w
        simp only [mem_image, mem_Ici]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨φ (c * t) (e.symm z), ⟨t, ht, rfl⟩, ?_⟩
          simpa only [e.apply_symm_apply] using (hconj t (e.symm z)).symm
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          refine ⟨t, ht, ?_⟩
          simpa only [e.apply_symm_apply] using hconj t (e.symm z)
      rw [himg]
      exact e.lipschitzWith.isBounded_image (hbdd (e.symm z))

end GlobalStabilityNormed

end ODE
