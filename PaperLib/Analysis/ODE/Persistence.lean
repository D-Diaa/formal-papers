/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Simplex Flows, Stability, Chetaev Instability, and Uniform Persistence

Reusable theory for global autonomous compartmental flows on the mass simplex, Lyapunov
stability and Chetaev exponential instability on invariant subsets, and Grönwall-type uniform
persistence criteria on `[0, ∞)`:

1. **Global autonomous simplex flows and LaSalle convergence**: `ODE.globalSimplexSol`, global
   continuity, forward invariance of `ODE.massSimplex ι N`, differentiability at all `t ≥ 0` solving
   `x' = v (x t)`, uniqueness on `ODE.boxCube ι 0 N`, semigroup law,
   `ODE.tendsto_of_lasalle_invariant`, and `ODE.tendsto_of_lasalle_simplex`.
2. **Lyapunov stability and Chetaev instability**: `ODE.lyapunov_stable_on`,
   `ODE.lyapunov_stable_on_of_hasDerivAt`, `ODE.lyapunov_stable_on_of_hasFDerivAt`,
   `ODE.chetaev_exit_ball_of_linear_growth`, and `ODE.chetaev_instability_of_linear_growth`.
3. **Grönwall persistence and linear inflow criteria**:
   `ODE.mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc`, `ODE.pos_of_hasDerivAt_ge_neg_mul`,
   `ODE.eventually_ge_of_recovery_barrier`, `ODE.linearInflow_lower_bound_of_hasDerivAt`,
   `ODE.half_div_le_of_hasDerivAt_linear_inflow`, `ODE.eventually_ge_of_hasDerivAt_linear_inflow`.
4. **Witnesses**: `ODE.twoCompartmentExchange_tendsto_midpoint`,
   `ODE.sisSimplex_persistence_witness`, `ODE.linearInflow_active_witness`,
   `ODE.linearInflow_sharpness_zero_inflow`, `ODE.oneWayExchange_vanishing_witness`,
   `ODE.chetaev_sharpness_zero_rate`.

## Main declarations

* `ODE.globalSimplexSol`, `ODE.globalSimplexSol_def`, `ODE.globalSimplexSol_zero`,
  `ODE.continuous_globalSimplexSol`, `ODE.globalSimplexSol_mem_massSimplex`,
  `ODE.hasDerivAt_globalSimplexSol`, `ODE.eqOn_globalSimplexSol_of_hasDerivAt`,
  `ODE.globalSimplexSol_add`, `ODE.tendsto_of_lasalle_invariant`, `ODE.tendsto_of_lasalle_simplex`.
* `ODE.lyapunov_stable_on`, `ODE.lyapunov_stable_on_of_hasDerivAt`,
  `ODE.lyapunov_stable_on_of_hasFDerivAt`, `ODE.chetaev_exit_ball_of_linear_growth`,
  `ODE.chetaev_instability_of_linear_growth`.
* `ODE.mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc`, `ODE.pos_of_hasDerivAt_ge_neg_mul`,
  `ODE.eventually_ge_of_recovery_barrier`, `ODE.linearInflow_lower_bound_of_hasDerivAt`,
  `ODE.half_div_le_of_hasDerivAt_linear_inflow`, `ODE.eventually_ge_of_hasDerivAt_linear_inflow`.
* `ODE.twoCompartmentExchange_tendsto_midpoint`, `ODE.sisSimplex_persistence_witness`,
  `ODE.linearInflow_active_witness`, `ODE.linearInflow_sharpness_zero_inflow`,
  `ODE.oneWayExchange_vanishing_witness`, `ODE.chetaev_sharpness_zero_rate`.
-/

@[expose] public section

open Filter Function Metric Real Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Global Autonomous Simplex Flows and Compact-Invariant LaSalle Convergence -/

section GlobalSimplexFlow

variable {ι : Type*} [Fintype ι]

/-- **Global autonomous simplex solution** of `x' = v x` starting at `x₀` at `t = 0`, defined
via `ODE.nonautFlowGlobal` on the clamped vector field `y ↦ v (ODE.clampCube hN y)`. -/
noncomputable def globalSimplexSol {N : ℝ} (hN : 0 ≤ N)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  nonautFlowGlobal (fun _ y ↦ v (clampCube hN y)) 0 x₀ t

/-- Defining equality for `ODE.globalSimplexSol`. -/
theorem globalSimplexSol_def {N : ℝ} (hN : 0 ≤ N)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    globalSimplexSol hN v x₀ t = nonautFlowGlobal (fun _ y ↦ v (clampCube hN y)) 0 x₀ t := rfl

/-- Initial value `ODE.globalSimplexSol hN v x₀ 0 = x₀`. -/
@[simp, grind =]
theorem globalSimplexSol_zero {N : ℝ} (hN : 0 ≤ N)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι) :
    globalSimplexSol hN v x₀ 0 = x₀ :=
  nonautFlowGlobal_init _ 0 x₀

private lemma lipschitzWith_clamped {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N)) :
    LipschitzWith L (fun y ↦ v (clampCube hN y)) :=
  LipschitzWith.of_dist_le_mul fun y z ↦
    (hv_lip.dist_le_mul _ (clampCube_mem_boxCube hN y) _ (clampCube_mem_boxCube hN z)).trans <|
      mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using
          (lipschitzWith_one_clampCube hN).dist_le_mul y z) L.2

private lemma continuous_uncurry_clamped {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N)) :
    Continuous (uncurry fun (_ : ℝ) y ↦ v (clampCube hN y)) :=
  (lipschitzWith_clamped hN hv_lip).continuous.comp continuous_snd

/-- Global continuity of `ODE.globalSimplexSol hN v x₀` on `ℝ` whenever `v` is Lipschitz on
`ODE.boxCube ι 0 N`. -/
theorem continuous_globalSimplexSol {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N)) (x₀ : EuclideanSpace ℝ ι) :
    Continuous (globalSimplexSol hN v x₀) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hasDerivAt_nonautFlowGlobal (continuous_uncurry_clamped hN hv_lip)
    (fun _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z) 0 x₀ t).continuousAt

/-- **Forward invariance of the mass simplex**: for a vector field `v` that is Lipschitz,
conservative (`∑ i, v x i = 0`), and inward-pointing on `ODE.boxCube ι 0 N`, every trajectory
`ODE.globalSimplexSol hN v x₀` starting in `ODE.massSimplex ι N` stays in `ODE.massSimplex ι N`
for all `t ≥ 0`. -/
theorem globalSimplexSol_mem_massSimplex {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N))
    (hv_cons : ∀ x ∈ boxCube ι 0 N, ∑ i, v x i = 0)
    (hv_inward : ∀ x ∈ boxCube ι 0 N, ∀ i, x i = 0 → 0 ≤ v x i)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ massSimplex ι N) {t : ℝ} (ht : 0 ≤ t) :
    globalSimplexSol hN v x₀ t ∈ massSimplex ι N := by
  have hcont : ContinuousOn (globalSimplexSol hN v x₀) (Icc 0 t) :=
    (continuous_globalSimplexSol hN hv_lip x₀).continuousOn
  have hd : ∀ s ∈ Ioo 0 t,
      HasDerivAt (globalSimplexSol hN v x₀)
        (v (clampCube hN (globalSimplexSol hN v x₀ s))) s := fun s _ ↦
    hasDerivAt_nonautFlowGlobal (continuous_uncurry_clamped hN hv_lip)
      (fun _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z) 0 x₀ s
  refine mem_massSimplex_of_inward_conservative
    (v := fun _ y ↦ v (clampCube hN y)) (L := (L : ℝ)) (a := 0) (b := t)
    hcont hd (by simpa only [globalSimplexSol_zero] using hx₀)
    (fun _ _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z)
    (fun _ _ y ↦ hv_cons _ (clampCube_mem_boxCube hN y))
    (fun _ _ y _ i hyi ↦ hv_inward _ (clampCube_mem_boxCube hN y) i
      (clampCube_apply_eq_left_of_le hN hyi.le))
    t ⟨ht, le_rfl⟩

/-- **Autonomous simplex ODE derivative**: for all `t ≥ 0` (including `t = 0`),
`ODE.globalSimplexSol hN v x₀` satisfies `HasDerivAt _ (v (ODE.globalSimplexSol hN v x₀ t)) t`. -/
theorem hasDerivAt_globalSimplexSol {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N))
    (hv_cons : ∀ x ∈ boxCube ι 0 N, ∑ i, v x i = 0)
    (hv_inward : ∀ x ∈ boxCube ι 0 N, ∀ i, x i = 0 → 0 ≤ v x i)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ massSimplex ι N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (globalSimplexSol hN v x₀) (v (globalSimplexSol hN v x₀ t)) t := by
  have hd := hasDerivAt_nonautFlowGlobal (continuous_uncurry_clamped hN hv_lip)
    (fun _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z) 0 x₀ t
  change HasDerivAt (globalSimplexSol hN v x₀)
    (v (clampCube hN (globalSimplexSol hN v x₀ t))) t at hd
  have hmem := globalSimplexSol_mem_massSimplex hN hv_lip hv_cons hv_inward hx₀ ht
  rwa [clampCube_eq_self hN (massSimplex_subset_boxCube ι N hmem)] at hd

/-- **Forward uniqueness on `[0, ∞)`** among continuous trajectories in `ODE.boxCube ι 0 N`
solving `x'(t) = v (x t)` on `(0, ∞)`. -/
theorem eqOn_globalSimplexSol_of_hasDerivAt {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N))
    {x₀ : EuclideanSpace ℝ ι} {x : ℝ → EuclideanSpace ℝ ι}
    (hx_cont : ContinuousOn x (Ici 0)) (hx_0 : x 0 = x₀)
    (hx_box : ∀ t ∈ Ioi 0, x t ∈ boxCube ι 0 N)
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (v (x t)) t) :
    EqOn x (globalSimplexSol hN v x₀) (Ici 0) := by
  intro t ht
  let F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ y ↦ v (clampCube hN y)
  have hF_cont := continuous_uncurry_clamped hN hv_lip
  have hF_lip : ∀ τ ∈ Icc (0 : ℝ) t, ∀ y z, ‖F τ y - F τ z‖ ≤ (L : ℝ) * ‖y - z‖ :=
    fun _ _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z
  have heq_flow : x t = nonautFlow F 0 t 0 x₀ t :=
    eq_nonautFlow_of_hasDerivAt ⟨le_rfl, ht⟩ hF_cont.continuousOn hF_lip
      (hx_cont.mono Icc_subset_Ici_self) hx_0
      (fun s hs ↦ by
        have hclamp : clampCube hN (x s) = x s := clampCube_eq_self hN (hx_box s hs.1)
        simpa only [F, hclamp] using hx_deriv s hs.1)
      ⟨ht, le_rfl⟩
  have hglob := nonautFlowGlobal_eq_nonautFlow (F := F) (a := 0) (b := t) (K := (L : ℝ))
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hF_cont.continuousOn hF_lip x₀
  exact heq_flow.trans hglob.symm

/-- **Forward semigroup law** for `ODE.globalSimplexSol`: for `s ≥ 0` and `t ≥ 0`,
`globalSimplexSol hN v (globalSimplexSol hN v x₀ s) t = globalSimplexSol hN v x₀ (s + t)`. -/
theorem globalSimplexSol_add {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N))
    (hv_cons : ∀ x ∈ boxCube ι 0 N, ∑ i, v x i = 0)
    (hv_inward : ∀ x ∈ boxCube ι 0 N, ∀ i, x i = 0 → 0 ≤ v x i)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ massSimplex ι N) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    globalSimplexSol hN v (globalSimplexSol hN v x₀ s) t = globalSimplexSol hN v x₀ (s + t) := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun u ↦ globalSimplexSol hN v x₀ (s + u)
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((continuous_globalSimplexSol hN hv_lip x₀).comp
      (continuous_const.add continuous_id)).continuousOn
  have hγ_box : ∀ u ∈ Ioi (0 : ℝ), γ u ∈ boxCube ι 0 N := fun u hu ↦
    massSimplex_subset_boxCube ι N
      (globalSimplexSol_mem_massSimplex hN hv_lip hv_cons hv_inward hx₀ (by linarith [hu.le]))
  have hγ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt γ (v (γ u)) u := fun u hu ↦ by
    have hd := hasDerivAt_globalSimplexSol hN hv_lip hv_cons hv_inward hx₀
      (show 0 ≤ s + u by linarith [hu.le])
    simpa only [γ, Function.comp_def, one_smul] using
      hd.scomp u ((hasDerivAt_id' u).const_add s)
  exact (eqOn_globalSimplexSol_of_hasDerivAt hN hv_lip hγ_cont (by simp [γ])
    hγ_box hγ_deriv ht).symm

end GlobalSimplexFlow

section LaSalleInvariant

/-- **LaSalle's invariance principle on an arbitrary compact positively invariant set**: if
`K ⊆ E` is compact in a proper real normed space `E`, `x` solves `x' = f (x t)` on `[0, ∞)` and
stays in `K`, `V, W : E → ℝ` are continuous with `0 ≤ W` on `K` and `(V ∘ x)' ≤ -W (x t)` on
`[0, ∞)`, and `eqPt` is the only trajectory remaining in `{y ∈ K | V y ≤ V (x 0) ∧ W y = 0}`,
then `x t → eqPt` as `t → +∞`. -/
theorem tendsto_of_lasalle_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set E} {f : E → E} {x : ℝ → E} {V W : E → ℝ} {vd : ℝ → ℝ} {eqPt : E}
    (hK : IsCompact K) (hf : Continuous f) (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hxK : ∀ t ≥ 0, x t ∈ K) (hV : Continuous V) (hW : Continuous W)
    (hW_nonneg : ∀ y ∈ K, 0 ≤ W y) (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ x) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (x t))
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ K | V y ≤ V (x 0) ∧ W y = 0}) → ∀ t ≥ 0, z t = eqPt) :
    Tendsto x atTop (𝓝 eqPt) := by
  have hKne : K.Nonempty := ⟨x 0, hxK 0 le_rfl⟩
  have hVK_bdd : BddBelow (V '' K) := (hK.image hV).bddBelow
  let m : ℝ := sInf (V '' K) - 1
  have hm_lt : ∀ y ∈ K, m < V y := fun y hy ↦ by
    have hle : sInf (V '' K) ≤ V y := csInf_le hVK_bdd ⟨y, hy, rfl⟩
    dsimp only [m]; linarith
  have hc_pos : 0 < V (x 0) - m + 1 := by linarith [hm_lt (x 0) (hxK 0 le_rfl)]
  let V_ext : E → ℝ := fun y ↦ max (V y) m + (V (x 0) - m + 1) * Metric.infDist y K
  let W_ext : E → ℝ := fun y ↦ max (W y) 0 + Metric.infDist y K
  have hV_ext_eq : ∀ y ∈ K, V_ext y = V y := fun y hy ↦ by
    simp only [V_ext, Metric.infDist_zero_of_mem hy, mul_zero, add_zero,
      max_eq_left (hm_lt y hy).le]
  have hW_ext_eq : ∀ y ∈ K, W_ext y = W y := fun y hy ↦ by
    simp only [W_ext, Metric.infDist_zero_of_mem hy, add_zero, max_eq_left (hW_nonneg y hy)]
  have hV_ext_cont : Continuous V_ext :=
    (hV.max continuous_const).add (continuous_const.mul (Metric.continuous_infDist_pt K))
  have hW_ext_cont : Continuous W_ext :=
    (hW.max continuous_const).add (Metric.continuous_infDist_pt K)
  have hV_ext_0 : V_ext (x 0) = V (x 0) := hV_ext_eq (x 0) (hxK 0 le_rfl)
  obtain ⟨R, hKR⟩ := hK.isBounded.exists_norm_le
  have hbdd : Bornology.IsBounded {y : E | V_ext y ≤ V_ext (x 0)} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R + 1, fun y hy ↦ ?_⟩
    change V_ext y ≤ V_ext (x 0) at hy
    rw [hV_ext_0] at hy
    have hinf_lt : Metric.infDist y K < 1 := by
      have hm_le : m ≤ max (V y) m := le_max_right _ _
      have hmul : (V (x 0) - m + 1) * Metric.infDist y K < V (x 0) - m + 1 := by
        dsimp only [V_ext] at hy; linarith
      nlinarith
    obtain ⟨k, hkK, hdist⟩ := (Metric.infDist_lt_iff hKne).mp hinf_lt
    calc ‖y‖ ≤ ‖k‖ + ‖y - k‖ := by simpa only [add_sub_cancel] using norm_add_le k (y - k)
      _ = ‖k‖ + dist y k := by rw [dist_eq_norm]
      _ ≤ R + 1 := add_le_add (hKR k hkK) hdist.le
  refine tendsto_of_lasalle_of_isBounded (vd := vd) hf hx hV_ext_cont hbdd hW_ext_cont
    (fun y ↦ add_nonneg (le_max_right _ _) Metric.infDist_nonneg) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) (fun z hz_d hz_in t ht ↦ ?_)
  · exact (hVd t ht).congr (fun s hs ↦ hV_ext_eq (x s) (hxK s (ht.trans hs)))
      (hV_ext_eq (x t) (hxK t ht))
  · simpa only [hW_ext_eq (x t) (hxK t ht)] using hVd_le t ht
  · refine hinv z hz_d (fun s hs ↦ ?_) t ht
    have hmem := hz_in s hs
    have hW0 : max (W (z s)) 0 = 0 ∧ Metric.infDist (z s) K = 0 :=
      ⟨le_antisymm (by linarith [Metric.infDist_nonneg (x := z s) (s := K), hmem.2])
          (le_max_right _ _),
        le_antisymm (by linarith [le_max_right (W (z s)) 0, hmem.2]) Metric.infDist_nonneg⟩
    have hzK : z s ∈ K := (hK.isClosed.mem_iff_infDist_zero hKne).mpr hW0.2
    refine ⟨hzK, by simpa only [hV_ext_eq (z s) hzK, hV_ext_0] using hmem.1,
      by linarith [le_max_left (W (z s)) 0, hW_nonneg (z s) hzK, hW0.1]⟩

/-- **LaSalle's invariance principle for `ODE.globalSimplexSol`**: if `V, W` are continuous on
`EuclideanSpace ℝ ι` with `0 ≤ W` on `ODE.massSimplex ι N`, `(V ∘ globalSimplexSol hN v x₀)' ≤
-W (globalSimplexSol ...)` on `[0, ∞)`, and every forward solution of `z' = v (z t)` remaining in
`{y ∈ massSimplex ι N | V y ≤ V x₀ ∧ W y = 0}` equals `eqPt`, then
`ODE.globalSimplexSol hN v x₀ t → eqPt` as `t → +∞`. -/
theorem tendsto_of_lasalle_simplex {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 ≤ N)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (boxCube ι 0 N))
    (hv_cons : ∀ x ∈ boxCube ι 0 N, ∑ i, v x i = 0)
    (hv_inward : ∀ x ∈ boxCube ι 0 N, ∀ i, x i = 0 → 0 ≤ v x i)
    {x₀ eqPt : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ massSimplex ι N)
    {V W : EuclideanSpace ℝ ι → ℝ} {vd : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (hW_nonneg : ∀ y ∈ massSimplex ι N, 0 ≤ W y)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ globalSimplexSol hN v x₀) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ 0, vd t ≤ -W (globalSimplexSol hN v x₀ t))
    (hinv : ∀ z : ℝ → EuclideanSpace ℝ ι, (∀ t ≥ 0, HasDerivAt z (v (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ massSimplex ι N | V y ≤ V x₀ ∧ W y = 0}) → ∀ t ≥ 0, z t = eqPt) :
    Tendsto (globalSimplexSol hN v x₀) atTop (𝓝 eqPt) := by
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ v (clampCube hN y)
  have hf_cont : Continuous f := (lipschitzWith_clamped hN hv_lip).continuous
  have hx_deriv : ∀ t ≥ 0,
      HasDerivAt (globalSimplexSol hN v x₀) (f (globalSimplexSol hN v x₀ t)) t := fun t _ ↦
    hasDerivAt_nonautFlowGlobal (continuous_uncurry_clamped hN hv_lip)
      (fun _ y z ↦ (lipschitzWith_clamped hN hv_lip).norm_sub_le y z) 0 x₀ t
  refine tendsto_of_lasalle_invariant (isCompact_massSimplex ι N) hf_cont hx_deriv
    (fun t ht ↦ globalSimplexSol_mem_massSimplex hN hv_lip hv_cons hv_inward hx₀ ht)
    hV hW hW_nonneg hVd hVd_le fun z hz_d hz_in t ht ↦ ?_
  have hz_d' : ∀ s ≥ 0, HasDerivAt z (v (z s)) s := fun s hs ↦ by
    have hclamp : clampCube hN (z s) = z s :=
      clampCube_eq_self hN (massSimplex_subset_boxCube ι N (hz_in s hs).1)
    simpa only [f, hclamp] using hz_d s hs
  exact hinv z hz_d' (fun s hs ↦ by simpa only [globalSimplexSol_zero] using hz_in s hs) t ht

end LaSalleInvariant

/-! ### 2. Lyapunov Stability and Chetaev Exponential Instability on Invariant Subsets -/

section LyapunovChetaev

/-- **Lyapunov stability on an invariant subset `S`**: if `V` is continuous at `x_eq` within `S`,
`V x_eq = 0`, and `V y < η` on `S` forces `‖y - x_eq‖ < ε`, then trajectories remaining in `S`
along which `V (x t) ≤ V (x 0)` stay within `ε` of `x_eq` for all `t ≥ 0` whenever
`‖x 0 - x_eq‖ < δ`. -/
theorem lyapunov_stable_on {E : Type*} [NormedAddCommGroup E]
    {S : Set E} {V : E → ℝ} {x_eq : E}
    (hV_cont : ContinuousWithinAt V S x_eq) (hV_eq : V x_eq = 0)
    (hV_coercive : ∀ ε > 0, ∃ η > 0, ∀ y ∈ S, V y < η → ‖y - x_eq‖ < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, x t ∈ S) → (∀ t ≥ 0, V (x t) ≤ V (x 0)) →
      ‖x 0 - x_eq‖ < δ → ∀ t ≥ 0, ‖x t - x_eq‖ < ε := by
  intro ε hε
  obtain ⟨η, hη, hcoer⟩ := hV_coercive ε hε
  obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousWithinAt_iff.mp hV_cont η hη
  refine ⟨δ, hδ, fun x hxS hVdec hx0 t ht ↦ ?_⟩
  have hx0_lt : V (x 0) < η := by
    have hd := hVδ (hxS 0 le_rfl) (by simpa only [dist_eq_norm] using hx0)
    rw [Real.dist_eq, hV_eq, sub_zero] at hd
    exact (abs_lt.mp hd).2
  exact hcoer (x t) (hxS t ht) ((hVdec t ht).trans_lt hx0_lt)

/-- **Lyapunov stability on `S` from a nonpositive time derivative** along trajectories
continuous on `[0, ∞)` and differentiable on `(0, ∞)`. -/
theorem lyapunov_stable_on_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    {S : Set E} {V : E → ℝ} {x_eq : E}
    (hV_cont : ContinuousOn V S) (hV_within : ContinuousWithinAt V S x_eq)
    (hV_eq : V x_eq = 0)
    (hV_coercive : ∀ ε > 0, ∃ η > 0, ∀ y ∈ S, V y < η → ‖y - x_eq‖ < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ (x : ℝ → E) (vd : ℝ → ℝ),
      (∀ t ≥ 0, x t ∈ S) → ContinuousOn x (Ici 0) →
      (∀ t > 0, HasDerivAt (V ∘ x) (vd t) t) → (∀ t > 0, vd t ≤ 0) →
      ‖x 0 - x_eq‖ < δ → ∀ t ≥ 0, ‖x t - x_eq‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := lyapunov_stable_on hV_within hV_eq hV_coercive ε hε
  refine ⟨δ, hδ, fun x vd hxS hx_cont hVd hle hx0 t ht ↦ hstab x hxS (fun s hs ↦ ?_) hx0 t ht⟩
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV_cont.comp hx_cont (fun r hr ↦ hxS r hr)
  have hanti : AntitoneOn (V ∘ x) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hVx_cont
      (fun r hr ↦ (hVd r (by rw [interior_Ici] at hr; exact hr)).hasDerivWithinAt)
      (fun r hr ↦ hle r (by rw [interior_Ici] at hr; exact hr))
  exact hanti le_rfl hs hs

/-- **Lyapunov stability on `S` for autonomous ODEs `x' = f x`** from a Fréchet-differentiable
Lyapunov function satisfying `V' y (f y) ≤ 0` on `S`. -/
theorem lyapunov_stable_on_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x_eq : E}
    (hV_cont : ContinuousWithinAt V S x_eq) (hV_eq : V x_eq = 0)
    (hV_coercive : ∀ ε > 0, ∃ η > 0, ∀ y ∈ S, V y < η → ‖y - x_eq‖ < ε)
    (hV_fderiv : ∀ y ∈ S, HasFDerivAt V (V' y) y)
    (hV_dissip : ∀ y ∈ S, V' y (f y) ≤ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, x t ∈ S) → ContinuousOn x (Ici 0) →
      (∀ t > 0, HasDerivAt x (f (x t)) t) →
      ‖x 0 - x_eq‖ < δ → ∀ t ≥ 0, ‖x t - x_eq‖ < ε := by
  have hVS : ContinuousOn V S := fun y hy ↦ (hV_fderiv y hy).continuousAt.continuousWithinAt
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ :=
    lyapunov_stable_on_of_hasDerivAt hVS hV_cont hV_eq hV_coercive ε hε
  refine ⟨δ, hδ, fun x hxS hx_cont hx_d hx0 t ht ↦ ?_⟩
  exact hstab x (fun s ↦ V' (x s) (f (x s))) hxS hx_cont
    (fun s hs ↦ (hV_fderiv (x s) (hxS s hs.le)).comp_hasDerivAt s (hx_d s hs))
    (fun s hs ↦ hV_dissip (x s) (hxS s hs.le)) hx0 t ht

end LyapunovChetaev

/-! ### 3. Grönwall Exponential Lower Bounds, Chetaev Exit, and Persistence Criteria -/

section PersistenceCriteria

/-- **Exponential lower bound on `[a, b]`** via integrating factor (`-C * y t ≤ y' t`):
`y a * exp (-C * (b - a)) ≤ y b`. -/
theorem mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc {y y' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy_ge : ∀ t ∈ Ioo a b, -C * y t ≤ y' t) :
    y a * Real.exp (-C * (b - a)) ≤ y b := by
  have h := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab hy_cont
    (q := fun _ ↦ C) continuousOn_const intervalIntegrable_const hy_deriv
    (fun t ht ↦ by linarith [hy_ge t ht])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  simpa only [show -(C * (b - a)) = -C * (b - a) by ring, mul_comm (b - a) C] using h

/-- **Global positivity and exponential lower bound on `[0, ∞)`**: if `y` is continuous on
`[0, ∞)`, `0 < y 0`, and `-C * y t ≤ y' t` on `(0, ∞)`, then `y 0 * exp (-C * t) ≤ y t` and
`0 < y t` for all `t ≥ 0`. -/
theorem pos_of_hasDerivAt_ge_neg_mul {y y' : ℝ → ℝ} {C : ℝ}
    (hy_cont : ContinuousOn y (Ici 0)) (hy0 : 0 < y 0)
    (hy_deriv : ∀ t > 0, HasDerivAt y (y' t) t)
    (hy_ge : ∀ t > 0, -C * y t ≤ y' t) {t : ℝ} (ht : 0 ≤ t) :
    y 0 * Real.exp (-C * t) ≤ y t ∧ 0 < y t := by
  have hle := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (C := C) ht
    (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1) (fun s hs ↦ hy_ge s hs.1)
  rw [sub_zero] at hle
  exact ⟨hle, (mul_pos hy0 (Real.exp_pos _)).trans_le hle⟩

/-- **Chetaev ball-exit criterion from exponential growth**: if `L` is bounded above on
`S ∩ Metric.ball x_eq δ`, `L (x 0) > 0`, and `(L ∘ x)' ≥ α * L (x t)` (`α > 0`) on `(0, ∞)`
whenever `x t ∈ Metric.ball x_eq δ`, then `x` cannot remain inside `Metric.ball x_eq δ` for all
`t ≥ 0`. -/
theorem chetaev_exit_ball_of_linear_growth {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {L : E → ℝ} {x_eq : E} {δ α : ℝ} {x : ℝ → E} {dL : ℝ → ℝ}
    (hα : 0 < α) (hL_bdd : BddAbove (L '' (S ∩ Metric.ball x_eq δ)))
    (hx_cont : ContinuousOn (L ∘ x) (Ici 0)) (hx_S : ∀ t ≥ 0, x t ∈ S)
    (hx_deriv : ∀ t > 0, x t ∈ Metric.ball x_eq δ → HasDerivAt (L ∘ x) (dL t) t)
    (hx_growth : ∀ t > 0, x t ∈ Metric.ball x_eq δ → α * L (x t) ≤ dL t)
    (hx0 : 0 < L (x 0)) :
    ∃ t ≥ 0, x t ∉ Metric.ball x_eq δ := by
  by_contra hstay
  push Not at hstay
  obtain ⟨M, hM⟩ := hL_bdd
  let T : ℝ := max 0 (Real.log ((max M 0 + 1) / L (x 0)) / α)
  have hT : 0 ≤ T := le_max_left _ _
  have hle := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (y := L ∘ x) (y' := dL) (C := -α) hT
    (hx_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hx_deriv t ht.1 (hstay t ht.1.le))
    (fun t ht ↦ by change -(-α) * L (x t) ≤ dL t; linarith [hx_growth t ht.1 (hstay t ht.1.le)])
  rw [sub_zero, neg_neg] at hle
  have hlog : Real.log ((max M 0 + 1) / L (x 0)) ≤ α * T := by
    linarith [(div_le_iff₀ hα).mp (le_max_right 0 (Real.log ((max M 0 + 1) / L (x 0)) / α))]
  have hexp : (max M 0 + 1) / L (x 0) ≤ Real.exp (α * T) :=
    (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlog)
  have hM_lt := mul_le_mul_of_nonneg_left hexp hx0.le
  rw [mul_div_cancel₀ _ hx0.ne'] at hM_lt
  have hLT : L (x T) ≤ M := hM ⟨x T, ⟨hx_S T hT, hstay T hT⟩, rfl⟩
  change L (x 0) * Real.exp (α * T) ≤ L (x T) at hle
  linarith [le_max_left M 0]

/-- **Chetaev local instability theorem**: if `L x_eq = 0` and `L` is continuous at `x_eq`, then
there exists `r ∈ (0, δ]` such that any trajectory `x` starting with `0 < L (x 0)` and obeying
`(L ∘ x)' ≥ α * L (x t)` (`α > 0`) inside `Metric.ball x_eq r` must exit `Metric.ball x_eq r`
at some positive time `t > 0`. -/
theorem chetaev_instability_of_linear_growth {E : Type*} [NormedAddCommGroup E]
    {L : E → ℝ} {x_eq : E} {δ α : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hL_cont : ContinuousAt L x_eq) (hL_eq : L x_eq = 0) :
    ∃ r ∈ Ioc 0 δ, ∀ (x : ℝ → E) (dL : ℝ → ℝ),
      ContinuousOn (L ∘ x) (Ici 0) → 0 < L (x 0) → ‖x 0 - x_eq‖ < r →
      (∀ t > 0, x t ∈ Metric.ball x_eq r → HasDerivAt (L ∘ x) (dL t) t) →
      (∀ t > 0, x t ∈ Metric.ball x_eq r → α * L (x t) ≤ dL t) →
      ∃ t > 0, r ≤ ‖x t - x_eq‖ := by
  obtain ⟨η, hη, hLη⟩ := Metric.continuousAt_iff.mp hL_cont 1 one_pos
  refine ⟨min δ η, ⟨lt_min hδ hη, min_le_left _ _⟩, fun x dL hx_cont hx0 hx0r hxd hxg ↦ ?_⟩
  have hbdd : BddAbove (L '' (univ ∩ Metric.ball x_eq (min δ η))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    have hlt := hLη (hy.trans_le (min_le_right δ η))
    rw [Real.dist_eq, hL_eq, sub_zero] at hlt
    exact (abs_lt.mp hlt).2.le
  obtain ⟨t, ht, hnot⟩ := chetaev_exit_ball_of_linear_growth (S := univ) hα hbdd hx_cont
    (fun _ _ ↦ mem_univ _) hxd hxg hx0
  refine ⟨t, lt_of_le_of_ne ht fun h0 ↦ hnot ?_, ?_⟩
  · simpa only [← h0, Metric.mem_ball, dist_eq_norm] using hx0r
  · simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hnot

private lemma exists_last_ge_of_continuousOn {y : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hya : η ≤ y a) (hyb : y b < η) :
    ∃ t₁ ∈ Ico a b, y t₁ = η ∧ ∀ s ∈ Icc t₁ b, y s ≤ η := by
  let S : Set ℝ := {s ∈ Icc a b | η ≤ y s}
  have hS_closed : IsClosed S := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sSup S
  have hmem : t₁ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hya⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : t₁ < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hle_right : ∀ s ∈ Ioc t₁ b, y s ≤ η := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hle_t₁ : y t₁ ≤ η := by
    have hcont : ContinuousWithinAt y (Ioc t₁ b) t₁ :=
      (hy t₁ hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc t₁ b] t₁).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hle_right)
  refine ⟨t₁, ⟨hmem.1.1, hlt⟩, le_antisymm hle_t₁ hmem.2, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hle_t₁) fun hgt ↦ hle_right s ⟨hgt, hs.2⟩

/-- **Delayed recovery-barrier uniform persistence**: if `y > 0` is continuous on `[0, ∞)`,
satisfies `-C * y t ≤ y' t` (`C ≥ 0`) on `(0, ∞)`, and whenever `y ≤ η` (`η > 0`) holds on an
interval `[t₁, t₂] ⊆ [0, ∞)` of length at least `T₀ ≥ 0` one has `α * y s ≤ y' s` (`α > 0`) on
`(t₁ + T₀, t₂)`, then `y t ≥ η * exp (-C * T₀)` for all sufficiently large `t`. -/
theorem eventually_ge_of_recovery_barrier {y y' : ℝ → ℝ} {C η α T₀ : ℝ}
    (hy_cont : ContinuousOn y (Ici 0)) (hy_pos : ∀ t ≥ 0, 0 < y t)
    (hy_deriv : ∀ t > 0, HasDerivAt y (y' t) t)
    (hC : 0 ≤ C) (hy_ge : ∀ t > 0, -C * y t ≤ y' t)
    (hη : 0 < η) (hα : 0 < α) (hT₀ : 0 ≤ T₀)
    (hrec : ∀ t₁ t₂, 0 ≤ t₁ → t₁ + T₀ ≤ t₂ → (∀ s ∈ Icc t₁ t₂, y s ≤ η) →
      ∀ s ∈ Ioo (t₁ + T₀) t₂, α * y s ≤ y' s) :
    ∃ τ₀ ≥ 0, ∀ t ≥ τ₀, η * Real.exp (-C * T₀) ≤ y t := by
  have hex : ∃ τ₀ ≥ 0, η ≤ y τ₀ := by
    by_contra hnot
    push Not at hnot
    let t : ℝ := T₀ + max 0 (Real.log (2 * η / y T₀) / α)
    have hT₀t : T₀ ≤ t := le_add_of_nonneg_right (le_max_left _ _)
    have hrec_t := hrec 0 (t + 1) le_rfl (by linarith) (fun s hs ↦ (hnot s hs.1).le)
    have hle := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (C := -α) hT₀t
      (hy_cont.mono (fun _ hs ↦ hT₀.trans hs.1)) (fun s hs ↦ hy_deriv s (hT₀.trans_lt hs.1))
      (fun s hs ↦ by linarith [hrec_t s ⟨by linarith [hs.1], hs.2.trans (lt_add_one t)⟩])
    rw [neg_neg] at hle
    have hyT₀ : 0 < y T₀ := hy_pos T₀ hT₀
    have hlog : Real.log (2 * η / y T₀) ≤ α * (t - T₀) := by
      linarith [(div_le_iff₀ hα).mp (le_max_right 0 (Real.log (2 * η / y T₀) / α))]
    have hexp : 2 * η / y T₀ ≤ Real.exp (α * (t - T₀)) :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlog)
    have h2η := mul_le_mul_of_nonneg_left hexp hyT₀.le
    rw [mul_div_cancel₀ _ hyT₀.ne'] at h2η
    linarith [hnot t (hT₀.trans hT₀t)]
  obtain ⟨τ₀, hτ₀, hyτ₀⟩ := hex
  refine ⟨τ₀, hτ₀, fun t ht ↦ ?_⟩
  rcases le_or_gt η (y t) with hge | hlt
  · exact (mul_le_of_le_one_right hη.le (Real.exp_le_one_iff.mpr (by nlinarith))).trans hge
  · obtain ⟨t₁, ht₁, hyt₁, hy_le⟩ := exists_last_ge_of_continuousOn ht
      (hy_cont.mono (fun _ hs ↦ hτ₀.trans hs.1)) hyτ₀ hlt
    have ht₁0 : 0 ≤ t₁ := hτ₀.trans ht₁.1
    rcases le_or_gt t (t₁ + T₀) with hshort | hlong
    · have hle := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (C := C) ht₁.2.le
        (hy_cont.mono (fun _ hs ↦ ht₁0.trans hs.1))
        (fun s hs ↦ hy_deriv s (ht₁0.trans_lt hs.1)) (fun s hs ↦ hy_ge s (ht₁0.trans_lt hs.1))
      rw [hyt₁] at hle
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hη.le).trans hle
    · have hdrop := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (C := C)
        (le_add_of_nonneg_right hT₀) (hy_cont.mono (fun _ hs ↦ ht₁0.trans hs.1))
        (fun s hs ↦ hy_deriv s (ht₁0.trans_lt hs.1)) (fun s hs ↦ hy_ge s (ht₁0.trans_lt hs.1))
      rw [hyt₁, add_sub_cancel_left] at hdrop
      have hrec_seg := hrec t₁ t ht₁0 hlong.le hy_le
      have ht₁T₀0 : 0 ≤ t₁ + T₀ := add_nonneg ht₁0 hT₀
      have hgrow := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc (C := -α) hlong.le
        (hy_cont.mono (fun _ hs ↦ ht₁T₀0.trans hs.1))
        (fun s hs ↦ hy_deriv s (ht₁T₀0.trans_lt hs.1)) (fun s hs ↦ by linarith [hrec_seg s hs])
      rw [neg_neg] at hgrow
      have hexp_ge : 1 ≤ Real.exp (α * (t - (t₁ + T₀))) :=
        Real.one_le_exp (mul_nonneg hα.le (sub_nonneg.mpr hlong.le))
      exact (hdrop.trans (le_mul_of_one_le_right (hy_pos _ ht₁T₀0).le hexp_ge)).trans hgrow

/-- **Linear inflow lower bound on `[T₁, ∞)`**: if `z` is continuous on `[T₁, ∞)`, `0 ≤ z T₁`,
and `z' t ≥ a - k * z t` (`k > 0`) on `(T₁, ∞)`, then
`a / k * (1 - exp (-k * (t - T₁))) ≤ z t` for all `t ≥ T₁`. -/
theorem linearInflow_lower_bound_of_hasDerivAt {z z' : ℝ → ℝ} {T₁ a k : ℝ}
    (hk : 0 < k) (hz_cont : ContinuousOn z (Ici T₁)) (hz_nonneg : 0 ≤ z T₁)
    (hz_deriv : ∀ t > T₁, HasDerivAt z (z' t) t)
    (hz_ge : ∀ t > T₁, a - k * z t ≤ z' t) {t : ℝ} (ht : T₁ ≤ t) :
    a / k * (1 - Real.exp (-k * (t - T₁))) ≤ z t := by
  have hle := mul_exp_neg_le_of_hasDerivAt_ge_neg_mul_Icc
    (y := fun s ↦ z s - a / k) (y' := z') (C := k) ht
    ((hz_cont.sub continuousOn_const).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz_deriv s hs.1).sub_const (a / k))
    (fun s hs ↦ by
      have hk_eq : k * (a / k) = a := mul_div_cancel₀ a hk.ne'
      linarith [hz_ge s hs.1])
  have hexp_nn : 0 ≤ z T₁ * Real.exp (-k * (t - T₁)) :=
    mul_nonneg hz_nonneg (Real.exp_pos _).le
  linarith

/-- **Uniform half-equilibrium inflow threshold**: under `z' t ≥ a - k * z t` (`a > 0`, `k > 0`)
and `0 ≤ z T₁`, we have `a / (2 * k) ≤ z t` for every `t ≥ T₁ + Real.log 2 / k`. -/
theorem half_div_le_of_hasDerivAt_linear_inflow {z z' : ℝ → ℝ} {T₁ a k : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hz_cont : ContinuousOn z (Ici T₁)) (hz_nonneg : 0 ≤ z T₁)
    (hz_deriv : ∀ t > T₁, HasDerivAt z (z' t) t)
    (hz_ge : ∀ t > T₁, a - k * z t ≤ z' t)
    {t : ℝ} (ht : T₁ + Real.log 2 / k ≤ t) :
    a / (2 * k) ≤ z t := by
  have ht1 : T₁ ≤ t := by
    have hlog_nn : 0 ≤ Real.log 2 / k := div_nonneg (Real.log_nonneg one_le_two) hk.le
    linarith
  have hbound := linearInflow_lower_bound_of_hasDerivAt hk hz_cont hz_nonneg hz_deriv hz_ge ht1
  have hlog : Real.log 2 ≤ k * (t - T₁) := by
    have := (div_le_iff₀ hk).mp (show Real.log 2 / k ≤ t - T₁ by linarith)
    linarith
  have hexp : Real.exp (-k * (t - T₁)) ≤ 1 / 2 := by
    rw [show -k * (t - T₁) = -(k * (t - T₁)) by ring, Real.exp_neg, ← inv_div,
      show (2 : ℝ) / 1 = 2 by norm_num]
    exact inv_anti₀ zero_lt_two
      ((Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr hlog))
  have hcalc : a / (2 * k) = a / k * (1 - 1 / 2) := by field_simp [hk.ne']; ring
  have hmono : a / k * (1 - 1 / 2) ≤ a / k * (1 - Real.exp (-k * (t - T₁))) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha.le hk.le)
  linarith

/-- **Asymptotic linear inflow lower bound**: if `z` is continuous on `[T₁, ∞)`, `0 ≤ z T₁`, and
`z' t ≥ a - k * z t` (`a > 0`, `k > 0`) on `(T₁, ∞)`, then `∀ᶠ t in atTop, a / (2 * k) ≤ z t`. -/
theorem eventually_ge_of_hasDerivAt_linear_inflow {z z' : ℝ → ℝ} {T₁ a k : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hz_cont : ContinuousOn z (Ici T₁)) (hz_nonneg : 0 ≤ z T₁)
    (hz_deriv : ∀ t > T₁, HasDerivAt z (z' t) t)
    (hz_ge : ∀ t > T₁, a - k * z t ≤ z' t) :
    ∀ᶠ t in atTop, a / (2 * k) ≤ z t :=
  (eventually_ge_atTop (T₁ + Real.log 2 / k)).mono fun _ ht ↦
    half_div_le_of_hasDerivAt_linear_inflow ha hk hz_cont hz_nonneg hz_deriv hz_ge ht

end PersistenceCriteria

/-! ### 4. Active Positive and Sharpness Witnesses -/

section Witnesses

/-- **Active simplex LaSalle and stability witness**: for every initial state
`x₀ ∈ ODE.massSimplex (Fin 2) 1`, the global solution of `ODE.twoCompartmentMarkovField`
converges to `!₂[1 / 2, 1 / 2]` by `ODE.tendsto_of_lasalle_simplex`, and `!₂[1 / 2, 1 / 2]`
is Lyapunov stable on `ODE.massSimplex (Fin 2) 1` by `ODE.lyapunov_stable_on`. -/
theorem twoCompartmentExchange_tendsto_midpoint {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ massSimplex (Fin 2) 1) :
    let eqPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    Tendsto (globalSimplexSol zero_le_one twoCompartmentMarkovField x₀) atTop (𝓝 eqPt) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ≥ 0, x t ∈ massSimplex (Fin 2) 1) →
        (∀ t ≥ 0, (x t 0 - 1 / 2) ^ 2 ≤ (x 0 0 - 1 / 2) ^ 2) →
        ‖x 0 - eqPt‖ < δ → ∀ t ≥ 0, ‖x t - eqPt‖ < ε := by
  intro eqPt
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0 - 1 / 2) ^ 2
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 4 * (y 0 - 1 / 2) ^ 2
  have hV_cont : Continuous V := ((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2
  have hW_cont : Continuous W :=
    continuous_const.mul (((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2)
  have hv_lip : LipschitzOnWith 2 twoCompartmentMarkovField (boxCube (Fin 2) 0 1) :=
    lipschitzWith_twoCompartmentMarkovField.lipschitzOnWith
  have hcons : ∀ x ∈ boxCube (Fin 2) 0 1, ∑ i, twoCompartmentMarkovField x i = 0 :=
    fun x _ ↦ twoCompartmentMarkovField_sum_eq_zero x
  have hinw : ∀ x ∈ boxCube (Fin 2) 0 1, ∀ i, x i = 0 → 0 ≤ twoCompartmentMarkovField x i :=
    fun x hx i hxi ↦ twoCompartmentMarkovField_inward (fun j ↦ (hx j).1) i hxi
  let sol := globalSimplexSol zero_le_one twoCompartmentMarkovField x₀
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ sol) (-W (sol t)) (Ici t) t := fun t ht ↦ by
    have hd_sol := hasDerivAt_globalSimplexSol zero_le_one hv_lip hcons hinw hx₀ ht
    have hd_0 : HasDerivAt (fun s ↦ sol s 0) (twoCompartmentMarkovField (sol t) 0) t := by
      change HasDerivAt (EuclideanSpace.proj 0 ∘ sol)
        (EuclideanSpace.proj 0 (twoCompartmentMarkovField (sol t))) t
      exact (EuclideanSpace.proj 0).hasFDerivAt.comp_hasDerivAt t hd_sol
    have hV_d : HasDerivAt (V ∘ sol)
        (2 * (sol t 0 - 1 / 2) * twoCompartmentMarkovField (sol t) 0) t := by
      change HasDerivAt (fun s ↦ (sol s 0 - 1 / 2) ^ 2) _ t
      exact ((hd_0.sub_const (1 / 2)).pow 2).congr_deriv (by ring)
    have hsum : sol t 0 + sol t 1 = 1 := by
      simpa only [Fin.sum_univ_two] using
        (globalSimplexSol_mem_massSimplex zero_le_one hv_lip hcons hinw hx₀ ht).2
    have hW_eq : 2 * (sol t 0 - 1 / 2) * twoCompartmentMarkovField (sol t) 0 = -W (sol t) := by
      rw [twoCompartmentMarkovField_apply_zero, show sol t 1 = 1 - sol t 0 by linarith]
      dsimp only [W]; ring
    exact hW_eq ▸ hV_d.hasDerivWithinAt
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ≥ 0, HasDerivAt z (twoCompartmentMarkovField (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ massSimplex (Fin 2) 1 | V y ≤ V x₀ ∧ W y = 0}) →
      ∀ t ≥ 0, z t = eqPt := fun z _ hz_in t ht ↦ by
    have hzW : 4 * (z t 0 - 1 / 2) ^ 2 = 0 := (hz_in t ht).2.2
    have hz0 : z t 0 = 1 / 2 := by nlinarith [sq_nonneg (z t 0 - 1 / 2)]
    have hzsum : z t 0 + z t 1 = 1 := by
      simpa only [Fin.sum_univ_two] using (hz_in t ht).1.2
    have hz1 : z t 1 = 1 / 2 := by linarith
    ext i; fin_cases i <;> simp [eqPt, hz0, hz1]
  refine ⟨tendsto_of_lasalle_simplex zero_le_one hv_lip hcons hinw hx₀ hV_cont hW_cont
      (fun y _ ↦ by dsimp only [W]; positivity) hVd (fun _ _ ↦ le_rfl) hinv, ?_⟩
  refine lyapunov_stable_on (V := V) hV_cont.continuousWithinAt (by simp [V, eqPt])
    fun ε hε ↦ ⟨ε ^ 2 / 2, by positivity, fun y hy hVy ↦ ?_⟩
  have hsum : y 0 + y 1 = 1 := by simpa only [Fin.sum_univ_two] using hy.2
  have hnorm_sq : ‖y - eqPt‖ ^ 2 = 2 * V y := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eqPt, V]
    rw [show y 1 - 1 / 2 = -(y 0 - 1 / 2) by linarith]; ring
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)

/-- **Active nonlinear simplex persistence and Chetaev witness**: for the mass-action logistic
exchange field `v(s, i) = (-2 s i + i, 2 s i - i)` on `ODE.massSimplex (Fin 2) 1`, any
trajectory starting with `0 < x₀ 1` remains strictly positive in the second coordinate, exits
`Metric.ball !₂[1, 0] (1 / 4)` by `ODE.chetaev_exit_ball_of_linear_growth`, and persists above
`1 / 4` eventually by `ODE.eventually_ge_of_recovery_barrier`. -/
theorem sisSimplex_persistence_witness {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ massSimplex (Fin 2) 1) (hx₀_pos : 0 < x₀ 1) :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-2 * x 0 * x 1 + x 1, 2 * x 0 * x 1 - x 1]
    let sol := globalSimplexSol zero_le_one v x₀
    (∀ t ≥ 0, 0 < sol t 1) ∧
      (∃ t ≥ 0, sol t ∉ Metric.ball (WithLp.toLp 2 ![1, 0]) (1 / 4)) ∧
      (∃ τ₀ ≥ 0, ∀ t ≥ τ₀, 1 / 4 ≤ sol t 1) := by
  intro v sol
  have hv_lip : LipschitzOnWith 6 v (boxCube (Fin 2) 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hdiff0 : (v x - v y) 0 = -(2 * (x 0 - y 0) * x 1 + (2 * y 0 - 1) * (x 1 - y 1)) := by
      simp only [PiLp.sub_apply, v, Matrix.cons_val_zero]; ring
    have hdiff1 : (v x - v y) 1 = 2 * (x 0 - y 0) * x 1 + (2 * y 0 - 1) * (x 1 - y 1) := by
      simp only [PiLp.sub_apply, v, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have hx1_sq : x 1 ^ 2 ≤ 1 := by nlinarith [(hx 1).1, (hx 1).2]
    have hy0_sq : (2 * y 0 - 1) ^ 2 ≤ 1 := by nlinarith [(hy 0).1, (hy 0).2]
    rw [hdiff0, hdiff1, neg_sq]; simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (2 * (x 0 - y 0) * x 1 - (2 * y 0 - 1) * (x 1 - y 1)),
      mul_le_mul_of_nonneg_right hx1_sq (sq_nonneg (x 0 - y 0)),
      mul_le_mul_of_nonneg_right hy0_sq (sq_nonneg (x 1 - y 1))]
  have hv_cons : ∀ x ∈ boxCube (Fin 2) 0 1, ∑ i, v x i = 0 := fun x _ ↦ by
    rw [Fin.sum_univ_two]; simp [v]
  have hv_inw : ∀ x ∈ boxCube (Fin 2) 0 1, ∀ i, x i = 0 → 0 ≤ v x i := fun x hx i hxi ↦ by
    fin_cases i
    · change 0 ≤ -2 * x 0 * x 1 + x 1; rw [show x 0 = 0 from hxi]; simp [(hx 1).1]
    · change 0 ≤ 2 * x 0 * x 1 - x 1; rw [show x 1 = 0 from hxi]; simp
  let y : ℝ → ℝ := fun t ↦ sol t 1
  let y' : ℝ → ℝ := fun t ↦ v (sol t) 1
  have hy_cont : ContinuousOn y (Ici 0) :=
    ((PiLp.continuous_apply 2 _ 1).comp
      (continuous_globalSimplexSol zero_le_one hv_lip x₀)).continuousOn
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (y' t) t := fun t ht ↦ by
    change HasDerivAt (EuclideanSpace.proj 1 ∘ sol) (EuclideanSpace.proj 1 (v (sol t))) t
    exact (EuclideanSpace.proj 1).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_globalSimplexSol zero_le_one hv_lip hv_cons hv_inw hx₀ ht)
  have hy_mem : ∀ t ≥ 0, sol t ∈ massSimplex (Fin 2) 1 := fun t ht ↦
    globalSimplexSol_mem_massSimplex zero_le_one hv_lip hv_cons hv_inw hx₀ ht
  have hy_ode : ∀ t ≥ 0, y' t = (1 - 2 * y t) * y t := fun t ht ↦ by
    have hsum : sol t 0 + sol t 1 = 1 := by simpa only [Fin.sum_univ_two] using (hy_mem t ht).2
    dsimp only [y', y, v]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show sol t 0 = 1 - sol t 1 by linarith]; ring
  have hy_ge : ∀ t > 0, -1 * y t ≤ y' t := fun t ht ↦ by
    have hle1 : y t ≤ 1 := coord_le_of_mem_massSimplex (hy_mem t ht.le) 1
    have hnn : 0 ≤ y t := (hy_mem t ht.le).1 1
    rw [hy_ode t ht.le]; nlinarith
  have hy_pos : ∀ t ≥ 0, 0 < y t := fun t ht ↦
    (pos_of_hasDerivAt_ge_neg_mul hy_cont (by simpa [y, sol] using hx₀_pos)
      (fun s hs ↦ hy_deriv s hs.le) hy_ge ht).2
  have hexit : ∃ t ≥ 0, sol t ∉ Metric.ball (WithLp.toLp 2 ![1, 0]) (1 / 4) := by
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
    have hbdd : BddAbove (L '' (massSimplex (Fin 2) 1 ∩
        Metric.ball (WithLp.toLp 2 ![1, 0]) (1 / 4))) :=
      ⟨1, by rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact coord_le_of_mem_massSimplex hz 1⟩
    refine chetaev_exit_ball_of_linear_growth (S := massSimplex (Fin 2) 1) (L := L)
      (x_eq := WithLp.toLp 2 ![1, 0]) (δ := 1 / 4) (α := 1 / 2) (x := sol) (dL := y')
      (by norm_num) hbdd hy_cont hy_mem (fun t ht _ ↦ hy_deriv t ht.le)
      (fun t ht hball ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hle := PiLp.norm_apply_le (sol t - WithLp.toLp 2 ![1, 0]) 1
        simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          sub_zero, Real.norm_eq_abs] at hle
        have hle_y : y t ≤ 1 / 4 := (le_abs_self _).trans (hle.trans_lt hball).le
        have hnn : 0 ≤ y t := (hy_mem t ht.le).1 1
        rw [hy_ode t ht.le]; dsimp only [L]; nlinarith)
      (by simpa [L, sol] using hx₀_pos)
  obtain ⟨τ₀, hτ₀, hpers⟩ := eventually_ge_of_recovery_barrier (y := y) (y' := y')
    (C := 1) (η := 1 / 4) (α := 1 / 2) (T₀ := 0) hy_cont hy_pos (fun t ht ↦ hy_deriv t ht.le)
    zero_le_one hy_ge (by norm_num) (by norm_num) le_rfl
    (fun t₁ t₂ ht₁ _ hle s hs ↦ by
      have hs0 : 0 ≤ s := ht₁.trans (by linarith [hs.1])
      have hys : y s ≤ 1 / 4 := hle s ⟨by linarith [hs.1], hs.2.le⟩
      have hnn : 0 ≤ y s := (hy_mem s hs0).1 1
      rw [hy_ode s hs0]; nlinarith)
  refine ⟨hy_pos, hexit, τ₀, hτ₀, fun t ht ↦ ?_⟩
  simpa only [mul_zero, Real.exp_zero, mul_one] using hpers t ht

/-- **Active linear-inflow witness**: `z(t) = (1 - exp (-2 t)) / 2` satisfies `z 0 = 0` and
`z'(t) = 1 - 2 z(t)` on `(0, ∞)`, whence `1 / 4 ≤ z t` eventually by
`ODE.eventually_ge_of_hasDerivAt_linear_inflow`. -/
theorem linearInflow_active_witness :
    let z : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / 2
    0 ≤ z 0 ∧ (∀ t > 0, HasDerivAt z (1 - 2 * z t) t) ∧ ∀ᶠ t in atTop, 1 / 4 ≤ z t := by
  intro z
  have hz0 : 0 ≤ z 0 := by simp [z]
  have hzd : ∀ t > 0, HasDerivAt z (1 - 2 * z t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd1.exp).div_const 2 using 1
    dsimp only [z]; ring
  have hev := eventually_ge_of_hasDerivAt_linear_inflow (T₁ := 0) (a := 1) (k := 2)
    zero_lt_one zero_lt_two (Continuous.continuousOn (by fun_prop)) hz0 hzd (fun t _ ↦ le_rfl)
  exact ⟨hz0, hzd, by simpa only [show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num] using hev⟩

/-- **Sharpness counterexample (zero inflow `a = 0`)**: `z(t) = exp (-t)` satisfies `0 ≤ z 0` and
`z'(t) = 0 - 1 * z(t)`, yet no positive uniform persistence threshold `c > 0` holds eventually. -/
theorem linearInflow_sharpness_zero_inflow :
    let z : ℝ → ℝ := fun t ↦ Real.exp (-t)
    0 ≤ z 0 ∧ (∀ t > 0, HasDerivAt z (0 - 1 * z t) t) ∧
      ∀ c > 0, ¬ ∀ᶠ t in atTop, c ≤ z t := by
  intro z
  refine ⟨by simp [z], fun t _ ↦ ?_, fun c hc hev ↦ ?_⟩
  · exact ((hasDerivAt_id' t).neg.exp).congr_deriv (by simp [z])
  · have htend : Tendsto z atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    linarith [ge_of_tendsto htend hev]

/-- **Sharpness counterexample (vanishing inflow on the simplex)**: for the one-way exchange
field `v(x) = (-x 0, x 0)` (lacking inflow into compartment `0`), the global simplex solution
starting at `!₂[1, 0]` converges to the boundary equilibrium `!₂[0, 1]`, and when `v = 0` every
point of `ODE.massSimplex (Fin 2) 1` is stationary. -/
theorem oneWayExchange_vanishing_witness :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0, x 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Tendsto (globalSimplexSol zero_le_one v x₀) atTop (𝓝 (WithLp.toLp 2 ![0, 1])) ∧
      ∀ y ∈ massSimplex (Fin 2) 1,
        ∀ t ≥ 0, globalSimplexSol zero_le_one (fun _ ↦ 0) y t = y := by
  intro v x₀
  have hv_lip : LipschitzOnWith 2 v (boxCube (Fin 2) 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 1 - y 1)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.exp (-t), 1 - Real.exp (-t)]
  have hγ_box : ∀ t ∈ Ioi (0 : ℝ), γ t ∈ boxCube (Fin 2) 0 1 := fun t ht i ↦ by
    have ht_pos : 0 < t := ht
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    fin_cases i
    · change 0 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1; exact ⟨h0, h1⟩
    · change 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1; exact ⟨by linarith, by linarith⟩
  have hγ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt γ (v (γ t)) t := fun t _ ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.exp (-s), 1 - Real.exp (-s)])
        ![-γ t 0, γ t 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact ((hasDerivAt_id' t).neg.exp).congr_deriv (by
          change Real.exp (-t) * -1 = -Real.exp (-t); ring)
      · exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t).neg.exp).congr_deriv (by
          change 0 - Real.exp (-t) * -1 = Real.exp (-t); ring)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have heq : EqOn γ (globalSimplexSol zero_le_one v x₀) (Ici 0) :=
    eqOn_globalSimplexSol_of_hasDerivAt zero_le_one hv_lip
      (Continuous.continuousOn
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
          (continuous_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)))
      (by ext i; fin_cases i <;> simp [γ, x₀]) hγ_box hγ_deriv
  have hlim_γ : Tendsto γ atTop (𝓝 (WithLp.toLp 2 ![0, 1])) := by
    have hpi : Tendsto (fun t : ℝ ↦ ![Real.exp (-t), 1 - Real.exp (-t)]) atTop (𝓝 ![0, 1]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · change Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0)
        exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      · change Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1)
        simpa only [Function.comp_def, sub_zero] using
          tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp hpi
  refine ⟨hlim_γ.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ heq ht), fun y hy t ht ↦ ?_⟩
  have h0_lip : LipschitzOnWith 0
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (boxCube (Fin 2) 0 1) := LipschitzWith.const' 0 |>.lipschitzOnWith
  exact (eqOn_globalSimplexSol_of_hasDerivAt zero_le_one h0_lip continuousOn_const rfl
    (fun _ _ ↦ massSimplex_subset_boxCube (Fin 2) 1 hy)
    (fun s _ ↦ hasDerivAt_const s y) ht).symm

/-- **Sharpness counterexample (zero Chetaev rate `α = 0`)**: dropping `α > 0` allows a
trajectory with `0 < L (x 0)` and `(L ∘ x)' = 0 * L (x t)` to stay inside `Metric.ball 0 1`
for all `t ≥ 0`. -/
theorem chetaev_sharpness_zero_rate :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 0]
    L 0 = 0 ∧ 0 < L (x 0) ∧ (∀ t > 0, HasDerivAt (L ∘ x) (0 * L (x t)) t) ∧
      ∀ t ≥ 0, x t ∈ Metric.ball 0 1 := by
  intro L x
  refine ⟨rfl, by norm_num [L, x], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · change HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) (0 * (1 / 2 : ℝ)) t
    rw [zero_mul]
    exact hasDerivAt_const t (1 / 2 : ℝ)
  · rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Witnesses

end ODE
