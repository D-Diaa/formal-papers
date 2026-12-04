/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LocalConeChart
public import PaperLib.Geometry.Lorentzian.TemporalSplitting

import PaperLib.Geometry.Lorentzian.TimeFunction
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ClusterPt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Locally Lipschitz Push-Up, Causal Simplicity, and Strong Causality

Building on `PaperLib.Geometry.Lorentzian.LocalConeChart`, this module proves:
1. **Locally Lipschitz push-up** (`Lorentzian.ChronoLt.trans_lipCausalLe`,
   `Lorentzian.LipCausalLe.trans_chronoLt`) via exponential time-tilting in flat-cone coordinates
   and hyperboloid Jensen polygonal approximation.
2. **Bernal--Sánchez causal simplicity and strong causality** from compact causal diamonds alone:
   closedness of the causal relation (`Lorentzian.isClosed_lipCausalLe_of_compact_segments`),
   upgrade from piecewise-smooth to locally Lipschitz global hyperbolicity
   (`Lorentzian.isLipGloballyHyperbolic_of_isGloballyHyperbolic`), small causal diamond
   neighborhood bases (`Lorentzian.exists_small_lipCausalSegment`), compactness of causal hulls
   `J(K₁, K₂)` (`Lorentzian.isCompact_iUnion₂_lipCausalSegment`), and non-imprisonment of
   inextendible locally Lipschitz causal curves
   (`Lorentzian.eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve`).

## Main declarations

* `Lorentzian.ChronoLt.trans_lipCausalLe`, `Lorentzian.LipCausalLe.trans_chronoLt`,
  `Lorentzian.ChronoLt.trans_causalLe`, `Lorentzian.CausalLe.trans_chronoLt`
* `Lorentzian.isClosed_lipCausalLe_of_compact_segments`,
  `Lorentzian.isLipGloballyHyperbolic_of_isGloballyHyperbolic`,
  `Lorentzian.exists_small_lipCausalSegment`,
  `Lorentzian.isCompact_iUnion₂_lipCausalSegment`,
  `Lorentzian.eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve`,
  `Lorentzian.minkowski2_isLipGloballyHyperbolic`
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Lorentzian

/-! ### 1. Hyperboloid Convexity and Locally Lipschitz Push-Up -/

section PushUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- If `u_tl` is future-pointing timelike at `y`, `g y v v < 0`, and `g y u_tl v < 0`, then `v` is
future-pointing timelike at `y`. -/
private theorem isFutureTimelikeVector_of_pairing_timelike {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {y : X} {u_tl v : TangentSpace I y}
    (hu : IsFutureTimelikeVector τ y u_tl) (hv_sq : g y v v < 0) (hpair : g y u_tl v < 0) :
    IsFutureTimelikeVector τ y v := by
  have hv_caus : IsCausalVector g y v := ((isTimelikeVector_iff g y v).mpr hv_sq).isCausalVector
  rcases hg.isFutureCausalVector_or_neg τ hv_caus with ⟨hfc, -⟩ | ⟨hneg, -⟩
  · exact (isFutureTimelikeVector_iff τ y v).mpr
      ⟨hv_sq, ((isFutureCausalVector_iff τ y v).mp hfc).2⟩
  · exfalso
    have hneg_pair := hg.apply_neg_of_isFutureTimelikeVector hu hneg
    rw [map_neg] at hneg_pair
    linarith

/-- **Strict reverse Cauchy--Schwarz on future hyperboloids.**
If `g x v v ≤ -c`, `g x w w ≤ -c` (`0 ≤ c`), `g x (τ x) v < 0`, and `g x (τ x) w < 0`, then
`g x v w ≤ -c`. -/
private theorem apply_le_neg_of_apply_self_le_neg {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x : X} {v w : TangentSpace I x} {c : ℝ} (hc : 0 ≤ c)
    (hv : g x v v ≤ -c) (hw : g x w w ≤ -c)
    (hv_t : g x (τ x) v < 0) (hw_t : g x (τ x) w < 0) :
    g x v w ≤ -c := by
  set T := τ x
  have hT : g x T T < 0 := τ.timelike x
  set a : ℝ := -g x T T
  have ha : 0 < a := neg_pos.mpr hT
  set α : ℝ := g x T v / g x T T
  set β : ℝ := g x T w / g x T T
  have hα : 0 < α := div_pos_of_neg_of_neg hv_t hT
  have hβ : 0 < β := div_pos_of_neg_of_neg hw_t hT
  set u : TangentSpace I x := v - α • T
  set z : TangentSpace I x := w - β • T
  have hu : g x T u = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
  have hz : g x T z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul, β]; field_simp [hT.ne]; ring
  have hp : 0 ≤ g x u u := hg.nonneg_of_ortho_timelike hT hu
  have hq : 0 ≤ g x z z := hg.nonneg_of_ortho_timelike hT hz
  have hcs : g x u z ^ 2 ≤ g x u u * g x z z := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp
    · have huu : 0 < g x u u := hg.pos_of_ortho_timelike hT hu hu0
      set t : ℝ := -g x u z / g x u u
      have hperp : g x T (t • u + z) = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hu, hz, mul_zero, add_zero]
      have hnn := hg.nonneg_of_ortho_timelike hT hperp
      have hexp : g x (t • u + z) (t • u + z) =
          t ^ 2 * g x u u + 2 * t * g x u z + g x z z := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x z u]; ring
      rw [hexp] at hnn
      have hcalc : (t ^ 2 * g x u u + 2 * t * g x u z + g x z z) * g x u u =
          g x u u * g x z z - g x u z ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
      nlinarith
  have hvv : g x v v = -a * α ^ 2 + g x u u := by
    conv_lhs => rw [show v = α • T + u by simp [u]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, g.apply_comm x u T, a]
    ring
  have hww : g x w w = -a * β ^ 2 + g x z z := by
    conv_lhs => rw [show w = β • T + z by simp [z]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hz, g.apply_comm x z T, a]
    ring
  have hvw : g x v w = -a * α * β + g x u z := by
    conv_lhs => rw [show v = α • T + u by simp [u], show w = β • T + z by simp [z]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, hz, g.apply_comm x u T, a]
    ring
  have hp_le : g x u u + c ≤ a * α ^ 2 := by linarith
  have hq_le : g x z z + c ≤ a * β ^ 2 := by linarith
  have hr_abs : |g x u z| ≤ Real.sqrt (g x u u) * Real.sqrt (g x z z) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hp]
    exact Real.sqrt_le_sqrt hcs
  have hsq_sum : (Real.sqrt (g x u u) * Real.sqrt (g x z z) + c) ^ 2 ≤
      (g x u u + c) * (g x z z + c) := by
    have hdiff : (g x u u + c) * (g x z z + c) -
        (Real.sqrt (g x u u) * Real.sqrt (g x z z) + c) ^ 2 =
        c * (Real.sqrt (g x u u) - Real.sqrt (g x z z)) ^ 2 := by
      have hs1 : Real.sqrt (g x u u) ^ 2 = g x u u := Real.sq_sqrt hp
      have hs2 : Real.sqrt (g x z z) ^ 2 = g x z z := Real.sq_sqrt hq
      nlinarith
    nlinarith [sq_nonneg (Real.sqrt (g x u u) - Real.sqrt (g x z z))]
  have hprod_le : (Real.sqrt (g x u u) * Real.sqrt (g x z z) + c) ^ 2 ≤ (a * α * β) ^ 2 :=
    hsq_sum.trans ((mul_le_mul hp_le hq_le (by positivity) (by positivity)).trans_eq (by ring))
  have hsum_le : Real.sqrt (g x u u) * Real.sqrt (g x z z) + c ≤ a * α * β := by
    have hpos_rhs : 0 < a * α * β := mul_pos (mul_pos ha hα) hβ
    exact (abs_le_of_sq_le_sq' hprod_le hpos_rhs.le).2
  have hr_le : g x u z ≤ Real.sqrt (g x u u) * Real.sqrt (g x z z) :=
    (le_abs_self _).trans hr_abs
  linarith

omit [FiniteDimensional ℝ E] in
private theorem exists_lipschitzOnWith_extChartAt_of_isLocalLipschitzCurveOn [I.Boundaryless]
    {γ : ℝ → X} {a b s₁ s₂ : ℝ} (hsub : Icc s₁ s₂ ⊆ Icc a b)
    (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) {x₀ : X}
    (hsrc : MapsTo γ (Icc s₁ s₂) (extChartAt I x₀).source) :
    ∃ K : ℝ≥0, LipschitzOnWith K (extChartAt I x₀ ∘ γ) (Icc s₁ s₂) := by
  have hγ' := (isLocalLipschitzCurveOn_iff I γ (Icc s₁ s₂)).mp (hγ.mono hsub)
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t₀ ht₀ ↦ ?_
  obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ'.2 t₀ ht₀
  have hcomp_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ t₀)) :=
    (contMDiffAt_extChartAt' (I := I) (by simpa using hsrc ht₀)).comp _
      ((contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := 1) (γ t₀)).contMDiffAt
        (extChartAt_target_mem_nhds (γ t₀)))
  obtain ⟨K₁, V, hV, hlip₁⟩ := hcomp_cd.contDiffAt.exists_lipschitzOnWith
  refine ⟨K₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin
    ((hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV)),
    fun s hsm t htm ↦ ?_⟩
  have hinv {q} (hq : q ∈ u) :
      (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ q)) =
        (extChartAt I x₀ ∘ γ) q := by
    simp only [Function.comp_apply, (extChartAt I (γ t₀)).left_inv (hmaps hq)]
  rw [← hinv hsm.1, ← hinv htm.1]
  exact (hlip₁ hsm.2 htm.2).trans <|
    (mul_le_mul_of_nonneg_left (hlip₀ hsm.1 htm.1) zero_le).trans_eq
      (by rw [ENNReal.coe_mul, mul_assoc])

private theorem norm_deriv_le_of_lipschitzOnWith_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {t₁ t₂ : ℝ} {M : ℝ≥0}
    (hlip : LipschitzOnWith M f (Icc t₁ t₂)) {s : ℝ} (hs : s ∈ Ioo t₁ t₂) :
    ‖deriv f s‖ ≤ M :=
  norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) hlip

/-- Polygonal chord approximation of a Lipschitz curve whose velocity lies almost everywhere in a
strict future hyperboloid. -/
private theorem polygonal_chronoLt_of_ae_hyperboloid {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {p p₀ : X} {c_in c_out : ℝ}
    (C : FlatConeChart I n g τ p₀ c_in c_out) (hc_in_nn : 0 ≤ c_in)
    {G_F : (EuclideanSpace ℝ (Fin n) × ℝ) →
      (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ}
    {L_G r₁ t₁ t_lim c₀ c₁ : ℝ} {M_w : ℝ≥0}
    {w_ε : ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    (hLG_nn : 0 ≤ L_G) (ht₁_lt : t₁ < t_lim) (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁)
    (hball_open : Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) ⊆
      Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀))
    (hGF_dist : ∀ {w₁ w₂},
      w₁ ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) →
      w₂ ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) →
      ‖G_F w₁ - G_F w₂‖ ≤ L_G * ‖w₁ - w₂‖)
    (hGF_pull : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (4 * C.r₀) ×ˢ
        Ioo (-4 * C.r₀) (4 * C.r₀),
      ∀ u₁ u₂, G_F w u₁ u₂ = g (C.invCoord w)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I C.invCoord w u₁)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) I C.invCoord w u₂))
    (hlip_w : LipschitzOnWith M_w w_ε (Icc t₁ t_lim))
    (hw_in_2r₁ : ∀ s ∈ Icc t₁ t_lim,
      w_ε s ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁))
    (hw_start_ch : ChronoLt τ p (C.invCoord (w_ε t₁)))
    (hw_end : w_ε t_lim = (0, 0))
    (hae_w : ∀ᵐ s ∂(volume.restrict (Ioo t₁ t_lim)),
      G_F (w_ε s) (deriv w_ε s) (deriv w_ε s) ≤ -c₀ ∧
      G_F (w_ε s) (0, 1) (deriv w_ε s) ≤ -c₁) :
    ChronoLt τ p p₀ := by
  let F_prod := EuclideanSpace ℝ (Fin n) × ℝ
  let e₀ : F_prod := (0, 1)
  have he₀_norm : ‖e₀‖ = 1 := by
    change max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖(1 : ℝ)‖ = 1
    simp only [norm_zero, Real.norm_eq_abs, abs_one, max_eq_right zero_le_one]
  let openCyl : Set F_prod := Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀)
  have hopenCyl : IsOpen openCyl := isOpen_ball.prod isOpen_Ioo
  have hGF_symm : ∀ w ∈ openCyl, ∀ u₁ u₂ : F_prod, G_F w u₁ u₂ = G_F w u₂ u₁ :=
    fun w hw u₁ u₂ ↦ by rw [hGF_pull w hw, hGF_pull w hw, g.apply_comm]
  set err_cap : ℝ := min (c₀ / 4) (c₁ / 2)
  have herr_cap_pos : 0 < err_cap := lt_min (by positivity) (by positivity)
  set C_err : ℝ := (L_G + 1) * ((M_w : ℝ) + 1) * ((M_w : ℝ) ^ 2 + 1)
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_err * (t_lim - t₁) / err_cap)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  set h_step : ℝ := (t_lim - t₁) / N
  have hh_pos : 0 < h_step := div_pos (sub_pos.mpr ht₁_lt) hN_pos
  have hh_err : L_G * ((M_w : ℝ) * h_step) * ((M_w : ℝ) ^ 2 + 1) ≤ err_cap := by
    have hlt_N : C_err * (t_lim - t₁) / err_cap < N := by
      dsimp [N]; push_cast; linarith
    have h1 : C_err * h_step ≤ err_cap := by
      dsimp only [h_step]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hN_pos).mpr
        ((div_lt_iff₀ herr_cap_pos).mp hlt_N |>.le.trans_eq (mul_comm _ _))
    have h2 : L_G * ((M_w : ℝ) * h_step) * ((M_w : ℝ) ^ 2 + 1) ≤ C_err * h_step := by
      have hle1 : L_G * (M_w : ℝ) ≤ (L_G + 1) * ((M_w : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) M_w.coe_nonneg (by positivity)
      calc L_G * ((M_w : ℝ) * h_step) * ((M_w : ℝ) ^ 2 + 1)
          = (L_G * (M_w : ℝ)) * (((M_w : ℝ) ^ 2 + 1) * h_step) := by ring
        _ ≤ ((L_G + 1) * ((M_w : ℝ) + 1)) * (((M_w : ℝ) ^ 2 + 1) * h_step) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = C_err * h_step := by dsimp [C_err]; ring
    exact h2.trans h1
  let pt : ℕ → ℝ := fun k ↦ t₁ + (k : ℝ) * h_step
  have hchord : ∀ k < N, ChronoLt τ (C.invCoord (w_ε (pt k))) (C.invCoord (w_ε (pt (k + 1)))) := by
    intro k hk
    set u_k := pt k
    set v_k := pt (k + 1)
    have huk_ge : t₁ ≤ u_k :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
    have hvk_le : v_k ≤ t_lim := by
      dsimp only [v_k, pt, h_step]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
      have hmul : ((k + 1 : ℕ) : ℝ) * ((t_lim - t₁) / N) ≤ N * ((t_lim - t₁) / N) :=
        mul_le_mul_of_nonneg_right hk1 hh_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
      linarith
    have huv_eq : v_k - u_k = h_step := by dsimp [u_k, v_k, pt]; push_cast; ring
    have huv_lt : u_k < v_k := by linarith
    have hsub_cc : Icc u_k v_k ⊆ Icc t₁ t_lim := Icc_subset_Icc huk_ge hvk_le
    have hsub_oo : Ioo u_k v_k ⊆ Ioo t₁ t_lim := Ioo_subset_Ioo huk_ge hvk_le
    have hAC_sub : AbsolutelyContinuousOnInterval w_ε u_k v_k := by
      have hl : LipschitzOnWith M_w w_ε (uIcc u_k v_k) := by
        rw [uIcc_of_le huv_lt.le]; exact hlip_w.mono hsub_cc
      exact hl.absolutelyContinuousOnInterval
    have hint_dw : IntervalIntegrable (deriv w_ε) volume u_k v_k :=
      hAC_sub.intervalIntegrable_deriv_of_finiteDimensional
    have hsub_int : ∫ s in u_k..v_k, deriv w_ε s = w_ε v_k - w_ε u_k :=
      hAC_sub.integral_deriv_eq_sub_of_finiteDimensional
    set z₁ := w_ε u_k
    set z₂ := w_ε v_k
    set Δ : F_prod := h_step⁻¹ • (z₂ - z₁)
    let seg : ℝ → F_prod := fun r ↦ z₁ + r • (z₂ - z₁)
    have hseg_2r₁ : ∀ r ∈ Icc (0 : ℝ) 1,
        seg r ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) :=
      fun r hr ↦ by
        have hconv := convex_closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁)
        have heq_seg : seg r = (1 - r) • z₁ + r • z₂ := by dsimp [seg]; module
        rw [heq_seg]
        exact hconv (hw_in_2r₁ u_k (hsub_cc (left_mem_Icc.mpr huv_lt.le)))
          (hw_in_2r₁ v_k (hsub_cc (right_mem_Icc.mpr huv_lt.le)))
          (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    have hseg_closedCyl : MapsTo seg (Icc 0 1)
        (Metric.closedBall 0 (4 * C.r₀) ×ˢ Icc (-4 * C.r₀) (4 * C.r₀)) := fun r hr ↦ by
      have hm := hball_open (hseg_2r₁ r hr)
      exact ⟨Metric.ball_subset_closedBall hm.1, Ioo_subset_Icc_self hm.2⟩
    have hseg_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F_prod) ∞ seg :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    refine (chronoLt_iff _ _ _).mpr ⟨C.invCoord ∘ seg, 0, 1,
      IsPiecewiseFutureTimelikeOn.of_contMDiffOn zero_lt_one
        (C.contMDiffOn_invCoord.comp hseg_sm.contMDiffOn hseg_closedCyl) fun r hr ↦ ?_,
      by simp [seg, z₁], by simp [seg, z₁, z₂]⟩
    set q := seg r
    have hq_2r₁ : q ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) :=
      hseg_2r₁ r hr
    have hq_open : q ∈ openCyl := hball_open hq_2r₁
    have hinv_at : ContMDiffAt 𝓘(ℝ, F_prod) I ∞ C.invCoord q :=
      C.contMDiffOn_invCoord.contMDiffAt
        (hopenCyl.mem_nhds hq_open |> Filter.mem_of_superset <|
          fun _ h ↦ ⟨Metric.ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩)
    have hseg_deriv : HasDerivAt seg (z₂ - z₁) r := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id r).smul_const (z₂ - z₁)).const_add z₁
    have hseg_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F_prod) seg r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (z₂ - z₁)) := by
      refine (hasMFDerivAt_iff_hasFDerivAt.mpr hseg_deriv.hasFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun t ↦ ?_)
      let t' : ℝ := t
      change t' • (z₂ - z₁) = ((1 : ℝ →L[ℝ] ℝ).smulRight (z₂ - z₁)) t'
      simp [one_apply_eq_self]
    have hcomp_mfd := (hinv_at.mdifferentiableAt (by simp)).hasMFDerivAt.comp r hseg_mfd
    have hvel_eq : curveVelocityWithin I (C.invCoord ∘ seg) (Icc 0 1) r =
        mfderiv 𝓘(ℝ, F_prod) I C.invCoord q (z₂ - z₁) := by
      refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ (uniqueDiffOn_Icc zero_lt_one r hr)
      refine hcomp_mfd.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun t ↦ ?_)
      let t' : ℝ := t
      change mfderiv 𝓘(ℝ, F_prod) I C.invCoord q (t' • (z₂ - z₁)) =
        t' • mfderiv 𝓘(ℝ, F_prod) I C.invCoord q (z₂ - z₁)
      exact map_smul _ t' (z₂ - z₁)
    change IsFutureTimelikeVector τ (C.invCoord q)
      (curveVelocityWithin I (C.invCoord ∘ seg) (Icc 0 1) r)
    rw [hvel_eq]
    have he₀_tl_q : IsFutureTimelikeVector τ (C.invCoord q)
        (mfderiv 𝓘(ℝ, F_prod) I C.invCoord q e₀) :=
      C.inner_cone q hq_open e₀ zero_lt_one (by simp [e₀, hc_in_nn])
    have hae_q : ∀ᵐ s ∂(volume.restrict (Ioo u_k v_k)),
        G_F q (deriv w_ε s) (deriv w_ε s) ≤ -(3 / 4) * c₀ ∧
        G_F q e₀ (deriv w_ε s) ≤ -(1 / 2) * c₁ ∧
        IsFutureTimelikeVector τ (C.invCoord q)
          (mfderiv 𝓘(ℝ, F_prod) I C.invCoord q (deriv w_ε s)) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_oo le_rfl) hae_w,
        ae_restrict_mem measurableSet_Ioo] with s ⟨hsq_s, hp_s⟩ hs_oo
      have hs_cc : s ∈ Icc u_k v_k := Ioo_subset_Icc_self hs_oo
      have hw_dist_q : ‖w_ε s - q‖ ≤ (M_w : ℝ) * h_step := by
        have heq_wq : w_ε s - q = (1 - r) • (w_ε s - z₁) + r • (w_ε s - z₂) := by
          dsimp [q, seg]; module
        have hd1 : ‖w_ε s - z₁‖ ≤ (M_w : ℝ) * h_step := by
          have hl := hlip_w (hsub_cc hs_cc) (hsub_cc (left_mem_Icc.mpr huv_lt.le))
          rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hs_cc.1), ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul M_w.coe_nonneg,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg M_w.coe_nonneg (sub_nonneg.mpr hs_cc.1))] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [hs_cc.2]) M_w.coe_nonneg)
        have hd2 : ‖w_ε s - z₂‖ ≤ (M_w : ℝ) * h_step := by
          have hl := hlip_w (hsub_cc hs_cc) (hsub_cc (right_mem_Icc.mpr huv_lt.le))
          rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hs_cc.2), neg_sub, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul M_w.coe_nonneg,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg M_w.coe_nonneg (sub_nonneg.mpr hs_cc.2))] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [hs_cc.1]) M_w.coe_nonneg)
        rw [heq_wq]
        calc ‖(1 - r) • (w_ε s - z₁) + r • (w_ε s - z₂)‖
            ≤ ‖(1 - r) • (w_ε s - z₁)‖ + ‖r • (w_ε s - z₂)‖ := norm_add_le _ _
          _ = (1 - r) * ‖w_ε s - z₁‖ + r * ‖w_ε s - z₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2),
                Real.norm_of_nonneg hr.1]
          _ ≤ (1 - r) * ((M_w : ℝ) * h_step) + r * ((M_w : ℝ) * h_step) :=
              add_le_add (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr hr.2))
                (mul_le_mul_of_nonneg_left hd2 hr.1)
          _ = (M_w : ℝ) * h_step := by ring
      have hGF_qw : ‖G_F q - G_F (w_ε s)‖ ≤ L_G * ((M_w : ℝ) * h_step) :=
        (hGF_dist hq_2r₁ (hw_in_2r₁ s (hsub_cc hs_cc))).trans
          (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hw_dist_q hLG_nn)
      have hdw_norm : ‖deriv w_ε s‖ ≤ M_w :=
        norm_deriv_le_of_lipschitzOnWith_Icc hlip_w (hsub_oo hs_oo)
      have hMw_le : (M_w : ℝ) ≤ (M_w : ℝ) ^ 2 + 1 := by
        nlinarith [sq_nonneg ((M_w : ℝ) - 1 / 2)]
      have h1_q : G_F q (deriv w_ε s) (deriv w_ε s) ≤ -(3 / 4) * c₀ := by
        have hop1 := ((G_F q - G_F (w_ε s)) (deriv w_ε s)).le_opNorm (deriv w_ε s)
        have hop2 := (G_F q - G_F (w_ε s)).le_opNorm (deriv w_ε s)
        have herr_sq : G_F q (deriv w_ε s) (deriv w_ε s) -
            G_F (w_ε s) (deriv w_ε s) (deriv w_ε s) ≤ err_cap := by
          calc G_F q (deriv w_ε s) (deriv w_ε s) - G_F (w_ε s) (deriv w_ε s) (deriv w_ε s)
              ≤ ‖(G_F q - G_F (w_ε s)) (deriv w_ε s) (deriv w_ε s)‖ := Real.le_norm_self _
            _ ≤ ‖(G_F q - G_F (w_ε s)) (deriv w_ε s)‖ * ‖deriv w_ε s‖ := hop1
            _ ≤ (‖G_F q - G_F (w_ε s)‖ * ‖deriv w_ε s‖) * ‖deriv w_ε s‖ :=
                mul_le_mul_of_nonneg_right hop2 (norm_nonneg _)
            _ ≤ (L_G * ((M_w : ℝ) * h_step)) * ((M_w : ℝ) ^ 2 + 1) := by
                have hsq_le : ‖deriv w_ε s‖ * ‖deriv w_ε s‖ ≤ (M_w : ℝ) ^ 2 + 1 := by
                  have hp2 : ‖deriv w_ε s‖ ^ 2 ≤ (M_w : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hdw_norm 2
                  linarith [sq ‖deriv w_ε s‖]
                calc (‖G_F q - G_F (w_ε s)‖ * ‖deriv w_ε s‖) * ‖deriv w_ε s‖
                    = ‖G_F q - G_F (w_ε s)‖ * (‖deriv w_ε s‖ * ‖deriv w_ε s‖) := by ring
                  _ ≤ (L_G * ((M_w : ℝ) * h_step)) * ((M_w : ℝ) ^ 2 + 1) :=
                      mul_le_mul hGF_qw hsq_le (by positivity) (by positivity)
            _ ≤ err_cap := hh_err
        have herr_c₀ : err_cap ≤ c₀ / 4 := min_le_left _ _
        linarith
      have h2_q : G_F q e₀ (deriv w_ε s) ≤ -(1 / 2) * c₁ := by
        have hop1 := ((G_F q - G_F (w_ε s)) e₀).le_opNorm (deriv w_ε s)
        have hop2 := (G_F q - G_F (w_ε s)).le_opNorm e₀
        rw [he₀_norm, mul_one] at hop2
        have herr_lin : G_F q e₀ (deriv w_ε s) - G_F (w_ε s) e₀ (deriv w_ε s) ≤ err_cap := by
          calc G_F q e₀ (deriv w_ε s) - G_F (w_ε s) e₀ (deriv w_ε s)
              ≤ ‖(G_F q - G_F (w_ε s)) e₀ (deriv w_ε s)‖ := Real.le_norm_self _
            _ ≤ ‖(G_F q - G_F (w_ε s)) e₀‖ * ‖deriv w_ε s‖ := hop1
            _ ≤ (L_G * ((M_w : ℝ) * h_step)) * ((M_w : ℝ) ^ 2 + 1) :=
                mul_le_mul (hop2.trans hGF_qw) (hdw_norm.trans hMw_le) (norm_nonneg _)
                  (by positivity)
            _ ≤ err_cap := hh_err
        have herr_c₁ : err_cap ≤ c₁ / 2 := min_le_right _ _
        linarith
      refine ⟨h1_q, h2_q, isFutureTimelikeVector_of_pairing_timelike hg he₀_tl_q ?_ ?_⟩
      · exact (hGF_pull q hq_open (deriv w_ε s) (deriv w_ε s)).symm.trans_lt
          (by linarith [hc₀_pos])
      · exact (hGF_pull q hq_open e₀ (deriv w_ε s)).symm.trans_lt (by linarith [hc₁_pos])
    have hae_Icc : ∀ᵐ s ∂(volume.restrict (Icc u_k v_k)),
        G_F q (deriv w_ε s) (deriv w_ε s) ≤ -(3 / 4) * c₀ ∧
        G_F q e₀ (deriv w_ε s) ≤ -(1 / 2) * c₁ ∧
        IsFutureTimelikeVector τ (C.invCoord q)
          (mfderiv 𝓘(ℝ, F_prod) I C.invCoord q (deriv w_ε s)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact hae_q
    have hpair_chord : G_F q e₀ (z₂ - z₁) < 0 := by
      have hint_e₀ : IntervalIntegrable (fun s ↦ G_F q e₀ (deriv w_ε s)) volume u_k v_k :=
        intervalIntegrable_iff.mpr ((G_F q e₀).integrable_comp (intervalIntegrable_iff.mp hint_dw))
      have heq_int : G_F q e₀ (z₂ - z₁) = ∫ s in u_k..v_k, G_F q e₀ (deriv w_ε s) := by
        rw [← hsub_int, ← (G_F q e₀).intervalIntegral_comp_comm hint_dw]
      have hle_int : ∫ s in u_k..v_k, G_F q e₀ (deriv w_ε s) ≤
          ∫ _ in u_k..v_k, (-(1 / 2) * c₁) :=
        intervalIntegral.integral_mono_ae_restrict huv_lt.le hint_e₀ intervalIntegrable_const
          (hae_Icc.mono fun _ h ↦ h.2.1)
      rw [intervalIntegral.integral_const, huv_eq, smul_eq_mul] at hle_int
      have hneg_rhs : h_step * (-(1 / 2) * c₁) < 0 :=
        mul_neg_of_pos_of_neg hh_pos (by linarith [hc₁_pos])
      linarith
    have hae_step1 : ∀ᵐ s₁ ∂(volume.restrict (Icc u_k v_k)),
        G_F q Δ (deriv w_ε s₁) ≤ -(3 / 4) * c₀ := by
      refine hae_Icc.mono fun s₁ ⟨hsq₁, _, hft₁⟩ ↦ ?_
      have hae_s₂ : ∀ᵐ s₂ ∂(volume.restrict (Icc u_k v_k)),
          G_F q (deriv w_ε s₁) (deriv w_ε s₂) ≤ -(3 / 4) * c₀ := by
        refine hae_Icc.mono fun s₂ ⟨hsq₂, _, hft₂⟩ ↦ ?_
        have hle12 := apply_le_neg_of_apply_self_le_neg hg (c := (3 / 4) * c₀) (by positivity)
          ((hGF_pull q hq_open (deriv w_ε s₁) (deriv w_ε s₁)).symm.trans_le
            ((neg_mul (3 / 4 : ℝ) c₀).symm ▸ hsq₁))
          ((hGF_pull q hq_open (deriv w_ε s₂) (deriv w_ε s₂)).symm.trans_le
            ((neg_mul (3 / 4 : ℝ) c₀).symm ▸ hsq₂))
          ((isFutureTimelikeVector_iff τ _ _).mp hft₁).2
          ((isFutureTimelikeVector_iff τ _ _).mp hft₂).2
        exact (neg_mul (3 / 4 : ℝ) c₀) ▸
          (hGF_pull q hq_open (deriv w_ε s₁) (deriv w_ε s₂)).trans_le hle12
      have hint_s₁ : IntervalIntegrable (fun s₂ ↦ G_F q (deriv w_ε s₁) (deriv w_ε s₂))
          volume u_k v_k :=
        intervalIntegrable_iff.mpr
          ((G_F q (deriv w_ε s₁)).integrable_comp (intervalIntegrable_iff.mp hint_dw))
      have heq_int : G_F q (deriv w_ε s₁) (z₂ - z₁) =
          ∫ s₂ in u_k..v_k, G_F q (deriv w_ε s₁) (deriv w_ε s₂) := by
        rw [← hsub_int, ← (G_F q (deriv w_ε s₁)).intervalIntegral_comp_comm hint_dw]
      have hle_int : ∫ s₂ in u_k..v_k, G_F q (deriv w_ε s₁) (deriv w_ε s₂) ≤
          ∫ _ in u_k..v_k, (-(3 / 4) * c₀) :=
        intervalIntegral.integral_mono_ae_restrict huv_lt.le hint_s₁ intervalIntegrable_const
          hae_s₂
      rw [intervalIntegral.integral_const, huv_eq, smul_eq_mul] at hle_int
      rw [hGF_symm q hq_open Δ (deriv w_ε s₁)]
      dsimp only [Δ]
      rw [map_smul, smul_eq_mul, heq_int]
      calc h_step⁻¹ * ∫ s₂ in u_k..v_k, G_F q (deriv w_ε s₁) (deriv w_ε s₂)
          ≤ h_step⁻¹ * (h_step * (-(3 / 4) * c₀)) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hh_pos.le)
        _ = -(3 / 4) * c₀ := inv_mul_cancel_left₀ hh_pos.ne' _
    have hΔ_sq : G_F q Δ Δ ≤ -(3 / 4) * c₀ := by
      have hint_Δ : IntervalIntegrable (fun s₁ ↦ G_F q Δ (deriv w_ε s₁)) volume u_k v_k :=
        intervalIntegrable_iff.mpr
          ((G_F q Δ).integrable_comp (intervalIntegrable_iff.mp hint_dw))
      have heq_int : G_F q Δ (z₂ - z₁) = ∫ s₁ in u_k..v_k, G_F q Δ (deriv w_ε s₁) := by
        rw [← hsub_int, ← (G_F q Δ).intervalIntegral_comp_comm hint_dw]
      have hle_int : ∫ s₁ in u_k..v_k, G_F q Δ (deriv w_ε s₁) ≤
          ∫ _ in u_k..v_k, (-(3 / 4) * c₀) :=
        intervalIntegral.integral_mono_ae_restrict huv_lt.le hint_Δ intervalIntegrable_const
          hae_step1
      rw [intervalIntegral.integral_const, huv_eq, smul_eq_mul] at hle_int
      have hΔ_rhs : G_F q Δ Δ = h_step⁻¹ * G_F q Δ (z₂ - z₁) := by
        conv_lhs => rw [show G_F q Δ Δ = G_F q Δ (h_step⁻¹ • (z₂ - z₁)) from rfl]
        rw [map_smul, smul_eq_mul]
      rw [hΔ_rhs, heq_int]
      calc h_step⁻¹ * ∫ s₁ in u_k..v_k, G_F q Δ (deriv w_ε s₁)
          ≤ h_step⁻¹ * (h_step * (-(3 / 4) * c₀)) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hh_pos.le)
        _ = -(3 / 4) * c₀ := inv_mul_cancel_left₀ hh_pos.ne' _
    have hchord_sq : G_F q (z₂ - z₁) (z₂ - z₁) < 0 := by
      have hz_eq : z₂ - z₁ = h_step • Δ := by
        dsimp only [Δ]; rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
      have hsq_eq : G_F q (h_step • Δ) (h_step • Δ) = h_step * (h_step * G_F q Δ Δ) := by
        simp only [map_smul, smul_apply, smul_eq_mul]
      rw [hz_eq, hsq_eq]
      have hneg_Δ : G_F q Δ Δ < 0 := by linarith [hc₀_pos]
      exact mul_neg_of_pos_of_neg hh_pos (mul_neg_of_pos_of_neg hh_pos hneg_Δ)
    refine isFutureTimelikeVector_of_pairing_timelike hg he₀_tl_q ?_ ?_
    · exact (hGF_pull q hq_open (z₂ - z₁) (z₂ - z₁)).symm.trans_lt hchord_sq
    · exact (hGF_pull q hq_open e₀ (z₂ - z₁)).symm.trans_lt hpair_chord
  have hchain : ∀ k ≤ N, ChronoLt τ p (C.invCoord (w_ε (pt k))) := by
    intro k hk
    induction k with
    | zero =>
      have hpt0 : pt 0 = t₁ := by simp [pt]
      rwa [hpt0]
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (hchord k (Nat.lt_of_succ_le hk))
  have hptN : pt N = t_lim := by
    dsimp only [pt, h_step]
    rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]
  have hend := hchain N le_rfl
  rwa [hptN, hw_end, C.invCoord_zero] at hend

/-- Single-chart exponential-tilt and polygonal-chord push-up step. -/
private theorem chronoLt_at_limit_of_isLipFutureCausalCurveOn [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {p : X} {γ : ℝ → X} {a b t_lim : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ γ a b) (ha_lt : a < t_lim) (ht_le : t_lim ≤ b)
    (hprev : ∀ t₁ ∈ Ico a t_lim, ChronoLt τ p (γ t₁)) :
    ChronoLt τ p (γ t_lim) := by
  let p₀ : X := γ t_lim
  let F_prod := EuclideanSpace ℝ (Fin n) × ℝ
  let e₀ : F_prod := (0, 1)
  have he₀_norm : ‖e₀‖ = 1 := by
    change max ‖(0 : EuclideanSpace ℝ (Fin n))‖ ‖(1 : ℝ)‖ = 1
    simp only [norm_zero, Real.norm_eq_abs, abs_one, max_eq_right zero_le_one]
  obtain ⟨C, -, hAg0, -⟩ := exists_flatConeChart hg τ p₀
    (c_in := 1 / 2) (c_out := 2) (by norm_num) (by norm_num) (by norm_num)
  have hr₀_pos : 0 < C.r₀ := C.r₀_pos
  let e := trivializationAt E (TangentSpace I) p₀
  have hp₀_src : p₀ ∈ (extChartAt I p₀).source := mem_extChartAt_source p₀
  have hp₀_base : p₀ ∈ e.baseSet := by simp [e]
  -- Pull back `g.chartMetric p₀` along `w ↦ extChartAt I p₀ p₀ + C.A.symm w` to `F_prod`.
  let ψ_E : F_prod → E := fun w ↦ extChartAt I p₀ p₀ + C.A.symm w
  let S_A : F_prod →L[ℝ] E := C.A.symm.toContinuousLinearMap
  let G_F : F_prod → (F_prod →L[ℝ] F_prod →L[ℝ] ℝ) := fun w ↦
    ((g.chartMetric p₀ (ψ_E w)).comp S_A).flip.comp S_A |>.flip
  have hGF_apply : ∀ w (u₁ u₂ : F_prod),
      G_F w u₁ u₂ = g.chartMetric p₀ (ψ_E w) (C.A.symm u₁) (C.A.symm u₂) := fun _ _ _ ↦ rfl
  have hGF0 : ∀ u₁ u₂ : F_prod, G_F (0, 0) u₁ u₂ = inner ℝ u₁.1 u₂.1 - u₁.2 * u₂.2 := by
    intro u₁ u₂
    rw [hGF_apply]
    have hψ0 : ψ_E (0, 0) = extChartAt I p₀ p₀ := by simp [ψ_E]
    rw [hψ0, g.chartMetric_extChartAt_apply hp₀_src]
    have hsymm : ∀ v : E, e.symm p₀ v = v := fun v ↦ by
      have h1 : e.continuousLinearMapAt ℝ p₀ (v : TangentSpace I p₀) = v :=
        continuousLinearMapAt_trivializationAt_self (I := I) p₀ v
      have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hp₀_base
        (v : TangentSpace I p₀)
      rw [h1, Trivialization.symmL_apply (R := ℝ) e hp₀_base] at h2
      exact h2
    rw [hsymm, hsymm, hAg0, C.A.apply_symm_apply u₁, C.A.apply_symm_apply u₂]
  have hcm_cd : ContDiffAt ℝ ∞ (fun w ↦ g.chartMetric p₀ (ψ_E w)) (0, 0) := by
    have hcm := g.contDiffAt_chartMetric hp₀_src (by simp [I.range_eq_univ])
    have hψ0 : ψ_E (0, 0) = extChartAt I p₀ p₀ := by simp [ψ_E]
    exact (hψ0 ▸ hcm).comp (0, 0) (contDiff_const.add C.A.symm.contDiff).contDiffAt
  obtain ⟨L_cm, V_G, hVG_nhds, hlip_cm⟩ :=
    (hcm_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
  set L_G : ℝ := (L_cm : ℝ) * (‖S_A‖ * ‖S_A‖)
  have hLG_nn : 0 ≤ L_G := by dsimp [L_G]; positivity
  have hGF_dist : ∀ {w₁ w₂ : F_prod}, w₁ ∈ V_G → w₂ ∈ V_G →
      ‖G_F w₁ - G_F w₂‖ ≤ L_G * ‖w₁ - w₂‖ := fun {w₁ w₂} hw₁ hw₂ ↦ by
    have hcm_le : ‖g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)‖ ≤
        (L_cm : ℝ) * ‖w₁ - w₂‖ := by
      have h := hlip_cm hw₁ hw₂
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul L_cm.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg L_cm.coe_nonneg (norm_nonneg _))] at h
      exact h
    have hnorm : ‖G_F w₁ - G_F w₂‖ ≤
        ‖g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)‖ * (‖S_A‖ * ‖S_A‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₂ ↦ ?_
      change ‖(g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)) (S_A u₁) (S_A u₂)‖ ≤ _
      have h1 :=
        ((g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)) (S_A u₁)).le_opNorm (S_A u₂)
      have h2 := (g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)).le_opNorm (S_A u₁)
      have h3 := S_A.le_opNorm u₁
      have h4 := S_A.le_opNorm u₂
      calc ‖(g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)) (S_A u₁) (S_A u₂)‖
          ≤ ‖(g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)) (S_A u₁)‖ * ‖S_A u₂‖ := h1
        _ ≤ (‖g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)‖ * ‖S_A u₁‖) *
              (‖S_A‖ * ‖u₂‖) :=
            mul_le_mul h2 h4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)‖ * (‖S_A‖ * ‖u₁‖)) *
              (‖S_A‖ * ‖u₂‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖g.chartMetric p₀ (ψ_E w₁) - g.chartMetric p₀ (ψ_E w₂)‖ * (‖S_A‖ * ‖S_A‖) *
              ‖u₁‖ * ‖u₂‖ := by ring
    exact hnorm.trans <| (mul_le_mul_of_nonneg_right hcm_le (by positivity)).trans_eq
      (by dsimp [L_G]; ring)
  -- Relate `G_F w` and `mfderiv C.coord` / `mfderiv C.invCoord` on `openCyl`:
  let openCyl : Set F_prod := Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀)
  have hopenCyl : IsOpen openCyl := isOpen_ball.prod isOpen_Ioo
  have hmf_coord : ∀ y ∈ C.dom, ∀ v : TangentSpace I y,
      e.symm y (C.A.symm (mfderiv I 𝓘(ℝ, F_prod) C.coord y v : F_prod)) = v := fun y hy_dom v ↦ by
    have hy_src : y ∈ (extChartAt I p₀).source := C.dom_subset_source hy_dom
    have hy_base : y ∈ e.baseSet := by simpa [e] using hy_src
    have hcd_sub : HasFDerivAt (fun x : E ↦ C.A (x - extChartAt I p₀ p₀)) C.A.toContinuousLinearMap
        (extChartAt I p₀ y) :=
      C.A.toContinuousLinearMap.hasFDerivAt.comp (extChartAt I p₀ y)
        ((hasFDerivAt_id (extChartAt I p₀ y)).sub_const (extChartAt I p₀ p₀))
    have hmfd_coord : HasMFDerivAt I 𝓘(ℝ, F_prod) C.coord y
        (C.A.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p₀) y)) :=
      ((hasMFDerivAt_iff_hasFDerivAt.mpr hcd_sub).comp y
        (mdifferentiableAt_extChartAt (by simpa using hy_src)).hasMFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall C.coord_eq)
    rw [hmfd_coord.mfderiv]
    let u_E : E := mfderiv I 𝓘(ℝ, E) (extChartAt I p₀) y v
    change e.symm y (C.A.symm (C.A u_E)) = v
    rw [C.A.symm_apply_apply]
    have hw_eq : e.continuousLinearMapAt ℝ y v = u_E := by
      dsimp only [e, u_E]
      exact DFunLike.congr_fun
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (by simpa using hy_src)) v
    rw [← hw_eq, ← Trivialization.symmL_apply (R := ℝ) e hy_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
  have hmf_inv : ∀ w ∈ openCyl, ∀ u : F_prod,
      mfderiv 𝓘(ℝ, F_prod) I C.invCoord w u = e.symm (C.invCoord w) (C.A.symm u) := by
    intro w hw u
    obtain ⟨hy_dom, _⟩ := C.right_inv w hw
    have hcd_inv : MDifferentiableAt 𝓘(ℝ, F_prod) I C.invCoord w :=
      (C.contMDiffOn_invCoord.contMDiffAt
        (hopenCyl.mem_nhds hw |> Filter.mem_of_superset <|
          fun _ h ↦ ⟨Metric.ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩)).mdifferentiableAt
        (by simp)
    have hcd_coord : MDifferentiableAt I 𝓘(ℝ, F_prod) C.coord (C.invCoord w) :=
      (C.contMDiffOn_coord.contMDiffAt (C.isOpen_dom.mem_nhds hy_dom)).mdifferentiableAt (by simp)
    have hev_id : C.coord ∘ C.invCoord =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem (hopenCyl.mem_nhds hw) fun w' hw' ↦ (C.right_inv w' hw').2
    have hmfd_id : HasMFDerivAt 𝓘(ℝ, F_prod) 𝓘(ℝ, F_prod) (C.coord ∘ C.invCoord) w
        (ContinuousLinearMap.id ℝ F_prod) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id w).congr_of_eventuallyEq hev_id)
    have hcomp_u : (mfderiv I 𝓘(ℝ, F_prod) C.coord (C.invCoord w)
        (mfderiv 𝓘(ℝ, F_prod) I C.invCoord w u) : F_prod) = u := by
      have h1 := mfderiv_comp_apply w hcd_coord hcd_inv u
      rw [hmfd_id.mfderiv] at h1
      exact h1.symm
    have key := hmf_coord (C.invCoord w) hy_dom (mfderiv 𝓘(ℝ, F_prod) I C.invCoord w u)
    rw [hcomp_u] at key
    exact key.symm
  have hGF_pull : ∀ w ∈ openCyl, ∀ u₁ u₂ : F_prod,
      G_F w u₁ u₂ = g (C.invCoord w) (mfderiv 𝓘(ℝ, F_prod) I C.invCoord w u₁)
        (mfderiv 𝓘(ℝ, F_prod) I C.invCoord w u₂) := fun w hw u₁ u₂ ↦ by
    have hz1 : ‖w.1‖ ≤ 4 * C.r₀ := by
      have h := Metric.mem_ball.mp hw.1; rw [dist_zero_right] at h; exact h.le
    have hz2 : |w.2| ≤ 4 * C.r₀ := abs_le.mpr ⟨by linarith [hw.2.1], hw.2.2.le⟩
    have hztgt : ψ_E w ∈ (extChartAt I p₀).target := C.closedCyl_subset_target w hz1 hz2
    rw [hGF_apply, g.chartMetric_apply hztgt, ← C.invCoord_eq w, ← hmf_inv w hw u₁,
      ← hmf_inv w hw u₂]
  have hGF_symm : ∀ w ∈ openCyl, ∀ u₁ u₂ : F_prod, G_F w u₁ u₂ = G_F w u₂ u₁ :=
    fun w hw u₁ u₂ ↦ by rw [hGF_pull w hw, hGF_pull w hw, g.apply_comm]
  -- Choose small radius `r₁ > 0` inside `openCyl ∩ V_G` where `‖G_F w - G_F (0, 0)‖ < 1 / 4`.
  have h0_VG : ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ V_G := mem_of_mem_nhds hVG_nhds
  have hev_14 : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)),
      ‖G_F w - G_F (0, 0)‖ < 1 / 4 := by
    have hpos_den : 0 < 4 * (L_G + 1) := by positivity
    filter_upwards [hVG_nhds,
      Metric.ball_mem_nhds ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))
        (div_pos zero_lt_one hpos_den)] with w hw_V hw_b
    have hdist0 : ‖w - (0, 0)‖ < 1 / (4 * (L_G + 1)) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hw_b
    calc ‖G_F w - G_F (0, 0)‖
        ≤ L_G * ‖w - (0, 0)‖ := hGF_dist hw_V h0_VG
      _ ≤ (L_G + 1) * ‖w - (0, 0)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_G + 1) * (1 / (4 * (L_G + 1))) :=
          mul_lt_mul_of_pos_left hdist0 (by positivity)
      _ = 1 / 4 := by field_simp [(by positivity : L_G + 1 ≠ 0)]
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hopenCyl.mem_nhds ⟨Metric.mem_ball_self (by positivity),
      by linarith, by linarith⟩) (inter_mem hVG_nhds hev_14))
  set r₁ : ℝ := R₁ / 4
  have hr₁_pos : 0 < r₁ := by positivity
  have hball_2r₁ : Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) ⊆
      openCyl ∩ (V_G ∩ {w | ‖G_F w - G_F (0, 0)‖ < 1 / 4}) := fun w hw ↦
    hR₁_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by dsimp [r₁]; linarith)))
  have he₀_sq_le : ∀ w ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁),
      G_F w e₀ e₀ ≤ -1 / 2 := fun w hw ↦ by
    have h14 : ‖G_F w - G_F (0, 0)‖ < 1 / 4 := (hball_2r₁ hw).2.2
    have hdiff : |G_F w e₀ e₀ - G_F (0, 0) e₀ e₀| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]
      have h1 := ((G_F w - G_F (0, 0)) e₀).le_opNorm e₀
      have h2 := (G_F w - G_F (0, 0)).le_opNorm e₀
      rw [he₀_norm, mul_one] at h1 h2
      exact h1.trans (h2.trans h14.le)
    have h0 : G_F (0, 0) e₀ e₀ = -1 := by simp [hGF0, e₀]
    linarith [(abs_le.mp hdiff).2]
  have he₀_pair_le : ∀ w ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁),
      ∀ u : F_prod, 0 < u.2 → ‖u.1‖ < 2 * u.2 → G_F w e₀ u ≤ -(1 / 4) * ‖u‖ :=
    fun w hw u hu_pos hu_cone ↦ by
      have h14 : ‖G_F w - G_F (0, 0)‖ < 1 / 4 := (hball_2r₁ hw).2.2
      have hdiff : |G_F w e₀ u - G_F (0, 0) e₀ u| ≤ (1 / 4) * ‖u‖ := by
        rw [← Real.norm_eq_abs]
        have h1 := ((G_F w - G_F (0, 0)) e₀).le_opNorm u
        have h2 := (G_F w - G_F (0, 0)).le_opNorm e₀
        rw [he₀_norm, mul_one] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h14.le) (norm_nonneg u))
      have h0 : G_F (0, 0) e₀ u = -u.2 := by simp [hGF0, e₀]
      have hnorm_u : ‖u‖ ≤ 2 * u.2 := by
        change max ‖u.1‖ ‖u.2‖ ≤ 2 * u.2
        rw [Real.norm_eq_abs, abs_of_pos hu_pos]
        exact max_le hu_cone.le (by linarith)
      linarith [(abs_le.mp hdiff).2]
  -- Choose `t₁ ∈ Ico a t_lim` so `γ([t₁, t_lim]) ⊆ C.dom` and `C.coord (γ s) ∈ ball (0, 0) r₁`.
  have hγ_contAt : ContinuousWithinAt γ (Icc a b) t_lim :=
    hγ.continuousOn t_lim ⟨ha_lt.le, ht_le⟩
  have hpre_dom : γ ⁻¹' (C.dom ∩ C.coord ⁻¹' Metric.ball (0, 0) r₁) ∈ 𝓝[Icc a b] t_lim := by
    refine hγ_contAt.preimage_mem_nhdsWithin ?_
    refine (C.contMDiffOn_coord.continuousOn.isOpen_inter_preimage C.isOpen_dom
      isOpen_ball).mem_nhds ⟨C.mem_dom_self, ?_⟩
    rw [mem_preimage, C.coord_self]
    exact Metric.mem_ball_self hr₁_pos
  obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.mem_nhdsWithin_iff.mp hpre_dom
  set t₁ : ℝ := max a (t_lim - δ_t / 2)
  have ht₁_a : a ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < t_lim := max_lt ha_lt (by linarith)
  have hmaps_dom : ∀ s ∈ Icc t₁ t_lim,
      γ s ∈ C.dom ∧ C.coord (γ s) ∈ Metric.ball ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) r₁ :=
    fun s hs ↦ by
      have hs_ab : s ∈ Icc a b := ⟨ht₁_a.trans hs.1, hs.2.trans ht_le⟩
      have hs_ball : s ∈ Metric.ball t_lim δ_t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        have h1 : t_lim - δ_t / 2 ≤ s := (le_max_right a (t_lim - δ_t / 2)).trans hs.1
        linarith
      exact hδt_sub ⟨hs_ball, hs_ab⟩
  -- `z := C.coord ∘ γ` is Lipschitz on `[t₁, t_lim]`:
  let z : ℝ → F_prod := C.coord ∘ γ
  obtain ⟨M_ext, hlip_ext⟩ := exists_lipschitzOnWith_extChartAt_of_isLocalLipschitzCurveOn
    (Icc_subset_Icc ht₁_a ht_le) hγ.isLocalLipschitzCurveOn
    (fun s hs ↦ C.dom_subset_source (hmaps_dom s hs).1)
  let M : ℝ≥0 := ‖C.A.toContinuousLinearMap‖₊ * M_ext
  have hlip_z : LipschitzOnWith M z (Icc t₁ t_lim) := fun s₁ hs₁ s₂ hs₂ ↦ by
    have heq1 : z s₁ = C.A (extChartAt I p₀ (γ s₁) - extChartAt I p₀ p₀) := C.coord_eq (γ s₁)
    have heq2 : z s₂ = C.A (extChartAt I p₀ (γ s₂) - extChartAt I p₀ p₀) := C.coord_eq (γ s₂)
    rw [edist_dist, dist_eq_norm, heq1, heq2, ← map_sub, sub_sub_sub_cancel_right]
    have h1 := C.A.toContinuousLinearMap.le_opNorm (extChartAt I p₀ (γ s₁) - extChartAt I p₀ (γ s₂))
    calc ENNReal.ofReal ‖C.A (extChartAt I p₀ (γ s₁) - extChartAt I p₀ (γ s₂))‖
        ≤ ENNReal.ofReal (‖C.A.toContinuousLinearMap‖ *
            ‖extChartAt I p₀ (γ s₁) - extChartAt I p₀ (γ s₂)‖) := ENNReal.ofReal_le_ofReal h1
      _ = (‖C.A.toContinuousLinearMap‖₊ : ℝ≥0∞) *
            edist (extChartAt I p₀ (γ s₁)) (extChartAt I p₀ (γ s₂)) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
            edist_dist, dist_eq_norm]
      _ ≤ (‖C.A.toContinuousLinearMap‖₊ : ℝ≥0∞) * (M_ext * edist s₁ s₂) :=
          mul_le_mul_of_nonneg_left (hlip_ext hs₁ hs₂) zero_le
      _ = M * edist s₁ s₂ := by simp only [M, ENNReal.coe_mul, mul_assoc]
  -- Openness of `{y | ChronoLt τ p y}` around `γ t₁`:
  have hch_t₁ : ChronoLt τ p (γ t₁) := hprev t₁ ⟨ht₁_a, ht₁_lt⟩
  have hopen_Iplus : IsOpen {y : X | ChronoLt τ p y} := isOpen_chronoFuture hg τ p
  have hz_t₁_open : z t₁ ∈ openCyl :=
    (hball_2r₁ (Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp (hmaps_dom t₁ (left_mem_Icc.mpr ht₁_lt.le)).2).le.trans
        (by linarith)))).1
  have hinv_zt₁ : C.invCoord (z t₁) = γ t₁ :=
    C.left_inv (γ t₁) (hmaps_dom t₁ (left_mem_Icc.mpr ht₁_lt.le)).1
  have hpre_Iplus : C.invCoord ⁻¹' {y : X | ChronoLt τ p y} ∈ 𝓝 (z t₁) := by
    have hcont_inv : ContinuousAt C.invCoord (z t₁) :=
      C.contMDiffOn_invCoord.continuousOn.continuousAt
        (hopenCyl.mem_nhds hz_t₁_open |> Filter.mem_of_superset <|
          fun _ h ↦ ⟨Metric.ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩)
    exact hcont_inv.preimage_mem_nhds (hinv_zt₁.symm ▸ hopen_Iplus.mem_nhds hch_t₁)
  obtain ⟨δ_I, hδI_pos, hδI_sub⟩ := Metric.mem_nhds_iff.mp hpre_Iplus
  set δ_open : ℝ := min δ_I r₁
  have hδopen_pos : 0 < δ_open := lt_min hδI_pos hr₁_pos
  -- Exponential tilt parameters `K > 0` and `ε > 0`:
  set K : ℝ := 4 * L_G * (M : ℝ) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set E_max : ℝ := Real.exp (K * (t_lim - t₁))
  have hEmax_pos : 0 < E_max := Real.exp_pos _
  set ε : ℝ := δ_open / (2 * E_max)
  have hε_pos : 0 < ε := div_pos hδopen_pos (by positivity)
  have hεE_lt : ε * E_max < δ_open := by
    dsimp only [ε]
    have hne : E_max ≠ 0 := hEmax_pos.ne'
    calc δ_open / (2 * E_max) * E_max = δ_open / 2 := by field_simp [hne]
      _ < δ_open := half_lt_self hδopen_pos
  let ψ_tilt : ℝ → ℝ := fun s ↦ ε * (Real.exp (K * (t_lim - s)) - 1)
  let w_ε : ℝ → F_prod := fun s ↦ z s - ψ_tilt s • e₀
  have hw_end : w_ε t_lim = (0, 0) := by
    simp only [w_ε, z, Function.comp_apply, p₀, C.coord_self, ψ_tilt, sub_self, mul_zero,
      Real.exp_zero, zero_smul, Prod.mk_zero_zero]
  have hw_start_ch : ChronoLt τ p (C.invCoord (w_ε t₁)) := by
    refine hδI_sub (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm]
    have hdiff : w_ε t₁ - z t₁ = -(ψ_tilt t₁ • e₀) := by simp [w_ε]
    have hψ_nn : 0 ≤ ψ_tilt t₁ := mul_nonneg hε_pos.le
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le (sub_nonneg.mpr ht₁_lt.le))))
    have hψ_lt : ψ_tilt t₁ < δ_open := by
      calc ε * (Real.exp (K * (t_lim - t₁)) - 1)
          ≤ ε * E_max := mul_le_mul_of_nonneg_left (by dsimp [E_max]; linarith) hε_pos.le
        _ < δ_open := hεE_lt
    rw [hdiff, norm_neg, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hψ_nn]
    exact hψ_lt.trans_le (min_le_left _ _)
  have hw_in_2r₁ : ∀ s ∈ Icc t₁ t_lim,
      w_ε s ∈ Metric.closedBall ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (2 * r₁) :=
    fun s hs ↦ by
      rw [Metric.mem_closedBall, Prod.mk_zero_zero, dist_zero_right]
      have hz_lt : ‖z s‖ < r₁ := by
        have h := Metric.mem_ball.mp (hmaps_dom s hs).2
        rwa [Prod.mk_zero_zero, dist_zero_right] at h
      have hψ_nn : 0 ≤ ψ_tilt s := mul_nonneg hε_pos.le
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le (sub_nonneg.mpr hs.2))))
      have hψ_le : ψ_tilt s ≤ ε * E_max := by
        dsimp only [ψ_tilt, E_max]
        have hexp_le : Real.exp (K * (t_lim - s)) ≤ Real.exp (K * (t_lim - t₁)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hK_pos.le)
        exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      have hnorm : ‖w_ε s‖ ≤ ‖z s‖ + ψ_tilt s := by
        calc ‖z s - ψ_tilt s • e₀‖ ≤ ‖z s‖ + ‖ψ_tilt s • e₀‖ := norm_sub_le _ _
          _ = ‖z s‖ + ψ_tilt s := by rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hψ_nn]
      have hδ_r₁ : δ_open ≤ r₁ := min_le_right _ _
      linarith
  -- Smoothness & Lipschitz bound of `ψ_tilt`, hence Lipschitzness & AC of `w_ε`:
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ_tilt (-ε * K * Real.exp (K * (t_lim - s))) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ K * (t_lim - r)) (-K) s := by
      simpa only [mul_neg, mul_one] using ((hasDerivAt_id' s).const_sub t_lim).const_mul K
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (K * (t_lim - r)) - 1)
        (Real.exp (K * (t_lim - s)) * (-K)) s := (hd1.exp).sub_const 1
    exact (hd2.const_mul ε).congr_deriv (by ring)
  let M_ψ : ℝ≥0 := ⟨ε * K * E_max, by positivity⟩
  have hlip_ψ : LipschitzOnWith M_ψ (fun s ↦ ψ_tilt s • e₀) (Icc t₁ t_lim) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc t₁ t_lim)
      (fun s _ ↦ (((hψ_deriv s).smul_const e₀).hasDerivWithinAt)) fun s hs ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      show |-ε * K * Real.exp (K * (t_lim - s))| = ε * K * Real.exp (K * (t_lim - s)) from by
        rw [show -ε * K * Real.exp (K * (t_lim - s)) =
              -(ε * K * Real.exp (K * (t_lim - s))) by ring,
          abs_neg, abs_of_pos (by positivity)]]
    change ε * K * Real.exp (K * (t_lim - s)) ≤ ε * K * E_max
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hK_pos.le))
      (by positivity)
  let M_w : ℝ≥0 := M + M_ψ
  have hlip_w : LipschitzOnWith M_w w_ε (Icc t₁ t_lim) := hlip_z.sub hlip_ψ
  -- Almost-everywhere strict hyperboloid bound for `deriv w_ε s`:
  set c₀ : ℝ := (1 / 2) * (ε * K) ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set c₁ : ℝ := (1 / 2) * (ε * K)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hae_w : ∀ᵐ s ∂(volume.restrict (Ioo t₁ t_lim)),
      G_F (w_ε s) (deriv w_ε s) (deriv w_ε s) ≤ -c₀ ∧
      G_F (w_ε s) e₀ (deriv w_ε s) ≤ -c₁ := by
    have hsub_ab : Ioo t₁ t_lim ⊆ Icc a b :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc ht₁_a ht_le)
    filter_upwards [ae_mono (Measure.restrict_mono hsub_ab le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2,
      ae_restrict_mem measurableSet_Ioo] with s ⟨hmd_γ, hfc_γ⟩ hs_oo
    have hs_cc : s ∈ Icc t₁ t_lim := Ioo_subset_Icc_self hs_oo
    have hy_dom : γ s ∈ C.dom := (hmaps_dom s hs_cc).1
    have hy_src : γ s ∈ (extChartAt I p₀).source := C.dom_subset_source hy_dom
    have hcoord_at : MDifferentiableAt I 𝓘(ℝ, F_prod) C.coord (γ s) :=
      (C.contMDiffOn_coord.contMDiffAt (C.isOpen_dom.mem_nhds hy_dom)).mdifferentiableAt (by simp)
    have hdz : HasDerivAt z (mfderiv I 𝓘(ℝ, F_prod) C.coord (γ s) (curveVelocity I γ s)) s :=
      TauCeti.Manifold.hasDerivAt_comp_curve hcoord_at (hasMFDerivAt_curveVelocity hmd_γ)
    obtain ⟨v_s, hvs_def⟩ :
        ∃ v_s : F_prod, v_s = mfderiv I 𝓘(ℝ, F_prod) C.coord (γ s) (curveVelocity I γ s) :=
      ⟨_, rfl⟩
    set α_s : ℝ := ε * K * Real.exp (K * (t_lim - s))
    have hα_pos : 0 < α_s := by dsimp [α_s]; positivity
    have hα_ge : ε * K ≤ α_s := by
      dsimp only [α_s]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg hK_pos.le (sub_nonneg.mpr hs_cc.2)))
    have hdw : HasDerivAt w_ε (v_s + α_s • e₀) s := by
      have h1 := (hvs_def ▸ hdz).sub ((hψ_deriv s).smul_const e₀)
      exact h1.congr_deriv (by dsimp [α_s]; module)
    rw [hdw.deriv]
    have hv_norm : ‖v_s‖ ≤ M := by
      rw [hvs_def, ← hdz.deriv]; exact norm_deriv_le_of_lipschitzOnWith_Icc hlip_z hs_oo
    have hv_cone : 0 < v_s.2 ∧ ‖v_s.1‖ < 2 * v_s.2 := by
      have hc := C.outer_cone (γ s) hy_dom _ hfc_γ
      dsimp only at hc
      rwa [← hvs_def] at hc
    have hzs_2r₁ : z s ∈ Metric.closedBall (0, 0) (2 * r₁) :=
      Metric.mem_closedBall.mpr
        ((Metric.mem_ball.mp (hmaps_dom s hs_cc).2).le.trans (by linarith))
    have hws_2r₁ : w_ε s ∈ Metric.closedBall (0, 0) (2 * r₁) := hw_in_2r₁ s hs_cc
    have hGF_z_vv : G_F (z s) v_s v_s ≤ 0 := by
      have hψ_z : ψ_E (z s) = extChartAt I p₀ (γ s) := by
        dsimp only [ψ_E, z, Function.comp_apply]
        rw [C.coord_eq (γ s), C.A.symm_apply_apply, add_sub_cancel]
      rw [hGF_apply, hψ_z, g.chartMetric_extChartAt_apply hy_src]
      have hsymm_v : e.symm (γ s) (C.A.symm v_s) = curveVelocity I γ s := by
        rw [hvs_def]; exact hmf_coord (γ s) hy_dom _
      rw [hsymm_v]
      exact ((isFutureCausalVector_iff τ (γ s) _).mp hfc_γ).1
    have hψ_s_nn : 0 ≤ ψ_tilt s := mul_nonneg hε_pos.le
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le (sub_nonneg.mpr hs_cc.2))))
    have hwz_norm : ‖w_ε s - z s‖ = ψ_tilt s := by
      rw [show w_ε s - z s = -(ψ_tilt s • e₀) by simp [w_ε], norm_neg, norm_smul, he₀_norm,
        mul_one, Real.norm_of_nonneg hψ_s_nn]
    have hGF_w_vv : G_F (w_ε s) v_s v_s ≤
        L_G * (M : ℝ) * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ := by
      have hdiff_op : ‖G_F (w_ε s) - G_F (z s)‖ ≤ L_G * ψ_tilt s := by
        rw [← hwz_norm]; exact hGF_dist (hball_2r₁ hws_2r₁).2.1 (hball_2r₁ hzs_2r₁).2.1
      have h1 := ((G_F (w_ε s) - G_F (z s)) v_s).le_opNorm v_s
      have h2 := (G_F (w_ε s) - G_F (z s)).le_opNorm v_s
      have herr : G_F (w_ε s) v_s v_s - G_F (z s) v_s v_s ≤
          (L_G * ψ_tilt s) * ((M : ℝ) * ‖v_s‖) := by
        calc G_F (w_ε s) v_s v_s - G_F (z s) v_s v_s
            ≤ ‖(G_F (w_ε s) - G_F (z s)) v_s v_s‖ := Real.le_norm_self _
          _ ≤ ‖(G_F (w_ε s) - G_F (z s)) v_s‖ * ‖v_s‖ := h1
          _ ≤ (‖G_F (w_ε s) - G_F (z s)‖ * ‖v_s‖) * ‖v_s‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ ≤ (L_G * ψ_tilt s) * ((M : ℝ) * ‖v_s‖) := by
              have hvv : ‖v_s‖ * ‖v_s‖ ≤ (M : ℝ) * ‖v_s‖ :=
                mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
              calc (‖G_F (w_ε s) - G_F (z s)‖ * ‖v_s‖) * ‖v_s‖
                  = ‖G_F (w_ε s) - G_F (z s)‖ * (‖v_s‖ * ‖v_s‖) := by ring
                _ ≤ (L_G * ψ_tilt s) * ((M : ℝ) * ‖v_s‖) :=
                    mul_le_mul hdiff_op hvv (by positivity) (mul_nonneg hLG_nn hψ_s_nn)
      have hψ_le_exp : ψ_tilt s ≤ ε * Real.exp (K * (t_lim - s)) := by dsimp [ψ_tilt]; linarith
      have h3 : (L_G * ψ_tilt s) * ((M : ℝ) * ‖v_s‖) ≤
          L_G * (M : ℝ) * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ := by
        calc (L_G * ψ_tilt s) * ((M : ℝ) * ‖v_s‖)
            = (L_G * (M : ℝ) * ‖v_s‖) * ψ_tilt s := by ring
          _ ≤ (L_G * (M : ℝ) * ‖v_s‖) * (ε * Real.exp (K * (t_lim - s))) :=
              mul_le_mul_of_nonneg_left hψ_le_exp (by positivity)
          _ = L_G * (M : ℝ) * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ := by ring
      linarith
    have hpair_ev := he₀_pair_le (w_ε s) hws_2r₁ v_s hv_cone.1 hv_cone.2
    have he₀_ee := he₀_sq_le (w_ε s) hws_2r₁
    have hsym_ev : G_F (w_ε s) v_s e₀ = G_F (w_ε s) e₀ v_s :=
      hGF_symm (w_ε s) (hball_2r₁ hws_2r₁).1 v_s e₀
    refine ⟨?_, ?_⟩
    · have hexp_bilin : G_F (w_ε s) (v_s + α_s • e₀) (v_s + α_s • e₀) =
          G_F (w_ε s) v_s v_s + 2 * α_s * G_F (w_ε s) e₀ v_s +
            α_s ^ 2 * G_F (w_ε s) e₀ e₀ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym_ev]; ring
      rw [hexp_bilin]
      have hcross : G_F (w_ε s) v_s v_s + 2 * α_s * G_F (w_ε s) e₀ v_s ≤ 0 := by
        have h2p : 2 * α_s * G_F (w_ε s) e₀ v_s ≤
            -(1 / 2) * K * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ := by
          calc 2 * α_s * G_F (w_ε s) e₀ v_s
              ≤ 2 * α_s * (-(1 / 4) * ‖v_s‖) :=
                mul_le_mul_of_nonneg_left hpair_ev (by positivity)
            _ = -(1 / 2) * K * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ := by dsimp [α_s]; ring
        have hdiff_K : L_G * (M : ℝ) - (1 / 2) * K ≤ 0 := by dsimp [K]; linarith
        have hsum_le : L_G * (M : ℝ) * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ +
            (-(1 / 2) * K * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖) ≤ 0 := by
          calc L_G * (M : ℝ) * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖ +
                (-(1 / 2) * K * ε * Real.exp (K * (t_lim - s)) * ‖v_s‖)
              = (L_G * (M : ℝ) - (1 / 2) * K) *
                  (ε * Real.exp (K * (t_lim - s)) * ‖v_s‖) := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdiff_K (by positivity)
        linarith
      have hdiag : α_s ^ 2 * G_F (w_ε s) e₀ e₀ ≤ -c₀ := by
        have hsq_ge : (ε * K) ^ 2 ≤ α_s ^ 2 :=
          pow_le_pow_left₀ (by positivity) hα_ge 2
        calc α_s ^ 2 * G_F (w_ε s) e₀ e₀
            ≤ α_s ^ 2 * (-1 / 2) := mul_le_mul_of_nonneg_left he₀_ee (sq_nonneg α_s)
          _ ≤ (ε * K) ^ 2 * (-1 / 2) := by linarith
          _ = -c₀ := by dsimp [c₀]; ring
      linarith
    · simp only [map_add, map_smul, smul_eq_mul]
      have h1 : G_F (w_ε s) e₀ v_s ≤ 0 :=
        hpair_ev.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _))
      have h2 : α_s * G_F (w_ε s) e₀ e₀ ≤ -c₁ := by
        calc α_s * G_F (w_ε s) e₀ e₀
            ≤ α_s * (-1 / 2) := mul_le_mul_of_nonneg_left he₀_ee hα_pos.le
          _ ≤ (ε * K) * (-1 / 2) := by linarith
          _ = -c₁ := by dsimp [c₁]; ring
      linarith
  exact polygonal_chronoLt_of_ae_hyperboloid hg C (by norm_num) hLG_nn ht₁_lt hc₀_pos hc₁_pos
    (fun w hw ↦ (hball_2r₁ hw).1)
    (fun hw₁ hw₂ ↦ hGF_dist (hball_2r₁ hw₁).2.1 (hball_2r₁ hw₂).2.1)
    hGF_pull hlip_w hw_in_2r₁ hw_start_ch hw_end hae_w

/-- **Locally Lipschitz future push-up**: `p ≪ x` and `LipCausalLe τ x y` imply `p ≪ y`. -/
theorem ChronoLt.trans_lipCausalLe [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {p x y : X} (hpx : ChronoLt τ p x) (hxy : LipCausalLe τ x y) :
    ChronoLt τ p y := by
  rcases (lipCausalLe_iff τ x y).mp hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact hpx
  have hab : a < b := hγ.lt
  let T_set : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, ChronoLt τ p (γ s)}
  have ha_mem : a ∈ T_set := ⟨left_mem_Icc.mpr hab.le, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; exact hpx⟩
  have hbdd : BddAbove T_set := ⟨b, fun _ ht ↦ ht.1.2⟩
  set t_lim : ℝ := sSup T_set
  have ha_le : a ≤ t_lim := le_csSup hbdd ha_mem
  have ht_le : t_lim ≤ b := csSup_le ⟨a, ha_mem⟩ fun _ ht ↦ ht.1.2
  have hprev : ∀ t₁ ∈ Ico a t_lim, ChronoLt τ p (γ t₁) := fun t₁ ht₁ ↦ by
    obtain ⟨t₂, ht₂_mem, ht₁_lt⟩ := exists_lt_of_lt_csSup ⟨a, ha_mem⟩ ht₁.2
    exact ht₂_mem.2 t₁ ⟨ht₁.1, ht₁_lt.le⟩
  have hch_star : ChronoLt τ p (γ t_lim) := by
    rcases ha_le.eq_or_lt with hEq | ha_lt
    · rw [← hEq]; exact hpx
    · exact chronoLt_at_limit_of_isLipFutureCausalCurveOn hg hγ ha_lt ht_le hprev
  have hstar_mem : t_lim ∈ T_set := ⟨⟨ha_le, ht_le⟩, fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hslt
    · exact hch_star
    · exact hprev s ⟨hs.1, hslt⟩⟩
  suffices hEq_b : t_lim = b by rwa [← hEq_b]
  by_contra hne_b
  have ht_lt_b : t_lim < b := lt_of_le_of_ne ht_le hne_b
  have hopen_Iplus : IsOpen {z : X | ChronoLt τ p z} := isOpen_chronoFuture hg τ p
  have hcont_star : ContinuousWithinAt γ (Icc a b) t_lim := hγ.continuousOn t_lim ⟨ha_le, ht_le⟩
  have hev := hcont_star.preimage_mem_nhdsWithin (hopen_Iplus.mem_nhds hch_star)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set t' : ℝ := min b (t_lim + δ / 2)
  have ht'_gt : t_lim < t' := lt_min ht_lt_b (by linarith)
  have ht'_mem : t' ∈ T_set := by
    refine ⟨⟨ha_le.trans ht'_gt.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
    rcases le_or_gt s t_lim with hle | hgt
    · exact hstar_mem.2 s ⟨hs.1, hle⟩
    · refine hδ_sub ⟨?_, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      have h1 : s ≤ t_lim + δ / 2 := hs.2.trans (min_le_right _ _)
      linarith
  exact (le_csSup hbdd ht'_mem).not_gt ht'_gt

/-- **Locally Lipschitz past push-up**: `LipCausalLe τ x y` and `y ≪ q` imply `x ≪ q`. -/
theorem LipCausalLe.trans_chronoLt [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x y q : X} (hxy : LipCausalLe τ x y) (hyq : ChronoLt τ y q) :
    ChronoLt τ x q := by
  rw [← chronoLt_reverse_iff] at hyq ⊢
  rw [← lipCausalLe_reverse_iff] at hxy
  exact hyq.trans_lipCausalLe hg hxy

/-- Piecewise-smooth future push-up: `p ≪ x` and `CausalLe τ x y` imply `p ≪ y`. -/
theorem ChronoLt.trans_causalLe [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {p x y : X} (hpx : ChronoLt τ p x) (hxy : CausalLe τ x y) :
    ChronoLt τ p y :=
  hpx.trans_lipCausalLe hg hxy.lipCausalLe

/-- Piecewise-smooth past push-up: `CausalLe τ x y` and `y ≪ q` imply `x ≪ q`. -/
theorem CausalLe.trans_chronoLt [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x y q : X} (hxy : CausalLe τ x y) (hyq : ChronoLt τ y q) :
    ChronoLt τ x q :=
  LipCausalLe.trans_chronoLt hg hxy.lipCausalLe hyq

end PushUp

/-! ### 2. Bernal--Sánchez Causal Simplicity, Strong Causality, and Lipschitz Equivalence -/

section BernalSanchez

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private theorem isClosed_causalFuture_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ u v)) (p : X) :
    IsClosed {y : X | CausalLe τ p y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨q_seq, hq, -, -⟩ := exists_chronoLt_future_seq hg τ y
  let U : Set X := {z : X | ChronoLt τ z (q_seq 0)} \ causalSegment τ p (q_seq 0)
  have hU_open : IsOpen U :=
    (isOpen_chronoPast hg τ (q_seq 0)).sdiff (hcomp p (q_seq 0)).isClosed
  have hy_U : y ∈ U := ⟨hq 0, fun hmem ↦ hy ((mem_causalSegment_iff _ _ _ _).mp hmem).1⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hy_U) fun z hz hle ↦ hz.2 ?_
  exact (mem_causalSegment_iff _ _ _ _).mpr ⟨hle, hz.1.causalLe⟩

private theorem isClosed_causalPast_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ u v)) (q : X) :
    IsClosed {x : X | CausalLe τ x q} := by
  have hcomp_rev : ∀ u v : X, IsCompact (causalSegment (reverseTimeOrientation τ) u v) := by
    intro u v; rw [causalSegment_reverse]; exact hcomp v u
  simpa only [causalLe_reverse_iff] using
    isClosed_causalFuture_of_compact_segments hg hcomp_rev q

private theorem isClosed_lipCausalFuture_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (lipCausalSegment τ u v)) (p : X) :
    IsClosed {y : X | LipCausalLe τ p y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨q_seq, hq, -, -⟩ := exists_chronoLt_future_seq hg τ y
  let U : Set X := {z : X | ChronoLt τ z (q_seq 0)} \ lipCausalSegment τ p (q_seq 0)
  have hU_open : IsOpen U :=
    (isOpen_chronoPast hg τ (q_seq 0)).sdiff (hcomp p (q_seq 0)).isClosed
  have hy_U : y ∈ U := ⟨hq 0, fun hmem ↦ hy ((mem_lipCausalSegment_iff _ _ _ _).mp hmem).1⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hy_U) fun z hz hle ↦ hz.2 ?_
  exact (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨hle, hz.1.lipCausalLe⟩

private theorem isClosed_lipCausalPast_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (lipCausalSegment τ u v)) (q : X) :
    IsClosed {x : X | LipCausalLe τ x q} := by
  have hcomp_rev : ∀ u v : X, IsCompact (lipCausalSegment (reverseTimeOrientation τ) u v) := by
    intro u v; rw [lipCausalSegment_reverse]; exact hcomp v u
  simpa only [lipCausalLe_reverse_iff] using
    isClosed_lipCausalFuture_of_compact_segments hg hcomp_rev q

/-- **Causal simplicity from compact causal segments (Bernal--Sánchez Lemma 3.1).**
Whenever every Lipschitz causal segment `lipCausalSegment τ u v` is compact, the Lipschitz causal
relation `{(x, y) | LipCausalLe τ x y}` is closed in `X × X`. -/
theorem isClosed_lipCausalLe_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (lipCausalSegment τ u v)) :
    IsClosed {z : X × X | LipCausalLe τ z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hnot
  change ¬ LipCausalLe τ x y at hnot
  obtain ⟨p_seq, hp_ch, -, hp_tend⟩ := exists_chronoLt_past_seq hg τ x
  have hex_m : ∃ m, ¬ LipCausalLe τ (p_seq m) y := by
    by_contra hall
    push Not at hall
    exact hnot ((isClosed_lipCausalPast_of_compact_segments hg hcomp y).mem_of_tendsto hp_tend
      (Eventually.of_forall hall))
  obtain ⟨m, hm_not⟩ := hex_m
  let U₁ : Set X := {x' : X | ChronoLt τ (p_seq m) x'}
  let U₂ : Set X := {y' : X | LipCausalLe τ (p_seq m) y'}ᶜ
  have hopen : IsOpen (U₁ ×ˢ U₂) :=
    (isOpen_chronoFuture hg τ (p_seq m)).prod
      (isClosed_lipCausalFuture_of_compact_segments hg hcomp (p_seq m)).isOpen_compl
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨hp_ch m, hm_not⟩) ?_
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hle
  exact hy' (hx'.trans_lipCausalLe hg hle).lipCausalLe

private theorem lipCausalLe_iff_causalLe_of_compact_segments [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ u v)) (x y : X) :
    LipCausalLe τ x y ↔ CausalLe τ x y := by
  refine ⟨fun hxy ↦ ?_, CausalLe.lipCausalLe⟩
  obtain ⟨p_seq, hp_ch, -, hp_tend⟩ := exists_chronoLt_past_seq hg τ x
  exact (isClosed_causalPast_of_compact_segments hg hcomp y).mem_of_tendsto hp_tend
    (Eventually.of_forall fun m ↦ (hp_ch m |>.trans_lipCausalLe hg hxy).causalLe)

/-- **Upgrade from piecewise-smooth to locally Lipschitz global hyperbolicity.** -/
theorem isLipGloballyHyperbolic_of_isGloballyHyperbolic [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) :
    IsLipGloballyHyperbolic n g τ := by
  obtain ⟨hg, hcaus, hcomp⟩ := (isGloballyHyperbolic_iff n g τ).mp hgh
  have heq := lipCausalLe_iff_causalLe_of_compact_segments hg hcomp
  have hseg : ∀ u v : X, lipCausalSegment τ u v = causalSegment τ u v := fun u v ↦ by
    ext z; simp only [mem_lipCausalSegment_iff, mem_causalSegment_iff, heq]
  refine (isLipGloballyHyperbolic_iff n g τ).mpr
    ⟨hg, (isLipCausalSpacetime_iff τ).mpr fun x y hxy hyx ↦
      (isCausalSpacetime_iff τ).mp hcaus x y ((heq x y).mp hxy) ((heq y x).mp hyx), fun u v ↦ ?_⟩
  rw [hseg]; exact hcomp u v

/-- **Strong causality / small causal diamonds (Bernal--Sánchez Theorem 3.2).**
In a Lipschitz globally hyperbolic spacetime, every neighborhood `W` of `p : X` contains a causal
diamond `lipCausalSegment τ p_minus p_plus ⊆ W` with `p_minus ≪ p ≪ p_plus`. -/
theorem exists_small_lipCausalSegment [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) (p : X) {W : Set X} (hW : W ∈ 𝓝 p) :
    ∃ p_minus p_plus : X, ChronoLt τ p_minus p ∧ ChronoLt τ p p_plus ∧
      lipCausalSegment τ p_minus p_plus ⊆ W := by
  obtain ⟨hg, hcaus, hcomp⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  obtain ⟨p_past, hp_past, hp_past0, hp_past_tend⟩ := exists_chronoLt_past_seq hg τ p
  obtain ⟨p_fut, hp_fut, hp_fut0, hp_fut_tend⟩ := exists_chronoLt_future_seq hg τ p
  by_contra hnone
  push Not at hnone
  have hex : ∀ m : ℕ, ∃ z ∈ lipCausalSegment τ (p_past (m + 1)) (p_fut (m + 1)),
      z ∉ interior W := fun m ↦
    Set.not_subset.mp fun hsub ↦
      hnone (p_past (m + 1)) (p_fut (m + 1)) (hp_past (m + 1)) (hp_fut (m + 1))
        (hsub.trans interior_subset)
  choose z hz_seg hz_not using hex
  let K₀ : Set X := lipCausalSegment τ (p_past 0) (p_fut 0) \ interior W
  have hK₀_comp : IsCompact K₀ := (hcomp (p_past 0) (p_fut 0)).diff isOpen_interior
  have hz_K₀ : ∀ m, z m ∈ K₀ := fun m ↦ by
    have hs := (mem_lipCausalSegment_iff _ _ _ _).mp (hz_seg m)
    exact ⟨(mem_lipCausalSegment_iff _ _ _ _).mpr
      ⟨(hp_past0 m).lipCausalLe.trans hs.1, hs.2.trans (hp_fut0 m).lipCausalLe⟩, hz_not m⟩
  have hfreq_K₀ : ∃ᶠ x in map z atTop, x ∈ K₀ :=
    frequently_map.mpr (Eventually.of_forall hz_K₀).frequently
  obtain ⟨z_star, hz_star_K₀, hcl⟩ := hK₀_comp.exists_clusterPt_of_frequently hfreq_K₀
  have hcl_freq : ∀ {U : Set X}, U ∈ 𝓝 z_star → ∃ᶠ m in atTop, z m ∈ U := fun {U} hU ↦
    frequently_map.mp (hcl.frequently hU)
  have hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2} :=
    isClosed_lipCausalLe_of_compact_segments hg hcomp
  have hp_le_z : LipCausalLe τ p z_star := by
    by_contra hnot
    obtain ⟨U₁, U₂, hU₁, hU₂, hpU₁, hzU₂, hdisj⟩ :=
      isOpen_prod_iff.mp hclosed_rel.isOpen_compl p z_star hnot
    have hev₁ : ∀ᶠ m in atTop, p_past (m + 1) ∈ U₁ :=
      (hp_past_tend.comp (tendsto_add_atTop_nat 1)).eventually (hU₁.mem_nhds hpU₁)
    obtain ⟨m, hm₂, hm₁⟩ := ((hcl_freq (hU₂.mem_nhds hzU₂)).and_eventually hev₁).exists
    have hmem_c : (p_past (m + 1), z m) ∈ {q : X × X | LipCausalLe τ q.1 q.2}ᶜ :=
      hdisj ⟨hm₁, hm₂⟩
    exact hmem_c ((mem_lipCausalSegment_iff _ _ _ _).mp (hz_seg m)).1
  have hz_le_p : LipCausalLe τ z_star p := by
    by_contra hnot
    obtain ⟨U₁, U₂, hU₁, hU₂, hzU₁, hpU₂, hdisj⟩ :=
      isOpen_prod_iff.mp hclosed_rel.isOpen_compl z_star p hnot
    have hev₂ : ∀ᶠ m in atTop, p_fut (m + 1) ∈ U₂ :=
      (hp_fut_tend.comp (tendsto_add_atTop_nat 1)).eventually (hU₂.mem_nhds hpU₂)
    obtain ⟨m, hm₁, hm₂⟩ := ((hcl_freq (hU₁.mem_nhds hzU₁)).and_eventually hev₂).exists
    have hmem_c : (z m, p_fut (m + 1)) ∈ {q : X × X | LipCausalLe τ q.1 q.2}ᶜ :=
      hdisj ⟨hm₁, hm₂⟩
    exact hmem_c ((mem_lipCausalSegment_iff _ _ _ _).mp (hz_seg m)).2
  have heq_pz : p = z_star := (isLipCausalSpacetime_iff τ).mp hcaus p z_star hp_le_z hz_le_p
  exact hz_star_K₀.2 (heq_pz ▸ mem_interior_iff_mem_nhds.mpr hW)

/-- **Compactness of causal hulls `J(K₁, K₂)`.**
In a Lipschitz globally hyperbolic spacetime, for any compact sets `K₁, K₂ : Set X`,
`⋃ x ∈ K₁, ⋃ y ∈ K₂, lipCausalSegment τ x y` is compact. -/
theorem isCompact_iUnion₂_lipCausalSegment [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    IsCompact (⋃ x ∈ K₁, ⋃ y ∈ K₂, lipCausalSegment τ x y) := by
  obtain ⟨hg, -, hcomp⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  let p_minus : X → X := fun x ↦ (exists_chronoLt_past_seq hg τ x).choose 0
  have hp_minus : ∀ x, ChronoLt τ (p_minus x) x := fun x ↦
    (exists_chronoLt_past_seq hg τ x).choose_spec.1 0
  let q_plus : X → X := fun y ↦ (exists_chronoLt_future_seq hg τ y).choose 0
  have hq_plus : ∀ y, ChronoLt τ y (q_plus y) := fun y ↦
    (exists_chronoLt_future_seq hg τ y).choose_spec.1 0
  obtain ⟨F₁, hcov₁⟩ := hK₁.elim_finite_subcover
    (fun x ↦ {z : X | ChronoLt τ (p_minus x) z})
    (fun x ↦ isOpen_chronoFuture hg τ (p_minus x))
    fun x _ ↦ mem_iUnion.mpr ⟨x, hp_minus x⟩
  obtain ⟨F₂, hcov₂⟩ := hK₂.elim_finite_subcover
    (fun y ↦ {z : X | ChronoLt τ z (q_plus y)})
    (fun y ↦ isOpen_chronoPast hg τ (q_plus y))
    fun y _ ↦ mem_iUnion.mpr ⟨y, hq_plus y⟩
  let H : Set X := ⋃ x ∈ F₁, ⋃ y ∈ F₂, lipCausalSegment τ (p_minus x) (q_plus y)
  have hH_comp : IsCompact H :=
    F₁.finite_toSet.isCompact_biUnion fun x _ ↦
      F₂.finite_toSet.isCompact_biUnion fun y _ ↦ hcomp (p_minus x) (q_plus y)
  let J₁₂ : Set X := ⋃ x ∈ K₁, ⋃ y ∈ K₂, lipCausalSegment τ x y
  have hsub : J₁₂ ⊆ H := by
    intro z hz
    simp only [J₁₂, mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, y, hy, hz_seg⟩ := hz
    have hx' := hcov₁ hx
    have hy' := hcov₂ hy
    simp only [mem_iUnion, exists_prop] at hx' hy'
    obtain ⟨x₀, hx₀, hch₁⟩ := hx'
    obtain ⟨y₀, hy₀, hch₂⟩ := hy'
    have hs := (mem_lipCausalSegment_iff _ _ _ _).mp hz_seg
    exact mem_iUnion₂.mpr ⟨x₀, hx₀, mem_iUnion₂.mpr ⟨y₀, hy₀,
      (mem_lipCausalSegment_iff _ _ _ _).mpr
        ⟨hch₁.lipCausalLe.trans hs.1, hs.2.trans hch₂.lipCausalLe⟩⟩⟩
  have hclosed_rel : IsClosed {q : X × X | LipCausalLe τ q.1 q.2} :=
    isClosed_lipCausalLe_of_compact_segments hg hcomp
  have hJ_closed : IsClosed J₁₂ := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    let N_open : Set (X × (X × X)) :=
      {q | ¬ (LipCausalLe τ q.2.1 q.1 ∧ LipCausalLe τ q.1 q.2.2)}
    have hN_open : IsOpen N_open := by
      have hc1 : IsClosed {q : X × (X × X) | LipCausalLe τ q.2.1 q.1} :=
        hclosed_rel.preimage ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
      have hc2 : IsClosed {q : X × (X × X) | LipCausalLe τ q.1 q.2.2} :=
        hclosed_rel.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (hc1.inter hc2).isOpen_compl
    have htube : ({z} : Set X) ×ˢ (K₁ ×ˢ K₂) ⊆ N_open := by
      rintro ⟨z', x, y⟩ ⟨hz', hx, hy⟩ ⟨h1, h2⟩
      rw [mem_singleton_iff.mp hz'] at h1 h2
      exact hz (mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨y, hy,
        (mem_lipCausalSegment_iff _ _ _ _).mpr ⟨h1, h2⟩⟩⟩)
    obtain ⟨U, V, hU_open, _, hzU, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton (hK₁.prod hK₂) hN_open htube
    refine Filter.mem_of_superset (hU_open.mem_nhds ( hzU (mem_singleton z) )) fun w hw hwJ ↦ ?_
    simp only [J₁₂, mem_iUnion, exists_prop] at hwJ
    obtain ⟨x, hx, y, hy, hw_seg⟩ := hwJ
    have hs := (mem_lipCausalSegment_iff _ _ _ _).mp hw_seg
    have hmem_N : (w, (x, y)) ∈ N_open := hUV ⟨hw, hKV ⟨hx, hy⟩⟩
    exact hmem_N ⟨hs.1, hs.2⟩
  exact hH_comp.of_isClosed_subset hJ_closed hsub

/-- **Non-imprisonment of inextendible locally Lipschitz causal curves.**
In a Lipschitz globally hyperbolic spacetime, every inextendible locally Lipschitz future-pointing
causal curve eventually leaves every compact set `K` as `t → +∞` and as `t → -∞`. -/
theorem eventually_notMem_compact_of_isInextendibleLipFutureCausalCurve
    [I.Boundaryless] [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ) {γ : ℝ → X}
    (hγ : IsInextendibleLipFutureCausalCurve τ γ) {K : Set X} (hK : IsCompact K) :
    (∀ᶠ t in atTop, γ t ∉ K) ∧ (∀ᶠ t in atBot, γ t ∉ K) := by
  obtain ⟨hg, -, -⟩ := (isLipGloballyHyperbolic_iff n g τ).mp hgh
  obtain ⟨hγ_on, hnot_top, hnot_bot⟩ := (isInextendibleLipFutureCausalCurve_iff τ γ).mp hγ
  have hle_of_le : ∀ {s t : ℝ}, s ≤ t → LipCausalLe τ (γ s) (γ t) := fun {s t} hst ↦
    hst.eq_or_lt.elim (fun h ↦ h ▸ .refl τ _) fun h ↦
      (lipCausalLe_iff τ _ _).mpr (Or.inr ⟨γ, s, t, hγ_on s t h, rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · by_contra hnot_ev
    have hfreq : ∃ᶠ t in atTop, γ t ∈ K := by
      simpa only [Filter.not_eventually, not_not] using hnot_ev
    obtain ⟨p, -, hcl⟩ := hK.exists_clusterPt_of_frequently (frequently_map.mpr hfreq)
    refine hnot_top ⟨p, tendsto_nhds.mpr fun W hW_open hpW ↦ ?_⟩
    obtain ⟨p_m, p_p, hpm, hpp, hseg_W⟩ :=
      exists_small_lipCausalSegment hgh p (hW_open.mem_nhds hpW)
    let U : Set X := {z : X | ChronoLt τ p_m z} ∩ {z : X | ChronoLt τ z p_p}
    have hU_nhds : U ∈ 𝓝 p :=
      ((isOpen_chronoFuture hg τ p_m).inter (isOpen_chronoPast hg τ p_p)).mem_nhds ⟨hpm, hpp⟩
    have hfreq_U : ∃ᶠ t in atTop, γ t ∈ U := frequently_map.mp (hcl.frequently hU_nhds)
    obtain ⟨t₁, ht₁_U⟩ := hfreq_U.exists
    filter_upwards [eventually_ge_atTop t₁] with t ht
    obtain ⟨t₂, ht₂_ge, ht₂_U⟩ := Filter.frequently_atTop.mp hfreq_U t
    exact hseg_W ((mem_lipCausalSegment_iff _ _ _ _).mpr
      ⟨ht₁_U.1.lipCausalLe.trans (hle_of_le ht),
        (hle_of_le ht₂_ge).trans ht₂_U.2.lipCausalLe⟩)
  · by_contra hnot_ev
    have hfreq : ∃ᶠ t in atBot, γ t ∈ K := by
      simpa only [Filter.not_eventually, not_not] using hnot_ev
    obtain ⟨q, -, hcl⟩ := hK.exists_clusterPt_of_frequently (frequently_map.mpr hfreq)
    refine hnot_bot ⟨q, tendsto_nhds.mpr fun W hW_open hqW ↦ ?_⟩
    obtain ⟨q_m, q_p, hqm, hqp, hseg_W⟩ :=
      exists_small_lipCausalSegment hgh q (hW_open.mem_nhds hqW)
    let U : Set X := {z : X | ChronoLt τ q_m z} ∩ {z : X | ChronoLt τ z q_p}
    have hU_nhds : U ∈ 𝓝 q :=
      ((isOpen_chronoFuture hg τ q_m).inter (isOpen_chronoPast hg τ q_p)).mem_nhds ⟨hqm, hqp⟩
    have hfreq_U : ∃ᶠ t in atBot, γ t ∈ U := frequently_map.mp (hcl.frequently hU_nhds)
    obtain ⟨t₁, ht₁_U⟩ := hfreq_U.exists
    filter_upwards [eventually_le_atBot t₁] with t ht
    obtain ⟨t₂, ht₂_le, ht₂_U⟩ := Filter.frequently_atBot.mp hfreq_U t
    exact hseg_W ((mem_lipCausalSegment_iff _ _ _ _).mpr
      ⟨ht₂_U.1.lipCausalLe.trans (hle_of_le ht₂_le),
        (hle_of_le ht).trans ht₁_U.2.lipCausalLe⟩)

end BernalSanchez

/-! ### 3. Non-Vacuity Witness on Minkowski Space -/

/-- **Non-vacuity witness**: `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)` is
Lipschitz globally hyperbolic. -/
theorem minkowski2_isLipGloballyHyperbolic :
    IsLipGloballyHyperbolic 1
      (minkowskiMetric2 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      minkowskiTimeOrientation2 := by
  have hlor : IsLorentzianMetric 1 minkowskiMetric2 := isLorentzianMetric_minkowskiMetric2
  have hcaus : IsCausalSpacetime minkowskiTimeOrientation2 :=
    (isLipCausalSpacetime_of_isTimeFunction
      (IsTemporalFunction.isTimeFunction hlor
        ((isSmoothCauchyTemporalFunction_iff _ _).mp
          minkowski_snd_isSmoothCauchyTemporalFunction).1)).isCausalSpacetime
  refine isLipGloballyHyperbolic_of_isGloballyHyperbolic
    ((isGloballyHyperbolic_iff 1 minkowskiMetric2 minkowskiTimeOrientation2).mpr ⟨hlor, hcaus, ?_⟩)
  intro p q
  have hcone_of_le : ∀ {x y : ℝ × ℝ}, CausalLe minkowskiTimeOrientation2 x y →
      |y.1 - x.1| ≤ y.2 - x.2 := by
    intro x y hxy
    rcases (causalLe_iff _ x y).mp hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
    · simp
    · refine hγ.induction_on (P := fun u v ↦ |(γ v).1 - (γ u).1| ≤ (γ v).2 - (γ u).2) ?_
        fun u v w _ _ ih₁ ih₂ ↦ (abs_sub_le (γ w).1 (γ v).1 (γ u).1).trans (by linarith)
      intro u v huv hsm hvel
      have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
      have hd1 : ∀ s ∈ Ioo u v, HasDerivAt (fun r ↦ (γ r).1)
          (derivWithin γ (Icc u v) s).1 s := fun s hs ↦ by
        have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        have hdf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      have hd2 : ∀ s ∈ Ioo u v, HasDerivAt (fun r ↦ (γ r).2)
          (derivWithin γ (Icc u v) s).2 s := fun s hs ↦ by
        have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        have hdf := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
        rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      have hvel_cone : ∀ s ∈ Ioo u v,
          |(derivWithin γ (Icc u v) s).1| ≤ (derivWithin γ (Icc u v) s).2 := fun s hs ↦ by
        obtain ⟨h1, h2⟩ := (isFutureCausalVector_iff _ _ _).mp (hvel s (Ioo_subset_Icc_self hs))
        rw [minkowskiMetric2_apply, curveVelocityWithin_eq_derivWithin] at h1
        rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
          curveVelocityWithin_eq_derivWithin] at h2
        dsimp only at h2
        exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; nlinarith) (by linarith)).2
      have hmono_plus : MonotoneOn (fun r ↦ (γ r).2 - (γ r).1) (Icc u v) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
          (hcd.snd.sub hcd.fst).continuousOn ?_ ?_
        · intro s hs; rw [interior_Icc] at hs
          have hd_sub : HasDerivAt (fun r ↦ (γ r).2 - (γ r).1)
              ((derivWithin γ (Icc u v) s).2 - (derivWithin γ (Icc u v) s).1) s :=
            (hd2 s hs).sub (hd1 s hs)
          exact hd_sub.differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hd_sub : HasDerivAt (fun r ↦ (γ r).2 - (γ r).1)
              ((derivWithin γ (Icc u v) s).2 - (derivWithin γ (Icc u v) s).1) s :=
            (hd2 s hs).sub (hd1 s hs)
          rw [hd_sub.deriv]
          linarith [(abs_le.mp (hvel_cone s hs)).2]
      have hmono_minus : MonotoneOn (fun r ↦ (γ r).2 + (γ r).1) (Icc u v) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
          (hcd.snd.add hcd.fst).continuousOn ?_ ?_
        · intro s hs; rw [interior_Icc] at hs
          have hd_add : HasDerivAt (fun r ↦ (γ r).2 + (γ r).1)
              ((derivWithin γ (Icc u v) s).2 + (derivWithin γ (Icc u v) s).1) s :=
            (hd2 s hs).add (hd1 s hs)
          exact hd_add.differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hd_add : HasDerivAt (fun r ↦ (γ r).2 + (γ r).1)
              ((derivWithin γ (Icc u v) s).2 + (derivWithin γ (Icc u v) s).1) s :=
            (hd2 s hs).add (hd1 s hs)
          rw [hd_add.deriv]
          linarith [(abs_le.mp (hvel_cone s hs)).1]
      have hm1 := hmono_plus (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
      have hm2 := hmono_minus (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
      dsimp only at hm1 hm2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hle_of_cone : ∀ {x y : ℝ × ℝ}, |y.1 - x.1| ≤ y.2 - x.2 →
      CausalLe minkowskiTimeOrientation2 x y := by
    intro x y hcone
    have ht_nn : 0 ≤ y.2 - x.2 := (abs_nonneg _).trans hcone
    rcases ht_nn.eq_or_lt with hEq | ht_pos
    · have hx_eq : y.1 = x.1 := by
        have h0 : |y.1 - x.1| ≤ 0 := by linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      have hy_eq : y = x := Prod.ext hx_eq (by linarith)
      rw [hy_eq]; exact .refl _ _
    · refine (causalLe_iff _ x y).mpr (Or.inr ⟨fun s ↦ x + s • (y - x), 0, 1,
        .of_contMDiffOn zero_lt_one
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
          fun s hs ↦ ?_, by simp, by simp⟩)
      have hd : HasDerivWithinAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) (Icc 0 1) s := by
        simpa only [one_smul, id_eq] using
          (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin,
        hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      have hsq : (y.1 - x.1) ^ 2 ≤ (y.2 - x.2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg (y.1 - x.1)) hcone 2
        rwa [sq_abs] at h1
      exact ⟨by dsimp only [Prod.fst_sub, Prod.snd_sub]; nlinarith,
        by dsimp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩
  have hseg_eq : causalSegment minkowskiTimeOrientation2 p q =
      {z : ℝ × ℝ | |z.1 - p.1| ≤ z.2 - p.2 ∧ |q.1 - z.1| ≤ q.2 - z.2} := by
    ext z
    rw [mem_causalSegment_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hcone_of_le h1, hcone_of_le h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hle_of_cone h1, hle_of_cone h2⟩⟩
  rw [hseg_eq]
  let R : ℝ := |q.2 - p.2|
  let box : Set (ℝ × ℝ) := Icc (p.1 - R) (p.1 + R) ×ˢ Icc p.2 q.2
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed {z : ℝ × ℝ | |z.1 - p.1| ≤ z.2 - p.2 ∧ |q.1 - z.1| ≤ q.2 - z.2} :=
    (isClosed_le (continuous_fst.sub continuous_const).abs
      (continuous_snd.sub continuous_const)).inter
      (isClosed_le (continuous_const.sub continuous_fst).abs
        (continuous_const.sub continuous_snd))
  refine hbox_comp.of_isClosed_subset hclosed fun z ⟨h1, h2⟩ ↦ ?_
  have hz2_ge : p.2 ≤ z.2 := by linarith [abs_nonneg (z.1 - p.1)]
  have hz2_le : z.2 ≤ q.2 := by linarith [abs_nonneg (q.1 - z.1)]
  have hR_ge : z.2 - p.2 ≤ R := by
    dsimp [R]; exact (le_abs_self (q.2 - p.2)).trans' (by linarith)
  have hx_abs := abs_le.mp (h1.trans hR_ge)
  exact ⟨⟨by linarith, by linarith⟩, ⟨hz2_ge, hz2_le⟩⟩

end Lorentzian

end
