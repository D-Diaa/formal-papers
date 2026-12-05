module

public import PaperLib.Analysis.ODE.RetardedSmoothDependence
public import PaperLib.Analysis.ODE.SmallDelayInertial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Small-Delay Exponential Attraction, Banach Inertial Manifolds, and `C^1` Special Flows

Building on `PaperLib.Analysis.ODE.SmallDelayInertial` and
`PaperLib.Analysis.ODE.RetardedSmoothDependence`, this module establishes Jarnik--Kurzweil
exponential attraction of forward-global retarded trajectories to special solutions, the
forward-invariant Banach inertial manifold parameterized by `E`, and global `C^1` diffeomorphism
regularity of the special-solution flow under `K * τ * Real.exp 1 < 1`.

## Main declarations

* `ODE.attractingInit`, `ODE.attractingSpecialSol`, `ODE.attractionConst`,
  `ODE.tendsto_specialSol_nonautRetardedSol`, `ODE.isSpecialSol_attractingSpecialSol`,
  `ODE.attractionConst_nonneg`, `ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_le`,
  `ODE.continuous_attractingInit`, `ODE.continuous_attractionConst`,
  `ODE.norm_nonautRetardedSol_sub_attractingSpecialSol_constHistory_linear_le`.
* `ODE.inertialManifoldSlice`, `ODE.inertialManifoldHomeomorph`,
  `ODE.historySlice_nonautRetardedSol_mem_inertialManifoldSlice`,
  `ODE.norm_historySlice_nonautRetardedSol_sub_attractingSpecialSol_le`.
* `ODE.contDiff_one_specialSol`, `ODE.isInvertible_fderiv_specialSol`.
* `ODE.attractingInit_constHistory_zero_linearPureDelay`,
  `ODE.contDiff_one_specialSol_linearPureDelay`.
-/
public section
open Filter Function MeasureTheory Metric Real Set intervalIntegral
open scoped BoundedContinuousFunction ContDiff NNReal Topology
namespace ODE
local notation "H[" τ ", " E "]" => C(Icc (-τ) 0, E)
private abbrev zPt {τ : ℝ} (hτ : 0 ≤ τ) : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

private lemma exists_exp_tail_cutoff {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ A * Real.exp (-δ * R) < ε := by
  let R := max 1 ((Real.log ((A + 1) / ε) + 1) / δ)
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hlog : Real.log ((A + 1) / ε) < δ * R := by
    linarith [(div_le_iff₀ hδ).mp (le_max_right 1 ((Real.log ((A + 1) / ε) + 1) / δ))]
  have hpos_q : 0 < (A + 1) / ε := div_pos (by linarith) hε
  have hgt := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hpos_q] at hgt
  have hexp_lt : Real.exp (-δ * R) < ε / (A + 1) := by
    rw [show -δ * R = -(δ * R) by ring, Real.exp_neg]
    simpa [inv_div] using inv_strictAnti₀ hpos_q hgt
  calc A * Real.exp (-δ * R) ≤ (A + 1) * Real.exp (-δ * R) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_left hexp_lt (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

private lemma exists_uniform_ball_of_isCompact {α β : Type*} [MetricSpace α] [MetricSpace β]
    {K : Set α} (hK : IsCompact K) {Φ : α → β} (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y : α, dist x y < δ → dist (Φ x) (Φ y) < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hK.uniformContinuousAt_of_continuousAt Φ (fun _ _ ↦ hΦ.continuousAt)
      (Metric.dist_mem_uniformity hε)
  exact ⟨δ, hδ, fun x hx y hxy ↦ hd hxy hx⟩

private lemma continuous_specialSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₀ : E) :
    Continuous (specialSol τ F t₀ y₀) :=
  (((isAllTimeNonautRetardedSol_iff τ F _).mp
    ((isSpecialSol_iff τ F _).mp (isSpecialSol_specialSol hτ hF hsmall t₀ y₀)).2.1)).2.1

/-! ### 1. Jarnik--Kurzweil Exponential Attraction -/
section ExponentialAttraction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Asymptotic initial state selecting the special solution attracting `nonautRetardedSol`. -/
noncomputable def attractingInit (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) : E :=
  @dite _ (∃ y₀ : E, Tendsto (fun s : ℝ ↦ specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀)
    atTop (𝓝 y₀)) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `ODE.attractingInit`. -/
theorem attractingInit_def (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) :
    attractingInit τ F t₀ u = @dite _
      (∃ y₀ : E, Tendsto (fun s : ℝ ↦ specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀)
        atTop (𝓝 y₀)) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Special solution `specialSol τ F t₀ (attractingInit τ F t₀ u)`. -/
noncomputable def attractingSpecialSol (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) :
    ℝ → E := specialSol τ F t₀ (attractingInit τ F t₀ u)

/-- Definitional unfolding of `ODE.attractingSpecialSol`. -/
theorem attractingSpecialSol_def (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) :
    attractingSpecialSol τ F t₀ u = specialSol τ F t₀ (attractingInit τ F t₀ u) := by rfl

/-- Exact Jarnik--Kurzweil attraction amplitude `C_u`. -/
noncomputable def attractionConst (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) : ℝ :=
  sSup ((fun t : ℝ ↦
    Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖) '' Ici t₀)

/-- Definitional unfolding of `ODE.attractionConst`. -/
theorem attractionConst_def (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) :
    attractionConst τ F t₀ u = sSup ((fun t : ℝ ↦
      Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖) ''
        Ici t₀) := by rfl

variable [CompleteSpace E]
private lemma norm_specialSol_horizon_sub_le {τ K A γ C₀ : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hγ : 0 < γ)
    (hlam_le : |smallDelayCharRoot K τ| ≤ γ) (hqγ : (K / γ) * Real.exp (γ * τ) < 1)
    (hC₀ : 0 ≤ C₀) (t₀ : ℝ) (u : H[τ, E])
    (hinit_bd : ∀ w : ℝ, (hw : w ∈ Icc (t₀ - τ) t₀) →
      ‖specialSol τ F t₀ (u (zPt hτ.le)) w -
          u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤ C₀ * Real.exp (-γ * (w - t₀)))
    {T : ℝ} (hT : t₀ ≤ T) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    ‖specialSol τ F T (nonautRetardedSol τ F t₀ u T) r - nonautRetardedSol τ F t₀ u r‖ ≤
      (((K / γ) * Real.exp (γ * τ)) / (1 - (K / γ) * Real.exp (γ * τ))) * C₀ *
        Real.exp (-γ * (r - t₀)) := by
  let y := nonautRetardedSol τ F t₀ u
  let z := specialSol τ F T (y T)
  have hy_c : Continuous y := continuous_nonautRetardedSol hτ.le (hF.isWeaklyNonlinear_Ici t₀) u
  have hz_c : Continuous z := continuous_specialSol hτ hF hsmall T (y T)
  let f (s : ℝ) : ℝ := Real.exp (γ * (s - t₀)) * ‖z s - y s‖
  have hf_c : Continuous f :=
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul γ)).mul
      (continuous_norm.comp (hz_c.sub hy_c))
  obtain ⟨r_m, hr_m_mem, hr_m_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, le_rfl, hT⟩ hf_c.continuousOn
  let M := f r_m
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hf_le (s : ℝ) (hs : s ∈ Icc t₀ T) : ‖z s - y s‖ ≤ M * Real.exp (-γ * (s - t₀)) := by
    have hmul : (Real.exp (γ * (s - t₀)) * ‖z s - y s‖) * Real.exp (-γ * (s - t₀)) ≤
        M * Real.exp (-γ * (s - t₀)) :=
      mul_le_mul_of_nonneg_right (hr_m_max hs) (Real.exp_pos (-γ * (s - t₀))).le
    rwa [mul_comm (Real.exp (γ * (s - t₀))), mul_assoc, ← Real.exp_add,
      show γ * (s - t₀) + -γ * (s - t₀) = 0 by ring, Real.exp_zero, mul_one] at hmul
  have hzt₀_le : ‖z t₀ - u (zPt hτ.le)‖ ≤ M := by
    have ht₀_eq : y t₀ = u (zPt hτ.le) := by
      simpa using nonautRetardedSol_init_apply (t₀ := t₀) hτ.le F u (zPt hτ.le)
    simpa [f, ht₀_eq] using hr_m_max ⟨le_rfl, hT⟩
  have hslice_bd (q : ℝ) (hq : q ∈ Icc t₀ T) :
      ‖F (q, historySlice τ z q) - F (q, historySlice τ y q)‖ ≤
        (K * Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀)) := by
    have hsl : ‖historySlice τ z q - historySlice τ y q‖ ≤
        (Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀)) := by
      rw [← historySlice_sub_of_continuousOn hz_c.continuousOn hy_c.continuousOn]
      refine norm_historySlice_le_of_continuousOn (by positivity)
        (hz_c.sub hy_c).continuousOn fun w hw ↦ ?_
      have hexp_shift : Real.exp (-γ * (w - t₀)) ≤
          Real.exp (γ * τ) * Real.exp (-γ * (q - t₀)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hw.1])
      by_cases hwt₀ : t₀ ≤ w
      · calc ‖z w - y w‖ ≤ M * Real.exp (-γ * (w - t₀)) := hf_le w ⟨hwt₀, hw.2.trans hq.2⟩
          _ ≤ (M + C₀) * Real.exp (-γ * (w - t₀)) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀) (Real.exp_pos _).le
          _ ≤ (M + C₀) * (Real.exp (γ * τ) * Real.exp (-γ * (q - t₀))) :=
              mul_le_mul_of_nonneg_left hexp_shift (add_nonneg hM_nn hC₀)
          _ = (Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀)) := by ring
      · push Not at hwt₀
        have hw_mem : w ∈ Icc (t₀ - τ) t₀ := ⟨by linarith [hw.1, hq.1], hwt₀.le⟩
        let θ : Icc (-τ) 0 := ⟨w - t₀, by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
        have hyw : y w = u θ := by
          rw [show w = t₀ + θ.1 by dsimp [θ]; ring]
          exact nonautRetardedSol_init_apply (t₀ := t₀) hτ.le F u θ
        have hz_tr : z w = specialSol τ F t₀ (z t₀) w :=
          congrFun (specialSol_trans hτ hF hsmall T t₀ (y T)).symm w
        let y₀_u := specialSol τ F t₀ (u (zPt hτ.le))
        have h1 : ‖specialSol τ F t₀ (z t₀) w - y₀_u w‖ ≤ M * Real.exp (-γ * (w - t₀)) :=
          (norm_specialSol_sub_le_of_le hτ hF hsmall hw_mem.2 (z t₀) (u (zPt hτ.le))).trans
            (mul_le_mul hzt₀_le (Real.exp_le_exp.mpr (by nlinarith [hw_mem.2]))
              (Real.exp_pos _).le hM_nn)
        calc ‖z w - y w‖ = ‖specialSol τ F t₀ (z t₀) w - u θ‖ := by rw [hz_tr, hyw]
          _ ≤ ‖specialSol τ F t₀ (z t₀) w - y₀_u w‖ + ‖y₀_u w - u θ‖ := by
              simpa [sub_add_sub_cancel] using
                norm_add_le (specialSol τ F t₀ (z t₀) w - y₀_u w) (y₀_u w - u θ)
          _ ≤ (M + C₀) * Real.exp (-γ * (w - t₀)) := by
              simpa [add_mul] using add_le_add h1 (hinit_bd w hw_mem)
          _ ≤ (M + C₀) * (Real.exp (γ * τ) * Real.exp (-γ * (q - t₀))) :=
              mul_le_mul_of_nonneg_left hexp_shift (add_nonneg hM_nn hC₀)
          _ = (Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀)) := by ring
    calc ‖F (q, historySlice τ z q) - F (q, historySlice τ y q)‖
        ≤ K * ‖historySlice τ z q - historySlice τ y q‖ := hF.lip q _ _
      _ ≤ K * ((Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀))) :=
          mul_le_mul_of_nonneg_left hsl hF.pos.le
      _ = (K * Real.exp (γ * τ) * (M + C₀)) * Real.exp (-γ * (q - t₀)) := by ring
  let q_γ := (K / γ) * Real.exp (γ * τ)
  have hpt_bd (s : ℝ) (hs : s ∈ Icc t₀ T) :
      ‖z s - y s‖ ≤ q_γ * (M + C₀) * Real.exp (-γ * (s - t₀)) := by
    have hFzc : Continuous fun q ↦ F (q, historySlice τ z q) :=
      hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hz_c))
    have hFyc : Continuous fun q ↦ F (q, historySlice τ y q) :=
      hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_c))
    have hsol_y := isNonautRetardedSolOn_nonautRetardedSol hτ.le hT (hF.isWeaklyNonlinear_Ici t₀) u
    have hy_int := ((isNonautRetardedSolOn_iff_integral hτ.le hT hy_c.continuousOn
      hFyc.continuousOn).mp hsol_y).2
    have hy_diff : y T - y s = ∫ q in s..T, F (q, historySlice τ y q) := by
      rw [hy_int T ⟨hT, le_rfl⟩, hy_int s hs, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hFyc.intervalIntegrable t₀ s)
          (hFyc.intervalIntegrable s T)]; abel
    have hz_diff : z s = y T - ∫ q in s..T, F (q, historySlice τ z q) := by
      have hi := specialSol_eq_integral hτ hF hsmall T (y T) s
      dsimp only [z] at hi ⊢; rw [hi, intervalIntegral.integral_symm s T, sub_eq_add_neg]
    have hsub_int : z s - y s =
        -∫ q in s..T, (F (q, historySlice τ z q) - F (q, historySlice τ y q)) := by
      have hys : y s = y T - ∫ q in s..T, F (q, historySlice τ y q) := by
        rw [← hy_diff]; abel
      rw [hz_diff, hys, sub_sub_sub_cancel_left, ← neg_sub,
        intervalIntegral.integral_sub (hFzc.intervalIntegrable s T) (hFyc.intervalIntegrable s T)]
    let C₁ := K * Real.exp (γ * τ) * (M + C₀)
    have hK_pos := hF.pos
    have hP_deriv : ∀ q ∈ uIcc s T,
        HasDerivAt (fun x ↦ -(C₁ / γ) * Real.exp (-γ * (x - t₀)))
          (C₁ * Real.exp (-γ * (q - t₀))) q := fun q _ ↦ by
      have hd1 : HasDerivAt (fun x ↦ -γ * (x - t₀)) (-γ) q := by
        simpa using ((hasDerivAt_id' q).sub_const t₀).const_mul (-γ)
      refine (hd1.exp.const_mul (-(C₁ / γ))).congr_deriv ?_; field_simp [hγ.ne']
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
      ((by fun_prop : Continuous fun q ↦ C₁ * Real.exp (-γ * (q - t₀))).intervalIntegrable s T)
    have hint_le : ‖∫ q in s..T, (F (q, historySlice τ z q) - F (q, historySlice τ y q))‖ ≤
        ∫ q in s..T, C₁ * Real.exp (-γ * (q - t₀)) :=
      (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
        (intervalIntegral.integral_mono_on hs.2 ((hFzc.sub hFyc).norm.intervalIntegrable s T)
          ((by fun_prop : Continuous fun q ↦ C₁ * Real.exp (-γ * (q - t₀))).intervalIntegrable s T)
          fun q hq ↦ hslice_bd q ⟨hs.1.trans hq.1, hq.2⟩)
    rw [hsub_int, norm_neg]; refine hint_le.trans ?_; rw [hint_eq]
    have hnn_term : 0 ≤ (C₁ / γ) * Real.exp (-γ * (T - t₀)) := by
      have : 0 ≤ C₁ := by dsimp [C₁]; positivity
      positivity
    calc -(C₁ / γ) * Real.exp (-γ * (T - t₀)) - -(C₁ / γ) * Real.exp (-γ * (s - t₀))
        ≤ (C₁ / γ) * Real.exp (-γ * (s - t₀)) := by linarith
      _ = q_γ * (M + C₀) * Real.exp (-γ * (s - t₀)) := by dsimp [C₁, q_γ]; ring
  have hM_bound : M ≤ (q_γ / (1 - q_γ)) * C₀ := by
    have hm := mul_le_mul_of_nonneg_left (hpt_bd r_m hr_m_mem) (Real.exp_pos (γ * (r_m - t₀))).le
    have hsimp : Real.exp (γ * (r_m - t₀)) * (q_γ * (M + C₀) * Real.exp (-γ * (r_m - t₀))) =
        q_γ * (M + C₀) := by
      calc Real.exp (γ * (r_m - t₀)) * (q_γ * (M + C₀) * Real.exp (-γ * (r_m - t₀)))
          = q_γ * (M + C₀) * (Real.exp (γ * (r_m - t₀)) * Real.exp (-γ * (r_m - t₀))) := by ring
        _ = q_γ * (M + C₀) := by
            rw [← Real.exp_add, show γ * (r_m - t₀) + -γ * (r_m - t₀) = 0 by ring,
              Real.exp_zero, mul_one]
    change M ≤ _ at hm; rw [hsimp] at hm
    rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hqγ)]; linarith
  exact (hf_le r hr).trans (mul_le_mul_of_nonneg_right hM_bound (Real.exp_pos _).le)

private noncomputable def explicitInitConst (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ)
    (u : H[τ, E]) : ℝ :=
  (1 + Real.exp 1) * ‖u‖ + ‖historySlice τ (specialSol τ F t₀ 0) t₀‖

omit [CompleteSpace E] in
private lemma explicitInitConst_nonneg (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (u : H[τ, E]) :
    0 ≤ explicitInitConst τ F t₀ u := by dsimp [explicitInitConst]; positivity

private lemma norm_specialSol_sub_init_le_explicit {τ K A γ : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hγ : 0 < γ) (t₀ : ℝ) (u : H[τ, E])
    (w : ℝ) (hw : w ∈ Icc (t₀ - τ) t₀) :
    ‖specialSol τ F t₀ (u (zPt hτ.le)) w -
        u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤
      explicitInitConst τ F t₀ u * Real.exp (-γ * (w - t₀)) := by
  let y₀_u := specialSol τ F t₀ (u (zPt hτ.le))
  let z₀ := specialSol τ F t₀ 0
  have hz₀_c : Continuous z₀ := continuous_specialSol hτ hF hsmall t₀ 0
  have h1 : ‖y₀_u w - z₀ w‖ ≤ ‖u‖ * Real.exp 1 := by
    refine (norm_specialSol_sub_le_of_le hτ hF hsmall hw.2 (u (zPt hτ.le)) 0).trans ?_
    rw [sub_zero]
    have hμ_lt : |smallDelayCharRoot K τ| * (t₀ - w) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [hw.1]) (abs_nonneg _)).trans
        (abs_smallDelayCharRoot_mul_lt_one hF.pos hτ hsmall).le
    exact mul_le_mul (u.norm_coe_le_norm _) (Real.exp_le_exp.mpr hμ_lt) (Real.exp_pos _).le
      (norm_nonneg u)
  have h2 : ‖z₀ w‖ ≤ ‖historySlice τ z₀ t₀‖ := by
    let θ : Icc (-τ) 0 := ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩
    have hzw : z₀ w = historySlice τ z₀ t₀ θ := by
      rw [historySlice_apply_of_continuous hz₀_c]; congr 1; dsimp [θ]; ring
    rw [hzw]; exact (historySlice τ z₀ t₀).norm_coe_le_norm θ
  have h3 : ‖u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤ ‖u‖ := u.norm_coe_le_norm _
  have hsum : ‖y₀_u w - u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤
      explicitInitConst τ F t₀ u := by
    have htri1 := norm_sub_le (y₀_u w) (u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩)
    have htri2 : ‖y₀_u w‖ ≤ ‖y₀_u w - z₀ w‖ + ‖z₀ w‖ := by
      simpa [sub_add_cancel] using norm_add_le (y₀_u w - z₀ w) (z₀ w)
    dsimp [explicitInitConst, z₀] at *; linarith
  exact hsum.trans ((mul_one _).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.one_le_exp (by nlinarith [hw.2]))
      (explicitInitConst_nonneg τ F t₀ u)))

private lemma cauchy_pullback_bound {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (u : H[τ, E]) {s₁ s₂ : ℝ} (hs₁ : t₀ ≤ s₁) (hs₂ : t₀ ≤ s₂) :
    ‖specialSol τ F s₁ (nonautRetardedSol τ F t₀ u s₁) t₀ -
        specialSol τ F s₂ (nonautRetardedSol τ F t₀ u s₂) t₀‖ ≤
      2 * (((K * τ * Real.exp 1) / (1 - K * τ * Real.exp 1)) * explicitInitConst τ F t₀ u) *
        Real.exp (-(1 / τ - |smallDelayCharRoot K τ|) * (min s₁ s₂ - t₀)) := by
  let S := min s₁ s₂
  have hS : t₀ ≤ S := le_min hs₁ hs₂
  let y := nonautRetardedSol τ F t₀ u
  have hγ : 0 < 1 / τ := one_div_pos.mpr hτ
  have hlam := (abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall).le
  have hqeq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) = K * τ * Real.exp 1 := by
    field_simp [hτ.ne']
  have hq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) < 1 := by rwa [hqeq]
  have hb₁ := norm_specialSol_horizon_sub_le hτ hF hsmall hγ hlam hq
    (explicitInitConst_nonneg τ F t₀ u) t₀ u
    (norm_specialSol_sub_init_le_explicit hτ hF hsmall hγ t₀ u) hs₁ ⟨hS, min_le_left s₁ s₂⟩
  have hb₂ := norm_specialSol_horizon_sub_le hτ hF hsmall hγ hlam hq
    (explicitInitConst_nonneg τ F t₀ u) t₀ u
    (norm_specialSol_sub_init_le_explicit hτ hF hsmall hγ t₀ u) hs₂ ⟨hS, min_le_right s₁ s₂⟩
  rw [hqeq] at hb₁ hb₂
  let D := ((K * τ * Real.exp 1) / (1 - K * τ * Real.exp 1)) * explicitInitConst τ F t₀ u
  have hdist_S : ‖specialSol τ F s₁ (y s₁) S - specialSol τ F s₂ (y s₂) S‖ ≤
      2 * D * Real.exp (-(1 / τ) * (S - t₀)) := by
    have htri : ‖specialSol τ F s₁ (y s₁) S - specialSol τ F s₂ (y s₂) S‖ ≤
        ‖specialSol τ F s₁ (y s₁) S - y S‖ + ‖specialSol τ F s₂ (y s₂) S - y S‖ := by
      rw [norm_sub_rev (specialSol τ F s₂ (y s₂) S) (y S)]
      exact norm_sub_le_norm_sub_add_norm_sub _ (y S) _
    exact htri.trans (by linarith)
  have hback := norm_specialSol_sub_le_of_le hτ hF hsmall hS
    (specialSol τ F s₁ (y s₁) S) (specialSol τ F s₂ (y s₂) S)
  rw [specialSol_trans hτ hF hsmall s₁ S (y s₁),
    specialSol_trans hτ hF hsmall s₂ S (y s₂)] at hback
  refine hback.trans ?_
  calc ‖specialSol τ F s₁ (y s₁) S - specialSol τ F s₂ (y s₂) S‖ *
          Real.exp (|smallDelayCharRoot K τ| * (S - t₀))
      ≤ (2 * D * Real.exp (-(1 / τ) * (S - t₀))) *
          Real.exp (|smallDelayCharRoot K τ| * (S - t₀)) :=
        mul_le_mul_of_nonneg_right hdist_S (Real.exp_pos _).le
    _ = 2 * D * Real.exp (-(1 / τ - |smallDelayCharRoot K τ|) * (S - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Jarnik--Kurzweil asymptotic limit**: for every `(t₀, u)` in the small-delay regime
`K * τ * Real.exp 1 < 1`, `s ↦ specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀` converges as
`s → ∞` to `ODE.attractingInit τ F t₀ u`. -/
theorem tendsto_specialSol_nonautRetardedSol {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (u : H[τ, E]) :
    Tendsto (fun s : ℝ ↦ specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀)
      atTop (𝓝 (attractingInit τ F t₀ u)) := by
  let g (s : ℝ) : E := specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀
  let δ := 1 / τ - |smallDelayCharRoot K τ|
  have hδ : 0 < δ := sub_pos.mpr (abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall)
  have hK_pos := hF.pos
  let D := ((K * τ * Real.exp 1) / (1 - K * τ * Real.exp 1)) * explicitInitConst τ F t₀ u
  have h2D_nn : 0 ≤ 2 * D := mul_nonneg zero_le_two (mul_nonneg
    (div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)) (explicitInitConst_nonneg τ F t₀ u))
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R, hR, htail⟩ := exists_exp_tail_cutoff h2D_nn hε hδ
    refine ⟨t₀ + R, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hS_ge : t₀ + R ≤ min s₁ s₂ := le_min hs₁ hs₂
    have ht₀_le : t₀ ≤ min s₁ s₂ := by linarith
    have hbd := cauchy_pullback_bound hτ hF hsmall t₀ u (ht₀_le.trans (min_le_left _ _))
      (ht₀_le.trans (min_le_right _ _))
    rw [dist_eq_norm]
    exact (hbd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) h2D_nn)).trans_lt htail
  have hex : ∃ y₀ : E, Tendsto g atTop (𝓝 y₀) := cauchySeq_tendsto_of_complete hcauchy
  rw [attractingInit_def, dite_eq_left hex]
  exact hex.choose_spec

/-- `ODE.attractingSpecialSol` is a special solution of `y'(t) = F (t, y_t)`. -/
theorem isSpecialSol_attractingSpecialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (u : H[τ, E]) :
    IsSpecialSol τ F (attractingSpecialSol τ F t₀ u) :=
  isSpecialSol_specialSol hτ hF hsmall t₀ (attractingInit τ F t₀ u)

private lemma norm_specialSol_sub_attractingInit_le {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (u : H[τ, E]) {s : ℝ} (hs : t₀ ≤ s) :
    ‖specialSol τ F s (nonautRetardedSol τ F t₀ u s) t₀ - attractingInit τ F t₀ u‖ ≤
      2 * (((K * τ * Real.exp 1) / (1 - K * τ * Real.exp 1)) * explicitInitConst τ F t₀ u) *
        Real.exp (-(1 / τ - |smallDelayCharRoot K τ|) * (s - t₀)) := by
  let g (r : ℝ) : E := specialSol τ F r (nonautRetardedSol τ F t₀ u r) t₀
  refine le_of_tendsto
    ((tendsto_const_nhds.sub (tendsto_specialSol_nonautRetardedSol hτ hF hsmall t₀ u)).norm) ?_
  filter_upwards [Ici_mem_atTop s] with r hr
  simpa [min_eq_left hr] using cauchy_pullback_bound hτ hF hsmall t₀ u hs (hs.trans hr)

private lemma norm_nonautRetardedSol_sub_attractingSpecialSol_le_rate {τ K A γ C₀ : ℝ}
    (hτ : 0 < τ) {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hγ : 0 < γ) (hlam_le : |smallDelayCharRoot K τ| ≤ γ)
    (hqγ : (K / γ) * Real.exp (γ * τ) < 1) (hC₀ : 0 ≤ C₀) (t₀ : ℝ) (u : H[τ, E])
    (hinit_bd : ∀ w : ℝ, (hw : w ∈ Icc (t₀ - τ) t₀) →
      ‖specialSol τ F t₀ (u (zPt hτ.le)) w -
          u ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤ C₀ * Real.exp (-γ * (w - t₀)))
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ ≤
      (((K / γ) * Real.exp (γ * τ)) / (1 - (K / γ) * Real.exp (γ * τ))) * C₀ *
        Real.exp (-γ * (t - t₀)) := by
  let y := nonautRetardedSol τ F t₀ u
  let z (T : ℝ) : E := specialSol τ F T (y T) t
  have hz_tend : Tendsto z atTop (𝓝 (attractingSpecialSol τ F t₀ u t)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let E_fac := Real.exp (|smallDelayCharRoot K τ| * τ + K * (t - t₀))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_specialSol_nonautRetardedSol hτ hF hsmall t₀ u)
      (ε / (E_fac + 1)) (div_pos hε (by dsimp [E_fac]; positivity))
    refine ⟨max N t, fun T hT ↦ ?_⟩
    have htr : z T = specialSol τ F t₀ (specialSol τ F T (y T) t₀) t :=
      congrFun (specialSol_trans hτ hF hsmall T t₀ (y T)).symm t
    rw [dist_eq_norm, htr, attractingSpecialSol_def]
    have hfw := norm_specialSol_sub_le_of_ge hτ hF hsmall ht
      (specialSol τ F T (y T) t₀) (attractingInit τ F t₀ u)
    have hlt := hN T ((le_max_left N t).trans hT); rw [dist_eq_norm] at hlt
    calc ‖specialSol τ F t₀ (specialSol τ F T (y T) t₀) t -
            specialSol τ F t₀ (attractingInit τ F t₀ u) t‖
        ≤ ‖specialSol τ F T (y T) t₀ - attractingInit τ F t₀ u‖ * (E_fac + 1) :=
          hfw.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ < (ε / (E_fac + 1)) * (E_fac + 1) :=
          mul_lt_mul_of_pos_right hlt (by dsimp [E_fac]; positivity)
      _ = ε := div_mul_cancel₀ ε (by dsimp [E_fac]; positivity)
  rw [norm_sub_rev]
  refine le_of_tendsto ((hz_tend.sub tendsto_const_nhds).norm) ?_
  filter_upwards [Ici_mem_atTop t] with T hT
  exact norm_specialSol_horizon_sub_le hτ hF hsmall hγ hlam_le hqγ hC₀ t₀ u hinit_bd
    (ht.trans hT) ⟨ht, hT⟩

private lemma bddAbove_attractionSet {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (u : H[τ, E]) :
    BddAbove ((fun t : ℝ ↦
      Real.exp (t / τ) *
        ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖) '' Ici t₀) := by
  have hγ : 0 < 1 / τ := one_div_pos.mpr hτ
  have hlam := (abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall).le
  have hqeq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) = K * τ * Real.exp 1 := by
    field_simp [hτ.ne']
  have hq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) < 1 := by rwa [hqeq]
  let C_fac := (((K / (1 / τ)) * Real.exp ((1 / τ) * τ)) /
    (1 - (K / (1 / τ)) * Real.exp ((1 / τ) * τ))) * explicitInitConst τ F t₀ u
  refine ⟨Real.exp (t₀ / τ) * C_fac, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hbd := norm_nonautRetardedSol_sub_attractingSpecialSol_le_rate hτ hF hsmall hγ hlam hq
    (explicitInitConst_nonneg τ F t₀ u) t₀ u
    (norm_specialSol_sub_init_le_explicit hτ hF hsmall hγ t₀ u) ht
  refine (mul_le_mul_of_nonneg_left hbd (Real.exp_pos (t / τ)).le).trans_eq ?_
  calc Real.exp (t / τ) * (C_fac * Real.exp (-(1 / τ) * (t - t₀)))
      = (Real.exp (t / τ) * Real.exp (-(1 / τ) * (t - t₀))) * C_fac := by ring
    _ = Real.exp (t₀ / τ) * C_fac := by
        rw [← Real.exp_add]; congr 2; field_simp [hτ.ne']; ring

/-- Nonnegativity `0 ≤ ODE.attractionConst τ F t₀ u`. -/
theorem attractionConst_nonneg {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (u : H[τ, E]) :
    0 ≤ attractionConst τ F t₀ u := by
  have h0 : 0 ≤ Real.exp (t₀ / τ) *
      ‖nonautRetardedSol τ F t₀ u t₀ - attractingSpecialSol τ F t₀ u t₀‖ := by positivity
  exact h0.trans (le_csSup (bddAbove_attractionSet hτ hF hsmall t₀ u) ⟨t₀, le_rfl, rfl⟩)

/-- **Jarnik--Kurzweil exponential attraction bound**: for all `t ≥ t₀`,
`Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ ≤
  attractionConst τ F t₀ u`. -/
theorem norm_nonautRetardedSol_sub_attractingSpecialSol_le {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (u : H[τ, E]) {t : ℝ} (ht : t₀ ≤ t) :
    Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ ≤
      attractionConst τ F t₀ u :=
  le_csSup (bddAbove_attractionSet hτ hF hsmall t₀ u) ⟨t, ht, rfl⟩

/-- **Sharp homogeneous constant-history exponential attraction bound**: when `A = 0`
(`F(t, 0) = 0`), for every `v ∈ E` and `t ≥ t₀`,
`‖y(t₀, c_v)(t) - S(y(t₀, c_v))(t)‖ ≤ ((K * τ * exp 1)^2 / (1 - K * τ * exp 1)) * ‖v‖ *
  exp (-(t - t₀) / τ)`. -/
theorem norm_nonautRetardedSol_sub_attractingSpecialSol_constHistory_linear_le {τ K : ℝ}
    (hτ : 0 < τ) {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K 0 F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (v : E) {t : ℝ} (ht : t₀ ≤ t) :
    ‖nonautRetardedSol τ F t₀ (constHistory τ v) t -
        attractingSpecialSol τ F t₀ (constHistory τ v) t‖ ≤
      ((K * τ * Real.exp 1) ^ 2 / (1 - K * τ * Real.exp 1)) * ‖v‖ *
        Real.exp (-(t - t₀) / τ) := by
  have h0_spec : specialSol τ F t₀ 0 = fun _ ↦ (0 : E) := by
    refine (eq_specialSol_of_isSpecialSol hτ hF hsmall (t₀ := t₀) (y₀ := 0)
      (z := fun _ ↦ 0) ?_ rfl).symm
    rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff]
    refine ⟨hτ, ⟨hτ.le, continuous_const, fun s ↦ ?_⟩, 0, le_rfl, fun _ ↦ by simp⟩
    have hF0 : F (s, 0) = 0 := norm_le_zero_iff.mp (hF.norm_zero_le s)
    have hsl0 : historySlice τ (fun _ ↦ (0 : E)) s = 0 := by
      ext θ; simp [historySlice_apply_of_continuous continuous_const]
    simpa [hsl0, hF0] using hasDerivAt_const s (0 : E)
  have hγ : 0 < 1 / τ := one_div_pos.mpr hτ
  have hlam := (abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall).le
  have hK_pos := hF.pos
  have hqeq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) = K * τ * Real.exp 1 := by
    field_simp [hτ.ne']
  have hq : (K / (1 / τ)) * Real.exp ((1 / τ) * τ) < 1 := by rwa [hqeq]
  let C₀ := (K * τ * Real.exp 1) * ‖v‖
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hinit_lin : ∀ w : ℝ, (hw : w ∈ Icc (t₀ - τ) t₀) →
      ‖specialSol τ F t₀ ((constHistory τ v) (zPt hτ.le)) w -
          (constHistory τ v) ⟨w - t₀, by linarith [hw.1], by linarith [hw.2]⟩‖ ≤
        C₀ * Real.exp (-(1 / τ) * (w - t₀)) := by
    intro w hw; simp only [constHistory_apply]
    let y₀_v := specialSol τ F t₀ v
    have hy_c : Continuous y₀_v := continuous_specialSol hτ hF hsmall t₀ v
    have hFc : Continuous fun ξ ↦ F (ξ, historySlice τ y₀_v ξ) :=
      hF.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_c))
    have hint_v : y₀_v w - v = -∫ ξ in w..t₀, F (ξ, historySlice τ y₀_v ξ) := by
      have hi := specialSol_eq_integral hτ hF hsmall t₀ v w
      dsimp only [y₀_v] at hi ⊢; rw [hi, intervalIntegral.integral_symm t₀ w]; abel
    have hsl_bd : ∀ ξ ∈ Icc w t₀,
        ‖F (ξ, historySlice τ y₀_v ξ)‖ ≤
          (K * Real.exp 1 * ‖v‖) * Real.exp ((t₀ - ξ) / τ) := fun ξ hξ ↦ by
      have hF0 : F (ξ, 0) = 0 := norm_le_zero_iff.mp (hF.norm_zero_le ξ)
      have hsl := norm_historySlice_specialSol_sub_le hτ hF hsmall hξ.2 v 0
      have hsl0 : historySlice τ (specialSol τ F t₀ 0) ξ = 0 := by
        rw [h0_spec]; ext θ; simp [historySlice_apply_of_continuous continuous_const]
      rw [hsl0, sub_zero, sub_zero] at hsl
      have hexp : Real.exp (|smallDelayCharRoot K τ| * (t₀ - ξ + τ)) ≤
          Real.exp 1 * Real.exp ((t₀ - ξ) / τ) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        calc |smallDelayCharRoot K τ| * (t₀ - ξ + τ)
            ≤ (1 / τ) * (t₀ - ξ + τ) := mul_le_mul_of_nonneg_right hlam (by linarith [hξ.2])
          _ = 1 + (t₀ - ξ) / τ := by field_simp [hτ.ne']; ring
      calc ‖F (ξ, historySlice τ y₀_v ξ)‖
          = ‖F (ξ, historySlice τ y₀_v ξ) - F (ξ, 0)‖ := by rw [hF0, sub_zero]
        _ ≤ K * ‖historySlice τ y₀_v ξ‖ := by simpa using hF.lip ξ (historySlice τ y₀_v ξ) 0
        _ ≤ K * (‖v‖ * (Real.exp 1 * Real.exp ((t₀ - ξ) / τ))) :=
            mul_le_mul_of_nonneg_left (hsl.trans
              (mul_le_mul_of_nonneg_left hexp (norm_nonneg v))) hF.pos.le
        _ = (K * Real.exp 1 * ‖v‖) * Real.exp ((t₀ - ξ) / τ) := by ring
    have hP_d : ∀ ξ ∈ uIcc w t₀,
        HasDerivAt (fun x ↦ -C₀ * Real.exp ((t₀ - x) / τ))
          ((K * Real.exp 1 * ‖v‖) * Real.exp ((t₀ - ξ) / τ)) ξ := fun ξ _ ↦ by
      have hd1 : HasDerivAt (fun x ↦ (t₀ - x) / τ) (-(1 / τ)) ξ := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_const ξ t₀).sub (hasDerivAt_id' ξ)).div_const τ
      refine (hd1.exp.const_mul (-C₀)).congr_deriv ?_; dsimp [C₀]; field_simp [hτ.ne']
    have hg_cont : Continuous fun ξ ↦ (K * Real.exp 1 * ‖v‖) * Real.exp ((t₀ - ξ) / τ) := by
      fun_prop
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_d
      (hg_cont.intervalIntegrable w t₀)
    have hint_le : ‖∫ ξ in w..t₀, F (ξ, historySlice τ y₀_v ξ)‖ ≤
        ∫ ξ in w..t₀, (K * Real.exp 1 * ‖v‖) * Real.exp ((t₀ - ξ) / τ) :=
      (intervalIntegral.norm_integral_le_integral_norm hw.2).trans
        (intervalIntegral.integral_mono_on hw.2 (hFc.norm.intervalIntegrable w t₀)
          (hg_cont.intervalIntegrable w t₀) hsl_bd)
    rw [hint_v, norm_neg]; refine hint_le.trans ?_; rw [hint_eq]
    simp only [sub_self, zero_div, Real.exp_zero, mul_one]
    calc -C₀ - -C₀ * Real.exp ((t₀ - w) / τ)
        = C₀ * Real.exp (-(1 / τ) * (w - t₀)) - C₀ := by
          rw [show (t₀ - w) / τ = -(1 / τ) * (w - t₀) by ring]; ring
      _ ≤ C₀ * Real.exp (-(1 / τ) * (w - t₀)) := sub_le_self _ hC₀_nn
  have hres := norm_nonautRetardedSol_sub_attractingSpecialSol_le_rate hτ hF hsmall hγ hlam hq
    hC₀_nn t₀ (constHistory τ v) hinit_lin ht
  rw [hqeq] at hres; refine hres.trans_eq ?_; dsimp [C₀]
  rw [show -(1 / τ) * (t - t₀) = -(t - t₀) / τ by ring]; ring

/-- Continuity of `u ↦ ODE.attractingInit τ F t₀ u` on `C(Icc (-τ) 0, E)`. -/
theorem continuous_attractingInit {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) :
    Continuous (attractingInit τ F t₀) := by
  rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
  let δ_rate := 1 / τ - |smallDelayCharRoot K τ|
  have hδ_rate : 0 < δ_rate := sub_pos.mpr (abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall)
  have hK_pos := hF.pos
  let C_ball := (1 + Real.exp 1) * (‖u₀‖ + 1) + ‖historySlice τ (specialSol τ F t₀ 0) t₀‖
  let M_tail := 2 * (((K * τ * Real.exp 1) / (1 - K * τ * Real.exp 1)) * C_ball)
  have hM_nn : 0 ≤ M_tail := mul_nonneg zero_le_two (mul_nonneg
    (div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)) (by dsimp [C_ball]; positivity))
  obtain ⟨R, hR_pos, hR_tail⟩ := exists_exp_tail_cutoff hM_nn (by linarith : 0 < ε / 3) hδ_rate
  let S := t₀ + R
  have hS : t₀ ≤ S := by linarith
  have htail : ∀ u ∈ ball u₀ 1,
      ‖specialSol τ F S (nonautRetardedSol τ F t₀ u S) t₀ - attractingInit τ F t₀ u‖ < ε / 3 := by
    intro u hu
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have h1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hu
      have h2 : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
      linarith
    have hC_le : explicitInitConst τ F t₀ u ≤ C_ball := by
      dsimp [explicitInitConst, C_ball]; nlinarith [Real.exp_pos 1]
    have hbd := norm_specialSol_sub_attractingInit_le hτ hF hsmall t₀ u hS
    rw [show S - t₀ = R by dsimp [S]; ring] at hbd
    refine (hbd.trans ?_).trans_lt hR_tail
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_le
      (div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le))) zero_le_two) (Real.exp_pos _).le
  let L_S := Real.exp (|smallDelayCharRoot K τ| * R + K * R)
  have hL_pos : 0 < L_S := Real.exp_pos _
  refine ⟨min 1 ((ε / 3) / L_S), lt_min zero_lt_one (div_pos (by linarith) hL_pos), fun u hu ↦ ?_⟩
  have ht_u := htail u (mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _)))
  have ht_u₀ := htail u₀ (mem_ball_self zero_lt_one)
  have hmid : ‖specialSol τ F S (nonautRetardedSol τ F t₀ u S) t₀ -
      specialSol τ F S (nonautRetardedSol τ F t₀ u₀ S) t₀‖ < ε / 3 := by
    have h1 := norm_specialSol_sub_le_of_le hτ hF hsmall hS
      (nonautRetardedSol τ F t₀ u S) (nonautRetardedSol τ F t₀ u₀ S)
    have h2 := norm_nonautRetardedSol_sub_le hτ.le (hF.isWeaklyNonlinearWith_Ici t₀) u u₀ hS
    rw [show S - t₀ = R by dsimp [S]; ring] at h1 h2
    have hlt_u : ‖u - u₀‖ < (ε / 3) / L_S := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hu (min_le_right _ _)
    calc ‖specialSol τ F S (nonautRetardedSol τ F t₀ u S) t₀ -
            specialSol τ F S (nonautRetardedSol τ F t₀ u₀ S) t₀‖
        ≤ (‖u - u₀‖ * Real.exp (K * R)) * Real.exp (|smallDelayCharRoot K τ| * R) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = ‖u - u₀‖ * L_S := by dsimp [L_S]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ < ((ε / 3) / L_S) * L_S := mul_lt_mul_of_pos_right hlt_u hL_pos
      _ = ε / 3 := div_mul_cancel₀ _ hL_pos.ne'
  rw [dist_eq_norm]
  let a₁ := attractingInit τ F t₀ u; let b₁ := specialSol τ F S (nonautRetardedSol τ F t₀ u S) t₀
  let b₀ := specialSol τ F S (nonautRetardedSol τ F t₀ u₀ S) t₀; let a₀ := attractingInit τ F t₀ u₀
  have htri1 : ‖a₁ - a₀‖ ≤ ‖a₁ - b₁‖ + ‖b₁ - a₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (a₁ - b₁) (b₁ - a₀)
  have htri2 : ‖b₁ - a₀‖ ≤ ‖b₁ - b₀‖ + ‖b₀ - a₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (b₁ - b₀) (b₀ - a₀)
  linarith [norm_sub_rev a₁ b₁]

/-- Continuity of the exact Jarnik--Kurzweil attraction amplitude `u ↦ ODE.attractionConst τ F t₀ u`
on `C(Icc (-τ) 0, E)`. -/
theorem continuous_attractionConst {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) :
    Continuous (attractionConst τ F t₀) := by
  have hK_pos := hF.pos
  let ψ (γ : ℝ) : ℝ := (K / γ) * Real.exp (γ * τ)
  have hψ_at : ContinuousAt ψ (1 / τ) :=
    ((continuousAt_const.div continuousAt_id (one_div_pos.mpr hτ).ne').mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const)))
  have hψ_val : ψ (1 / τ) = K * τ * Real.exp 1 := by dsimp [ψ]; field_simp [hτ.ne']
  obtain ⟨η_γ, hη_γ, hd_γ⟩ := Metric.continuousAt_iff.mp hψ_at
    (((1 + K * τ * Real.exp 1) / 2 - ψ (1 / τ)) / 2) (by rw [hψ_val]; linarith)
  let γ := 1 / τ + η_γ / 2
  have hγ_gt : 1 / τ < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := (one_div_pos.mpr hτ).trans hγ_gt
  have hlam_γ : |smallDelayCharRoot K τ| ≤ γ :=
    ((abs_smallDelayCharRoot_lt_one_div hF.pos hτ hsmall).trans hγ_gt).le
  have hqγ : ψ γ < 1 := by
    have hd := hd_γ (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη_γ)]
      exact half_lt_self hη_γ)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2, hsmall]
  rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
  let δ_γ := γ - 1 / τ
  have hδ_γ : 0 < δ_γ := sub_pos.mpr hγ_gt
  let C_ball := (1 + Real.exp 1) * (‖u₀‖ + 1) + ‖historySlice τ (specialSol τ F t₀ 0) t₀‖
  let Q_γ := Real.exp (t₀ / τ) * ((ψ γ / (1 - ψ γ)) * C_ball)
  have hQ_nn : 0 ≤ Q_γ := mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (div_nonneg (by dsimp [ψ]; positivity) (sub_nonneg.mpr hqγ.le)) (by dsimp [C_ball]; positivity))
  obtain ⟨R, hR_pos, hR_tail⟩ := exists_exp_tail_cutoff hQ_nn (by linarith : 0 < ε / 3) hδ_γ
  have htail : ∀ u ∈ ball u₀ 1, ∀ t ≥ t₀ + R,
      Real.exp (t / τ) *
        ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ ≤ ε / 3 := by
    intro u hu t htR
    have ht : t₀ ≤ t := by linarith
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have h1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hu
      have h2 : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
      linarith
    have hC_le : explicitInitConst τ F t₀ u ≤ C_ball := by
      dsimp [explicitInitConst, C_ball]; nlinarith [Real.exp_pos 1]
    have hbd := norm_nonautRetardedSol_sub_attractingSpecialSol_le_rate hτ hF hsmall hγ_pos
      hlam_γ hqγ (explicitInitConst_nonneg τ F t₀ u) t₀ u
      (norm_specialSol_sub_init_le_explicit hτ hF hsmall hγ_pos t₀ u) ht
    have hm := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (t / τ)).le
    have hexp_eq : Real.exp (t / τ) * Real.exp (-γ * (t - t₀)) =
        Real.exp (t₀ / τ) * Real.exp (-δ_γ * (t - t₀)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ_γ]; field_simp [hτ.ne']; ring
    refine hm.trans (le_trans ?_ hR_tail.le)
    calc Real.exp (t / τ) * (((ψ γ) / (1 - ψ γ)) * explicitInitConst τ F t₀ u *
            Real.exp (-γ * (t - t₀)))
        = (Real.exp (t₀ / τ) * (((ψ γ) / (1 - ψ γ)) * explicitInitConst τ F t₀ u)) *
            Real.exp (-δ_γ * (t - t₀)) := by
          calc _ = (((ψ γ) / (1 - ψ γ)) * explicitInitConst τ F t₀ u) *
                (Real.exp (t / τ) * Real.exp (-γ * (t - t₀))) := by ring
            _ = _ := by rw [hexp_eq]; ring
      _ ≤ Q_γ * Real.exp (-δ_γ * R) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hQ_nn
          dsimp [Q_γ]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_le
            (div_nonneg (by dsimp [ψ]; positivity) (sub_nonneg.mpr hqγ.le))) (Real.exp_pos _).le
  let E_R := Real.exp ((t₀ + R) / τ) * Real.exp (|smallDelayCharRoot K τ| * τ + K * R)
  have hE_pos : 0 < E_R := by dsimp [E_R]; positivity
  obtain ⟨δ_init, hδ_init, hd_init⟩ := Metric.continuousAt_iff.mp
    (continuous_attractingInit hτ hF hsmall t₀).continuousAt ((ε / 6) / E_R)
    (div_pos (by linarith) hE_pos)
  refine ⟨min 1 (min δ_init ((ε / 6) / E_R)),
    lt_min zero_lt_one (lt_min hδ_init (div_pos (by linarith) hE_pos)), fun u hu ↦ ?_⟩
  have hu1 : u ∈ ball u₀ 1 := mem_ball.mpr (lt_of_lt_of_le hu (min_le_left _ _))
  have hu01 : u₀ ∈ ball u₀ 1 := mem_ball_self zero_lt_one
  have hu_init : dist u u₀ < δ_init :=
    lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
  have hu_norm_lt : ‖u - u₀‖ < (ε / 6) / E_R := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _))
  have hcore : ∀ t ∈ Icc t₀ (t₀ + R),
      |Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ -
        Real.exp (t / τ) * ‖nonautRetardedSol τ F t₀ u₀ t - attractingSpecialSol τ F t₀ u₀ t‖| ≤
        ε / 3 := by
    intro t ht
    have hy_sub := norm_nonautRetardedSol_sub_le hτ.le (hF.isWeaklyNonlinearWith_Ici t₀) u u₀ ht.1
    have hsp_sub := norm_specialSol_sub_le_of_ge hτ hF hsmall ht.1
      (attractingInit τ F t₀ u) (attractingInit τ F t₀ u₀)
    have hexp_t : Real.exp (t / τ) ≤ Real.exp ((t₀ + R) / τ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hτ.le)
    have hexp_K : Real.exp (K * (t - t₀)) ≤ Real.exp (|smallDelayCharRoot K τ| * τ + K * R) :=
      Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ R) hF.pos.le,
          mul_nonneg (abs_nonneg (smallDelayCharRoot K τ)) hτ.le])
    have hexp_sp : Real.exp (|smallDelayCharRoot K τ| * τ + K * (t - t₀)) ≤
        Real.exp (|smallDelayCharRoot K τ| * τ + K * R) :=
      Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ R) hF.pos.le])
    have hinit_lt : ‖attractingInit τ F t₀ u - attractingInit τ F t₀ u₀‖ < (ε / 6) / E_R := by
      simpa [dist_eq_norm] using hd_init hu_init
    have hdiff_norm :
        |‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ -
          ‖nonautRetardedSol τ F t₀ u₀ t - attractingSpecialSol τ F t₀ u₀ t‖| ≤
        ‖nonautRetardedSol τ F t₀ u t - nonautRetardedSol τ F t₀ u₀ t‖ +
          ‖attractingSpecialSol τ F t₀ u t - attractingSpecialSol τ F t₀ u₀ t‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show (nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t) -
        (nonautRetardedSol τ F t₀ u₀ t - attractingSpecialSol τ F t₀ u₀ t) =
        (nonautRetardedSol τ F t₀ u t - nonautRetardedSol τ F t₀ u₀ t) -
          (attractingSpecialSol τ F t₀ u t - attractingSpecialSol τ F t₀ u₀ t) by abel]
      exact norm_sub_le _ _
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (t / τ) * |‖nonautRetardedSol τ F t₀ u t - attractingSpecialSol τ F t₀ u t‖ -
            ‖nonautRetardedSol τ F t₀ u₀ t - attractingSpecialSol τ F t₀ u₀ t‖|
        ≤ Real.exp ((t₀ + R) / τ) * (‖u - u₀‖ * Real.exp (|smallDelayCharRoot K τ| * τ + K * R) +
            ‖attractingInit τ F t₀ u - attractingInit τ F t₀ u₀‖ *
              Real.exp (|smallDelayCharRoot K τ| * τ + K * R)) := by
          refine mul_le_mul hexp_t (hdiff_norm.trans (add_le_add
            (hy_sub.trans (mul_le_mul_of_nonneg_left hexp_K (norm_nonneg _))) ?_))
            (abs_nonneg _) (Real.exp_pos _).le
          rw [attractingSpecialSol_def, attractingSpecialSol_def]
          exact hsp_sub.trans (mul_le_mul_of_nonneg_left hexp_sp (norm_nonneg _))
      _ = (‖u - u₀‖ + ‖attractingInit τ F t₀ u - attractingInit τ F t₀ u₀‖) * E_R := by
          dsimp [E_R]; ring
      _ ≤ ((ε / 6) / E_R + (ε / 6) / E_R) * E_R :=
          mul_le_mul_of_nonneg_right (add_le_add hu_norm_lt.le hinit_lt.le) hE_pos.le
      _ = ε / 3 := by field_simp [hE_pos.ne']; ring
  have hle1 : attractionConst τ F t₀ u ≤ attractionConst τ F t₀ u₀ + ε / 3 := by
    refine csSup_le ⟨_, ⟨t₀, le_rfl, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    by_cases htR : t ≤ t₀ + R
    · linarith [(abs_sub_le_iff.mp (hcore t ⟨ht, htR⟩)).1,
        norm_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF hsmall t₀ u₀ ht]
    · push Not at htR
      linarith [htail u hu1 t htR.le, attractionConst_nonneg hτ hF hsmall t₀ u₀]
  have hle2 : attractionConst τ F t₀ u₀ ≤ attractionConst τ F t₀ u + ε / 3 := by
    refine csSup_le ⟨_, ⟨t₀, le_rfl, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    by_cases htR : t ≤ t₀ + R
    · linarith [(abs_sub_le_iff.mp (hcore t ⟨ht, htR⟩)).2,
        norm_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF hsmall t₀ u ht]
    · push Not at htR
      linarith [htail u₀ hu01 t htR.le, attractionConst_nonneg hτ hF hsmall t₀ u]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end ExponentialAttraction

/-! ### 2. Banach Inertial Manifold of Special Solutions -/
section InertialManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fiber at time `t` of the Banach inertial manifold of special solutions in `C(Icc (-τ) 0, E)`. -/
@[expose] noncomputable def inertialManifoldSlice (τ : ℝ) (F : ℝ × H[τ, E] → E) (t : ℝ) :
    Set H[τ, E] := range fun y₀ : E ↦ historySlice τ (specialSol τ F t y₀) t

@[simp] theorem mem_inertialManifoldSlice {τ : ℝ} {F : ℝ × H[τ, E] → E} {t : ℝ} {u : H[τ, E]} :
    u ∈ inertialManifoldSlice τ F t ↔
      ∃ y₀ : E, historySlice τ (specialSol τ F t y₀) t = u := Iff.rfl

variable [CompleteSpace E]
/-- Homeomorphism between the phase space `E` and `ODE.inertialManifoldSlice τ F t`, with forward
map `y₀ ↦ [specialSol τ F t y₀]_t` and inverse `u ↦ u(0)`. -/
noncomputable def inertialManifoldHomeomorph {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1) (t : ℝ) :
    E ≃ₜ inertialManifoldSlice τ F t where
  toFun y₀ := ⟨historySlice τ (specialSol τ F t y₀) t, ⟨y₀, rfl⟩⟩
  invFun u := u.1 (zPt hτ.le)
  left_inv y₀ := by
    simp [historySlice_apply_of_continuous (continuous_specialSol hτ hF hsmall t y₀)]
  right_inv := by
    rintro ⟨u, y₀, rfl⟩; ext s
    have h0 : historySlice τ (specialSol τ F t y₀) t (zPt hτ.le) = y₀ := by
      simp [historySlice_apply_of_continuous (continuous_specialSol hτ hF hsmall t y₀)]
    simp [h0]
  continuous_toFun := Continuous.subtype_mk
    ((LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (|smallDelayCharRoot K τ| * τ),
      (Real.exp_pos _).le⟩) fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        change ‖historySlice τ (specialSol τ F t x) t - historySlice τ (specialSol τ F t y) t‖ ≤
          Real.exp (|smallDelayCharRoot K τ| * τ) * ‖x - y‖
        rw [mul_comm]
        simpa using norm_historySlice_specialSol_sub_le hτ hF hsmall le_rfl x y).continuous) _
  continuous_invFun :=
    (ContinuousMap.evalCLM (R := ℝ) (zPt hτ.le)).continuous.comp continuous_subtype_val

/-- Forward invariance of the inertial manifold fiber under `ODE.nonautRetardedSol`. -/
theorem historySlice_nonautRetardedSol_mem_inertialManifoldSlice {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) {t₀ t : ℝ} (ht : t₀ ≤ t) {u : H[τ, E]}
    (hu : u ∈ inertialManifoldSlice τ F t₀) :
    historySlice τ (nonautRetardedSol τ F t₀ u) t ∈ inertialManifoldSlice τ F t := by
  rcases hu with ⟨y₀, rfl⟩
  refine ⟨specialSol τ F t₀ y₀ t, ?_⟩
  dsimp only; rw [specialSol_trans hτ hF hsmall t₀ t y₀]
  have heq := specialSol_eqOn_nonautRetardedSol hτ hF hsmall t₀ y₀
  have hsp_c := continuous_specialSol hτ hF hsmall t₀ y₀
  have hfl_c := continuous_nonautRetardedSol hτ.le (hF.isWeaklyNonlinear_Ici t₀)
    (historySlice τ (specialSol τ F t₀ y₀) t₀)
  ext s
  rw [historySlice_apply_of_continuous hsp_c, historySlice_apply_of_continuous hfl_c]
  exact heq (show t₀ - τ ≤ t + s.1 by linarith [s.2.1])

/-- Slice-level exponential attraction to `ODE.inertialManifoldSlice` for `t ≥ t₀ + τ`. -/
theorem norm_historySlice_nonautRetardedSol_sub_attractingSpecialSol_le {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (u : H[τ, E]) {t : ℝ} (ht : t₀ + τ ≤ t) :
    historySlice τ (attractingSpecialSol τ F t₀ u) t ∈ inertialManifoldSlice τ F t ∧
      ‖historySlice τ (nonautRetardedSol τ F t₀ u) t -
          historySlice τ (attractingSpecialSol τ F t₀ u) t‖ ≤
        Real.exp 1 * attractionConst τ F t₀ u * Real.exp (-t / τ) := by
  refine ⟨⟨attractingSpecialSol τ F t₀ u t, ?_⟩, ?_⟩
  · dsimp only
    rw [attractingSpecialSol_def, specialSol_trans hτ hF hsmall t₀ t (attractingInit τ F t₀ u)]
  · have hy_c := continuous_nonautRetardedSol hτ.le (hF.isWeaklyNonlinear_Ici t₀) u
    have hz_c : Continuous (attractingSpecialSol τ F t₀ u) := by
      rw [attractingSpecialSol_def]; exact continuous_specialSol hτ hF hsmall t₀ _
    rw [← historySlice_sub_of_continuousOn hy_c.continuousOn hz_c.continuousOn]
    have hC_nn := attractionConst_nonneg hτ hF hsmall t₀ u
    refine norm_historySlice_le_of_continuousOn (by positivity)
      (hy_c.sub hz_c).continuousOn fun s hs ↦ ?_
    have hbd := norm_nonautRetardedSol_sub_attractingSpecialSol_le hτ hF hsmall t₀ u
      (by linarith [hs.1] : t₀ ≤ s)
    have hm := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-s / τ)).le
    rw [mul_comm (Real.exp (s / τ)), mul_assoc, ← Real.exp_add,
      show s / τ + -s / τ = 0 by ring, Real.exp_zero, mul_one] at hm
    refine hm.trans ?_
    have hexp : Real.exp (-s / τ) ≤ Real.exp 1 * Real.exp (-t / τ) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      calc -s / τ ≤ (τ - t) / τ := div_le_div_of_nonneg_right (by linarith [hs.1]) hτ.le
        _ = 1 + -t / τ := by field_simp [hτ.ne']; ring
    calc attractionConst τ F t₀ u * Real.exp (-s / τ)
        ≤ attractionConst τ F t₀ u * (Real.exp 1 * Real.exp (-t / τ)) :=
          mul_le_mul_of_nonneg_left hexp hC_nn
      _ = Real.exp 1 * attractionConst τ F t₀ u * Real.exp (-t / τ) := by ring

end InertialManifold

/-! ### 3. Global `C^1` Smoothness and Invertibility of Special Solutions -/

section SmoothSpecialFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
private lemma norm_fderiv_snd_le_of_lip {τ K A : ℝ} {F : ℝ × H[τ, E] → E}
    (hF_wn : IsBoundedWeaklyNonlinearWith K A F) (p : ℝ × H[τ, E]) :
    ‖fderiv ℝ (fun w ↦ F (p.1, w)) p.2‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ (C := ⟨K, hF_wn.pos.le⟩)
    (LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hF_wn.lip p.1 u v)

private lemma norm_specialSol_sub_le_abs {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (t₀ : ℝ) (y₁ y₂ : E) (s : ℝ) :
    ‖specialSol τ F t₀ y₁ s - specialSol τ F t₀ y₂ s‖ ≤
      (‖y₁ - y₂‖ * Real.exp (|smallDelayCharRoot K τ| * τ)) *
        Real.exp (|smallDelayCharRoot K τ| * |s - t₀|) := by
  let μ := |smallDelayCharRoot K τ|
  have hKμ : K ≤ μ := (lt_abs_smallDelayCharRoot hF.pos hτ hsmall).le
  rcases le_total s t₀ with hs | hs
  · have habs : |s - t₀| = t₀ - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs)]
    refine (norm_specialSol_sub_le_of_le hτ hF hsmall hs y₁ y₂).trans ?_
    rw [habs, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_nonneg (abs_nonneg (smallDelayCharRoot K τ)) hτ.le]))
      (norm_nonneg _)
  · have habs : |s - t₀| = s - t₀ := abs_of_nonneg (sub_nonneg.mpr hs)
    refine (norm_specialSol_sub_le_of_ge hτ hF hsmall hs y₁ y₂).trans ?_
    rw [habs, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hKμ (sub_nonneg.mpr hs)]))
      (norm_nonneg _)

private lemma norm_historySlice_specialSol_sub_le_abs {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (t₀ : ℝ) (y₁ y₂ : E) (s : ℝ) :
    ‖historySlice τ (specialSol τ F t₀ y₁) s - historySlice τ (specialSol τ F t₀ y₂) s‖ ≤
      (‖y₁ - y₂‖ * Real.exp (2 * |smallDelayCharRoot K τ| * τ)) *
        Real.exp (|smallDelayCharRoot K τ| * |s - t₀|) := by
  let z₁ := specialSol τ F t₀ y₁; let z₂ := specialSol τ F t₀ y₂
  have hz₁c := continuous_specialSol hτ hF hsmall t₀ y₁
  have hz₂c := continuous_specialSol hτ hF hsmall t₀ y₂
  rw [← historySlice_sub_of_continuousOn hz₁c.continuousOn hz₂c.continuousOn]
  let μ := |smallDelayCharRoot K τ|
  refine norm_historySlice_le_of_continuousOn (by positivity)
    (hz₁c.sub hz₂c).continuousOn fun q hq ↦ ?_
  have htri : |q - t₀| ≤ |s - t₀| + τ := by
    have h1 : |q - t₀| ≤ |q - s| + |s - t₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (q - s) (s - t₀)
    have hqs : |q - s| ≤ τ := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
    linarith
  refine (norm_specialSol_sub_le_abs hτ hF hsmall t₀ y₁ y₂ q).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by have : 0 ≤ μ := abs_nonneg _; nlinarith)) (norm_nonneg _)

private lemma midpoint_rate_lt_one {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hsmall : K * τ * Real.exp 1 < 1) :
    let μ := |smallDelayCharRoot K τ|
    let β := (μ + 1 / τ) / 2
    μ < β ∧ β < 1 / τ ∧ 0 < β ∧ (K / β) * Real.exp (β * τ) < 1 := by
  intro μ β
  have hμ_lt : μ < 1 / τ := abs_smallDelayCharRoot_lt_one_div hK hτ hsmall
  have hμ_pos : 0 < μ := abs_pos.mpr (smallDelayCharRoot_neg hK hτ hsmall).ne
  have h1 : μ < β := by dsimp [β]; linarith
  have h2 : β < 1 / τ := by dsimp [β]; linarith
  have h3 : 0 < β := hμ_pos.trans h1
  refine ⟨h1, h2, h3, ?_⟩
  have hconv := convexOn_exp.2 (mem_univ (μ * τ)) (mem_univ 1)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) • (μ * τ) + (1 / 2 : ℝ) • 1 = β * τ := by
    change (1 / 2 : ℝ) * (μ * τ) + (1 / 2 : ℝ) * 1 = ((μ + 1 / τ) / 2) * τ
    field_simp [hτ.ne']
  rw [harg] at hconv
  have hconv' : Real.exp (β * τ) ≤ 1 / 2 * Real.exp (μ * τ) + 1 / 2 * Real.exp 1 := hconv
  have hKe : K * Real.exp 1 < 1 / τ := (lt_div_iff₀ hτ).mpr (by linarith)
  have hKμ : K * Real.exp (μ * τ) = μ := (abs_smallDelayCharRoot_eq hK hτ hsmall).symm
  have hKβ : K * Real.exp (β * τ) < β := calc
    K * Real.exp (β * τ) ≤ K * (1 / 2 * Real.exp (μ * τ) + 1 / 2 * Real.exp 1) :=
      mul_le_mul_of_nonneg_left hconv' hK.le
    _ = 1 / 2 * (K * Real.exp (μ * τ)) + 1 / 2 * (K * Real.exp 1) := by ring
    _ = 1 / 2 * μ + 1 / 2 * (K * Real.exp 1) := by rw [hKμ]
    _ < 1 / 2 * μ + 1 / 2 * (1 / τ) := by linarith
    _ = β := by dsimp [β]; ring
  calc (K / β) * Real.exp (β * τ) = (K * Real.exp (β * τ)) / β := div_mul_eq_mul_div _ _ _
    _ < β / β := div_lt_div_of_pos_right hKβ h3
    _ = 1 := div_self h3.ne'

private noncomputable def linSpecialField (τ : ℝ) (F : ℝ × H[τ, E] → E) (t₀ : ℝ) (y₀ : E)
    (p : ℝ × H[τ, E]) : E :=
  fderiv ℝ (fun w ↦ F (p.1, w)) (historySlice τ (specialSol τ F t₀ y₀) p.1) p.2

private lemma isBoundedWeaklyNonlinearWith_linSpecialField {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF_wn : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hF_cd : IsContDiffBoundedSnd 1 univ F)
    (t₀ : ℝ) (y₀ : E) :
    IsBoundedWeaklyNonlinearWith K 0 (linSpecialField τ F t₀ y₀) := by
  have hy_c := continuous_specialSol hτ hF_wn hsmall t₀ y₀
  have hdf_c : Continuous (fun p : ℝ × H[τ, E] ↦ fderiv ℝ (fun w ↦ F (p.1, w)) p.2) :=
    continuousOn_univ.mp (hF_cd.continuousOn_fderiv_snd (fun _ _ ↦ isOpen_univ) le_rfl)
  have hA_c : Continuous (fun s : ℝ ↦
      fderiv ℝ (fun w ↦ F (s, w)) (historySlice τ (specialSol τ F t₀ y₀) s)) :=
    hdf_c.comp (continuous_id.prodMk (continuous_historySlice hy_c))
  rw [isBoundedWeaklyNonlinearWith_iff]
  refine ⟨hF_wn.pos, le_rfl,
    isBoundedBilinearMap_apply.continuous.comp ((hA_c.comp continuous_fst).prodMk continuous_snd),
    fun _ ↦ by simp [linSpecialField], fun s u v ↦ ?_⟩
  simp only [linSpecialField, ← map_sub]
  exact ((fderiv ℝ (fun w ↦ F (s, w)) _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (norm_fderiv_snd_le_of_lip hF_wn (s, historySlice τ (specialSol τ F t₀ y₀) s))
      (norm_nonneg _))

private lemma specialSol_linSpecialField_zero {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF_wn : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hF_cd : IsContDiffBoundedSnd 1 univ F)
    (t₀ : ℝ) (y₀ : E) :
    specialSol τ (linSpecialField τ F t₀ y₀) t₀ 0 = fun _ ↦ 0 := by
  have hL := isBoundedWeaklyNonlinearWith_linSpecialField hτ hF_wn hsmall hF_cd t₀ y₀
  refine (eq_specialSol_of_isSpecialSol hτ hL hsmall (t₀ := t₀) (y₀ := 0)
    (z := fun _ ↦ 0) ?_ rfl).symm
  rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff]
  refine ⟨hτ, ⟨hτ.le, continuous_const, fun s ↦ ?_⟩, 0, le_rfl, fun _ ↦ by simp⟩
  have hsl0 : historySlice τ (fun _ ↦ (0 : E)) s = 0 := by
    ext θ; simp [historySlice_apply_of_continuous continuous_const]
  simpa [linSpecialField, hsl0] using hasDerivAt_const s (0 : E)

private noncomputable def linSpecialFlowCLM {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF_wn : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hF_cd : IsContDiffBoundedSnd 1 univ F)
    (t₀ : ℝ) (y₀ : E) (t : ℝ) : E →L[ℝ] E :=
  let hL := isBoundedWeaklyNonlinearWith_linSpecialField hτ hF_wn hsmall hF_cd t₀ y₀
  LinearMap.mkContinuous
    { toFun := fun v ↦ specialSol τ (linSpecialField τ F t₀ y₀) t₀ v t
      map_add' := fun v₁ v₂ ↦ by
        let w₁ := specialSol τ (linSpecialField τ F t₀ y₀) t₀ v₁
        let w₂ := specialSol τ (linSpecialField τ F t₀ y₀) t₀ v₂
        have hsp₁ := isSpecialSol_specialSol hτ hL hsmall t₀ v₁
        have hsp₂ := isSpecialSol_specialSol hτ hL hsmall t₀ v₂
        rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff] at hsp₁ hsp₂
        obtain ⟨_, ⟨_, hw₁c, hw₁d⟩, C₁, hC₁, hbd₁⟩ := hsp₁
        obtain ⟨_, ⟨_, hw₂c, hw₂d⟩, C₂, hC₂, hbd₂⟩ := hsp₂
        have hsum_sp : IsSpecialSol τ (linSpecialField τ F t₀ y₀) (w₁ + w₂) := by
          rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff]
          refine ⟨hτ, ⟨hτ.le, hw₁c.add hw₂c, fun s ↦ ?_⟩, C₁ + C₂, add_nonneg hC₁ hC₂, fun s ↦ ?_⟩
          · refine (hw₁d s).add (hw₂d s) |>.congr_deriv ?_
            rw [historySlice_add_of_continuousOn hw₁c.continuousOn hw₂c.continuousOn]
            simp [linSpecialField, map_add]
          · calc Real.exp (-|s| / τ) * ‖(w₁ + w₂) s‖
                ≤ Real.exp (-|s| / τ) * (‖w₁ s‖ + ‖w₂ s‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
              _ ≤ C₁ + C₂ := by rw [mul_add]; exact add_le_add (hbd₁ s) (hbd₂ s)
        exact congrFun (eq_specialSol_of_isSpecialSol hτ hL hsmall (t₀ := t₀) (y₀ := v₁ + v₂)
          hsum_sp (by simp [w₁, w₂])).symm t
      map_smul' := fun c v ↦ by
        let w := specialSol τ (linSpecialField τ F t₀ y₀) t₀ v
        have hsp := isSpecialSol_specialSol hτ hL hsmall t₀ v
        rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff] at hsp
        obtain ⟨_, ⟨_, hwc, hwd⟩, C₁, hC₁, hbd⟩ := hsp
        have hsm_sp : IsSpecialSol τ (linSpecialField τ F t₀ y₀) (c • w) := by
          rw [isSpecialSol_iff, isAllTimeNonautRetardedSol_iff]
          refine ⟨hτ, ⟨hτ.le, continuous_const.smul hwc, fun s ↦ ?_⟩, |c| * C₁,
            mul_nonneg (abs_nonneg c) hC₁, fun s ↦ ?_⟩
          · refine (hwd s).const_smul c |>.congr_deriv ?_
            rw [historySlice_smul_of_continuousOn c hwc.continuousOn]; simp [linSpecialField]
          · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
            calc Real.exp (-|s| / τ) * (|c| * ‖w s‖)
                = |c| * (Real.exp (-|s| / τ) * ‖w s‖) := by ring
              _ ≤ |c| * C₁ := mul_le_mul_of_nonneg_left (hbd s) (abs_nonneg c)
        simpa using congrFun (eq_specialSol_of_isSpecialSol hτ hL hsmall (t₀ := t₀) (y₀ := c • v)
          hsm_sp (by simp [w])).symm t }
    (Real.exp (|smallDelayCharRoot K τ| * τ + |smallDelayCharRoot K τ| * |t - t₀|))
    (fun v ↦ by
      have hb := norm_specialSol_sub_le_abs hτ hL hsmall t₀ v 0 t
      rw [specialSol_linSpecialField_zero hτ hF_wn hsmall hF_cd t₀ y₀, sub_zero, sub_zero] at hb
      exact hb.trans_eq (by rw [mul_assoc, ← Real.exp_add, mul_comm]))

omit [CompleteSpace E] in
private lemma beta_volterra_bound {τ K β C_err : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    (hβ : 0 < β) (hqβ : (K / β) * Real.exp (β * τ) < 1) (hCerr : 0 ≤ C_err)
    (t₀ : ℝ) {r : ℝ → E} (hr_c : Continuous r)
    (hr_growth : ∃ B ≥ 0, ∀ s : ℝ, Real.exp (-β * |s - t₀|) * ‖r s‖ ≤ B)
    {G_lin : ℝ → E} {E_rem : ℝ → E} (hG_c : Continuous G_lin) (hE_c : Continuous E_rem)
    (hr_int : ∀ s : ℝ, r s = ∫ ξ in t₀..s, (G_lin ξ + E_rem ξ))
    (hG_bd : ∀ ξ : ℝ, ‖G_lin ξ‖ ≤ K * ‖historySlice τ r ξ‖)
    (hE_bd : ∀ ξ : ℝ, ‖E_rem ξ‖ ≤ C_err * Real.exp (β * |ξ - t₀|)) (s : ℝ) :
    ‖r s‖ ≤ (C_err / (β * (1 - (K / β) * Real.exp (β * τ)))) * Real.exp (β * |s - t₀|) := by
  obtain ⟨B, hB, hbdB⟩ := hr_growth
  let g : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ Real.exp (-β * |x - t₀|) • r x)
    ((Real.continuous_exp.comp
      ((continuous_abs.comp (continuous_id.sub continuous_const)).const_mul (-β))).smul hr_c)
    B (fun x ↦ by simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hbdB x)
  have hrg (x : ℝ) : ‖r x‖ ≤ ‖g‖ * Real.exp (β * |x - t₀|) := by
    have hx := g.norm_coe_le_norm x; dsimp [g] at hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    have hm := mul_le_mul_of_nonneg_right hx (Real.exp_pos (β * |x - t₀|)).le
    rwa [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
      show -β * |x - t₀| + β * |x - t₀| = 0 by ring, Real.exp_zero, mul_one] at hm
  have hsl_r (ξ : ℝ) :
      ‖historySlice τ r ξ‖ ≤ Real.exp (β * τ) * ‖g‖ * Real.exp (β * |ξ - t₀|) := by
    refine norm_historySlice_le_of_continuousOn (by positivity) hr_c.continuousOn fun q hq ↦ ?_
    have htri : |q - t₀| ≤ |ξ - t₀| + τ := by
      have h1 : |q - t₀| ≤ |q - ξ| + |ξ - t₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q - ξ) (ξ - t₀)
      have hqξ : |q - ξ| ≤ τ := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      linarith
    calc ‖r q‖ ≤ ‖g‖ * Real.exp (β * |q - t₀|) := hrg q
      _ ≤ ‖g‖ * Real.exp (β * (|ξ - t₀| + τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg g)
      _ = Real.exp (β * τ) * ‖g‖ * Real.exp (β * |ξ - t₀|) := by rw [mul_add, Real.exp_add]; ring
  let M_tot := K * Real.exp (β * τ) * ‖g‖ + C_err
  have hM_nn : 0 ≤ M_tot := by dsimp [M_tot]; positivity
  have hint_all (x : ℝ) : ‖r x‖ ≤ (M_tot / β) * Real.exp (β * |x - t₀|) := by
    rw [hr_int x]
    have hsum_c : Continuous fun ξ ↦ G_lin ξ + E_rem ξ := hG_c.add hE_c
    have hpt (ξ : ℝ) : ‖G_lin ξ + E_rem ξ‖ ≤ M_tot * Real.exp (β * |ξ - t₀|) := calc
      ‖G_lin ξ + E_rem ξ‖ ≤ ‖G_lin ξ‖ + ‖E_rem ξ‖ := norm_add_le _ _
      _ ≤ K * (Real.exp (β * τ) * ‖g‖ * Real.exp (β * |ξ - t₀|)) +
            C_err * Real.exp (β * |ξ - t₀|) :=
          add_le_add ((hG_bd ξ).trans (mul_le_mul_of_nonneg_left (hsl_r ξ) hK.le)) (hE_bd ξ)
      _ = M_tot * Real.exp (β * |ξ - t₀|) := by dsimp [M_tot]; ring
    rcases le_total t₀ x with hx | hx
    · have hc_pos : Continuous fun ξ ↦ M_tot * Real.exp (β * (ξ - t₀)) := by fun_prop
      have h1 : ‖∫ ξ in t₀..x, (G_lin ξ + E_rem ξ)‖ ≤
          ∫ ξ in t₀..x, M_tot * Real.exp (β * (ξ - t₀)) :=
        (intervalIntegral.norm_integral_le_integral_norm hx).trans
          (intervalIntegral.integral_mono_on hx (hsum_c.norm.intervalIntegrable _ _)
            (hc_pos.intervalIntegrable _ _) fun ξ hξ ↦ by
              simpa [abs_of_nonneg (sub_nonneg.mpr hξ.1)] using hpt ξ)
      have hd : ∀ ξ ∈ uIcc t₀ x, HasDerivAt (fun z ↦ (M_tot / β) * Real.exp (β * (z - t₀)))
          (M_tot * Real.exp (β * (ξ - t₀))) ξ := fun ξ _ ↦ by
        have hlin : HasDerivAt (fun z ↦ β * (z - t₀)) β ξ := by
          simpa using ((hasDerivAt_id' ξ).sub_const t₀).const_mul β
        refine (hlin.exp.const_mul (M_tot / β)).congr_deriv ?_; field_simp [hβ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_pos.intervalIntegrable _ _)] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hx)]; exact h1.trans (sub_le_self _ (by positivity))
    · rw [intervalIntegral.integral_symm x t₀, norm_neg]
      have hc_neg : Continuous fun ξ ↦ M_tot * Real.exp (β * (t₀ - ξ)) := by fun_prop
      have h1 : ‖∫ ξ in x..t₀, (G_lin ξ + E_rem ξ)‖ ≤
          ∫ ξ in x..t₀, M_tot * Real.exp (β * (t₀ - ξ)) :=
        (intervalIntegral.norm_integral_le_integral_norm hx).trans
          (intervalIntegral.integral_mono_on hx (hsum_c.norm.intervalIntegrable _ _)
            (hc_neg.intervalIntegrable _ _) fun ξ hξ ↦ by
              have habs : |ξ - t₀| = t₀ - ξ := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.2)]
              simpa [habs] using hpt ξ)
      have hd : ∀ ξ ∈ uIcc x t₀, HasDerivAt (fun z ↦ -(M_tot / β) * Real.exp (β * (t₀ - z)))
          (M_tot * Real.exp (β * (t₀ - ξ))) ξ := fun ξ _ ↦ by
        have hlin : HasDerivAt (fun z ↦ β * (t₀ - z)) (-β) ξ := by
          simpa using ((hasDerivAt_const ξ t₀).sub (hasDerivAt_id' ξ)).const_mul β
        refine (hlin.exp.const_mul (-(M_tot / β))).congr_deriv ?_; field_simp [hβ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_neg.intervalIntegrable _ _)] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]; refine h1.trans ?_
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [div_nonneg hM_nn hβ.le]
  have hg_le : ‖g‖ ≤ M_tot / β := by
    refine (BoundedContinuousFunction.norm_le (div_nonneg hM_nn hβ.le)).mpr fun x ↦ ?_
    dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hint_all x) (Real.exp_pos (-β * |x - t₀|)).le).trans_eq ?_
    calc Real.exp (-β * |x - t₀|) * ((M_tot / β) * Real.exp (β * |x - t₀|))
        = (M_tot / β) * (Real.exp (-β * |x - t₀|) * Real.exp (β * |x - t₀|)) := by ring
      _ = M_tot / β := by
          rw [← Real.exp_add, show -β * |x - t₀| + β * |x - t₀| = 0 by ring, Real.exp_zero, mul_one]
  have hg_final : ‖g‖ ≤ C_err / (β * (1 - (K / β) * Real.exp (β * τ))) := by
    have hsplit : M_tot / β = ((K / β) * Real.exp (β * τ)) * ‖g‖ + C_err / β := by
      dsimp [M_tot]; field_simp [hβ.ne']
    rw [hsplit] at hg_le
    rw [← div_div, le_div_iff₀' (sub_pos.mpr hqβ)]; linarith
  exact (hrg s).trans (mul_le_mul_of_nonneg_right hg_final (Real.exp_pos _).le)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exp_sub_growth_bound {μ β C t₀ : ℝ} {r : ℝ → E} (hμβ : μ < β) (hC : 0 ≤ C)
    (hr : ∀ s : ℝ, ‖r s‖ ≤ C * Real.exp (μ * |s - t₀|)) :
    ∃ B ≥ 0, ∀ s : ℝ, Real.exp (-β * |s - t₀|) * ‖r s‖ ≤ B := by
  refine ⟨C, hC, fun s ↦ ?_⟩
  have hexp : Real.exp (-β * |s - t₀|) * Real.exp (μ * |s - t₀|) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; have := abs_nonneg (s - t₀); nlinarith
  calc Real.exp (-β * |s - t₀|) * ‖r s‖
      ≤ C * (Real.exp (-β * |s - t₀|) * Real.exp (μ * |s - t₀|)) :=
        (mul_le_mul_of_nonneg_left (hr s) (Real.exp_pos _).le).trans_eq (by ring)
    _ ≤ C := by simpa using mul_le_mul_of_nonneg_left hexp hC

private lemma hasFDerivAt_specialSol_of_c1 {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF_wn : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hF_cd : IsContDiffBoundedSnd 1 univ F)
    (t₀ : ℝ) (y₀ : E) (t : ℝ) :
    HasFDerivAt (fun x ↦ specialSol τ F t₀ x t)
      (linSpecialFlowCLM hτ hF_wn hsmall hF_cd t₀ y₀ t) y₀ := by
  obtain ⟨hμβ, _, hβ_pos, hqβ⟩ := midpoint_rate_lt_one hF_wn.pos hτ hsmall
  let μ := |smallDelayCharRoot K τ|; let β := (μ + 1 / τ) / 2
  have hL := isBoundedWeaklyNonlinearWith_linSpecialField hτ hF_wn hsmall hF_cd t₀ y₀
  have hF_open := isContDiffBoundedSnd_univ_iff.mp hF_cd
  have hdf_c : Continuous (fun p : ℝ × H[τ, E] ↦ fderiv ℝ (fun w ↦ F (p.1, w)) p.2) :=
    continuousOn_univ.mp (hF_cd.continuousOn_fderiv_snd (fun _ _ ↦ isOpen_univ) le_rfl)
  let y_base := specialSol τ F t₀ y₀; have hy_base_c := continuous_specialSol hτ hF_wn hsmall t₀ y₀
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  let Den := β * (1 - (K / β) * Real.exp (β * τ))
  have hDen : 0 < Den := mul_pos hβ_pos (sub_pos.mpr hqβ)
  let c₀ := (c * Den) / Real.exp (β * |t - t₀|)
  have hc₀ : 0 < c₀ := div_pos (mul_pos hc hDen) (Real.exp_pos _)
  let C_sl := Real.exp (2 * μ * τ); have hCsl_pos : 0 < C_sl := Real.exp_pos _
  let δ_gap := β - μ; have hδ_gap : 0 < δ_gap := sub_pos.mpr hμβ
  obtain ⟨R, _, htail_lt⟩ :=
    exists_exp_tail_cutoff (by have := hF_wn.pos; positivity : 0 ≤ 2 * K * C_sl) hc₀ hδ_gap
  have hcomp : IsCompact ((fun ξ : ℝ ↦ (ξ, historySlice τ y_base ξ)) '' Icc (t₀ - R) (t₀ + R)) :=
    isCompact_Icc.image (continuous_id.prodMk (continuous_historySlice hy_base_c))
  let η_uc := c₀ / C_sl; have hη_uc : 0 < η_uc := div_pos hc₀ hCsl_pos
  obtain ⟨δ₁, hδ₁, hd_uc⟩ := exists_uniform_ball_of_isCompact hcomp hdf_c hη_uc
  let δ_v := δ₁ / (C_sl * Real.exp (μ * R))
  filter_upwards [ball_mem_nhds y₀ (show 0 < δ_v by dsimp [δ_v]; positivity)] with y₁ hy₁
  let v := y₁ - y₀; have hv_lt : ‖v‖ < δ_v := by simpa [v, dist_eq_norm] using mem_ball.mp hy₁
  let y_v := specialSol τ F t₀ y₁; let w_v := specialSol τ (linSpecialField τ F t₀ y₀) t₀ v
  let r : ℝ → E := y_v - y_base - w_v
  have hy_vc := continuous_specialSol hτ hF_wn hsmall t₀ y₁
  have hw_vc := continuous_specialSol hτ hL hsmall t₀ v
  have hr_c : Continuous r := (hy_vc.sub hy_base_c).sub hw_vc
  have hr_growth := exp_sub_growth_bound hμβ (by positivity : 0 ≤ 2 * ‖v‖ * Real.exp (μ * τ))
    (r := r) (t₀ := t₀) fun s ↦ by
      have h1 := norm_specialSol_sub_le_abs hτ hF_wn hsmall t₀ y₁ y₀ s
      have h2 := norm_specialSol_sub_le_abs hτ hL hsmall t₀ v 0 s
      rw [specialSol_linSpecialField_zero hτ hF_wn hsmall hF_cd t₀ y₀, sub_zero, sub_zero] at h2
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [v]; ring)
  let G_lin (ξ : ℝ) : E := linSpecialField τ F t₀ y₀ (ξ, historySlice τ r ξ)
  let E_rem (ξ : ℝ) : E := F (ξ, historySlice τ y_v ξ) - F (ξ, historySlice τ y_base ξ) -
    linSpecialField τ F t₀ y₀ (ξ, historySlice τ y_v ξ - historySlice τ y_base ξ)
  have hG_c : Continuous G_lin :=
    hL.continuous.comp (continuous_id.prodMk (continuous_historySlice hr_c))
  have hE_c : Continuous E_rem :=
    ((hF_wn.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_vc))).sub
      (hF_wn.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_base_c)))).sub
      (hL.continuous.comp (continuous_id.prodMk
        ((continuous_historySlice hy_vc).sub (continuous_historySlice hy_base_c))))
  have hr_int (s : ℝ) : r s = ∫ ξ in t₀..s, (G_lin ξ + E_rem ξ) := by
    have hi1 := specialSol_eq_integral hτ hF_wn hsmall t₀ y₁ s
    have hi2 := specialSol_eq_integral hτ hF_wn hsmall t₀ y₀ s
    have hi3 := specialSol_eq_integral hτ hL hsmall t₀ v s
    have hF1c : Continuous fun ξ ↦ F (ξ, historySlice τ y_v ξ) :=
      hF_wn.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_vc))
    have hF2c : Continuous fun ξ ↦ F (ξ, historySlice τ y_base ξ) :=
      hF_wn.continuous.comp (continuous_id.prodMk (continuous_historySlice hy_base_c))
    have hF3c : Continuous fun ξ ↦ linSpecialField τ F t₀ y₀ (ξ, historySlice τ w_v ξ) :=
      hL.continuous.comp (continuous_id.prodMk (continuous_historySlice hw_vc))
    have hF12c : Continuous fun ξ ↦ F (ξ, historySlice τ y_v ξ) - F (ξ, historySlice τ y_base ξ) :=
      Continuous.sub hF1c hF2c
    have hlin_sum (ξ : ℝ) : G_lin ξ + E_rem ξ =
        F (ξ, historySlice τ y_v ξ) - F (ξ, historySlice τ y_base ξ) -
          linSpecialField τ F t₀ y₀ (ξ, historySlice τ w_v ξ) := by
      dsimp only [G_lin, E_rem, r]
      rw [historySlice_sub_of_continuousOn (hy_vc.sub hy_base_c).continuousOn hw_vc.continuousOn,
        historySlice_sub_of_continuousOn hy_vc.continuousOn hy_base_c.continuousOn]
      simp only [linSpecialField, map_sub]; abel
    simp_rw [hlin_sum]
    rw [intervalIntegral.integral_sub (hF12c.intervalIntegrable t₀ s)
        (hF3c.intervalIntegrable t₀ s),
      intervalIntegral.integral_sub (hF1c.intervalIntegrable t₀ s)
        (hF2c.intervalIntegrable t₀ s)]
    simp only [r, y_v, y_base, w_v, Pi.sub_apply]; rw [hi1, hi2, hi3]; dsimp [v]; abel
  have hG_bd (ξ : ℝ) : ‖G_lin ξ‖ ≤ K * ‖historySlice τ r ξ‖ := by
    simpa [G_lin, linSpecialField] using hL.lip ξ (historySlice τ r ξ) 0
  have hE_bd (ξ : ℝ) : ‖E_rem ξ‖ ≤ (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) := by
    have hsl_diff := norm_historySlice_specialSol_sub_le_abs hτ hF_wn hsmall t₀ y₁ y₀ ξ
    by_cases hξR : |ξ - t₀| ≤ R
    · have hξ_mem : ξ ∈ Icc (t₀ - R) (t₀ + R) := by
        rw [abs_le] at hξR; exact ⟨by linarith [hξR.1], by linarith [hξR.2]⟩
      have hsl_lt : ‖historySlice τ y_v ξ - historySlice τ y_base ξ‖ < δ₁ := calc
        ‖historySlice τ y_v ξ - historySlice τ y_base ξ‖
          ≤ (‖v‖ * C_sl) * Real.exp (μ * R) := hsl_diff.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξR (abs_nonneg _))) (by positivity))
        _ = ‖v‖ * (C_sl * Real.exp (μ * R)) := by ring
        _ < δ_v * (C_sl * Real.exp (μ * R)) := mul_lt_mul_of_pos_right hv_lt (by positivity)
        _ = δ₁ := div_mul_cancel₀ _ (by positivity)
      have hseg_bd : ∀ z ∈ segment ℝ (historySlice τ y_base ξ) (historySlice τ y_v ξ),
          ‖fderiv ℝ (fun w ↦ F (ξ, w)) z -
            fderiv ℝ (fun w ↦ F (ξ, w)) (historySlice τ y_base ξ)‖ ≤ η_uc := fun z hz ↦ by
        have hpair : dist (ξ, historySlice τ y_base ξ) (ξ, z) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
          exact (norm_sub_le_of_mem_segment hz).trans_lt hsl_lt
        have hlt := hd_uc (ξ, historySlice τ y_base ξ) ⟨ξ, hξ_mem, rfl⟩ (ξ, z) hpair
        rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
      have hmvt := (convex_segment (𝕜 := ℝ) (historySlice τ y_base ξ)
        (historySlice τ y_v ξ)).norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ ↦ (hF_open.2.1 ξ).differentiable (by simp) z)
        hseg_bd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      dsimp only [E_rem, linSpecialField]; refine hmvt.trans ?_
      have hexp_μβ : Real.exp (μ * |ξ - t₀|) ≤ Real.exp (β * |ξ - t₀|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμβ.le (abs_nonneg _))
      calc η_uc * ‖historySlice τ y_v ξ - historySlice τ y_base ξ‖
          ≤ η_uc * ((‖v‖ * C_sl) * Real.exp (β * |ξ - t₀|)) :=
            mul_le_mul_of_nonneg_left
              (hsl_diff.trans (mul_le_mul_of_nonneg_left hexp_μβ (by positivity))) hη_uc.le
        _ = (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) := by dsimp [η_uc]; field_simp [hCsl_pos.ne']
    · push Not at hξR
      have h2K : ‖E_rem ξ‖ ≤ 2 * K * ‖historySlice τ y_v ξ - historySlice τ y_base ξ‖ := by
        have h1 := hF_wn.lip ξ (historySlice τ y_v ξ) (historySlice τ y_base ξ)
        have h2 := hL.lip ξ (historySlice τ y_v ξ - historySlice τ y_base ξ) 0
        simp only [linSpecialField, map_zero, sub_zero] at h2
        dsimp only [E_rem, linSpecialField]; exact (norm_sub_le _ _).trans (by linarith)
      have hexp_tail : Real.exp (μ * |ξ - t₀|) ≤
          Real.exp (-δ_gap * R) * Real.exp (β * |ξ - t₀|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [δ_gap]; nlinarith)
      calc ‖E_rem ξ‖
          ≤ 2 * K * ((‖v‖ * C_sl) * (Real.exp (-δ_gap * R) * Real.exp (β * |ξ - t₀|))) :=
            h2K.trans (mul_le_mul_of_nonneg_left
              (hsl_diff.trans (mul_le_mul_of_nonneg_left hexp_tail (by positivity)))
              (by have := hF_wn.pos; positivity))
        _ = ((2 * K * C_sl * Real.exp (-δ_gap * R)) * ‖v‖) * Real.exp (β * |ξ - t₀|) := by ring
        _ ≤ (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail_lt.le (norm_nonneg v))
              (Real.exp_pos _).le
  have hres := beta_volterra_bound hτ hF_wn.pos hβ_pos hqβ (mul_nonneg hc₀.le (norm_nonneg v))
    t₀ hr_c hr_growth hG_c hE_c hr_int hG_bd hE_bd t
  change ‖r t‖ ≤ c * ‖v‖; refine hres.trans_eq ?_
  change ((c₀ * ‖v‖) / Den) * Real.exp (β * |t - t₀|) = c * ‖v‖
  dsimp only [c₀]; field_simp [hDen.ne', (Real.exp_pos (β * |t - t₀|)).ne']

private lemma continuous_linSpecialFlowCLM {τ K A : ℝ} (hτ : 0 < τ)
    {F : ℝ × H[τ, E] → E} (hF_wn : IsBoundedWeaklyNonlinearWith K A F)
    (hsmall : K * τ * Real.exp 1 < 1) (hF_cd : IsContDiffBoundedSnd 1 univ F)
    (t₀ t : ℝ) :
    Continuous (fun y₀ : E ↦ linSpecialFlowCLM hτ hF_wn hsmall hF_cd t₀ y₀ t) := by
  obtain ⟨hμβ, _, hβ_pos, hqβ⟩ := midpoint_rate_lt_one hF_wn.pos hτ hsmall
  let μ := |smallDelayCharRoot K τ|; let β := (μ + 1 / τ) / 2
  have hdf_c : Continuous (fun p : ℝ × H[τ, E] ↦ fderiv ℝ (fun w ↦ F (p.1, w)) p.2) :=
    continuousOn_univ.mp (hF_cd.continuousOn_fderiv_snd (fun _ _ ↦ isOpen_univ) le_rfl)
  rw [continuous_iff_continuousAt]; intro y₀; rw [Metric.continuousAt_iff]; intro ε hε
  let Den := β * (1 - (K / β) * Real.exp (β * τ))
  have hDen : 0 < Den := mul_pos hβ_pos (sub_pos.mpr hqβ)
  let c₀ := ((ε / 2) * Den) / Real.exp (β * |t - t₀|)
  have hc₀ : 0 < c₀ := div_pos (mul_pos (half_pos hε) hDen) (Real.exp_pos _)
  let C_sl := Real.exp (2 * μ * τ); have hCsl_pos : 0 < C_sl := Real.exp_pos _
  let δ_gap := β - μ; have hδ_gap : 0 < δ_gap := sub_pos.mpr hμβ
  obtain ⟨R, _, htail_lt⟩ :=
    exists_exp_tail_cutoff (by have := hF_wn.pos; positivity : 0 ≤ 2 * K * C_sl) hc₀ hδ_gap
  let y_base := specialSol τ F t₀ y₀; have hy_base_c := continuous_specialSol hτ hF_wn hsmall t₀ y₀
  have hcomp : IsCompact ((fun ξ : ℝ ↦ (ξ, historySlice τ y_base ξ)) '' Icc (t₀ - R) (t₀ + R)) :=
    isCompact_Icc.image (continuous_id.prodMk (continuous_historySlice hy_base_c))
  let η_uc := c₀ / C_sl; have hη_uc : 0 < η_uc := div_pos hc₀ hCsl_pos
  obtain ⟨δ₁, hδ₁, hd_uc⟩ := exists_uniform_ball_of_isCompact hcomp hdf_c hη_uc
  let δ_y := δ₁ / (C_sl * Real.exp (μ * R))
  refine ⟨δ_y, show 0 < δ_y by dsimp [δ_y]; positivity, fun y₁ hy₁ ↦ ?_⟩
  have hy_lt : ‖y₁ - y₀‖ < δ_y := by rwa [← dist_eq_norm]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_)
    (half_lt_self hε)
  have hL₀ := isBoundedWeaklyNonlinearWith_linSpecialField hτ hF_wn hsmall hF_cd t₀ y₀
  have hL₁ := isBoundedWeaklyNonlinearWith_linSpecialField hτ hF_wn hsmall hF_cd t₀ y₁
  let w₁ := specialSol τ (linSpecialField τ F t₀ y₁) t₀ v
  let w₀ := specialSol τ (linSpecialField τ F t₀ y₀) t₀ v
  let r : ℝ → E := w₁ - w₀
  have hw₁c := continuous_specialSol hτ hL₁ hsmall t₀ v
  have hw₀c := continuous_specialSol hτ hL₀ hsmall t₀ v
  have hr_c : Continuous r := hw₁c.sub hw₀c
  have hr_growth := exp_sub_growth_bound hμβ (by positivity : 0 ≤ 2 * ‖v‖ * Real.exp (μ * τ))
    (r := r) (t₀ := t₀) fun s ↦ by
      have h1 := norm_specialSol_sub_le_abs hτ hL₁ hsmall t₀ v 0 s
      have h2 := norm_specialSol_sub_le_abs hτ hL₀ hsmall t₀ v 0 s
      rw [specialSol_linSpecialField_zero hτ hF_wn hsmall hF_cd t₀ y₁, sub_zero, sub_zero] at h1
      rw [specialSol_linSpecialField_zero hτ hF_wn hsmall hF_cd t₀ y₀, sub_zero, sub_zero] at h2
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  let G_lin (ξ : ℝ) : E := linSpecialField τ F t₀ y₀ (ξ, historySlice τ r ξ)
  let E_rem (ξ : ℝ) : E := linSpecialField τ F t₀ y₁ (ξ, historySlice τ w₁ ξ) -
    linSpecialField τ F t₀ y₀ (ξ, historySlice τ w₁ ξ)
  have hG_c : Continuous G_lin :=
    hL₀.continuous.comp (continuous_id.prodMk (continuous_historySlice hr_c))
  have hE_c : Continuous E_rem :=
    (hL₁.continuous.comp (continuous_id.prodMk (continuous_historySlice hw₁c))).sub
      (hL₀.continuous.comp (continuous_id.prodMk (continuous_historySlice hw₁c)))
  have hr_int (s : ℝ) : r s = ∫ ξ in t₀..s, (G_lin ξ + E_rem ξ) := by
    have hi1 := specialSol_eq_integral hτ hL₁ hsmall t₀ v s
    have hi0 := specialSol_eq_integral hτ hL₀ hsmall t₀ v s
    have hF1c : Continuous fun ξ ↦ linSpecialField τ F t₀ y₁ (ξ, historySlice τ w₁ ξ) :=
      hL₁.continuous.comp (continuous_id.prodMk (continuous_historySlice hw₁c))
    have hF0c : Continuous fun ξ ↦ linSpecialField τ F t₀ y₀ (ξ, historySlice τ w₀ ξ) :=
      hL₀.continuous.comp (continuous_id.prodMk (continuous_historySlice hw₀c))
    have hsum (ξ : ℝ) : G_lin ξ + E_rem ξ =
        linSpecialField τ F t₀ y₁ (ξ, historySlice τ w₁ ξ) -
          linSpecialField τ F t₀ y₀ (ξ, historySlice τ w₀ ξ) := by
      dsimp only [G_lin, E_rem, r]
      rw [historySlice_sub_of_continuousOn hw₁c.continuousOn hw₀c.continuousOn]
      simp only [linSpecialField, map_sub]; abel
    simp_rw [hsum]
    rw [intervalIntegral.integral_sub (hF1c.intervalIntegrable t₀ s) (hF0c.intervalIntegrable t₀ s)]
    simp only [r, w₁, w₀, Pi.sub_apply]; rw [hi1, hi0]; abel
  have hG_bd (ξ : ℝ) : ‖G_lin ξ‖ ≤ K * ‖historySlice τ r ξ‖ := by
    simpa [G_lin, linSpecialField] using hL₀.lip ξ (historySlice τ r ξ) 0
  have hE_bd (ξ : ℝ) : ‖E_rem ξ‖ ≤ (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) := by
    have hw₁_sl : ‖historySlice τ w₁ ξ‖ ≤ (‖v‖ * C_sl) * Real.exp (μ * |ξ - t₀|) := by
      have hb := norm_historySlice_specialSol_sub_le_abs hτ hL₁ hsmall t₀ v 0 ξ
      have hsl0 : historySlice τ (specialSol τ (linSpecialField τ F t₀ y₁) t₀ 0) ξ = 0 := by
        rw [specialSol_linSpecialField_zero hτ hF_wn hsmall hF_cd t₀ y₁]
        ext θ; simp [historySlice_apply_of_continuous continuous_const]
      rwa [hsl0, sub_zero, sub_zero] at hb
    by_cases hξR : |ξ - t₀| ≤ R
    · have hξ_mem : ξ ∈ Icc (t₀ - R) (t₀ + R) := by
        rw [abs_le] at hξR; exact ⟨by linarith [hξR.1], by linarith [hξR.2]⟩
      have hsl_lt : ‖historySlice τ (specialSol τ F t₀ y₁) ξ -
          historySlice τ y_base ξ‖ < δ₁ := calc
        ‖historySlice τ (specialSol τ F t₀ y₁) ξ - historySlice τ y_base ξ‖
          ≤ (‖y₁ - y₀‖ * C_sl) * Real.exp (μ * R) :=
            (norm_historySlice_specialSol_sub_le_abs hτ hF_wn hsmall t₀ y₁ y₀ ξ).trans
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξR (abs_nonneg _)))
                (by positivity))
        _ = ‖y₁ - y₀‖ * (C_sl * Real.exp (μ * R)) := by ring
        _ < δ_y * (C_sl * Real.exp (μ * R)) := mul_lt_mul_of_pos_right hy_lt (by positivity)
        _ = δ₁ := div_mul_cancel₀ _ (by positivity)
      have hpair : dist (ξ, historySlice τ y_base ξ)
          (ξ, historySlice τ (specialSol τ F t₀ y₁) ξ) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
        exact hsl_lt
      have hop_lt := hd_uc (ξ, historySlice τ y_base ξ) ⟨ξ, hξ_mem, rfl⟩
        (ξ, historySlice τ (specialSol τ F t₀ y₁) ξ) hpair
      rw [dist_comm, dist_eq_norm] at hop_lt
      have hexp_μβ : Real.exp (μ * |ξ - t₀|) ≤ Real.exp (β * |ξ - t₀|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμβ.le (abs_nonneg _))
      dsimp only [E_rem, linSpecialField]; rw [← sub_apply]
      calc ‖(fderiv ℝ (fun w ↦ F (ξ, w)) (historySlice τ (specialSol τ F t₀ y₁) ξ) -
              fderiv ℝ (fun w ↦ F (ξ, w)) (historySlice τ y_base ξ)) (historySlice τ w₁ ξ)‖
          ≤ η_uc * ‖historySlice τ w₁ ξ‖ :=
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hop_lt.le (norm_nonneg _)))
        _ ≤ η_uc * ((‖v‖ * C_sl) * Real.exp (β * |ξ - t₀|)) :=
            mul_le_mul_of_nonneg_left
              (hw₁_sl.trans (mul_le_mul_of_nonneg_left hexp_μβ (by positivity))) hη_uc.le
        _ = (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) := by dsimp [η_uc]; field_simp [hCsl_pos.ne']
    · push Not at hξR
      have h2K : ‖E_rem ξ‖ ≤ 2 * K * ‖historySlice τ w₁ ξ‖ := by
        have h1 := hL₁.lip ξ (historySlice τ w₁ ξ) 0
        have h0 := hL₀.lip ξ (historySlice τ w₁ ξ) 0
        simp only [linSpecialField, map_zero, sub_zero] at h1 h0
        dsimp only [E_rem, linSpecialField]; exact (norm_sub_le _ _).trans (by linarith)
      have hexp_tail : Real.exp (μ * |ξ - t₀|) ≤
          Real.exp (-δ_gap * R) * Real.exp (β * |ξ - t₀|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [δ_gap]; nlinarith)
      calc ‖E_rem ξ‖
          ≤ 2 * K * ((‖v‖ * C_sl) * (Real.exp (-δ_gap * R) * Real.exp (β * |ξ - t₀|))) :=
            h2K.trans (mul_le_mul_of_nonneg_left
              (hw₁_sl.trans (mul_le_mul_of_nonneg_left hexp_tail (by positivity)))
              (by have := hF_wn.pos; positivity))
        _ = ((2 * K * C_sl * Real.exp (-δ_gap * R)) * ‖v‖) * Real.exp (β * |ξ - t₀|) := by ring
        _ ≤ (c₀ * ‖v‖) * Real.exp (β * |ξ - t₀|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail_lt.le (norm_nonneg v))
              (Real.exp_pos _).le
  have hres := beta_volterra_bound hτ hF_wn.pos hβ_pos hqβ (mul_nonneg hc₀.le (norm_nonneg v))
    t₀ hr_c hr_growth hG_c hE_c hr_int hG_bd hE_bd t
  change ‖r t‖ ≤ (ε / 2) * ‖v‖; refine hres.trans_eq ?_
  change ((c₀ * ‖v‖) / Den) * Real.exp (β * |t - t₀|) = (ε / 2) * ‖v‖
  dsimp only [c₀]; field_simp [hDen.ne', (Real.exp_pos (β * |t - t₀|)).ne']

/-- **Global `C^1` smoothness of special solutions**: when `F ∈ C^{0,1}_b(univ, E)` is bounded
weakly nonlinear with constants `(K, A)` satisfying `K * τ * Real.exp 1 < 1` (`0 < τ`), the flow
map `y₀ ↦ specialSol τ F t₀ y₀ t` is globally `C^1` on `E` for all `t₀, t ∈ ℝ`. -/
theorem contDiff_one_specialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF_wn : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (hF_cd : IsContDiffBoundedSnd 1 univ F) (t₀ t : ℝ) :
    ContDiff ℝ 1 (fun y₀ : E ↦ specialSol τ F t₀ y₀ t) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 by simp, contDiff_succ_iff_hasFDerivAt]
  exact ⟨fun y₀ ↦ linSpecialFlowCLM hτ hF_wn hsmall hF_cd t₀ y₀ t,
    contDiff_zero.mpr (continuous_linSpecialFlowCLM hτ hF_wn hsmall hF_cd t₀ t),
    fun y₀ ↦ hasFDerivAt_specialSol_of_c1 hτ hF_wn hsmall hF_cd t₀ y₀ t⟩

/-- **Global invertibility of the Fréchet derivative of special solutions**: under the hypotheses
of `ODE.contDiff_one_specialSol`, `fderiv ℝ (fun x ↦ specialSol τ F t₀ x t) y₀` is invertible at
every `y₀ ∈ E`. -/
theorem isInvertible_fderiv_specialSol {τ K A : ℝ} (hτ : 0 < τ) {F : ℝ × H[τ, E] → E}
    (hF_wn : IsBoundedWeaklyNonlinearWith K A F) (hsmall : K * τ * Real.exp 1 < 1)
    (hF_cd : IsContDiffBoundedSnd 1 univ F) (t₀ t : ℝ) (y₀ : E) :
    (fderiv ℝ (fun x ↦ specialSol τ F t₀ x t) y₀).IsInvertible := by
  let f : E → E := fun x ↦ specialSol τ F t₀ x t
  let g : E → E := fun z ↦ specialSol τ F t z t₀
  have hf_cd := contDiff_one_specialSol hτ hF_wn hsmall hF_cd t₀ t
  have hg_cd := contDiff_one_specialSol hτ hF_wn hsmall hF_cd t t₀
  have hgf : g ∘ f = id := by ext x; simp [f, g, specialSol_trans hτ hF_wn hsmall t₀ t x]
  have hfg : f ∘ g = id := by ext z; simp [f, g, specialSol_trans hτ hF_wn hsmall t t₀ z]
  have hd_gf : ((fderiv ℝ g (f y₀)).comp (fderiv ℝ f y₀)) = ContinuousLinearMap.id ℝ E := by
    have h1 := ((hg_cd.differentiable (by simp)) (f y₀)).hasFDerivAt.comp y₀
      ((hf_cd.differentiable (by simp)) y₀).hasFDerivAt
    rw [hgf] at h1; exact h1.unique (hasFDerivAt_id y₀)
  have hd_fg : ((fderiv ℝ f y₀).comp (fderiv ℝ g (f y₀))) = ContinuousLinearMap.id ℝ E := by
    have hfy₀ : g (f y₀) = y₀ := congrFun hgf y₀
    have h2 := ((hf_cd.differentiable (by simp)) (g (f y₀))).hasFDerivAt.comp (f y₀)
      ((hg_cd.differentiable (by simp)) (f y₀)).hasFDerivAt
    rw [hfg, hfy₀] at h2; exact h2.unique (hasFDerivAt_id (f y₀))
  refine ⟨{
    toLinearEquiv := LinearEquiv.ofLinearMap (fderiv ℝ f y₀).toLinearMap
      (fderiv ℝ g (f y₀)).toLinearMap
      (by ext w; exact congrArg (fun L : E →L[ℝ] E ↦ L w) hd_fg)
      (by ext w; exact congrArg (fun L : E →L[ℝ] E ↦ L w) hd_gf)
    continuous_toFun := (fderiv ℝ f y₀).continuous
    continuous_invFun := (fderiv ℝ g (f y₀)).continuous }, rfl⟩

end SmoothSpecialFlow

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
private lemma linearPureDelay_small_setup {τ K₀ : ℝ} (hτ : 0 < τ)
    (hsmall : |K₀| * τ * Real.exp 1 < 1) :
    ∃ K : ℝ, 0 < K ∧ K * τ * Real.exp 1 < 1 ∧
      IsBoundedWeaklyNonlinearWith K 0 (linearPureDelayField (E := E) hτ.le K₀) := by
  let K : ℝ := max |K₀| (1 / (2 * τ * Real.exp 1))
  have hK_small : K * τ * Real.exp 1 < 1 := by
    rcases max_choice |K₀| (1 / (2 * τ * Real.exp 1)) with hmax | hmax
    · dsimp only [K]; rw [hmax]; exact hsmall
    · dsimp only [K]; rw [hmax]
      have : 1 / (2 * τ * Real.exp 1) * τ * Real.exp 1 = (1 : ℝ) / 2 := by
        field_simp [hτ.ne', (Real.exp_pos 1).ne']
      linarith
  exact ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), hK_small,
    isBoundedWeaklyNonlinearWith_linearPureDelay (E := E) hτ.le
      (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (le_max_left _ _)⟩

/-- **Non-vacuity witness 1**: zero constant history has `attractingInit = 0` and
`attractionConst = 0`. -/
theorem attractingInit_constHistory_zero_linearPureDelay {τ K₀ : ℝ} (hτ : 0 < τ)
    (hsmall : |K₀| * τ * Real.exp 1 < 1) (t₀ : ℝ) :
    attractingInit τ (linearPureDelayField (E := E) hτ.le K₀) t₀ (constHistory τ 0) = 0 ∧
      attractionConst τ (linearPureDelayField (E := E) hτ.le K₀) t₀ (constHistory τ 0) = 0 := by
  obtain ⟨K, _, hK_small, hF⟩ := linearPureDelay_small_setup (E := E) hτ hsmall
  have heq : ∀ t ≥ t₀,
      nonautRetardedSol τ (linearPureDelayField (E := E) hτ.le K₀) t₀ (constHistory τ 0) t -
        attractingSpecialSol τ (linearPureDelayField (E := E) hτ.le K₀) t₀ (constHistory τ 0) t =
        0 := fun t ht ↦ norm_le_zero_iff.mp <| by
    simpa using norm_nonautRetardedSol_sub_attractingSpecialSol_constHistory_linear_le hτ hF
      hK_small t₀ (0 : E) ht
  have hy0 : nonautRetardedSol τ (linearPureDelayField (E := E) hτ.le K₀) t₀
      (constHistory τ 0) t₀ = 0 := by
    simpa using nonautRetardedSol_init_apply (t₀ := t₀) hτ.le
      (linearPureDelayField (E := E) hτ.le K₀) (constHistory τ 0) (zPt hτ.le)
  have hinit0 : attractingInit τ (linearPureDelayField (E := E) hτ.le K₀) t₀
      (constHistory τ 0) = 0 := by
    have h1 := heq t₀ le_rfl
    rwa [hy0, attractingSpecialSol_def, specialSol_init, zero_sub, neg_eq_zero] at h1
  refine ⟨hinit0, le_antisymm ?_ (attractionConst_nonneg hτ hF hK_small t₀ _)⟩
  refine csSup_le ⟨_, ⟨t₀, le_rfl, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩
  dsimp only; rw [heq t ht, norm_zero, mul_zero]

/-- **Non-vacuity witness 2**: `y₀ ↦ specialSol` is `C^1` with invertible derivative everywhere. -/
theorem contDiff_one_specialSol_linearPureDelay {τ K₀ : ℝ} (hτ : 0 < τ)
    (hsmall : |K₀| * τ * Real.exp 1 < 1) (t₀ t : ℝ) :
    ContDiff ℝ 1 (fun y₀ : E ↦ specialSol τ (linearPureDelayField hτ.le K₀) t₀ y₀ t) ∧
      ∀ y₀ : E, (fderiv ℝ (fun x : E ↦ specialSol τ (linearPureDelayField hτ.le K₀) t₀ x t)
        y₀).IsInvertible := by
  obtain ⟨K, _, hK_small, hF_wn⟩ := linearPureDelay_small_setup (E := E) hτ hsmall
  have hF_cd : IsContDiffBoundedSnd 1 univ (linearPureDelayField (E := E) hτ.le K₀) := by
    rw [linearPureDelayField_def]
    exact (isContDiffBoundedSnd_eval_neg_tau (E := E) hτ.le K₀).of_le (by simp)
  exact ⟨contDiff_one_specialSol hτ hF_wn hK_small hF_cd t₀ t,
    fun y₀ ↦ isInvertible_fderiv_specialSol hτ hF_wn hK_small hF_cd t₀ t y₀⟩

end Witnesses
end ODE
end
