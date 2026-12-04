module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PathPeriodDecay
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodChartLinearity

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geodesic Recurrence, Local Chart Linearity, and One-Sided Leaf Decay

Under standard Lean axioms, dynamical and geometric foundations connecting exponential imaginary
period decay
(`Dynamics.exists_nbhd_exp_neg_im_period_sub_lt`) and 1D geodesic segment bootstrapping
(`Dynamics.periodChart_geodesic_segment_bootstrap`) to observable convergence along equal-area
stable leaves:

1. **Topological and dynamical helpers**:
   - `Dynamics.pathConnectedSpace_of_complexManifold`: connectedness implies path-connectedness on
     any complex `1`-manifold;
   - `Dynamics.ae_linearIndependent_real`: Lebesgue-a.e. `u : Fin d → ℝ` is `ℚ`-linearly
     independent;
   - `Dynamics.ae_forward_geodesicRecurrent`: Poincaré recurrence for `sl2Geodesic t • ·`;
   - `Dynamics.tendsto_flowBirkhoffAverage_sub_zero_of_tendsto_sub_zero` and
     `Dynamics.tendsto_flowBirkhoffAverage_sub_shift_zero`: asymptotic equality and shift
     invariance of continuous-time Birkhoff averages;
   - `Dynamics.local_sl2_posReal_chart_eq`: simultaneous local `M = 1` linearity of
     `sl2Geodesic s • (r • y)` inside a single period chart.
2. **Matrix identification and one-sided observable decay**:
   - `Dynamics.isGeodesicRecurrentTo_of_orbit_tendsto`: lifts forward geodesic recurrence on `X` to
     `Dynamics.IsGeodesicRecurrentTo`;
   - `Dynamics.one_sided_observable_decay`: if `x₁, x₂` lie in a convex period-chart box with equal
     `ℚ`-independent real periods, equal flat area, and `x₁` is forward geodesic recurrent, then
     for any `f ∈ C_c(unitAreaLocus A)` and `ε > 0`, eventually `sl2Geodesic t • π x₁ ∈ tsupport f`
     forces `|f (sl2Geodesic t • π x₁) - f (sl2Geodesic t • π x₂)| < ε`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold MatrixGroups NNReal

namespace Dynamics

/-! ### 1. Topological, measure-theoretic, and local-chart helpers -/

section TopologicalAndDynamicalHelpers

/-- Every connected complex `1`-manifold is path-connected. -/
theorem pathConnectedSpace_of_complexManifold {S₀ : Type*} [TopologicalSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] :
    PathConnectedSpace S₀ := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace S₀›.toNonempty
  let C : Set S₀ := {y | Joined x₀ y}
  have hloc : ∀ y : S₀, ∃ V : Set S₀, IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V, Joined y z := by
    intro y
    set c := chartAt ℂ y
    have hyc : y ∈ c.source := mem_chart_source ℂ y
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp c.open_target (c y) (c.map_source hyc)
    refine ⟨c.symm '' Metric.ball (c y) r,
      c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr_sub,
      ⟨c y, Metric.mem_ball_self hr_pos, c.left_inv hyc⟩, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    have hpc : IsPathConnected (c.symm '' Metric.ball (c y) r) :=
      ((convex_ball (c y) r).isPathConnected ⟨c y, Metric.mem_ball_self hr_pos⟩).image'
        (c.continuousOn_symm.mono hr_sub)
    have hjoin := hpc.joinedIn (c.symm (c y)) ⟨c y, Metric.mem_ball_self hr_pos, rfl⟩
      (c.symm w) ⟨w, hw, rfl⟩
    rw [c.left_inv hyc] at hjoin
    exact hjoin.joined
  have hC_open : IsOpen C := isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
    obtain ⟨V, hVo, hyV, hVj⟩ := hloc y
    exact ⟨V, fun z hz ↦ hy.trans (hVj z hz), hVo, hyV⟩
  have hC_closed : IsClosed C := isOpen_compl_iff.mp <|
    isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
      obtain ⟨V, hVo, hyV, hVj⟩ := hloc y
      exact ⟨V, fun z hz hxz ↦ hy (hxz.trans (hVj z hz).symm), hVo, hyV⟩
  have hC_univ : C = Set.univ := IsClopen.eq_univ ⟨hC_closed, hC_open⟩ ⟨x₀, Joined.refl x₀⟩
  exact pathConnectedSpace_iff_univ.mpr ⟨x₀, trivial, fun y _ ↦ by
    have hy : y ∈ C := hC_univ.symm ▸ Set.mem_univ y
    exact ⟨hy.somePath, fun _ ↦ trivial⟩⟩

/-- Lebesgue-almost every real vector `u : Fin d → ℝ` is `ℚ`-linearly independent. -/
theorem ae_linearIndependent_real (d : ℕ) :
    ∀ᵐ u : Fin d → ℝ ∂(volume : Measure (Fin d → ℝ)), LinearIndependent ℚ u := by
  let S : (Fin d → ℚ) → Set (Fin d → ℝ) := fun q ↦ {u | ∑ j : Fin d, (q j : ℝ) * u j = 0}
  have hnull : ∀ q : Fin d → ℚ, q ≠ 0 → (volume : Measure (Fin d → ℝ)) (S q) = 0 := by
    intro q hq
    let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun u := ∑ j : Fin d, (q j : ℝ) * u j
        map_add' u₁ u₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' r u := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hker : S q = (LinearMap.ker L : Set (Fin d → ℝ)) := rfl
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      apply hq
      funext j₀
      have hmem : (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) ∈ LinearMap.ker L := by
        rw [htop]; trivial
      rw [LinearMap.mem_ker] at hmem
      have heval : L (Pi.single j₀ (1 : ℝ)) = (q j₀ : ℝ) := by
        change ∑ j : Fin d, (q j : ℝ) * (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) j = (q j₀ : ℝ)
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [heval] at hmem
      exact_mod_cast hmem
    rw [hker]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hne
  have hsub : {u : Fin d → ℝ | ¬ LinearIndependent ℚ u} ⊆
      ⋃ (q : Fin d → ℚ) (_ : q ≠ 0), S q := by
    intro u hu
    rw [Set.mem_ofPred_eq, Fintype.linearIndependent_iff] at hu
    push Not at hu
    obtain ⟨q, hqsum, j₀, hqj₀⟩ := hu
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨fun h0 ↦ hqj₀ (congrFun h0 j₀), ?_⟩⟩
    simpa [S, Rat.smul_def] using hqsum
  rw [Filter.eventually_iff, mem_ae_iff]
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ hnull q hq

/-- **Poincaré recurrence for the Teichmüller geodesic flow**: for any `SL(2, ℝ)`-invariant
probability measure `ν` on a second-countable Borel `SL(2, ℝ)`-space `Y`, `ν`-almost every point
returns arbitrarily close to itself along an unbounded sequence of positive geodesic times. -/
theorem ae_forward_geodesicRecurrent {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] [SMulInvariantMeasure SL(2, ℝ) Y ν] :
    ∀ᵐ y ∂ν, ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun k ↦ sl2Geodesic (t k) • y) atTop (𝓝 y) := by
  let T : Y → Y := fun y ↦ sl2Geodesic (1 : ℝ) • y
  have hiter : ∀ (n : ℕ) (y : Y), T^[n] y = sl2Geodesic (n : ℝ) • y := by
    intro n
    induction n with
    | zero => intro y; simp [T, sl2Geodesic_zero]
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, show T (sl2Geodesic (n : ℝ) • y) =
          sl2Geodesic 1 • (sl2Geodesic (n : ℝ) • y) from rfl,
        ← mul_smul, ← sl2Geodesic_add]
      push_cast
      rw [add_comm]
  have hcons : Conservative T ν := (measurePreserving_smul (sl2Geodesic 1) ν).conservative
  filter_upwards [hcons.ae_frequently_mem_of_mem_nhds] with y hy
  obtain ⟨U, hU⟩ := (𝓝 y).exists_antitone_basis
  have hpick : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ sl2Geodesic (n : ℝ) • y ∈ U k := by
    intro k
    have hfreq := hy (U k) (hU.mem k)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hkn, hn⟩ := hfreq k
    exact ⟨n, hkn, by rwa [← hiter n y]⟩
  choose n hkn hnU using hpick
  refine ⟨fun k ↦ (n k : ℝ),
    tendsto_atTop_mono (fun k ↦ (Nat.cast_le.mpr (hkn k))) tendsto_natCast_atTop_atTop, ?_⟩
  rw [hU.toHasBasis.tendsto_right_iff]
  intro i _
  filter_upwards [Filter.eventually_ge_atTop i] with k hk
  exact hU.antitone hk (hnU k)

/-- If `f (φ t y₁) - f (φ t y₂) → 0` as `t → ∞`, then the forward continuous-time Birkhoff averages
of `f` along `y₁` and `y₂` have difference tending to `0`. -/
theorem tendsto_flowBirkhoffAverage_sub_zero_of_tendsto_sub_zero {Y : Type*}
    {φ : ℝ → Y → Y} {f : Y → ℝ} (hφf : ∀ y, Continuous (fun t ↦ f (φ t y)))
    {y₁ y₂ : Y} (hsub : Tendsto (fun t : ℝ ↦ f (φ t y₁) - f (φ t y₂)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦
      flowBirkhoffAverage φ f T y₁ - flowBirkhoffAverage φ f T y₂) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀_raw, hT₀_raw⟩ := Metric.tendsto_atTop.mp hsub (ε / 2) (half_pos hε)
  let T₀ : ℝ := max T₀_raw 0
  have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
  let g : ℝ → ℝ := fun t ↦ f (φ t y₁) - f (φ t y₂)
  have hg_cont : Continuous g := (hφf y₁).sub (hφf y₂)
  let C : ℝ := |∫ t in (0 : ℝ)..T₀, g t|
  have hC_nn : 0 ≤ C := abs_nonneg _
  refine ⟨max (T₀ + 1) (2 * (C + 1) / ε), fun T hT ↦ ?_⟩
  have hT_ge_T₀ : T₀ ≤ T := by linarith [le_of_max_le_left hT]
  have hT_pos : 0 < T := by linarith [hT₀_nn, hT_ge_T₀, le_of_max_le_left hT]
  have hT_big : 2 * (C + 1) / ε ≤ T := le_of_max_le_right hT
  rw [Real.dist_eq, sub_zero, flowBirkhoffAverage_def, flowBirkhoffAverage_def,
    flowOrbitalIntegral_def, flowOrbitalIntegral_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (hφf y₁) 0 T)
      (Continuous.intervalIntegrable (hφf y₂) 0 T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 T₀) (hg_cont.intervalIntegrable T₀ T),
    abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have htail : |∫ t in T₀..T, g t| ≤ (ε / 2) * (T - T₀) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₀) (b := T)
      (f := g) (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le hT_ge_T₀] at ht
        have hlt := hT₀_raw t ((le_max_left _ _).trans ht.1.le)
        rw [Real.dist_eq, sub_zero] at hlt
        exact hlt.le
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT_ge_T₀)] using hbd
  have hsum : |(∫ t in (0 : ℝ)..T₀, g t) + ∫ t in T₀..T, g t| ≤ C + (ε / 2) * (T - T₀) :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hC_lt : T⁻¹ * C < ε / 2 := by
    rw [inv_mul_lt_iff₀ hT_pos]
    have h1 : 2 * (C + 1) ≤ ε * T := by
      have := (div_le_iff₀ hε).mp hT_big; linarith
    linarith
  have htail_le : T⁻¹ * ((ε / 2) * (T - T₀)) ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hT_pos]
    nlinarith [hT₀_nn, hε]
  calc T⁻¹ * |(∫ t in (0 : ℝ)..T₀, g t) + ∫ t in T₀..T, g t|
      ≤ T⁻¹ * (C + (ε / 2) * (T - T₀)) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hT_pos).le
    _ = T⁻¹ * C + T⁻¹ * ((ε / 2) * (T - T₀)) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hC_lt htail_le
    _ = ε := add_halves ε

/-- Time-shift invariance of forward continuous-time Birkhoff averages for bounded continuous
observables. -/
theorem tendsto_flowBirkhoffAverage_sub_shift_zero {Y : Type*}
    {φ : ℝ → Y → Y} (hφ_add : ∀ s t y, φ t (φ s y) = φ (t + s) y)
    {f : Y → ℝ} (hφf : ∀ y, Continuous (fun t ↦ f (φ t y)))
    {M : ℝ} (hf_bd : ∀ y, |f y| ≤ M) (s₀ : ℝ) (y : Y) :
    Tendsto (fun T : ℝ ↦
      flowBirkhoffAverage φ f T (φ s₀ y) - flowBirkhoffAverage φ f T y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((2 * M * |s₀| + 1) / ε), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith [le_of_max_le_left hT]
  have hT_big : (2 * M * |s₀| + 1) / ε ≤ T := le_of_max_le_right hT
  rw [Real.dist_eq, sub_zero, flowBirkhoffAverage_def, flowBirkhoffAverage_def,
    flowOrbitalIntegral_def, flowOrbitalIntegral_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  let g : ℝ → ℝ := fun t ↦ f (φ t y)
  have hg_cont : Continuous g := hφf y
  have hshift : (∫ t in (0 : ℝ)..T, f (φ t (φ s₀ y))) = ∫ u in s₀..(T + s₀), g u := by
    have hfun : (fun t ↦ f (φ t (φ s₀ y))) = fun t ↦ g (t + s₀) := by
      ext t; simp only [g, hφ_add]
    rw [hfun, intervalIntegral.integral_comp_add_right g s₀]
    simp
  have hdiff : (∫ u in s₀..(T + s₀), g u) - (∫ u in (0 : ℝ)..T, g u) =
      (∫ u in T..(T + s₀), g u) - (∫ u in (0 : ℝ)..s₀, g u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 s₀)
      (hg_cont.intervalIntegrable (μ := volume) s₀ (T + s₀))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 T)
      (hg_cont.intervalIntegrable (μ := volume) T (T + s₀))
    linarith
  rw [hshift, hdiff]
  have hbd1 : |∫ u in T..(T + s₀), g u| ≤ M * |s₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + s₀)
      (f := g) (C := M) (fun t _ ↦ by simpa [Real.norm_eq_abs, g] using hf_bd (φ t y))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using h
  have hbd2 : |∫ u in (0 : ℝ)..s₀, g u| ≤ M * |s₀| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s₀)
      (f := g) (C := M) (fun t _ ↦ by simpa [Real.norm_eq_abs, g] using hf_bd (φ t y))
    simpa [Real.norm_eq_abs] using h
  have htot : |(∫ u in T..(T + s₀), g u) - (∫ u in (0 : ℝ)..s₀, g u)| ≤ 2 * M * |s₀| := by
    calc |(∫ u in T..(T + s₀), g u) - (∫ u in (0 : ℝ)..s₀, g u)|
        ≤ |∫ u in T..(T + s₀), g u| + |∫ u in (0 : ℝ)..s₀, g u| := abs_sub _ _
      _ ≤ M * |s₀| + M * |s₀| := add_le_add hbd1 hbd2
      _ = 2 * M * |s₀| := by ring
  have hlt : 2 * M * |s₀| < ε * T := by
    have h1 : 2 * M * |s₀| + 1 ≤ ε * T := by
      have := (div_le_iff₀ hε).mp hT_big; linarith
    linarith
  calc T⁻¹ * |(∫ u in T..(T + s₀), g u) - (∫ u in (0 : ℝ)..s₀, g u)|
      ≤ T⁻¹ * (2 * M * |s₀|) := mul_le_mul_of_nonneg_left htot (inv_pos.mpr hT_pos).le
    _ < ε := (inv_mul_lt_iff₀ hT_pos).mpr (by linarith)

/-- **Simultaneous local `M = 1` linearity in a period chart**: near any `x₀ ∈ U₀ ⊆ e.source`,
for small `(s, r)` near `(0, 1)` and `y` near `x₀`, `sl2Geodesic s • (r • y)` stays in `U₀` and
acts in `e` with identity integer transition matrix. -/
theorem local_sl2_posReal_chart_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {e : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X)
    {U₀ : Set X} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ e.source) {x₀ : X} (hx₀ : x₀ ∈ U₀) :
    ∃ (δ_r δ_s : ℝ) (V_x : Set X), 0 < δ_r ∧ δ_r < 1 ∧ 0 < δ_s ∧ IsOpen V_x ∧ x₀ ∈ V_x ∧
      V_x ⊆ U₀ ∧
      ∀ (s : ℝ), s ∈ Ioo (-δ_s) δ_s →
      ∀ (r : {r : ℝ // 0 < r}), (r : ℝ) ∈ Ioo (1 - δ_r) (1 + δ_r) →
      ∀ y ∈ V_x,
        r • y ∈ U₀ ∧ sl2Geodesic s • (r • y) ∈ U₀ ∧
        e (sl2Geodesic s • (r • y)) =
          ((Real.exp s * (r : ℝ)) • (e y).1, (Real.exp (-s) * (r : ℝ)) • (e y).2) := by
  have _ : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  have _ : ContinuousSMul {r : ℝ // 0 < r} X := hpm.isQuadraticConeScaling.continuousSMul
  have hcont_act : Continuous (fun p : (ℝ × {r : ℝ // 0 < r}) × X ↦
      sl2Geodesic p.1.1 • (p.1.2 • p.2)) :=
    (continuous_sl2Geodesic.comp (continuous_fst.comp continuous_fst)).smul
      ((continuous_snd.comp continuous_fst).smul continuous_snd)
  have hpre : (fun p : (ℝ × {r : ℝ // 0 < r}) × X ↦
      sl2Geodesic p.1.1 • (p.1.2 • p.2)) ⁻¹' U₀ ∈ 𝓝 (((0 : ℝ), (1 : {r : ℝ // 0 < r})), x₀) :=
    hcont_act.continuousAt.preimage_mem_nhds
      (by simpa [sl2Geodesic_zero] using hU₀_open.mem_nhds hx₀)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  obtain ⟨W_sr, hW_sr, W_x, hW_x, hW_sub⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨W_s, hW_s, W_r, hW_r, hsr_sub⟩ := Filter.mem_prod_iff.mp hW_sr
  obtain ⟨δ_s, hδ_s_pos, hδ_s_sub⟩ := Metric.mem_nhds_iff.mp hW_s
  rw [nhds_induced] at hW_r
  obtain ⟨W_r', hW_r', hW_r'_sub⟩ := hW_r
  obtain ⟨δ_r0, hδ_r0_pos, hδ_r0_sub⟩ := Metric.mem_nhds_iff.mp hW_r'
  let δ_r : ℝ := min δ_r0 (1 / 2)
  have hδ_r_pos : 0 < δ_r := lt_min hδ_r0_pos (by norm_num)
  have hδ_r_lt : δ_r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨V_x0, hV_x0_sub, hV_x0_open, hx₀_Vx0⟩ := mem_nhds_iff.mp hW_x
  let V_x : Set X := V_x0 ∩ U₀
  have hact_in : ∀ (s : ℝ), s ∈ Ioo (-δ_s) δ_s →
      ∀ (r : {r : ℝ // 0 < r}), (r : ℝ) ∈ Ioo (1 - δ_r) (1 + δ_r) →
      ∀ y ∈ V_x, sl2Geodesic s • (r • y) ∈ U₀ := by
    intro s hs r hr y hy
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_s := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
    have hr_ball : (r : ℝ) ∈ Metric.ball (1 : ℝ) δ_r0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : δ_r ≤ δ_r0 := min_le_left _ _
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact hW_sub (show ((s, r), y) ∈ W_sr ×ˢ W_x from
      ⟨hsr_sub (show (s, r) ∈ W_s ×ˢ W_r from ⟨hδ_s_sub hs_ball, hW_r'_sub (hδ_r0_sub hr_ball)⟩),
        hV_x0_sub hy.1⟩)
  have hr_in : ∀ (r : {r : ℝ // 0 < r}), (r : ℝ) ∈ Ioo (1 - δ_r) (1 + δ_r) →
      ∀ y ∈ V_x, r • y ∈ U₀ := fun r hr y hy ↦ by
    simpa [sl2Geodesic_zero] using hact_in 0 ⟨by linarith, hδ_s_pos⟩ r hr y hy
  have hpos_eq : ∀ (y : X), y ∈ V_x →
      ∀ (r : {r : ℝ // 0 < r}), (r : ℝ) ∈ Ioo (1 - δ_r) (1 + δ_r) →
        e (r • y) = ((r : ℝ) • (e y).1, (r : ℝ) • (e y).2) := by
    intro y hy
    let J := Ioo (1 - δ_r) (1 + δ_r)
    have hJ_pos : ∀ t : J, 0 < (t : ℝ) := fun t ↦ by linarith [t.2.1, hδ_r_lt]
    let mkR : J → {r : ℝ // 0 < r} := fun t ↦ ⟨t.1, hJ_pos t⟩
    have hmkR_cont : Continuous mkR := continuous_subtype_val.subtype_mk _
    let S_r : Set J := {t | e (mkR t • y) = (t.1 • (e y).1, t.1 • (e y).2)}
    have hS_closed : IsClosed S_r := by
      have h1 : Continuous (fun t : J ↦ e (mkR t • y)) :=
        e.continuousOn.comp_continuous (hmkR_cont.smul continuous_const)
          (fun t ↦ hU₀_sub (hr_in (mkR t) t.2 y hy))
      have h2 : Continuous (fun t : J ↦ (t.1 • (e y).1, t.1 • (e y).2)) :=
        (continuous_subtype_val.smul continuous_const).prodMk
          (continuous_subtype_val.smul continuous_const)
      exact isClosed_eq h1 h2
    have hS_open : IsOpen S_r := isOpen_iff_forall_mem_open.mpr fun t₁ ht₁ ↦ by
      have hy₁ : mkR t₁ • y ∈ e.source := hU₀_sub (hr_in (mkR t₁) t₁.2 y hy)
      have hloc := hpm.local_posReal_linear e he (mkR t₁ • y) hy₁
      let q : J → {r : ℝ // 0 < r} := fun t ↦ mkR t * (mkR t₁)⁻¹
      have hq_cont : Continuous q := by
        have hval : Continuous (fun t : J ↦ (t : ℝ) * (t₁ : ℝ)⁻¹) :=
          continuous_subtype_val.mul continuous_const
        exact hval.subtype_mk _
      have hq_at : q t₁ = 1 := mul_inv_cancel (mkR t₁)
      have hnhds : q ⁻¹' {g : {r : ℝ // 0 < r} | g • (mkR t₁ • y) ∈ e.source ∧
          e (g • (mkR t₁ • y)) = ((g : ℝ) • (e (mkR t₁ • y)).1,
            (g : ℝ) • (e (mkR t₁ • y)).2)} ∈ 𝓝 t₁ :=
        hq_cont.continuousAt.preimage_mem_nhds (by rwa [hq_at])
      obtain ⟨U, hU_sub, hUo, ht₁U⟩ := mem_nhds_iff.mp hnhds
      refine ⟨U, fun t ht ↦ ?_, hUo, ht₁U⟩
      have hqt := (hU_sub ht).2
      have hsm : q t • (mkR t₁ • y) = mkR t • y := by
        rw [← mul_smul]; exact congrArg (· • y) (inv_mul_cancel_right (mkR t) (mkR t₁))
      rw [hsm, ht₁] at hqt
      change e (mkR t • y) = _
      rw [hqt]
      have hqt_val : (q t : ℝ) = (t : ℝ) * (t₁ : ℝ)⁻¹ := rfl
      ext j <;> simp only [Pi.smul_apply, smul_eq_mul, hqt_val] <;>
        rw [← mul_assoc, inv_mul_cancel_right₀ (hJ_pos t₁).ne']
    have _ : ConnectedSpace J :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo (by linarith))
    have h1_mem : (⟨1, by constructor <;> linarith⟩ : J) ∈ S_r := by
      change e ((1 : {r : ℝ // 0 < r}) • y) = ((1 : ℝ) • (e y).1, (1 : ℝ) • (e y).2)
      simp
    have hS_univ : S_r = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h1_mem⟩
    intro r hr
    have hmem : (⟨(r : ℝ), hr⟩ : J) ∈ S_r := hS_univ.symm ▸ Set.mem_univ _
    simpa [S_r, mkR] using hmem
  have hsl2_eq : ∀ (y : X), y ∈ V_x →
      ∀ (r : {r : ℝ // 0 < r}), (r : ℝ) ∈ Ioo (1 - δ_r) (1 + δ_r) →
      ∀ (s : ℝ), s ∈ Ioo (-δ_s) δ_s →
        e (sl2Geodesic s • (r • y)) =
          (Real.exp s • (e (r • y)).1, Real.exp (-s) • (e (r • y)).2) := by
    intro y hy r hr
    let K := Ioo (-δ_s) δ_s
    let z : X := r • y
    let S_s : Set K :=
      {s | e (sl2Geodesic s.1 • z) = (Real.exp s.1 • (e z).1, Real.exp (-s.1) • (e z).2)}
    have hS_closed : IsClosed S_s := by
      have h1 : Continuous (fun s : K ↦ e (sl2Geodesic s.1 • z)) :=
        e.continuousOn.comp_continuous
          ((continuous_sl2Geodesic.comp continuous_subtype_val).smul continuous_const)
          (fun s ↦ hU₀_sub (hact_in s.1 s.2 r hr y hy))
      have h2 : Continuous (fun s : K ↦ (Real.exp s.1 • (e z).1, Real.exp (-s.1) • (e z).2)) :=
        ((Real.continuous_exp.comp continuous_subtype_val).smul continuous_const).prodMk
          ((Real.continuous_exp.comp continuous_subtype_val.neg).smul continuous_const)
      exact isClosed_eq h1 h2
    have hS_open : IsOpen S_s := isOpen_iff_forall_mem_open.mpr fun s₁ hs₁ ↦ by
      have hz₁ : sl2Geodesic s₁.1 • z ∈ e.source :=
        hU₀_sub (hact_in s₁.1 s₁.2 r hr y hy)
      have hloc := hpm.local_sl2_linear e he (sl2Geodesic s₁.1 • z) hz₁
      let g : K → SL(2, ℝ) := fun s ↦ sl2Geodesic (s.1 - s₁.1)
      have hg_cont : Continuous g :=
        continuous_sl2Geodesic.comp (continuous_subtype_val.sub continuous_const)
      have hg_at : g s₁ = 1 := by dsimp only [g]; rw [sub_self, sl2Geodesic_zero]
      have hnhds : g ⁻¹' {h : SL(2, ℝ) | h • (sl2Geodesic s₁.1 • z) ∈ e.source ∧
          e (h • (sl2Geodesic s₁.1 • z)) =
            prodMatTwoRealAct (Fin d → ℝ) h.1 (e (sl2Geodesic s₁.1 • z))} ∈ 𝓝 s₁ :=
        hg_cont.continuousAt.preimage_mem_nhds (by rwa [hg_at])
      obtain ⟨U, hU_sub, hUo, hs₁U⟩ := mem_nhds_iff.mp hnhds
      refine ⟨U, fun s hs ↦ ?_, hUo, hs₁U⟩
      have hgs := (hU_sub hs).2
      have hsm : g s • (sl2Geodesic s₁.1 • z) = sl2Geodesic s.1 • z := by
        rw [← mul_smul, ← sl2Geodesic_add, sub_add_cancel]
      rw [hsm, hs₁] at hgs
      change e (sl2Geodesic s.1 • z) = _
      rw [hgs]
      ext j <;> simp only [prodMatTwoRealAct_apply, g, sl2Geodesic_apply, Fin.isValue, true_and,
          zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte, zero_smul, add_zero,
          zero_add, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      · congr 2; ring
      · congr 2; ring
    have _ : ConnectedSpace K :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo (by linarith))
    have h0_mem : (⟨0, ⟨by linarith, hδ_s_pos⟩⟩ : K) ∈ S_s := by
      simp [S_s, sl2Geodesic_zero]
    have hS_univ : S_s = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0_mem⟩
    intro s hs
    have hmem : (⟨s, hs⟩ : K) ∈ S_s := hS_univ.symm ▸ Set.mem_univ _
    exact hmem
  refine ⟨δ_r, δ_s, V_x, hδ_r_pos, hδ_r_lt, hδ_s_pos, hV_x0_open.inter hU₀_open,
    ⟨hx₀_Vx0, hx₀⟩, Set.inter_subset_right, fun s hs r hr y hy ↦ ?_⟩
  refine ⟨hr_in r hr y hy, hact_in s hs r hr y hy, ?_⟩
  rw [hsl2_eq y hy r hr s hs, hpos_eq y hy r hr]
  ext j <;> simp [mul_assoc]

end TopologicalAndDynamicalHelpers

/-! ### 2. Geodesic pullback real periods and one-sided observable decay -/

section PeriodMatrixAndObservableDecay

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Real part of the path period of a `C^1` curve transforms by `Real.exp t` under a `C^1`
diffeomorphism pulling `βz` back to the `sl2Geodesic t`-deformation of `α₁`. -/
lemma pathPeriod_re_of_geodesic_pullback {α₁ βz : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      βz.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
        (sl2Geodesic t).1.mulVec (α₁.realCovector x v))
    {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    (βz.pathPeriod γ).re = Real.exp t * (α₁.pathPeriod (f.symm ∘ γ)).re := by
  have hint_of : ∀ (α : TranslationStructure S₀ p₀ κ) {c : ℝ → S₀}
      (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c),
      IntervalIntegrable (fun s : ℝ ↦ α.complexCovector (c s)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) c s ((NormedSpace.fromTangentSpace s).symm 1))) volume 0 1 := by
    intro α c hc
    have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (holomorphicRealOneForm α.complexOneForm) :=
      (isSmoothForm_holomorphicRealOneForm α.complexOneForm α.complexOneForm_holomorphic).of_le
        (by simp)
    have hint := hsm.intervalIntegrable_apply_curveVelocity
      ((contMDiff_toComplexSurface α).comp hc) 0 1
    refine hint.congr fun s _ ↦ ?_
    rw [holomorphicRealOneForm_apply, TauCeti.Manifold.curveVelocity_apply]
    have h1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s
      (((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) (c s))
      ((hc.mdifferentiable one_ne_zero) s)
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ c) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c s)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) c s ((NormedSpace.fromTangentSpace s).symm 1)) :=
      congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace s).symm 1)) h1
    rw [h2, Function.comp_apply, ← complexCovector_eq_holomorphicRealCovector]
  have hc_cd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (f.symm ∘ γ) := f.symm.contMDiff.comp hγ
  rw [TranslationStructure.pathPeriod_def, TranslationStructure.pathPeriod_def]
  change Complex.reCLM (∫ s in (0 : ℝ)..1, _) = Real.exp t * Complex.reCLM (∫ s in (0 : ℝ)..1, _)
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hint_of βz hγ),
    ← Complex.reCLM.intervalIntegral_comp_comm (hint_of α₁ hc_cd),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcomp_eq : (f : S₀ → S₀) ∘ (f.symm ∘ γ) = γ := by
    ext u; exact f.apply_symm_apply (γ u)
  have hchain : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ((NormedSpace.fromTangentSpace s).symm 1) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm (γ s))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f.symm ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1)) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s
      ((f.contMDiff.mdifferentiable one_ne_zero) (f.symm (γ s)))
      ((hc_cd.mdifferentiable one_ne_zero) s)
    rw [hcomp_eq] at h1
    exact congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace s).symm 1)) h1
  have hrec := congrFun (hfω (f.symm (γ s))
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f.symm ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1))) 0
  have hfx : f (f.symm (γ s)) = γ s := f.apply_symm_apply (γ s)
  have hlhs : βz.realCovector (f (f.symm (γ s)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm (γ s))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f.symm ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1))) 0 =
      (βz.complexCovector (γ s)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ((NormedSpace.fromTangentSpace s).symm 1))).re := by
    have hpt : ∀ (a b : S₀) (_ : a = b) (u : ℂ),
        βz.realCovector a u 0 = (βz.complexCovector b u).re := by rintro a _ rfl u; rfl
    rw [← hchain]
    exact hpt _ _ hfx _
  rw [hlhs] at hrec
  have hre0 : α₁.realCovector (f.symm (γ s))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f.symm ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1)) 0 =
      (α₁.complexCovector (f.symm (γ s))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f.symm ∘ γ) s ((NormedSpace.fromTangentSpace s).symm 1))).re := rfl
  simpa [Complex.reCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2Geodesic_apply,
    hre0] using hrec

/-- Forward geodesic recurrence of `x₁ : X` inside an open chart neighborhood `U₀` equipped with a
local family `β₀ : U₀ → TranslationStructure S₀ p₀ κ` lifts to `IsGeodesicRecurrentTo`. -/
theorem isGeodesicRecurrentTo_of_orbit_tendsto {X : Type*} [TopologicalSpace X]
    [MulAction SL(2, ℝ) X] {α : X → TranslationStructure S₀ p₀ κ}
    (hsl2 : ∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy B.1 β ∧ (α (B • x)).IsMarkedDiffeoEquiv β)
    {U₀ : Set X} (hU₀_open : IsOpen U₀)
    {β₀ : U₀ → TranslationStructure S₀ p₀ κ}
    (hβ₀_eq : ∀ y : U₀, (β₀ y).IsMarkedDiffeoEquiv (α y))
    {x₁ : X} (hx₁ : x₁ ∈ U₀) {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_ret : Tendsto (fun k ↦ sl2Geodesic (t k) • x₁) atTop (𝓝 x₁)) :
    IsGeodesicRecurrentTo (α x₁) β₀ ⟨x₁, hx₁⟩ := by
  have hev : ∀ᶠ k in atTop, sl2Geodesic (t k) • x₁ ∈ U₀ := ht_ret (hU₀_open.mem_nhds hx₁)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let t' : ℕ → ℝ := fun k ↦ t (k + K)
  let τ : ℕ → U₀ := fun k ↦ ⟨sl2Geodesic (t' k) • x₁, hK (k + K) (Nat.le_add_left K k)⟩
  choose α_def hdef heq using fun k ↦ hsl2 (sl2Geodesic (t' k)) x₁
  refine ⟨t', τ, α_def, ht_top.comp (tendsto_add_atTop_nat K),
    tendsto_subtype_rng.mpr (ht_ret.comp (tendsto_add_atTop_nat K)), fun k ↦ ⟨hdef k, ?_⟩⟩
  exact (heq k).symm.trans (hβ₀_eq (τ k)).symm

/-- **One-sided observable decay along equal-area stable leaves**: if `x₁, x₂` lie in a convex
period-chart box `B₁ ×ˢ B₂' ⊆ e '' U₀` with equal `ℚ`-linearly independent real periods, equal
flat areas, and `x₁` is forward geodesic recurrent, then for every `f ∈ C_c(unitAreaLocus A)` and
`ε > 0`, eventually `sl2Geodesic t • π x₁ ∈ tsupport f` forces
`|f (sl2Geodesic t • π x₁) - f (sl2Geodesic t • π x₂)| < ε`. -/
theorem one_sided_observable_decay {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold (abelianPeriodDim g m) X A]
    (hadm : IsAdmissibleAbelianStratum g κ) (hp₀ : Function.Injective p₀)
    (α : X → TranslationStructure S₀ p₀ κ)
    (hsl2 : ∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy B.1 β ∧ (α (B • x)).IsMarkedDiffeoEquiv β)
    (hcharts : ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
      ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
        (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀)),
        IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
        (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
        (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧
          γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
        ∀ (y : U) (j : Fin (abelianPeriodDim g m)),
          periodSpaceToComplex (abelianPeriodDim g m) (e y) j = (β y).pathPeriod (γ j))
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    {U₀ : Set X} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ e.source)
    (β₀ : U₀ → TranslationStructure S₀ p₀ κ) (hβ₀ : TranslationStructure.IsContinuousFamily β₀)
    (hβ₀_eq : ∀ y : U₀, (β₀ y).IsMarkedDiffeoEquiv (α y))
    (γ₀ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
    (hγ₀ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₀ j) ∧ γ₀ j 0 ∈ Set.range p₀ ∧ γ₀ j 1 ∈ Set.range p₀)
    (hper₀ : ∀ (y : U₀) (j : Fin (abelianPeriodDim g m)),
      periodSpaceToComplex (abelianPeriodDim g m) (e y) j = (β₀ y).pathPeriod (γ₀ j))
    {B₁ B₂' : Set (Fin (abelianPeriodDim g m) → ℝ)}
    (hB₁_conv : Convex ℝ B₁) (hB₂'_conv : Convex ℝ B₂')
    (hB_sub : B₁ ×ˢ B₂' ⊆ e '' U₀)
    {u v₁ v₂ : Fin (abelianPeriodDim g m) → ℝ} (huB : u ∈ B₁) (hv₁B : v₁ ∈ B₂') (hv₂B : v₂ ∈ B₂')
    (hu_ind : LinearIndependent ℚ u)
    (hx₁U : e.symm (u, v₁) ∈ U₀) (hx₂U : e.symm (u, v₂) ∈ U₀)
    (harea : flatArea (β₀ ⟨e.symm (u, v₂), hx₂U⟩) = flatArea (β₀ ⟨e.symm (u, v₁), hx₁U⟩))
    (hrec_x₁ : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun k ↦ sl2Geodesic (t k) • e.symm (u, v₁)) atTop (𝓝 (e.symm (u, v₁))))
    {f : unitAreaLocus A → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hpm.area_sl2_invariant
    ∃ T₁ : ℝ, ∀ t : ℝ, T₁ ≤ t →
      sl2Geodesic t • ((radialConeHomeomorph A).symm (e.symm (u, v₁))).2 ∈ tsupport f →
      |f (sl2Geodesic t • ((radialConeHomeomorph A).symm (e.symm (u, v₁))).2) -
        f (sl2Geodesic t • ((radialConeHomeomorph A).symm (e.symm (u, v₂))).2)| < ε := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  let _ : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hpm.area_sl2_invariant
  let _ : PathConnectedSpace S₀ := pathConnectedSpace_of_complexManifold
  let _ : MeasurableSpace S₀ := borel S₀
  let _ : BorelSpace S₀ := ⟨rfl⟩
  let d : ℕ := abelianPeriodDim g m
  have hd : 1 ≤ d := by
    dsimp only [d]; rw [abelianPeriodDim_def]; have := hadm.1; have := hadm.2.1; omega
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let x₁ : X := e.symm (u, v₁)
  let x₂ : X := e.symm (u, v₂)
  have heU₀_tgt : e '' U₀ ⊆ e.target :=
    Set.image_subset_iff.mpr fun y hy ↦ e.map_source (hU₀_sub hy)
  have hex₁ : e x₁ = (u, v₁) := e.right_inv (heU₀_tgt (hB_sub ⟨huB, hv₁B⟩))
  have hex₂ : e x₂ = (u, v₂) := e.right_inv (heU₀_tgt (hB_sub ⟨huB, hv₂B⟩))
  -- Build the `ℚ`-basis of `RelHomology S₀ m` from the initial period chart curves `γ₀`
  choose i₀₀ hi₀₀ using fun j ↦ (hγ₀ j).2.1
  choose i₁₀ hi₁₀ using fun j ↦ (hγ₀ j).2.2
  have hγ₀_full : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₀ j) ∧
      γ₀ j 0 = p₀ (i₀₀ j) ∧ γ₀ j 1 = p₀ (i₁₀ j) :=
    fun j ↦ ⟨(hγ₀ j).1, (hi₀₀ j).symm, (hi₁₀ j).symm⟩
  let γp₀ (j : Fin d) : Path (p₀ (i₀₀ j)) (p₀ (i₁₀ j)) :=
    ⟨⟨fun s : unitInterval ↦ γ₀ j s, ((hγ₀ j).1.continuous).comp continuous_subtype_val⟩,
      (hi₀₀ j).symm, (hi₁₀ j).symm⟩
  have hH₁ := finrank_singularHomology_one_of_translationStructure hp₀ hadm (β₀ ⟨x₁, hx₁U⟩)
  have hRel := finrank_relHomology hadm.2.1 hH₁.2 hH₁.1
  have _ : Module.Finite ℚ (RelHomology S₀ m) := hRel.2
  let b₀ : Module.Basis (Fin d) ℚ (RelHomology S₀ m) :=
    basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_relClass_of_periodChart hadm.2.1 e hU₀_open ⟨x₁, hx₁U⟩ hU₀_sub β₀ γ₀
        i₀₀ i₁₀ hγ₀_full hper₀)
      (by rw [Fintype.card_fin, hRel.1])
  have hb₀_apply : ∀ j : Fin d, b₀ j = relClass hadm.2.1 p₀ (γp₀ j) := fun j ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
  have hrel_per₀ : ∀ (y : U₀) (j : Fin d),
      relPeriod hadm.2.1 p₀ (β₀ y) (b₀ j) = periodSpaceToComplex d (e y) j := fun y j ↦ by
    rw [hb₀_apply, relPeriod_relClass,
      translationPathPeriod_eq_pathPeriod (β₀ y) (hγ₀ j).1 (γp₀ j) (fun _ ↦ rfl), hper₀ y j]
  -- Orientation agreement between `β₀ x₁` and `β₀ x₂` via connectedness of the convex box
  let U_box : Set X := e.symm '' (B₁ ×ˢ B₂')
  have hU_box_sub : U_box ⊆ U₀ := by
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨y', hy'U, rfl⟩ := hB_sub hw
    rwa [e.left_inv (hU₀_sub hy'U)]
  have hx₁_box : x₁ ∈ U_box := ⟨(u, v₁), ⟨huB, hv₁B⟩, rfl⟩
  have hx₂_box : x₂ ∈ U_box := ⟨(u, v₂), ⟨huB, hv₂B⟩, rfl⟩
  have hbox_tgt : B₁ ×ˢ B₂' ⊆ e.target := hB_sub.trans heU₀_tgt
  have hbox_conn : IsConnected U_box :=
    ((hB₁_conv.prod hB₂'_conv).isConnected ⟨(u, v₁), huB, hv₁B⟩).image e.symm
      (e.continuousOn_symm.mono hbox_tgt)
  have _ : ConnectedSpace U_box := isConnected_iff_connectedSpace.mp hbox_conn
  let β_box : U_box → TranslationStructure S₀ p₀ κ := fun y ↦ β₀ ⟨y.1, hU_box_sub y.2⟩
  have hβ_box : TranslationStructure.IsContinuousFamily β_box := by
    intro c hc v
    have hmap : Continuous (fun tz : U_box × ℂ ↦ ((⟨tz.1.1, hU_box_sub tz.1.2⟩ : U₀), tz.2)) :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    exact (hβ₀ c hc v).comp hmap.continuousOn fun tz htz ↦ ⟨trivial, htz.2⟩
  have hor := isOrientationPreserving_of_continuousFamily hβ_box ⟨x₁, hx₁_box⟩ ⟨x₂, hx₂_box⟩
  have hre : ∀ z : RelHomology S₀ m,
      (relPeriod hadm.2.1 p₀ (β₀ ⟨x₂, hx₂U⟩) z).re =
        (relPeriod hadm.2.1 p₀ (β₀ ⟨x₁, hx₁U⟩) z).re :=
    re_relPeriod_eq_of_eq_on_basis hadm.2.1 b₀ fun j ↦ by
      rw [hrel_per₀ ⟨x₂, hx₂U⟩ j, hrel_per₀ ⟨x₁, hx₁U⟩ j,
        periodSpaceToComplex_re, periodSpaceToComplex_re, hex₁, hex₂]
  -- Extract `g₀ : β₀ x₁ ≃ α x₁` and geodesic recurrence `IsGeodesicRecurrentTo (α x₁) β₀ x₁`
  obtain ⟨g₀, hg₀p, hg₀ω⟩ := (TranslationStructure.isMarkedDiffeoEquiv_iff).mp (hβ₀_eq ⟨x₁, hx₁U⟩)
  obtain ⟨t_rec, ht_rec_top, ht_rec_ret⟩ := hrec_x₁
  have hrec := isGeodesicRecurrentTo_of_orbit_tendsto hsl2 hU₀_open hβ₀_eq hx₁U
    ht_rec_top ht_rec_ret
  -- Radial projection helper `π` and compact return set `K_X`
  let π : X → unitAreaLocus A := fun y ↦ ((radialConeHomeomorph A).symm y).2
  have hπ_cont : Continuous π := continuous_snd.comp (radialConeHomeomorph A).symm.continuous
  have hπ_sl2 : ∀ (g : SL(2, ℝ)) (y : X), π (g • y) = g • π y := by
    intro g y
    apply Subtype.ext
    change (⟨(√(A (g • y)))⁻¹, _⟩ : {r : ℝ // 0 < r}) • (g • y) =
      g • ((⟨(√(A y))⁻¹, _⟩ : {r : ℝ // 0 < r}) • y)
    rw [← hpm.smul_comm_posReal]
    refine congrArg (fun r : {r : ℝ // 0 < r} ↦ g • (r • y)) (Subtype.ext ?_)
    simp [hpm.area_sl2_invariant]
  let r₁ : {r : ℝ // 0 < r} := ((radialConeHomeomorph A).symm x₁).1
  let K_X : Set X := radialConeHomeomorph A '' ({r₁} ×ˢ tsupport f)
  have hK_comp : IsCompact K_X :=
    (isCompact_singleton.prod hf_supp.isCompact).image (radialConeHomeomorph A).continuous
  -- Around every `z₀ ∈ K_X`, construct an open neighborhood `V_z` and threshold `T_z`
  have hloc_cov : ∀ z₀ : X, ∃ (V_z : Set X) (T_z : ℝ), IsOpen V_z ∧ z₀ ∈ V_z ∧
      ∀ (t : ℝ), T_z ≤ t → sl2Geodesic t • x₁ ∈ V_z →
        |f (π (sl2Geodesic t • x₁)) - f (π (sl2Geodesic t • x₂))| < ε := by
    intro z₀
    set e_z := chartAt (PeriodSpace d) z₀
    have he_z : e_z ∈ atlas (PeriodSpace d) X := chart_mem_atlas (PeriodSpace d) z₀
    have hz₀_src : z₀ ∈ e_z.source := mem_chart_source (PeriodSpace d) z₀
    obtain ⟨U_z, β_z, γ_z, hUz_open, hz₀Uz, hUz_sub, hβ_z, hβ_z_eq, hγ_z, hper_z⟩ :=
      hcharts e_z he_z z₀ hz₀_src
    have hWf_nhds : {y : X | |f (π y) - f (π z₀)| < ε / 2} ∈ 𝓝 z₀ :=
      ((hf_cont.comp hπ_cont).continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds (f (π z₀)) (half_pos hε))
    obtain ⟨W_f, hWf_sub, hWf_open, hz₀Wf⟩ := mem_nhds_iff.mp hWf_nhds
    have hUW_open : IsOpen (e_z '' (U_z ∩ W_f)) :=
      e_z.isOpen_image_of_subset_source (hUz_open.inter hWf_open)
        (Set.inter_subset_left.trans hUz_sub)
    obtain ⟨ρ_z, hρ_pos, hρ_ball⟩ :=
      Metric.isOpen_iff.mp hUW_open (e_z z₀) ⟨z₀, ⟨hz₀Uz, hz₀Wf⟩, rfl⟩
    have hball_tgt : Metric.ball (e_z z₀) ρ_z ⊆ e_z.target :=
      hρ_ball.trans (Set.image_subset_iff.mpr fun y hy ↦ e_z.map_source (hUz_sub hy.1))
    choose i₀_z hi₀_z using fun j ↦ (hγ_z j).2.1
    choose i₁_z hi₁_z using fun j ↦ (hγ_z j).2.2
    let γp_z (j : Fin d) : Path (p₀ (i₀_z j)) (p₀ (i₁_z j)) :=
      ⟨⟨fun s : unitInterval ↦ γ_z j s, ((hγ_z j).1.continuous).comp continuous_subtype_val⟩,
        (hi₀_z j).symm, (hi₁_z j).symm⟩
    have hdec : ∀ j : Fin d, ∃ (V_j : Set U_z) (T_j : ℝ), IsOpen V_j ∧ ⟨z₀, hz₀Uz⟩ ∈ V_j ∧
        ∀ (t : ℝ), T_j ≤ t → ∀ z ∈ V_j,
        ∀ (α_def : TranslationStructure S₀ p₀ κ),
          (α x₁).IsLinearlyDeformedBy (sl2Geodesic t).1 α_def →
        ∀ (h_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
          (∀ i : Fin m, h_t (p₀ i) = p₀ i) →
          (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
            (β_z z).realCovector (h_t x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t x v) =
              α_def.realCovector x v) →
        Real.exp (-t) *
          |(translationPathPeriod (β₀ ⟨x₂, hx₂U⟩)
            ((Path.Homotopic.Quotient.mk (γp_z j)).map
              ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)).im -
           (translationPathPeriod (β₀ ⟨x₁, hx₁U⟩)
            ((Path.Homotopic.Quotient.mk (γp_z j)).map
              ⟨(g₀.trans h_t).symm, (g₀.trans h_t).symm.continuous⟩)).im| < ρ_z / 2 := fun j ↦
      exists_nbhd_exp_neg_im_period_sub_lt hp₀ hadm.2.1 g₀ hg₀p hg₀ω hor hre harea hβ₀ hrec
        hβ_z ⟨z₀, hz₀Uz⟩ (γp_z j) (half_pos hρ_pos)
    choose V_j T_j hVj_open hz₀Vj hVj_bd using hdec
    let V_dec : Set X := Subtype.val '' (⋂ j : Fin d, V_j j)
    have hVdec_open : IsOpen V_dec :=
      hUz_open.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_iInter_of_finite hVj_open)
    let V_half : Set X := e_z.symm '' Metric.ball (e_z z₀) (ρ_z / 2)
    have hVhalf_open : IsOpen V_half := e_z.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      ((Metric.ball_subset_ball (half_le_self hρ_pos.le)).trans hball_tgt)
    let T_z : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ T_j
    refine ⟨V_dec ∩ V_half, T_z, hVdec_open.inter hVhalf_open,
      ⟨⟨⟨z₀, hz₀Uz⟩, Set.mem_iInter.mpr hz₀Vj, rfl⟩,
        ⟨e_z z₀, Metric.mem_ball_self (half_pos hρ_pos), e_z.left_inv hz₀_src⟩⟩, ?_⟩
    intro t ht ⟨hz_dec, hz_half⟩
    obtain ⟨z_sub, hz_sub_mem, hz_sub_eq⟩ := hz_dec
    have hz_Uz : sl2Geodesic t • x₁ ∈ U_z := hz_sub_eq ▸ z_sub.2
    have hz_ez : sl2Geodesic t • x₁ ∈ e_z.source := hUz_sub hz_Uz
    have hinit_ball : dist (e_z (sl2Geodesic t • x₁)) (e_z z₀) < ρ_z / 2 := by
      obtain ⟨w, hw, hweq⟩ := hz_half
      have hew : e_z (sl2Geodesic t • x₁) = w := by
        rw [← hweq]; exact e_z.right_inv (hball_tgt (Metric.ball_subset_ball
          (half_le_self hρ_pos.le) hw))
      rw [hew]; exact Metric.mem_ball.mp hw
    -- Pull back geodesic action to `(α_def, h_t)` and `f_t := g₀.trans h_t`
    obtain ⟨α_def, hdef, hα_eq⟩ := hsl2 (sl2Geodesic t) x₁
    have hβ_def : α_def.IsMarkedDiffeoEquiv (β_z ⟨sl2Geodesic t • x₁, hz_Uz⟩) :=
      hα_eq.symm.trans (hβ_z_eq ⟨sl2Geodesic t • x₁, hz_Uz⟩).symm
    obtain ⟨h_t, hh_tp, hh_tω⟩ := (TranslationStructure.isMarkedDiffeoEquiv_iff).mp hβ_def
    let f_t : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀ := g₀.trans h_t
    have hft_p : ∀ i : Fin m, f_t (p₀ i) = p₀ i := fun i ↦ by
      change h_t (g₀ (p₀ i)) = p₀ i; rw [hg₀p i, hh_tp i]
    have hft_symm_p : ∀ i : Fin m, f_t.symm (p₀ i) = p₀ i := fun i ↦
      f_t.symm_apply_eq.mpr (hft_p i).symm
    have hft_ω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (β_z ⟨sl2Geodesic t • x₁, hz_Uz⟩).realCovector (f_t x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f_t x v) =
          (sl2Geodesic t).1.mulVec ((β₀ ⟨x₁, hx₁U⟩).realCovector x v) := fun x v ↦ by
      have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f_t x v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_t (g₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g₀ x v) := by
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((h_t : S₀ → S₀) ∘ g₀) x v = _
        rw [h_t.mfderiv_diffeomorph_comp (by simp : (1 : WithTop ℕ∞) ≠ 0),
          ContinuousLinearMap.comp_apply]
      change (β_z ⟨sl2Geodesic t • x₁, hz_Uz⟩).realCovector (h_t (g₀ x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f_t x v) = _
      rw [hcomp, hh_tω, (TranslationStructure.isLinearlyDeformedBy_iff).mp hdef, hg₀ω]
    -- Local `GL(d, ℤ)` chart linearity at `x₁`
    obtain ⟨W_lin, M, hWlin_o, hx₁Wlin, hWlin_sub, hWlin_ez, hWlin_eq⟩ :=
      local_sl2_linear_of_integralPeriodManifold (A := A) (sl2Geodesic t) he he_z
        (hU₀_sub hx₁U) hz_ez
    have hWlin_eq' : ∀ y ∈ W_lin, sl2Geodesic t • y ∈ e_z.source ∧
        e_z (sl2Geodesic t • y) =
          (Real.exp t • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).1,
            Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (e y).2) := fun y hy ↦ by
      refine ⟨hWlin_ez y hy, ?_⟩
      rw [hWlin_eq y hy]
      ext i <;> simp [prodMatTwoRealAct_apply, sl2Geodesic_apply]
    -- Identify the rational homology transition matrix `Q` of `f_t⁻¹` with `M` using `hu_ind`
    let path_j (j : Fin d) : Path (p₀ (i₀_z j)) (p₀ (i₁_z j)) :=
      ((γp_z j).map f_t.symm.continuous).cast (hft_symm_p (i₀_z j)).symm (hft_symm_p (i₁_z j)).symm
    let Q : Matrix (Fin d) (Fin d) ℚ := fun j l ↦ b₀.repr (relClass hadm.2.1 p₀ (path_j j)) l
    have hQ_eq_M : ∀ j l : Fin d, (Q j l : ℝ) = ((M.map (Int.castRingHom ℝ)).1 j l) := by
      have hre_match : ∀ j : Fin d,
          ∑ l : Fin d, (Q j l - (M.1 j l : ℚ)) • u l = 0 := by
        intro j
        have hper_f : ((β₀ ⟨x₁, hx₁U⟩).pathPeriod (f_t.symm ∘ γ_z j)).re =
            ∑ l : Fin d, (Q j l : ℝ) * u l := by
          have h1 : (β₀ ⟨x₁, hx₁U⟩).pathPeriod (f_t.symm ∘ γ_z j) =
              relPeriod hadm.2.1 p₀ (β₀ ⟨x₁, hx₁U⟩) (relClass hadm.2.1 p₀ (path_j j)) := by
            rw [relPeriod_relClass]
            exact (translationPathPeriod_eq_pathPeriod (β₀ ⟨x₁, hx₁U⟩)
              (f_t.symm.contMDiff.comp (hγ_z j).1) (path_j j) (fun _ ↦ rfl)).symm
          rw [h1, ← b₀.sum_repr (relClass hadm.2.1 p₀ (path_j j)), map_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, hrel_per₀ ⟨x₁, hx₁U⟩ l, Rat.smul_def, Complex.mul_re]
          simp [Q, hex₁]
        have hre_ez : (e_z (sl2Geodesic t • x₁)).1 j =
            Real.exp t * ∑ l : Fin d, (Q j l : ℝ) * u l := by
          rw [← hper_f, ← pathPeriod_re_of_geodesic_pullback f_t hft_ω (hγ_z j).1,
            ← hper_z ⟨sl2Geodesic t • x₁, hz_Uz⟩ j, periodSpaceToComplex_re]
        have hre_M : (e_z (sl2Geodesic t • x₁)).1 j =
            Real.exp t * ∑ l : Fin d, ((M.1 j l : ℤ) : ℝ) * u l := by
          have h1 := congrArg (fun p : PeriodSpace d ↦ p.1 j) (hWlin_eq' x₁ hx₁Wlin).2
          simpa [hex₁, Matrix.mulVec, dotProduct] using h1
        have hsum_eq : ∑ l : Fin d, (Q j l : ℝ) * u l =
            ∑ l : Fin d, ((M.1 j l : ℤ) : ℝ) * u l :=
          mul_left_cancel₀ (Real.exp_pos t).ne' (hre_ez.symm.trans hre_M)
        have hsub0 : (∑ l : Fin d, (Q j l : ℝ) * u l) -
            (∑ l : Fin d, ((M.1 j l : ℤ) : ℝ) * u l) = 0 := sub_eq_zero.mpr hsum_eq
        rw [← Finset.sum_sub_distrib] at hsub0
        refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hsub0
        rw [Rat.smul_def, Rat.cast_sub, Rat.cast_intCast, sub_mul]
      intro j l
      have hq0 : Q j l - (M.1 j l : ℚ) = 0 :=
        Fintype.linearIndependent_iff.mp hu_ind (fun k ↦ Q j k - (M.1 j k : ℚ)) (hre_match j) l
      have hqeq : Q j l = (M.1 j l : ℚ) := sub_eq_zero.mp hq0
      rw [hqeq]
      simp
    -- Bound `‖Real.exp (-t) • M (v₂ - v₁)‖ < ρ_z / 2` coordinatewise
    have hdisp : ‖Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁)‖ < ρ_z / 2 := by
      rw [pi_norm_lt_iff (half_pos hρ_pos)]
      intro j
      have hcoord : ((M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁)) j =
          (translationPathPeriod (β₀ ⟨x₂, hx₂U⟩)
            ((Path.Homotopic.Quotient.mk (γp_z j)).map ⟨f_t.symm, f_t.symm.continuous⟩)).im -
          (translationPathPeriod (β₀ ⟨x₁, hx₁U⟩)
            ((Path.Homotopic.Quotient.mk (γp_z j)).map ⟨f_t.symm, f_t.symm.continuous⟩)).im := by
        have him_of : ∀ (y : U₀), (translationPathPeriod (β₀ y)
            ((Path.Homotopic.Quotient.mk (γp_z j)).map ⟨f_t.symm, f_t.symm.continuous⟩)).im =
            ∑ l : Fin d, (Q j l : ℝ) * (e y).2 l := fun y ↦ by
          have h1 : translationPathPeriod (β₀ y)
              ((Path.Homotopic.Quotient.mk (γp_z j)).map ⟨f_t.symm, f_t.symm.continuous⟩) =
              relPeriod hadm.2.1 p₀ (β₀ y) (relClass hadm.2.1 p₀ (path_j j)) := by
            rw [relPeriod_relClass, ← Path.Homotopic.Quotient.mk_map]
            exact (translationPathPeriod_mk_eq_of_apply_eq (β₀ y) (path_j j)
              ((γp_z j).map f_t.symm.continuous) (fun _ ↦ rfl)).symm
          rw [h1, ← b₀.sum_repr (relClass hadm.2.1 p₀ (path_j j)), map_sum, Complex.im_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, hrel_per₀ y l, Rat.smul_def, Complex.mul_im]
          simp [Q]
        rw [him_of ⟨x₂, hx₂U⟩, him_of ⟨x₁, hx₁U⟩, hex₁, hex₂, ← Finset.sum_sub_distrib]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hQ_eq_M j l, mul_sub]
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos (-t)), hcoord]
      have hz_Vj : ⟨sl2Geodesic t • x₁, hz_Uz⟩ ∈ V_j j := by
        have hz_eq : z_sub = ⟨sl2Geodesic t • x₁, hz_Uz⟩ := Subtype.ext hz_sub_eq
        exact hz_eq ▸ Set.mem_iInter.mp hz_sub_mem j
      have htj : T_j j ≤ t := (Finset.le_sup' T_j (Finset.mem_univ j)).trans ht
      exact hVj_bd j t htj ⟨sl2Geodesic t • x₁, hz_Uz⟩ hz_Vj α_def hdef h_t hh_tp hh_tω
    -- Bootstrap the vertical segment from `x₁` to `x₂` inside `e_z`
    have hseg_tgt : ∀ s ∈ Icc (0 : ℝ) 1, (u, (1 - s) • v₁ + s • v₂) ∈ e.target := fun s hs ↦
      hbox_tgt ⟨huB, hB₂'_conv hv₁B hv₂B (sub_nonneg.mpr hs.2) hs.1 (by ring)⟩
    have hboot := periodChart_geodesic_segment_bootstrap (A := A) he he_z hseg_tgt hball_tgt
      ⟨W_lin, hWlin_o, hx₁Wlin, hWlin_sub, hWlin_eq'⟩ hinit_ball hdisp 1
      ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_smul, one_smul, zero_add] at hboot
    have hdist_x₂ : dist (e_z (sl2Geodesic t • x₂)) (e_z z₀) < ρ_z := by
      have hsub_ez : e_z (sl2Geodesic t • x₂) - e_z (sl2Geodesic t • x₁) =
          (0, Real.exp (-t) • (M.map (Int.castRingHom ℝ)).1.mulVec (v₂ - v₁)) := by
        rw [hboot.2, (hWlin_eq' x₁ hx₁Wlin).2, hex₁]
        ext j
        · simp
        · simp only [Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]
          ring
      have hdist12 : dist (e_z (sl2Geodesic t • x₂)) (e_z (sl2Geodesic t • x₁)) < ρ_z / 2 := by
        rw [dist_eq_norm, hsub_ez, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
        exact hdisp
      calc dist (e_z (sl2Geodesic t • x₂)) (e_z z₀)
          ≤ dist (e_z (sl2Geodesic t • x₂)) (e_z (sl2Geodesic t • x₁)) +
              dist (e_z (sl2Geodesic t • x₁)) (e_z z₀) := dist_triangle _ _ _
        _ < ρ_z / 2 + ρ_z / 2 := add_lt_add hdist12 hinit_ball
        _ = ρ_z := add_halves ρ_z
    have hmem_Wf : ∀ y : X, y ∈ e_z.source → dist (e_z y) (e_z z₀) < ρ_z → y ∈ W_f := by
      intro y hysrc hdist
      obtain ⟨y', hy', hy'eq⟩ := hρ_ball (Metric.mem_ball.mpr hdist)
      have hyeq : y' = y := by
        have := congrArg e_z.symm hy'eq
        rwa [e_z.left_inv (hUz_sub hy'.1), e_z.left_inv hysrc] at this
      exact hyeq ▸ hy'.2
    have h1_lt : |f (π (sl2Geodesic t • x₁)) - f (π z₀)| < ε / 2 :=
      hWf_sub (hmem_Wf (sl2Geodesic t • x₁) hz_ez (hinit_ball.trans (half_lt_self hρ_pos)))
    have h2_lt : |f (π (sl2Geodesic t • x₂)) - f (π z₀)| < ε / 2 :=
      hWf_sub (hmem_Wf (sl2Geodesic t • x₂) hboot.1 hdist_x₂)
    calc |f (π (sl2Geodesic t • x₁)) - f (π (sl2Geodesic t • x₂))|
        = |(f (π (sl2Geodesic t • x₁)) - f (π z₀)) - (f (π (sl2Geodesic t • x₂)) - f (π z₀))| := by
          ring_nf
      _ ≤ |f (π (sl2Geodesic t • x₁)) - f (π z₀)| +
            |f (π (sl2Geodesic t • x₂)) - f (π z₀)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  choose V_z T_z hVz_open hzVz hVz_bd using hloc_cov
  obtain ⟨s_fin, hs_cov⟩ := hK_comp.elim_finite_subcover V_z hVz_open fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, hzVz z⟩
  have hT_exists : ∃ T_final : ℝ, ∀ z ∈ s_fin, T_z z ≤ T_final := by
    by_cases hs_ne : s_fin.Nonempty
    · exact ⟨s_fin.sup' hs_ne T_z, fun z hz ↦ Finset.le_sup' T_z hz⟩
    · exact ⟨0, fun z hz ↦ absurd ⟨z, hz⟩ hs_ne⟩
  obtain ⟨T_final, hT_ge⟩ := hT_exists
  refine ⟨T_final, fun t ht hsupp_t ↦ ?_⟩
  have hmem_K : sl2Geodesic t • x₁ ∈ K_X := by
    refine ⟨(r₁, sl2Geodesic t • π x₁), ⟨rfl, hsupp_t⟩, ?_⟩
    change r₁ • (sl2Geodesic t • (π x₁ : X)) = sl2Geodesic t • x₁
    rw [← hpm.smul_comm_posReal]
    exact congrArg (sl2Geodesic t • ·) ((radialConeHomeomorph A).apply_symm_apply x₁)
  obtain ⟨z₀, hz₀_s, htz₀⟩ := Set.mem_iUnion₂.mp (hs_cov hmem_K)
  have hbd := hVz_bd z₀ t ((hT_ge z₀ hz₀_s).trans ht) htz₀
  simpa only [hπ_sl2] using hbd

end PeriodMatrixAndObservableDecay

end Dynamics
