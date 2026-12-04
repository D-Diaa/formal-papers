module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ChartSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Homogeneous Neumann Compatibility for Interior and Normal-Collar Pushforwards

Proves that `IsNeumannCompatibleW2p` reduces to smooth compactly supported test functions
(`isNeumannCompatibleW2p_of_testFunction`), holds automatically for interior compactly supported
pieces (`isNeumannCompatibleW2p_interior`), and holds for normal-collar pushforwards of half-space
conormal Green functions (`isNeumannCompatibleW2p_chart_pushforward`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity (NormalCollarChart NormalCollarBounds)
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 3: Homogeneous Neumann Compatibility for Interior and Collar Pieces -/

section NeumannCompatibility

private lemma norm_convolution_normed_le {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : ContDiffBump (0 : Euc N)) {g : Euc N → F} {M : ℝ}
    (hg_bd : ∀ x, ‖g x‖ ≤ M) (x : Euc N) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ M := by
  change ‖∫ t, φ.normed volume t • g (x - t)‖ ≤ M
  have hint : Integrable (fun t => φ.normed volume t * M) volume :=
    ((φ.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed).mul_const M
  calc ‖∫ t, φ.normed volume t • g (x - t)‖
      ≤ ∫ t, ‖φ.normed volume t • g (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, φ.normed volume t * M := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint
          (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hg_bd (x - t)) (φ.nonneg_normed t)
    _ = (∫ t, φ.normed volume t) * M := integral_mul_const _ _
    _ = M := by rw [φ.integral_normed, one_mul]

private lemma aestronglyMeasurable_indicator_of_continuousOn_subset {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] {S T : Set (Euc N)} (hS : MeasurableSet S)
    (hST : S ⊆ T) {f : Euc N → E} (hf : ContinuousOn f S) :
    AEStronglyMeasurable (S.indicator f) (volume.restrict T) := by
  rw [aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS, inter_eq_left.2 hST]
  exact hf.aestronglyMeasurable hS

private lemma aestronglyMeasurable_indicator_of_continuousOn {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] {S T : Set (Euc N)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f : Euc N → E} (hf : ContinuousOn f S) :
    AEStronglyMeasurable (S.indicator f) (volume.restrict T) := by
  rw [aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS]
  exact (hf.mono inter_subset_left).aestronglyMeasurable (hS.inter hT)

private lemma gradient_eq_zero_of_notMem_tsupport {N : ℕ} {f : Euc N → ℝ} {x : Euc N}
    (hx : x ∉ tsupport f) : gradient f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx <| by
    have h1 := TauCeti.tsupport_iteratedGradientChain_subset f 0
    rw [TauCeti.iteratedGradientChain_zero] at h1; exact h1 h

private lemma exists_bound_gradient_testFunction {N : ℕ} (φ : 𝓓((⊤ : Opens (Euc N)), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖gradient (φ : Euc N → ℝ) x‖ ≤ M :=
  exists_bound_of_hasCompactSupport_continuous
    (φ.contDiff.gradient_right (m := 0) (by simp)).continuous
    ((φ.hasCompactSupport.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hx => subset_tsupport _ fun h0 => hx (by simp [gradient, h0]))
        (isClosed_tsupport _)))

/-- Reduction of `IsNeumannCompatibleW2p Ω p u` to smooth compactly supported test functions
`ψ : 𝓓(⊤, ℝ)` on any bounded open set `Ω ⊆ ℝ^N` (for all `1 ≤ p ≤ ∞`). -/
theorem isNeumannCompatibleW2p_of_testFunction {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : TauCeti.Wkp volume Ω p 2}
    (h : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        -∫ x in ↑Ω, (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) x *
          (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x) :
    IsNeumannCompatibleW2p Ω p u := by
  intro ψ hψ _hψ_cpt
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc N))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨R, hR_sub⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc N)).1 hΩ
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hΩ_ball : (Ω : Set (Euc N)) ⊆ ball (0 : Euc N) R' :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  let θ : Euc N → ℝ := radialBump R' (2 * R')
  have hθ_sm : ContDiff ℝ ∞ θ := contDiff_radialBump
  have hθ_cpt : HasCompactSupport θ :=
    (isCompact_closedBall (0 : Euc N) (2 * R')).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by
        by_contra hnot
        simp only [mem_closedBall, dist_zero_right, not_le] at hnot
        exact hx (radialBump_eq_zero_of_norm_ge hR'_pos.le (by linarith) hnot.le))
        isClosed_closedBall)
  let g : Euc N → ℝ := fun x => θ x * ψ x
  have hg_c1 : ContDiff ℝ 1 g := (hθ_sm.of_le (by simp)).mul hψ
  have hg_cpt : HasCompactSupport g := hθ_cpt.mul_right
  have hg_eq_on : ∀ x ∈ (Ω : Set (Euc N)), g x = ψ x ∧ gradient g x = gradient ψ x :=
    fun x hx => by
      have hev : g =ᶠ[𝓝 x] ψ := by
        filter_upwards [isOpen_ball.mem_nhds (hΩ_ball hx)] with z hz
        have hθ1 : θ z = 1 := radialBump_eq_one_of_norm_le hR'_pos.le (by linarith)
          ((mem_ball_zero_iff.1 hz).le)
        simp only [g, hθ1, one_mul]
      exact ⟨hev.eq_of_nhds, by rw [gradient, gradient, hev.fderiv_eq]⟩
  let φ : ℕ → ContDiffBump (0 : Euc N) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith }
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let gseq : ℕ → Euc N → ℝ := fun n => (φ n).normed volume ⋆[L, volume] g
  have hgseq_sm : ∀ n, ContDiff ℝ ∞ (gseq n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left L
      (φ n).contDiff_normed hg_c1.continuous.locallyIntegrable
  have hgseq_cpt : ∀ n, HasCompactSupport (gseq n) := fun n =>
    (φ n).hasCompactSupport_normed.convolution L hg_cpt
  let ψseq : ℕ → 𝓓((⊤ : Opens (Euc N)), ℝ) := fun n =>
    ⟨gseq n, hgseq_sm n, hgseq_cpt n, by simp⟩
  have hφ_lim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M0, -, hM0⟩ :=
    exists_bound_of_hasCompactSupport_continuous hg_c1.continuous hg_cpt
  obtain ⟨M1, -, hM1⟩ := exists_bound_of_hasCompactSupport_continuous
    (hg_c1.continuous_fderiv one_ne_zero) (hg_cpt.fderiv ℝ)
  have hfderiv_gseq : ∀ n x, fderiv ℝ (gseq n) x =
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g) x :=
    fun n x => by
      have h1 := hg_cpt.hasFDerivAt_convolution_right L
        (((φ n).contDiff_normed (μ := volume) (n := 0)).continuous.integrable_of_hasCompactSupport
          (μ := volume) (φ n).hasCompactSupport_normed).locallyIntegrable hg_c1 x
      rw [h1.fderiv]; rfl
  have hL_lim : Tendsto (fun n =>
      ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient (gseq n) x⟫_ℝ) atTop
      (𝓝 (∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient g x⟫_ℝ)) := by
    have hdom : Integrable (fun x =>
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * M1)
        (volume.restrict (Ω : Set (Euc N))) :=
      ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).integrable
        Fact.out).norm.mul_const M1
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
    · exact (Lp.aestronglyMeasurable _).inner
        (((hgseq_sm n).gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)
    · refine ae_of_all _ fun x => ?_
      have hgn_le : ‖gradient (gseq n) x‖ ≤ M1 := by
        rw [gradient, LinearIsometryEquiv.norm_map, hfderiv_gseq n x]
        exact norm_convolution_normed_le (φ n) hM1 x
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgn_le (norm_nonneg _))
    · refine ae_of_all _ fun x => ?_
      have hfd_lim : Tendsto (fun n => fderiv ℝ (gseq n) x) atTop (𝓝 (fderiv ℝ g x)) := by
        simp_rw [hfderiv_gseq]
        exact ContDiffBump.convolution_tendsto_right_of_continuous hφ_lim
          (hg_c1.continuous_fderiv one_ne_zero) x
      exact tendsto_const_nhds.inner
        (((InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.tendsto _).comp hfd_lim)
  have hR_lim : Tendsto (fun n =>
      -∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * gseq n x) atTop
      (𝓝 (-∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * g x)) := by
    refine Tendsto.neg ?_
    have hdom : Integrable (fun x => ‖(wkpWeakLaplacian u : Euc N → ℝ) x‖ * M0)
        (volume.restrict (Ω : Set (Euc N))) :=
      ((Lp.memLp (wkpWeakLaplacian u)).integrable Fact.out).norm.mul_const M0
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
    · exact (Lp.aestronglyMeasurable _).mul (hgseq_sm n).continuous.aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_convolution_normed_le (φ n) hM0 x) (norm_nonneg _)
    · refine ae_of_all _ fun x => tendsto_const_nhds.mul
        (ContDiffBump.convolution_tendsto_right_of_continuous hφ_lim hg_c1.continuous x)
  have hEq_seq : (fun n => ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient (gseq n) x⟫_ℝ) =
      fun n => -∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * gseq n x :=
    funext fun n => h (ψseq n)
  rw [hEq_seq] at hL_lim
  have hg_eq := tendsto_nhds_unique hL_lim hR_lim
  have hL_congr : ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient g x⟫_ℝ =
      ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient ψ x⟫_ℝ :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [(hg_eq_on x hx).2]
  have hR_congr : ∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * g x =
      ∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * ψ x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [(hg_eq_on x hx).1]
  rw [hL_congr, hR_congr] at hg_eq
  exact hg_eq

/-- Any `W^{2,p}(Ω)` function vanishing a.e. outside a compact subset `K ⊆ Ω` is automatically
homogeneous Neumann compatible (`IsNeumannCompatibleW2p`). -/
theorem isNeumannCompatibleW2p_interior {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : TauCeti.Wkp volume Ω p 2}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hu_zero : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ K → TauCeti.Wkp.value 2 u x = 0) :
    IsNeumannCompatibleW2p Ω p u := by
  refine isNeumannCompatibleW2p_of_testFunction hΩ fun ψ => ?_
  obtain ⟨ρ, hρ_sm, -, hρ_one, hρ_cpt, hρ_supp⟩ :=
    hK_cpt.exists_contDiff_cutoff Ω.isOpen hK_sub
  let φfun : Euc N → ℝ := fun x => ρ x * (ψ : Euc N → ℝ) x
  have hφ_supp : tsupport φfun ⊆ (Ω : Set (Euc N)) :=
    (closure_minimal (fun x hx => subset_tsupport _ fun h0 => by simp [φfun, h0] at hx)
      (isClosed_tsupport _)).trans hρ_supp
  let φ : 𝓓(Ω, ℝ) :=
    ⟨φfun, hρ_sm.mul ψ.contDiff, hρ_cpt.mul_right, hφ_supp⟩
  have hwd := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have hgreen := hwd.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have hgrad0 : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ K →
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x = 0 := by
    have h0 := TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 0
      (TauCeti.Wkp.lowerOrder 1 u) hK_cpt.isClosed.isOpen_compl
      (hu_zero.mono fun x hx hxK => by rw [← TauCeti.Wkp.value_succ (k := 1)]; exact hx hxK)
    rw [TauCeti.Wkp.iteratedGradient_zero] at h0
    exact h0.mono fun x hx hxK => by rw [← TauCeti.Wkp.firstOrder_one] at hx; exact hx hxK
  have hhess0 : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ K →
      TauCeti.Wkp.iteratedGradient 1 u x = 0 :=
    TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 u
      hK_cpt.isClosed.isOpen_compl hu_zero
  have hφ_eq_on : ∀ x ∈ K, (φ : Euc N → ℝ) x = (ψ : Euc N → ℝ) x ∧
      gradient (φ : Euc N → ℝ) x = gradient (ψ : Euc N → ℝ) x := fun x hx => by
    have hev : (φ : Euc N → ℝ) =ᶠ[𝓝 x] (ψ : Euc N → ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds (hρ_one hx)] with z hz
      have hρ1 : ρ z = 1 := interior_subset hz
      change ρ z * (ψ : Euc N → ℝ) z = (ψ : Euc N → ℝ) z
      simp only [hρ1, one_mul]
    exact ⟨hev.eq_of_nhds, by rw [gradient, gradient, hev.fderiv_eq]⟩
  have hφ_compl : ∀ x ∉ (Ω : Set (Euc N)), (φ : Euc N → ℝ) x = 0 ∧
      gradient (φ : Euc N → ℝ) x = 0 := fun x hx => by
    have hnot : x ∉ tsupport (φ : Euc N → ℝ) := fun h => hx (hφ_supp h)
    have hev : (φ : Euc N → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [gradient, hev.fderiv_eq]
    change (InnerProductSpace.toDual ℝ (Euc N)).symm (fderiv ℝ (fun _ => (0 : ℝ)) x) = 0
    rw [fderiv_const_apply]; simp
  have hL_set : ∫ x in ↑Ω, ⟪gradient (φ : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder (0 + 1) u) x⟫_ℝ =
      ∫ x, ⟪gradient (φ : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder (0 + 1) u) x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ_compl x hx).2, inner_zero_left]
  have hR_set : ∫ x in ↑Ω, (φ : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient (0 + 1) u x) =
      ∫ x, (φ : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient (0 + 1) u x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ_compl x hx).1, zero_smul]
  have hL : ∫ x in ↑Ω, ⟪gradient (φ : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ =
      ∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient (ψ : Euc N → ℝ) x⟫_ℝ := by
    refine integral_congr_ae (hgrad0.mono fun x hx => ?_)
    dsimp only
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one, real_inner_comm]
    by_cases hxK : x ∈ K
    · rw [(hφ_eq_on x hxK).2]
    · rw [hx hxK, inner_zero_left, inner_zero_left]
  have hR : ∫ x in ↑Ω, (φ : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 u x) =
      ∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * (ψ : Euc N → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [wkpWeakLaplacian_apply_ae u, hhess0] with x hlap hh0
    rw [hlap, smul_eq_mul, mul_comm]
    by_cases hxK : x ∈ K
    · rw [(hφ_eq_on x hxK).1]
    · rw [hh0 hxK, ContinuousLinearMap.toLinearMap_zero, map_zero, zero_mul, zero_mul]
  rw [← hL_set, ← hR_set] at hgreen
  change ∫ x in ↑Ω, ⟪gradient (φ : Euc N → ℝ) x,
      TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ =
    -∫ x in ↑Ω, (φ : Euc N → ℝ) x •
      LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 u x) at hgreen
  rw [hL, hR] at hgreen
  exact hgreen

/-! #### Auxiliary boundary cutoff sequence and collar Lipschitz bounds -/

private lemma deriv_smoothTransition_eq_zero_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases not_and_or.1 ht with hlt | hgt
  · push Not at hlt
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs =>
        Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  · push Not at hgt
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs =>
        Real.smoothTransition.one_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const]

private lemma norm_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hB t ht).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Icc ht, norm_zero]
    exact le_max_right _ _

private def bdyCutoff (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (y : Euc N) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)

private def bdyCutoffSlope (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (y : Euc N) : ℝ :=
  ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)

private lemma bdyCutoff_nonneg {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (y : Euc N) :
    0 ≤ bdyCutoff N hN n y := Real.smoothTransition.nonneg _

private lemma bdyCutoff_le_one {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (y : Euc N) :
    bdyCutoff N hN n y ≤ 1 := Real.smoothTransition.le_one _

private lemma contDiff_bdyCutoff {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ContDiff ℝ ∞ (bdyCutoff N hN n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hN⟩ : Fin N)).contDiff).sub contDiff_const)

private lemma continuous_bdyCutoffSlope {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    Continuous (bdyCutoffSlope N hN n) :=
  continuous_const.mul
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_const.mul (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous).sub
        continuous_const))

private lemma gradient_bdyCutoff {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (y : Euc N) :
    gradient (bdyCutoff N hN n) y = bdyCutoffSlope N hN n y • e0Vec N hN := by
  let p0 : Euc N →L[ℝ] ℝ := EuclideanSpace.proj (⟨0, hN⟩ : Fin N)
  have hlin : HasFDerivAt (fun z : Euc N => ((n : ℝ) + 1) * z ⟨0, hN⟩ - 1)
      (((n : ℝ) + 1) • p0) y :=
    (p0.hasFDerivAt.const_mul ((n : ℝ) + 1)).sub_const 1
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1))
      (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hfd := hst.comp_hasFDerivAt y hlin
  refine ext_inner_right ℝ fun z => ?_
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  change fderiv ℝ (Real.smoothTransition ∘ fun w : Euc N => ((n : ℝ) + 1) * w ⟨0, hN⟩ - 1) y z = _
  rw [hfd.fderiv, inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_e0Vec]
  simp [bdyCutoffSlope, p0]; ring

private lemma tendsto_bdyCutoff_one {N : ℕ} (hN : 1 ≤ N) {y : Euc N} (hy0 : 0 < y ⟨0, hN⟩) :
    Tendsto (fun n => bdyCutoff N hN n y) atTop (𝓝 1) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / y ⟨0, hN⟩)
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
  symm
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 2 / y ⟨0, hN⟩ < (n : ℝ) + 1 := by
    have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; linarith
  have h2 : 2 < ((n : ℝ) + 1) * y ⟨0, hN⟩ := (div_lt_iff₀ hy0).1 h1
  linarith

private lemma tendsto_bdyCutoffSlope_zero {N : ℕ} (hN : 1 ≤ N) {y : Euc N}
    (hy0 : 0 < y ⟨0, hN⟩) :
    Tendsto (fun n => bdyCutoffSlope N hN n y) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / y ⟨0, hN⟩)
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
  symm
  have h1 : 2 / y ⟨0, hN⟩ < (n : ℝ) + 1 := by
    have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; linarith
  have h2 : 2 < ((n : ℝ) + 1) * y ⟨0, hN⟩ := (div_lt_iff₀ hy0).1 h1
  have hnot : ((n : ℝ) + 1) * y ⟨0, hN⟩ - 1 ∉ Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
  simp only [bdyCutoffSlope, deriv_smoothTransition_eq_zero_of_not_mem_Icc hnot, mul_zero]

private lemma abs_bdyCutoffSlope_mul_abs_le {N : ℕ} (hN : 1 ≤ N) {Mst : ℝ} (hMst_nn : 0 ≤ Mst)
    (hMst : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ Mst) (n : ℕ) (y : Euc N) :
    |bdyCutoffSlope N hN n y| * |y ⟨0, hN⟩| ≤ 2 * Mst := by
  by_cases ht : ((n : ℝ) + 1) * y ⟨0, hN⟩ - 1 ∈ Icc (0 : ℝ) 1
  · have hy0_nn : 0 ≤ y ⟨0, hN⟩ := by
      nlinarith [ht.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hy0_le : ((n : ℝ) + 1) * y ⟨0, hN⟩ ≤ 2 := by linarith [ht.2]
    have hst_le : |deriv Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)| ≤ Mst := by
      simpa only [Real.norm_eq_abs] using hMst (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    calc |bdyCutoffSlope N hN n y| * |y ⟨0, hN⟩|
        = (((n : ℝ) + 1) *
            |deriv Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)|) *
            y ⟨0, hN⟩ := by
          simp only [bdyCutoffSlope, abs_mul, abs_of_nonneg hn_pos, abs_of_nonneg hy0_nn]
      _ = (((n : ℝ) + 1) * y ⟨0, hN⟩) *
            |deriv Real.smoothTransition (((n : ℝ) + 1) * y ⟨0, hN⟩ - 1)| := by ring
      _ ≤ 2 * Mst := mul_le_mul hy0_le hst_le (abs_nonneg _) (by positivity)
  · simp only [bdyCutoffSlope, deriv_smoothTransition_eq_zero_of_not_mem_Icc ht, mul_zero,
      abs_zero, zero_mul]
    positivity

private lemma normalCollar_lipschitz_bounds {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) {y_c : Euc N} (hy_c : y_c ∈ (C.W : Set (Euc N)))
    (hy_c0 : y_c ⟨0, hN⟩ = 0) {ζ : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ) (hζ_supp : tsupport ζ ⊆ (C.W : Set (Euc N)))
    (hζ_neumann : ∀ y ∈ (C.W : Set (Euc N)), y ⟨0, hN⟩ = 0 → fderiv ℝ ζ y (e0Vec N hN) = 0) :
    ∃ MA Mζ : ℝ, 0 ≤ MA ∧ 0 ≤ Mζ ∧
      (∀ y ∈ tsupport ζ, ‖(C.metricOp y - C.metricOp y_c) (e0Vec N hN)‖ ≤ MA * |y ⟨0, hN⟩|) ∧
      (∀ y ∈ tsupport ζ, |⟪gradient ζ y, e0Vec N hN⟫_ℝ| ≤ Mζ * |y ⟨0, hN⟩|) := by
  let A_c := C.metricOp y_c
  let e := eucSplitIso N hN
  have hK_cyl_exists : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < C.rNormal ∧ 0 < r₂ ∧ r₂ < C.rTang ∧
      tsupport ζ ⊆ {y : Euc N | |y ⟨0, hN⟩| ≤ r₁ ∧ ‖(e y).snd‖ ≤ r₂} := by
    by_cases hne : (tsupport ζ).Nonempty
    · obtain ⟨y₁, hy₁, hmax1⟩ := hζ_cpt.isCompact.exists_isMaxOn hne
        (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous.abs.continuousOn
      obtain ⟨y₂, hy₂, hmax2⟩ := hζ_cpt.isCompact.exists_isMaxOn hne
        ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).snd.norm.comp e.continuous).continuousOn
      have hy₁W := hζ_supp hy₁
      have hy₂W := hζ_supp hy₂
      rw [C.hW, mem_preimage, mem_normalCylinder, eucSplitIso_fst] at hy₁W hy₂W
      have hlt1 : |y₁ ⟨0, hN⟩| < C.rNormal := abs_lt.2 ⟨hy₁W.1, hy₁W.2.1⟩
      have hlt2 : ‖(e y₂).snd‖ < C.rTang := hy₂W.2.2
      refine ⟨(|y₁ ⟨0, hN⟩| + C.rNormal) / 2, (‖(e y₂).snd‖ + C.rTang) / 2,
        by linarith [abs_nonneg (y₁ ⟨0, hN⟩)], by linarith,
        by linarith [norm_nonneg (e y₂).snd], by linarith, fun y hy =>
        ⟨le_trans (hmax1 hy) (by change |y₁ ⟨0, hN⟩| ≤ _; linarith),
         le_trans (hmax2 hy) (by change ‖(e y₂).snd‖ ≤ _; linarith)⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨C.rNormal / 2, C.rTang / 2, by linarith [C.hrNormal], by linarith [C.hrNormal],
        by linarith [C.hrTang], by linarith [C.hrTang], by simp [hne]⟩
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_pos, hr₂_lt, hζ_cyl⟩ := hK_cyl_exists
  let K_cyl : Set (Euc N) := {y : Euc N | |y ⟨0, hN⟩| ≤ r₁ ∧ ‖(e y).snd‖ ≤ r₂}
  have hK_cyl_sub_W : K_cyl ⊆ (C.W : Set (Euc N)) := fun y hy => by
    rw [C.hW, mem_preimage, mem_normalCylinder, eucSplitIso_fst]
    have h1 := abs_le.1 hy.1
    exact ⟨by linarith, by linarith, by linarith [hy.2]⟩
  have hK_cyl_conv : Convex ℝ K_cyl := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have h1 : |(a • y₁ + b • y₂) ⟨0, hN⟩| ≤ r₁ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * y₁ ⟨0, hN⟩ + b * y₂ ⟨0, hN⟩|
          ≤ |a * y₁ ⟨0, hN⟩| + |b * y₂ ⟨0, hN⟩| := abs_add_le _ _
        _ = a * |y₁ ⟨0, hN⟩| + b * |y₂ ⟨0, hN⟩| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * r₁ + b * r₁ := add_le_add
            (mul_le_mul_of_nonneg_left hy₁.1 ha) (mul_le_mul_of_nonneg_left hy₂.1 hb)
        _ = r₁ := by rw [← add_mul, hab, one_mul]
    have h2 : ‖(e (a • y₁ + b • y₂)).snd‖ ≤ r₂ := by
      rw [map_add, map_smul, map_smul]
      change ‖a • (e y₁).snd + b • (e y₂).snd‖ ≤ r₂
      calc ‖a • (e y₁).snd + b • (e y₂).snd‖
          ≤ ‖a • (e y₁).snd‖ + ‖b • (e y₂).snd‖ := norm_add_le _ _
        _ = a * ‖(e y₁).snd‖ + b * ‖(e y₂).snd‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * r₂ + b * r₂ := add_le_add
            (mul_le_mul_of_nonneg_left hy₁.2 ha) (mul_le_mul_of_nonneg_left hy₂.2 hb)
        _ = r₂ := by rw [← add_mul, hab, one_mul]
    exact ⟨h1, h2⟩
  have hK_cyl_cpt : IsCompact K_cyl := by
    have hcl : IsClosed K_cyl :=
      (isClosed_le (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous.abs
        continuous_const).inter
        (isClosed_le ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).snd.norm.comp e.continuous)
          continuous_const)
    have hbdd : Bornology.IsBounded (C.W : Set (Euc N)) := by
      rw [C.hW]; exact e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder _ _)
    exact isCompact_of_isClosed_isBounded hcl (hbdd.subset hK_cyl_sub_W)
  obtain ⟨MA0, hMA0⟩ := hK_cyl_cpt.exists_bound_of_continuousOn
    ((C.contDiffOn_metricOp.fderiv_of_isOpen C.W.isOpen (m := 1) (by simp)).continuousOn.mono
      hK_cyl_sub_W)
  obtain ⟨Mζ0, hMζ0⟩ := hK_cyl_cpt.exists_bound_of_continuousOn
    (((hζ_sm.gradient_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn)
  refine ⟨max MA0 0, max Mζ0 0, le_max_right _ _, le_max_right _ _, fun y hy => ?_,
    fun y hy => ?_⟩
  · let ybdy : Euc N := y - (y ⟨0, hN⟩) • e0Vec N hN
    have hyK : y ∈ K_cyl := hζ_cyl hy
    have hybdy0 : ybdy ⟨0, hN⟩ = 0 := by simp [ybdy, e0Vec_apply_zero]
    have hybdyK : ybdy ∈ K_cyl := by
      refine ⟨by rw [hybdy0, abs_zero]; exact hr₁_pos.le, ?_⟩
      have hsnd : (e ybdy).snd = (e y).snd := by
        simp [ybdy, e, map_sub, map_smul, eucSplitIso_e0Vec]
      rw [hsnd]; exact hyK.2
    have hAbdy : C.metricOp ybdy (e0Vec N hN) = A_c (e0Vec N hN) := by
      rw [C.metricOp_e0 (hK_cyl_sub_W hybdyK) hybdy0, C.metricOp_e0 hy_c hy_c0]
    have hsub : (C.metricOp y - A_c) (e0Vec N hN) =
        (C.metricOp y - C.metricOp ybdy) (e0Vec N hN) := by simp [hAbdy]
    rw [hsub]
    have hmvt : ‖C.metricOp y - C.metricOp ybdy‖ ≤ max MA0 0 * ‖y - ybdy‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => (C.contDiffOn_metricOp.contDiffAt
          (C.W.isOpen.mem_nhds (hK_cyl_sub_W hz))).differentiableAt (by simp))
        (fun z hz => (hMA0 z hz).trans (le_max_left _ _)) hK_cyl_conv hybdyK hyK
    have hnorm_diff : ‖y - ybdy‖ = |y ⟨0, hN⟩| := by
      have hdiff : y - ybdy = (y ⟨0, hN⟩) • e0Vec N hN := by dsimp [ybdy]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one]
    calc ‖(C.metricOp y - C.metricOp ybdy) (e0Vec N hN)‖
        ≤ ‖C.metricOp y - C.metricOp ybdy‖ * ‖e0Vec N hN‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖C.metricOp y - C.metricOp ybdy‖ := by rw [norm_e0Vec, mul_one]
      _ ≤ max MA0 0 * ‖y - ybdy‖ := hmvt
      _ = max MA0 0 * |y ⟨0, hN⟩| := by rw [hnorm_diff]
  · let ybdy : Euc N := y - (y ⟨0, hN⟩) • e0Vec N hN
    have hyK : y ∈ K_cyl := hζ_cyl hy
    have hybdy0 : ybdy ⟨0, hN⟩ = 0 := by simp [ybdy, e0Vec_apply_zero]
    have hybdyK : ybdy ∈ K_cyl := by
      refine ⟨by rw [hybdy0, abs_zero]; exact hr₁_pos.le, ?_⟩
      have hsnd : (e ybdy).snd = (e y).snd := by
        simp [ybdy, e, map_sub, map_smul, eucSplitIso_e0Vec]
      rw [hsnd]; exact hyK.2
    have hg0 : ⟪gradient ζ ybdy, e0Vec N hN⟫_ℝ = 0 := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      exact hζ_neumann ybdy (hK_cyl_sub_W hybdyK) hybdy0
    have hmvt : ‖gradient ζ y - gradient ζ ybdy‖ ≤ max Mζ0 0 * ‖y - ybdy‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => ((hζ_sm.gradient_right (m := ∞) (by simp)).differentiable (by simp) z))
        (fun z hz => (hMζ0 z hz).trans (le_max_left _ _)) hK_cyl_conv hybdyK hyK
    have hnorm_diff : ‖y - ybdy‖ = |y ⟨0, hN⟩| := by
      have hdiff : y - ybdy = (y ⟨0, hN⟩) • e0Vec N hN := by dsimp [ybdy]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one]
    calc |⟪gradient ζ y, e0Vec N hN⟫_ℝ|
        = ‖⟪gradient ζ y - gradient ζ ybdy, e0Vec N hN⟫_ℝ‖ := by
            rw [inner_sub_left, hg0, sub_zero, Real.norm_eq_abs]
      _ ≤ ‖gradient ζ y - gradient ζ ybdy‖ * ‖e0Vec N hN‖ := norm_inner_le_norm _ _
      _ = ‖gradient ζ y - gradient ζ ybdy‖ := by rw [norm_e0Vec, mul_one]
      _ ≤ max Mζ0 0 * ‖y - ybdy‖ := hmvt
      _ = max Mζ0 0 * |y ⟨0, hN⟩| := by rw [hnorm_diff]

private lemma chart_pushforward_green_split {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (hΩ : Bornology.IsBounded (Ω : Set (Euc N))) (C : NormalCollarChart hN Ω)
    (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ζ ρW : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (Euc N))) (hρW_sm : ContDiff ℝ ∞ ρW)
    (hρW_one : tsupport ζ ⊆ interior (ρW ⁻¹' {1})) (hρW_cpt : HasCompactSupport ρW)
    (hρW_supp : tsupport ρW ⊆ (C.W : Set (Euc N)))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2)
    (φ : 𝓓((⊤ : Opens (Euc N)), ℝ)) (n : ℕ) :
    let u := chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w
    let UΩ : Opens (Euc N) := C.U ⊓ Ω
    (∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => bdyCutoff N hN n (C.Ψ z) *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
            gradient (φ : Euc N → ℝ) z⟫_ℝ) x) +
      (∫ x in (UΩ : Set (Euc N)), (φ : Euc N → ℝ) x *
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (fderiv ℝ C.Ψ x).adjoint (gradient (bdyCutoff N hN n) (C.Ψ x))⟫_ℝ) =
      -∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => bdyCutoff N hN n (C.Ψ z) *
          ((wkpWeakLaplacian u : Euc N → ℝ) z * (φ : Euc N → ℝ) z)) x := by
  intro u UΩ
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set (Euc N))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨Mst, hMst_nn, hMst⟩ := norm_deriv_smoothTransition_le
  let χ := bdyCutoff N hN n
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_bdyCutoff hN n
  let φnFun : Euc N → ℝ := fun x =>
    chartCutoffDom C (fun y => χ y * ρW y) x * (φ : Euc N → ℝ) x
  have hφn_supp_W : tsupport (fun y => χ y * ρW y) ⊆ (C.W : Set (Euc N)) :=
    (closure_minimal (fun y hy => subset_tsupport _ fun h0 => by simp [h0] at hy)
      (isClosed_tsupport _)).trans hρW_supp
  have hφn_cpt_W : HasCompactSupport (fun y => χ y * ρW y) := hρW_cpt.mul_left
  have hφn_sm : ContDiff ℝ ∞ φnFun :=
    (contDiff_chartCutoffDom C (hχ_sm.mul hρW_sm) hφn_cpt_W hφn_supp_W).mul φ.contDiff
  have hφn_cpt : HasCompactSupport φnFun :=
    (hasCompactSupport_chartCutoffDom C hφn_cpt_W hφn_supp_W).mul_right
  have hφn_supp_Ω : tsupport φnFun ⊆ (Ω : Set (Euc N)) := by
    have hK_cl : IsClosed (tsupport ρW ∩ {y : Euc N | 1 / ((n : ℝ) + 1) ≤ y ⟨0, hN⟩}) :=
      (isClosed_tsupport _).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous)
    have hsub_y : tsupport (fun y => χ y * ρW y) ⊆
        tsupport ρW ∩ {y : Euc N | 1 / ((n : ℝ) + 1) ≤ y ⟨0, hN⟩} :=
      closure_minimal (fun y hy => ⟨subset_tsupport _ fun h0 => by simp [h0] at hy, by
        by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le] at hlt
        have hle0 : ((n : ℝ) + 1) * y ⟨0, hN⟩ - 1 ≤ 0 := by
          have := (lt_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).1 hlt; linarith
        have h0 : χ y = 0 := Real.smoothTransition.zero_of_nonpos hle0
        exact hy (by simp [h0])⟩) hK_cl
    have hsub1 : tsupport φnFun ⊆ tsupport (chartCutoffDom C (fun y => χ y * ρW y)) :=
      closure_minimal (fun x hx => subset_tsupport _ fun h0 => by simp [φnFun, h0] at hx)
        (isClosed_tsupport _)
    exact hsub1.trans <|
      (tsupport_chartCutoffDom_subset_image C hφn_cpt_W hφn_supp_W).trans
      fun x ⟨y, hy, hxy⟩ => hxy ▸ (C.hmem y (hρW_supp (hsub_y hy).1)).2
        (lt_of_lt_of_le (by positivity) (hsub_y hy).2)
  let φn : 𝓓(Ω, ℝ) := ⟨φnFun, hφn_sm, hφn_cpt, hφn_supp_Ω⟩
  let Ku : Set (Euc N) := C.Φ '' tsupport ζ
  have hKu_cpt : IsCompact Ku :=
    hζ_cpt.isCompact.image_of_continuousOn (C.hΦ_smooth.continuousOn.mono hζ_supp)
  have hu_zero_Ku : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ Ku → TauCeti.Wkp.value 2 u x = 0 := by
    filter_upwards [value_chartPushforwardWkp2L_ae C B hpt hζ_sm hζ_cpt hζ_supp w] with x hx hxKu
    rw [hx]; change (UΩ : Set (Euc N)).indicator _ x = 0
    by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
    · rw [Set.indicator_of_mem hxUΩ]
      have hnot : C.Ψ x ∉ tsupport ζ := fun h => hxKu ⟨C.Ψ x, h, C.hright hxUΩ.1⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · rw [Set.indicator_of_notMem hxUΩ]
  have hgradu_zero_Ku : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ Ku →
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x = 0 := by
    have h0 := TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 0
      (TauCeti.Wkp.lowerOrder 1 u) hKu_cpt.isClosed.isOpen_compl
      (hu_zero_Ku.mono fun x hx hxK => by rw [← TauCeti.Wkp.value_succ (k := 1)]; exact hx hxK)
    rw [TauCeti.Wkp.iteratedGradient_zero] at h0
    exact h0.mono fun x hx hxK => by rw [← TauCeti.Wkp.firstOrder_one] at hx; exact hx hxK
  have hhessu_zero_Ku : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ Ku →
      TauCeti.Wkp.iteratedGradient 1 u x = 0 :=
    TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 u
      hKu_cpt.isClosed.isOpen_compl hu_zero_Ku
  have hφn_on_Ku : ∀ x ∈ Ku, (φn : Euc N → ℝ) x = χ (C.Ψ x) * (φ : Euc N → ℝ) x ∧
      gradient (φn : Euc N → ℝ) x = χ (C.Ψ x) • gradient (φ : Euc N → ℝ) x +
        (φ : Euc N → ℝ) x • ((fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))) := by
    intro x hxKu
    obtain ⟨y, hyζ, rfl⟩ := hxKu
    have hxU : C.Φ y ∈ (C.U : Set (Euc N)) := C.hmaps_Φ (hζ_supp hyζ)
    have hopen : IsOpen ((C.U : Set (Euc N)) ∩ C.Ψ ⁻¹' interior (ρW ⁻¹' {1})) :=
      C.hΨ_smooth.continuousOn.isOpen_inter_preimage C.U.isOpen isOpen_interior
    have hmem : C.Φ y ∈ (C.U : Set (Euc N)) ∩ C.Ψ ⁻¹' interior (ρW ⁻¹' {1}) :=
      ⟨hxU, by rw [mem_preimage, C.hleft (hζ_supp hyζ)]; exact hρW_one hyζ⟩
    have hev : (φn : Euc N → ℝ) =ᶠ[𝓝 (C.Φ y)]
        (fun z => χ (C.Ψ z)) * (φ : Euc N → ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hρ1 : ρW (C.Ψ z) = 1 := interior_subset hz.2
      change chartCutoffDom C (fun w => χ w * ρW w) z * (φ : Euc N → ℝ) z = _
      simp only [chartCutoffDom_apply_of_mem C _ hz.1, hρ1, mul_one, Pi.mul_apply]
    refine ⟨hev.eq_of_nhds, ?_⟩
    have hΨd := (C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds hxU)).differentiableAt (by simp)
    have hχΨd : HasFDerivAt (fun z => χ (C.Ψ z))
        ((fderiv ℝ χ (C.Ψ (C.Φ y))).comp (fderiv ℝ C.Ψ (C.Φ y))) (C.Φ y) :=
      (hχ_sm.differentiable (by simp) _).hasFDerivAt.comp (C.Φ y) hΨd.hasFDerivAt
    have hφd := (φ.contDiff.differentiable (by simp) (C.Φ y)).hasFDerivAt
    have hprod := hχΨd.mul hφd
    refine ext_inner_right ℝ fun z => ?_
    rw [gradient, hev.fderiv_eq, ← gradient, ← InnerProductSpace.toDual_apply_apply,
      toDual_gradient, hprod.fderiv, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply, smul_eq_mul, smul_eq_mul]
  have hφn_compl : ∀ x ∉ (Ω : Set (Euc N)), (φn : Euc N → ℝ) x = 0 ∧
      gradient (φn : Euc N → ℝ) x = 0 := fun x hx => by
    have hnot : x ∉ tsupport (φn : Euc N → ℝ) := fun h => hx (hφn_supp_Ω h)
    have hev : (φn : Euc N → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [gradient, hev.fderiv_eq]
    change (InnerProductSpace.toDual ℝ (Euc N)).symm (fderiv ℝ (fun _ => (0 : ℝ)) x) = 0
    rw [fderiv_const_apply]; simp
  obtain ⟨Mφ, _, hMφ⟩ :=
    exists_bound_of_hasCompactSupport_continuous φ.continuous φ.hasCompactSupport
  obtain ⟨Mgφ, _, hMgφ⟩ := exists_bound_gradient_testFunction φ
  have hχ_meas : AEStronglyMeasurable
      (fun x => (UΩ : Set (Euc N)).indicator (fun z => χ (C.Ψ z)) x)
      (volume.restrict (Ω : Set (Euc N))) :=
    aestronglyMeasurable_indicator_of_continuousOn_subset UΩ.isOpen.measurableSet
      inter_subset_right
      (hχ_sm.continuous.continuousOn.comp (C.hΨ_smooth.continuousOn.mono inter_subset_left)
        (fun _ hx => C.hmaps_Ψ hx.1))
  have hI1_int : Integrable (fun x => (UΩ : Set (Euc N)).indicator
      (fun z => χ (C.Ψ z) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
        gradient (φ : Euc N → ℝ) z⟫_ℝ) x) (volume.restrict (Ω : Set (Euc N))) := by
    have hdom : Integrable (fun x => ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * Mgφ)
        (volume.restrict (Ω : Set (Euc N))) :=
      ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).integrable
        Fact.out).norm.mul_const Mgφ
    refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (hχ_meas.mul ((Lp.aestronglyMeasurable
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).inner
        (φ.contDiff.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)).congr
        (ae_of_all _ fun x => by by_cases hx : x ∈ (UΩ : Set (Euc N)) <;> simp [hx])
    · by_cases hx : x ∈ (UΩ : Set (Euc N))
      · have hχ0 : 0 ≤ χ (C.Ψ x) := bdyCutoff_nonneg hN n (C.Ψ x)
        rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg hχ0]
        calc χ (C.Ψ x) * ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
              gradient (φ : Euc N → ℝ) x⟫_ℝ‖
            ≤ 1 * (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * Mgφ) :=
              mul_le_mul (bdyCutoff_le_one hN n (C.Ψ x))
                ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hMgφ x) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ = ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * Mgφ := one_mul _
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hMgφ 0))
  have hI2_int : Integrable (fun x => (UΩ : Set (Euc N)).indicator
      (fun z => (φ : Euc N → ℝ) z *
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
          (fderiv ℝ C.Ψ z).adjoint (gradient χ (C.Ψ z))⟫_ℝ) x)
      (volume.restrict (Ω : Set (Euc N))) := by
    have hB : 0 ≤ Mφ * (B.L * (((n : ℝ) + 1) * Mst)) := by
      have : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
      have : 0 ≤ B.L := by linarith [B.hL]
      positivity
    have hdom : Integrable (fun x => (Mφ * (B.L * (((n : ℝ) + 1) * Mst))) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖)
        (volume.restrict (Ω : Set (Euc N))) :=
      (((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).integrable
        Fact.out).norm).const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
    · let adjCLM : (Euc N →L[ℝ] Euc N) →L[ℝ] (Euc N →L[ℝ] Euc N) :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc N)
          (F := Euc N)).toContinuousLinearEquiv.toContinuousLinearMap
      have hvec_cont : ContinuousOn (fun z => (fderiv ℝ C.Ψ z).adjoint (gradient χ (C.Ψ z)))
          (UΩ : Set (Euc N)) :=
        (adjCLM.continuous.comp_continuousOn
          ((C.hΨ_smooth.continuousOn_fderiv_of_isOpen C.U.isOpen (by simp)).mono
            inter_subset_left)).clm_apply
          ((hχ_sm.gradient_right (m := 0) (by simp)).continuous.comp_continuousOn
            (C.hΨ_smooth.continuousOn.mono inter_subset_left))
      have hvec_asm := aestronglyMeasurable_indicator_of_continuousOn_subset
        UΩ.isOpen.measurableSet inter_subset_right hvec_cont
      exact (φ.continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).inner
          hvec_asm)).congr (ae_of_all _ fun x => by
            by_cases hx : x ∈ (UΩ : Set (Euc N)) <;> simp [hx])
    · by_cases hx : x ∈ (UΩ : Set (Euc N))
      · rw [Set.indicator_of_mem hx, norm_mul]
        have hgradχ_le : ‖gradient χ (C.Ψ x)‖ ≤ ((n : ℝ) + 1) * Mst := by
          rw [gradient_bdyCutoff, norm_smul, norm_e0Vec, mul_one, Real.norm_eq_abs,
            bdyCutoffSlope, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using hMst _) (by positivity)
        have hadj_le : ‖(fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))‖ ≤
            B.L * (((n : ℝ) + 1) * Mst) := by
          calc ‖(fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))‖
              ≤ ‖(fderiv ℝ C.Ψ x).adjoint‖ * ‖gradient χ (C.Ψ x)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ C.Ψ x‖ * ‖gradient χ (C.Ψ x)‖ := by rw [LinearIsometryEquiv.norm_map]
            _ ≤ B.L * (((n : ℝ) + 1) * Mst) :=
                mul_le_mul (B.norm_fderiv_Ψ_le (by norm_num) hx.1) hgradχ_le (norm_nonneg _)
                  (by linarith [B.hL])
        calc ‖(φ : Euc N → ℝ) x‖ *
              ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
                (fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))⟫_ℝ‖
            ≤ Mφ * (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ *
                (B.L * (((n : ℝ) + 1) * Mst))) :=
              mul_le_mul (hMφ x) ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hadj_le (norm_nonneg _)))
                (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0))
          _ = (Mφ * (B.L * (((n : ℝ) + 1) * Mst))) *
                ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ := by ring
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg hB (norm_nonneg _)
  have hgr := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient
    0 u).integral_inner_gradient_eq_neg_integral_smul_trace φn
  have hL_set : ∫ x in ↑Ω, ⟪gradient (φn : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder (0 + 1) u) x⟫_ℝ =
      ∫ x, ⟪gradient (φn : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder (0 + 1) u) x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφn_compl x hx).2, inner_zero_left]
  have hR_set : ∫ x in ↑Ω, (φn : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient (0 + 1) u x) =
      ∫ x, (φn : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient (0 + 1) u x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφn_compl x hx).1, zero_smul]
  rw [← hL_set, ← hR_set] at hgr
  change ∫ x in ↑Ω, ⟪gradient (φn : Euc N → ℝ) x,
      TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ =
    -∫ x in ↑Ω, (φn : Euc N → ℝ) x •
      LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 u x) at hgr
  have hL_eq : ∫ x in ↑Ω, ⟪gradient (φn : Euc N → ℝ) x,
        TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ =
      (∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => χ (C.Ψ z) * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
          gradient (φ : Euc N → ℝ) z⟫_ℝ) x) +
      (∫ x in (UΩ : Set (Euc N)), (φ : Euc N → ℝ) x *
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))⟫_ℝ) := by
    have hBn_eq : ∫ x in (UΩ : Set (Euc N)), (φ : Euc N → ℝ) x *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
            (fderiv ℝ C.Ψ x).adjoint (gradient χ (C.Ψ x))⟫_ℝ =
        ∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
          (fun z => (φ : Euc N → ℝ) z *
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
              (fderiv ℝ C.Ψ z).adjoint (gradient χ (C.Ψ z))⟫_ℝ) x := by
      rw [integral_indicator UΩ.isOpen.measurableSet,
        Measure.restrict_restrict UΩ.isOpen.measurableSet,
        inter_eq_left.2 (SetLike.coe_subset_coe.mpr (inf_le_right : UΩ ≤ Ω))]
    rw [hBn_eq, ← integral_add hI1_int hI2_int]
    refine integral_congr_ae ?_
    filter_upwards [hgradu_zero_Ku, ae_restrict_mem Ω.isOpen.measurableSet] with x hx0 hxΩ
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one, real_inner_comm]
    by_cases hxKu : x ∈ Ku
    · have hxUΩ : x ∈ (UΩ : Set (Euc N)) :=
        ⟨by rcases hxKu with ⟨y, hy, rfl⟩; exact C.hmaps_Φ (hζ_supp hy), hxΩ⟩
      rw [Set.indicator_of_mem hxUΩ, Set.indicator_of_mem hxUΩ, (hφn_on_Ku x hxKu).2,
        inner_add_right, inner_smul_right, inner_smul_right]
    · rw [hx0 hxKu, inner_zero_left]
      by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
      · rw [Set.indicator_of_mem hxUΩ, Set.indicator_of_mem hxUΩ, hx0 hxKu,
          inner_zero_left, inner_zero_left, mul_zero, mul_zero, add_zero]
      · rw [Set.indicator_of_notMem hxUΩ, Set.indicator_of_notMem hxUΩ, add_zero]
  have hR_eq : ∫ x in ↑Ω, (φn : Euc N → ℝ) x •
        LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 u x) =
      ∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => χ (C.Ψ z) *
          ((wkpWeakLaplacian u : Euc N → ℝ) z * (φ : Euc N → ℝ) z)) x := by
    refine integral_congr_ae ?_
    filter_upwards [wkpWeakLaplacian_apply_ae u, hhessu_zero_Ku,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hlap hh0 hxΩ
    by_cases hxKu : x ∈ Ku
    · have hxUΩ : x ∈ (UΩ : Set (Euc N)) :=
        ⟨by rcases hxKu with ⟨y, hy, rfl⟩; exact C.hmaps_Φ (hζ_supp hy), hxΩ⟩
      rw [Set.indicator_of_mem hxUΩ, hlap, smul_eq_mul, (hφn_on_Ku x hxKu).1]
      ring
    · rw [hh0 hxKu, ContinuousLinearMap.toLinearMap_zero, map_zero, smul_zero]
      by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
      · rw [Set.indicator_of_mem hxUΩ, hlap, hh0 hxKu, ContinuousLinearMap.toLinearMap_zero,
          map_zero, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem hxUΩ]
  rw [hL_eq, hR_eq] at hgr
  exact hgr

private lemma chart_pushforward_T1_integrable {N : ℕ} {hN : 1 ≤ N}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A_c : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2)
    (ψeff : 𝓓((⊤ : Opens (Euc N)), ℝ)) (n : ℕ) :
    Integrable (fun y => bdyCutoffSlope N hN n y *
      ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
        (ψeff : Euc N → ℝ) y)
      (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))) := by
  let H := upperHalfSpaceOpen N hN
  obtain ⟨Mst, hMst_nn, hMst⟩ := norm_deriv_smoothTransition_le
  obtain ⟨Mψe, _, hMψe⟩ :=
    exists_bound_of_hasCompactSupport_continuous ψeff.continuous ψeff.hasCompactSupport
  have hfinHK : IsFiniteMeasure (volume.restrict (H ∩ tsupport (ψeff : Euc N → ℝ) : Set (Euc N))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt
        ψeff.hasCompactSupport.isCompact.measure_lt_top⟩
  have hgrad_K : IntegrableOn
      (fun y => ‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖)
      (H ∩ tsupport (ψeff : Euc N → ℝ)) volume :=
    (A_c.integrable_comp
      (((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)).integrable Fact.out)).norm
  have hdom : Integrable ((tsupport (ψeff : Euc N → ℝ)).indicator (fun y =>
      (((n : ℝ) + 1) * Mst * Mψe) *
        ‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖))
      (volume.restrict (H : Set (Euc N))) := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet, Set.inter_comm]
    exact hgrad_K.const_mul _
  refine hdom.mono' (((continuous_bdyCutoffSlope hN n).aestronglyMeasurable.mul
    ((A_c.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))).inner
      aestronglyMeasurable_const)).mul ψeff.continuous.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport (ψeff : Euc N → ℝ)
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
    have hg_le : ‖bdyCutoffSlope N hN n y‖ ≤ ((n : ℝ) + 1) * Mst := by
      rw [bdyCutoffSlope, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hMst _) (by positivity)
    let gw := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y
    have hinn_le : ‖⟪A_c gw, e0Vec N hN⟫_ℝ‖ ≤ ‖A_c gw‖ := by
      simpa only [norm_e0Vec, mul_one] using norm_inner_le_norm (A_c gw) (e0Vec N hN)
    calc ‖bdyCutoffSlope N hN n y‖ * ‖⟪A_c gw, e0Vec N hN⟫_ℝ‖ * ‖(ψeff : Euc N → ℝ) y‖
        ≤ (((n : ℝ) + 1) * Mst * ‖A_c gw‖) * Mψe :=
          mul_le_mul (mul_le_mul hg_le hinn_le (norm_nonneg _) (by positivity)) (hMψe y)
            (norm_nonneg _) (by positivity)
      _ = (((n : ℝ) + 1) * Mst * Mψe) * ‖A_c gw‖ := by ring
  · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]

private lemma chart_pushforward_T1_tendsto_zero {N : ℕ} {hN : 1 ≤ N}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A_c : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2)
    (hw_green : ∀ ψ : 𝓓((⊤ : Opens (Euc N)), ℝ),
      ∫ y in (upperHalfSpaceOpen N hN : Set (Euc N)),
          ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
            gradient (ψ : Euc N → ℝ) y⟫_ℝ =
        -∫ y in (upperHalfSpaceOpen N hN : Set (Euc N)),
          (wkpTraceOperatorL (upperHalfSpaceOpen N hN) A_c p w : Euc N → ℝ) y *
            (ψ : Euc N → ℝ) y)
    (ψeff : 𝓓((⊤ : Opens (Euc N)), ℝ)) :
    Tendsto (fun n => ∫ y in (upperHalfSpaceOpen N hN : Set (Euc N)),
      bdyCutoffSlope N hN n y *
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
        (ψeff : Euc N → ℝ) y) atTop (𝓝 0) := by
  let H := upperHalfSpaceOpen N hN
  let T1 : ℕ → ℝ := fun n => ∫ y in (H : Set (Euc N)), bdyCutoffSlope N hN n y *
    ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
      (ψeff : Euc N → ℝ) y
  let ψeff_n : ℕ → 𝓓((⊤ : Opens (Euc N)), ℝ) := fun n =>
    ⟨bdyCutoff N hN n * (ψeff : Euc N → ℝ),
      (contDiff_bdyCutoff hN n).mul ψeff.contDiff, ψeff.hasCompactSupport.mul_left, by simp⟩
  have hgrad_prod : ∀ n y, gradient (ψeff_n n : Euc N → ℝ) y =
      (ψeff : Euc N → ℝ) y • gradient (bdyCutoff N hN n) y +
      bdyCutoff N hN n y • gradient (ψeff : Euc N → ℝ) y := fun n y => by
    have hmul := ((contDiff_bdyCutoff hN n).differentiable (by simp) y).hasFDerivAt.mul
      (ψeff.contDiff.differentiable (by simp) y).hasFDerivAt
    refine ext_inner_right ℝ fun z => ?_
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    change fderiv ℝ (bdyCutoff N hN n * (ψeff : Euc N → ℝ)) y z = _
    rw [hmul.fderiv, add_apply, smul_apply, smul_apply, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hfin_ψ : IsFiniteMeasure (volume.restrict (H ∩ tsupport (ψeff : Euc N → ℝ) : Set (Euc N))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt
        ψeff.hasCompactSupport.isCompact.measure_lt_top⟩
  obtain ⟨Mψ0, _, hMψ0⟩ :=
    exists_bound_of_hasCompactSupport_continuous ψeff.continuous ψeff.hasCompactSupport
  obtain ⟨Mψ1, _, hMψ1⟩ := exists_bound_gradient_testFunction ψeff
  have htr_dom : Integrable ((tsupport (ψeff : Euc N → ℝ)).indicator fun y =>
      ‖(wkpTraceOperatorL H A_c p w : Euc N → ℝ) y‖ * Mψ0)
      (volume.restrict (H : Set (Euc N))) := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet, Set.inter_comm]
    exact (((Lp.memLp (wkpTraceOperatorL H A_c p w)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).integrable Fact.out).norm.mul_const Mψ0
  have hgr_dom : Integrable ((tsupport (ψeff : Euc N → ℝ)).indicator fun y =>
      ‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖ * Mψ1)
      (volume.restrict (H : Set (Euc N))) := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet, Set.inter_comm]
    exact (A_c.integrable_comp
      (((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)).integrable Fact.out)).norm.mul_const Mψ1
  have hT1_eq : ∀ n, T1 n =
      (-∫ y in (H : Set (Euc N)), bdyCutoff N hN n y *
        ((wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff : Euc N → ℝ) y)) -
      ∫ y in (H : Set (Euc N)), bdyCutoff N hN n y *
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
          gradient (ψeff : Euc N → ℝ) y⟫_ℝ := fun n => by
    have hgw := hw_green (ψeff_n n)
    have hint_B : Integrable (fun y => bdyCutoff N hN n y *
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
          gradient (ψeff : Euc N → ℝ) y⟫_ℝ) (volume.restrict (H : Set (Euc N))) := by
      refine hgr_dom.mono' ((contDiff_bdyCutoff hN n).continuous.aestronglyMeasurable.mul
        ((A_c.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))).inner
          (ψeff.contDiff.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable))
        (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ tsupport (ψeff : Euc N → ℝ)
      · rw [Set.indicator_of_mem hy, norm_mul, Real.norm_of_nonneg (bdyCutoff_nonneg hN n y)]
        calc bdyCutoff N hN n y *
              ‖⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
                gradient (ψeff : Euc N → ℝ) y⟫_ℝ‖
            ≤ 1 * (‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖ * Mψ1) :=
              mul_le_mul (bdyCutoff_le_one hN n y)
                ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hMψ1 y) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ = ‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖ * Mψ1 := one_mul _
      · rw [Set.indicator_of_notMem hy, gradient_eq_zero_of_notMem_tsupport hy,
          inner_zero_right, mul_zero, norm_zero]
    have hLHS_split : ∫ y in (H : Set (Euc N)),
          ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
            gradient (ψeff_n n : Euc N → ℝ) y⟫_ℝ =
        T1 n + ∫ y in (H : Set (Euc N)), bdyCutoff N hN n y *
          ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
            gradient (ψeff : Euc N → ℝ) y⟫_ℝ := by
      rw [← integral_add (chart_pushforward_T1_integrable A_c w ψeff n) hint_B]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hgrad_prod n y, inner_add_right, inner_smul_right, inner_smul_right, gradient_bdyCutoff,
        inner_smul_right]
      ring
    have hRHS_eq : ∫ y in (H : Set (Euc N)),
          (wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff_n n : Euc N → ℝ) y =
        ∫ y in (H : Set (Euc N)),
          bdyCutoff N hN n y *
            ((wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff : Euc N → ℝ) y) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (wkpTraceOperatorL H A_c p w : Euc N → ℝ) y *
        (bdyCutoff N hN n y * (ψeff : Euc N → ℝ) y) = _
      ring
    rw [hLHS_split, hRHS_eq] at hgw; linarith
  have hlimA : Tendsto (fun n => ∫ y in (H : Set (Euc N)),
        bdyCutoff N hN n y *
          ((wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff : Euc N → ℝ) y)) atTop
      (𝓝 (∫ y in (H : Set (Euc N)),
        (wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff : Euc N → ℝ) y)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (contDiff_bdyCutoff hN n).continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (wkpTraceOperatorL H A_c p w)).mul
          ψeff.continuous.aestronglyMeasurable))
      htr_dom (fun n => ae_of_all _ fun y => ?_) ?_
    · by_cases hy : y ∈ tsupport (ψeff : Euc N → ℝ)
      · rw [Set.indicator_of_mem hy, norm_mul, norm_mul,
          Real.norm_of_nonneg (bdyCutoff_nonneg hN n y)]
        calc bdyCutoff N hN n y *
              (‖(wkpTraceOperatorL H A_c p w : Euc N → ℝ) y‖ * ‖(ψeff : Euc N → ℝ) y‖)
            ≤ 1 * (‖(wkpTraceOperatorL H A_c p w : Euc N → ℝ) y‖ * Mψ0) :=
              mul_le_mul (bdyCutoff_le_one hN n y)
                (mul_le_mul_of_nonneg_left (hMψ0 y) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = ‖(wkpTraceOperatorL H A_c p w : Euc N → ℝ) y‖ * Mψ0 := one_mul _
      · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero,
          mul_zero, norm_zero]
    · filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with y hy
      simpa only [one_mul] using (tendsto_bdyCutoff_one hN
        ((mem_upperHalfSpaceOpen hN y).1 hy)).mul tendsto_const_nhds
  have hlimB : Tendsto (fun n => ∫ y in (H : Set (Euc N)), bdyCutoff N hN n y *
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
          gradient (ψeff : Euc N → ℝ) y⟫_ℝ) atTop
      (𝓝 (∫ y in (H : Set (Euc N)),
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
          gradient (ψeff : Euc N → ℝ) y⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (contDiff_bdyCutoff hN n).continuous.aestronglyMeasurable.mul
        ((A_c.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)))).inner
          (ψeff.contDiff.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable))
      hgr_dom (fun n => ae_of_all _ fun y => ?_) ?_
    · by_cases hy : y ∈ tsupport (ψeff : Euc N → ℝ)
      · rw [Set.indicator_of_mem hy, norm_mul, Real.norm_of_nonneg (bdyCutoff_nonneg hN n y)]
        calc bdyCutoff N hN n y *
              ‖⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
                gradient (ψeff : Euc N → ℝ) y⟫_ℝ‖
            ≤ 1 * (‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖ * Mψ1) :=
              mul_le_mul (bdyCutoff_le_one hN n y)
                ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hMψ1 y) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ = ‖A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y)‖ * Mψ1 := one_mul _
      · rw [Set.indicator_of_notMem hy, gradient_eq_zero_of_notMem_tsupport hy,
          inner_zero_right, mul_zero, norm_zero]
    · filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with y hy
      simpa only [one_mul] using (tendsto_bdyCutoff_one hN
        ((mem_upperHalfSpaceOpen hN y).1 hy)).mul tendsto_const_nhds
  have hlim_sub := hlimA.neg.sub hlimB
  have hzero : (-∫ y in (H : Set (Euc N)),
        (wkpTraceOperatorL H A_c p w : Euc N → ℝ) y * (ψeff : Euc N → ℝ) y) -
      ∫ y in (H : Set (Euc N)),
        ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
          gradient (ψeff : Euc N → ℝ) y⟫_ℝ = 0 := by
    rw [hw_green ψeff]; ring
  rw [hzero] at hlim_sub
  exact hlim_sub.congr fun n => (hT1_eq n).symm

private lemma chart_pushforward_T2_integrable_and_tendsto {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] {y_c : Euc N}
    {ζ ηeff : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (Euc N))) (hηeff_sm : ContDiff ℝ ∞ ηeff)
    (hηeff_cpt : HasCompactSupport ηeff)
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2)
    {MA Mζ : ℝ} (hMA_nn : 0 ≤ MA) (hMζ_nn : 0 ≤ Mζ)
    (hlip_A : ∀ y ∈ tsupport ζ,
      ‖(C.metricOp y - C.metricOp y_c) (e0Vec N hN)‖ ≤ MA * |y ⟨0, hN⟩|)
    (hlip_ζ : ∀ y ∈ tsupport ζ, |⟪gradient ζ y, e0Vec N hN⟫_ℝ| ≤ Mζ * |y ⟨0, hN⟩|) :
    let H := upperHalfSpaceOpen N hN
    let v := mulCptWkp2L H p hζ_sm hζ_cpt w
    let F : ℕ → Euc N → ℝ := fun n y => bdyCutoffSlope N hN n y * ηeff y *
      (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
          (C.metricOp y - C.metricOp y_c) (e0Vec N hN)⟫_ℝ)
    (∀ n, Integrable (F n) (volume.restrict (H : Set (Euc N)))) ∧
      Tendsto (fun n => ∫ y in (H : Set (Euc N)), F n y) atTop (𝓝 0) := by
  intro H v F
  let A_c := C.metricOp y_c
  obtain ⟨Mst, hMst_nn, hMst⟩ := norm_deriv_smoothTransition_le
  obtain ⟨Mη, hMη_nn, hMη⟩ :=
    exists_bound_of_hasCompactSupport_continuous hηeff_sm.continuous hηeff_cpt
  have hT2_dom_int : Integrable ((tsupport ζ).indicator fun y =>
      (2 * Mst * Mη) * (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
        MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖))
      (volume.restrict (H : Set (Euc N))) := by
    have hfinHZ : IsFiniteMeasure (volume.restrict (H ∩ tsupport ζ : Set (Euc N))) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_right).trans_lt hζ_cpt.isCompact.measure_lt_top⟩
    have hw_int : IntegrableOn (fun y => ‖TauCeti.Wkp.value 2 w y‖) (H ∩ tsupport ζ) volume :=
      (((Lp.memLp (TauCeti.Wkp.value 2 w)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)).integrable Fact.out).norm
    have hv_int : IntegrableOn
        (fun y => ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖) (H ∩ tsupport ζ) volume :=
      (((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v))).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)).integrable Fact.out).norm
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet, Set.inter_comm]
    exact ((hw_int.const_mul Mζ).add (hv_int.const_mul MA)).const_mul (2 * Mst * Mη)
  have hT2_asm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (H : Set (Euc N))) := fun n => by
    have hA_asm : AEStronglyMeasurable (fun y => (tsupport ζ).indicator
        (fun z => (C.metricOp z - A_c) (e0Vec N hN)) y) (volume.restrict (H : Set (Euc N))) :=
      aestronglyMeasurable_indicator_of_continuousOn (isClosed_tsupport _).measurableSet
        H.isOpen.measurableSet
        (((C.contDiffOn_metricOp.continuousOn.sub continuousOn_const).clm_apply
          continuousOn_const).mono hζ_supp)
    have hv_zero_ζ : ∀ᵐ y ∂volume.restrict (H : Set (Euc N)), y ∉ tsupport ζ →
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y = 0 := by
      filter_upwards [grad_mulCptWkp2L_ae H p hζ_sm hζ_cpt w] with y hy hyζ
      have hζ0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hyζ
      rw [hy, hζ0, zero_smul, gradient_eq_zero_of_notMem_tsupport hyζ, smul_zero, add_zero]
    have hterm2_asm : AEStronglyMeasurable (fun y =>
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
          (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ) (volume.restrict (H : Set (Euc N))) :=
      ((Lp.aestronglyMeasurable
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v))).inner hA_asm).congr
        (hv_zero_ζ.mono fun y hy => by
          dsimp only
          by_cases hyζ : y ∈ tsupport ζ
          · rw [Set.indicator_of_mem hyζ]
          · rw [Set.indicator_of_notMem hyζ, hy hyζ, inner_zero_left, inner_zero_left])
    have hterm1_asm : AEStronglyMeasurable (fun y =>
        TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ)
        (volume.restrict (H : Set (Euc N))) :=
      (Lp.aestronglyMeasurable (TauCeti.Wkp.value 2 w)).mul
        (((hζ_sm.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable).inner
          aestronglyMeasurable_const)
    exact ((continuous_bdyCutoffSlope hN n).aestronglyMeasurable.mul
      hηeff_sm.continuous.aestronglyMeasurable).mul (hterm1_asm.add hterm2_asm)
  have hT2_bound : ∀ n, ∀ᵐ y ∂volume.restrict (H : Set (Euc N)),
      ‖F n y‖ ≤ (tsupport ζ).indicator (fun z =>
        (2 * Mst * Mη) * (Mζ * ‖TauCeti.Wkp.value 2 w z‖ +
          MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) z‖)) y := fun n => by
    filter_upwards [grad_mulCptWkp2L_ae H p hζ_sm hζ_cpt w] with y hy
    by_cases hyζ : y ∈ tsupport ζ
    · rw [Set.indicator_of_mem hyζ]; dsimp only [F]; rw [norm_mul, norm_mul]
      have h1 : ‖TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ‖ ≤
          ‖TauCeti.Wkp.value 2 w y‖ * (Mζ * |y ⟨0, hN⟩|) := by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hlip_ζ y hyζ) (abs_nonneg _)
      have h2 : ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
          (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ‖ ≤
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖ * (MA * |y ⟨0, hN⟩|) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hlip_A y hyζ) (norm_nonneg _))
      have hsum : ‖TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
            (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ‖ ≤
          |y ⟨0, hN⟩| * (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
            MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖) := by
        calc _ ≤ ‖TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ‖ +
              ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
                (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ‖ := norm_add_le _ _
          _ ≤ ‖TauCeti.Wkp.value 2 w y‖ * (Mζ * |y ⟨0, hN⟩|) +
              ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖ * (MA * |y ⟨0, hN⟩|) :=
              add_le_add h1 h2
          _ = |y ⟨0, hN⟩| * (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
              MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖) := by ring
      calc ‖bdyCutoffSlope N hN n y‖ * ‖ηeff y‖ *
            ‖TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
              ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
                (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ‖
          ≤ (|bdyCutoffSlope N hN n y| * Mη) * (|y ⟨0, hN⟩| * (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
              MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖)) :=
            mul_le_mul
              (mul_le_mul (by rw [Real.norm_eq_abs]) (hMη y) (norm_nonneg _) (abs_nonneg _))
              hsum (norm_nonneg _) (mul_nonneg (abs_nonneg _) hMη_nn)
        _ = (|bdyCutoffSlope N hN n y| * |y ⟨0, hN⟩| * Mη) *
              (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
                MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖) := by ring
        _ ≤ (2 * Mst * Mη) * (Mζ * ‖TauCeti.Wkp.value 2 w y‖ +
              MA * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (abs_bdyCutoffSlope_mul_abs_le hN hMst_nn hMst n y) hMη_nn) (by positivity)
    · rw [Set.indicator_of_notMem hyζ]; dsimp only [F]
      rw [hy, image_eq_zero_of_notMem_tsupport hyζ, zero_smul,
        gradient_eq_zero_of_notMem_tsupport hyζ, smul_zero, add_zero, inner_zero_left,
        inner_zero_left, mul_zero, add_zero, mul_zero, norm_zero]
  refine ⟨fun n => hT2_dom_int.mono' (hT2_asm n) (hT2_bound n), ?_⟩
  have h0 : (0 : ℝ) = ∫ _ in (H : Set (Euc N)), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence _ hT2_asm hT2_dom_int hT2_bound ?_
  filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with y hy
  simpa only [zero_mul] using ((tendsto_bdyCutoffSlope_zero hN
    ((mem_upperHalfSpaceOpen hN y).1 hy)).mul tendsto_const_nhds).mul tendsto_const_nhds

private lemma chart_pushforward_Bn_eq_add {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {y_c : Euc N} (hy_c : y_c ∈ (C.W : Set (Euc N))) (hy_c0 : y_c ⟨0, hN⟩ = 0)
    {ζ ρW : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (Euc N)))
    (hρW_one : tsupport ζ ⊆ interior (ρW ⁻¹' {1}))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2)
    (φ : 𝓓((⊤ : Opens (Euc N)), ℝ)) (n : ℕ)
    {ηeff : Euc N → ℝ}
    (hηeff : ∀ y ∈ (C.W : Set (Euc N)), ηeff y = ρW y * (φ : Euc N → ℝ) (C.Φ y) *
      |(fderiv ℝ C.Φ y).det|)
    (hT1_int : Integrable (fun y => bdyCutoffSlope N hN n y *
      ⟪C.metricOp y_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
        (ζ y * ηeff y)) (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N))))
    (hT2_int : Integrable (fun y => bdyCutoffSlope N hN n y * ηeff y *
      (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
            (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)) y,
          (C.metricOp y - C.metricOp y_c) (e0Vec N hN)⟫_ℝ))
      (volume.restrict (upperHalfSpaceOpen N hN : Set (Euc N)))) :
    let H := upperHalfSpaceOpen N hN
    let u := chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w
    let v := mulCptWkp2L H p hζ_sm hζ_cpt w
    (∫ x in ((C.U ⊓ Ω : Opens (Euc N)) : Set (Euc N)), (φ : Euc N → ℝ) x *
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (fderiv ℝ C.Ψ x).adjoint (gradient (bdyCutoff N hN n) (C.Ψ x))⟫_ℝ) =
      (∫ y in (H : Set (Euc N)), bdyCutoffSlope N hN n y *
        ⟪C.metricOp y_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
          (ζ y * ηeff y)) +
      (∫ y in (H : Set (Euc N)), bdyCutoffSlope N hN n y * ηeff y *
        (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
            (C.metricOp y - C.metricOp y_c) (e0Vec N hN)⟫_ℝ)) := by
  intro H u v
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ H
  let A_c := C.metricOp y_c
  have himg : C.Φ '' (WH : Set (Euc N)) = (UΩ : Set (Euc N)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (normalCollar_cov_halfSpace_to_domain B).mapsTo hy
    · intro hx; exact ⟨C.Ψ x, (normalCollar_cov_domain_to_halfSpace B).mapsTo hx, C.hright hx.1⟩
  have hcov_int : ∫ x in (UΩ : Set (Euc N)), (φ : Euc N → ℝ) x *
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          (fderiv ℝ C.Ψ x).adjoint (gradient (bdyCutoff N hN n) (C.Ψ x))⟫_ℝ =
      ∫ y in (WH : Set (Euc N)), |(fderiv ℝ C.Φ y).det| •
        ((φ : Euc N → ℝ) (C.Φ y) *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) (C.Φ y),
            (fderiv ℝ C.Ψ (C.Φ y)).adjoint
              (gradient (bdyCutoff N hN n) (C.Ψ (C.Φ y)))⟫_ℝ) := by
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      WH.isOpen.measurableSet
      (fun y hy => ((C.hΦ_smooth.contDiffAt (C.W.isOpen.mem_nhds hy.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (normalCollar_cov_halfSpace_to_domain B).injOn _
  rw [hcov_int, ← integral_add hT1_int hT2_int]
  have hWH_H : ∫ y in (WH : Set (Euc N)), |(fderiv ℝ C.Φ y).det| •
        ((φ : Euc N → ℝ) (C.Φ y) *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) (C.Φ y),
            (fderiv ℝ C.Ψ (C.Φ y)).adjoint
              (gradient (bdyCutoff N hN n) (C.Ψ (C.Φ y)))⟫_ℝ) =
      ∫ y in (WH : Set (Euc N)),
        (bdyCutoffSlope N hN n y *
            ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
          (ζ y * ηeff y) +
        bdyCutoffSlope N hN n y * ηeff y *
          (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
              (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ)) := by
    have hgrad_u_pull := (normalCollar_cov_halfSpace_to_domain B).ae_comp
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : UΩ ≤ Ω))
        (grad_chartPushforwardWkp2L_ae C B hpt hζ_sm hζ_cpt hζ_supp w))
    have hgrad_v_res := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_right : WH ≤ H))
      (grad_mulCptWkp2L_ae H p hζ_sm hζ_cpt w)
    refine integral_congr_ae ?_
    filter_upwards [hgrad_u_pull, hgrad_v_res, ae_restrict_mem WH.isOpen.measurableSet]
      with y hgu hgv hyWH
    have hΦUΩ : C.Φ y ∈ UΩ.1 := (normalCollar_cov_halfSpace_to_domain B).mapsTo hyWH
    rw [hgu, Set.indicator_of_mem hΦUΩ, C.hleft hyWH.1, gradient_bdyCutoff, map_smul,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_left, ← C.metricOp_apply, smul_eq_mul]
    by_cases hyζ : y ∈ tsupport ζ
    · have hη_eq : ηeff y = (φ : Euc N → ℝ) (C.Φ y) * |(fderiv ℝ C.Φ y).det| := by
        have hρ1 : ρW y = 1 := interior_subset (hρW_one hyζ)
        rw [hηeff y hyWH.1, hρ1, one_mul]
      have hAc_e0 : A_c (e0Vec N hN) = e0Vec N hN := C.metricOp_e0 hy_c hy_c0
      have hsym : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y, A_c (e0Vec N hN)⟫_ℝ =
          ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ :=
        ((C.metricOp_isSymmetric y_c) _ _).symm
      have hterm1 : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y, A_c (e0Vec N hN)⟫_ℝ =
          ζ y * ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ +
          TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ := by
        rw [hgv, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, hsym, hAc_e0]
      have hdecomp : C.metricOp y (e0Vec N hN) =
          A_c (e0Vec N hN) + (C.metricOp y - A_c) (e0Vec N hN) := by simp [sub_apply]
      rw [hdecomp, inner_add_right, hterm1, hη_eq]; ring
    · have hgv0 : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y = 0 := by
        rw [show v = mulCptWkp2L H p hζ_sm hζ_cpt w from rfl, hgv,
          image_eq_zero_of_notMem_tsupport hyζ, gradient_eq_zero_of_notMem_tsupport hyζ,
          zero_smul, smul_zero, add_zero]
      have hgv0' : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
          (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)) y = 0 := hgv0
      rw [hgv0', image_eq_zero_of_notMem_tsupport hyζ, gradient_eq_zero_of_notMem_tsupport hyζ]
      simp
  rw [hWH_H]
  have hres_ind : ∫ y in (WH : Set (Euc N)),
        (bdyCutoffSlope N hN n y *
            ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
          (ζ y * ηeff y) +
        bdyCutoffSlope N hN n y * ηeff y *
          (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y,
              (C.metricOp y - A_c) (e0Vec N hN)⟫_ℝ)) =
      ∫ y in (H : Set (Euc N)), (C.W : Set (Euc N)).indicator (fun z =>
        bdyCutoffSlope N hN n z *
            ⟪A_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) z), e0Vec N hN⟫_ℝ *
          (ζ z * ηeff z) +
        bdyCutoffSlope N hN n z * ηeff z *
          (TauCeti.Wkp.value 2 w z * ⟪gradient ζ z, e0Vec N hN⟫_ℝ +
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) z,
              (C.metricOp z - A_c) (e0Vec N hN)⟫_ℝ)) y := by
    rw [integral_indicator C.W.isOpen.measurableSet,
      Measure.restrict_restrict C.W.isOpen.measurableSet]; rfl
  rw [hres_ind]
  refine integral_congr_ae ?_
  filter_upwards [grad_mulCptWkp2L_ae H p hζ_sm hζ_cpt w] with y hy
  by_cases hyW : y ∈ (C.W : Set (Euc N))
  · rw [Set.indicator_of_mem hyW]
  · rw [Set.indicator_of_notMem hyW]
    have hyζ : y ∉ tsupport ζ := fun h => hyW (hζ_supp h)
    have hgv0 : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) y = 0 := by
      rw [show v = mulCptWkp2L H p hζ_sm hζ_cpt w from rfl, hy,
        image_eq_zero_of_notMem_tsupport hyζ, gradient_eq_zero_of_notMem_tsupport hyζ,
        zero_smul, smul_zero, add_zero]
    rw [hgv0, image_eq_zero_of_notMem_tsupport hyζ, gradient_eq_zero_of_notMem_tsupport hyζ]
    simp

/-- **Homogeneous Neumann compatibility of normal-collar boundary pushforwards.**
If `w ∈ W^{2,p}(H)` satisfies the conormal Green's identity for the frozen boundary metric
`A_c = C.metricOp y_c` (`y_c ∈ C.W ∩ {y₀ = 0}`) and `ζ ∈ C^∞_c(C.W)` has vanishing normal
derivative along `{y₀ = 0}`, then `chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w` is
homogeneous Neumann compatible (`IsNeumannCompatibleW2p Ω p`). -/
theorem isNeumannCompatibleW2p_chart_pushforward {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {y_c : EuclideanSpace ℝ (Fin N)}
    (hy_c : y_c ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) (hy_c0 : y_c ⟨0, hN⟩ = 0)
    {w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2}
    (hw_green : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ∫ y in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
          ⟪C.metricOp y_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y),
            gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y⟫_ℝ =
        -∫ y in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
          (wkpTraceOperatorL (upperHalfSpaceOpen N hN) (C.metricOp y_c) p w :
            EuclideanSpace ℝ (Fin N) → ℝ) y * (ψ : EuclideanSpace ℝ (Fin N) → ℝ) y)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N))))
    (hζ_neumann : ∀ y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N))), y ⟨0, hN⟩ = 0 →
      fderiv ℝ ζ y (e0Vec N hN) = 0) :
    IsNeumannCompatibleW2p Ω p (chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let u := chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set (Euc N))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨ρW, hρW_sm, -, hρW_one, hρW_cpt, hρW_supp⟩ :=
    hζ_cpt.isCompact.exists_contDiff_cutoff C.W.isOpen hζ_supp
  obtain ⟨MA, Mζ, hMA_nn, hMζ_nn, hlip_A, hlip_ζ⟩ :=
    normalCollar_lipschitz_bounds C hy_c hy_c0 hζ_sm hζ_cpt hζ_supp hζ_neumann
  refine isNeumannCompatibleW2p_of_testFunction hΩ fun φ => ?_
  let Bn : ℕ → ℝ := fun n =>
    ∫ x in (UΩ : Set (Euc N)), (φ : Euc N → ℝ) x *
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        (fderiv ℝ C.Ψ x).adjoint (gradient (bdyCutoff N hN n) (C.Ψ x))⟫_ℝ
  have hgreen_split := fun n =>
    chart_pushforward_green_split hΩ C B hpt hζ_sm hζ_cpt hζ_supp hρW_sm hρW_one hρW_cpt hρW_supp w
      φ n
  let ηeff : Euc N → ℝ := Set.indicator (C.W : Set (Euc N)) fun y =>
    ρW y * (φ : Euc N → ℝ) (C.Φ y) * |(fderiv ℝ C.Φ y).det|
  have hηeff_supp_sub : tsupport ηeff ⊆ tsupport ρW :=
    closure_minimal (fun y hy => by
      by_cases hyW : y ∈ (C.W : Set (Euc N))
      · exact subset_tsupport _ fun h0 => hy (by simp [ηeff, Set.indicator_of_mem hyW, h0])
      · exact absurd (Set.indicator_of_notMem hyW _) hy) (isClosed_tsupport _)
  have hηeff_cpt : HasCompactSupport ηeff :=
    hρW_cpt.isCompact.of_isClosed_subset (isClosed_tsupport _) hηeff_supp_sub
  have hηeff_sm : ContDiff ℝ ∞ ηeff := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyW : y ∈ (C.W : Set (Euc N))
    · have h1 : ContDiffAt ℝ ∞ (fun z => ρW z * (φ : Euc N → ℝ) (C.Φ z) *
          |(fderiv ℝ C.Φ z).det|) y :=
        (hρW_sm.contDiffAt.mul (φ.contDiff.contDiffAt.comp y
          (C.hΦ_smooth.contDiffAt (C.W.isOpen.mem_nhds hyW)))).mul
          (C.contDiffOn_abs_det.contDiffAt (C.W.isOpen.mem_nhds hyW))
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (C.W.isOpen.mem_nhds hyW) fun z hz => Set.indicator_of_mem hz _)
    · have hnot : y ∉ tsupport ηeff := fun h => hyW (hρW_supp (hηeff_supp_sub h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot)
  let ψeff : 𝓓((⊤ : Opens (Euc N)), ℝ) :=
    ⟨fun y => ζ y * ηeff y, hζ_sm.mul hηeff_sm, hζ_cpt.mul_right, by simp⟩
  have hT1_lim := chart_pushforward_T1_tendsto_zero (C.metricOp y_c) w hw_green ψeff
  have hT2 := chart_pushforward_T2_integrable_and_tendsto C hζ_sm hζ_cpt hζ_supp hηeff_sm
    hηeff_cpt w hMA_nn hMζ_nn hlip_A hlip_ζ
  have hsum_lim : Tendsto (fun n =>
      (∫ y in (upperHalfSpaceOpen N hN : Set (Euc N)), bdyCutoffSlope N hN n y *
        ⟪C.metricOp y_c (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) y), e0Vec N hN⟫_ℝ *
        (ψeff : Euc N → ℝ) y) +
      (∫ y in (upperHalfSpaceOpen N hN : Set (Euc N)), bdyCutoffSlope N hN n y * ηeff y *
        (TauCeti.Wkp.value 2 w y * ⟪gradient ζ y, e0Vec N hN⟫_ℝ +
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
            (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)) y,
            (C.metricOp y - C.metricOp y_c) (e0Vec N hN)⟫_ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using hT1_lim.add hT2.2
  have hBn_lim : Tendsto Bn atTop (𝓝 0) :=
    hsum_lim.congr fun n =>
      (chart_pushforward_Bn_eq_add C B hpt hy_c hy_c0 hζ_sm hζ_cpt hζ_supp hρW_one w φ n
        (fun y hy => Set.indicator_of_mem hy _)
        (chart_pushforward_T1_integrable (C.metricOp y_c) w ψeff n) (hT2.1 n)).symm
  let Ku : Set (Euc N) := C.Φ '' tsupport ζ
  have hKu_cpt : IsCompact Ku :=
    hζ_cpt.isCompact.image_of_continuousOn (C.hΦ_smooth.continuousOn.mono hζ_supp)
  have hu_zero_Ku : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ Ku → TauCeti.Wkp.value 2 u x = 0 := by
    filter_upwards [value_chartPushforwardWkp2L_ae C B hpt hζ_sm hζ_cpt hζ_supp w] with x hx hxKu
    rw [hx]; change (UΩ : Set (Euc N)).indicator _ x = 0
    by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
    · rw [Set.indicator_of_mem hxUΩ, image_eq_zero_of_notMem_tsupport
        (fun h => hxKu ⟨C.Ψ x, h, C.hright hxUΩ.1⟩), zero_mul]
    · rw [Set.indicator_of_notMem hxUΩ]
  have hgradu_zero_Ku : ∀ᵐ x ∂volume.restrict ↑Ω, x ∉ Ku →
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x = 0 := by
    have h0 := TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 0
      (TauCeti.Wkp.lowerOrder 1 u) hKu_cpt.isClosed.isOpen_compl
      (hu_zero_Ku.mono fun x hx hxK => by rw [← TauCeti.Wkp.value_succ (k := 1)]; exact hx hxK)
    rw [TauCeti.Wkp.iteratedGradient_zero] at h0
    exact h0.mono fun x hx hxK => by rw [← TauCeti.Wkp.firstOrder_one] at hx; exact hx hxK
  have hhessu_zero_Ku := TauCeti.Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 u
    hKu_cpt.isClosed.isOpen_compl hu_zero_Ku
  obtain ⟨Mφ, _, hMφ⟩ :=
    exists_bound_of_hasCompactSupport_continuous φ.continuous φ.hasCompactSupport
  obtain ⟨Mgφ, _, hMgφ⟩ := exists_bound_gradient_testFunction φ
  have hχ_m : ∀ n, AEStronglyMeasurable
      (fun x => (UΩ : Set (Euc N)).indicator (fun z => bdyCutoff N hN n (C.Ψ z)) x)
      (volume.restrict (Ω : Set (Euc N))) := fun n =>
    aestronglyMeasurable_indicator_of_continuousOn_subset UΩ.isOpen.measurableSet
      inter_subset_right ((contDiff_bdyCutoff hN n).continuous.continuousOn.comp
        (C.hΨ_smooth.continuousOn.mono inter_subset_left) (fun _ hx => C.hmaps_Ψ hx.1))
  have hI_lim : Tendsto (fun n => ∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => bdyCutoff N hN n (C.Ψ z) *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) z,
            gradient (φ : Euc N → ℝ) z⟫_ℝ) x) atTop
      (𝓝 (∫ x in ↑Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        gradient (φ : Euc N → ℝ) x⟫_ℝ)) := by
    have hdom := ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).integrable
      Fact.out).norm.mul_const Mgφ
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
    · exact ((hχ_m n).mul ((Lp.aestronglyMeasurable
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))).inner
        (φ.contDiff.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)).congr
        (ae_of_all _ fun x => by by_cases hx : x ∈ (UΩ : Set (Euc N)) <;> simp [hx])
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ (UΩ : Set (Euc N))
      · rw [Set.indicator_of_mem hx, norm_mul,
          Real.norm_of_nonneg (bdyCutoff_nonneg hN n (C.Ψ x))]
        calc bdyCutoff N hN n (C.Ψ x) * ‖⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
              gradient (φ : Euc N → ℝ) x⟫_ℝ‖
            ≤ 1 * (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * Mgφ) :=
              mul_le_mul (bdyCutoff_le_one hN n (C.Ψ x))
                ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left (hMgφ x) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ = ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ * Mgφ := one_mul _
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hMgφ 0))
    · filter_upwards [hgradu_zero_Ku, ae_restrict_mem Ω.isOpen.measurableSet] with x hx0 hxΩ
      by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
      · simp only [Set.indicator_of_mem hxUΩ]
        simpa only [one_mul] using (tendsto_bdyCutoff_one hN
          ((mem_upperHalfSpaceOpen hN (C.Ψ x)).1
            ((normalCollar_cov_domain_to_halfSpace B).mapsTo hxUΩ).2)).mul tendsto_const_nhds
      · have hxnotKu : x ∉ Ku := fun ⟨y, hy, hxy⟩ => hxUΩ ⟨hxy ▸ C.hmaps_Φ (hζ_supp hy), hxΩ⟩
        simp only [Set.indicator_of_notMem hxUΩ, hx0 hxnotKu, inner_zero_left]
        exact tendsto_const_nhds
  have hJ_lim : Tendsto (fun n => -∫ x in ↑Ω, (UΩ : Set (Euc N)).indicator
        (fun z => bdyCutoff N hN n (C.Ψ z) *
          ((wkpWeakLaplacian u : Euc N → ℝ) z * (φ : Euc N → ℝ) z)) x) atTop
      (𝓝 (-∫ x in ↑Ω, (wkpWeakLaplacian u : Euc N → ℝ) x * (φ : Euc N → ℝ) x)) := by
    have hdom := ((Lp.memLp (wkpWeakLaplacian u)).integrable Fact.out).norm.mul_const Mφ
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence _
      (fun n => ?_) hdom (fun n => ?_) ?_)
    · exact ((hχ_m n).mul ((Lp.aestronglyMeasurable (wkpWeakLaplacian u)).mul
        φ.continuous.aestronglyMeasurable)).congr
        (ae_of_all _ fun x => by by_cases hx : x ∈ (UΩ : Set (Euc N)) <;> simp [hx])
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ (UΩ : Set (Euc N))
      · rw [Set.indicator_of_mem hx, norm_mul, norm_mul,
          Real.norm_of_nonneg (bdyCutoff_nonneg hN n (C.Ψ x))]
        have h1 : bdyCutoff N hN n (C.Ψ x) * (‖(wkpWeakLaplacian u : Euc N → ℝ) x‖ *
            ‖(φ : Euc N → ℝ) x‖) ≤ 1 * (‖(wkpWeakLaplacian u : Euc N → ℝ) x‖ * Mφ) :=
          mul_le_mul (bdyCutoff_le_one hN n (C.Ψ x)) (mul_le_mul_of_nonneg_left (hMφ x)
            (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        linarith
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hMφ 0))
    · filter_upwards [wkpWeakLaplacian_apply_ae u, hhessu_zero_Ku,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hlap hh0 hxΩ
      by_cases hxUΩ : x ∈ (UΩ : Set (Euc N))
      · simp only [Set.indicator_of_mem hxUΩ]
        simpa only [one_mul] using (tendsto_bdyCutoff_one hN
          ((mem_upperHalfSpaceOpen hN (C.Ψ x)).1
            ((normalCollar_cov_domain_to_halfSpace B).mapsTo hxUΩ).2)).mul tendsto_const_nhds
      · have hxnotKu : x ∉ Ku := fun ⟨y, hy, hxy⟩ => hxUΩ ⟨hxy ▸ C.hmaps_Φ (hζ_supp hy), hxΩ⟩
        simp only [Set.indicator_of_notMem hxUΩ, hlap, hh0 hxnotKu,
          ContinuousLinearMap.toLinearMap_zero, map_zero, zero_mul]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (((by simpa only [add_zero] using hI_lim.add hBn_lim :
    Tendsto _ atTop _)).congr hgreen_split) hJ_lim

end NeumannCompatibility
end TauCeti.PDE
