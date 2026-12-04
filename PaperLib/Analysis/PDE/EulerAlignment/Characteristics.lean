module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrangian Characteristic Flow, Jacobian Representation, and Sign Invariance

Lagrangian characteristic trajectories, spatial bijectivity, transport ODEs, exponential Jacobian
representations, vacuum and positivity propagation, and whole-line mass conservation for classical
`C¹` periodic (`UnitAddCircle`) and whole-line (`ℝ`) effective-flux solutions of the
one-dimensional Euler-alignment system under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.alignCharFlow`, `PDE.EulerAlignment.alignCharFlow_def`,
  `PDE.EulerAlignment.alignCharFlow_zero`, `PDE.EulerAlignment.hasDerivWithinAt_alignCharFlow`,
  `PDE.EulerAlignment.continuousOn_alignCharFlow`, `PDE.EulerAlignment.bijective_alignCharFlow`
* `PDE.EulerAlignment.hasDerivWithinAt_alignCharFlow_of_periodic`,
  `PDE.EulerAlignment.continuousOn_alignCharFlow_of_periodic`,
  `PDE.EulerAlignment.bijective_alignCharFlow_of_periodic`,
  `PDE.EulerAlignment.hasDerivWithinAt_alignCharFlow_of_line`,
  `PDE.EulerAlignment.continuousOn_alignCharFlow_of_line`,
  `PDE.EulerAlignment.bijective_alignCharFlow_of_line`
* `PDE.EulerAlignment.hasDerivWithinAt_density_along_alignCharFlow_periodic`,
  `PDE.EulerAlignment.hasDerivWithinAt_flux_along_alignCharFlow_periodic`,
  `PDE.EulerAlignment.hasDerivWithinAt_density_along_alignCharFlow_line`,
  `PDE.EulerAlignment.hasDerivWithinAt_flux_along_alignCharFlow_line`
* `PDE.EulerAlignment.density_along_alignCharFlow_eq_mul_exp_periodic`,
  `PDE.EulerAlignment.flux_along_alignCharFlow_eq_mul_exp_periodic`,
  `PDE.EulerAlignment.density_along_alignCharFlow_eq_mul_exp_line`,
  `PDE.EulerAlignment.flux_along_alignCharFlow_eq_mul_exp_line`
* `PDE.EulerAlignment.density_along_alignCharFlow_eq_zero_periodic`,
  `PDE.EulerAlignment.density_along_alignCharFlow_eq_zero_line`,
  `PDE.EulerAlignment.density_nonneg_of_isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.density_nonneg_of_isClassicalLineEffectiveSolOn`,
  `PDE.EulerAlignment.density_along_alignCharFlow_pos_periodic`,
  `PDE.EulerAlignment.density_along_alignCharFlow_pos_line`,
  `PDE.EulerAlignment.flux_nonneg_of_isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.flux_nonneg_of_isClassicalLineEffectiveSolOn`,
  `PDE.EulerAlignment.flux_pos_of_isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.flux_pos_of_isClassicalLineEffectiveSolOn`
* `PDE.EulerAlignment.integral_const_of_isClassicalLineEffectiveSolOn`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Real Topology

namespace PDE.EulerAlignment

section SlabHelpers

private lemma contDiffOn_slab_space_hasDerivAt {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ f (t, y))
      (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x) (0, 1)) x := by
  have hfd := (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact HasFDerivWithinAt.comp_hasDerivAt x hfd hsl
    (Filter.Eventually.of_forall fun y ↦ ⟨ht, mem_univ y⟩)

private lemma continuousOn_slab_space_deriv {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) (Icc 0 T ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfd_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ f (Icc 0 T ×ˢ univ) q (0, 1)) (Icc 0 T ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin hu le_rfl)
  refine hfd_cont.congr fun q hq ↦ ?_
  exact (contDiffOn_slab_space_hasDerivAt hf hq.1 q.2).deriv

private lemma intervalIntegral_const_of_pde_ab {T a b : ℝ} (hab : a ≤ b)
    {w wt : ℝ × ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hwt_cont : ContinuousOn wt (Icc 0 T ×ˢ univ))
    (hw_deriv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (wt (t, x)) (Icc 0 T) t)
    (hrhs_eq : ∀ t ∈ Icc 0 T, (∫ x in a..b, wt (t, x)) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in a..b, w (t, x)) = ∫ x in a..b, w (0, x) := by
  let M : ℝ → ℝ := fun s ↦ ∫ x in a..b, w (s, x)
  have hIcc : Icc 0 T ×ˢ Icc a b ⊆ Icc 0 T ×ˢ (univ : Set ℝ) :=
    prod_mono_right (subset_univ _)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    have hint_eq : M = fun s ↦ ∫ x in uIoc a b, w (s, x) := by
      ext s; change (∫ x in a..b, w (s, x)) = _
      rw [intervalIntegral.integral_of_le hab, uIoc_of_le hab]
    rw [hint_eq]
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hw_cont.mono hIcc)
    have : Fact (volume (uIoc a b) < ⊤) :=
      ⟨by rw [uIoc_of_le hab, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine continuousOn_of_dominated
      (fun s hs ↦ ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨hs, mem_univ x⟩)).mono
          (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      (fun s hs ↦ (ae_restrict_iff' measurableSet_uIoc).mpr <|
        Filter.Eventually.of_forall fun x hx ↦
          hC (s, x) ⟨hs, (uIoc_subset_uIcc.trans huIcc.subset) hx⟩)
      (integrable_const C)
      ((ae_restrict_iff' measurableSet_uIoc).mpr <| Filter.Eventually.of_forall fun x _ ↦
        hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩)
  have hM_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt M 0 s := fun s hs ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hs)
    set K : Set ℝ := Metric.closedBall s (ε / 2)
    have hK_Ioo : K ⊆ Ioo 0 T := (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK_Icc : K ⊆ Icc 0 T := hK_Ioo.trans Ioo_subset_Icc_self
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall s (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
        (hwt_cont.mono (prod_mono hK_Icc (subset_univ _)))
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds s (by linarith))
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
        ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x _ ↦ ⟨Ioo_subset_Icc_self hτ, mem_univ x⟩)).mono
          (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      ((hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ x⟩)).intervalIntegrable (μ := volume))
      (((hwt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ x⟩)).mono
        (uIoc_subset_uIcc.trans huIcc.subset)).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun x hx τ hτ ↦
        hC (τ, x) ⟨hτ, (uIoc_subset_uIcc.trans huIcc.subset) hx⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ τ hτ ↦
        (hw_deriv τ (hK_Icc hτ) x).hasDerivAt (Icc_mem_nhds (hK_Ioo hτ).1 (hK_Ioo hτ).2))).2
    rwa [hrhs_eq s (Ioo_subset_Icc_self hs)] at hleib
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ ↦ 0) ht_pos
      (hM_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hM_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hzero : (M t - M 0) / (t - 0) = 0 := hslope.symm
    rw [div_eq_zero_iff] at hzero
    exact hzero.resolve_right (sub_ne_zero.mpr ht_pos.ne') |> fun h ↦ by
      dsimp only [M] at h; linarith

private lemma exists_spatial_lipschitz_of_periodic_c1 {T : ℝ} (hT : 0 < T) {u : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, Periodic (fun x ↦ u (t, x)) 1) :
    ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y| := by
  have hux_cont := continuousOn_slab_space_deriv hT hu_cd
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hux_cont.mono (prod_mono_right (subset_univ _)))
  refine ⟨max C 0, le_max_right C 0, fun t ht x y ↦ ?_⟩
  have hux_bd : ∀ z : ℝ, ‖deriv (fun w ↦ u (t, w)) z‖ ≤ max C 0 := by
    intro z
    have hux_per : Periodic (fun w ↦ deriv (fun r ↦ u (t, r)) w) 1 := fun w ↦ by
      have h1 : HasDerivAt (fun r ↦ u (t, r + 1)) (deriv (fun r ↦ u (t, r)) (w + 1)) w := by
        have hd :=
          (contDiffOn_slab_space_hasDerivAt hu_cd ht (w + 1)).differentiableAt.hasDerivAt
        simpa [Function.comp_def] using hd.comp w ((hasDerivAt_id w).add_const 1)
      have h2 : (fun r ↦ u (t, r + 1)) = fun r ↦ u (t, r) := funext fun r ↦ hu_per t ht r
      rw [h2] at h1
      exact h1.unique (contDiffOn_slab_space_hasDerivAt hu_cd ht w).differentiableAt.hasDerivAt
    obtain ⟨w, hw_mem, hw_eq⟩ := hux_per.exists_mem_Ico₀ one_pos z
    have hw_icc : w ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (by simpa [zero_add] using hw_mem)
    rw [hw_eq]
    exact (hC (t, w) ⟨ht, hw_icc⟩).trans (le_max_left C 0)
  have hdiff : Differentiable ℝ (fun z ↦ u (t, z)) := fun z ↦
    (contDiffOn_slab_space_hasDerivAt hu_cd ht z).differentiableAt
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hux_bd z) (mem_univ y) (mem_univ x)

end SlabHelpers

section CharacteristicFlow

/-- Characteristic trajectory `𝒳(t) = alignCharFlow u T x₀ t` starting from `x₀` at `t = 0`
along a velocity field `u : ℝ × ℝ → ℝ` on `[0, T]`, defined via `ODE.nonautFlow`. -/
noncomputable def alignCharFlow (u : ℝ × ℝ → ℝ) (T x₀ t : ℝ) : ℝ :=
  ODE.nonautFlow (fun s x ↦ u (s, x)) 0 T 0 x₀ t

theorem alignCharFlow_def (u : ℝ × ℝ → ℝ) (T x₀ t : ℝ) :
    alignCharFlow u T x₀ t = ODE.nonautFlow (fun s x ↦ u (s, x)) 0 T 0 x₀ t := by rfl

@[simp, grind =]
theorem alignCharFlow_zero {u : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (x₀ : ℝ) :
    alignCharFlow u T x₀ 0 = x₀ :=
  ODE.nonautFlow_init _ ⟨le_rfl, hT⟩ x₀

/-- Along a continuous, spatially globally Lipschitz velocity field `u` on `[0, T] × ℝ`,
`t ↦ alignCharFlow u T x₀ t` solves `d𝒳/dt = u(t, 𝒳(t))` within `[0, T]`. -/
theorem hasDerivWithinAt_alignCharFlow {u : ℝ × ℝ → ℝ} {T L : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (alignCharFlow u T x₀) (u (t, alignCharFlow u T x₀ t)) (Icc 0 T) t :=
  ODE.hasDerivWithinAt_nonautFlow (F := fun s x ↦ u (s, x)) ⟨le_rfl, hT⟩
    (hu_cont.congr fun _ _ ↦ rfl)
    (fun s hs x y ↦ by simpa only [Real.norm_eq_abs] using hu_lip s hs x y) x₀ ht

/-- Continuity of `t ↦ alignCharFlow u T x₀ t` on `[0, T]` when `u` is continuous and globally
spatially Lipschitz on `[0, T] × ℝ`. -/
theorem continuousOn_alignCharFlow {u : ℝ × ℝ → ℝ} {T L : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)
    (x₀ : ℝ) : ContinuousOn (alignCharFlow u T x₀) (Icc 0 T) :=
  ODE.continuousOn_nonautFlow (F := fun s x ↦ u (s, x)) ⟨le_rfl, hT⟩
    (hu_cont.congr fun _ _ ↦ rfl)
    (fun s hs x y ↦ by simpa only [Real.norm_eq_abs] using hu_lip s hs x y) x₀

/-- Spatial bijectivity of the characteristic map `x₀ ↦ alignCharFlow u T x₀ t` for every
`t ∈ [0, T]` when `u` is continuous and globally spatially Lipschitz on `[0, T] × ℝ`. -/
theorem bijective_alignCharFlow {u : ℝ × ℝ → ℝ} {T L : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t) := by
  have hF_cont : ContinuousOn (Function.uncurry fun s x ↦ u (s, x)) (Icc 0 T ×ˢ univ) := by
    change ContinuousOn u (Icc 0 T ×ˢ univ); exact hu_cont
  have hF_lip : ∀ s ∈ Icc 0 T, ∀ x y : ℝ, ‖u (s, x) - u (s, y)‖ ≤ L * ‖x - y‖ :=
    fun s hs x y ↦ by simpa only [Real.norm_eq_abs] using hu_lip s hs x y
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have h1 := ODE.nonautFlow_inv ⟨le_rfl, hT⟩ ht hF_cont hF_lip x₁
    have h2 := ODE.nonautFlow_inv ⟨le_rfl, hT⟩ ht hF_cont hF_lip x₂
    change ODE.nonautFlow (fun s x ↦ u (s, x)) 0 T 0 x₁ t =
      ODE.nonautFlow (fun s x ↦ u (s, x)) 0 T 0 x₂ t at hx
    rw [← h1, ← h2, hx]
  · refine ⟨ODE.nonautFlow (fun s x ↦ u (s, x)) 0 T t y 0, ?_⟩
    exact ODE.nonautFlow_inv ht ⟨le_rfl, hT⟩ hF_cont hF_lip y

/-- Characteristic ODE satisfaction for classical `C¹` `1`-periodic effective-flux solutions. -/
theorem hasDerivWithinAt_alignCharFlow_of_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (alignCharFlow u T x₀) (u (t, alignCharFlow u T x₀ t)) (Icc 0 T) t := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, hper, _, _⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  exact hasDerivWithinAt_alignCharFlow hT.le hu_cd.continuousOn hL x₀ ht

/-- Continuity of `t ↦ alignCharFlow u T x₀ t` on `[0, T]` for classical `C¹` `1`-periodic
effective-flux solutions. -/
theorem continuousOn_alignCharFlow_of_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ) :
    ContinuousOn (alignCharFlow u T x₀) (Icc 0 T) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, hper, _, _⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  exact continuousOn_alignCharFlow hT.le hu_cd.continuousOn hL x₀

/-- Spatial bijectivity of `x₀ ↦ alignCharFlow u T x₀ t` for classical `C¹` `1`-periodic
effective-flux solutions. -/
theorem bijective_alignCharFlow_of_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, hper, _, _⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  exact bijective_alignCharFlow hT.le hu_cd.continuousOn hL ht

/-- Characteristic ODE satisfaction for classical `C¹` whole-line effective-flux solutions. -/
theorem hasDerivWithinAt_alignCharFlow_of_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (alignCharFlow u T x₀) (u (t, alignCharFlow u T x₀ t)) (Icc 0 T) t := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, _, _, _, ⟨L, _, hL⟩⟩
  exact hasDerivWithinAt_alignCharFlow hT.le hu_cd.continuousOn hL x₀ ht

/-- Continuity of `t ↦ alignCharFlow u T x₀ t` on `[0, T]` for classical `C¹` whole-line
effective-flux solutions. -/
theorem continuousOn_alignCharFlow_of_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ) :
    ContinuousOn (alignCharFlow u T x₀) (Icc 0 T) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, _, _, _, ⟨L, _, hL⟩⟩
  exact continuousOn_alignCharFlow hT.le hu_cd.continuousOn hL x₀

/-- Spatial bijectivity of `x₀ ↦ alignCharFlow u T x₀ t` for classical `C¹` whole-line
effective-flux solutions. -/
theorem bijective_alignCharFlow_of_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, _, _, _, _, ⟨L, _, hL⟩⟩
  exact bijective_alignCharFlow hT.le hu_cd.continuousOn hL ht

end CharacteristicFlow

section UnifiedTransport

private lemma hasDerivWithinAt_along_alignCharFlow {T L : ℝ} (hT : 0 < T)
    {w u : ℝ × ℝ → ℝ} (hw_cd : ContDiffOn ℝ 1 w (Icc 0 T ×ˢ univ))
    (hu_cd : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (-deriv (fun y ↦ w (t, y) * u (t, y)) x) (Icc 0 T) t)
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ w (τ, alignCharFlow u T x₀ τ))
      (-(w (t, alignCharFlow u T x₀ t) * deriv (fun y ↦ u (t, y)) (alignCharFlow u T x₀ t)))
      (Icc 0 T) t := by
  let χ := alignCharFlow u T x₀
  have hχ_deriv : HasDerivWithinAt χ (u (t, χ t)) (Icc 0 T) t :=
    hasDerivWithinAt_alignCharFlow hT.le hu_cd.continuousOn hu_lip x₀ ht
  have hpath : HasDerivWithinAt (fun τ ↦ (τ, χ τ)) (1, u (t, χ t)) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk hχ_deriv
  have hw_fderiv : HasFDerivWithinAt w
      (fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t)) (Icc 0 T ×ˢ univ) (t, χ t) :=
    (hw_cd.differentiableOn one_ne_zero (t, χ t) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (fun τ ↦ w (τ, χ τ))
      (fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (1, u (t, χ t))) (Icc 0 T) t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt t hw_fderiv hpath fun _ hτ ↦ ⟨hτ, mem_univ _⟩
  have hdt_eq : fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (1, 0) =
      -deriv (fun y ↦ w (t, y) * u (t, y)) (χ t) := by
    have h1 : HasDerivWithinAt (fun τ ↦ w (τ, χ t))
        (fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (1, 0)) (Icc 0 T) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt t hw_fderiv
        ((hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) (χ t)))
        fun _ hτ ↦ ⟨hτ, mem_univ _⟩
    exact (h1.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      ((hpde t ht (χ t)).derivWithin (uniqueDiffOn_Icc hT t ht))
  have hdx_eq : fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (0, 1) =
      deriv (fun y ↦ w (t, y)) (χ t) :=
    (contDiffOn_slab_space_hasDerivAt hw_cd ht (χ t)).deriv.symm
  have hlin : fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (1, u (t, χ t)) =
      fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (1, 0) +
        u (t, χ t) * fderivWithin ℝ w (Icc 0 T ×ˢ univ) (t, χ t) (0, 1) := by
    have hsplit : (1, u (t, χ t)) = ((1, 0) : ℝ × ℝ) + u (t, χ t) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hw_dx : HasDerivAt (fun y ↦ w (t, y)) (deriv (fun y ↦ w (t, y)) (χ t)) (χ t) :=
    (contDiffOn_slab_space_hasDerivAt hw_cd ht (χ t)).differentiableAt.hasDerivAt
  have hu_dx : HasDerivAt (fun y ↦ u (t, y)) (deriv (fun y ↦ u (t, y)) (χ t)) (χ t) :=
    (contDiffOn_slab_space_hasDerivAt hu_cd ht (χ t)).differentiableAt.hasDerivAt
  have hprod_dx : deriv (fun y ↦ w (t, y) * u (t, y)) (χ t) =
      deriv (fun y ↦ w (t, y)) (χ t) * u (t, χ t) +
        w (t, χ t) * deriv (fun y ↦ u (t, y)) (χ t) :=
    (hw_dx.mul hu_dx).deriv
  refine hcomp.congr_deriv ?_
  rw [hlin, hdt_eq, hdx_eq, hprod_dx]
  ring

private lemma along_alignCharFlow_eq_mul_exp {T L : ℝ} (hT : 0 < T)
    {w u : ℝ × ℝ → ℝ} (hw_cd : ContDiffOn ℝ 1 w (Icc 0 T ×ˢ univ))
    (hu_cd : ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ))
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ w (τ, x)) (-deriv (fun y ↦ w (t, y) * u (t, y)) x) (Icc 0 T) t)
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w (t, alignCharFlow u T x₀ t) =
      w (0, x₀) * Real.exp
        (-∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) := by
  let χ := alignCharFlow u T x₀
  have hχ_cont : ContinuousOn χ (Icc 0 T) :=
    continuousOn_alignCharFlow hT.le hu_cd.continuousOn hu_lip x₀
  let ux_along : ℝ → ℝ := fun s ↦ deriv (fun y ↦ u (s, y)) (χ s)
  have hux_cont : ContinuousOn ux_along (Icc 0 T) :=
    (continuousOn_slab_space_deriv hT hu_cd).comp (continuousOn_id.prodMk hχ_cont)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  let g : ℝ → ℝ := fun s ↦ ux_along (projIcc 0 T hT.le s)
  have hg_cont : Continuous g :=
    hux_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
      fun s ↦ (projIcc 0 T hT.le s).2
  let I : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g s
  have hI_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt I (ux_along τ) (Icc 0 T) τ := fun τ hτ ↦ by
    have hd : HasDerivAt I (g τ) τ := (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
    have hd' : HasDerivWithinAt I (g τ) (Icc 0 T) τ := hd.hasDerivWithinAt
    simpa only [g, projIcc_of_mem hT.le hτ] using hd'
  let Φ : ℝ → ℝ := fun τ ↦ w (τ, χ τ) * Real.exp (I τ)
  have hw_along_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ w (s, χ s))
      (-(w (τ, χ τ) * ux_along τ)) (Icc 0 T) τ := fun τ hτ ↦
    hasDerivWithinAt_along_alignCharFlow hT hw_cd hu_cd hu_lip hpde x₀ hτ
  have hΦ_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Φ 0 (Icc 0 T) τ := fun τ hτ ↦ by
    have h1 := hw_along_deriv τ hτ
    have h2 := (hI_deriv τ hτ).exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_primitive (fun c d ↦ hg_cont.intervalIntegrable c d) 0
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (hw_cd.continuousOn.comp (continuousOn_id.prodMk hχ_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
      (Real.continuous_exp.comp hI_cont).continuousOn
  have hΦ_eq : Φ t = Φ 0 := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) ht_pos
        (hΦ_cont.mono (Icc_subset_Icc_right ht.2))
        (fun τ hτ ↦ (hΦ_deriv τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
      have hzero : (Φ t - Φ 0) / (t - 0) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hzero
      linarith [hzero.resolve_right (sub_ne_zero.mpr ht_pos.ne')]
  have hΦ0 : Φ 0 = w (0, x₀) := by
    dsimp only [Φ, I, χ]
    rw [alignCharFlow_zero hT.le x₀, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  have hI_eq : I t = ∫ s in (0 : ℝ)..t, ux_along s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hT.le (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht hs)]
  have hΦt : w (t, χ t) = Φ t * Real.exp (-I t) := by
    dsimp only [Φ]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hΦt, hΦ_eq, hΦ0, hI_eq]

private lemma flux_pde_comm {T : ℝ} {u G : ℝ × ℝ → ℝ}
    (hpde : ∀ s ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (s, y) * G (s, y)) x) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ G (s, y) * u (s, y)) x) (Icc 0 T) s :=
  fun s hs x ↦ by
    have heq : (fun y ↦ G (s, y) * u (s, y)) = fun y ↦ u (s, y) * G (s, y) := by ext y; ring
    rw [heq]; exact hpde s hs x

end UnifiedTransport

section CharacteristicDynamics

/-- Characteristic density ODE for classical `C¹` `1`-periodic effective-flux solutions. -/
theorem hasDerivWithinAt_density_along_alignCharFlow_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
      (-(ρ (t, alignCharFlow u T x₀ t) * (G (t, alignCharFlow u T x₀ t) -
        torusConv ψ (fun y ↦ ρ (t, y)) (alignCharFlow u T x₀ t)))) (Icc 0 T) t := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, hu_cd, _, hper, _, hpde⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  have hd := hasDerivWithinAt_along_alignCharFlow hT hρ_cd hu_cd hL
    (fun s hs x ↦ (hpde s hs x).1) x₀ ht
  rwa [(hpde t ht (alignCharFlow u T x₀ t)).2.2] at hd

/-- Characteristic effective-flux ODE for classical `C¹` `1`-periodic effective-flux solutions. -/
theorem hasDerivWithinAt_flux_along_alignCharFlow_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ G (τ, alignCharFlow u T x₀ τ))
      (-(G (t, alignCharFlow u T x₀ t) * (G (t, alignCharFlow u T x₀ t) -
        torusConv ψ (fun y ↦ ρ (t, y)) (alignCharFlow u T x₀ t)))) (Icc 0 T) t := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, hu_cd, hG_cd, hper, _, hpde⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  have hd := hasDerivWithinAt_along_alignCharFlow hT hG_cd hu_cd hL
    (flux_pde_comm fun s hs x ↦ (hpde s hs x).2.1) x₀ ht
  rwa [(hpde t ht (alignCharFlow u T x₀ t)).2.2] at hd

/-- Characteristic density ODE for classical `C¹` whole-line effective-flux solutions. -/
theorem hasDerivWithinAt_density_along_alignCharFlow_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
      (-(ρ (t, alignCharFlow u T x₀ t) * (G (t, alignCharFlow u T x₀ t) -
        MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y))
          (alignCharFlow u T x₀ t)))) (Icc 0 T) t := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, _, hpde, _, ⟨L, _, hL⟩⟩
  have hd := hasDerivWithinAt_along_alignCharFlow hT hρ_cd hu_cd hL
    (fun s hs x ↦ (hpde s hs x).1) x₀ ht
  rwa [(hpde t ht (alignCharFlow u T x₀ t)).2.2] at hd

/-- Characteristic effective-flux ODE for classical `C¹` whole-line effective-flux solutions. -/
theorem hasDerivWithinAt_flux_along_alignCharFlow_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ G (τ, alignCharFlow u T x₀ τ))
      (-(G (t, alignCharFlow u T x₀ t) * (G (t, alignCharFlow u T x₀ t) -
        MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y))
          (alignCharFlow u T x₀ t)))) (Icc 0 T) t := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, _, hu_cd, hG_cd, _, hpde, _, ⟨L, _, hL⟩⟩
  have hd := hasDerivWithinAt_along_alignCharFlow hT hG_cd hu_cd hL
    (flux_pde_comm fun s hs x ↦ (hpde s hs x).2.1) x₀ ht
  rwa [(hpde t ht (alignCharFlow u T x₀ t)).2.2] at hd

/-- Exponential Jacobian representation for density along periodic characteristics. -/
theorem density_along_alignCharFlow_eq_mul_exp_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ρ (t, alignCharFlow u T x₀ t) =
      ρ₀ x₀ * Real.exp
        (-∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hper, hinit, hpde⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  have heq := along_alignCharFlow_eq_mul_exp hT hρ_cd hu_cd hL
    (fun s hs x ↦ (hpde s hs x).1) x₀ ht
  rwa [(hinit x₀).1] at heq

/-- Exponential Jacobian representation for effective flux along periodic characteristics. -/
theorem flux_along_alignCharFlow_eq_mul_exp_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (t, alignCharFlow u T x₀ t) =
      G₀ x₀ * Real.exp
        (-∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, _, hu_cd, hG_cd, hper, hinit, hpde⟩
  obtain ⟨L, _, hL⟩ := exists_spatial_lipschitz_of_periodic_c1 hT hu_cd
    (fun s hs ↦ (hper s hs).2.1)
  have heq := along_alignCharFlow_eq_mul_exp hT hG_cd hu_cd hL
    (flux_pde_comm fun s hs x ↦ (hpde s hs x).2.1) x₀ ht
  rwa [(hinit x₀).2] at heq

/-- Exponential Jacobian representation for density along whole-line characteristics. -/
theorem density_along_alignCharFlow_eq_mul_exp_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ρ (t, alignCharFlow u T x₀ t) =
      ρ₀ x₀ * Real.exp
        (-∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hinit, hpde, _, ⟨L, _, hL⟩⟩
  have heq := along_alignCharFlow_eq_mul_exp hT hρ_cd hu_cd hL
    (fun s hs x ↦ (hpde s hs x).1) x₀ ht
  rwa [(hinit x₀).1] at heq

/-- Exponential Jacobian representation for effective flux along whole-line characteristics. -/
theorem flux_along_alignCharFlow_eq_mul_exp_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) (x₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (t, alignCharFlow u T x₀ t) =
      G₀ x₀ * Real.exp
        (-∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) (alignCharFlow u T x₀ s)) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, _, hu_cd, hG_cd, hinit, hpde, _, ⟨L, _, hL⟩⟩
  have heq := along_alignCharFlow_eq_mul_exp hT hG_cd hu_cd hL
    (flux_pde_comm fun s hs x ↦ (hpde s hs x).2.1) x₀ ht
  rwa [(hinit x₀).2] at heq

/-- Vacuum propagation along periodic characteristics: `ρ₀ x₀ = 0 → ρ (t, 𝒳(t)) = 0`. -/
theorem density_along_alignCharFlow_eq_zero_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : ρ₀ x₀ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ρ (t, alignCharFlow u T x₀ t) = 0 := by
  rw [density_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht, hx₀, zero_mul]

/-- Vacuum propagation along whole-line characteristics: `ρ₀ x₀ = 0 → ρ (t, 𝒳(t)) = 0`. -/
theorem density_along_alignCharFlow_eq_zero_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : ρ₀ x₀ = 0) {t : ℝ} (ht : t ∈ Icc 0 T) : ρ (t, alignCharFlow u T x₀ t) = 0 := by
  rw [density_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht, hx₀, zero_mul]

/-- Global nonnegativity propagation of density for classical periodic effective-flux
solutions. -/
theorem density_nonneg_of_isClassicalPeriodicEffectiveSolOn {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀ : ∀ x : ℝ, 0 ≤ ρ₀ x) : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x) := fun t ht x ↦ by
  obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_periodic hsol ht).2 x
  rw [density_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht]
  exact mul_nonneg (hρ₀ x₀) (Real.exp_pos _).le

/-- Global nonnegativity propagation of density for classical whole-line effective-flux
solutions. -/
theorem density_nonneg_of_isClassicalLineEffectiveSolOn {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀ : ∀ x : ℝ, 0 ≤ ρ₀ x) : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x) := fun t ht x ↦ by
  obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_line hsol ht).2 x
  rw [density_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
  exact mul_nonneg (hρ₀ x₀) (Real.exp_pos _).le

/-- Strict density positivity propagation along periodic characteristics. -/
theorem density_along_alignCharFlow_pos_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < ρ (t, alignCharFlow u T x₀ t) := by
  rw [density_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Strict density positivity propagation along whole-line characteristics. -/
theorem density_along_alignCharFlow_pos_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < ρ (t, alignCharFlow u T x₀ t) := by
  rw [density_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Global nonnegativity propagation of effective flux `G` for classical periodic solutions. -/
theorem flux_nonneg_of_isClassicalPeriodicEffectiveSolOn {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hG₀ : ∀ x : ℝ, 0 ≤ G₀ x) : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ G (t, x) := fun t ht x ↦ by
  obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_periodic hsol ht).2 x
  rw [flux_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht]
  exact mul_nonneg (hG₀ x₀) (Real.exp_pos _).le

/-- Global nonnegativity propagation of effective flux `G` for classical whole-line solutions. -/
theorem flux_nonneg_of_isClassicalLineEffectiveSolOn {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hG₀ : ∀ x : ℝ, 0 ≤ G₀ x) : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ G (t, x) := fun t ht x ↦ by
  obtain ⟨x₀, rfl⟩ := (bijective_alignCharFlow_of_line hsol ht).2 x
  rw [flux_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
  exact mul_nonneg (hG₀ x₀) (Real.exp_pos _).le

/-- Strict positivity propagation of effective flux `G` along periodic characteristics. -/
theorem flux_pos_of_isClassicalPeriodicEffectiveSolOn {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : 0 < G₀ x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < G (t, alignCharFlow u T x₀ t) := by
  rw [flux_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Strict positivity propagation of effective flux `G` along whole-line characteristics. -/
theorem flux_pos_of_isClassicalLineEffectiveSolOn {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : 0 < G₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < G (t, alignCharFlow u T x₀ t) := by
  rw [flux_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Whole-line mass conservation for classical `C¹` effective-flux solutions whose initial
density `ρ₀` has compact support: `∫ x : ℝ, ρ (t, x) = ∫ x : ℝ, ρ₀ x` for all `t ∈ [0, T]`. -/
theorem integral_const_of_isClassicalLineEffectiveSolOn {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_supp : HasCompactSupport ρ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x : ℝ, ρ (t, x)) = ∫ x : ℝ, ρ₀ x := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hinit, hpde, _, ⟨L, hL_nn, hL⟩⟩
  obtain ⟨R₀, hR₀⟩ := hρ₀_supp.isBounded.subset_closedBall (0 : ℝ)
  have hχ₀_cont : ContinuousOn (alignCharFlow u T 0) (Icc 0 T) :=
    continuousOn_alignCharFlow hT.le hu_cd.continuousOn hL 0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ₀_cont
  let R : ℝ := max M₀ 0 + max R₀ 0 * Real.exp (L * T) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ max M₀ 0 := le_max_right M₀ 0
    have h2 : 0 ≤ max R₀ 0 * Real.exp (L * T) :=
      mul_nonneg (le_max_right R₀ 0) (Real.exp_pos _).le
    linarith
  have hvanish : ∀ s ∈ Icc 0 T, ∀ x : ℝ, R ≤ |x| → ρ (s, x) = 0 := by
    intro s hs x hx
    obtain ⟨x₀, hx₀_eq⟩ := (bijective_alignCharFlow_of_line hsol hs).2 x
    have hx₀_eq' : alignCharFlow u T x₀ s = x := hx₀_eq
    have hF_cont : ContinuousOn (Function.uncurry fun τ z ↦ u (τ, z)) (Icc 0 T ×ˢ univ) :=
      hu_cd.continuousOn
    have hF_lip : ∀ τ ∈ Icc 0 T, ∀ z₁ z₂ : ℝ, ‖u (τ, z₁) - u (τ, z₂)‖ ≤ L * ‖z₁ - z₂‖ :=
      fun τ hτ z₁ z₂ ↦ by simpa only [Real.norm_eq_abs] using hL τ hτ z₁ z₂
    have hdist := ODE.dist_nonautFlow_self_le (F := fun τ z ↦ u (τ, z))
      ⟨le_rfl, hT.le⟩ hs hF_cont hF_lip x₀ 0
    rw [← alignCharFlow_def u T x₀ s, ← alignCharFlow_def u T 0 s, hx₀_eq',
      Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hs.1] at hdist
    have hχ₀_le : |alignCharFlow u T 0 s| ≤ max M₀ 0 := by
      have hm := hM₀ s hs
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left M₀ 0)
    have hx₀_big : max R₀ 0 < |x₀| := by
      by_contra! hx₀_le
      have hexp_le : Real.exp (L * s) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL_nn)
      have hmul_le : |x₀| * Real.exp (L * s) ≤ max R₀ 0 * Real.exp (L * T) :=
        mul_le_mul hx₀_le hexp_le (Real.exp_pos _).le (le_max_right R₀ 0)
      have htri : |x| - |alignCharFlow u T 0 s| ≤ |x - alignCharFlow u T 0 s| :=
        abs_sub_abs_le_abs_sub x (alignCharFlow u T 0 s)
      linarith
    have hρ₀_zero : ρ₀ x₀ = 0 := by
      by_contra hne
      have hball := hR₀ (subset_tsupport ρ₀ hne)
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
      linarith [le_max_left R₀ 0]
    rw [← hx₀_eq', density_along_alignCharFlow_eq_mul_exp_line hsol x₀ hs, hρ₀_zero, zero_mul]
  have hρu_cd : ContDiffOn ℝ 1 (fun q ↦ ρ q * u q) (Icc 0 T ×ˢ univ) := hρ_cd.mul hu_cd
  have hwt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ -deriv (fun y ↦ ρ (q.1, y) * u (q.1, y)) q.2)
      (Icc 0 T ×ˢ univ) := (continuousOn_slab_space_deriv hT hρu_cd).neg
  have hrhs_eq : ∀ s ∈ Icc 0 T,
      (∫ x in (-R)..R, -deriv (fun y ↦ ρ (s, y) * u (s, y)) x) = 0 := by
    intro s hs
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := -R) (b := R)
      (fun x _ ↦ (contDiffOn_slab_space_hasDerivAt hρu_cd hs x).differentiableAt)
      (((continuousOn_slab_space_deriv hT hρu_cd).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ ↦ ⟨hs, mem_univ x⟩)).intervalIntegrable)
    have hR_zero : ρ (s, R) = 0 := hvanish s hs R (by rw [abs_of_pos hR_pos])
    have hnegR_zero : ρ (s, -R) = 0 := hvanish s hs (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    rw [intervalIntegral.integral_neg, hftc, hR_zero, hnegR_zero, zero_mul, zero_mul, sub_self,
      neg_zero]
  have hconst := intervalIntegral_const_of_pde_ab (by linarith : -R ≤ R)
    hρ_cd.continuousOn hwt_cont (fun s hs x ↦ (hpde s hs x).1) hrhs_eq ht
  have hint_eq : ∀ s ∈ Icc 0 T, (∫ x : ℝ, ρ (s, x)) = ∫ x in (-R)..R, ρ (s, x) := by
    intro s hs
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    refine hvanish s hs x ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rw [abs_of_nonpos (hle.trans (by linarith))]; linarith
    · rw [abs_of_pos (hR_pos.trans hgt)]; exact hgt.le
  rw [hint_eq t ht, hconst, ← hint_eq 0 (left_mem_Icc.mpr hT.le)]
  congr 1; ext x; exact (hinit x).1

end CharacteristicDynamics

end PDE.EulerAlignment
