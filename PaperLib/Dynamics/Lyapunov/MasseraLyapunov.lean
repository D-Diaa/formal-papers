module

public import PaperLib.Dynamics.Lyapunov.Defs

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Massera's Locally Lipschitz Converse Lyapunov Function

This module constructs Massera's locally Lipschitz, coercive, positive-definite converse
Lyapunov function (Massera 1949, *Ann. of Math.* 50, 705–721) for forward-complete globally
asymptotically stable (`ODE.IsForwardCompleteGAS`) autonomous vector fields on
`EuclideanSpace ℝ (Fin n)`, together with equilibrium translation and speed-normalization
reductions.

## Main declarations

- `ODE.isForwardCompleteGAS_shift_zero`, `ODE.isSmoothLyapunovFor_of_shift_zero`: translation
  invariance of global asymptotic stability and smooth Lyapunov functions to the origin.
- `ODE.normalizedVectorField`, `ODE.isForwardCompleteGAS_normalizedVectorField`,
  `ODE.isSmoothLyapunovFor_of_normalizedVectorField`: smooth speed normalization
  `g(x) = (1 + ‖x‖^2 + ‖f(x)‖^2)⁻¹ • f(x)` preserving forward-complete global asymptotic stability
  and smooth Lyapunov functions.
- `ODE.locallyLipschitzMassera`: Massera's locally Lipschitz, coercive, positive-definite
  Lyapunov function for bounded locally Lipschitz globally asymptotically stable systems.
- `ODE.locallyLipschitzMassera_flow_sub_le`, `ODE.locallyLipschitzMassera_coercive`,
  `ODE.exists_lipschitzOnWith_locallyLipschitzMassera`: quantitative decay, coercivity, and
  local Lipschitz bounds for `ODE.locallyLipschitzMassera`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Equilibrium Translation Invariance -/

section Translation

variable {n : ℕ}

lemma isForwardCompleteGAS_shift_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hgas : IsForwardCompleteGAS f x₀) :
    IsForwardCompleteGAS (fun y ↦ f (x₀ + y)) 0 := by
  refine ⟨fun y₀ ↦ ?_, mem_univ _, ⟨?_, fun ε hε ↦ ?_⟩, fun γ hγ _ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hgas.exists_globalForwardODESol (x₀ + y₀)
    refine ⟨fun t ↦ γ t - x₀, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · simp [hγ.1]
    · have hd : HasDerivWithinAt (fun s ↦ γ s - x₀) (f (γ t)) (Ici 0) t :=
        (hγ.2.2 t ht).sub_const x₀
      simpa only [add_sub_cancel] using hd
  · simp [hgas.apply_eq_zero]
  · obtain ⟨δ, hδ, hstab⟩ := hgas.isLyapunovStable.2 ε hε
    refine ⟨δ, hδ, fun T hT γ hγ h0 t ht ↦ ?_⟩
    have hγ' : IsLocalForwardODESol f univ (x₀ + γ 0) T (fun s ↦ x₀ + γ s) :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [add_sub_cancel_left] using (hγ.2.2.2 s hs).const_add x₀⟩
    have h0' : ‖(x₀ + γ 0) - x₀‖ < δ := by simpa only [add_sub_cancel_left, sub_zero] using h0
    simpa only [add_sub_cancel_left, sub_zero] using hstab T hT (fun s ↦ x₀ + γ s) hγ' h0' t ht
  · have hγ' : IsGlobalForwardODESol f univ (x₀ + γ 0) (fun s ↦ x₀ + γ s) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [add_sub_cancel_left] using (hγ.2.2 s hs).const_add x₀⟩
    have htend : Tendsto (fun s ↦ x₀ + γ s) atTop (𝓝 x₀) := hgas.tendsto_atTop hγ'
    simpa only [add_sub_cancel_left, sub_self] using htend.sub_const x₀

lemma isSmoothLyapunovFor_of_shift_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {V₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV₀ : IsSmoothLyapunovFor (fun y ↦ f (x₀ + y)) 0 V₀) :
    IsSmoothLyapunovFor f x₀ (fun x ↦ V₀ (x - x₀)) := by
  refine ⟨hV₀.contDiff.comp (contDiff_id.sub contDiff_const), by simp [hV₀.apply_zero],
    fun x hx ↦ hV₀.pos_of_ne (sub_ne_zero.mpr hx), fun c hc ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : {x : EuclideanSpace ℝ (Fin n) | V₀ (x - x₀) ≤ c} =
        (fun y ↦ x₀ + y) '' {y : EuclideanSpace ℝ (Fin n) | V₀ y ≤ c} := by
      ext x
      simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun h ↦ ⟨x - x₀, h, add_sub_cancel x₀ x⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa⟩
    rw [heq]
    exact (hV₀.isCompact_sublevel hc).image (continuous_const.add continuous_id)
  · rw [inner_gradient_left]
    have hVdiff : DifferentiableAt ℝ V₀ (x - x₀) :=
      (hV₀.contDiff.differentiable (by simp)).differentiableAt
    have hsub_diff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hcomp : fderiv ℝ (fun z ↦ V₀ (z - x₀)) x =
        (fderiv ℝ V₀ (x - x₀)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
      (hVdiff.hasFDerivAt.comp x hsub_diff).fderiv
    rw [hcomp, ContinuousLinearMap.comp_id]
    have hneg := hV₀.fderiv_apply_neg (sub_ne_zero.mpr hx)
    simpa only [add_sub_cancel] using hneg

end Translation

/-! ### 2. Speed Normalization and Time Reparametrization -/

section SpeedNormalization

variable {n : ℕ}

/-- Massera speed-normalization factor `1 + ‖x‖² + ‖f x‖²`. -/
noncomputable def speedScale
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + ‖x‖ ^ 2 + ‖f x‖ ^ 2

lemma speedScale_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    speedScale f x = 1 + ‖x‖ ^ 2 + ‖f x‖ ^ 2 := rfl

/-- Unit-speed rescaling `(1 + ‖x‖² + ‖f x‖²)⁻¹ • f(x)` of a vector field `f`. -/
noncomputable def normalizedVectorField
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (speedScale f x)⁻¹ • f x

lemma normalizedVectorField_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedVectorField f x = (speedScale f x)⁻¹ • f x := rfl

private lemma one_le_speedScale
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ speedScale f x := by
  dsimp [speedScale]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖f x‖]

private lemma speedScale_pos
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < speedScale f x :=
  lt_of_lt_of_le zero_lt_one (one_le_speedScale f x)

private lemma contDiff_speedScale {r : ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (speedScale f) := by
  have hnorm_id : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
    have h := (contDiff_id (n := ∞) (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).inner ℝ
      (contDiff_id (n := ∞))
    simpa only [id_eq, real_inner_self_eq_norm_sq] using h
  have hnorm_f : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖ ^ 2) := by
    have h := hf.inner ℝ hf
    simpa only [real_inner_self_eq_norm_sq] using h
  exact (contDiff_const.add (hnorm_id.of_le (WithTop.coe_le_coe.mpr le_top))).add hnorm_f

lemma contDiff_normalizedVectorField {r : ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (normalizedVectorField f) :=
  ((contDiff_speedScale hf).inv fun x ↦ (speedScale_pos f x).ne').smul hf

lemma norm_normalizedVectorField_le_one
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖normalizedVectorField f x‖ ≤ 1 := by
  have hpos : 0 < speedScale f x := speedScale_pos f x
  rw [normalizedVectorField, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one]
  dsimp [speedScale]
  nlinarith [sq_nonneg (‖f x‖ - 1), sq_nonneg ‖x‖]

lemma forall_ball_lipschitz_normalizedVectorField {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f) :
    ∀ x, ∃ ρ > 0, ∃ L : ℝ≥0, LipschitzOnWith L (normalizedVectorField f) (Metric.ball x ρ) := by
  intro x
  have hg1 : ContDiff ℝ 1 (normalizedVectorField f) :=
    (contDiff_normalizedVectorField hf).of_le (WithTop.coe_le_coe.mpr hr)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    (hg1.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine ⟨1, zero_lt_one, L, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y _ ↦ (hg1.differentiable one_ne_zero).differentiableAt) (fun y hy ↦ ?_) (convex_ball x 1)⟩
  have hy_closed : y ∈ Metric.closedBall x 1 := ball_subset_closedBall hy
  have hle : ‖fderiv ℝ (normalizedVectorField f) y‖ ≤ (L : ℝ) :=
    (hC y hy_closed).trans (le_max_left C 0)
  exact_mod_cast hle

private noncomputable def normalizedFlow {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  boundedLipschitzFlow (normalizedVectorField f)
    (forall_ball_lipschitz_normalizedVectorField hr hf)
    ⟨1, zero_le_one, norm_normalizedVectorField_le_one f⟩ x s

private lemma hasDerivWithinAt_integral_Icc {w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw_cont : ContinuousOn w (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s) (w t) (Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 T := fun s ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 T, clamp s = s := fun s hs ↦ by
    dsimp [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hw_ext_cont : Continuous (fun s ↦ w (clamp s)) :=
    hw_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hd_ext : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, w (clamp s)) (w (clamp t)) t :=
    (hw_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [hclamp_eq t ht] at hd_ext
  refine hd_ext.hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hu.1] at hs
    rw [hclamp_eq s ⟨hs.1, hs.2.trans hu.2⟩]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]

private lemma exists_invIntegral_Icc {w : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_pos : ∀ t ∈ Icc 0 T, c ≤ w t) :
    let τ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
    let S := τ T
    ∃ σ : ℝ → ℝ,
      0 ≤ S ∧
      σ 0 = 0 ∧
      (∀ s ∈ Icc 0 S, σ s ∈ Icc 0 T ∧ τ (σ s) = s) ∧
      (∀ t ∈ Icc 0 T, σ (τ t) = t) ∧
      (∀ s ∈ Icc 0 S, HasDerivWithinAt σ ((w (σ s))⁻¹) (Icc 0 S) s) := by
  intro τ S
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (w t) (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_integral_Icc hT hw_cont ht
  have hτ_cont : ContinuousOn τ (Icc 0 T) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_mono : StrictMonoOn τ (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) hτ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd := (hτ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hd.deriv]
    exact lt_of_lt_of_le hc (hw_pos t (Ioo_subset_Icc_self ht))
  have hS0 : 0 ≤ S := by
    rw [← hτ0]
    exact hτ_mono.monotoneOn ⟨le_rfl, hT⟩ hT_mem hT
  have hrange : Icc 0 S ⊆ τ '' Icc 0 T := by
    intro s hs
    exact intermediate_value_Icc hT hτ_cont (by simpa [hτ0] using hs)
  choose σ hσ_mem hτσ using fun s (hs : s ∈ Icc 0 S) ↦ hrange hs
  let σ₀ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 S then σ s hs else 0
  have hσ₀_mem : ∀ s ∈ Icc 0 S, σ₀ s ∈ Icc 0 T := by
    intro s hs; dsimp [σ₀]; rw [dite_eq_left hs]; exact hσ_mem s hs
  have hτσ₀ : ∀ s ∈ Icc 0 S, τ (σ₀ s) = s := by
    intro s hs; dsimp [σ₀]; rw [dite_eq_left hs]; exact hτσ s hs
  have hσ₀τ : ∀ t ∈ Icc 0 T, σ₀ (τ t) = t := by
    intro t ht
    have hτ_mem : τ t ∈ Icc 0 S := by
      refine ⟨?_, hτ_mono.monotoneOn ht hT_mem ht.2⟩
      rw [← hτ0]
      exact hτ_mono.monotoneOn ⟨le_rfl, hT⟩ ht ht.1
    exact hτ_mono.injOn (hσ₀_mem _ hτ_mem) ht (hτσ₀ _ hτ_mem)
  have hσ₀0 : σ₀ 0 = 0 := by simpa [hτ0] using hσ₀τ 0 ⟨le_rfl, hT⟩
  have hσ₀_lip : ∀ s₁ ∈ Icc 0 S, ∀ s₂ ∈ Icc 0 S, |σ₀ s₁ - σ₀ s₂| ≤ c⁻¹ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hmv : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → c * (b - a) ≤ τ b - τ a := by
      intro a ha b hb hab
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
      have h2 : IntervalIntegrable w volume a b :=
        (hw_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hw_cont.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1) h2
      have hint_sub : τ b - τ a = ∫ u in a..b, w u := by
        dsimp [τ]; linarith
      rw [hint_sub]
      have hmono := intervalIntegral.integral_mono_on hab h1 h2 fun u hu ↦
        hw_pos u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
      simpa [mul_comm] using hmono
    rcases le_total (σ₀ s₁) (σ₀ s₂) with hle | hle
    · have h1 := hmv (σ₀ s₁) (hσ₀_mem s₁ hs₁) (σ₀ s₂) (hσ₀_mem s₂ hs₂) hle
      have h2 : τ (σ₀ s₂) - τ (σ₀ s₁) = s₂ - s₁ := by rw [hτσ₀ s₁ hs₁, hτσ₀ s₂ hs₂]
      have hs12 : s₁ ≤ s₂ := by
        have := hτ_mono.monotoneOn (hσ₀_mem s₁ hs₁) (hσ₀_mem s₂ hs₂) hle
        rwa [hτσ₀ s₁ hs₁, hτσ₀ s₂ hs₂] at this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs12),
        inv_mul_eq_div, le_div_iff₀' hc]
      linarith
    · have h1 := hmv (σ₀ s₂) (hσ₀_mem s₂ hs₂) (σ₀ s₁) (hσ₀_mem s₁ hs₁) hle
      have h2 : τ (σ₀ s₁) - τ (σ₀ s₂) = s₁ - s₂ := by rw [hτσ₀ s₁ hs₁, hτσ₀ s₂ hs₂]
      have hs21 : s₂ ≤ s₁ := by
        have := hτ_mono.monotoneOn (hσ₀_mem s₂ hs₂) (hσ₀_mem s₁ hs₁) hle
        rwa [hτσ₀ s₁ hs₁, hτσ₀ s₂ hs₂] at this
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hs21),
        inv_mul_eq_div, le_div_iff₀' hc]
      linarith
  refine ⟨σ₀, hS0, hσ₀0, fun s hs ↦ ⟨hσ₀_mem s hs, hτσ₀ s hs⟩, hσ₀τ, fun s hs ↦ ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hw_pos_s : 0 < w (σ₀ s) := lt_of_lt_of_le hc (hw_pos (σ₀ s) (hσ₀_mem s hs))
  have hslope_τ : Tendsto (slope τ (σ₀ s)) (𝓝[Icc 0 T \ {σ₀ s}] (σ₀ s)) (𝓝 (w (σ₀ s))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hτ_deriv (σ₀ s) (hσ₀_mem s hs))
  have hσ₀_cont_s : ContinuousWithinAt σ₀ (Icc 0 S) s := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε * c, mul_pos hε hc, fun s' hs' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |σ₀ s' - σ₀ s| ≤ c⁻¹ * |s' - s| := hσ₀_lip s' hs' s hs
      _ < c⁻¹ * (ε * c) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hc)
      _ = ε := by field_simp [hc.ne']
  have hmap : Tendsto σ₀ (𝓝[Icc 0 S \ {s}] s) (𝓝[Icc 0 T \ {σ₀ s}] (σ₀ s)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hσ₀_cont_s.mono sdiff_subset, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    refine ⟨hσ₀_mem s' hs'.1, fun heq ↦ hs'.2 ?_⟩
    have h1 := congrArg τ heq
    rw [hτσ₀ s' hs'.1, hτσ₀ s hs] at h1
    exact h1
  have hcomp : Tendsto (fun s' ↦ (slope τ (σ₀ s) (σ₀ s'))⁻¹) (𝓝[Icc 0 S \ {s}] s)
      (𝓝 ((w (σ₀ s))⁻¹)) :=
    (hslope_τ.comp hmap).inv₀ hw_pos_s.ne'
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  have hne_σ : σ₀ s' - σ₀ s ≠ 0 := by
    intro h0
    have heq : σ₀ s' = σ₀ s := sub_eq_zero.mp h0
    have h1 := congrArg τ heq
    rw [hτσ₀ s' hs'.1, hτσ₀ s hs] at h1
    exact hs'.2 h1
  have hne_s : s' - s ≠ 0 := sub_ne_zero.mpr hs'.2
  simp only [slope, vsub_eq_sub, smul_eq_mul, hτσ₀ s' hs'.1, hτσ₀ s hs]
  field_simp [hne_σ, hne_s]

lemma isForwardCompleteGAS_normalizedVectorField {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f)
    (hgas : IsForwardCompleteGAS f 0) :
    IsForwardCompleteGAS (normalizedVectorField f) 0 := by
  let g := normalizedVectorField f
  let Φ := normalizedFlow hr hf
  have hg1 : ContDiff ℝ 1 g :=
    (contDiff_normalizedVectorField hf).of_le (WithTop.coe_le_coe.mpr hr)
  have hΦ_sol : ∀ x : EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol g univ x (Φ x) := fun x ↦
    ⟨boundedLipschitzFlow_zero _ _ _ x, fun _ _ ↦ mem_univ _,
      fun s _ ↦ (hasDerivAt_boundedLipschitzFlow _ _ _ x s).hasDerivWithinAt⟩
  refine ⟨fun y₀ ↦ ⟨Φ y₀, hΦ_sol y₀⟩, mem_univ _, ⟨?_, fun ε hε ↦ ?_⟩, fun η hη _ ↦ ?_⟩
  · simp [normalizedVectorField, hgas.apply_eq_zero]
  · obtain ⟨δ, hδ, hstab⟩ := hgas.isLyapunovStable.2 ε hε
    refine ⟨δ, hδ, fun S hS η hη h0 s hs ↦ ?_⟩
    have hw_cont : ContinuousOn (fun u ↦ (speedScale f (η u))⁻¹) (Icc 0 S) :=
      (((contDiff_speedScale hf).of_le (WithTop.coe_le_coe.mpr hr)).continuous.comp_continuousOn
        hη.continuousOn).inv₀ fun u _ ↦ (speedScale_pos f (η u)).ne'
    obtain ⟨M_s, hM_s⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn
      (((contDiff_speedScale hf).of_le (WithTop.coe_le_coe.mpr hr)).continuous.comp_continuousOn
        hη.continuousOn)
    let M₁ := max M_s 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M_s 1)
    obtain ⟨σ, hT0, hσ0, hσ_mem, hστ, hσd⟩ := exists_invIntegral_Icc hS (inv_pos.mpr hM₁_pos)
      hw_cont fun u hu ↦ by
        have hle : speedScale f (η u) ≤ M₁ :=
          (Real.le_norm_self _).trans ((hM_s u hu).trans (le_max_left M_s 1))
        exact inv_anti₀ (speedScale_pos f (η u)) hle
    let T := ∫ u in (0 : ℝ)..S, (speedScale f (η u))⁻¹
    have hγ : IsLocalForwardODESol f univ (η (σ 0)) T (fun t ↦ η (σ t)) := by
      refine ⟨hT0, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hd_η : HasDerivWithinAt η (g (η (σ t))) (Icc 0 S) (σ t) :=
        hη.hasDerivWithinAt (hσ_mem t ht).1
      have hd_comp : HasDerivWithinAt (fun u ↦ η (σ u))
          (((speedScale f (η (σ t)))⁻¹)⁻¹ • g (η (σ t))) (Icc 0 T) t :=
        hd_η.scomp t (hσd t ht) (fun u hu ↦ (hσ_mem u hu).1)
      have hvec : ((speedScale f (η (σ t)))⁻¹)⁻¹ • g (η (σ t)) = f (η (σ t)) := by
        rw [inv_inv]
        dsimp [g, normalizedVectorField]
        rw [smul_smul, mul_inv_cancel₀ (speedScale_pos f (η (σ t))).ne', one_smul]
      rwa [hvec] at hd_comp
    have hτs : (∫ u in (0 : ℝ)..s, (speedScale f (η u))⁻¹) ∈ Icc 0 T := by
      refine ⟨?_, ?_⟩
      · exact intervalIntegral.integral_nonneg (μ := volume) hs.1 fun u _ ↦
          inv_nonneg.mpr (speedScale_pos f (η u)).le
      · have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hw_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
          ((hw_cont.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2)
        have htail : 0 ≤ ∫ u in s..S, (speedScale f (η u))⁻¹ :=
          intervalIntegral.integral_nonneg (μ := volume) hs.2 fun u _ ↦
            inv_nonneg.mpr (speedScale_pos f (η u)).le
        dsimp [T]; linarith
    have hbound := hstab T hT0 (fun t ↦ η (σ t)) hγ (by simpa [hσ0] using h0)
      (∫ u in (0 : ℝ)..s, (speedScale f (η u))⁻¹) hτs
    simpa [hστ s hs] using hbound
  · have hη_eq : ∀ s ≥ 0, η s = Φ (η 0) s := by
      intro s hs
      have hη_cont : ContinuousOn η (Icc 0 s) := (hη.continuousOn).mono Icc_subset_Ici_self
      have hΦ_cont : ContinuousOn (Φ (η 0)) (Icc 0 s) :=
        ((hΦ_sol (η 0)).continuousOn).mono Icc_subset_Ici_self
      let K_u : Set (EuclideanSpace ℝ (Fin n)) := (η '' Icc 0 s) ∪ (Φ (η 0) '' Icc 0 s)
      have hK_u : IsCompact K_u :=
        (isCompact_Icc.image_of_continuousOn hη_cont).union
          (isCompact_Icc.image_of_continuousOn hΦ_cont)
      obtain ⟨R_u, hR_u⟩ := hK_u.isBounded.subset_closedBall 0
      obtain ⟨C_u, hC_u⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_u).exists_bound_of_continuousOn
          (hg1.continuous_fderiv one_ne_zero).continuousOn
      let L_u : ℝ≥0 := ⟨max C_u 0, le_max_right C_u 0⟩
      have hL_u : LipschitzOnWith L_u g (Metric.closedBall 0 R_u) :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun y _ ↦ (hg1.differentiable one_ne_zero).differentiableAt)
          (fun y hy ↦ by
            have hle : ‖fderiv ℝ g y‖ ≤ (L_u : ℝ) := (hC_u y hy).trans (le_max_left C_u 0)
            exact_mod_cast hle)
          (convex_closedBall 0 R_u)
      exact ODE_solution_unique_of_mem_Icc_right
        (v := fun _ y ↦ g y) (s := fun _ ↦ Metric.closedBall 0 R_u) (K := L_u)
        (fun _ _ ↦ hL_u)
        hη_cont (fun u hu ↦ (hη.2.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        (fun u hu ↦ hR_u (Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩))
        hΦ_cont (fun u hu ↦ ((hΦ_sol (η 0)).2.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        (fun u hu ↦ hR_u (Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩))
        (by simp [Φ, normalizedFlow]) ⟨hs, le_rfl⟩
    obtain ⟨γ, hγ⟩ := hgas.exists_globalForwardODESol (η 0)
    have hγ' : IsGlobalForwardODESol f univ (γ 0) γ := ⟨rfl, hγ.2.1, hγ.2.2⟩
    have hγ_tendsto : Tendsto γ atTop (𝓝 0) := hgas.tendsto_atTop hγ'
    rw [Metric.tendsto_atTop] at hγ_tendsto ⊢
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hγ_tendsto ε hε
    let T := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
    let S := ∫ u in (0 : ℝ)..T, speedScale f (γ u)
    refine ⟨max S 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right S 0).trans hs
    have hS_le : S ≤ s := (le_max_left S 0).trans hs
    let M := max T s
    have hM0 : 0 ≤ M := hT_nonneg.trans (le_max_left T s)
    have hw_cont : ContinuousOn (fun u ↦ speedScale f (γ u)) (Icc 0 M) :=
      ((contDiff_speedScale hf).of_le (WithTop.coe_le_coe.mpr hr)).continuous.comp_continuousOn
        (hγ.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨σ, hSM0, hσ0, hσ_mem, hστ, hσd⟩ := exists_invIntegral_Icc hM0 zero_lt_one
      hw_cont fun u _ ↦ one_le_speedScale f (γ u)
    let SM := ∫ u in (0 : ℝ)..M, speedScale f (γ u)
    have hM_le_SM : M ≤ SM := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hM0 intervalIntegrable_const
        (hw_cont.intervalIntegrable_of_Icc hM0) fun u _ ↦ one_le_speedScale f (γ u)
      simpa [SM] using h1
    have hs_mem : s ∈ Icc 0 SM := ⟨hs0, (le_max_right T s).trans hM_le_SM⟩
    have hΦ_eq_γσ : Φ (η 0) s = γ (σ s) := by
      let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ γ (σ u)
      have hψ_cont : ContinuousOn ψ (Icc 0 SM) :=
        (hγ.continuousOn.mono Icc_subset_Ici_self).comp
          (fun u hu ↦ (hσd u hu).continuousWithinAt) (fun u hu ↦ (hσ_mem u hu).1)
      have hΦ_cont : ContinuousOn (Φ (η 0)) (Icc 0 SM) :=
        ((hΦ_sol (η 0)).continuousOn).mono Icc_subset_Ici_self
      let K_u : Set (EuclideanSpace ℝ (Fin n)) := (ψ '' Icc 0 SM) ∪ (Φ (η 0) '' Icc 0 SM)
      have hK_u : IsCompact K_u :=
        (isCompact_Icc.image_of_continuousOn hψ_cont).union
          (isCompact_Icc.image_of_continuousOn hΦ_cont)
      obtain ⟨R_u, hR_u⟩ := hK_u.isBounded.subset_closedBall 0
      obtain ⟨C_u, hC_u⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_u).exists_bound_of_continuousOn
          (hg1.continuous_fderiv one_ne_zero).continuousOn
      let L_u : ℝ≥0 := ⟨max C_u 0, le_max_right C_u 0⟩
      have hL_u : LipschitzOnWith L_u g (Metric.closedBall 0 R_u) :=
        Convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun y _ ↦ (hg1.differentiable one_ne_zero).differentiableAt)
          (fun y hy ↦ by
            have hle : ‖fderiv ℝ g y‖ ≤ (L_u : ℝ) := (hC_u y hy).trans (le_max_left C_u 0)
            exact_mod_cast hle)
          (convex_closedBall 0 R_u)
      exact ODE_solution_unique_of_mem_Icc_right
        (v := fun _ y ↦ g y) (s := fun _ ↦ Metric.closedBall 0 R_u) (K := L_u)
        (fun _ _ ↦ hL_u)
        hΦ_cont (fun u hu ↦ ((hΦ_sol (η 0)).2.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        (fun u hu ↦ hR_u (Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩))
        hψ_cont (fun u hu ↦ by
          have hu' := Ico_subset_Icc_self hu
          have hd_γ : HasDerivWithinAt γ (f (γ (σ u))) (Icc 0 M) (σ u) :=
            (hγ.2.2 (σ u) (hσ_mem u hu').1.1).mono Icc_subset_Ici_self
          have hd_comp : HasDerivWithinAt ψ
              ((speedScale f (γ (σ u)))⁻¹ • f (γ (σ u))) (Icc 0 SM) u :=
            hd_γ.scomp u (hσd u hu') (fun v hv ↦ (hσ_mem v hv).1)
          have hnhds : Icc u SM ∈ 𝓝[Ici u] u :=
            mem_nhdsWithin.mpr ⟨Iio SM, isOpen_Iio, hu.2, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
          exact ((hd_comp.mono (Icc_subset_Icc_left hu.1)).mono_of_mem_nhdsWithin hnhds))
        (fun u hu ↦ hR_u (Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩))
        (by simp [Φ, normalizedFlow, ψ, hσ0, hγ.1]) hs_mem
    rw [dist_eq_norm, hη_eq s hs0, hΦ_eq_γσ]
    have hσs_ge_T : T ≤ σ s := by
      by_contra hlt
      push Not at hlt
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hw_cont.mono
          (Icc_subset_Icc_right (hlt.le.trans (le_max_left T s)))).intervalIntegrable_of_Icc
          (hσ_mem s hs_mem).1.1)
        ((hw_cont.mono (Icc_subset_Icc (hσ_mem s hs_mem).1.1
          (le_max_left T s))).intervalIntegrable_of_Icc hlt.le)
      have hnonneg : 0 ≤ ∫ (u : ℝ) in σ s..T, speedScale f (γ u) :=
        intervalIntegral.integral_nonneg (μ := volume) hlt.le fun u _ ↦
          (speedScale_pos f (γ u)).le
      have hτσs : (∫ u in (0 : ℝ)..σ s, speedScale f (γ u)) = s := (hσ_mem s hs_mem).2
      rw [hτσs] at hadd
      change s + (∫ u in (σ s)..T, speedScale f (γ u)) =
        ∫ (u : ℝ) in 0..T, speedScale f (γ u) at hadd
      dsimp only [S] at hS_le
      have hsum_le : s + (∫ u in (σ s)..T, speedScale f (γ u)) ≤ s := hadd.trans_le hS_le
      have hle_zero : (∫ u in (σ s)..T, speedScale f (γ u)) ≤ 0 := by linarith [hsum_le]
      have hpos : 0 < ∫ u in (σ s)..T, speedScale f (γ u) :=
        intervalIntegral.integral_pos hlt
          (hw_cont.mono (Icc_subset_Icc (hσ_mem s hs_mem).1.1 (le_max_left T s)))
          (fun u _ ↦ (speedScale_pos f (γ u)).le)
          ⟨σ s, ⟨le_rfl, hlt.le⟩, speedScale_pos f (γ (σ s))⟩
      exact not_lt.mpr hle_zero hpos
    have hσs_ge_T₀ : T₀ ≤ σ s := (le_max_left T₀ 0).trans hσs_ge_T
    simpa [dist_eq_norm] using hT₀ (σ s) hσs_ge_T₀

end SpeedNormalization

/-! ### 3. Uniform $\mathcal{KL}$ Decay Times on Compact Balls -/

section UniformKLDecay

variable {n : ℕ}

private lemma boundedLipschitzFlow_zero_origin
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (s : ℝ) :
    boundedLipschitzFlow g hg_lip hg_bdd 0 s = 0 := by
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (g ((fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) t)) t := fun t ↦ by
    simpa [hgas.apply_eq_zero] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))
  exact congrFun (eq_boundedLipschitzFlow g hg_lip hg_bdd hconst).symm s

lemma exists_uniform_time_ball
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (R ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ R →
        ∀ s ≥ T, ‖boundedLipschitzFlow g hg_lip hg_bdd z s‖ ≤ ε := by
  classical
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd
  have hΦ_sol : ∀ x : EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol g univ x (Φ x) := fun x ↦
    ⟨boundedLipschitzFlow_zero _ _ _ x, fun _ _ ↦ mem_univ _,
      fun s _ ↦ (hasDerivAt_boundedLipschitzFlow _ _ _ x s).hasDerivWithinAt⟩
  obtain ⟨δ, hδ, hstab⟩ := hgas.isLyapunovStable.norm_lt_of_global hε
  have hpt : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∃ t : ℝ, 0 ≤ t ∧ ‖Φ z t‖ < δ / 2 := by
    intro z _
    have htend : Tendsto (Φ z) atTop (𝓝 0) :=
      hgas.tendsto_atTop ⟨rfl, (hΦ_sol z).2.1, (hΦ_sol z).2.2⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
    refine ⟨max N 0, le_max_right N 0, ?_⟩
    simpa [dist_eq_norm] using hN (max N 0) (le_max_left N 0)
  choose tz htz0 htz_lt using fun z (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ↦
    hpt z hz
  let tz' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    if hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R then tz z hz else 0
  have htz'_nonneg : ∀ z, 0 ≤ tz' z := fun z ↦ by
    dsimp [tz']; split_ifs with hz
    · exact htz0 z hz
    · exact le_rfl
  let U : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ {w | ‖Φ w (tz' z)‖ < δ}
  have hU_open : ∀ z, IsOpen (U z) := fun z ↦
    isOpen_lt (((continuous_boundedLipschitzFlow g hg_lip hg_bdd).comp
      (continuous_id.prodMk continuous_const)).norm) continuous_const
  have hcover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      ⋃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, U z := by
    intro z hz
    refine mem_biUnion hz ?_
    change ‖Φ z (tz' z)‖ < δ
    dsimp [tz']
    rw [dite_eq_left hz]
    linarith [htz_lt z hz]
  obtain ⟨F, -, hF_fin, hF⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).elim_finite_subcover_image
      (fun z _ ↦ hU_open z) hcover
  let Fs : Finset (EuclideanSpace ℝ (Fin n)) := hF_fin.toFinset
  let T : ℝ := ∑ w ∈ Fs, tz' w
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun w _ ↦ htz'_nonneg w
  refine ⟨T, hT0, fun z hz s hs ↦ ?_⟩
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp (hF hz_ball)
  have htw_le : tz' w ≤ T :=
    Finset.single_le_sum (fun u _ ↦ htz'_nonneg u) (hF_fin.mem_toFinset.mpr hwF)
  have hs_sub : 0 ≤ s - tz' w := by linarith
  have hflow_eq : Φ z s = Φ (Φ z (tz' w)) (s - tz' w) := by
    dsimp [Φ]
    rw [← boundedLipschitzFlow_add g hg_lip hg_bdd z (tz' w) (s - tz' w), add_sub_cancel]
  change ‖Φ z s‖ ≤ ε
  rw [hflow_eq]
  change ‖Φ z (tz' w)‖ < δ at hzw
  have hsol_w : IsGlobalForwardODESol g univ (Φ (Φ z (tz' w)) 0) (Φ (Φ z (tz' w))) := by
    simpa only [Φ, boundedLipschitzFlow_zero] using hΦ_sol (Φ z (tz' w))
  have hbound := hstab (Φ (Φ z (tz' w))) hsol_w
    (by simpa [Φ, boundedLipschitzFlow_zero] using hzw) (s - tz' w) hs_sub
  simpa only [sub_zero] using hbound.le

private lemma exists_uniform_bound_ball
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (R : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ R →
        ∀ s ≥ 0, ‖boundedLipschitzFlow g hg_lip hg_bdd z s‖ ≤ M := by
  obtain ⟨T, hT0, hT⟩ := exists_uniform_time_ball hg_lip hg_bdd hgas R 1 zero_lt_one
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc 0 T
  have hK : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuous_boundedLipschitzFlow g hg_lip hg_bdd).norm.continuousOn)
  refine ⟨max (max C 0) 1, le_max_right _ 1, fun z hz s hs ↦ ?_⟩
  rcases le_or_gt s T with hsT | hsT
  · have hmem : (z, s) ∈ K :=
      ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz, ⟨hs, hsT⟩⟩
    have h1 := hC (z, s) hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_left C 0).trans (le_max_left _ 1))
  · exact (hT z hz s hsT.le).trans (le_max_right _ 1)

private noncomputable def decayTimeSeq
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    max (decayTimeSeq hg_lip hg_bdd hgas m + 1)
      (max ((m + 1 : ℕ) : ℝ)
        (exists_uniform_time_ball hg_lip hg_bdd hgas 1 ((1 / 2 : ℝ) ^ (m + 1))
          (by positivity)).choose)

private lemma decayTimeSeq_lt_succ
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (m : ℕ) :
    decayTimeSeq hg_lip hg_bdd hgas m < decayTimeSeq hg_lip hg_bdd hgas (m + 1) := by
  dsimp [decayTimeSeq]
  linarith [le_max_left (decayTimeSeq hg_lip hg_bdd hgas m + 1)
    (max ((m + 1 : ℕ) : ℝ)
      (exists_uniform_time_ball hg_lip hg_bdd hgas 1 ((1 / 2 : ℝ) ^ (m + 1))
        (by positivity)).choose)]

private lemma strictMono_decayTimeSeq
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) :
    StrictMono (decayTimeSeq hg_lip hg_bdd hgas) :=
  strictMono_nat_of_lt_succ (decayTimeSeq_lt_succ hg_lip hg_bdd hgas)

private lemma natCast_le_decayTimeSeq
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) :
    ∀ m : ℕ, (m : ℝ) ≤ decayTimeSeq hg_lip hg_bdd hgas m
  | 0 => by simp [decayTimeSeq]
  | m + 1 => by
    dsimp [decayTimeSeq]
    exact (le_max_left _ _).trans (le_max_right _ _)

private lemma norm_boundedLipschitzFlow_le_two_pow_neg
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 1)
    {s : ℝ} (hs : decayTimeSeq hg_lip hg_bdd hgas m ≤ s) :
    ‖boundedLipschitzFlow g hg_lip hg_bdd z s‖ ≤ (1 / 2 : ℝ) ^ m := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm) with ⟨k, rfl⟩
  have hspec := (exists_uniform_time_ball hg_lip hg_bdd hgas 1 ((1 / 2 : ℝ) ^ (k + 1))
    (by positivity)).choose_spec.2
  have hs' : (exists_uniform_time_ball hg_lip hg_bdd hgas 1 ((1 / 2 : ℝ) ^ (k + 1))
      (by positivity)).choose ≤ s := by
    dsimp [decayTimeSeq] at hs
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  exact hspec z hz s hs'

end UniformKLDecay

/-! ### 4. Locally Lipschitz Massera Strict Lyapunov Function -/

section MasseraLyapunov

variable {n : ℕ}

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun k ↦ ?_
  rw [pow_succ']

private lemma gronwall_boundedLipschitzFlow
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) {R T : ℝ} (_hR : 0 ≤ R) (_hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          ∀ s ∈ Icc 0 T,
            ‖boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x s -
              boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ y s‖ ≤ C * ‖x - y‖ := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  let U := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + T)
  obtain ⟨C_g, hC_g⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + T)).exists_bound_of_continuousOn
      (hg1.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ≥0 := ⟨max C_g 0, le_max_right C_g 0⟩
  have hL : LipschitzOnWith L g U :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (hg1.differentiable one_ne_zero).differentiableAt)
      (fun z hz ↦ by
        have hle : ‖fderiv ℝ g z‖ ≤ (L : ℝ) := (hC_g z hz).trans (le_max_left C_g 0)
        exact_mod_cast hle)
      (convex_closedBall 0 (R + T))
  have hstay : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ s ∈ Icc 0 T, Φ z s ∈ U := by
    intro z hz s hs
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd z 0 s
    rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp
    calc ‖Φ z s‖ = ‖(Φ z s - z) + z‖ := by abel_nf
      _ ≤ ‖Φ z s - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ s + R := add_le_add hdisp hz
      _ ≤ R + T := by linarith [hs.2]
  refine ⟨Real.exp ((L : ℝ) * T), (Real.exp_pos _).le, fun x hx y hy s hs ↦ ?_⟩
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ z ↦ g z) (s := fun _ ↦ U) (K := L) (a := 0) (b := T)
    (f := Φ x) (g := Φ y) (δ := dist x y)
    (fun _ _ ↦ hL)
    ((continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x u).continuousAt).continuousOn)
    (fun u (_ : u ∈ Ico 0 T) ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x u).hasDerivWithinAt)
    (fun u hu ↦ hstay x hx u (Ico_subset_Icc_self hu))
    ((continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' y u).continuousAt).continuousOn)
    (fun u (_ : u ∈ Ico 0 T) ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' y u).hasDerivWithinAt)
    (fun u hu ↦ hstay y hy u (Ico_subset_Icc_self hu))
    (by simp [Φ]) s hs
  rw [sub_zero, dist_eq_norm, dist_eq_norm] at hgron
  have hexp : Real.exp ((L : ℝ) * s) ≤ Real.exp ((L : ℝ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
  calc ‖Φ x s - Φ y s‖ ≤ ‖x - y‖ * Real.exp ((L : ℝ) * s) := hgron
    _ ≤ ‖x - y‖ * Real.exp ((L : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = Real.exp ((L : ℝ) * T) * ‖x - y‖ := mul_comm _ _

/-- Monotone convergence horizon `T_k(m)` beyond which trajectories of norm `≤ m` stay inside
the ball of radius `2^{-(k+1)}`. -/
noncomputable def masseraLayerHorizon
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) : ℕ → ℝ
  | 0 =>
    (exists_uniform_time_ball hg_lip hg_bdd hgas 0 ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)).choose
  | m + 1 =>
    max (masseraLayerHorizon hg_lip hg_bdd hgas k m)
      ((exists_uniform_time_ball hg_lip hg_bdd hgas ((m + 1 : ℕ) : ℝ) ((1 / 2 : ℝ) ^ (k + 1))
        (by positivity)).choose)

lemma masseraLayerHorizon_zero_def
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    masseraLayerHorizon hg_lip hg_bdd hgas k 0 =
      (exists_uniform_time_ball hg_lip hg_bdd hgas 0 ((1 / 2 : ℝ) ^ (k + 1))
        (by positivity)).choose := rfl

lemma masseraLayerHorizon_succ_def
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k m : ℕ) :
    masseraLayerHorizon hg_lip hg_bdd hgas k (m + 1) =
      max (masseraLayerHorizon hg_lip hg_bdd hgas k m)
        ((exists_uniform_time_ball hg_lip hg_bdd hgas ((m + 1 : ℕ) : ℝ) ((1 / 2 : ℝ) ^ (k + 1))
          (by positivity)).choose) := rfl

private lemma masseraLayerHorizon_nonneg
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    ∀ m : ℕ, 0 ≤ masseraLayerHorizon hg_lip hg_bdd hgas k m
  | 0 =>
    (exists_uniform_time_ball hg_lip hg_bdd hgas 0 ((1 / 2 : ℝ) ^ (k + 1))
      (by positivity)).choose_spec.1
  | m + 1 =>
    (masseraLayerHorizon_nonneg hg_lip hg_bdd hgas k m).trans (le_max_left _ _)

private lemma monotone_masseraLayerHorizon
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    Monotone (masseraLayerHorizon hg_lip hg_bdd hgas k) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma norm_boundedLipschitzFlow_le_of_horizon
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) {k m : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ m)
    {s : ℝ} (hs : masseraLayerHorizon hg_lip hg_bdd hgas k m ≤ s) :
    ‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rcases m with _ | m
  · exact (exists_uniform_time_ball hg_lip hg_bdd hgas 0 ((1 / 2 : ℝ) ^ (k + 1))
      (by positivity)).choose_spec.2 x (by simpa using hx) s hs
  · have hs' : (exists_uniform_time_ball hg_lip hg_bdd hgas ((m + 1 : ℕ) : ℝ)
        ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)).choose ≤ s :=
      (le_max_right _ _).trans hs
    exact (exists_uniform_time_ball hg_lip hg_bdd hgas ((m + 1 : ℕ) : ℝ) ((1 / 2 : ℝ) ^ (k + 1))
      (by positivity)).choose_spec.2 x hx s hs'

/-- The `k`-th finite-horizon Massera integral layer
`∫_0^{T_k(⌈‖x‖⌉)} max(0, ‖Φ_g(x, s)‖ - 2^{-(k+1)}) ds`. -/
noncomputable def masseraLayer
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in (0 : ℝ)..masseraLayerHorizon hg_lip hg_bdd hgas k ⌈‖x‖⌉₊,
    max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ - (1 / 2 : ℝ) ^ (k + 1))

lemma masseraLayer_def
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    masseraLayer hg_lip hg_bdd hgas k x =
      ∫ s in (0 : ℝ)..masseraLayerHorizon hg_lip hg_bdd hgas k ⌈‖x‖⌉₊,
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ - (1 / 2 : ℝ) ^ (k + 1)) := rfl

private lemma masseraLayer_eq_integral_of_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {S : ℝ}
    (hS : masseraLayerHorizon hg_lip hg_bdd hgas k ⌈‖x‖⌉₊ ≤ S) :
    masseraLayer hg_lip hg_bdd hgas k x =
      ∫ s in (0 : ℝ)..S,
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ - (1 / 2 : ℝ) ^ (k + 1)) := by
  let S₀ := masseraLayerHorizon hg_lip hg_bdd hgas k ⌈‖x‖⌉₊
  have hS₀ : 0 ≤ S₀ := masseraLayerHorizon_nonneg hg_lip hg_bdd hgas k ⌈‖x‖⌉₊
  have hcont : Continuous fun s : ℝ ↦
      max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ - (1 / 2 : ℝ) ^ (k + 1)) :=
    continuous_const.max (((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd x s).continuousAt).norm).sub
        continuous_const)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 S₀) (hcont.intervalIntegrable S₀ S)
  have htail : (∫ s in S₀..S,
      max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd x s‖ - (1 / 2 : ℝ) ^ (k + 1))) = 0 := by
    rw [intervalIntegral.integral_of_le hS]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    apply max_eq_left
    linarith [norm_boundedLipschitzFlow_le_of_horizon hg_lip hg_bdd hgas (k := k)
      (Nat.le_ceil ‖x‖) hs.1.le]
  dsimp [masseraLayer]
  linarith

private lemma masseraLayer_nonneg
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ masseraLayer hg_lip hg_bdd hgas k x :=
  intervalIntegral.integral_nonneg (μ := volume)
    (masseraLayerHorizon_nonneg hg_lip hg_bdd hgas k ⌈‖x‖⌉₊) fun _ _ ↦ le_max_left 0 _

@[simp]
lemma masseraLayer_zero
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M)
    (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    masseraLayer hg_lip hg_bdd hgas k 0 = 0 := by
  dsimp [masseraLayer]
  simp [boundedLipschitzFlow_zero_origin hg_lip hg_bdd hgas]

lemma exists_lipschitzOnWith_masseraLayer
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k m : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  let S := masseraLayerHorizon hg_lip hg_bdd' hgas k m
  have hS : 0 ≤ S := masseraLayerHorizon_nonneg hg_lip hg_bdd' hgas k m
  obtain ⟨C, hC0, hgron⟩ := gronwall_boundedLipschitzFlow hg1 hg_lip hg_bdd (Nat.cast_nonneg m) hS
  let L : ℝ≥0 := ⟨S * C, mul_nonneg hS hC0⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx' : ‖x‖ ≤ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ m := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hSx : masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖x‖⌉₊ ≤ S :=
    monotone_masseraLayerHorizon hg_lip hg_bdd' hgas k (Nat.ceil_le.mpr hx')
  have hSy : masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖y‖⌉₊ ≤ S :=
    monotone_masseraLayerHorizon hg_lip hg_bdd' hgas k (Nat.ceil_le.mpr hy')
  rw [masseraLayer_eq_integral_of_le hg_lip hg_bdd' hgas k x hSx,
    masseraLayer_eq_integral_of_le hg_lip hg_bdd' hgas k y hSy,
    Real.dist_eq, ← intervalIntegral.integral_sub]
  · calc |∫ s in (0 : ℝ)..S,
            (max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1)) -
              max 0 (‖Φ y s‖ - (1 / 2 : ℝ) ^ (k + 1)))|
        ≤ ∫ s in (0 : ℝ)..S,
            |max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1)) -
              max 0 (‖Φ y s‖ - (1 / 2 : ℝ) ^ (k + 1))| :=
          intervalIntegral.abs_integral_le_integral_abs hS
      _ ≤ ∫ _ in (0 : ℝ)..S, C * ‖x - y‖ := by
          refine intervalIntegral.integral_mono_on (μ := volume) hS ?_ intervalIntegrable_const
            fun s hs ↦ ?_
          · exact ((continuous_const.max (((continuous_iff_continuousAt.mpr fun u ↦
              (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x u).continuousAt).norm).sub
                continuous_const)).sub (continuous_const.max (((continuous_iff_continuousAt.mpr
                fun u ↦
                  (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' y u).continuousAt).norm).sub
                continuous_const))).abs.intervalIntegrable 0 S
          · calc |max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1)) -
                    max 0 (‖Φ y s‖ - (1 / 2 : ℝ) ^ (k + 1))|
                ≤ |(‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1)) - (‖Φ y s‖ - (1 / 2 : ℝ) ^ (k + 1))| :=
                  abs_max_zero_sub_le _ _
              _ = |‖Φ x s‖ - ‖Φ y s‖| := by ring_nf
              _ ≤ ‖Φ x s - Φ y s‖ := abs_norm_sub_norm_le _ _
              _ ≤ C * ‖x - y‖ := hgron x hx y hy s hs
      _ = (L : ℝ) * dist x y := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, dist_eq_norm]
          change S * (C * ‖x - y‖) = (S * C) * ‖x - y‖
          ring
  · exact (continuous_const.max (((continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x u).continuousAt).norm).sub
        continuous_const)).intervalIntegrable 0 S
  · exact (continuous_const.max (((continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' y u).continuousAt).norm).sub
        continuous_const)).intervalIntegrable 0 S

private lemma masseraLayer_flow_sub
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k
        (boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x t) -
      masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x =
      -∫ s in (0 : ℝ)..t,
        max 0 (‖boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x s‖ -
          (1 / 2 : ℝ) ^ (k + 1)) := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  let m := max ⌈‖x‖⌉₊ ⌈‖Φ x t‖⌉₊
  let S := masseraLayerHorizon hg_lip hg_bdd' hgas k m
  have hS : 0 ≤ S := masseraLayerHorizon_nonneg hg_lip hg_bdd' hgas k m
  have hS_x : masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖x‖⌉₊ ≤ t + S :=
    (monotone_masseraLayerHorizon hg_lip hg_bdd' hgas k (le_max_left _ _)).trans (by linarith)
  have hS_xt : masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖Φ x t‖⌉₊ ≤ S :=
    monotone_masseraLayerHorizon hg_lip hg_bdd' hgas k (le_max_right _ _)
  rw [masseraLayer_eq_integral_of_le hg_lip hg_bdd' hgas k x hS_x,
    masseraLayer_eq_integral_of_le hg_lip hg_bdd' hgas k (Φ x t) hS_xt]
  let h : ℝ → ℝ := fun s ↦ max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1))
  have hcont : Continuous h :=
    continuous_const.max (((continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x u).continuousAt).norm).sub
        continuous_const)
  have hshift : (∫ u in (0 : ℝ)..S, max 0 (‖Φ (Φ x t) u‖ - (1 / 2 : ℝ) ^ (k + 1))) =
      ∫ s in t..(t + S), h s := by
    have h1 : (fun u : ℝ ↦ max 0 (‖Φ (Φ x t) u‖ - (1 / 2 : ℝ) ^ (k + 1))) = fun u ↦ h (t + u) := by
      ext u; dsimp [h, Φ]; rw [boundedLipschitzFlow_add]
    rw [h1, intervalIntegral.integral_comp_add_left h t, add_zero]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + S))
  change (∫ u in (0 : ℝ)..S, max 0 (‖Φ (Φ x t) u‖ - (1 / 2 : ℝ) ^ (k + 1))) -
    (∫ s in (0 : ℝ)..(t + S), h s) = -(∫ s in (0 : ℝ)..t, h s)
  linarith

/-- Positive summability weight `c_k` for the `k`-th Massera layer on `B(0, k + 1)`. -/
noncomputable def masseraLayerCoeff
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k : ℕ) : ℝ :=
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let S := masseraLayerHorizon hg_lip hg_bdd' hgas k (k + 1)
  let L_k := (exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas k (k + 1)).choose
  (1 / 2 : ℝ) ^ (k + 1) / (1 + S * (((k + 1 : ℕ) : ℝ) + S) + (L_k : ℝ))

lemma masseraLayerCoeff_def
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    masseraLayerCoeff hg1 hg_lip hg_bdd hgas k =
      let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
      let S := masseraLayerHorizon hg_lip hg_bdd' hgas k (k + 1)
      let L_k := (exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas k (k + 1)).choose
      (1 / 2 : ℝ) ^ (k + 1) / (1 + S * (((k + 1 : ℕ) : ℝ) + S) + (L_k : ℝ)) := rfl

lemma masseraLayerCoeff_pos
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k : ℕ) :
    0 < masseraLayerCoeff hg1 hg_lip hg_bdd hgas k := by
  dsimp [masseraLayerCoeff]
  have hS := masseraLayerHorizon_nonneg hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k (k + 1)
  positivity

private lemma masseraLayer_le_bound_on_ball
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (k + 1 : ℕ)) :
    masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x ≤
      masseraLayerHorizon hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k (k + 1) *
        (((k + 1 : ℕ) : ℝ) +
          masseraLayerHorizon hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k (k + 1)) := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let S := masseraLayerHorizon hg_lip hg_bdd' hgas k (k + 1)
  have hS : 0 ≤ S := masseraLayerHorizon_nonneg hg_lip hg_bdd' hgas k (k + 1)
  have hSx : masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖x‖⌉₊ ≤ S :=
    monotone_masseraLayerHorizon hg_lip hg_bdd' hgas k (Nat.ceil_le.mpr hx)
  rw [masseraLayer_eq_integral_of_le hg_lip hg_bdd' hgas k x hSx]
  have hcont : Continuous fun s : ℝ ↦
      max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ - (1 / 2 : ℝ) ^ (k + 1)) :=
    continuous_const.max (((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x s).continuousAt).norm).sub
        continuous_const)
  calc ∫ s in (0 : ℝ)..S,
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ - (1 / 2 : ℝ) ^ (k + 1))
      ≤ ∫ _ in (0 : ℝ)..S, (((k + 1 : ℕ) : ℝ) + S) := by
        refine intervalIntegral.integral_mono_on (μ := volume) hS
          (hcont.intervalIntegrable 0 S) intervalIntegrable_const fun s hs ↦ ?_
        apply max_le (by positivity)
        have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 s
        rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp
        have hnorm_s : ‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ ≤ ((k + 1 : ℕ) : ℝ) + S := by
          calc ‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖
              = ‖(boundedLipschitzFlow g hg_lip hg_bdd' x s - x) + x‖ := by abel_nf
            _ ≤ ‖boundedLipschitzFlow g hg_lip hg_bdd' x s - x‖ + ‖x‖ := norm_add_le _ _
            _ ≤ s + ((k + 1 : ℕ) : ℝ) := add_le_add hdisp hx
            _ ≤ ((k + 1 : ℕ) : ℝ) + S := by linarith [hs.2]
        have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith
    _ = S * (((k + 1 : ℕ) : ℝ) + S) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Locally Lipschitz Massera converse Lyapunov function `∑' k, c_k · V_k(x)` for a bounded
locally Lipschitz globally asymptotically stable vector field. -/
noncomputable def locallyLipschitzMassera
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' k : ℕ, masseraLayerCoeff hg1 hg_lip hg_bdd hgas k *
    masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x

lemma locallyLipschitzMassera_def
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x =
      ∑' k : ℕ, masseraLayerCoeff hg1 hg_lip hg_bdd hgas k *
        masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x := rfl

private lemma summable_locallyLipschitzMassera
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    Summable fun k : ℕ ↦ masseraLayerCoeff hg1 hg_lip hg_bdd hgas k *
      masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x := by
  let K := ⌈‖x‖⌉₊
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas _).le
      (masseraLayer_nonneg _ _ _ _ _))
    (fun j ↦ ?_)
    ((summable_nat_add_iff K).mpr summable_half_pow_succ)
  have hx_le : ‖x‖ ≤ ((j + K + 1 : ℕ) : ℝ) := by
    have h1 : ‖x‖ ≤ (K : ℝ) := Nat.le_ceil ‖x‖
    have h2 : (K : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ j + K + 1)
    exact h1.trans h2
  have hlayer := masseraLayer_le_bound_on_ball hg_lip hg_bdd hgas (j + K) hx_le
  dsimp [masseraLayerCoeff]
  set S := masseraLayerHorizon hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas (j + K) (j + K + 1)
  set L := ((exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas
    (j + K) (j + K + 1)).choose : ℝ)
  have hS : 0 ≤ S := masseraLayerHorizon_nonneg hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas
    (j + K) (j + K + 1)
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc (1 / 2 : ℝ) ^ (j + K + 1) * masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas (j + K) x
      ≤ (1 / 2 : ℝ) ^ (j + K + 1) * (S * (((j + K + 1 : ℕ) : ℝ) + S)) :=
        mul_le_mul_of_nonneg_left hlayer (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (j + K + 1) * (1 + S * (((j + K + 1 : ℕ) : ℝ) + S) + L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma locallyLipschitzMassera_nonneg
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x :=
  tsum_nonneg fun k ↦ mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k).le
    (masseraLayer_nonneg _ _ _ k x)

@[simp]
lemma locallyLipschitzMassera_zero
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) :
    locallyLipschitzMassera hg1 hg_lip hg_bdd hgas 0 = 0 := by
  dsimp [locallyLipschitzMassera]
  simp [masseraLayer_zero]

lemma locallyLipschitzMassera_pos_of_ne
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (‖x‖ / 2) (half_pos hx_pos)
  have hk1 : (1 / 2 : ℝ) ^ (k + 1) < ‖x‖ / 2 := by
    have h1 := hk (k + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let S₀ := masseraLayerHorizon hg_lip hg_bdd' hgas k ⌈‖x‖⌉₊
  have hS₀ : 0 ≤ S₀ := masseraLayerHorizon_nonneg hg_lip hg_bdd' hgas k ⌈‖x‖⌉₊
  have hlayer_pos : 0 < masseraLayer hg_lip hg_bdd' hgas k x := by
    have hcont : Continuous fun s : ℝ ↦
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ - (1 / 2 : ℝ) ^ (k + 1)) :=
      continuous_const.max (((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x s).continuousAt).norm).sub
          continuous_const)
    have hpos0 : ‖x‖ / 2 <
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x 0‖ - (1 / 2 : ℝ) ^ (k + 1)) := by
      rw [boundedLipschitzFlow_zero]
      exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) 0 hpos0
    let t₁ := min (δ / 2) (S₀ / 2)
    have ht₁_pos : 0 < t₁ := by
      refine lt_min (half_pos hδ) (half_pos (lt_of_le_of_ne hS₀ ?_))
      intro h0
      have hle0 := norm_boundedLipschitzFlow_le_of_horizon hg_lip hg_bdd' hgas (k := k)
        (Nat.le_ceil ‖x‖) (s := 0) (by linarith [show S₀ = 0 from h0.symm])
      rw [boundedLipschitzFlow_zero] at hle0
      linarith
    have ht₁_le : t₁ ≤ S₀ := (min_le_right _ _).trans (by linarith)
    have hsub_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 t₁) (hcont.intervalIntegrable t₁ S₀)
    have htail_nonneg : 0 ≤ ∫ s in t₁..S₀,
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ - (1 / 2 : ℝ) ^ (k + 1)) :=
      intervalIntegral.integral_nonneg (μ := volume) ht₁_le fun _ _ ↦ le_max_left 0 _
    have hhead_pos : t₁ * (‖x‖ / 2) ≤ ∫ s in (0 : ℝ)..t₁,
        max 0 (‖boundedLipschitzFlow g hg_lip hg_bdd' x s‖ - (1 / 2 : ℝ) ^ (k + 1)) := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) ht₁_pos.le
        intervalIntegrable_const (hcont.intervalIntegrable 0 t₁) fun s hs ↦ by
          have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
          exact (hball hs_ball).le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      linarith [show ‖x‖ / 2 * t₁ = t₁ * (‖x‖ / 2) by ring]
    dsimp [masseraLayer]
    have hmul_pos : 0 < t₁ * (‖x‖ / 2) := mul_pos ht₁_pos (half_pos hx_pos)
    linarith
  have hterm_le := (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x).le_tsum k
    fun j _ ↦ mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas j).le
      (masseraLayer_nonneg _ _ _ j x)
  exact lt_of_lt_of_le
    (mul_pos (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k) hlayer_pos) hterm_le

private lemma tsum_half_pow_nat_add_le_one (m : ℕ) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + m + 1)) ≤ 1 := by
  have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ']
    rw [h, tsum_mul_left, tsum_geometric_two]; norm_num
  have hsplit := summable_half_pow_succ.sum_add_tsum_nat_add m
  have hfin_nn : 0 ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

lemma exists_lipschitzOnWith_locallyLipschitzMassera
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (m : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (locallyLipschitzMassera hg1 hg_lip hg_bdd hgas)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) := by
  let c : ℕ → ℝ := masseraLayerCoeff hg1 hg_lip hg_bdd hgas
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    masseraLayer hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas k x
  let C_lip : ℕ → ℕ → ℝ := fun k r ↦
    ((exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas k r).choose : ℝ)
  let L_head : ℝ := ∑ k ∈ Finset.range m, c k * C_lip k m
  have hL_head : 0 ≤ L_head := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k).le (NNReal.coe_nonneg _)
  let L : ℝ≥0 := ⟨L_head + 1, by linarith⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |(∑' k : ℕ, c k * φ k x) - (∑' k : ℕ, c k * φ k y)| ≤ (L : ℝ) * ‖x - y‖
  rw [← (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x).sum_add_tsum_nat_add m,
    ← (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas y).sum_add_tsum_nat_add m,
    add_sub_add_comm]
  have hhead_le : |(∑ k ∈ Finset.range m, c k * φ k x) -
      (∑ k ∈ Finset.range m, c k * φ k y)| ≤ L_head * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range m, (c k * φ k x - c k * φ k y)|
        ≤ ∑ k ∈ Finset.range m, |c k * φ k x - c k * φ k y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, (c k * C_lip k m) * ‖x - y‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_pos (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k),
            mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_
            (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k).le
          have hlip :=
            (exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas k m).choose_spec.dist_le_mul
              x hx y hy
          simpa [Real.dist_eq, dist_eq_norm, C_lip, φ] using hlip
      _ = L_head * ‖x - y‖ := by rw [← Finset.sum_mul]
  have htail_term : ∀ j : ℕ,
      ‖c (j + m) * φ (j + m) x - c (j + m) * φ (j + m) y‖ ≤
        (1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖ := by
    intro j
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_pos (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas (j + m))]
    have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) ⊆
        Metric.closedBall 0 ((j + m + 1 : ℕ) : ℝ) :=
      Metric.closedBall_subset_closedBall (by exact_mod_cast (by omega : m ≤ j + m + 1))
    have hlip := (exists_lipschitzOnWith_masseraLayer hg1 hg_lip hg_bdd hgas (j + m)
      (j + m + 1)).choose_spec.dist_le_mul x (hsub_ball hx) y (hsub_ball hy)
    rw [Real.dist_eq, dist_eq_norm] at hlip
    change c (j + m) * |φ (j + m) x - φ (j + m) y| ≤ (1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖
    dsimp only [c, masseraLayerCoeff]
    set S := masseraLayerHorizon hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas (j + m) (j + m + 1)
    set L_j := C_lip (j + m) (j + m + 1)
    have hS : 0 ≤ S := masseraLayerHorizon_nonneg hg_lip ⟨1, zero_le_one, hg_bdd⟩ hgas
      (j + m) (j + m + 1)
    have hL_j : 0 ≤ L_j := NNReal.coe_nonneg _
    have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + m + 1) := by positivity
    have hnorm_nn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hprod_nn : 0 ≤ S * (((j + m + 1 : ℕ) : ℝ) + S) := by positivity
    calc ((1 / 2 : ℝ) ^ (j + m + 1) / (1 + S * (((j + m + 1 : ℕ) : ℝ) + S) + L_j)) *
          |φ (j + m) x - φ (j + m) y|
        ≤ ((1 / 2 : ℝ) ^ (j + m + 1) / (1 + S * (((j + m + 1 : ℕ) : ℝ) + S) + L_j)) *
            (L_j * ‖x - y‖) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hdenom : L_j ≤ 1 + S * (((j + m + 1 : ℕ) : ℝ) + S) + L_j := by linarith
          calc (1 / 2 : ℝ) ^ (j + m + 1) * (L_j * ‖x - y‖)
              = ((1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖) * L_j := by ring
            _ ≤ ((1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖) *
                  (1 + S * (((j + m + 1 : ℕ) : ℝ) + S) + L_j) :=
                mul_le_mul_of_nonneg_left hdenom (mul_nonneg hpos_pow.le hnorm_nn)
  have htail_summ : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + m + 1) * ‖x - y‖ :=
    ((summable_nat_add_iff m).mpr summable_half_pow_succ).mul_right _
  have hnorm_summ : Summable fun j : ℕ ↦
      ‖c (j + m) * φ (j + m) x - c (j + m) * φ (j + m) y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_term htail_summ
  have hsx : Summable fun j : ℕ ↦ c (j + m) * φ (j + m) x :=
    (summable_nat_add_iff m).mpr (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x)
  have hsy : Summable fun j : ℕ ↦ c (j + m) * φ (j + m) y :=
    (summable_nat_add_iff m).mpr (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas y)
  have htail_le : |(∑' j : ℕ, c (j + m) * φ (j + m) x) -
      (∑' j : ℕ, c (j + m) * φ (j + m) y)| ≤ 1 * ‖x - y‖ := by
    rw [← hsx.tsum_sub hsy]
    have h1 := (norm_tsum_le_tsum_norm hnorm_summ).trans
      (hnorm_summ.tsum_le_tsum htail_term htail_summ)
    rw [Real.norm_eq_abs, tsum_mul_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (tsum_half_pow_nat_add_le_one m) (norm_nonneg _))
  calc |(∑ k ∈ Finset.range m, c k * φ k x - ∑ k ∈ Finset.range m, c k * φ k y) +
          (∑' j : ℕ, c (j + m) * φ (j + m) x - ∑' j : ℕ, c (j + m) * φ (j + m) y)|
      ≤ |∑ k ∈ Finset.range m, c k * φ k x - ∑ k ∈ Finset.range m, c k * φ k y| +
          |∑' j : ℕ, c (j + m) * φ (j + m) x - ∑' j : ℕ, c (j + m) * φ (j + m) y| :=
        abs_add_le _ _
    _ ≤ L_head * ‖x - y‖ + 1 * ‖x - y‖ := add_le_add hhead_le htail_le
    _ = (L : ℝ) * ‖x - y‖ := by
        change L_head * ‖x - y‖ + 1 * ‖x - y‖ = (L_head + 1) * ‖x - y‖
        ring

lemma continuous_locallyLipschitzMassera
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) :
    Continuous (locallyLipschitzMassera hg1 hg_lip hg_bdd hgas) := by
  rw [continuous_iff_continuousAt]
  intro x
  let m := ⌈‖x‖⌉₊ + 1
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas m
  refine hL.continuousOn.continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
  have h2 : ((⌈‖x‖⌉₊ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : ⌈‖x‖⌉₊ < m)
  linarith

lemma locallyLipschitzMassera_coercive
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 2 ≤ R) (hx : R ≤ ‖x‖) :
    masseraLayerCoeff hg1 hg_lip hg_bdd hgas 0 * (R ^ 2 / 8) ≤
      locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  have hS_le : R / 2 ≤ masseraLayerHorizon hg_lip hg_bdd' hgas 0 ⌈‖x‖⌉₊ := by
    by_contra hlt
    push Not at hlt
    have hbound := norm_boundedLipschitzFlow_le_of_horizon hg_lip hg_bdd' hgas (k := 0)
      (Nat.le_ceil ‖x‖) (s := R / 2) hlt.le
    have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 (R / 2)
    rw [boundedLipschitzFlow_zero, sub_zero, abs_of_pos (by linarith), one_mul] at hdisp
    have htri := norm_sub_norm_le x (Φ x (R / 2))
    rw [norm_sub_rev] at htri
    norm_num at hbound
    linarith
  have hcont : Continuous fun s : ℝ ↦ max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (0 + 1)) :=
    continuous_const.max (((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x s).continuousAt).norm).sub
        continuous_const)
  have hsub_add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (R / 2))
    (hcont.intervalIntegrable (R / 2) (masseraLayerHorizon hg_lip hg_bdd' hgas 0 ⌈‖x‖⌉₊))
  have htail : 0 ≤ ∫ s in (R / 2)..masseraLayerHorizon hg_lip hg_bdd' hgas 0 ⌈‖x‖⌉₊,
      max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (0 + 1)) :=
    intervalIntegral.integral_nonneg (μ := volume) hS_le fun _ _ ↦ le_max_left 0 _
  have hhead : R ^ 2 / 8 ≤
      ∫ (s : ℝ) in 0..(R / 2), max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (0 + 1)) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 0 ≤ R / 2)
      intervalIntegrable_const (hcont.intervalIntegrable 0 (R / 2)) fun s hs ↦ by
        have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 s
        rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp
        have htri := norm_sub_norm_le x (Φ x s)
        rw [norm_sub_rev] at htri
        norm_num
        have hmid : R / 4 ≤ ‖Φ x s‖ - 1 / 2 := by linarith [hs.2]
        exact Or.inr hmid
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith [show (R / 2) * (R / 4) = R ^ 2 / 8 by ring]
  have hlayer0 : R ^ 2 / 8 ≤ masseraLayer hg_lip hg_bdd' hgas 0 x := by
    dsimp [masseraLayer]; linarith
  have htsum_ge := (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x).le_tsum 0
    fun j _ ↦ mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas j).le
      (masseraLayer_nonneg _ _ _ j x)
  exact (mul_le_mul_of_nonneg_left hlayer0
    (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas 0).le).trans htsum_ge

lemma locallyLipschitzMassera_flow_sub_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) (k₀ : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
        (boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x t) -
      locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x ≤
      -(masseraLayerCoeff hg1 hg_lip hg_bdd hgas k₀ *
        ∫ s in (0 : ℝ)..t,
          max 0 (‖boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x s‖ -
            (1 / 2 : ℝ) ^ (k₀ + 1))) := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  dsimp [locallyLipschitzMassera]
  rw [← (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas (Φ x t)).tsum_sub
    (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x)]
  have hterm_eq : ∀ k : ℕ,
      masseraLayerCoeff hg1 hg_lip hg_bdd hgas k * masseraLayer hg_lip hg_bdd' hgas k (Φ x t) -
        masseraLayerCoeff hg1 hg_lip hg_bdd hgas k * masseraLayer hg_lip hg_bdd' hgas k x =
      -(masseraLayerCoeff hg1 hg_lip hg_bdd hgas k *
        ∫ s in (0 : ℝ)..t, max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1))) := by
    intro k
    rw [← mul_sub, masseraLayer_flow_sub hg_lip hg_bdd hgas k x ht, mul_neg]
  simp_rw [hterm_eq, tsum_neg]
  rw [neg_le_neg_iff]
  have hsumm_pos : Summable fun k : ℕ ↦
      masseraLayerCoeff hg1 hg_lip hg_bdd hgas k *
        ∫ s in (0 : ℝ)..t, max 0 (‖Φ x s‖ - (1 / 2 : ℝ) ^ (k + 1)) := by
    have hdiff := (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x).sub
      (summable_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas (Φ x t))
    refine hdiff.congr fun k ↦ ?_
    rw [← mul_sub, ← neg_sub, masseraLayer_flow_sub hg_lip hg_bdd hgas k x ht, neg_neg]
  exact hsumm_pos.le_tsum k₀ fun j _ ↦
    mul_nonneg (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas j).le
      (intervalIntegral.integral_nonneg (μ := volume) ht fun _ _ ↦ le_max_left 0 _)

end MasseraLyapunov

/-- Any smooth Lyapunov function for the speed-normalized vector field
`ODE.normalizedVectorField f` at `0` is also a smooth Lyapunov function for `f` at `0`. -/
lemma isSmoothLyapunovFor_of_normalizedVectorField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsSmoothLyapunovFor (normalizedVectorField f) 0 V) :
    IsSmoothLyapunovFor f 0 V := by
  refine ⟨hV.contDiff, hV.apply_zero, fun x hx ↦ hV.pos_of_ne hx,
    fun c hc ↦ hV.isCompact_sublevel hc, fun x hx ↦ ?_⟩
  have hneg := hV.inner_gradient_neg hx
  have hpos : 0 < 1 + ‖x‖ ^ 2 + ‖f x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖f x‖]
  have heq : ⟪gradient V x, normalizedVectorField f x⟫_ℝ =
      (1 + ‖x‖ ^ 2 + ‖f x‖ ^ 2)⁻¹ * ⟪gradient V x, f x⟫_ℝ := by
    simp [normalizedVectorField, speedScale, inner_smul_right]
  rw [heq] at hneg
  exact (mul_neg_iff.mp hneg).resolve_right (fun h ↦ not_lt.mpr (inv_nonneg.mpr hpos.le) h.1) |>.2

end ODE
