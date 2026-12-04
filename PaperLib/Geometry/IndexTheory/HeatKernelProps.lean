/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HeatOpPDE
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness, `C^∞` Regularity, and Semigroup of the Heat Kernel

Using the exact operator heat PDE proved in `HeatOpPDE.lean`, this module establishes the
uniqueness, regularity, and semigroup properties of `formHeatKernel C` and `heatOp C`:

1. **Energy decay uniqueness (`eq_zero_of_heat_solution`)**: any `C^2` solution `u(t)` to
   `(∂_t + Δ) u = 0` on `(0, ∞)` with uniform compact-interval bounds on `u` and `Δ u` and
   `formNorm (u t x) → 0` uniformly as `t → 0⁺` vanishes identically.
2. **Smooth bump-form localization (`eq_of_integral_apply_eq`)**: recovers pointwise kernel
   identities from equality of integral operators on `C^∞` forms.
3. **`N`-independence (`heatKernelApprox_eq_heatKernel`)**: for all `2 * k + 3 ≤ N`,
   `heatKernelApprox C N t x y = formHeatKernel C t x y`.
4. **Free `C^∞` bootstrap**: `formHeatKernel C t` is `C^∞` in `x`, `heatOp C t α` is `C^∞`, and
   weighted `L¹` patch-supported kernel integrals against `formHeatKernel C t` are `C^∞`
   (`contDiffOn_integral_kernelInFrame_heatKernel_infty`).
5. **Semigroup**: `heatOp C (t + s) α = heatOp C t (heatOp C s α)` and
   `spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x y = formHeatKernel C (t + s) x y`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

open PaperLib (NormalFramePatch spatialKernelComp spatialKernelComp_apply)

section HeatKernelProperties

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-! ### 1. Inner-product differentiation and energy decay uniqueness -/

/-- Product rule for the fiberwise alternating-form inner product along differentiable paths. -/
theorem hasDerivAt_alternatingFormInner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : ℕ}
    {u v : ℝ → (V [⋀^Fin p]→L[ℝ] ℝ)} {u' v' : V [⋀^Fin p]→L[ℝ] ℝ} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t ↦ alternatingFormInner V p (u t) (v t))
      (alternatingFormInner V p u' (v t₀) + alternatingFormInner V p (u t₀) v') t₀ := by
  let L := (alternatingFormEquiv V p).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hu' : HasDerivAt (fun t ↦ L (u t)) (L u') t₀ :=
    L.hasFDerivAt.comp_hasDerivAt t₀ hu
  have hv' : HasDerivAt (fun t ↦ L (v t)) (L v') t₀ :=
    L.hasFDerivAt.comp_hasDerivAt t₀ hv
  have hclm := ((innerSL ℝ (E := ⋀[ℝ]^p V)).hasFDerivAt.comp_hasDerivAt t₀ hu').clm_apply hv'
  dsimp only [Function.comp_def] at hclm
  have hfun : (fun t ↦ (innerSL ℝ (L (u t))) (L (v t))) =
      fun t ↦ alternatingFormInner V p (u t) (v t) := funext fun t ↦ by
    rw [alternatingFormInner_apply]; rfl
  have hd : (innerSL ℝ (L u')) (L (v t₀)) + (innerSL ℝ (L (u t₀))) (L v') =
      alternatingFormInner V p u' (v t₀) + alternatingFormInner V p (u t₀) v' := by
    rw [alternatingFormInner_apply, alternatingFormInner_apply]; rfl
  rw [hfun, hd] at hclm
  exact hclm

/-- `formNorm` is invariant under negation. -/
theorem formNorm_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (p : ℕ) (v : V [⋀^Fin p]→L[ℝ] ℝ) :
    formNorm V p (-v) = formNorm V p v := by
  rw [← neg_one_smul ℝ v, formNorm_smul, abs_neg, abs_one, one_mul]

/-- Auxiliary real-valued MVT: `formNorm` difference between `u t₁ x` and `u t₂ x` bounded by the
supremum of `formNorm (u' s x)` over `[t₁, t₂]`. -/
private theorem formNorm_sub_le_of_hasDerivAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {p : ℕ}
    {u u' : ℝ → (V [⋀^Fin p]→L[ℝ] ℝ)} {a b B : ℝ} (_hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, formNorm V p (u' t) ≤ B)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    formNorm V p (u t - u s) ≤ B * |t - s| := by
  let L := (formToExtPow V p).toContinuousLinearMap
  have hnorm : ∀ w : V [⋀^Fin p]→L[ℝ] ℝ, formNorm V p w = ‖L w‖ := fun w ↦
    formNorm_eq_norm_formToExtPow p w
  have hLd : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt (fun x ↦ L (u x)) (L (u' τ)) (Set.Icc a b) τ :=
    fun τ hτ ↦ (L.hasFDerivAt.comp_hasDerivAt τ (hderiv τ hτ)).hasDerivWithinAt
  have hLb : ∀ τ ∈ Set.Icc a b, ‖L (u' τ)‖ ≤ B := fun τ hτ ↦ by
    rw [← hnorm]; exact hbound τ hτ
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hLd hLb (convex_Icc a b) hs ht
  rw [← map_sub, ← hnorm, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- **Energy decay uniqueness**: any `C^2` solution `u` to `(∂_t + Δ_x) u = 0` on `(0, ∞)` with
uniform compact-interval `formNorm` bounds on `u` and `Δ u` and uniform initial limit
`formNorm (u t x) → 0` as `t → 0⁺` vanishes identically. -/
theorem eq_zero_of_heat_solution (hk : 1 ≤ k)
    {u : ℝ → RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hsm : ∀ {t : ℝ}, 0 < t → IsSmoothForm 𝓘(ℝ, E) 2 (u t))
    (hpde : ∀ {t : ℝ}, 0 < t → ∀ x : M,
      HasDerivAt (fun s ↦ u s x) (-roughMidLaplacian hk o (u t) x) t)
    (hbd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u t x) ≤ B ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (u t) x) ≤ B)
    (hinit : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u t x) < ε)
    {t : ℝ} (ht : 0 < t) : u t = 0 := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : NeZero (4 * k) := ⟨by omega⟩
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let Efun : ℝ → ℝ := fun s ↦
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) (u s x) ∂μ
  have hderiv : ∀ s₀ > (0 : ℝ),
      HasDerivAt Efun
        (-2 * ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (roughMidLaplacian hk o (u s₀) x) (u s₀ x) ∂μ) s₀ := fun s₀ hs₀ ↦ by
    obtain ⟨B, hB_nn, hB⟩ := hbd (t₁ := s₀ / 2) (t₂ := 3 * s₀ / 2) (by linarith) (by linarith)
    let F : ℝ → M → ℝ := fun s x ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) (u s x)
    let F' : ℝ → M → ℝ := fun s x ↦
      -2 * alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (u s) x) (u s x)
    have hball_sub : Metric.ball s₀ (s₀ / 2) ⊆ Set.Icc (s₀ / 2) (3 * s₀ / 2) := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith, by linarith⟩
    have hball_pos : ∀ s ∈ Metric.ball s₀ (s₀ / 2), 0 < s := fun s hs ↦ by
      have h1 := (hball_sub hs).1; linarith
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs₀))] with s hs
      have h0 : IsSmoothForm 𝓘(ℝ, E) 0 (u s) := (hsm (hball_pos s hs)).of_le (by simp)
      exact (continuous_alternatingFormInner h0 h0).aestronglyMeasurable
    have hF_int : Integrable (F s₀) μ := by
      have h0 : IsSmoothForm 𝓘(ℝ, E) 0 (u s₀) := (hsm hs₀).of_le (by simp)
      exact (continuous_alternatingFormInner h0 h0).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
      have h0 : IsSmoothForm 𝓘(ℝ, E) 0 (u s₀) := (hsm hs₀).of_le (by simp)
      have hlap0 : IsSmoothForm 𝓘(ℝ, E) 0 (roughMidLaplacian hk o (u s₀)) := by
        exact_mod_cast isSmoothForm_roughMidLaplacian hk o (n := (0 : ℕ∞)) (by simpa using hsm hs₀)
      exact (continuous_const.mul (continuous_alternatingFormInner hlap0 h0)).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (s₀ / 2), ‖F' s x‖ ≤ 2 * B ^ 2 :=
      ae_of_all _ fun x s hs ↦ by
        have hIcc := hball_sub hs
        obtain ⟨hu_bd, hlap_bd⟩ := hB s hIcc x
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
                (roughMidLaplacian hk o (u s) x) (u s x)|
            ≤ 2 * (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (u s) x) *
                formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x)) :=
              mul_le_mul_of_nonneg_left (abs_alternatingFormInner_le _ _ _) (by norm_num)
          _ ≤ 2 * (B * B) := mul_le_mul_of_nonneg_left
              (mul_le_mul hlap_bd hu_bd (formNorm_nonneg _ _) hB_nn) (by norm_num)
          _ = 2 * B ^ 2 := by ring
    have hpt : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (s₀ / 2), HasDerivAt (F · x) (F' s x) s :=
      ae_of_all _ fun x s hs ↦ by
        have hd := hasDerivAt_alternatingFormInner (hpde (hball_pos s hs) x)
          (hpde (hball_pos s hs) x)
        have heq : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (-roughMidLaplacian hk o (u s) x) (u s x) +
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (u s x) (-roughMidLaplacian hk o (u s) x) = F' s x := by
          dsimp only [F']
          rw [alternatingFormInner_comm (u s x), ← two_mul, alternatingFormInner_apply,
            map_neg, inner_neg_left, ← alternatingFormInner_apply]
          ring
        simpa only [heq] using hd
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs₀)))
      hF_meas hF_int hF'_meas hbound (integrable_const _) hpt).2
    have hrhs : ∫ x, F' s₀ x ∂μ =
        -2 * ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (roughMidLaplacian hk o (u s₀) x) (u s₀ x) ∂μ :=
      integral_const_mul (-2) _
    simpa only [hrhs] using hmain
  have hanti : AntitoneOn Efun (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0 : ℝ))
      (f' := fun s₀ ↦ -2 * ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (u s₀) x) (u s₀ x) ∂μ) ?_ ?_ ?_
    · intro s hs
      exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      exact (hderiv s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hnn := integral_inner_roughMidLaplacian_self_nonneg hk o (hsm hs)
      linarith
  have hE_nonneg : 0 ≤ Efun t :=
    integral_nonneg fun x ↦ alternatingFormInner_self_nonneg _
  have hE_zero : Efun t = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hE_nonneg
    rw [zero_add]
    let vol : ℝ := μ.real Set.univ
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    let η : ℝ := Real.sqrt (ε / (vol + 1))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := hinit η hη_pos
    let s : ℝ := min (t / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos ht) (half_pos hδ_pos)
    have hs_lt_δ : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hs_le_t : s ≤ t := (min_le_left _ _).trans (by linarith)
    have hE_le : Efun t ≤ Efun s := hanti hs_pos ht hs_le_t
    have hsm_s : IsSmoothForm 𝓘(ℝ, E) 0 (u s) := (hsm hs_pos).of_le (by simp)
    have hint_s : Integrable
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) (u s x)) μ :=
      (continuous_alternatingFormInner hsm_s hsm_s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt_le : ∀ x : M,
        alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) (u s x) ≤ η ^ 2 := fun x ↦ by
      rw [← formNorm_sq (V := TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x)]
      exact pow_le_pow_left₀ (formNorm_nonneg _ _) (hδ s ⟨hs_pos, hs_lt_δ⟩ x).le 2
    have hEs_le : Efun s ≤ vol * η ^ 2 := by
      calc Efun s ≤ ∫ _, η ^ 2 ∂μ := integral_mono hint_s (integrable_const _) hpt_le
        _ = vol * η ^ 2 := by rw [integral_const, smul_eq_mul]
    have hη_sq : η ^ 2 = ε / (vol + 1) := Real.sq_sqrt (div_nonneg hε.le (by linarith))
    calc Efun t ≤ Efun s := hE_le
      _ ≤ vol * η ^ 2 := hEs_le
      _ = vol * (ε / (vol + 1)) := by rw [hη_sq]
      _ ≤ (vol + 1) * (ε / (vol + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
      _ = ε := mul_div_cancel₀ _ (by linarith)
  exact eq_zero_of_integral_alternatingFormInner_self_eq_zero o ((hsm ht).of_le (by simp)) hE_zero

/-! ### 2. Smooth bump-form localization -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- For every `y₀ : M` and `v₀ : TangentSpace 𝓘(ℝ, E) y₀ [⋀^Fin (2 * k)]→L[ℝ] ℝ`, there exists a
smooth `2k`-form `β` on `M` with `β y₀ = v₀`. -/
theorem exists_isSmoothForm_eq_at (C : NormalFrameCover hdim o) (y₀ : M)
    (v₀ : TangentSpace 𝓘(ℝ, E) y₀ [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ∃ β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) ∞ β ∧ β y₀ = v₀ := by
  classical
  obtain ⟨j, hj⟩ := C.exists_mem_support y₀
  let P := C.patch j
  have hy₀ : y₀ ∈ P.frameSet := P.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  let u₀ := P.chartToV y₀
  have hu₀ : u₀ ∈ P.frameCoord := P.chartToV_mem_frameCoord hy₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_frameCoord u₀ hu₀
  let b : ContDiffBump u₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ P.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  let K₀ : Set M := P.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cmp : IsCompact K₀ :=
    (isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      (P.contMDiffOn_chartFromV_frameCoord.continuousOn.mono hcb_sub)
  have hK₀_cl : IsClosed K₀ := hK₀_cmp.isClosed
  let w : ExteriorSpace (4 * k) := formToExt (P.frameBasisAt hy₀) (2 * k) v₀
  have hw_deg : ∀ S : Finset (Fin (4 * k)), S.card ≠ 2 * k → w S = 0 := fun S hS ↦ by
    simp only [w, formToExt_apply_coord]; split_ifs with h
    · exact False.elim (hS h)
    · rfl
  let β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun y ↦
    if hy : y ∈ P.frameSet then b (P.chartToV y) • extToForm (P.frameBasisAt hy) (2 * k) w else 0
  have hβ_zero : ∀ y ∉ K₀, β y = 0 := fun y hy ↦ by
    dsimp only [β]; split_ifs with hyP
    · have hnot : P.chartToV y ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hy ⟨P.chartToV y, hmem, P.chartFromV_chartToV hyP⟩
      have hb0 : b (P.chartToV y) = 0 :=
        b.zero_of_le_dist (not_le.mp (show ¬ dist (P.chartToV y) u₀ ≤ r / 2 from hnot)).le
      rw [hb0, zero_smul]
    · rfl
  refine ⟨β, ?_, ?_⟩
  · refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₁ ↦ ?_
    by_cases hx₁ : x₁ ∈ P.frameSet
    · refine ⟨P, hx₁, ?_⟩
      have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
          (fun y ↦ b (P.chartToV y) • w) P.frameSet :=
        (b.contDiff.smul contDiff_const).contMDiff.comp_contMDiffOn P.contMDiffOn_chartToV
      refine (hmd.contMDiffAt (P.isOpen_frameSet.mem_nhds hx₁)).congr_of_eventuallyEq ?_
      filter_upwards [P.isOpen_frameSet.mem_nhds hx₁] with y hy
      rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) β hy,
        frameOrthonormalBasis_eq_frameBasisAt P hy]
      have hval : β y = b (P.chartToV y) • extToForm (P.frameBasisAt hy) (2 * k) w := by
        dsimp only [β]; simp [hy]
      rw [hval, map_smul, formToExt_extToForm_of_pure_degree (P.frameBasisAt hy) (2 * k) hw_deg]
    · have hx₁_not : x₁ ∉ K₀ := fun ⟨u, hu, hux⟩ ↦
        hx₁ (hux ▸ P.chartFromV_mem_frameSet (hcb_sub hu))
      obtain ⟨q, hq⟩ := C.exists_mem_support x₁
      let Q := C.patch q
      have hx₁Q : x₁ ∈ Q.frameSet := Q.baseSet_subset_frameSet (C.support_subset_baseSet q hq)
      refine ⟨Q, hx₁Q, ?_⟩
      refine contMDiffAt_const (c := (0 : ExteriorSpace (4 * k))).congr_of_eventuallyEq ?_
      filter_upwards [(hK₀_cl.isOpen_compl.inter Q.isOpen_frameSet).mem_nhds
        ⟨hx₁_not, hx₁Q⟩] with y hy
      rw [formToExtFrame_eq_formToExt Q.isLocalFrame Q.orthonormal (2 * k) β hy.2,
        hβ_zero y hy.1, map_zero]
  · dsimp only [β]
    simp only [hy₀, ↓reduceDIte]
    have hb1 : b (P.chartToV y₀) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    rw [hb1, one_smul]
    exact extToForm_formToExt (P.frameBasisAt hy₀) (2 * k) v₀

/-- Smooth bump localization for continuous vector-valued functions on `M`:
if `∫ y, χ y • F y ∂vol = 0` for every nonnegative smooth scalar function `χ : M → ℝ`,
then `F = 0`. -/
theorem eq_zero_of_integral_smul_eq_zero (C : NormalFrameCover hdim o) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : M → W} (hF : Continuous F)
    (hint : ∀ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ → (∀ y, 0 ≤ χ y) →
      ∫ y, χ y • F y ∂riemannianVolume 𝓘(ℝ, E) M = 0) (y₀ : M) :
    F y₀ = 0 := by
  classical
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  by_contra hne
  have hnorm_pos : 0 < ‖F y₀‖ := norm_pos_iff.mpr hne
  have hU_open : IsOpen {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} :=
    isOpen_lt (hF.sub continuous_const).norm continuous_const
  have hy₀_U : y₀ ∈ {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} := by
    change ‖F y₀ - F y₀‖ < ‖F y₀‖ / 2; rw [sub_self, norm_zero]; linarith
  obtain ⟨j, hj⟩ := C.exists_mem_support y₀
  let P := C.patch j
  have hy₀_fr : y₀ ∈ P.frameSet := P.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  let u₀ := P.chartToV y₀
  have hu₀ : u₀ ∈ P.frameCoord := P.chartToV_mem_frameCoord hy₀_fr
  have hpre_open : IsOpen (P.frameCoord ∩ P.chartFromV ⁻¹' {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2}) :=
    P.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage P.isOpen_frameCoord
      hU_open
  have hu₀_pre : u₀ ∈ P.frameCoord ∩ P.chartFromV ⁻¹' {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} :=
    ⟨hu₀, show P.chartFromV u₀ ∈ {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} by
      rwa [P.chartFromV_chartToV hy₀_fr]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open u₀ hu₀_pre
  let b : ContDiffBump u₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ P.frameCoord := fun u hu ↦
    (hr_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
  let K₀ : Set M := P.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cl : IsClosed K₀ :=
    ((isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      (P.contMDiffOn_chartFromV_frameCoord.continuousOn.mono hcb_sub)).isClosed
  let χ : M → ℝ := fun y ↦ if y ∈ P.frameSet then b (P.chartToV y) else 0
  have hχ_nn : ∀ y : M, 0 ≤ χ y := fun y ↦ by
    dsimp only [χ]; split_ifs
    · exact b.nonneg
    · exact le_rfl
  have hχ_zero : ∀ y ∉ K₀, χ y = 0 := fun y hy ↦ by
    dsimp only [χ]; split_ifs with hyP
    · have hnot : P.chartToV y ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hy ⟨P.chartToV y, hmem, P.chartFromV_chartToV hyP⟩
      exact b.zero_of_le_dist (not_le.mp (show ¬ dist (P.chartToV y) u₀ ≤ r / 2 from hnot)).le
    · rfl
  have hχ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ := fun y ↦ by
    by_cases hy : y ∈ P.frameSet
    · have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z ↦ b (P.chartToV z)) P.frameSet :=
        b.contDiff.contMDiff.comp_contMDiffOn P.contMDiffOn_chartToV
      refine (hmd.contMDiffAt (P.isOpen_frameSet.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [P.isOpen_frameSet.mem_nhds hy] with z hz
      dsimp only [χ]; simp [hz]
    · have hy_not : y ∉ K₀ := fun ⟨u, hu, huy⟩ ↦
        hy (huy ▸ P.chartFromV_mem_frameSet (hcb_sub hu))
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK₀_cl.isOpen_compl.mem_nhds hy_not] with z hz
      exact hχ_zero z hz
  have hχ_y₀ : χ y₀ = 1 := by
    dsimp only [χ]; simp only [hy₀_fr, ↓reduceIte]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hχ_int : Integrable χ μ :=
    hχ_sm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_pos : 0 < ∫ y, χ y ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := y₀) hχ_sm.continuous hχ_int hχ_nn
      (by rw [hχ_y₀]; exact one_ne_zero)
  let I : ℝ := ∫ y, χ y ∂μ
  have h1 : Integrable (fun y ↦ χ y • F y₀) μ := hχ_int.smul_const (F y₀)
  have h2 : Integrable (fun y ↦ χ y • F y) μ :=
    (hχ_sm.continuous.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : I • F y₀ = ∫ y, χ y • (F y₀ - F y) ∂μ := by
    have hsm : I • F y₀ = ∫ y, χ y • F y₀ ∂μ := (integral_smul_const χ (F y₀)).symm
    rw [hsm, ← sub_zero (∫ y, χ y • F y₀ ∂μ), ← hint χ hχ_sm hχ_nn, ← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)
  have hpt_le : ∀ y : M, ‖χ y • (F y₀ - F y)‖ ≤ χ y * (‖F y₀‖ / 2) := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hχ_nn y)]
    by_cases hy : y ∈ K₀
    · obtain ⟨u, hu, rfl⟩ := hy
      have huU : ‖F (P.chartFromV u) - F y₀‖ < ‖F y₀‖ / 2 :=
        (hr_sub (Metric.closedBall_subset_ball (by linarith) hu)).2
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left huU.le (hχ_nn _)
    · rw [hχ_zero y hy, zero_mul, zero_mul]
  have hle : I * ‖F y₀‖ ≤ I * (‖F y₀‖ / 2) := by
    calc I * ‖F y₀‖ = ‖I • F y₀‖ := by rw [norm_smul, Real.norm_of_nonneg hI_pos.le]
      _ = ‖∫ y, χ y • (F y₀ - F y) ∂μ‖ := by rw [hdiff_eq]
      _ ≤ ∫ y, ‖χ y • (F y₀ - F y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, χ y * (‖F y₀‖ / 2) ∂μ :=
          integral_mono ((h1.sub h2).congr (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)).norm
            (hχ_int.mul_const _) hpt_le
      _ = I * (‖F y₀‖ / 2) := integral_mul_const _ _
  nlinarith

/-- Kernel localization from integral operators on `C^∞` forms: if `A, B` produce continuous
integrands on smooth forms and define the same integral operator on `C^∞` forms, then `A = B`. -/
theorem eq_of_integral_apply_eq (C : NormalFrameCover hdim o) {x : M}
    {A B : ∀ y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA_cont : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) ∞ β →
      Continuous (fun y ↦ A y (β y)))
    (hB_cont : ∀ β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) ∞ β →
      Continuous (fun y ↦ B y (β y)))
    (heq : ∀ α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) ∞ α →
      ∫ y, A y (α y) ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ y, B y (α y) ∂riemannianVolume 𝓘(ℝ, E) M)
    (y : M) : A y = B y := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  refine ContinuousLinearMap.ext fun v₀ ↦ ?_
  obtain ⟨β, hβ_sm, hβ_val⟩ := exists_isSmoothForm_eq_at C y v₀
  have hzero := eq_zero_of_integral_smul_eq_zero C
    (F := fun z ↦ A z (β z) - B z (β z))
    ((hA_cont β hβ_sm).sub (hB_cont β hβ_sm))
    (fun χ hχ _ ↦ by
      have hα_sm : IsSmoothForm 𝓘(ℝ, E) ∞ (fun z ↦ χ z • β z) := hβ_sm.fun_smul hχ
      have h1 : Integrable (fun z ↦ A z (χ z • β z)) (riemannianVolume 𝓘(ℝ, E) M) := by
        have hc : Continuous (fun z ↦ χ z • A z (β z)) := hχ.continuous.smul (hA_cont β hβ_sm)
        simpa only [map_smul] using hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun z ↦ B z (χ z • β z)) (riemannianVolume 𝓘(ℝ, E) M) := by
        have hc : Continuous (fun z ↦ χ z • B z (β z)) := hχ.continuous.smul (hB_cont β hβ_sm)
        simpa only [map_smul] using hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hEq_fun : (fun z ↦ χ z • (A z (β z) - B z (β z))) =
          fun z ↦ A z (χ z • β z) - B z (χ z • β z) := funext fun z ↦ by
        rw [smul_sub, map_smul, map_smul]
      rw [hEq_fun, integral_sub h1 h2, heq _ hα_sm, sub_self]) y
  rw [hβ_val] at hzero
  exact sub_eq_zero.mp hzero

/-! ### 3. `N`-independence and `C^∞` regularity bootstrap -/

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Difference of two `C^n` middle-degree `2k`-forms is `C^n`. -/
theorem isSmoothForm_sub_mid {n : WithTop ℕ∞}
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) n α) (hβ : IsSmoothForm 𝓘(ℝ, E) n β) :
    IsSmoothForm 𝓘(ℝ, E) n (α - β) := by
  have heq : α - β = α + -β := sub_eq_add_neg α β
  rw [heq]
  exact hα.add hβ.neg

/-- Functional equality `heatOp C t α = heatOpApprox C (2 * k + 3) t α`. -/
theorem heatOp_eq (C : NormalFrameCover hdim o) (t : ℝ)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    heatOp C t α = heatOpApprox C (2 * k + 3) t α :=
  rfl

/-- `heatOpApprox C N t α` is independent of the parametrix order `N ≥ 2 * k + 3`. -/
theorem heatOpApprox_eq_heatOp (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k + 3 ≤ N) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    heatOpApprox C N t α = heatOp C t α := by
  let N₀ : ℕ := 2 * k + 3
  have hN0 : 2 * k ≤ N := by omega
  have hmN : 2 + 4 ≤ 2 * (N - 2 * k) := by omega
  have hN₀0 : 2 * k ≤ N₀ := by omega
  have hm0 : 2 + 4 ≤ 2 * (N₀ - 2 * k) := by omega
  let u : ℝ → RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun s ↦ heatOpApprox C N s α - heatOp C s α
  have hu_sm : ∀ {s : ℝ}, 0 < s → IsSmoothForm 𝓘(ℝ, E) 2 (u s) := fun {s} hs ↦ by
    have h1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOpApprox C N s α) := by
      exact_mod_cast isSmoothForm_heatOpApprox C hN0 hmN hs hα
    have h2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α) := by
      rw [heatOp_eq]; exact_mod_cast isSmoothForm_heatOpApprox C hN₀0 hm0 hs hα
    exact isSmoothForm_sub_mid h1 h2
  have hu_pde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ u τ x) (-roughMidLaplacian hk o (u s) x) s := fun {s} hs x ↦ by
    have h1 := hasDerivAt_heatOpApprox hk C hN hs hα x
    have h2 := hasDerivAt_heatOpApprox hk C (le_refl N₀) hs hα x
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOpApprox C N s α) := by
      exact_mod_cast isSmoothForm_heatOpApprox C hN0 hmN hs hα
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α) := by
      rw [heatOp_eq]; exact_mod_cast isSmoothForm_heatOpApprox C hN₀0 hm0 hs hα
    have hlap : roughMidLaplacian hk o (u s) x =
        roughMidLaplacian hk o (heatOpApprox C N s α) x -
          roughMidLaplacian hk o (heatOp C s α) x := by
      have hsub : u s = heatOpApprox C N s α + (-1 : ℝ) • heatOp C s α := by
        funext z; simp [u, sub_eq_add_neg]
      rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
        roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul]
      abel
    have hd := h1.sub h2
    have hEq_d : -roughMidLaplacian hk o (heatOpApprox C N s α) x -
        -roughMidLaplacian hk o (heatOpApprox C N₀ s α) x = -roughMidLaplacian hk o (u s) x := by
      rw [← heatOp_eq C s α, hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) ≤ B ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (u s) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ :=
      exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C hN ht₁ ht₁₂ hα
    obtain ⟨B₂, hB₂_nn, hB₂⟩ :=
      exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C (le_refl N₀) ht₁ ht₁₂ hα
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOpApprox C N s α) := by
      exact_mod_cast isSmoothForm_heatOpApprox C hN0 hmN hs_pos hα
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α) := by
      rw [heatOp_eq]; exact_mod_cast isSmoothForm_heatOpApprox C hN₀0 hm0 hs_pos hα
    refine ⟨?_, ?_⟩
    · have htr : u s x = heatOpApprox C N s α x + (-heatOp C s α x) := by
        simp [u, sub_eq_add_neg]
      rw [htr]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [formNorm_neg, heatOp_eq]
      exact add_le_add (hB₁ s hs x).1 (hB₂ s hs x).1
    · have hlap : roughMidLaplacian hk o (u s) x =
          roughMidLaplacian hk o (heatOpApprox C N s α) x +
            (-roughMidLaplacian hk o (heatOp C s α) x) := by
        have hsub : u s = heatOpApprox C N s α + (-1 : ℝ) • heatOp C s α := by
          funext z; simp [u, sub_eq_add_neg]
        rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
          roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul]
      rw [hlap]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [formNorm_neg, heatOp_eq]
      exact add_le_add (hB₁ s hs x).2 (hB₂ s hs x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_heatOpApprox C hN0 (by omega) hα (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      exists_approx_id_heatOpApprox C hN₀0 (by omega) hα (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hs1 : s ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hs2 : s ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hsplit : u s x = (heatOpApprox C N s α x - α x) + -(heatOp C s α x - α x) := by
      simp [u]
    rw [hsplit]
    calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((heatOpApprox C N s α x - α x) + -(heatOp C s α x - α x))
        ≤ formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N s α x - α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (-(heatOp C s α x - α x)) :=
          formNorm_add_le (2 * k) _ _
      _ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N s α x - α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N₀ s α x - α x) := by
          rw [formNorm_neg, heatOp_eq]
      _ < ε / 2 + ε / 2 := add_lt_add (hδ₁ s hs1 x) (hδ₂ s hs2 x)
      _ = ε := add_halves ε
  have hzero := eq_zero_of_heat_solution hk hu_sm hu_pde hu_bd hu_init ht
  exact sub_eq_zero.mp hzero

/-- **`N`-independence of the heat kernel**: for all `2 * k + 3 ≤ N`, `t > 0`, and `x, y : M`,
`heatKernelApprox C N t x y = formHeatKernel C t x y`. -/
theorem heatKernelApprox_eq_heatKernel (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k + 3 ≤ N) {t : ℝ} (ht : 0 < t) (x y : M) :
    heatKernelApprox C N t x y = formHeatKernel C t x y := by
  have hN0 : 2 * k ≤ N := by omega
  have hN4 : 4 ≤ 2 * (N - 2 * k) := by omega
  have h04 : 4 ≤ 2 * (2 * k + 3 - 2 * k) := by omega
  refine eq_of_integral_apply_eq C
    (A := fun z ↦ heatKernelApprox C N t x z) (B := fun z ↦ formHeatKernel C t x z)
    (fun β hβ ↦ continuous_heatKernelApprox_apply C hN0 hN4 ht (hβ.of_le (by simp)) x)
    (fun β hβ ↦ continuous_heatKernelApprox_apply C (by omega) h04 ht (hβ.of_le (by simp)) x)
    (fun α hα ↦ ?_) y
  exact congr_fun (heatOpApprox_eq_heatOp hk C hN ht (hα.of_le (by simp))) x

/-- `C^∞` spatial regularity of `kernelInFrame Qx Py (formHeatKernel C t)` on `Qx.frameCoord`. -/
theorem contDiffOn_kernelInFrame_heatKernel (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (Qx Py : NormalFramePatch hdim o) {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ ∞ (fun u ↦ kernelInFrame Qx Py (formHeatKernel C t) u y) Qx.frameCoord := by
  rw [contDiffOn_infty]
  intro m
  let N : ℕ := 2 * k + m + 3
  have hN : 2 * k + 3 ≤ N := by omega
  have hEq : (fun u ↦ kernelInFrame Qx Py (formHeatKernel C t) u y) =
      fun u ↦ kernelInFrame Qx Py (heatKernelApprox C N t) u y := by
    funext u
    by_cases hu : u ∈ Qx.frameCoord
    · rw [kernelInFrame_of_mem Qx Py _ hu hy, kernelInFrame_of_mem Qx Py _ hu hy]
      simp_rw [← heatKernelApprox_eq_heatKernel hk C hN ht]
    · simp [kernelInFrame_of_not_mem, hu]
  rw [hEq]
  exact contDiffOn_kernelInFrame_heatKernelApprox_x C (by omega) (by omega) ht Qx Py hy

/-- `C^∞` smoothness in `x` of `x ↦ formHeatKernel C t x y v_y` for every `t > 0`, `y`, `v_y`. -/
theorem isSmoothForm_heatKernel_x (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ formHeatKernel C t x y v_y) := by
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  refine ⟨Qx, hx₀, ?_⟩
  let w := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  have hcd : ContDiffOn ℝ ∞
      (fun u ↦ kernelInFrame Qx Py (formHeatKernel C t) u y w) Qx.frameCoord :=
    (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w).contDiff.comp_contDiffOn
      (contDiffOn_kernelInFrame_heatKernel hk C ht Qx Py hy)
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
      (fun x ↦ kernelInFrame Qx Py (formHeatKernel C t) (Qx.chartToV x) y w) Qx.frameSet :=
    hcd.contMDiffOn.comp Qx.contMDiffOn_chartToV fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  have h1 := formToExtFrame_kernel_apply_eq Qx Py (formHeatKernel C t)
    (Qx.chartToV_mem_frameCoord hx)
    hy v_y
  rwa [Qx.chartFromV_chartToV hx] at h1

/-- **`C^∞` regularity for arbitrary `L¹` patch-supported kernel integrals** against
`formHeatKernel C t` (`t > 0`): directly proves `C^∞` regularity of `L²` eigenforms of the heat
operator. -/
theorem contDiffOn_integral_kernelInFrame_heatKernel_infty (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches)
    {t : ℝ} (ht : 0 < t) {g : M → ExteriorSpace (4 * k)}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    ContDiffOn ℝ ∞
      (fun u ↦ ∫ y, kernelInFrame Qx (C.patch r) (formHeatKernel C t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M)
      Qx.frameCoord := by
  rw [contDiffOn_infty]
  intro m
  let N : ℕ := 2 * k + m + 3
  have hN : 2 * k + 3 ≤ N := by omega
  have hEq : (fun u ↦ ∫ y, kernelInFrame Qx (C.patch r) (formHeatKernel C t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M) =
      fun u ↦ ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M := by
    funext u
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases h : u ∈ Qx.frameCoord ∧ y ∈ (C.patch r).frameSet
    · rw [kernelInFrame_of_mem Qx _ _ h.1 h.2, kernelInFrame_of_mem Qx _ _ h.1 h.2]
      simp_rw [← heatKernelApprox_eq_heatKernel hk C hN ht]
    · rw [not_and_or] at h
      rcases h with hu | hy
      · simp [kernelInFrame_of_not_mem, hu]
      · simp [kernelInFrame_of_not_mem, hy]
  rw [hEq]
  exact (contDiffOn_integral_kernelInFrame_heatKernelApprox C (by omega) (by omega) Qx r ht
    hg_int hg_supp).1

/-- `heatOp C t α` is `C^∞` smooth on `M` for any `C^0` `2k`-form `α` and `t > 0`. -/
theorem isSmoothForm_heatOp (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (heatOp C t α) := by
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  rw [contMDiffAt_infty]
  intro m
  let N : ℕ := 2 * k + m + 3
  have hN : 2 * k + 3 ≤ N := by omega
  have hop : heatOp C t α = heatOpApprox C N t α := (heatOpApprox_eq_heatOp hk C hN ht hα).symm
  rw [hop]
  have hsm := isSmoothForm_heatOpApprox C (by omega : 2 * k ≤ N)
    (by omega : m + 4 ≤ 2 * (N - 2 * k)) ht hα
  exact (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Qx (by simp) hsm).contMDiffAt
    (Qx.isOpen_frameSet.mem_nhds hx₀)

/-! ### 4. Joint continuity helper and semigroup property -/

/-- Uniform Lipschitz-in-time estimate for `heatOp C` on a compact `[t₁, t₂] ⊂ (0, ∞)`. -/
theorem exists_lipschitz_heatOp_on_Icc (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t α x - heatOp C s α x) ≤
        B * |t - s| := by
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C (le_refl (2 * k + 3)) ht₁ ht₁₂ hα
  refine ⟨B, hB_nn, fun s hs t ht x ↦ ?_⟩
  rw [heatOp_eq, heatOp_eq]
  exact formNorm_sub_le_of_hasDerivAt ht₁₂
    (fun τ hτ ↦ hasDerivAt_heatOpApprox hk C (le_refl (2 * k + 3)) (ht₁.trans_le hτ.1) hα x)
    (fun τ hτ ↦ by rw [formNorm_neg]; exact (hB τ hτ x).2) hs ht

/-- **Operator semigroup property**: `heatOp C (t + s) α = heatOp C t (heatOp C s α)`. -/
theorem heatOp_add_time (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    heatOp C (t + s) α = heatOp C t (heatOp C s α) := by
  let N₀ : ℕ := 2 * k + 3
  have hβ : IsSmoothForm 𝓘(ℝ, E) 0 (heatOp C s α) :=
    (isSmoothForm_heatOp hk C hs hα).of_le (by simp)
  let u : ℝ → RoughForm 𝓘(ℝ, E) M ℝ (2 * k) :=
    fun τ ↦ heatOp C (τ + s) α - heatOp C τ (heatOp C s α)
  have hu_sm : ∀ {τ : ℝ}, 0 < τ → IsSmoothForm 𝓘(ℝ, E) 2 (u τ) := fun {τ} hτ ↦
    isSmoothForm_sub_mid ((isSmoothForm_heatOp hk C (add_pos hτ hs) hα).of_le (by simp))
      ((isSmoothForm_heatOp hk C hτ hβ).of_le (by simp))
  have hu_pde : ∀ {τ : ℝ}, 0 < τ → ∀ x : M,
      HasDerivAt (fun r ↦ u r x) (-roughMidLaplacian hk o (u τ) x) τ := fun {τ} hτ x ↦ by
    have hshift : HasDerivAt (fun r ↦ r + s) 1 τ := (hasDerivAt_id τ).add_const s
    have h1 := (hasDerivAt_heatOpApprox hk C (le_refl N₀) (add_pos hτ hs) hα x).scomp τ hshift
    rw [one_smul] at h1
    have h2 := hasDerivAt_heatOpApprox hk C (le_refl N₀) hτ hβ x
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C (τ + s) α) :=
      (isSmoothForm_heatOp hk C (add_pos hτ hs) hα).of_le (by simp)
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C τ (heatOp C s α)) :=
      (isSmoothForm_heatOp hk C hτ hβ).of_le (by simp)
    have hlap : roughMidLaplacian hk o (u τ) x =
        roughMidLaplacian hk o (heatOp C (τ + s) α) x -
          roughMidLaplacian hk o (heatOp C τ (heatOp C s α)) x := by
      have hsub : u τ = heatOp C (τ + s) α + (-1 : ℝ) • heatOp C τ (heatOp C s α) := by
        funext z; simp [u, sub_eq_add_neg]
      rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
        roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul]
      abel
    have hd := h1.sub h2
    have hEq_d : -roughMidLaplacian hk o (heatOpApprox C N₀ (τ + s) α) x -
        -roughMidLaplacian hk o (heatOpApprox C N₀ τ (heatOp C s α)) x =
        -roughMidLaplacian hk o (u τ) x := by
      rw [← heatOp_eq C (τ + s) α, ← heatOp_eq C τ (heatOp C s α), hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Icc t₁ t₂, ∀ x : M,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u τ x) ≤ B ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (u τ) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) (add_pos ht₁ hs) (by linarith : t₁ + s ≤ t₂ + s) hα
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) ht₁ ht₁₂ hβ
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun τ hτ x ↦ ?_⟩
    have hτ_pos : 0 < τ := ht₁.trans_le hτ.1
    have hτs : τ + s ∈ Set.Icc (t₁ + s) (t₂ + s) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C (τ + s) α) :=
      (isSmoothForm_heatOp hk C (add_pos hτ_pos hs) hα).of_le (by simp)
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C τ (heatOp C s α)) :=
      (isSmoothForm_heatOp hk C hτ_pos hβ).of_le (by simp)
    refine ⟨?_, ?_⟩
    · have htr : u τ x = heatOp C (τ + s) α x + (-heatOp C τ (heatOp C s α) x) := by
        simp [u, sub_eq_add_neg]
      rw [htr]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [formNorm_neg, heatOp_eq, heatOp_eq]
      exact add_le_add (hB₁ (τ + s) hτs x).1 (hB₂ τ hτ x).1
    · have hlap : roughMidLaplacian hk o (u τ) x =
          roughMidLaplacian hk o (heatOp C (τ + s) α) x +
            (-roughMidLaplacian hk o (heatOp C τ (heatOp C s α)) x) := by
        have hsub : u τ = heatOp C (τ + s) α + (-1 : ℝ) • heatOp C τ (heatOp C s α) := by
          funext z; simp [u, sub_eq_add_neg]
        rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
          roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul]
      rw [hlap]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [formNorm_neg, heatOp_eq, heatOp_eq]
      exact add_le_add (hB₁ (τ + s) hτs x).2 (hB₂ τ hτ x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u τ x) < ε := fun ε hε ↦ by
    obtain ⟨B, hB_nn, hB⟩ := exists_lipschitz_heatOp_on_Icc hk C hs (by linarith : s ≤ s + 1) hα
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_approx_id_heatOpApprox C (N := N₀)
      (by omega) (by omega) hβ (half_pos hε)
    let δ₁ : ℝ := min 1 ((ε / 2) / (B + 1))
    have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos (half_pos hε) (by linarith))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun τ hτ x ↦ ?_⟩
    have hτ_le1 : τ ≤ 1 := hτ.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hτ_lt : τ < (ε / 2) / (B + 1) :=
      hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h1 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C (τ + s) α x - heatOp C s α x) < ε / 2 := by
      have hlip := hB s ⟨le_rfl, by linarith⟩ (τ + s) ⟨by linarith [hτ.1], by linarith⟩ x
      have habs : |(τ + s) - s| = τ := by rw [add_sub_cancel_right, abs_of_pos hτ.1]
      rw [habs] at hlip
      calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C (τ + s) α x - heatOp C s α x)
          ≤ B * τ := hlip
        _ ≤ (B + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.1.le
        _ < (B + 1) * ((ε / 2) / (B + 1)) := mul_lt_mul_of_pos_left hτ_lt (by linarith)
        _ = ε / 2 := mul_div_cancel₀ _ (by linarith)
    have h2 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C τ (heatOp C s α) x - heatOp C s α x) < ε / 2 :=
      hδ₂ τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩ x
    have hsplit : u τ x = (heatOp C (τ + s) α x - heatOp C s α x) +
        -(heatOp C τ (heatOp C s α) x - heatOp C s α x) := by simp [u]
    rw [hsplit]
    calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((heatOp C (τ + s) α x - heatOp C s α x) +
              -(heatOp C τ (heatOp C s α) x - heatOp C s α x))
        ≤ formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C (τ + s) α x - heatOp C s α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (-(heatOp C τ (heatOp C s α) x - heatOp C s α x)) :=
          formNorm_add_le (2 * k) _ _
      _ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C (τ + s) α x - heatOp C s α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C τ (heatOp C s α) x - heatOp C s α x) := by rw [formNorm_neg]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact sub_eq_zero.mp (eq_zero_of_heat_solution hk hu_sm hu_pde hu_bd hu_init ht)

/-- Joint continuity of `(z, y) ↦ formHeatKernel C t x z (formHeatKernel C s z y (α y))` on
`M × M`. -/
private theorem continuous_heatKernel_comp_apply (C : NormalFrameCover hdim o)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : M)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    Continuous (fun p : M × M ↦ formHeatKernel C t x p.1 (formHeatKernel C s p.1 p.2 (α p.2))) := by
  let N₀ : ℕ := 2 * k + 3
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, y₀⟩
  obtain ⟨iz, hiz⟩ := C.exists_mem_support z₀
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y₀
  let Pz := C.patch iz
  let Py := C.patch iy
  have hz₀ : z₀ ∈ Pz.frameSet := Pz.baseSet_subset_frameSet (C.support_subset_baseSet iz hiz)
  have hy₀ : y₀ ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  have hjt1 := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < t + 1 by linarith) Qx Pz
  have hjt2 := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < s + 1 by linarith) Pz Py
  have hK1 : ContinuousAt
      (fun z ↦ kernelInFrame Qx Pz (formHeatKernel C t) (Qx.chartToV x) z) z₀ := by
    have hk_eq : formHeatKernel C t = heatKernelApprox C N₀ t := rfl
    have hc : ContinuousOn
        (fun z ↦ kernelInFrame Qx Pz (heatKernelApprox C N₀ t) (Qx.chartToV x)
          (Pz.chartFromV (Pz.chartToV z)))
        Pz.frameSet := by
      refine hjt1.comp (continuousOn_const.prodMk (continuousOn_const.prodMk
        Pz.contMDiffOn_chartToV.continuousOn)) ?_
      intro z hz
      exact ⟨⟨ht, by linarith⟩, Qx.chartToV_mem_frameCoord hx, Pz.chartToV_mem_frameCoord hz⟩
    rw [hk_eq]
    exact (hc.congr fun z hz ↦ by rw [Pz.chartFromV_chartToV hz]).continuousAt
      (Pz.isOpen_frameSet.mem_nhds hz₀)
  have hK2 : ContinuousAt
      (fun p : M × M ↦ kernelInFrame Pz Py (formHeatKernel C s) (Pz.chartToV p.1) p.2) (z₀,
        y₀) := by
    have hk_eq : formHeatKernel C s = heatKernelApprox C N₀ s := rfl
    have hc : ContinuousOn
        (fun p : M × M ↦ kernelInFrame Pz Py (heatKernelApprox C N₀ s) (Pz.chartToV p.1)
          (Py.chartFromV (Py.chartToV p.2)))
        (Pz.frameSet ×ˢ Py.frameSet) := by
      refine hjt2.comp (continuousOn_const.prodMk
        ((Pz.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
            (fun (p : M × M) (h : p ∈ Pz.frameSet ×ˢ Py.frameSet) ↦ h.1)).prodMk
          (Py.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
            (fun (p : M × M) (h : p ∈ Pz.frameSet ×ˢ Py.frameSet) ↦ h.2)))) ?_
      intro p hp
      exact ⟨⟨hs, by linarith⟩, Pz.chartToV_mem_frameCoord hp.1, Py.chartToV_mem_frameCoord hp.2⟩
    rw [hk_eq]
    exact (hc.congr fun p hp ↦ by rw [Py.chartFromV_chartToV hp.2]).continuousAt
      ((Pz.isOpen_frameSet.prod Py.isOpen_frameSet).mem_nhds ⟨hz₀, hy₀⟩)
  have hα_c : ContinuousAt (fun y ↦ formToExtFrame Py.frame (2 * k) α y) y₀ :=
    (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Py (by simp)
      hα).continuousOn.continuousAt (Py.isOpen_frameSet.mem_nhds hy₀)
  let back := (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  have hmid : ContinuousAt
      (fun p : M × M ↦ back (kernelInFrame Qx Pz (formHeatKernel C t) (Qx.chartToV x) p.1
        (kernelInFrame Pz Py (formHeatKernel C s) (Pz.chartToV p.1) p.2
          (formToExtFrame Py.frame (2 * k) α p.2)))) (z₀, y₀) :=
    back.continuous.continuousAt.comp
      (isBoundedBilinearMap_apply.continuous.continuousAt.comp
        ((hK1.comp continuous_fst.continuousAt).prodMk
          (isBoundedBilinearMap_apply.continuous.continuousAt.comp
            (hK2.prodMk (hα_c.comp continuous_snd.continuousAt)))))
  refine hmid.congr ?_
  filter_upwards [(Pz.isOpen_frameSet.prod Py.isOpen_frameSet).mem_nhds ⟨hz₀, hy₀⟩] with p hp
  dsimp only [back]
  rw [formToExtFrame_eq_formToExt Py.isLocalFrame Py.orthonormal (2 * k) α hp.2,
    frameOrthonormalBasis_eq_frameBasisAt Py hp.2]
  have h2 := formToExtFrame_kernel_apply_eq Pz Py (formHeatKernel C s)
    (Pz.chartToV_mem_frameCoord hp.1) hp.2 (α p.2)
  rw [Pz.chartFromV_chartToV hp.1] at h2
  rw [← h2, formToExtFrame_eq_formToExt Pz.isLocalFrame Pz.orthonormal (2 * k) _ hp.1,
    frameOrthonormalBasis_eq_frameBasisAt Pz hp.1]
  have h1 := formToExtFrame_kernel_apply_eq Qx Pz (formHeatKernel C t)
    (Qx.chartToV_mem_frameCoord hx) hp.1 (formHeatKernel C s p.1 p.2 (α p.2))
  rw [Qx.chartFromV_chartToV hx] at h1
  rw [← h1, formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx]
  exact extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _

/-- Integrability of `z ↦ (formHeatKernel C t x z).comp (formHeatKernel C s z y)`. -/
theorem integrable_heatKernel_comp (C : NormalFrameCover hdim o)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    Integrable (fun z ↦ (formHeatKernel C t x z).comp (formHeatKernel C s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  have hcont : Continuous (fun z ↦ (formHeatKernel C t x z).comp (formHeatKernel C s z y)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨iz, hiz⟩ := C.exists_mem_support z₀
    let Pz := C.patch iz
    have hz₀ : z₀ ∈ Pz.frameSet := Pz.baseSet_subset_frameSet (C.support_subset_baseSet iz hiz)
    have hjt1 := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := 2 * k + 3)
      (by omega) (by omega) (show 0 < t + 1 by linarith) Qx Pz
    have hjt2 := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := 2 * k + 3)
      (by omega) (by omega) (show 0 < s + 1 by linarith) Pz Py
    have hK1 : ContinuousAt
        (fun z ↦ kernelInFrame Qx Pz (formHeatKernel C t) (Qx.chartToV x) z) z₀ := by
      have hk_eq : formHeatKernel C t = heatKernelApprox C (2 * k + 3) t := rfl
      have hc : ContinuousOn
          (fun z ↦ kernelInFrame Qx Pz (heatKernelApprox C (2 * k + 3) t) (Qx.chartToV x)
            (Pz.chartFromV (Pz.chartToV z)))
          Pz.frameSet := by
        refine hjt1.comp (continuousOn_const.prodMk (continuousOn_const.prodMk
          Pz.contMDiffOn_chartToV.continuousOn)) ?_
        intro z hz
        exact ⟨⟨ht, by linarith⟩, Qx.chartToV_mem_frameCoord hx, Pz.chartToV_mem_frameCoord hz⟩
      rw [hk_eq]
      exact (hc.congr fun z hz ↦ by rw [Pz.chartFromV_chartToV hz]).continuousAt
        (Pz.isOpen_frameSet.mem_nhds hz₀)
    have hK2 : ContinuousAt
        (fun z ↦ kernelInFrame Pz Py (formHeatKernel C s) (Pz.chartToV z) y) z₀ := by
      have hk_eq : formHeatKernel C s = heatKernelApprox C (2 * k + 3) s := rfl
      have hc : ContinuousOn
          (fun z ↦ kernelInFrame Pz Py (heatKernelApprox C (2 * k + 3) s) (Pz.chartToV z)
            (Py.chartFromV (Py.chartToV y)))
          Pz.frameSet := by
        refine hjt2.comp (continuousOn_const.prodMk (Pz.contMDiffOn_chartToV.continuousOn.prodMk
          continuousOn_const)) ?_
        intro z hz
        exact ⟨⟨hs, by linarith⟩, Pz.chartToV_mem_frameCoord hz, Py.chartToV_mem_frameCoord hy⟩
      rw [hk_eq]
      exact (hc.congr fun z _ ↦ by rw [Py.chartFromV_chartToV hy]).continuousAt
        (Pz.isOpen_frameSet.mem_nhds hz₀)
    let conj : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
        FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
      (ContinuousLinearMap.compL ℝ _ _ _
        (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap).comp
        (ContinuousLinearMap.compL ℝ _ _ _ |>.flip
          (formToExt (Py.frameBasisAt hy) (2 * k)).toContinuousLinearMap)
    have hcomp_c : ContinuousAt
        (fun z ↦ conj ((kernelInFrame Qx Pz (formHeatKernel C t) (Qx.chartToV x) z).comp
          (kernelInFrame Pz Py (formHeatKernel C s) (Pz.chartToV z) y))) z₀ :=
      conj.continuous.continuousAt.comp
        ((ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
          (ExteriorSpace (4 * k))).isBoundedBilinearMap.continuous.continuousAt.comp
            (hK1.prodMk hK2))
    refine hcomp_c.congr ?_
    filter_upwards [Pz.isOpen_frameSet.mem_nhds hz₀] with z hz
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change extToForm (Qx.frameBasisAt hx) (2 * k)
        (kernelInFrame Qx Pz (formHeatKernel C t) (Qx.chartToV x) z
          (kernelInFrame Pz Py (formHeatKernel C s) (Pz.chartToV z) y
            (formToExt (Py.frameBasisAt hy) (2 * k) v))) =
      formHeatKernel C t x z (formHeatKernel C s z y v)
    have h2 := formToExtFrame_kernel_apply_eq Pz Py (formHeatKernel C s)
      (Pz.chartToV_mem_frameCoord hz) hy v
    rw [Pz.chartFromV_chartToV hz] at h2
    rw [← h2, formToExtFrame_eq_formToExt Pz.isLocalFrame Pz.orthonormal (2 * k) _ hz,
      frameOrthonormalBasis_eq_frameBasisAt Pz hz]
    have h1 := formToExtFrame_kernel_apply_eq Qx Pz (formHeatKernel C t)
      (Qx.chartToV_mem_frameCoord hx) hz (formHeatKernel C s z y v)
    rw [Qx.chartFromV_chartToV hx] at h1
    rw [← h1, formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
      frameOrthonormalBasis_eq_frameBasisAt Qx hx]
    exact extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Kernel semigroup property (Chapman–Kolmogorov)**:
`spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x y = formHeatKernel C (t + s) x y`. -/
theorem spatialKernelComp_heatKernel (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x y =
      formHeatKernel C (t + s) x y := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  refine eq_of_integral_apply_eq C
    (A := fun z ↦ spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x z)
    (B := fun z ↦ formHeatKernel C (t + s) x z) ?_ ?_ ?_ y
  · intro β hβ
    have hcont_joint := continuous_heatKernel_comp_apply C ht hs x (hβ.of_le (by simp))
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_joint.continuousOn
    have hEq : (fun z ↦ spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x z (β z)) =
        fun z ↦ ∫ w, formHeatKernel C t x w (formHeatKernel C s w z (β z)) ∂μ :=
      funext fun z ↦ spatialKernelComp_apply (integrable_heatKernel_comp C ht hs x z) (β z)
    rw [hEq]
    refine continuous_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
    · intro z
      exact (hcont_joint.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro z
      exact ae_of_all _ fun w ↦ (hB (w, z) (Set.mem_univ _)).trans (le_max_left _ _)
    · exact ae_of_all _ fun w ↦ hcont_joint.comp (continuous_const.prodMk continuous_id)
  · intro β hβ
    exact continuous_heatKernelApprox_apply C (N := 2 * k + 3) (by omega) (by omega)
      (add_pos ht hs) (hβ.of_le (by simp)) x
  · intro α hα
    have hα0 : IsSmoothForm 𝓘(ℝ, E) 0 α := hα.of_le (by simp)
    have hop := congr_fun (heatOp_add_time hk C ht hs hα0) x
    have hcont_joint := continuous_heatKernel_comp_apply C ht hs x hα0
    have hint_prod : Integrable
        (fun p : M × M ↦ formHeatKernel C t x p.1 (formHeatKernel C s p.1 p.2 (α p.2))) (μ.prod μ)
          :=
      hcont_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinner : ∀ z : M, formHeatKernel C t x z (heatOp C s α z) =
        ∫ w, formHeatKernel C t x z (formHeatKernel C s z w (α w)) ∂μ := fun z ↦
      ((heatKernelApprox C (2 * k + 3) t x z).integral_comp_comm
        (integrable_heatKernelApprox_apply C (N := 2 * k + 3) (by omega) (by omega) hs hα0 z)).symm
    have hlhs : ∫ w, spatialKernelComp (formHeatKernel C t) (formHeatKernel C s) x w (α w) ∂μ =
        ∫ w, ∫ z, formHeatKernel C t x z (formHeatKernel C s z w (α w)) ∂μ ∂μ :=
      integral_congr_ae (ae_of_all _ fun w ↦
        spatialKernelComp_apply (integrable_heatKernel_comp C ht hs x w) (α w))
    rw [hlhs, ← integral_integral_swap hint_prod]
    calc ∫ z, ∫ w, formHeatKernel C t x z (formHeatKernel C s z w (α w)) ∂μ ∂μ
        = ∫ z, formHeatKernel C t x z (heatOp C s α z) ∂μ :=
          integral_congr_ae (ae_of_all _ fun z ↦ (hinner z).symm)
      _ = ∫ w, formHeatKernel C (t + s) x w (α w) ∂μ := hop.symm

end HeatKernelProperties

end TauCeti
