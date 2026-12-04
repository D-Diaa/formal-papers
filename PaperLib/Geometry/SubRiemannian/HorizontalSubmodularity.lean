module

public import PaperLib.Geometry.SubRiemannian.HorizontalPerimeter

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.RCLike.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Topology.Instances.ENNReal

/-!
# Left-Invariant Mollification and Submodularity of Horizontal Perimeter in `ℍ¹`

Left-invariant Heisenberg group convolution `heisenbergConv` and submodularity of horizontal
total variation and horizontal perimeter on `ℝ × ℝ × ℝ`:

1. **Left-invariant Heisenberg convolution**:
   `Heisenberg.heisenbergConv ρ f p = ∫ q, ρ(q) * f(q⁻¹ · p) dq = ∫ q, ρ(p · q⁻¹) * f(q) dq`.
2. **Smoothness and variation contraction**:
   - `heisenbergConv_mem_Icc`: normalized nonnegative kernels preserve `[0, 1]` bounds.
   - `contDiff_heisenbergConv`: `C¹_c` kernels mollify locally integrable functions to `C¹`
     functions.
   - `horizVar_heisenbergConv_le`: `Var_ℍ(ρ * f; Ω') ≤ ‖ρ‖₁ * Var_ℍ(f; Ω)` whenever
     `(tsupport ρ)⁻¹ · Ω' ⊆ Ω` (and globally on `univ`).
   - `tendsto_setLIntegral_heisenbergConv_sub`: `L¹_loc` convergence of normalized Heisenberg
     mollifications as supports shrink to `{0}`.
3. **Submodularity of horizontal variation and perimeter**:
   - `horizVar_mul_add_horizVar_add_sub_mul_le`:
     `Var_ℍ(u v; Ω) + Var_ℍ(u + v - u v; Ω) ≤ Var_ℍ(u; Ω) + Var_ℍ(v; Ω)` for `[0, 1]`-valued
     locally integrable functions on an open set `Ω`.
   - `horizPerim_inter_add_union_le`:
     `P_ℍ(E ∩ F; Ω) + P_ℍ(E ∪ F; Ω) ≤ P_ℍ(E; Ω) + P_ℍ(F; Ω)` for null-measurable sets `E, F`
     and open `Ω`.
   - `horizPerim_union_le`, `horizPerim_inter_le`, `horizPerim_sdiff_le`.

## Main declarations

- `Heisenberg.heisenbergConv`, `Heisenberg.heisenbergConv_eq_integral_right`,
  `Heisenberg.heisenbergConv_mem_Icc`, `Heisenberg.contDiff_heisenbergConv`,
  `Heisenberg.horizVar_heisenbergConv_le`, `Heisenberg.tendsto_setLIntegral_heisenbergConv_sub`.
- `Heisenberg.horizVar_mul_add_horizVar_add_sub_mul_le`,
  `Heisenberg.horizPerim_inter_add_union_le`, `Heisenberg.horizPerim_union_le`,
  `Heisenberg.horizPerim_inter_le`, `Heisenberg.horizPerim_sdiff_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal symmDiff

noncomputable section

namespace Heisenberg

/-! ### 1. Left-Invariant Heisenberg Group Convolution -/

section Mollification

/-- Left-invariant Heisenberg group convolution:
`(ρ * f)(p) = ∫ q, ρ(q) * f(q⁻¹ · p) dq = ∫ q, ρ(p · q⁻¹) * f(q) dq`.
Since left-invariant horizontal vector fields `X, Y` commute with left translations `q⁻¹ · (·)`,
this convolution preserves `[0, 1]` bounds, is `C¹` when `ρ ∈ C¹_c`, converges in `L¹_loc`,
and does not increase horizontal total variation. -/
def heisenbergConv (ρ f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∫ q, ρ q * f (symmMul (symmInv q) p) ∂volume

lemma heisenbergConv_def (ρ f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    heisenbergConv ρ f p = ∫ q, ρ q * f (symmMul (symmInv q) p) ∂volume := rfl

private lemma contDiff_symmRightMul {n : ℕ∞} (p : ℝ × ℝ × ℝ) :
    ContDiff ℝ n (symmRightMul p) := by
  have h : symmRightMul p = fun q : ℝ × ℝ × ℝ ↦
      (q.1 + p.1, q.2.1 + p.2.1, q.2.2 + p.2.2 + (q.1 * p.2.1 - p.1 * q.2.1) / 2) :=
    funext fun q ↦ by rw [symmRightMul_def, symmMul_def]
  rw [h]; fun_prop

private def heisenbergConvEquiv (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun q := symmMul p (symmInv q)
  invFun q := symmMul (symmInv q) p
  left_inv q := by
    change symmMul (symmInv (symmMul p (symmInv q))) p = q
    rw [symmInv_symmMul, symmInv_symmInv, symmMul_assoc, symmInv_mul_self, symmMul_zero]
  right_inv q := by
    change symmMul p (symmInv (symmMul (symmInv q) p)) = q
    rw [symmInv_symmMul, symmInv_symmInv, ← symmMul_assoc, symmMul_inv_self, zero_symmMul]
  continuous_toFun := by
    have : (fun q ↦ symmMul p (symmInv q)) = (symmLeftMul p) ∘ symmInv := funext fun _ ↦ rfl
    rw [this]
    exact ((contDiff_symmLeftMul (n := 1) p).continuous).comp
      (by have : symmInv = Neg.neg := funext symmInv_eq_neg; rw [this]; exact continuous_neg)
  continuous_invFun := by
    have : (fun q ↦ symmMul (symmInv q) p) = (symmRightMul p) ∘ symmInv := funext fun _ ↦ rfl
    rw [this]
    exact ((contDiff_symmRightMul (n := 1) p).continuous).comp
      (by have : symmInv = Neg.neg := funext symmInv_eq_neg; rw [this]; exact continuous_neg)

private def symmLeftMulHomeomorph' (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := symmLeftMul p
  invFun := symmLeftMul (symmInv p)
  left_inv q := symmLeftMul_inv_cancel p q
  right_inv q := symmLeftMul_cancel_inv p q
  continuous_toFun := (contDiff_symmLeftMul (n := 1) p).continuous
  continuous_invFun := (contDiff_symmLeftMul (n := 1) (symmInv p)).continuous

/-- Change-of-variables form `(ρ * f)(p) = ∫ q, ρ(p · q⁻¹) * f(q) dq`. -/
lemma heisenbergConv_eq_integral_right (ρ f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    heisenbergConv ρ f p = ∫ q, ρ (symmMul p (symmInv q)) * f q ∂volume := by
  rw [heisenbergConv_def]
  let e := (heisenbergConvEquiv p).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_symmLeftMul p).comp measurePreserving_symmInv
  have heq : (fun q ↦ ρ (symmMul p (symmInv q)) * f q) =
      fun q ↦ (fun r ↦ ρ r * f (symmMul (symmInv r) p)) (e q) := by
    ext q
    change ρ (symmMul p (symmInv q)) * f q =
      ρ ((heisenbergConvEquiv p) q) * f ((heisenbergConvEquiv p).symm ((heisenbergConvEquiv p) q))
    rw [(heisenbergConvEquiv p).symm_apply_apply]
    rfl
  rw [heq]
  exact (hmp.integral_comp' (fun r ↦ ρ r * f (symmMul (symmInv r) p))).symm

/-- Heisenberg convolution preserves `[0, 1]` pointwise bounds. -/
lemma heisenbergConv_mem_Icc {ρ f : ℝ × ℝ × ℝ → ℝ}
    (hρnn : ∀ q, 0 ≤ ρ q) (hρint : Integrable ρ volume) (hρone : ∫ q, ρ q ∂volume = 1)
    (hf01 : ∀ q, f q ∈ Icc (0 : ℝ) 1) (hf_meas : AEStronglyMeasurable f volume)
    (p : ℝ × ℝ × ℝ) :
    heisenbergConv ρ f p ∈ Icc (0 : ℝ) 1 := by
  have hmp : MeasurePreserving (fun q ↦ symmMul (symmInv q) p) volume volume :=
    (measurePreserving_symmRightMul p).comp measurePreserving_symmInv
  have hf_comp_meas : AEStronglyMeasurable (fun q ↦ f (symmMul (symmInv q) p)) volume :=
    hf_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hint : Integrable (fun q ↦ ρ q * f (symmMul (symmInv q) p)) volume := by
    have hmul : Integrable (fun q ↦ f (symmMul (symmInv q) p) * ρ q) volume :=
      hρint.bdd_mul hf_comp_meas (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
    simpa only [mul_comm] using hmul
  refine ⟨integral_nonneg fun q ↦ mul_nonneg (hρnn q) (hf01 _).1, ?_⟩
  calc ∫ q, ρ q * f (symmMul (symmInv q) p) ∂volume
      ≤ ∫ q, ρ q ∂volume := by
        refine integral_mono hint hρint fun q ↦ ?_
        exact mul_le_of_le_one_right (hρnn q) (hf01 _).2
    _ = 1 := hρone

private lemma contDiff_symmConvArg :
    ContDiff ℝ 1 (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 (symmInv qp.2)) := by
  have h : (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 (symmInv qp.2)) =
      fun qp ↦ (qp.1.1 - qp.2.1, qp.1.2.1 - qp.2.2.1,
        qp.1.2.2 - qp.2.2.2 + (qp.1.1 * (-qp.2.2.1) - (-qp.2.1) * qp.1.2.1) / 2) := by
    ext qp <;> simp [symmMul_def, symmInv_def, sub_eq_add_neg]
  rw [h]; fun_prop

private lemma continuous_fderiv_symmConv {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    Continuous (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun x ↦ ρ (symmMul x (symmInv qp.2))) qp.1) := by
  let g : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun qp ↦ ρ (symmMul qp.1 (symmInv qp.2))
  have hg : ContDiff ℝ 1 g := hρ.comp contDiff_symmConvArg
  have hcomp : (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun x ↦ ρ (symmMul x (symmInv qp.2))) qp.1) =
      fun qp ↦ (fderiv ℝ g qp).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) := by
    funext qp
    have hd : HasFDerivAt g (fderiv ℝ g qp) qp := (hg.differentiable one_ne_zero qp).hasFDerivAt
    have hinl : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (x, qp.2))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) qp.1 :=
      (hasFDerivAt_id qp.1).prodMk (hasFDerivAt_const qp.2 qp.1)
    exact (hd.comp qp.1 hinl).fderiv
  rw [hcomp]
  exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ℝ).flip
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))).continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private lemma exists_bound_fderiv_symmConv {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {s K : Set (ℝ × ℝ × ℝ)} (hs : IsCompact s) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ s, ∀ q ∈ K,
      ‖fderiv ℝ (fun x ↦ ρ (symmMul x (symmInv q))) p‖ ≤ B := by
  have hcont := continuous_fderiv_symmConv hρ
  obtain ⟨B, hB⟩ := (hs.prod hK).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun p hp q hq ↦ (hB (p, q) ⟨hp, hq⟩).trans (le_max_left _ _)⟩

/-- If `ρ` is `C¹` with compact support and `f` is locally integrable, then
`heisenbergConv ρ f` is `C¹` everywhere. -/
lemma contDiff_heisenbergConv {ρ f : ℝ × ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ 1 (heisenbergConv ρ f) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨s, hs_comp, hs_nhds⟩ := exists_compact_mem_nhds p₀
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  let u : Set (ℝ × ℝ × ℝ) := Metric.ball p₀ r
  have hu : IsOpen u := Metric.isOpen_ball
  let K : Set (ℝ × ℝ × ℝ) :=
    (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv pq.2) pq.1) '' (s ×ˢ tsupport ρ)
  have hcont_inv_mul : Continuous
      (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv pq.2) pq.1) := by
    change Continuous (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      (-pq.2.1 + pq.1.1, -pq.2.2.1 + pq.1.2.1,
       -pq.2.2.2 + pq.1.2.2 + ((-pq.2.1) * pq.1.2.1 - pq.1.1 * (-pq.2.2.1)) / 2))
    fun_prop
  have hK : IsCompact K := (hs_comp.prod hρc.isCompact).image hcont_inv_mul
  have hfK : IntegrableOn f K volume := hf.integrableOn_isCompact hK
  let F : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun p q ↦ ρ (symmMul p (symmInv q)) * K.indicator f q
  have hF_eq : ∀ p ∈ u, heisenbergConv ρ f p = ∫ q, F p q ∂volume := by
    intro p hp
    rw [heisenbergConv_eq_integral_right]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    by_cases hmem : symmMul p (symmInv q) ∈ tsupport ρ
    · have hqK : q ∈ K := ⟨(p, symmMul p (symmInv q)), ⟨hrsub hp, hmem⟩, by
        dsimp
        rw [symmInv_symmMul, symmInv_symmInv, symmMul_assoc, symmInv_mul_self, symmMul_zero]⟩
      change ρ (symmMul p (symmInv q)) * f q = ρ (symmMul p (symmInv q)) * K.indicator f q
      rw [indicator_of_mem hqK]
    · have h0 : ρ (symmMul p (symmInv q)) = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [F, h0]
  let F' : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    fun p q ↦ (K.indicator f q) • fderiv ℝ (fun x ↦ ρ (symmMul x (symmInv q))) p
  have hρ_comp_cd : ContDiff ℝ 1
      (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ ρ (symmMul qp.1 (symmInv qp.2))) :=
    hρ.comp contDiff_symmConvArg
  have hρ_comp_cont_fderiv := continuous_fderiv_symmConv hρ
  obtain ⟨B, -, hB⟩ := exists_bound_fderiv_symmConv hρ hs_comp hK
  have hf_int_K : Integrable (K.indicator f) volume := hfK.integrable_indicator hK.measurableSet
  have hF'_bound : ∀ p ∈ u, ∀ q, ‖F' p q‖ ≤ B * |K.indicator f q| := fun p hp q ↦ by
    dsimp [F']
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    by_cases hqK : q ∈ K
    · rw [indicator_of_mem hqK]
      exact mul_le_mul_of_nonneg_right (hB p (hrsub hp) q hqK) (abs_nonneg _)
    · simp [indicator_of_notMem hqK]
  have hF_deriv_on : ∀ x ∈ u, HasFDerivAt (fun p ↦ ∫ q, F p q ∂volume)
      (∫ q, F' x q ∂volume) x := by
    intro x hx
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (bound := fun q ↦ B * |K.indicator f q|) (hu.mem_nhds hx) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards with p
      have hρ_meas : Continuous (fun q ↦ ρ (symmMul p (symmInv q))) :=
        hρ.continuous.comp
          (contDiff_symmConvArg.continuous.comp (continuous_const.prodMk continuous_id))
      exact (hρ_meas.aestronglyMeasurable.mul hf_int_K.aestronglyMeasurable)
    · have hρ_cont : Continuous (fun q ↦ ρ (symmMul x (symmInv q))) :=
        hρ.continuous.comp
          (contDiff_symmConvArg.continuous.comp (continuous_const.prodMk continuous_id))
      obtain ⟨M, hM⟩ := hρc.exists_bound_of_continuous hρ.continuous
      have hmul := hf_int_K.bdd_mul hρ_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ hM _)
      simpa only [F, mul_comm] using hmul
    · have hcont_x : Continuous (fun q ↦ fderiv ℝ (fun y ↦ ρ (symmMul y (symmInv q))) x) :=
        hρ_comp_cont_fderiv.comp (continuous_const.prodMk continuous_id)
      exact hf_int_K.aestronglyMeasurable.smul hcont_x.aestronglyMeasurable
    · filter_upwards with q p hp
      exact hF'_bound p hp q
    · exact hf_int_K.abs.const_mul B
    · filter_upwards with q p _
      have hd_x : HasFDerivAt (fun y ↦ ρ (symmMul y (symmInv q)))
          (fderiv ℝ (fun y ↦ ρ (symmMul y (symmInv q))) p) p := by
        have hcd : ContDiff ℝ 1 (fun y ↦ ρ (symmMul y (symmInv q))) :=
          hρ_comp_cd.comp (contDiff_id.prodMk contDiff_const)
        exact (hcd.differentiable one_ne_zero p).hasFDerivAt
      simpa only [F, F', smul_eq_mul, mul_comm (K.indicator f q)] using
        hd_x.mul_const (K.indicator f q)
  have hF_cont_deriv : ContinuousOn (fun x ↦ ∫ q, F' x q ∂volume) u := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (F := fun (x : u) q ↦ F' x.1 q)
      (bound := fun q ↦ B * |K.indicator f q|) ?_ ?_ (hf_int_K.abs.const_mul B) ?_
    · intro x
      have hcont_x : Continuous (fun q ↦ fderiv ℝ (fun y ↦ ρ (symmMul y (symmInv q))) x.1) :=
        hρ_comp_cont_fderiv.comp (continuous_const.prodMk continuous_id)
      exact hf_int_K.aestronglyMeasurable.smul hcont_x.aestronglyMeasurable
    · intro x
      filter_upwards with q
      exact hF'_bound x.1 x.2 q
    · filter_upwards with q
      exact (continuous_const (y := K.indicator f q)).smul
        (hρ_comp_cont_fderiv.comp (continuous_subtype_val.prodMk continuous_const))
  have hF_cd : ContDiffOn ℝ 1 (fun p ↦ ∫ q, F p q ∂volume) u := by
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (0 : ℕ∞))
      (𝕜 := ℝ) hu.uniqueDiffOn).mpr ?_
    refine ⟨by simp, fun x ↦ ∫ q, F' x q ∂volume, contDiffOn_zero.mpr hF_cont_deriv,
      fun x hx ↦ (hF_deriv_on x hx).hasFDerivWithinAt⟩
  have hp₀_u : p₀ ∈ u := Metric.mem_ball_self hrpos
  have hev : heisenbergConv ρ f =ᶠ[𝓝 p₀] (fun p ↦ ∫ q, F p q ∂volume) :=
    Filter.eventually_of_mem (hu.mem_nhds hp₀_u) hF_eq
  exact (hF_cd.contDiffAt (hu.mem_nhds hp₀_u)).congr_of_eventuallyEq hev

private lemma continuous_symmInvMul_prod :
    Continuous (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv qp.1) qp.2) := by
  change Continuous (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (-qp.1.1 + qp.2.1, -qp.1.2.1 + qp.2.2.1,
     -qp.1.2.2 + qp.2.2.2 + ((-qp.1.1) * qp.2.2.1 - qp.2.1 * (-qp.1.2.1)) / 2))
  fun_prop

private lemma continuous_symmMul_prod :
    Continuous (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 qp.2) := by
  change Continuous (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
    (qp.1.1 + qp.2.1, qp.1.2.1 + qp.2.2.1,
     qp.1.2.2 + qp.2.2.2 + (qp.1.1 * qp.2.2.1 - qp.2.1 * qp.1.2.1) / 2))
  fun_prop

private def symmInvMulShear :
    ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ≃ₜ ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) where
  toFun qp := (qp.1, symmMul (symmInv qp.1) qp.2)
  invFun qr := (qr.1, symmMul qr.1 qr.2)
  left_inv qp := by ext <;> simp [← symmMul_assoc]
  right_inv qr := by ext <;> simp [← symmMul_assoc]
  continuous_toFun := continuous_fst.prodMk continuous_symmInvMul_prod
  continuous_invFun := continuous_fst.prodMk continuous_symmMul_prod

private lemma measurePreserving_symmInvMulShear :
    MeasurePreserving symmInvMulShear (volume.prod volume) (volume.prod volume) := by
  refine ⟨symmInvMulShear.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply symmInvMulShear.continuous.measurable hs,
    Measure.prod_apply (symmInvMulShear.continuous.measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun q ↦ ?_
  have hpre : Prod.mk q ⁻¹' (symmInvMulShear ⁻¹' s) =
      symmLeftMul (symmInv q) ⁻¹' (Prod.mk q ⁻¹' s) := by ext p; rfl
  rw [hpre]
  exact (measurePreserving_symmLeftMul (symmInv q)).measure_preimage
    (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet

/-- Horizontal total variation of Heisenberg convolution on `Ω'` is bounded by
`‖ρ‖₁ * Var_ℍ(f; Ω)` whenever `(tsupport ρ)⁻¹ · Ω' ⊆ Ω`. -/
theorem horizVar_heisenbergConv_le {ρ f : ℝ × ℝ × ℝ → ℝ} {Ω Ω' : Set (ℝ × ℝ × ℝ)}
    (hρ : Integrable ρ volume) (hρc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume)
    (hΩ : ∀ q ∈ tsupport ρ, ∀ p ∈ Ω', symmMul (symmInv q) p ∈ Ω) :
    horizVar (heisenbergConv ρ f) Ω' ≤
      (∫⁻ q, ENNReal.ofReal |ρ q| ∂volume) * horizVar f Ω := by
  refine horizVar_le_iff.mpr fun φ hφ ↦ ?_
  let K : Set (ℝ × ℝ × ℝ) :=
    (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv qp.1) qp.2) ''
      (tsupport ρ ×ˢ tsupport φ)
  have hK : IsCompact K := (hρc.isCompact.prod hφ.2.1).image continuous_symmInvMul_prod
  have hfK : Integrable (K.indicator f) volume :=
    (hf.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ p, |horizDiv φ p| ≤ C := by
    obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.continuous_horizDiv.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
    by_cases hp : p ∈ tsupport φ
    · exact (Real.norm_eq_abs _ ▸ hC p hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (tsupport_horizDiv_subset hm), abs_zero]
      exact le_max_right _ _
  let G : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun qp ↦
    ρ qp.1 * (K.indicator f (symmMul (symmInv qp.1) qp.2) * horizDiv φ qp.2)
  have hG_eq : ∀ q p, G (q, p) = ρ q * (f (symmMul (symmInv q) p) * horizDiv φ p) := fun q p ↦ by
    by_cases hq : q ∈ tsupport ρ
    · by_cases hp : p ∈ tsupport φ
      · have hmem : symmMul (symmInv q) p ∈ K := ⟨(q, p), ⟨hq, hp⟩, rfl⟩
        simp [G, indicator_of_mem hmem]
      · simp [G, image_eq_zero_of_notMem_tsupport fun hm ↦ hp (tsupport_horizDiv_subset hm)]
    · simp [G, image_eq_zero_of_notMem_tsupport hq]
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have h2 : AEStronglyMeasurable
        (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ K.indicator f (symmInvMulShear qp).2)
        (volume.prod volume) :=
      (hfK.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
        measurePreserving_symmInvMulShear.quasiMeasurePreserving
    exact hρ.aestronglyMeasurable.comp_fst.mul
      (h2.mul (hφ.continuous_horizDiv.comp continuous_snd).aestronglyMeasurable)
  have hG_int : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff hG_meas).mpr ⟨?_, ?_⟩
    · filter_upwards with q
      have hcomp : Integrable (fun p ↦ K.indicator f (symmMul (symmInv q) p)) volume :=
        ((measurePreserving_symmLeftMul (symmInv q)).integrable_comp_emb
          (symmLeftMulHomeomorph' (symmInv q)).measurableEmbedding).mpr hfK
      have hmul : Integrable (fun p ↦ horizDiv φ p * K.indicator f (symmMul (symmInv q) p))
          volume :=
        hcomp.bdd_mul hφ.continuous_horizDiv.aestronglyMeasurable
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC p)
      exact show Integrable (fun p ↦ G (q, p)) volume from
        (by simpa only [mul_comm] using hmul :
          Integrable (fun p ↦ K.indicator f (symmMul (symmInv q) p) * horizDiv φ p)
            volume).const_mul (ρ q)
    · refine (hρ.abs.mul_const (C * ∫ r, |K.indicator f r| ∂volume)).mono'
        hG_meas.norm.integral_prod_right' ?_
      filter_upwards with q
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcomp : Integrable (fun p ↦ K.indicator f (symmMul (symmInv q) p)) volume :=
        ((measurePreserving_symmLeftMul (symmInv q)).integrable_comp_emb
          (symmLeftMulHomeomorph' (symmInv q)).measurableEmbedding).mpr hfK
      have hmul_abs : Integrable
          (fun p ↦ |K.indicator f (symmMul (symmInv q) p)| * |horizDiv φ p|) volume := by
        simpa only [mul_comm] using
          hcomp.abs.bdd_mul hφ.continuous_horizDiv.abs.aestronglyMeasurable
            (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hC p)
      have hstep := integral_mono hmul_abs (hcomp.abs.mul_const C) fun p ↦
        mul_le_mul_of_nonneg_left (hC p) (abs_nonneg _)
      calc ∫ p, |ρ q * (K.indicator f (symmMul (symmInv q) p) * horizDiv φ p)| ∂volume
          = |ρ q| * ∫ p, |K.indicator f (symmMul (symmInv q) p)| * |horizDiv φ p| ∂volume := by
            simp_rw [abs_mul, integral_const_mul]
        _ ≤ |ρ q| * ∫ p, |K.indicator f (symmMul (symmInv q) p)| * C ∂volume :=
            mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
        _ = |ρ q| * (C * ∫ r, |K.indicator f r| ∂volume) := by
            rw [integral_mul_const, mul_comm (∫ p, _ ∂volume) C]
            have heq := (measurePreserving_symmLeftMul (symmInv q)).integral_comp'
              (f := (symmLeftMulHomeomorph' (symmInv q)).toMeasurableEquiv)
              (fun r ↦ |K.indicator f r|)
            change _ = |ρ q| * (C * ∫ r, |K.indicator f r| ∂volume)
            rw [← heq]; rfl
  have hlhs : ∫ p, heisenbergConv ρ f p * horizDiv φ p ∂volume =
      ∫ q, ρ q * ∫ p, f (symmMul (symmInv q) p) * horizDiv φ p ∂volume ∂volume := by
    have h1 : ∀ p, heisenbergConv ρ f p * horizDiv φ p = ∫ q, G (q, p) ∂volume := fun p ↦ by
      rw [heisenbergConv_def, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; rw [mul_assoc, ← hG_eq q p])
    simp_rw [h1]
    rw [integral_integral_swap (show Integrable (Function.uncurry fun p q ↦ G (q, p))
      (volume.prod volume) from hG_int.swap)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ hG_eq q p)
  rw [hlhs]
  have hinner_le : ∀ q ∈ tsupport ρ,
      ENNReal.ofReal |∫ p, f (symmMul (symmInv q) p) * horizDiv φ p ∂volume| ≤ horizVar f Ω := by
    intro q hq
    have hsub : symmLeftMul (symmInv q) '' Ω' ⊆ Ω := by
      rintro _ ⟨p, hp, rfl⟩; exact hΩ q hq p hp
    have hvar_le : horizVar (f ∘ symmLeftMul (symmInv q)) Ω' ≤ horizVar f Ω := by
      rw [horizVar_comp_symmLeftMul (symmInv q) f Ω']
      exact horizVar_le_iff.mpr fun ψ hψ ↦ ofReal_integral_le_horizVar (hψ.mono hsub)
    exact (ofReal_abs_integral_le_horizVar (f := f ∘ symmLeftMul (symmInv q)) hφ).trans hvar_le
  have houter_int : Integrable
      (fun q ↦ ρ q * ∫ p, f (symmMul (symmInv q) p) * horizDiv φ p ∂volume) volume :=
    hG_int.integral_prod_left.congr (ae_of_all _ fun q ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p ↦ hG_eq q p))
  refine (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans abs_integral_le_integral_abs)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal houter_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  calc ∫⁻ q, ENNReal.ofReal |ρ q * ∫ p, f (symmMul (symmInv q) p) * horizDiv φ p ∂volume| ∂volume
      ≤ ∫⁻ q, ENNReal.ofReal |ρ q| * horizVar f Ω ∂volume := by
        refine lintegral_mono fun q ↦ ?_
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        by_cases hq : q ∈ tsupport ρ
        · exact mul_le_mul_right (hinner_le q hq) _
        · simp [image_eq_zero_of_notMem_tsupport hq]
    _ = (∫⁻ q, ENNReal.ofReal |ρ q| ∂volume) * horizVar f Ω :=
        lintegral_mul_const'' _ (hρ.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal)

/-- Global version of `horizVar_heisenbergConv_le` on `univ` for normalized kernels. -/
theorem horizVar_heisenbergConv_univ_le {ρ f : ℝ × ℝ × ℝ → ℝ}
    (hρnn : ∀ q, 0 ≤ ρ q) (hρint : Integrable ρ volume) (hρone : ∫ q, ρ q ∂volume = 1)
    (hρc : HasCompactSupport ρ) (hf : LocallyIntegrable f volume) :
    horizVar (heisenbergConv ρ f) univ ≤ horizVar f univ := by
  have h := horizVar_heisenbergConv_le (Ω := univ) (Ω' := univ) hρint hρc hf (fun _ _ _ _ ↦ trivial)
  have hnorm : ∫⁻ q, ENNReal.ofReal |ρ q| ∂volume = 1 := by
    have habs : (fun q ↦ ENNReal.ofReal |ρ q|) = fun q ↦ ENNReal.ofReal (ρ q) := by
      ext q; rw [abs_of_nonneg (hρnn q)]
    rw [habs, ← ofReal_integral_eq_lintegral_ofReal hρint (ae_of_all _ hρnn), hρone,
      ENNReal.ofReal_one]
  simpa [hnorm] using h

/-- Local `L¹` convergence of left-invariant Heisenberg mollifications: if `ρ n` is continuous,
nonnegative, compactly supported in `ball 0 (r n)` with `∫ ρ n = 1` and `r n → 0`, and `f` is
locally integrable, then `heisenbergConv (ρ n) f → f` in `L¹(K)` for every compact `K`. -/
theorem tendsto_setLIntegral_heisenbergConv_sub
    {ρ : ℕ → ℝ × ℝ × ℝ → ℝ} {r : ℕ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hρcont : ∀ n, Continuous (ρ n))
    (hρnn : ∀ n q, 0 ≤ ρ n q) (hρint : ∀ n, Integrable (ρ n) volume)
    (hρone : ∀ n, ∫ q, ρ n q ∂volume = 1) (hρc : ∀ n, HasCompactSupport (ρ n))
    (hρsupp : ∀ n, tsupport (ρ n) ⊆ Metric.ball 0 (r n))
    (hr : Tendsto r atTop (𝓝 0)) (hf : LocallyIntegrable f volume)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |heisenbergConv (ρ n) f p - f p| ∂volume)
      atTop (𝓝 0) := by
  let L : Set (ℝ × ℝ × ℝ) :=
    (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv qp.1) qp.2) ''
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 ×ˢ K)
  have hL : IsCompact L :=
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).prod hK).image continuous_symmInvMul_prod
  have hfL : Integrable (L.indicator f) volume :=
    (hf.integrableOn_isCompact hL).integrable_indicator hL.measurableSet
  have hKL : K ⊆ L := fun p hp ↦ ⟨((0 : ℝ × ℝ × ℝ), p),
    ⟨Metric.mem_closedBall_self zero_le_one, hp⟩, by simp⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hηpos, hηlt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (3 * η) ≤ ε := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hε with ⟨δ, -, hδ0, hδlt⟩
    have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ0
    exact ⟨δ / 3, by positivity, by rw [show 3 * (δ / 3) = δ by ring]; exact hδlt.le⟩
  obtain ⟨g, hgc, hg_le, hg_cont, -⟩ :=
    hfL.exists_hasCompactSupport_integral_sub_le (ε := η) hηpos
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hgc
  have hfg_int : Integrable (fun p ↦ L.indicator f p - g p) volume := hfL.sub hg_int
  have hfg_l1 : ∫ p, |L.indicator f p - g p| ∂volume ≤ η := by
    simpa only [Real.norm_eq_abs] using hg_le
  have hg_uc : UniformContinuousOn
      (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ g (symmMul (symmInv qp.1) qp.2))
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 ×ˢ K) :=
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).prod hK).uniformContinuousOn_of_continuous
      (hg_cont.comp continuous_symmInvMul_prod).continuousOn
  have hKvol_fin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  let cK : ℝ := (volume K).toReal + 1
  have hcK_pos : 0 < cK := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (η / cK) (by positivity)
  have hsmall : ∀ᶠ n in atTop, r n < min δ 1 :=
    hr.eventually (gt_mem_nhds (lt_min hδpos one_pos))
  filter_upwards [hsmall] with n hn
  have hr_lt_δ : r n < δ := lt_of_lt_of_le hn (min_le_left _ _)
  have hr_lt_one : r n < 1 := lt_of_lt_of_le hn (min_le_right _ _)
  obtain ⟨Mρ, hMρ⟩ := (hρc n).exists_bound_of_continuous (hρcont n)
  have hK_eq_ind : ∀ p ∈ K, ∀ q ∈ tsupport (ρ n),
      f (symmMul (symmInv q) p) = L.indicator f (symmMul (symmInv q) p) := by
    intro p hp q hq
    have hq1 : q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_lt_one.le (hρsupp n hq))
    exact (indicator_of_mem (⟨(q, p), ⟨hq1, hp⟩, rfl⟩ : symmMul (symmInv q) p ∈ L) f).symm
  have hpointwise : ∀ p ∈ K,
      ENNReal.ofReal |heisenbergConv (ρ n) f p - f p| ≤
        (∫⁻ q, ENNReal.ofReal (ρ n q * |L.indicator f (symmMul (symmInv q) p) -
            g (symmMul (symmInv q) p)|) ∂volume) +
        ENNReal.ofReal (η / cK) + ENNReal.ofReal |L.indicator f p - g p| := by
    intro p hp
    have hmp_p : MeasurePreserving (heisenbergConvEquiv p).symm volume volume :=
      (measurePreserving_symmRightMul p).comp measurePreserving_symmInv
    have hcomp_fL : Integrable (fun q ↦ L.indicator f (symmMul (symmInv q) p)) volume :=
      (hmp_p.integrable_comp_emb (heisenbergConvEquiv p).symm.measurableEmbedding).mpr hfL
    have hcomp_g : Integrable (fun q ↦ g (symmMul (symmInv q) p)) volume :=
      (hmp_p.integrable_comp_emb (heisenbergConvEquiv p).symm.measurableEmbedding).mpr hg_int
    have hint1 : Integrable (fun q ↦ ρ n q * L.indicator f (symmMul (symmInv q) p)) volume :=
      hcomp_fL.bdd_mul (hρcont n).aestronglyMeasurable (ae_of_all _ fun q ↦ hMρ q)
    have hint2 : Integrable (fun q ↦ ρ n q * L.indicator f p) volume :=
      (hρint n).mul_const (L.indicator f p)
    have hdiff_int : Integrable
        (fun q ↦ ρ n q * (L.indicator f (symmMul (symmInv q) p) - L.indicator f p)) volume :=
      (hint1.sub hint2).congr (ae_of_all _ fun q ↦ by dsimp; ring)
    have hconv_sub : heisenbergConv (ρ n) f p - f p =
        ∫ q, ρ n q * (L.indicator f (symmMul (symmInv q) p) - L.indicator f p) ∂volume := by
      have hsub1 : heisenbergConv (ρ n) f p =
          ∫ q, ρ n q * L.indicator f (symmMul (symmInv q) p) ∂volume := by
        rw [heisenbergConv_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        by_cases hq : q ∈ tsupport (ρ n)
        · rw [hK_eq_ind p hp q hq]
        · rw [image_eq_zero_of_notMem_tsupport hq, zero_mul, zero_mul]
      have hfp : f p = ∫ q, ρ n q * L.indicator f p ∂volume := by
        rw [integral_mul_const, hρone n, one_mul, indicator_of_mem (hKL hp)]
      rw [hsub1, hfp, ← integral_sub hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun q ↦ by dsimp; ring)
    have habs_int : Integrable
        (fun q ↦ ρ n q * |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|)
        volume :=
      ((hcomp_fL.sub hcomp_g).abs).bdd_mul (hρcont n).aestronglyMeasurable
        (ae_of_all _ fun q ↦ hMρ q)
    have hreal_le : |heisenbergConv (ρ n) f p - f p| ≤
        (∫ q, ρ n q * |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| ∂volume) +
        η / cK + |L.indicator f p - g p| := by
      rw [hconv_sub]
      have hrhs_int1 : Integrable (fun q ↦
          ρ n q * |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| +
          ρ n q * (η / cK)) volume :=
        habs_int.add ((hρint n).mul_const (η / cK))
      have hrhs_int : Integrable (fun q ↦
          (ρ n q * |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| +
            ρ n q * (η / cK)) + ρ n q * |L.indicator f p - g p|) volume :=
        hrhs_int1.add ((hρint n).mul_const |L.indicator f p - g p|)
      have hmono :
          |∫ q, ρ n q * (L.indicator f (symmMul (symmInv q) p) - L.indicator f p) ∂volume| ≤
          ∫ q, ((ρ n q * |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| +
            ρ n q * (η / cK)) + ρ n q * |L.indicator f p - g p|) ∂volume := by
        refine abs_integral_le_integral_abs.trans (integral_mono hdiff_int.abs hrhs_int ?_)
        intro q
        dsimp only
        by_cases hq : q ∈ tsupport (ρ n)
        · have hq1 : q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_lt_one.le (hρsupp n hq))
          have hqδ : dist q 0 < δ := (Metric.mem_ball.mp (hρsupp n hq)).trans hr_lt_δ
          have hdist : dist (q, p) ((0 : ℝ × ℝ × ℝ), p) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hqδ
          have hg_diff : |g (symmMul (symmInv q) p) - g p| ≤ η / cK := by
            have h1 := hδ (q, p) ⟨hq1, hp⟩ (0, p)
              ⟨Metric.mem_closedBall_self zero_le_one, hp⟩ hdist
            simp only [symmInv_zero, zero_symmMul, Real.dist_eq] at h1
            exact h1.le
          have htri : |L.indicator f (symmMul (symmInv q) p) - L.indicator f p| ≤
              |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| +
              η / cK + |L.indicator f p - g p| := by
            have h1 : L.indicator f (symmMul (symmInv q) p) - L.indicator f p =
                (L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)) +
                (g (symmMul (symmInv q) p) - g p) + (g p - L.indicator f p) := by ring
            rw [h1]
            have h2 := abs_add_le
              ((L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)) +
                (g (symmMul (symmInv q) p) - g p)) (g p - L.indicator f p)
            have h3 := abs_add_le
              (L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p))
              (g (symmMul (symmInv q) p) - g p)
            rw [abs_sub_comm (g p)] at h2
            linarith
          rw [abs_mul, abs_of_nonneg (hρnn n q)]
          have := mul_le_mul_of_nonneg_left htri (hρnn n q)
          linarith
        · have h0 : ρ n q = 0 := image_eq_zero_of_notMem_tsupport hq
          simp [h0]
      refine hmono.trans_eq ?_
      rw [integral_add hrhs_int1 ((hρint n).mul_const |L.indicator f p - g p|),
        integral_add habs_int ((hρint n).mul_const (η / cK)),
        integral_mul_const, integral_mul_const, hρone n, one_mul, one_mul]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    rw [ENNReal.ofReal_add (add_nonneg (integral_nonneg fun q ↦
          mul_nonneg (hρnn n q) (abs_nonneg _)) (by positivity)) (abs_nonneg _),
      ENNReal.ofReal_add (integral_nonneg fun q ↦ mul_nonneg (hρnn n q) (abs_nonneg _))
        (by positivity),
      ofReal_integral_eq_lintegral_ofReal habs_int
        (ae_of_all _ fun q ↦ mul_nonneg (hρnn n q) (abs_nonneg _))]
  have hterm1 : ∫⁻ p in K, (∫⁻ q, ENNReal.ofReal (ρ n q *
      |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) ∂volume) ∂volume ≤
      ENNReal.ofReal η := by
    let F₀ := hfL.aestronglyMeasurable.mk (L.indicator f)
    have hF₀_sm : StronglyMeasurable F₀ := hfL.aestronglyMeasurable.stronglyMeasurable_mk
    have hF₀_ae : L.indicator f =ᵐ[volume] F₀ := hfL.aestronglyMeasurable.ae_eq_mk
    let H' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun qp ↦
      ENNReal.ofReal (ρ n qp.1) *
        ENNReal.ofReal |F₀ (symmMul (symmInv qp.1) qp.2) - g (symmMul (symmInv qp.1) qp.2)|
    have hH'_meas : Measurable (Function.uncurry fun p q ↦ H' (q, p)) := by
      have hmul_meas : Measurable (fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          symmMul (symmInv pq.2) pq.1) :=
        (continuous_symmInvMul_prod.comp continuous_swap).measurable
      exact ((hρcont n).comp continuous_snd).measurable.ennreal_ofReal.mul
        ((continuous_abs.measurable.comp
          ((hF₀_sm.measurable.comp hmul_meas).sub
            (hg_cont.measurable.comp hmul_meas))).ennreal_ofReal)
    have hinner_eq_p : ∀ p, (∫⁻ q, ENNReal.ofReal (ρ n q *
        |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) ∂volume) =
        ∫⁻ q, H' (q, p) ∂volume := fun p ↦ by
      have hmp : MeasurePreserving (heisenbergConvEquiv p).symm volume volume :=
        (measurePreserving_symmRightMul p).comp measurePreserving_symmInv
      refine lintegral_congr_ae ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae hF₀_ae] with q hq
      change L.indicator f (symmMul (symmInv q) p) = F₀ (symmMul (symmInv q) p) at hq
      dsimp only [H']
      rw [ENNReal.ofReal_mul (hρnn n q), hq]
    calc ∫⁻ p in K, (∫⁻ q, ENNReal.ofReal (ρ n q *
            |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) ∂volume) ∂volume
        ≤ ∫⁻ p, (∫⁻ q, H' (q, p) ∂volume) ∂volume := by
          refine (setLIntegral_le_lintegral K _).trans (le_of_eq (lintegral_congr hinner_eq_p))
      _ = ∫⁻ q, (∫⁻ p, H' (q, p) ∂volume) ∂volume := lintegral_lintegral_swap hH'_meas.aemeasurable
      _ = (∫⁻ q, ENNReal.ofReal (ρ n q) ∂volume) *
            ∫⁻ r, ENNReal.ofReal |L.indicator f r - g r| ∂volume := by
          have hinner : ∀ q, ∫⁻ p, H' (q, p) ∂volume =
              ENNReal.ofReal (ρ n q) * ∫⁻ r, ENNReal.ofReal |L.indicator f r - g r| ∂volume := by
            intro q
            have hmq : Measurable (fun p ↦ ENNReal.ofReal
                |F₀ (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) :=
              (continuous_abs.measurable.comp
                (hF₀_sm.measurable.sub hg_cont.measurable)).ennreal_ofReal.comp
                  (symmLeftMulHomeomorph' (symmInv q)).continuous.measurable
            dsimp only [H']
            rw [lintegral_const_mul _ hmq]
            congr 1
            calc ∫⁻ p,
                ENNReal.ofReal |F₀ (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)| ∂volume
                = ∫⁻ r, ENNReal.ofReal |F₀ r - g r| ∂volume :=
                  (measurePreserving_symmLeftMul (symmInv q)).lintegral_comp_emb
                    (symmLeftMulHomeomorph' (symmInv q)).measurableEmbedding
                    (fun r ↦ ENNReal.ofReal |F₀ r - g r|)
              _ = ∫⁻ r, ENNReal.ofReal |L.indicator f r - g r| ∂volume :=
                  lintegral_congr_ae (hF₀_ae.mono fun r hr ↦ by dsimp; rw [hr])
          simp_rw [hinner]
          exact lintegral_mul_const'' _ (hρcont n).measurable.ennreal_ofReal.aemeasurable
      _ ≤ 1 * ENNReal.ofReal η := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hρint n) (ae_of_all _ (hρnn n)),
            hρone n, ENNReal.ofReal_one,
            ← ofReal_integral_eq_lintegral_ofReal hfg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
          gcongr
      _ = ENNReal.ofReal η := one_mul _
  have hterm2 : ∫⁻ _ in K, ENNReal.ofReal (η / cK) ∂volume ≤ ENNReal.ofReal η := by
    rw [setLIntegral_const, ← ENNReal.ofReal_toReal hKvol_fin, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hcK_pos]
    nlinarith [show (volume K).toReal ≤ cK by dsimp [cK]; linarith]
  have hterm3 : ∫⁻ p in K, ENNReal.ofReal |L.indicator f p - g p| ∂volume ≤ ENNReal.ofReal η := by
    calc ∫⁻ p in K, ENNReal.ofReal |L.indicator f p - g p| ∂volume
        ≤ ∫⁻ p, ENNReal.ofReal |L.indicator f p - g p| ∂volume := setLIntegral_le_lintegral K _
      _ = ENNReal.ofReal (∫ p, |L.indicator f p - g p| ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal hfg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hfg_l1
  have hmeas_t2 : Measurable (fun _ : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (η / cK)) := measurable_const
  have hmeas_t3 : AEMeasurable (fun p ↦ ENNReal.ofReal |L.indicator f p - g p|)
      (volume.restrict K) :=
    hfg_int.aestronglyMeasurable.restrict.norm.aemeasurable.ennreal_ofReal
  calc ∫⁻ p in K, ENNReal.ofReal |heisenbergConv (ρ n) f p - f p| ∂volume
      ≤ ∫⁻ p in K, ((∫⁻ q, ENNReal.ofReal (ρ n q *
            |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) ∂volume) +
          ENNReal.ofReal (η / cK) + ENNReal.ofReal |L.indicator f p - g p|) ∂volume :=
        setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ hpointwise)
    _ ≤ (∫⁻ p in K, (∫⁻ q, ENNReal.ofReal (ρ n q *
            |L.indicator f (symmMul (symmInv q) p) - g (symmMul (symmInv q) p)|) ∂volume) ∂volume) +
          (∫⁻ _ in K, ENNReal.ofReal (η / cK) ∂volume) +
          (∫⁻ p in K, ENNReal.ofReal |L.indicator f p - g p| ∂volume) := by
        rw [lintegral_add_right' _ hmeas_t3, lintegral_add_right _ hmeas_t2]
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ENNReal.ofReal (3 * η) := by
        rw [← ENNReal.ofReal_add hηpos.le hηpos.le, ← ENNReal.ofReal_add (by linarith) hηpos.le]
        congr 1; ring
    _ ≤ ε := hηlt

end Mollification

/-! ### 2. Submodularity of Horizontal Total Variation and Horizontal Perimeter -/

section Submodularity

private def stdBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨1 / (2 * (n + 2 : ℝ)), 1 / (n + 2 : ℝ), by positivity, by
    have hpos : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]; linarith⟩

private abbrev stdMollifier (n : ℕ) : ℝ × ℝ × ℝ → ℝ := (stdBump n).normed volume

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    dsimp [Function.comp]; push_cast; ring_nf

private lemma tendsto_two_div_add_two :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, mul_zero] using tendsto_one_div_add_two.const_mul 2

private lemma stdMollifier_tsupport_closedBall (n : ℕ) :
    tsupport (stdMollifier n) ⊆ Metric.closedBall 0 (1 / (n + 2 : ℝ)) :=
  ((stdBump n).tsupport_normed_eq (μ := volume)).subset

private lemma stdMollifier_tsupport_ball (n : ℕ) :
    tsupport (stdMollifier n) ⊆ Metric.ball 0 (2 / (n + 2 : ℝ)) :=
  (stdMollifier_tsupport_closedBall n).trans (Metric.closedBall_subset_ball (by
    have : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ this this]; linarith))

private lemma stdMollifier_lintegral_abs (n : ℕ) :
    ∫⁻ q, ENNReal.ofReal |stdMollifier n q| ∂volume = 1 := by
  have habs : (fun q ↦ ENNReal.ofReal |stdMollifier n q|) =
      fun q ↦ ENNReal.ofReal (stdMollifier n q) := by
    ext q; rw [abs_of_nonneg ((stdBump n).nonneg_normed q)]
  rw [habs, ← ofReal_integral_eq_lintegral_ofReal (stdBump n).integrable_normed
    (ae_of_all _ (stdBump n).nonneg_normed), (stdBump n).integral_normed, ENNReal.ofReal_one]

private lemma horizNorm_smul_add_add_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (u v : ℝ × ℝ) :
    horizNorm (a • v + b • u) + horizNorm ((1 - b) • u + (1 - a) • v) ≤
      horizNorm u + horizNorm v := by
  have h1 : horizNorm (a • v + b • u) ≤ a * horizNorm v + b * horizNorm u :=
    (horizNorm_add_le _ _).trans (by
      rw [horizNorm_smul, horizNorm_smul, abs_of_nonneg ha.1, abs_of_nonneg hb.1])
  have h2 : horizNorm ((1 - b) • u + (1 - a) • v) ≤
      (1 - b) * horizNorm u + (1 - a) * horizNorm v :=
    (horizNorm_add_le _ _).trans (by
      rw [horizNorm_smul, horizNorm_smul, abs_of_nonneg (sub_nonneg.mpr hb.2),
        abs_of_nonneg (sub_nonneg.mpr ha.2)])
  linarith

private lemma horizGrad_mul {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    horizGrad (u * v) p = u p • horizGrad v p + v p • horizGrad u p := by
  ext <;> simp [horizGrad_def, derivX_def, derivY_def, fderiv_mul hu hv]

private lemma horizGrad_add {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    horizGrad (u + v) p = horizGrad u p + horizGrad v p := by
  ext <;> simp [horizGrad_def, derivX_def, derivY_def, fderiv_add hu hv]

private lemma horizGrad_sub {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    horizGrad (u - v) p = horizGrad u p - horizGrad v p := by
  ext <;> simp [horizGrad_def, derivX_def, derivY_def, fderiv_sub hu hv]

private lemma continuous_vecX' : Continuous vecX := by
  have : vecX = fun p : ℝ × ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ), -p.2.1 / 2) := funext vecX_def
  rw [this]; fun_prop

private lemma continuous_vecY' : Continuous vecY := by
  have : vecY = fun p : ℝ × ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ), p.1 / 2) := funext vecY_def
  rw [this]; fun_prop

private lemma horizGrad_continuous {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (horizGrad f) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecX').prodMk
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_vecY')

private lemma horizNorm_heisenbergConv_le_one {w : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hw_cont : Continuous w) (hw_norm : ∀ p, horizNorm (w p) ≤ 1) (n : ℕ) (p : ℝ × ℝ × ℝ) :
    horizNorm (-heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p,
      -heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p) ≤ 1 := by
  rw [horizNorm_def]
  let a := heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p
  let b := heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p
  change √((-a) ^ 2 + (-b) ^ 2) ≤ 1
  rw [show (-a) ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2 by ring, Real.sqrt_le_one]
  have hcomp_int : ∀ (g : ℝ × ℝ × ℝ → ℝ), Continuous g → (∀ x, |g x| ≤ 1) →
      Integrable (fun q ↦ stdMollifier n q * g (symmMul (symmInv q) p)) volume := fun g hg hgb ↦ by
    have hcont_g : Continuous (fun q ↦ g (symmMul (symmInv q) p)) :=
      hg.comp (heisenbergConvEquiv p).symm.continuous
    have hmul := ((stdBump n).integrable_normed (μ := volume)).bdd_mul hcont_g.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hgb _)
    simpa only [mul_comm] using hmul
  have hw1_le : ∀ x, |(w x).1| ≤ 1 := fun x ↦ by
    have hsq : (w x).1 ^ 2 ≤ 1 := by
      have := horizNorm_le_one_iff.mp (hw_norm x); nlinarith [sq_nonneg (w x).2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hw2_le : ∀ x, |(w x).2| ≤ 1 := fun x ↦ by
    have hsq : (w x).2 ^ 2 ≤ 1 := by
      have := horizNorm_le_one_iff.mp (hw_norm x); nlinarith [sq_nonneg (w x).1]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hi1 := hcomp_int (fun q ↦ (w q).1) (continuous_fst.comp hw_cont) hw1_le
  have hi2 := hcomp_int (fun q ↦ (w q).2) (continuous_snd.comp hw_cont) hw2_le
  have hcomb : a * a + b * b = ∫ q, stdMollifier n q * (a * (w (symmMul (symmInv q) p)).1 +
      b * (w (symmMul (symmInv q) p)).2) ∂volume := by
    have h1 : a * a = ∫ q, a * (stdMollifier n q * (w (symmMul (symmInv q) p)).1) ∂volume := by
      rw [integral_const_mul]; rfl
    have h2 : b * b = ∫ q, b * (stdMollifier n q * (w (symmMul (symmInv q) p)).2) ∂volume := by
      rw [integral_const_mul]; rfl
    rw [h1, h2, ← integral_add (hi1.const_mul a) (hi2.const_mul b)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ by dsimp; ring)
  have hbound_ab : a ^ 2 + b ^ 2 ≤ √(a ^ 2 + b ^ 2) := by
    have hle : a * a + b * b ≤ ∫ q, stdMollifier n q * √(a ^ 2 + b ^ 2) ∂volume := by
      rw [hcomb]
      refine integral_mono (((hi1.const_mul a).add (hi2.const_mul b)).congr
          (ae_of_all _ fun q ↦ by dsimp; ring))
        (((stdBump n).integrable_normed (μ := volume)).mul_const _) fun q ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ ((stdBump n).nonneg_normed q)
      have hcs := (le_abs_self _).trans (abs_inner_le_horizNorm (a, b)
        (w (symmMul (symmInv q) p)))
      exact hcs.trans (mul_le_of_le_one_right (horizNorm_nonneg _) (hw_norm _))
    rw [integral_mul_const, (stdBump n).integral_normed (μ := volume), one_mul] at hle
    nlinarith
  have hsq_s : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (√(a ^ 2 + b ^ 2) - 1)]

private lemma lintegral_horizGrad_compact_le_horizVar {f : ℝ × ℝ × ℝ → ℝ}
    {Ω K : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiff ℝ 1 f)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∫⁻ p in K, ENNReal.ofReal (horizNorm (horizGrad f p)) ∂volume ≤ horizVar f Ω := by
  have hgrad_cont : Continuous (horizGrad f) := horizGrad_continuous hf
  have hnorm_cont : Continuous (fun p ↦ horizNorm (horizGrad f p)) := by
    change Continuous (fun p ↦ √((horizGrad f p).1 ^ 2 + (horizGrad f p).2 ^ 2))
    fun_prop
  obtain ⟨χ, hχ_cd, hχ01, hχK, hχc, hχΩ⟩ := hK.exists_contDiff_cutoff hΩ hKΩ
  have hχ_ge0 : ∀ p, 0 ≤ χ p := fun p ↦ (hχ01 (mem_range_self p)).1
  have hχ_le1 : ∀ p, χ p ≤ 1 := fun p ↦ (hχ01 (mem_range_self p)).2
  have hχ_one_on_K : ∀ p ∈ K, χ p = 1 := fun p hp ↦ interior_subset (hχK hp)
  have heps_le : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (∫ p in K, horizNorm (horizGrad f p) ^ 2 /
        √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2) ∂volume) ≤ horizVar f Ω := by
    intro ε hε
    let w : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
      (χ p / √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2)) • horizGrad f p
    have hdenom_pos : ∀ p, 0 < √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2) := fun p ↦
      Real.sqrt_pos.mpr (by positivity)
    have hw_cont : Continuous w :=
      (hχ_cd.continuous.div (((hnorm_cont.pow 2).add continuous_const).sqrt)
        fun p ↦ (hdenom_pos p).ne').smul hgrad_cont
    have hw_supp : tsupport w ⊆ tsupport χ :=
      closure_minimal (fun p hp ↦ subset_closure fun h0 ↦ hp (by simp [w, h0])) isClosed_closure
    have hw_norm : ∀ p, horizNorm (w p) ≤ 1 := fun p ↦ by
      rw [show w p = (χ p / √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2)) • horizGrad f p from rfl,
        horizNorm_smul, abs_of_nonneg (div_nonneg (hχ_ge0 p) (hdenom_pos p).le),
        div_mul_eq_mul_div, div_le_one (hdenom_pos p)]
      calc χ p * horizNorm (horizGrad f p)
          ≤ 1 * horizNorm (horizGrad f p) :=
            mul_le_mul_of_nonneg_right (hχ_le1 p) (horizNorm_nonneg _)
        _ = √(horizNorm (horizGrad f p) ^ 2) := by rw [one_mul, Real.sqrt_sq (horizNorm_nonneg _)]
        _ ≤ √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    let φ : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ := fun n p ↦
      (-heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p,
       -heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p)
    have hopen_pre : IsOpen {q : ℝ × ℝ × ℝ | ∀ p ∈ tsupport χ, symmMul q p ∈ Ω} := by
      rw [isOpen_iff_forall_mem_open]
      intro q₀ hq₀
      have hsub_prod : ({q₀} : Set (ℝ × ℝ × ℝ)) ×ˢ tsupport χ ⊆
          (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 qp.2) ⁻¹' Ω := by
        rintro ⟨q, p⟩ ⟨hq, hp⟩
        change symmMul q p ∈ Ω
        have hqq : q = q₀ := mem_singleton_iff.mp hq
        subst hqq
        exact hq₀ p hp
      obtain ⟨U, V, hU, hV, hq₀U, hχV, hUV⟩ := generalized_tube_lemma isCompact_singleton
        hχc.isCompact (hΩ.preimage continuous_symmMul_prod) hsub_prod
      exact ⟨U, fun q hq p hp ↦ hUV (⟨hq, hχV hp⟩ : (q, p) ∈ U ×ˢ V), hU, hq₀U (mem_singleton q₀)⟩
    have h0_mem : (0 : ℝ × ℝ × ℝ) ∈ {q : ℝ × ℝ × ℝ | ∀ p ∈ tsupport χ, symmMul q p ∈ Ω} :=
      fun p hp ↦ by simpa using hχΩ hp
    obtain ⟨δ₁, hδ₁pos, hδ₁sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
    have hN_ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 2 : ℝ) < min δ₁ 1 :=
      tendsto_one_div_add_two.eventually (gt_mem_nhds (lt_min hδ₁pos one_pos))
    have hφ_zero_off : ∀ n (S : Set (ℝ × ℝ × ℝ)),
        (∀ q ∈ tsupport (stdMollifier n), ∀ x ∈ tsupport χ, symmMul q x ∈ S) →
        ∀ p, p ∉ S → φ n p = 0 := fun n S hS p hpS ↦ by
      have hz : ∀ (g : ℝ × ℝ × ℝ → ℝ), (∀ x, x ∉ tsupport χ → g x = 0) →
          heisenbergConv (stdMollifier n) g p = 0 := fun g hg ↦ by
        rw [heisenbergConv_def]
        refine integral_eq_zero_of_ae (ae_of_all _ fun q ↦ ?_)
        change stdMollifier n q * g (symmMul (symmInv q) p) = 0
        by_cases hq : q ∈ tsupport (stdMollifier n)
        · have hnot : symmMul (symmInv q) p ∉ tsupport χ := fun hm ↦ hpS (by
            have := hS q hq _ hm
            rwa [← symmMul_assoc, symmMul_inv_self, zero_symmMul] at this)
          rw [hg _ hnot, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
      have h1 := hz (fun q ↦ (w q).1) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hw_supp hm)]
      have h2 := hz (fun q ↦ (w q).2) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hw_supp hm)]
      simp [φ, h1, h2]
    have hcd_moll : ∀ n (proj : ℝ × ℝ → ℝ), Continuous proj →
        ContDiff ℝ 1 (heisenbergConv (stdMollifier n) (fun q ↦ proj (w q))) := fun n proj hp ↦
      contDiff_heisenbergConv (((stdBump n).contDiff_normed (n := (1 : ℕ))))
        (stdBump n).hasCompactSupport_normed (hp.comp hw_cont).locallyIntegrable
    have hφ_adm : ∀ᶠ n : ℕ in atTop, IsHorizTestField Ω (φ n) := by
      filter_upwards [hN_ev] with n hn
      have hr_lt_δ₁ : (1 : ℝ) / (n + 2 : ℝ) < δ₁ := lt_of_lt_of_le hn (min_le_left _ _)
      let S : Set (ℝ × ℝ × ℝ) :=
        (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 qp.2) ''
          (Metric.closedBall (0 : ℝ × ℝ × ℝ) (1 / (n + 2 : ℝ)) ×ˢ tsupport χ)
      have hS_comp : IsCompact S :=
        ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) _).prod hχc.isCompact).image continuous_symmMul_prod
      have hS_sub_Ω : S ⊆ Ω := by
        rintro _ ⟨⟨q, p⟩, ⟨hq, hp⟩, rfl⟩
        exact hδ₁sub (Metric.closedBall_subset_ball hr_lt_δ₁ hq) p hp
      have hsupp_sub : Function.support (φ n) ⊆ S := fun p hp ↦ by
        by_contra hpS
        exact hp (hφ_zero_off n S (fun q hq x hx ↦
          ⟨(q, x), ⟨stdMollifier_tsupport_closedBall n hq, hx⟩, rfl⟩) p hpS)
      exact ⟨(hcd_moll n Prod.fst continuous_fst).neg.prodMk
          (hcd_moll n Prod.snd continuous_snd).neg,
        HasCompactSupport.of_support_subset_isCompact hS_comp hsupp_sub,
        (closure_minimal hsupp_sub hS_comp.isClosed).trans hS_sub_Ω,
        horizNorm_heisenbergConv_le_one hw_cont hw_norm n⟩
    let K_all : Set (ℝ × ℝ × ℝ) :=
      (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul qp.1 qp.2) ''
        (Metric.closedBall (0 : ℝ × ℝ × ℝ) 1 ×ˢ tsupport χ)
    have hK_all : IsCompact K_all :=
      ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).prod hχc.isCompact).image continuous_symmMul_prod
    have hconv : ∀ (proj : ℝ × ℝ → ℝ), Continuous proj →
        Tendsto (fun n ↦ ∫⁻ p in K_all,
          ENNReal.ofReal |heisenbergConv (stdMollifier n) (fun q ↦ proj (w q)) p - proj (w p)|
          ∂volume) atTop (𝓝 0) := fun proj hproj ↦
      tendsto_setLIntegral_heisenbergConv_sub (r := fun n ↦ 2 / (n + 2 : ℝ))
        (fun n ↦ ((stdBump n).contDiff_normed (n := (1 : ℕ))).continuous)
        (fun n q ↦ (stdBump n).nonneg_normed q) (fun n ↦ (stdBump n).integrable_normed)
        (fun n ↦ (stdBump n).integral_normed) (fun n ↦ (stdBump n).hasCompactSupport_normed)
        stdMollifier_tsupport_ball tendsto_two_div_add_two (hproj.comp hw_cont).locallyIntegrable
        hK_all
    have hconv1 := hconv Prod.fst continuous_fst
    have hconv2 := hconv Prod.snd continuous_snd
    have hI_lim : Tendsto (fun n ↦ ∫ p, f p * horizDiv (φ n) p ∂volume) atTop
        (𝓝 (∫ p, ((horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2) ∂volume)) := by
      obtain ⟨Mg, hMg⟩ := hK_all.exists_bound_of_continuousOn hnorm_cont.continuousOn
      let Cg : ℝ := max Mg 0 + 1
      have hCg_pos : 0 < Cg := by positivity
      have hIBP : ∀ᶠ n : ℕ in atTop, ∫ p, f p * horizDiv (φ n) p ∂volume =
          ∫ p in K_all, ((horizGrad f p).1 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p +
            (horizGrad f p).2 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p) ∂volume := by
        filter_upwards [hφ_adm, hN_ev] with n hφn hn
        have hr_lt_one : (1 : ℝ) / (n + 2 : ℝ) < 1 := lt_of_lt_of_le hn (min_le_right _ _)
        rw [integral_mul_horizDiv_eq_neg_integral_horizGrad hf hφn.1 hφn.2.1, ← integral_neg]
        symm
        rw [← integral_indicator hK_all.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ K_all
        · simp [hp, φ]; ring
        · have h0 := hφ_zero_off n K_all (fun q hq x hx ↦ ⟨(q, x),
            ⟨Metric.closedBall_subset_closedBall hr_lt_one.le
              (stdMollifier_tsupport_closedBall n hq), hx⟩, rfl⟩) p hp
          simp [hp, h0]
      have htarget_eq : ∫ p, ((horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2) ∂volume =
          ∫ p in K_all, ((horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2) ∂volume := by
        symm
        rw [← integral_indicator hK_all.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ K_all
        · simp [hp]
        · have hnot : p ∉ tsupport χ := fun hm ↦ hp ⟨((0 : ℝ × ℝ × ℝ), p),
            ⟨Metric.mem_closedBall_self zero_le_one, hm⟩, by simp⟩
          simp [hp, image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hw_supp hm)]
      rw [htarget_eq]
      refine Filter.Tendsto.congr' (hIBP.mono fun _ h ↦ h.symm) ?_
      rw [Metric.tendsto_atTop]
      intro η hη
      have h1 := ENNReal.tendsto_nhds_zero.mp hconv1 (ENNReal.ofReal (η / (4 * Cg)))
        (ENNReal.ofReal_pos.mpr (by positivity))
      have h2 := ENNReal.tendsto_nhds_zero.mp hconv2 (ENNReal.ofReal (η / (4 * Cg)))
        (ENNReal.ofReal_pos.mpr (by positivity))
      rw [← eventually_atTop]
      filter_upwards [h1, h2] with n hn1 hn2
      have hcd1 := (hcd_moll n Prod.fst continuous_fst).continuous
      have hcd2 := (hcd_moll n Prod.snd continuous_snd).continuous
      have hint_a : IntegrableOn (fun p ↦ (horizGrad f p).1 *
          heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p +
          (horizGrad f p).2 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p) K_all volume :=
        (((continuous_fst.comp hgrad_cont).mul hcd1).add
          ((continuous_snd.comp hgrad_cont).mul hcd2)).continuousOn.integrableOn_compact hK_all
      have hint_b : IntegrableOn (fun p ↦ (horizGrad f p).1 * (w p).1 +
          (horizGrad f p).2 * (w p).2) K_all volume :=
        (((continuous_fst.comp hgrad_cont).mul (continuous_fst.comp hw_cont)).add
          ((continuous_snd.comp hgrad_cont).mul
            (continuous_snd.comp hw_cont))).continuousOn.integrableOn_compact hK_all
      have hi_d1 : IntegrableOn
          (fun p ↦ |heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1|)
          K_all volume :=
        (hcd1.sub (continuous_fst.comp hw_cont)).abs.continuousOn.integrableOn_compact hK_all
      have hi_d2 : IntegrableOn
          (fun p ↦ |heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2|)
          K_all volume :=
        (hcd2.sub (continuous_snd.comp hw_cont)).abs.continuousOn.integrableOn_compact hK_all
      have hd1_le : ∫ p in K_all,
          |heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1| ∂volume ≤
          η / (4 * Cg) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi_d1 (ae_of_all _ fun _ ↦ abs_nonneg _)] at hn1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn1
      have hd2_le : ∫ p in K_all,
          |heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2| ∂volume ≤
          η / (4 * Cg) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi_d2 (ae_of_all _ fun _ ↦ abs_nonneg _)] at hn2
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn2
      rw [Real.dist_eq, ← integral_sub hint_a hint_b]
      have hbound_int : |∫ p in K_all, (((horizGrad f p).1 *
            heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p +
            (horizGrad f p).2 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p) -
            ((horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2)) ∂volume| ≤
          Cg * (∫ p in K_all,
            |heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1| ∂volume) +
          Cg * (∫ p in K_all,
            |heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2| ∂volume) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_d1.const_mul Cg) (hi_d2.const_mul Cg)]
        refine abs_integral_le_integral_abs.trans
          (setIntegral_mono_on (hint_a.sub hint_b).abs
            ((hi_d1.const_mul Cg).add (hi_d2.const_mul Cg)) hK_all.measurableSet fun p hp ↦ ?_)
        have hnorm_p : horizNorm (horizGrad f p) ≤ Cg := by
          have := hMg p hp; rw [Real.norm_eq_abs, abs_of_nonneg (horizNorm_nonneg _)] at this
          dsimp [Cg]; linarith [le_max_left Mg 0]
        have hg1 : |(horizGrad f p).1| ≤ Cg := by
          have h1 : |(horizGrad f p).1| ≤ horizNorm (horizGrad f p) := by
            rw [← Real.sqrt_sq_eq_abs, horizNorm_def]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (horizGrad f p).2])
          exact h1.trans hnorm_p
        have hg2 : |(horizGrad f p).2| ≤ Cg := by
          have h2 : |(horizGrad f p).2| ≤ horizNorm (horizGrad f p) := by
            rw [← Real.sqrt_sq_eq_abs, horizNorm_def]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (horizGrad f p).1])
          exact h2.trans hnorm_p
        have heq_sub : ((horizGrad f p).1 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p +
            (horizGrad f p).2 * heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p) -
            ((horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2) =
            (horizGrad f p).1 *
              (heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1) +
            (horizGrad f p).2 *
              (heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2) := by
          ring
        change |_ - _| ≤ _
        rw [heq_sub]
        have htri := abs_add_le
          ((horizGrad f p).1 * (heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1))
          ((horizGrad f p).2 * (heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2))
        rw [abs_mul, abs_mul] at htri
        exact htri.trans (add_le_add (mul_le_mul_of_nonneg_right hg1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hg2 (abs_nonneg _)))
      have hstep1 : Cg * (∫ p in K_all,
          |heisenbergConv (stdMollifier n) (fun q ↦ (w q).1) p - (w p).1| ∂volume) ≤ η / 4 :=
        (mul_le_mul_of_nonneg_left hd1_le hCg_pos.le).trans_eq (by field_simp [hCg_pos.ne'])
      have hstep2 : Cg * (∫ p in K_all,
          |heisenbergConv (stdMollifier n) (fun q ↦ (w q).2) p - (w p).2| ∂volume) ≤ η / 4 :=
        (mul_le_mul_of_nonneg_left hd2_le hCg_pos.le).trans_eq (by field_simp [hCg_pos.ne'])
      linarith
    have hlim_le : ENNReal.ofReal (∫ p, ((horizGrad f p).1 * (w p).1 +
          (horizGrad f p).2 * (w p).2) ∂volume) ≤ horizVar f Ω :=
      le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hI_lim)
        (hφ_adm.mono fun _ hφn ↦ ofReal_integral_le_horizVar hφn)
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlim_le
    have hpt_eq : ∀ p, (horizGrad f p).1 * (w p).1 + (horizGrad f p).2 * (w p).2 =
        χ p * (horizNorm (horizGrad f p) ^ 2 / √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2)) := by
      intro p
      have hsq := horizNorm_sq (horizGrad f p)
      simp only [w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (horizGrad f p).1 * (χ p / √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2) *
          (horizGrad f p).1) + (horizGrad f p).2 *
          (χ p / √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2) * (horizGrad f p).2) =
          χ p * (((horizGrad f p).1 ^ 2 + (horizGrad f p).2 ^ 2) /
            √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2)) by ring, hsq]
    simp_rw [hpt_eq]
    have hint_rhs : Integrable (fun p ↦ χ p * (horizNorm (horizGrad f p) ^ 2 /
        √(horizNorm (horizGrad f p) ^ 2 + ε ^ 2))) volume :=
      (hχ_cd.continuous.mul ((hnorm_cont.pow 2).div
        (((hnorm_cont.pow 2).add continuous_const).sqrt)
        fun p ↦ (hdenom_pos p).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hχc.isCompact fun p hp ↦
            subset_closure fun h0 ↦ hp (by simp [h0]))
    exact (le_of_eq (setIntegral_congr_fun hK.measurableSet fun p hp ↦ by
      rw [hχ_one_on_K p hp, one_mul])).trans (setIntegral_le_integral hint_rhs
        (ae_of_all _ fun p ↦ mul_nonneg (hχ_ge0 p) (div_nonneg (sq_nonneg _) (hdenom_pos p).le)))
  let g : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ := fun n p ↦ ENNReal.ofReal
    (horizNorm (horizGrad f p) ^ 2 / √(horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2))
  have hpos_den :
      ∀ (n : ℕ) p, 0 < horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2 := fun n p ↦ by
    have : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos this)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ((hnorm_cont.pow 2).div (((hnorm_cont.pow 2).add continuous_const).sqrt)
      fun p ↦ (Real.sqrt_pos.mpr (hpos_den n p)).ne').measurable.ennreal_ofReal
  have hg_mono : Monotone g := fun m n hmn p ↦ ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (hpos_den n p))
      (Real.sqrt_le_sqrt (add_le_add_right (by gcongr) _)))
  have hg_sup : ∀ p, ⨆ n, g n p = ENNReal.ofReal (horizNorm (horizGrad f p)) := fun p ↦ by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr (hpos_den n p))]
      have h1 : horizNorm (horizGrad f p) ≤
          √(horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2) := by
        calc horizNorm (horizGrad f p) = √(horizNorm (horizGrad f p) ^ 2) :=
              (Real.sqrt_sq (horizNorm_nonneg _)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ((1 : ℝ) / (n + 1 : ℝ))])
      nlinarith [horizNorm_nonneg (horizGrad f p)]
    · by_cases h0 : horizNorm (horizGrad f p) = 0
      · simp [h0]
      · have hpos : 0 < horizNorm (horizGrad f p) :=
          lt_of_le_of_ne (horizNorm_nonneg _) (Ne.symm h0)
        have h2 := ((tendsto_const_nhds (x := horizNorm (horizGrad f p) ^ 2)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)).sqrt
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos.le] at h2
        have ht : Tendsto (fun n : ℕ ↦ horizNorm (horizGrad f p) ^ 2 /
            √(horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) atTop
            (𝓝 (horizNorm (horizGrad f p))) := by
          have hdiv : Tendsto (fun n : ℕ ↦ horizNorm (horizGrad f p) ^ 2 /
              √(horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) atTop
              (𝓝 (horizNorm (horizGrad f p) ^ 2 / horizNorm (horizGrad f p))) :=
            tendsto_const_nhds.div h2 hpos.ne'
          simpa [sq, mul_div_cancel_right₀ _ hpos.ne'] using hdiv
        exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
          fun n ↦ le_iSup (fun m ↦ g m p) n
  have hlim_K : ∫⁻ p in K, ENNReal.ofReal (horizNorm (horizGrad f p)) ∂volume =
      ⨆ n, ∫⁻ p in K, g n p ∂volume := by
    have heq : (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad f p))) = fun p ↦ ⨆ n, g n p :=
      funext fun p ↦ (hg_sup p).symm
    rw [heq]
    exact lintegral_iSup (μ := volume.restrict K) hg_meas hg_mono
  rw [hlim_K]
  refine iSup_le fun n ↦ ?_
  have hint_n : IntegrableOn (fun p ↦ horizNorm (horizGrad f p) ^ 2 /
      √(horizNorm (horizGrad f p) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) K volume :=
    ((hnorm_cont.pow 2).div (((hnorm_cont.pow 2).add continuous_const).sqrt)
      fun p ↦ (Real.sqrt_pos.mpr (hpos_den n p)).ne').continuousOn.integrableOn_compact hK
  rw [← ofReal_integral_eq_lintegral_ofReal hint_n
    (ae_of_all _ fun p ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  exact heps_le (1 / (n + 1 : ℝ)) (by positivity)

/-- For a `C¹` function `f` and an open set `Ω`, the horizontal total variation equals the
integral of `|∇_ℍ f|` over `Ω`. -/
theorem horizVar_eq_lintegral_horizGrad {f : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiff ℝ 1 f) :
    horizVar f Ω = ∫⁻ p in Ω, ENNReal.ofReal (horizNorm (horizGrad f p)) ∂volume := by
  refine le_antisymm (horizVar_le_lintegral_horizGrad hf) ?_
  have hgrad_cont : Continuous (horizGrad f) := horizGrad_continuous hf
  have hnorm_cont : Continuous (fun p ↦ horizNorm (horizGrad f p)) := by
    change Continuous (fun p ↦ √((horizGrad f p).1 ^ 2 + (horizGrad f p).2 ^ 2))
    fun_prop
  by_cases hΩu : Ω = univ
  · subst hΩu
    let F : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ := fun n ↦
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator
        (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad f p)))
    have hmono : Monotone F := fun m n hmn p ↦ by
      dsimp only [F]
      by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (m : ℝ)
      · rw [indicator_of_mem hp,
          indicator_of_mem (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hp)]
      · rw [indicator_of_notMem hp]; exact bot_le
    have hsup : (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad f p))) = fun p ↦ ⨆ n, F n p := by
      ext p
      refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ p)
      obtain ⟨n, hn⟩ := exists_nat_ge (dist p 0)
      calc ENNReal.ofReal (horizNorm (horizGrad f p))
          = F n p := (indicator_of_mem (Metric.mem_closedBall.mpr hn)
              (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad f p)))).symm
        _ ≤ ⨆ m, F m p := le_iSup (fun m ↦ F m p) n
    rw [Measure.restrict_univ, hsup,
      lintegral_iSup (fun n ↦ (hnorm_cont.measurable.ennreal_ofReal).indicator
        measurableSet_closedBall) hmono]
    refine iSup_le fun n ↦ ?_
    change ∫⁻ p, (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator
      (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad f p))) p ∂volume ≤ _
    rw [lintegral_indicator measurableSet_closedBall]
    exact lintegral_horizGrad_compact_le_horizVar isOpen_univ hf (isCompact_closedBall 0 _)
      (subset_univ _)
  · have hne_compl : Ωᶜ.Nonempty := nonempty_compl.mpr hΩu
    let K : ℕ → Set (ℝ × ℝ × ℝ) := fun n ↦
      Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ) ∩ {p | (1 : ℝ) / (n + 1 : ℝ) ≤ Metric.infDist p Ωᶜ}
    have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
      (isCompact_closedBall 0 _).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
    have hK_sub : ∀ n, K n ⊆ Ω := fun n p hp ↦ by
      by_contra hnot
      have h0 : Metric.infDist p Ωᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 0 := h0 ▸ hp.2
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hK_mono : Monotone K := fun m n hmn p hp ↦ by
      refine ⟨Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hp.1, ?_⟩
      change (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist p Ωᶜ
      have hm : (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist p Ωᶜ := hp.2
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hm
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hK_union : ⋃ n, K n = Ω := by
      refine subset_antisymm (iUnion_subset hK_sub) fun p hp ↦ ?_
      have hd_pos : 0 < Metric.infDist p Ωᶜ :=
        (hΩ.isClosed_compl.notMem_iff_infDist_pos hne_compl).mp (by simpa using hp)
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge (dist p 0)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hd_pos
      refine mem_iUnion.mpr ⟨max n₁ n₂,
        Metric.mem_closedBall.mpr (hn₁.trans (by exact_mod_cast le_max_left n₁ n₂)), ?_⟩
      change (1 : ℝ) / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ Metric.infDist p Ωᶜ
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn₂.le
      exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
    let F : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ := fun n ↦
      (K n).indicator (fun q ↦ ENNReal.ofReal (horizNorm (horizGrad f q)))
    have hsup_ind : Ω.indicator (fun q ↦ ENNReal.ofReal (horizNorm (horizGrad f q))) =
        fun p ↦ ⨆ n, F n p := by
      ext p
      by_cases hp : p ∈ Ω
      · rw [indicator_of_mem hp]
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hK_union.symm ▸ hp)
        refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ p)
        calc ENNReal.ofReal (horizNorm (horizGrad f p))
            = F n p := (indicator_of_mem hn
                (fun q ↦ ENNReal.ofReal (horizNorm (horizGrad f q)))).symm
          _ ≤ ⨆ m, F m p := le_iSup (fun m ↦ F m p) n
      · rw [indicator_of_notMem hp]
        exact (ENNReal.iSup_eq_zero.mpr fun n ↦
          indicator_of_notMem (fun hn ↦ hp (hK_sub n hn)) _).symm
    rw [← lintegral_indicator hΩ.measurableSet, hsup_ind,
      lintegral_iSup (fun n ↦ (hnorm_cont.measurable.ennreal_ofReal).indicator
          (hK_comp n).measurableSet)
        (fun m n hmn p ↦ by
          dsimp only [F]
          by_cases hp : p ∈ K m
          · rw [indicator_of_mem hp, indicator_of_mem (hK_mono hmn hp)]
          · rw [indicator_of_notMem hp]; exact bot_le)]
    refine iSup_le fun n ↦ ?_
    change ∫⁻ p, (K n).indicator (fun q ↦ ENNReal.ofReal (horizNorm (horizGrad f q))) p ∂volume ≤ _
    rw [lintegral_indicator (hK_comp n).measurableSet]
    exact lintegral_horizGrad_compact_le_horizVar hΩ hf (hK_comp n) (hK_sub n)

private lemma horizVar_mul_add_le_of_contDiff {u v : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu01 : ∀ p, u p ∈ Icc (0 : ℝ) 1) (hv01 : ∀ p, v p ∈ Icc (0 : ℝ) 1) :
    horizVar (u * v) Ω + horizVar (u + v - u * v) Ω ≤ horizVar u Ω + horizVar v Ω := by
  have huv_cd : ContDiff ℝ 1 (u * v) := hu.mul hv
  have hsub_cd : ContDiff ℝ 1 (u + v - u * v) := (hu.add hv).sub huv_cd
  rw [horizVar_eq_lintegral_horizGrad hΩ huv_cd,
    horizVar_eq_lintegral_horizGrad hΩ hsub_cd,
    horizVar_eq_lintegral_horizGrad hΩ hu,
    horizVar_eq_lintegral_horizGrad hΩ hv]
  have hmeas_norm : ∀ (h : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ 1 h →
      Measurable (fun p ↦ ENNReal.ofReal (horizNorm (horizGrad h p))) := fun h hh ↦ by
    have hgc := horizGrad_continuous hh
    have hcont : Continuous (fun p ↦ horizNorm (horizGrad h p)) := by
      change Continuous (fun p ↦ √((horizGrad h p).1 ^ 2 + (horizGrad h p).2 ^ 2)); fun_prop
    exact hcont.measurable.ennreal_ofReal
  rw [← lintegral_add_left (hmeas_norm (u * v) huv_cd), ← lintegral_add_left (hmeas_norm u hu)]
  refine lintegral_mono fun p ↦ ?_
  have hdu := hu.differentiable one_ne_zero p
  have hdv := hv.differentiable one_ne_zero p
  have h1 : horizGrad (u * v) p = u p • horizGrad v p + v p • horizGrad u p :=
    horizGrad_mul hdu hdv
  have h2 : horizGrad (u + v - u * v) p =
      (1 - v p) • horizGrad u p + (1 - u p) • horizGrad v p := by
    rw [horizGrad_sub (hdu.add hdv) (hdu.mul hdv), horizGrad_add hdu hdv, h1]
    ext <;> simp <;> ring
  rw [h1, h2, ← ENNReal.ofReal_add (horizNorm_nonneg _) (horizNorm_nonneg _),
    ← ENNReal.ofReal_add (horizNorm_nonneg _) (horizNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (horizNorm_smul_add_add_le (hu01 p) (hv01 p) _ _)

/-- **Submodularity of horizontal total variation**: if `u, v` are `[0, 1]`-valued a.e. on an open
set `Ω` and `AEStronglyMeasurable` on `Ω`, then
`Var_ℍ(u v; Ω) + Var_ℍ(u + v - u v; Ω) ≤ Var_ℍ(u; Ω) + Var_ℍ(v; Ω)`. -/
theorem horizVar_mul_add_horizVar_add_sub_mul_le {u v : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : IsOpen Ω)
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (hu01 : ∀ᵐ p ∂volume.restrict Ω, u p ∈ Icc (0 : ℝ) 1)
    (hv01 : ∀ᵐ p ∂volume.restrict Ω, v p ∈ Icc (0 : ℝ) 1) :
    horizVar (u * v) Ω + horizVar (u + v - u * v) Ω ≤ horizVar u Ω + horizVar v Ω := by
  obtain ⟨u', hu', hu'01, hu'u⟩ := exists_locallyIntegrable_mem_Icc_ae_eq hu hu01
  obtain ⟨v', hv', hv'01, hv'v⟩ := exists_locallyIntegrable_mem_Icc_ae_eq hv hv01
  rw [← horizVar_congr_ae hΩ.measurableSet (hu'u.mul hv'v),
    ← horizVar_congr_ae hΩ.measurableSet ((hu'u.add hv'v).sub (hu'u.mul hv'v)),
    ← horizVar_congr_ae hΩ.measurableSet hu'u, ← horizVar_congr_ae hΩ.measurableSet hv'v]
  rw [horizVar_def (u' * v') Ω, horizVar_def (u' + v' - u' * v') Ω, iSup_subtype', iSup_subtype']
  have hne : Nonempty {φ : ℝ × ℝ × ℝ → ℝ × ℝ // IsHorizTestField Ω φ} :=
    ⟨⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp, fun _ ↦ by simp⟩⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ?_
  have hK : IsCompact (tsupport φ ∪ tsupport ψ) := hφ.2.1.isCompact.union hψ.2.1.isCompact
  have hKΩ : tsupport φ ∪ tsupport ψ ⊆ Ω := union_subset hφ.2.2.1 hψ.2.2.1
  have htube_sub : ({(0 : ℝ × ℝ × ℝ)} ×ˢ (tsupport φ ∪ tsupport ψ)) ⊆
      (fun qp : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul (symmInv qp.1) qp.2) ⁻¹' Ω := by
    rintro ⟨q, p⟩ ⟨hq, hp⟩
    change symmMul (symmInv q) p ∈ Ω
    have hq0 : q = 0 := mem_singleton_iff.mp hq
    subst hq0
    simpa using hKΩ hp
  obtain ⟨U, Ω', hU, hΩ', h0U, hKΩ', hUΩ'⟩ := generalized_tube_lemma isCompact_singleton hK
    (hΩ.preimage continuous_symmInvMul_prod) htube_sub
  obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  have hφ' : IsHorizTestField Ω' φ := ⟨hφ.1, hφ.2.1, subset_union_left.trans hKΩ', hφ.2.2.2⟩
  have hψ' : IsHorizTestField Ω' ψ := ⟨hψ.1, hψ.2.1, subset_union_right.trans hKΩ', hψ.2.2.2⟩
  refine le_trans
    (add_le_add (ofReal_integral_le_horizVar hφ') (ofReal_integral_le_horizVar hψ')) ?_
  let un : ℕ → ℝ × ℝ × ℝ → ℝ := fun n ↦ heisenbergConv (stdMollifier n) u'
  let vn : ℕ → ℝ × ℝ × ℝ → ℝ := fun n ↦ heisenbergConv (stdMollifier n) v'
  have hun_cd : ∀ n, ContDiff ℝ 1 (un n) := fun n ↦
    contDiff_heisenbergConv ((stdBump n).contDiff_normed (n := (1 : ℕ)))
      (stdBump n).hasCompactSupport_normed hu'
  have hvn_cd : ∀ n, ContDiff ℝ 1 (vn n) := fun n ↦
    contDiff_heisenbergConv ((stdBump n).contDiff_normed (n := (1 : ℕ)))
      (stdBump n).hasCompactSupport_normed hv'
  have hun01 : ∀ n p, un n p ∈ Icc (0 : ℝ) 1 := fun n p ↦
    heisenbergConv_mem_Icc (stdBump n).nonneg_normed (stdBump n).integrable_normed
      (stdBump n).integral_normed hu'01 hu'.aestronglyMeasurable p
  have hvn01 : ∀ n p, vn n p ∈ Icc (0 : ℝ) 1 := fun n p ↦
    heisenbergConv_mem_Icc (stdBump n).nonneg_normed (stdBump n).integrable_normed
      (stdBump n).integral_normed hv'01 hv'.aestronglyMeasurable p
  have hlim_u : ∀ K, IsCompact K →
      Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |un n p - u' p| ∂volume) atTop (𝓝 0) :=
    fun K hKc ↦ tendsto_setLIntegral_heisenbergConv_sub
      (fun n ↦ ((stdBump n).contDiff_normed (n := (1 : ℕ))).continuous)
      (fun n q ↦ (stdBump n).nonneg_normed q) (fun n ↦ (stdBump n).integrable_normed)
      (fun n ↦ (stdBump n).integral_normed) (fun n ↦ (stdBump n).hasCompactSupport_normed)
      stdMollifier_tsupport_ball tendsto_two_div_add_two hu' hKc
  have hlim_v : ∀ K, IsCompact K →
      Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |vn n p - v' p| ∂volume) atTop (𝓝 0) :=
    fun K hKc ↦ tendsto_setLIntegral_heisenbergConv_sub
      (fun n ↦ ((stdBump n).contDiff_normed (n := (1 : ℕ))).continuous)
      (fun n q ↦ (stdBump n).nonneg_normed q) (fun n ↦ (stdBump n).integrable_normed)
      (fun n ↦ (stdBump n).integral_normed) (fun n ↦ (stdBump n).hasCompactSupport_normed)
      stdMollifier_tsupport_ball tendsto_two_div_add_two hv' hKc
  have hlim_pair : ∀ {F : ℕ → ℝ × ℝ × ℝ → ℝ} {g : ℝ × ℝ × ℝ → ℝ},
      (∀ n p, |F n p - g p| ≤ |un n p - u' p| + |vn n p - v' p|) →
      ∀ K, IsCompact K → K ⊆ Ω' →
        Tendsto (fun n ↦ ∫⁻ p in K, ENNReal.ofReal |F n p - g p| ∂volume) atTop (𝓝 0) := by
    intro F g hFg K hKc _
    have hle : ∀ n, ∫⁻ p in K, ENNReal.ofReal |F n p - g p| ∂volume ≤
        (∫⁻ p in K, ENNReal.ofReal |un n p - u' p| ∂volume) +
        (∫⁻ p in K, ENNReal.ofReal |vn n p - v' p| ∂volume) := fun n ↦ by
      have hm1 : AEMeasurable (fun p ↦ ENNReal.ofReal |un n p - u' p|) (volume.restrict K) :=
        (((hun_cd n).continuous.aestronglyMeasurable.sub
          hu'.aestronglyMeasurable).restrict.norm.aemeasurable.ennreal_ofReal)
      rw [← lintegral_add_left' hm1]
      refine lintegral_mono fun p ↦ ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hFg n p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hlim_u K hKc).add (hlim_v K hKc)) (fun _ ↦ bot_le) hle
  have hu'v' : LocallyIntegrable (u' * v') volume :=
    hu'.mul_bdd hv'.aestronglyMeasurable (C := 1) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv'01 p).1]; exact (hv'01 p).2)
  have hlsc1 : horizVar (u' * v') Ω' ≤ atTop.liminf (fun n ↦ horizVar (un n * vn n) Ω') := by
    refine horizVar_le_liminf (hlim_pair fun n p ↦ ?_)
      (fun n ↦ ((hun_cd n).mul (hvn_cd n)).continuous.locallyIntegrable.locallyIntegrableOn Ω')
      (hu'v'.locallyIntegrableOn Ω')
    have hsplit : un n p * vn n p - u' p * v' p =
        (un n p - u' p) * vn n p + u' p * (vn n p - v' p) := by ring
    change |un n p * vn n p - u' p * v' p| ≤ _
    rw [hsplit]
    have htri := abs_add_le ((un n p - u' p) * vn n p) (u' p * (vn n p - v' p))
    rw [abs_mul, abs_mul] at htri
    have hv1 : |vn n p| ≤ 1 := by rw [abs_of_nonneg (hvn01 n p).1]; exact (hvn01 n p).2
    have hu1 : |u' p| ≤ 1 := by rw [abs_of_nonneg (hu'01 p).1]; exact (hu'01 p).2
    have h1 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg (un n p - u' p))
    have h2 := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (vn n p - v' p))
    linarith
  have hlsc2 : horizVar (u' + v' - u' * v') Ω' ≤
      atTop.liminf (fun n ↦ horizVar (un n + vn n - un n * vn n) Ω') := by
    refine horizVar_le_liminf (hlim_pair fun n p ↦ ?_)
      (fun n ↦ (((hun_cd n).add (hvn_cd n)).sub
        ((hun_cd n).mul (hvn_cd n))).continuous.locallyIntegrable.locallyIntegrableOn Ω')
      (((hu'.add hv').sub hu'v').locallyIntegrableOn Ω')
    have hsplit : (un n p + vn n p - un n p * vn n p) - (u' p + v' p - u' p * v' p) =
        (1 - vn n p) * (un n p - u' p) + (1 - u' p) * (vn n p - v' p) := by ring
    change |(un n p + vn n p - un n p * vn n p) - (u' p + v' p - u' p * v' p)| ≤ _
    rw [hsplit]
    have htri := abs_add_le ((1 - vn n p) * (un n p - u' p)) ((1 - u' p) * (vn n p - v' p))
    rw [abs_mul, abs_mul] at htri
    have hv1 : |1 - vn n p| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hvn01 n p).2)]; linarith [(hvn01 n p).1]
    have hu1 : |1 - u' p| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hu'01 p).2)]; linarith [(hu'01 p).1]
    have h1 := mul_le_mul_of_nonneg_right hv1 (abs_nonneg (un n p - u' p))
    have h2 := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (vn n p - v' p))
    linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / (n + 2 : ℝ) < δ :=
    tendsto_two_div_add_two.eventually (gt_mem_nhds hδpos)
  refine ((add_le_add hlsc1 hlsc2).trans (ENNReal.le_liminf_add _ _)).trans ?_
  refine (liminf_le_liminf (hsmall.mono fun n hn ↦ ?_)).trans_eq (liminf_const _)
  have hΩ_step : ∀ q ∈ tsupport (stdMollifier n), ∀ p ∈ Ω', symmMul (symmInv q) p ∈ Ω :=
    fun q hq p hp ↦
      hUΩ' (⟨hδU (Metric.ball_subset_ball hn.le (stdMollifier_tsupport_ball n hq)), hp⟩ :
        (q, p) ∈ U ×ˢ Ω')
  refine (horizVar_mul_add_le_of_contDiff hΩ' (hun_cd n) (hvn_cd n) (hun01 n) (hvn01 n)).trans ?_
  have hbu := horizVar_heisenbergConv_le (stdBump n).integrable_normed
    (stdBump n).hasCompactSupport_normed hu' hΩ_step
  have hbv := horizVar_heisenbergConv_le (stdBump n).integrable_normed
    (stdBump n).hasCompactSupport_normed hv' hΩ_step
  rw [stdMollifier_lintegral_abs n, one_mul] at hbu hbv
  exact add_le_add hbu hbv

/-- **Submodularity of horizontal perimeter**: for null-measurable sets `E, F` and open `Ω`,
`P_ℍ(E ∩ F; Ω) + P_ℍ(E ∪ F; Ω) ≤ P_ℍ(E; Ω) + P_ℍ(F; Ω)`. -/
theorem horizPerim_inter_add_union_le {E F Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hE : NullMeasurableSet E (volume.restrict Ω))
    (hF : NullMeasurableSet F (volume.restrict Ω)) :
    horizPerim (E ∩ F) Ω + horizPerim (E ∪ F) Ω ≤ horizPerim E Ω + horizPerim F Ω := by
  have hmem (A : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
      A.indicator (fun _ ↦ (1 : ℝ)) p ∈ Icc (0 : ℝ) 1 := by
    by_cases hp : p ∈ A <;> simp [hp]
  have hinter : E.indicator (fun _ ↦ (1 : ℝ)) * F.indicator (fun _ ↦ (1 : ℝ)) =
      (E ∩ F).indicator (fun _ ↦ (1 : ℝ)) := by
    ext p; by_cases h1 : p ∈ E <;> by_cases h2 : p ∈ F <;> simp [h1, h2]
  have hunion : E.indicator (fun _ ↦ (1 : ℝ)) + F.indicator (fun _ ↦ (1 : ℝ)) -
      E.indicator (fun _ ↦ (1 : ℝ)) * F.indicator (fun _ ↦ (1 : ℝ)) =
      (E ∪ F).indicator (fun _ ↦ (1 : ℝ)) := by
    ext p; by_cases h1 : p ∈ E <;> by_cases h2 : p ∈ F <;> simp [h1, h2]
  have h := horizVar_mul_add_horizVar_add_sub_mul_le hΩ
    (aestronglyMeasurable_const.indicator₀ hE)
    (aestronglyMeasurable_const.indicator₀ hF)
    (ae_of_all _ (hmem E)) (ae_of_all _ (hmem F))
  rw [hunion, hinter] at h
  simpa only [horizPerim_def] using h

/-- Horizontal perimeter of a union is at most the sum of horizontal perimeters. -/
theorem horizPerim_union_le {E F Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hE : NullMeasurableSet E (volume.restrict Ω))
    (hF : NullMeasurableSet F (volume.restrict Ω)) :
    horizPerim (E ∪ F) Ω ≤ horizPerim E Ω + horizPerim F Ω :=
  le_add_self.trans (horizPerim_inter_add_union_le hΩ hE hF)

/-- Horizontal perimeter of an intersection is at most the sum of horizontal perimeters. -/
theorem horizPerim_inter_le {E F Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hE : NullMeasurableSet E (volume.restrict Ω))
    (hF : NullMeasurableSet F (volume.restrict Ω)) :
    horizPerim (E ∩ F) Ω ≤ horizPerim E Ω + horizPerim F Ω :=
  le_self_add.trans (horizPerim_inter_add_union_le hΩ hE hF)

/-- Horizontal perimeter of a set difference is at most the sum of horizontal perimeters. -/
theorem horizPerim_sdiff_le {E F Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume) :
    horizPerim (E \ F) Ω ≤ horizPerim E Ω + horizPerim F Ω := by
  rw [sdiff_eq, ← horizPerim_compl hF Ω]
  exact horizPerim_inter_le hΩ (hE.mono_ac Measure.restrict_le_self.absolutelyContinuous)
    (hF.compl.mono_ac Measure.restrict_le_self.absolutelyContinuous)

end Submodularity

end Heisenberg
