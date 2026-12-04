module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.PairingLimit
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatTest
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Ancient Suitable Weak Solution Verification for the Invading-Slab Limit

Verifies every clause of `IsAncientSuitableWeakSolution L.v L.π'` for the diagonal extraction
bundle `L : InvadingLimits T u π` produced by `Compactness.Diagonal`:
* Weak time continuity of $t \mapsto \int_{B_R} \langle v(x, t), \psi(x) \rangle\,dx$ on
  $(-S, 0]$ via uniform-in-time $L^{9/8}$ convergence and `TendstoUniformlyOn.continuousOn`.
* Almost-everywhere distributional divergence-free condition on $B_R$.
* Distributional Navier–Stokes momentum equation on $B_R \times (-S, 0)$.
* Caffarelli–Kohn–Nirenberg local energy inequality on $B_R \times (-S, 0]$ via Fubini
  integration over measurable test sets $E \subseteq (-S, 0)$, weighted pairing limits from
  `Compactness.PairingLimit`, and weighted weak-$L^2$ lower semicontinuity
  (`velGradNormSq_weighted_lsc`).

## Main declarations
* `IncompressibleNavierStokes.InvadingLimits.continuousOn_slice_pairing`
* `IncompressibleNavierStokes.InvadingLimits.ae_isDistributionalDivFreeOn`
* `IncompressibleNavierStokes.InvadingLimits.isDistributionalMomentumOn`
* `IncompressibleNavierStokes.InvadingLimits.ae_localEnergy_ineq`
* `IncompressibleNavierStokes.InvadingLimits.isAncientSuitableWeakSolution`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient Laplacian NNReal RealInnerProductSpace

/-! ### Smooth compactly supported test-function calculus and integrability helpers -/

private lemma exists_bound_of_cont_cs {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {f : α → E} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩

private lemma deriv_time_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) (z : Spacetime3) :
    deriv (fun s ↦ f (z.1, s)) z.2 = fderiv ℝ f z (0, (1 : ℝ)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 h1).deriv

private lemma contDiff_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) := by
  have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ f z (0, (1 : ℝ)) := funext (deriv_time_eq_fderiv hf)
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma deriv_time_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Spacetime3 → E} {z : Spacetime3} (hz : z ∉ tsupport f) :
    deriv (fun s ↦ f (z.1, s)) z.2 = 0 := by
  have hnhd : (fun s ↦ f (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  rw [hnhd.deriv_eq]; simp

private lemma hasCompactSupport_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun z hz ↦ by
    by_contra hnot; exact hz (deriv_time_eq_zero_of_notMem_tsupport hnot)

private lemma gradient_coord_slice_eq_fderiv {f : Vec3 → ℝ} (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
    (y := fderiv ℝ f x) (x := single j 1)
  rw [show (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f x) = ∇ f x from rfl] at h
  rw [← h, EuclideanSpace.inner_single_right]; simp

private lemma spatialGrad_coord_eq_fderiv {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : Spacetime3) (j : Fin 3) :
    ∇ (fun x ↦ f (x, z.2)) z.1 j = fderiv ℝ f z (single j 1, (0 : ℝ)) := by
  rw [gradient_coord_slice_eq_fderiv]
  have h1 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have h2 := ((hf.differentiable (by simp) z).hasFDerivAt).comp z.1 h1
  exact (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) h2.fderiv).trans (by simp)

private lemma contDiff_spatialGrad_coord {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1 j) := by
  have heq : (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1 j) =
      fun z ↦ fderiv ℝ f z (single j 1, (0 : ℝ)) :=
    funext fun z ↦ spatialGrad_coord_eq_fderiv hf z j
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma continuous_spatialGrad {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (contDiff_spatialGrad_coord hf j).continuous)

private lemma spatialGrad_eq_zero_of_notMem_tsupport {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hz : z ∉ tsupport f) : ∇ (fun x ↦ f (x, z.2)) z.1 = 0 := by
  have hnhd : (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  ext j; rw [gradient_coord_slice_eq_fderiv, hnhd.fderiv_eq]; simp

private lemma hasCompactSupport_spatialGrad {f : Spacetime3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun z hz ↦ by
    by_contra hnot; exact hz (spatialGrad_eq_zero_of_notMem_tsupport hnot)

private lemma contDiff_spatialLaplacian {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) := by
  have heq : (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) =
      fun z ↦ ∑ j : Fin 3,
        ∇ (fun y ↦ ∇ (fun x ↦ f (x, z.2)) y j) z.1 j := funext fun z ↦ by
    have hslice : ContDiff ℝ 2 (fun x ↦ f (x, z.2)) :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    exact laplacian_eq_sum_grad_grad hslice z.1
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  let g : Spacetime3 → ℝ := fun w ↦ ∇ (fun x ↦ f (x, w.2)) w.1 j
  exact contDiff_spatialGrad_coord (contDiff_spatialGrad_coord hf j) j

private lemma spatialLaplacian_eq_zero_of_notMem_tsupport {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hz : z ∉ tsupport f) : Δ (fun x ↦ f (x, z.2)) z.1 = 0 := by
  have hnhd : (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] (fun _ ↦ (0 : ℝ)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hcongr := (InnerProductSpace.laplacian_congr_nhds hnhd).self_of_nhds
  simpa [InnerProductSpace.laplacian_const] using hcongr

private lemma hasCompactSupport_spatialLaplacian {f : Spacetime3 → ℝ}
    (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun z hz ↦ by
    by_contra hnot; exact hz (spatialLaplacian_eq_zero_of_notMem_tsupport hnot)

private lemma contDiff_spatialVelGrad_entry {ψ : Spacetime3 → Vec3} (hψ : ContDiff ℝ ∞ ψ)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) := by
  have heq : (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) =
      fun z ↦ ∇ (fun x ↦ ((proj i : Vec3 →L[ℝ] ℝ) (ψ (x, z.2)))) z.1 j :=
    funext fun z ↦ spatialVelGrad_apply ψ z i j
  rw [heq]
  exact contDiff_spatialGrad_coord ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ) j

private lemma spatialVelGrad_eq_zero_of_notMem_tsupport {ψ : Spacetime3 → Vec3}
    {z : Spacetime3} (hz : z ∉ tsupport ψ) : spatialVelGrad ψ z = 0 := by
  ext i j
  have hnot : z ∉ tsupport (fun w ↦ ψ w i) := fun hm ↦ hz <|
    closure_mono (fun w hw ↦ Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hw (by simp [h0])) hm
  have h0 := spatialGrad_eq_zero_of_notMem_tsupport hnot
  rw [spatialVelGrad_apply, Pi.zero_apply, Pi.zero_apply]
  exact congr_arg (fun v : Vec3 ↦ v j) h0

private lemma hasCompactSupport_spatialVelGrad_entry {ψ : Spacetime3 → Vec3}
    (hcs : HasCompactSupport ψ) (i j : Fin 3) :
    HasCompactSupport (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun z hz ↦ by
    by_contra hnot
    have h0 := spatialVelGrad_eq_zero_of_notMem_tsupport hnot
    exact hz (congr_fun (congr_fun h0 i) j)

private lemma spatialDiv_spacetime_eq_sum {ψ : Spacetime3 → Vec3} (z : Spacetime3) :
    spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = ∑ i : Fin 3, spatialVelGrad ψ z i i := by
  rw [spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialVelGrad_apply, gradient_coord_slice_eq_fderiv]

private lemma contDiff_spatialDiv_spacetime {ψ : Spacetime3 → Vec3} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) := by
  have heq : (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
      fun z ↦ ∑ i : Fin 3, spatialVelGrad ψ z i i :=
    funext spatialDiv_spacetime_eq_sum
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_spatialVelGrad_entry hψ i i

private lemma spatialDiv_spacetime_eq_zero_of_notMem_tsupport {ψ : Spacetime3 → Vec3}
    {z : Spacetime3} (hz : z ∉ tsupport ψ) :
    spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := by
  rw [spatialDiv_spacetime_eq_sum, spatialVelGrad_eq_zero_of_notMem_tsupport hz]
  simp

private lemma hasCompactSupport_spatialDiv_spacetime {ψ : Spacetime3 → Vec3}
    (hcs : HasCompactSupport ψ) :
    HasCompactSupport (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun z hz ↦ by
    by_contra hnot; exact hz (spatialDiv_spacetime_eq_zero_of_notMem_tsupport hnot)

private lemma continuous_gradient_slice {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (∇ φ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (contDiff_gradient_coord hφ j).continuous)

private lemma integrableOn_inner_of_locallyIntegrableOn {B : Set Vec3} {w ψ : Vec3 → Vec3}
    (hw : LocallyIntegrableOn w B volume) (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ B) :
    IntegrableOn (fun x ↦ ⟪w x, ψ x⟫) B volume := by
  let K : Set Vec3 := tsupport ψ
  have hwK : IntegrableOn w K volume := hw.integrableOn_compact_subset hψ_sub hψ_cs
  obtain ⟨C, _, hC⟩ := exists_bound_of_cont_cs hψ_cont hψ_cs
  have hK_int : IntegrableOn (fun x ↦ ⟪w x, ψ x⟫) K volume :=
    (hwK.norm.const_mul C).mono' (hwK.aestronglyMeasurable.inner hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, mul_comm C]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))
  have hmeas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have heq : (fun x ↦ ⟪w x, ψ x⟫) = K.indicator (fun x ↦ ⟪w x, ψ x⟫) := by
    ext x; by_cases hx : x ∈ K
    · simp [hx]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
  have hall : Integrable (fun x ↦ ⟪w x, ψ x⟫) volume := by
    rw [heq, integrable_indicator_iff hmeas]; exact hK_int
  exact hall.integrableOn

private lemma setIntegral_subset_eq_of_sdiff_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ z ∈ t \ s, f z = 0) :
    ∫ z in s, f z ∂μ = ∫ z in t, f z ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1; ext z
  by_cases hzs : z ∈ s
  · simp [hzs, hst hzs]
  · by_cases hzt : z ∈ t
    · simp [hzs, hzt, hf z ⟨hzt, hzs⟩]
    · simp [hzs, hzt]

private lemma memLp_three_of_cube {Q : Set Spacetime3} {f : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    MemLp f 3 (volume.restrict Q) := by
  have hf_rpow : Integrable (fun z ↦ ‖f z‖ ^ (3 : ℝ)) (volume.restrict Q) :=
    hf_3.congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  exact (integrable_norm_rpow_iff hf_m (by norm_num) (by norm_num)).mp
    (by simpa only [ENNReal.toReal_ofNat] using hf_rpow)

private lemma integrableOn_norm_sq_of_cube {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {f : Spacetime3 → Vec3} (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 2) Q volume := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm2 := (memLp_three_of_cube hf_m hf_3).mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)
  exact (memLp_two_iff_integrable_sq_norm hf_m).mp hm2

private lemma integrableOn_of_cube {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {f : Spacetime3 → Vec3} (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    IntegrableOn f Q volume := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact memLp_one_iff_integrable.mp
    ((memLp_three_of_cube hf_m hf_3).mono_exponent (by norm_num : (1 : ENNReal) ≤ 3))

private lemma memLp_of_cont_cs_restrict {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {p : ENNReal} {f : Spacetime3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    MemLp f p (volume.restrict Q) := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨B, _, hB⟩ := exists_bound_of_cont_cs hf hcs
  exact (memLp_top_of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall hB)).mono_exponent le_top

private lemma memLp_velGrad_entry_restrict {Q : Set Spacetime3} {G : Spacetime3 → VelGrad3}
    (hGm : AEStronglyMeasurable G (volume.restrict Q))
    (hGint : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume) (i j : Fin 3) :
    MemLp (fun z ↦ G z i j) 2 (volume.restrict Q) := by
  have hc : Continuous (fun M : VelGrad3 ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hm : AEStronglyMeasurable (fun z ↦ G z i j) (volume.restrict Q) :=
    hc.comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq hm).mpr (hGint.mono' (hm.pow 2) ?_)
  refine Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma setIntegral_prod_slice {B : Set Vec3} {E : Set ℝ} {F : Spacetime3 → ℝ}
    (hF : IntegrableOn F (B ×ˢ E) volume) :
    IntegrableOn (fun t ↦ ∫ x in B, F (x, t)) E volume ∧
    ∫ t in E, ∫ x in B, F (x, t) = ∫ z in B ×ˢ E, F z := by
  have hprod : (volume : Measure Spacetime3).restrict (B ×ˢ E) =
      (volume.restrict B).prod (volume.restrict E) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hFp : Integrable F ((volume.restrict B).prod (volume.restrict E)) := hprod ▸ hF
  exact ⟨hFp.integral_prod_right, (integral_prod_symm F hFp).symm.trans (by rw [← hprod])⟩

private lemma setIntegral_Ioo_swap {B : Set Vec3} {S : ℝ}
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioo (-S) 0) {F : Spacetime3 → ℝ}
    (hF : IntegrableOn F (B ×ˢ Ioo (-S) 0) volume) :
    IntegrableOn (fun t ↦ ∫ z in B ×ˢ Ioo (-S) t, F z) E volume ∧
    ∫ t in E, ∫ z in B ×ˢ Ioo (-S) t, F z =
      ∫ z in B ×ˢ Ioo (-S) 0, volume.real (E ∩ Ioi z.2) * F z := by
  let Q : Set Spacetime3 := B ×ˢ Ioo (-S) 0
  let μQ : Measure Spacetime3 := volume.restrict Q
  let μE : Measure ℝ := volume.restrict E
  have hE_fin : volume E < ⊤ := (measure_mono hE_sub).trans_lt measure_Ioo_lt_top
  have _ : IsFiniteMeasure μE := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let D : Set (Spacetime3 × ℝ) := {p | p.1.2 < p.2}
  have hD : MeasurableSet D :=
    (isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).measurableSet
  have hg : Integrable (D.indicator fun p : Spacetime3 × ℝ ↦ F p.1) (μQ.prod μE) :=
    (hF.comp_fst μE).indicator hD
  have hslice_eq : ∀ t ∈ E,
      (∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ) =
        ∫ z in B ×ˢ Ioo (-S) t, F z := by
    intro t ht
    have ht_lt : t < 0 := (hE_sub ht).2
    let Ht : Set Spacetime3 := {z | z.2 < t}
    have hHt : MeasurableSet Ht := (isOpen_lt continuous_snd continuous_const).measurableSet
    have hind : (fun z : Spacetime3 ↦ D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t)) =
        Ht.indicator F := by
      ext z; by_cases hz : z.2 < t <;> simp [D, Ht, hz]
    rw [hind, integral_indicator hHt, Measure.restrict_restrict hHt]
    have hcap : Ht ∩ Q = B ×ˢ Ioo (-S) t := by
      ext z; constructor
      · rintro ⟨h1, hx, h2, _⟩; exact ⟨hx, h2, h1⟩
      · rintro ⟨hx, h2, h1⟩; exact ⟨h1, hx, h2, h1.trans ht_lt⟩
    rw [hcap]
  have hinner_eq : ∀ z : Spacetime3,
      (∫ t, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μE) =
        volume.real (E ∩ Ioi z.2) * F z := by
    intro z
    have hind : (fun t : ℝ ↦ D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t)) =
        (Ioi z.2).indicator (fun _ ↦ F z) := by
      ext t; by_cases ht : z.2 < t <;> simp [D, ht]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      setIntegral_const, smul_eq_mul, inter_comm]
  have hae : (fun t ↦ ∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ) =ᵐ[μE]
      fun t ↦ ∫ z in B ×ˢ Ioo (-S) t, F z :=
    (ae_restrict_mem hE).mono fun t ht ↦ hslice_eq t ht
  refine ⟨hg.integral_prod_right.congr hae, ?_⟩
  calc ∫ t in E, ∫ z in B ×ˢ Ioo (-S) t, F z
      = ∫ t, ∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ ∂μE :=
          integral_congr_ae hae.symm
    _ = ∫ p, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) p ∂(μQ.prod μE) :=
          (integral_prod_symm _ hg).symm
    _ = ∫ z, ∫ t, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μE ∂μQ :=
          integral_prod _ hg
    _ = ∫ z in Q, volume.real (E ∩ Ioi z.2) * F z :=
          integral_congr_ae (Eventually.of_forall hinner_eq)

private lemma measurable_tail_vol {S : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Ioo (-S) 0) :
    Measurable (fun z : Spacetime3 ↦ volume.real (E ∩ Ioi z.2)) := by
  have hanti : Antitone (fun s : ℝ ↦ volume.real (E ∩ Ioi s)) := by
    intro s₁ s₂ hs
    have hfin : volume (E ∩ Ioi s₁) ≠ ⊤ :=
      ((measure_mono (inter_subset_left.trans hE_sub)).trans_lt measure_Ioo_lt_top).ne
    exact measureReal_mono (inter_subset_inter_right E (Ioi_subset_Ioi hs)) hfin
  exact hanti.measurable.comp continuous_snd.measurable

private lemma tail_vol_le {S : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Ioo (-S) 0) (z : Spacetime3) :
    volume.real (E ∩ Ioi z.2) ≤ volume.real (Ioo (-S) 0) :=
  measureReal_mono (inter_subset_left.trans hE_sub) measure_Ioo_lt_top.ne

/-! ### Weak time continuity and a.e. distributional divergence-free condition -/

section WeakTimeAndDivFree

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

/-- Weak time continuity $t \mapsto \int_{B_R} \langle v(x, t), \psi(x) \rangle\,dx$ on
$(-S, 0]$ for every smooth compactly supported $\psi : \mathbb{R}^3 \to \mathbb{R}^3$ with
$\mathrm{supp}\,\psi \subseteq B_R$. -/
theorem InvadingLimits.continuousOn_slice_pairing (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {ψ : Vec3 → Vec3}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ unitBall R) :
    ContinuousOn (fun t ↦ ∫ x in unitBall R, ⟪L.v (x, t), ψ x⟫) (Ioc (-S) 0) := by
  obtain ⟨a, ha, _, hSa2, hsub_a, _⟩ := cyl_subset_cover hR hS
  have hB_fin : volume (unitBall a) < ⊤ := by
    rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_of_cont_cs hψ_cd.continuous hψ_cs
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hT_gt : ∀ᶠ k in atTop, a ^ 2 + 1 < T (L.φ k) := hT_sub.eventually_gt_atTop (a ^ 2 + 1)
  have hcont_ev : ∀ᶠ k in atTop,
      ContinuousOn (fun t ↦ ∫ x in unitBall R, ⟪u (L.φ k) (x, t), ψ x⟫) (Ioc (-S) 0) := by
    refine hT_gt.mono fun k hkT ↦ ?_
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)
    exact (hsw_k.2.2.2.2.2.2.1 ψ hψ_cd hψ_cs hψ_sub).mono
      (Ioc_subset_Ioc_left (by linarith))
  have hunif : TendstoUniformlyOn (fun k t ↦ ∫ x in unitBall R, ⟪u (L.φ k) (x, t), ψ x⟫)
      (fun t ↦ ∫ x in unitBall R, ⟪L.v (x, t), ψ x⟫) atTop (Ioc (-S) 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C' : ℝ := C + 1
    have hC'_pos : 0 < C' := by linarith
    let r : ℝ := ε / (2 * C' * (volume.real (unitBall a) + 1))
    have hr_pos : 0 < r := by
      have : 0 ≤ volume.real (unitBall a) := measureReal_nonneg
      positivity
    have hl98 := L.uniform_l98 a ha (r ^ (1 / 8 : ℝ) * ε / (2 * C')) (by positivity)
    refine (hT_gt.and hl98).mono fun k ⟨hkT, hk98⟩ t ht ↦ ?_
    have ht_a : t ∈ Icc (-(a ^ 2)) 0 := ⟨by linarith [ht.1], ht.2⟩
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)
    have huk_loc : LocallyIntegrableOn (fun x ↦ u (L.φ k) (x, t)) (unitBall R) volume :=
      hsw_k.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩
    have hv_loc : LocallyIntegrableOn (fun x ↦ L.v (x, t)) (unitBall R) volume :=
      L.v_locallyIntegrableOn_slice hT_tend hsw hR hS ⟨ht.1.le, ht.2⟩
    have hu_int : IntegrableOn (fun x ↦ ⟪u (L.φ k) (x, t), ψ x⟫) (unitBall R) volume :=
      integrableOn_inner_of_locallyIntegrableOn huk_loc hψ_cd.continuous hψ_cs hψ_sub
    have hv_int : IntegrableOn (fun x ↦ ⟪L.v (x, t), ψ x⟫) (unitBall R) volume :=
      integrableOn_inner_of_locallyIntegrableOn hv_loc hψ_cd.continuous hψ_cs hψ_sub
    obtain ⟨h98_int, h98_lt⟩ := hk98 t ht_a
    have hc_int : IntegrableOn (fun _ : Vec3 ↦ r) (unitBall a) volume :=
      integrableOn_const (C := r) (hs := hB_fin.ne)
    have hdom_a : IntegrableOn
        (fun x ↦ C' * (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)))
        (unitBall a) volume :=
      (hc_int.add (h98_int.const_mul (r ^ (1 / 8 : ℝ))⁻¹)).const_mul C'
    rw [dist_comm, Real.dist_eq, ← integral_sub hu_int hv_int]
    have hpt : ∀ x : Vec3, ‖⟪u (L.φ k) (x, t), ψ x⟫ - ⟪L.v (x, t), ψ x⟫‖ ≤
        C' * (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) := by
      intro x
      rw [Real.norm_eq_abs, ← inner_sub_left]
      calc |⟪u (L.φ k) (x, t) - L.v (x, t), ψ x⟫|
          ≤ ‖u (L.φ k) (x, t) - L.v (x, t)‖ * ‖ψ x‖ := abs_real_inner_le_norm _ _
        _ ≤ (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) * C' :=
            mul_le_mul (le_add_rpow_nine_eighths (norm_nonneg _) hr_pos)
              ((hC x).trans (by dsimp [C']; linarith)) (norm_nonneg _) (by positivity)
        _ = C' * (r + (r ^ (1 / 8 : ℝ))⁻¹ *
              ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) := mul_comm _ _
    have hbd : |∫ x in unitBall R, (⟪u (L.φ k) (x, t), ψ x⟫ - ⟪L.v (x, t), ψ x⟫)| ≤
        C' * (volume.real (unitBall a) * r +
          (r ^ (1 / 8 : ℝ))⁻¹ *
            ∫ x in unitBall a, ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hu_int.sub hv_int).norm (hdom_a.mono_set hsub_a) hpt).trans ?_
      refine (setIntegral_mono_set hdom_a
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hsub_a)).trans_eq ?_
      rw [integral_const_mul, integral_add hc_int (h98_int.const_mul _), setIntegral_const,
        smul_eq_mul, integral_const_mul]
    have h1 : C' * (volume.real (unitBall a) * r) ≤ ε / 2 := by
      have hpos : 0 < volume.real (unitBall a) + 1 := by
        linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := unitBall a)]
      dsimp [r]
      have heq : C' * (volume.real (unitBall a) *
            (ε / (2 * C' * (volume.real (unitBall a) + 1)))) =
          (ε / 2) * (volume.real (unitBall a) / (volume.real (unitBall a) + 1)) := by
        field_simp [hC'_pos.ne', hpos.ne']
      rw [heq]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
        (half_pos hε).le).trans_eq (mul_one _)
    have h2 : C' * ((r ^ (1 / 8 : ℝ))⁻¹ *
        ∫ x in unitBall a, ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) < ε / 2 := by
      have hr8 : 0 < r ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hr_pos _
      calc C' * ((r ^ (1 / 8 : ℝ))⁻¹ *
              ∫ x in unitBall a, ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
          < C' * ((r ^ (1 / 8 : ℝ))⁻¹ * (r ^ (1 / 8 : ℝ) * ε / (2 * C'))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h98_lt (inv_pos.mpr hr8)) hC'_pos
        _ = ε / 2 := by field_simp [hC'_pos.ne', hr8.ne']
    linarith [hbd, mul_add C' (volume.real (unitBall a) * r)
      ((r ^ (1 / 8 : ℝ))⁻¹ *
        ∫ x in unitBall a, ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))]
  exact hunif.continuousOn hcont_ev.frequently

/-- Almost-everywhere distributional divergence-free condition on $B_R$ for $t \in (-S, 0)$. -/
theorem InvadingLimits.ae_isDistributionalDivFreeOn (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    ∀ᵐ t ∂volume.restrict (Ioo (-S) 0),
      IsDistributionalDivFreeOn (unitBall R) (fun x ↦ L.v (x, t)) := by
  obtain ⟨a, ha, _, hSa2, hsub_a, _⟩ := cyl_subset_cover hR hS
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hT_sub.eventually_gt_atTop (a ^ 2 + 1))
  have hdiv_k : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (-S) 0),
      IsDistributionalDivFreeOn (unitBall R) (fun x ↦ u (L.φ (k + K₀)) (x, t)) := fun k ↦ by
    have hkT : a ^ 2 + 1 < T (L.φ (k + K₀)) := hK₀ (k + K₀) (by omega)
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (k + K₀)))).2 R hR)
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by linarith)) hsw_k.2.2.2.2.2.2.2.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hdiv_k] with t ht hdiv_t
  have ht_a : t ∈ Icc (-(a ^ 2)) 0 := ⟨by linarith [ht.1], ht.2.le⟩
  refine isDistributionalDivFreeOn_iff.mpr
    ⟨L.v_locallyIntegrableOn_slice hT_tend hsw hR hS ⟨ht.1.le, ht.2.le⟩,
      fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
  have hgrad_cont : Continuous (∇ φ) := continuous_gradient_slice hφ
  have hgrad_cs : HasCompactSupport (∇ φ) :=
    hφ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ)
  have hgrad_sub : tsupport (∇ φ) ⊆ unitBall R := (tsupport_gradient_subset φ).trans hφ_sub
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_of_cont_cs hgrad_cont hgrad_cs
  obtain ⟨hl1_ev, hl1_tend⟩ := L.tendsto_slice_l1 ha ht_a
  have hl1_ev' := (tendsto_add_atTop_nat K₀).eventually hl1_ev
  have hl1_tend' := hl1_tend.comp (tendsto_add_atTop_nat K₀)
  have hv_int : IntegrableOn (fun x ↦ ⟪L.v (x, t), ∇ φ x⟫) (unitBall R) volume :=
    integrableOn_inner_of_locallyIntegrableOn
      (L.v_locallyIntegrableOn_slice hT_tend hsw hR hS ⟨ht.1.le, ht.2.le⟩)
      hgrad_cont hgrad_cs hgrad_sub
  have htend_zero : Tendsto (fun k ↦ ∫ x in unitBall R, ⟪u (L.φ (k + K₀)) (x, t), ∇ φ x⟫)
      atTop (𝓝 (∫ x in unitBall R, ⟪L.v (x, t), ∇ φ x⟫)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hl1_tend'.const_mul C)
    refine hl1_ev'.mono fun k hl1_k ↦ ?_
    have hu_int : IntegrableOn (fun x ↦ ⟪u (L.φ (k + K₀)) (x, t), ∇ φ x⟫) (unitBall R) volume :=
      integrableOn_inner_of_locallyIntegrableOn (isDistributionalDivFreeOn_iff.mp (hdiv_t k)).1
        hgrad_cont hgrad_cs hgrad_sub
    rw [← integral_sub hu_int hv_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hu_int.sub hv_int).norm ((hl1_k.mono_set hsub_a).const_mul C) fun x ↦ ?_)
      |>.trans ?_
    · rw [Real.norm_eq_abs, Pi.sub_apply, ← inner_sub_left, mul_comm C]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hl1_k
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_a)) hC_nn
  have hconst : Tendsto (fun k ↦ ∫ x in unitBall R, ⟪u (L.φ (k + K₀)) (x, t), ∇ φ x⟫)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦
      ((isDistributionalDivFreeOn_iff.mp (hdiv_t k)).2 φ hφ hφ_cs hφ_sub).symm
  exact tendsto_nhds_unique htend_zero hconst

end WeakTimeAndDivFree

/-! ### Distributional momentum equation on $B_R \times (-S, 0)$ -/

section MomentumLimit

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

private lemma integrableOn_momentum_terms {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_m : AEStronglyMeasurable G (volume.restrict Q))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {ψ : Spacetime3 → Vec3} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IntegrableOn (fun z ↦ -⟪w z, timeDerivSpacetime ψ z⟫) Q volume ∧
    IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) Q volume ∧
    IntegrableOn (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) Q volume ∧
    IntegrableOn (fun z ↦ p z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) Q volume := by
  have hw1 := integrableOn_of_cube hQ_fin hw_m hw_3
  have hw2 := integrableOn_norm_sq_of_cube hQ_fin hw_m hw_3
  have hdt_cd : ContDiff ℝ ∞ (timeDerivSpacetime ψ) := contDiff_deriv_time hψ_cd
  have hdt_cs : HasCompactSupport (timeDerivSpacetime ψ) := hasCompactSupport_deriv_time hψ_cs
  obtain ⟨Bdt, _, hBdt⟩ := exists_bound_of_cont_cs hdt_cd.continuous hdt_cs
  have ht1 : IntegrableOn (fun z ↦ -⟪w z, timeDerivSpacetime ψ z⟫) Q volume := by
    refine ((hw1.norm.const_mul Bdt).mono' (hw_m.inner hdt_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)).neg
    rw [Real.norm_eq_abs, mul_comm Bdt]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hBdt z) (norm_nonneg _))
  have ht2 : IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) Q volume := by
    have heq : (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, G z i j * spatialVelGrad ψ z i j :=
      funext fun z ↦ velGradPairing_apply _ _
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact (memLp_velGrad_entry_restrict hG_m hG_int i j).integrable_mul
      (memLp_of_cont_cs_restrict hQ_fin (p := 2)
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
  have ht3 : IntegrableOn (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) Q volume := by
    have heq : (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, w z i * w z j * spatialVelGrad ψ z i j :=
      funext fun z ↦ convPairing_apply _ _
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    obtain ⟨Bij, _, hBij⟩ := exists_bound_of_cont_cs
      (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
      (hasCompactSupport_spatialVelGrad_entry hψ_cs i j)
    have hmi := (proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m
    have hmj := (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m
    have hmc : AEStronglyMeasurable (fun z ↦ spatialVelGrad ψ z i j) (volume.restrict Q) :=
      (contDiff_spatialVelGrad_entry hψ_cd i j).continuous.aestronglyMeasurable
    refine (hw2.const_mul Bij).mono' ((hmi.mul hmj).mul hmc) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hi : |w z i| ≤ ‖w z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w z) i
    have hj : |w z j| ≤ ‖w z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w z) j
    have hsq : |w z i| * |w z j| ≤ ‖w z‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    have hbij : |spatialVelGrad ψ z i j| ≤ Bij := by
      simpa only [Real.norm_eq_abs] using hBij z
    exact (mul_le_mul hsq hbij (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ Bij)
  have ht4 : IntegrableOn (fun z ↦ p z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) Q volume := by
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hiff := integrable_norm_rpow_iff hp_m
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at hiff
    have hp_lp : MemLp p (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Q) :=
      hiff.mp (by simp only [Real.norm_eq_abs]; exact hp_int)
    have hdiv_lp : MemLp (fun z ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1)
        (ENNReal.ofReal (3 : ℝ)) (volume.restrict Q) :=
      memLp_of_cont_cs_restrict hQ_fin (contDiff_spatialDiv_spacetime hψ_cd).continuous
        (hasCompactSupport_spatialDiv_spacetime hψ_cs)
    exact PaperLib.Analysis.Normed.Lp.integrable_mul_of_memLp_holderConjugate hpq hp_lp hdiv_lp
  exact ⟨ht1, ht2, ht3, ht4⟩

/-- Distributional Navier–Stokes momentum equation for `(L.v, L.H, L.π')` on
$B_R \times (-S, 0)$. -/
theorem InvadingLimits.isDistributionalMomentumOn (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    IsDistributionalMomentumOn (unitBall R) (-S) 0 L.v L.H L.π' := by
  intro ψ hψ_cd hψ_cs hψ_sub
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, _⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  obtain ⟨hvt1, hvt2, hvt3, hvt4⟩ := integrableOn_momentum_terms hQ_fin
    (L.v_meas R hR S hS) hv3 (L.H_meas R hR S hS) (L.H_int R hR S hS)
    (L.π'_meas R hR S hS) (L.π'_int R hR S hS) hψ_cd hψ_cs
  refine ⟨((hvt1.add hvt2).sub hvt3).sub hvt4, ?_⟩
  have hdt_cd : ContDiff ℝ ∞ (timeDerivSpacetime ψ) := contDiff_deriv_time hψ_cd
  have hdt_cs : HasCompactSupport (timeDerivSpacetime ψ) := hasCompactSupport_deriv_time hψ_cs
  obtain ⟨Bdt, hBdt_nn, hBdt⟩ := exists_bound_of_cont_cs hdt_cd.continuous hdt_cs
  have htend1 : Tendsto (fun k ↦ ∫ z in Q, -⟪u (L.φ k) z, timeDerivSpacetime ψ z⟫) atTop
      (𝓝 (∫ z in Q, -⟪L.v z, timeDerivSpacetime ψ z⟫)) := by
    have h := (L.tendsto_setIntegral_weighted_inner_cyl hT_tend hsw hbdd hR hS hBdt_nn
      hdt_cd.continuous.aestronglyMeasurable hBdt).neg
    simpa only [integral_neg] using h
  have htend2 : Tendsto (fun k ↦ ∫ z in Q, velGradPairing (L.G (L.φ k) z) (spatialVelGrad ψ z))
      atTop (𝓝 (∫ z in Q, velGradPairing (L.H z) (spatialVelGrad ψ z))) := by
    have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
    have hterm : ∀ i j : Fin 3,
        Tendsto (fun k ↦ ∫ z in Q, L.G (L.φ k) z i j * spatialVelGrad ψ z i j) atTop
          (𝓝 (∫ z in Q, L.H z i j * spatialVelGrad ψ z i j)) := fun i j ↦
      L.G_weak R hR S hS i j _ (memLp_of_cont_cs_restrict hQ_fin
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hlim_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in Q, L.H z i j * spatialVelGrad ψ z i j) =
        ∫ z in Q, velGradPairing (L.H z) (spatialVelGrad ψ z) := by
      have hint : ∀ i j : Fin 3,
          IntegrableOn (fun z ↦ L.H z i j * spatialVelGrad ψ z i j) Q volume := fun i j ↦
        (memLp_velGrad_entry_restrict (L.H_meas R hR S hS) (L.H_int R hR S hS) i j).integrable_mul
          (memLp_of_cont_cs_restrict hQ_fin (p := 2)
            (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
            (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
      rw [show (fun z ↦ velGradPairing (L.H z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, L.H z i j * spatialVelGrad ψ z i j from
        funext fun z ↦ velGradPairing_apply _ _]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    rw [hlim_eq] at hsum
    refine hsum.congr' ((hT_sub.eventually_gt_atTop (S + 1)).mono fun k hkT ↦ ?_)
    have hGk := L.global_G (L.φ k) R hR
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ k)) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    have hint : ∀ i j : Fin 3,
        IntegrableOn (fun z ↦ L.G (L.φ k) z i j * spatialVelGrad ψ z i j) Q volume := fun i j ↦
      (memLp_velGrad_entry_restrict
        (hGk.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl))
        (hGk.2.2.1.mono_set hsub_k) i j).integrable_mul
        (memLp_of_cont_cs_restrict hQ_fin (p := 2)
          (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
          (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
    dsimp only
    rw [show (fun z ↦ velGradPairing (L.G (L.φ k) z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, L.G (L.φ k) z i j * spatialVelGrad ψ z i j from
      funext fun z ↦ velGradPairing_apply _ _]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
  have htend3 : Tendsto (fun k ↦ ∫ z in Q, convPairing (u (L.φ k) z) (spatialVelGrad ψ z))
      atTop (𝓝 (∫ z in Q, convPairing (L.v z) (spatialVelGrad ψ z))) := by
    have hterm : ∀ i j : Fin 3,
        Tendsto (fun k ↦ ∫ z in Q, u (L.φ k) z i * u (L.φ k) z j * spatialVelGrad ψ z i j) atTop
          (𝓝 (∫ z in Q, L.v z i * L.v z j * spatialVelGrad ψ z i j)) := fun i j ↦ by
      obtain ⟨Bij, hBij_nn, hBij⟩ := exists_bound_of_cont_cs
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j)
      exact L.tendsto_setIntegral_weighted_mul_entry_cyl hT_tend hsw hbdd hR hS i j hBij_nn
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous.aestronglyMeasurable
        fun z ↦ by simpa only [Real.norm_eq_abs] using hBij z
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hcoord_int : ∀ {w : Spacetime3 → Vec3},
        AEStronglyMeasurable w (volume.restrict Q) →
        IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume →
        ∀ i j : Fin 3,
          IntegrableOn (fun z ↦ w z i * w z j * spatialVelGrad ψ z i j) Q volume := by
      intro w hwm hw3 i j
      obtain ⟨Bij, _, hBij⟩ := exists_bound_of_cont_cs
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j)
      have hmi := (proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hwm
      have hmj := (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hwm
      have hmc : AEStronglyMeasurable (fun z ↦ spatialVelGrad ψ z i j) (volume.restrict Q) :=
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous.aestronglyMeasurable
      refine ((integrableOn_norm_sq_of_cube hQ_fin hwm hw3).const_mul Bij).mono'
        ((hmi.mul hmj).mul hmc) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hi : |w z i| ≤ ‖w z‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w z) i
      have hj : |w z j| ≤ ‖w z‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w z) j
      have hsq : |w z i| * |w z j| ≤ ‖w z‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul hsq (by simpa only [Real.norm_eq_abs] using hBij z)
        (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ Bij)
    have hlim_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in Q, L.v z i * L.v z j * spatialVelGrad ψ z i j)
        = ∫ z in Q, convPairing (L.v z) (spatialVelGrad ψ z) := by
      rw [show (fun z ↦ convPairing (L.v z) (spatialVelGrad ψ z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, L.v z i * L.v z j * spatialVelGrad ψ z i j from
        funext fun z ↦ convPairing_apply _ _]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hcoord_int (L.v_meas R hR S hS) hv3 i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum _ fun j _ ↦ hcoord_int (L.v_meas R hR S hS) hv3 i j).symm
    rw [hlim_eq] at hsum
    refine hsum.congr' (hu_ev.mono fun k ⟨huk_m, huk_3, _⟩ ↦ ?_)
    dsimp only
    rw [show (fun z ↦ convPairing (u (L.φ k) z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, u (L.φ k) z i * u (L.φ k) z j * spatialVelGrad ψ z i j from
      funext fun z ↦ convPairing_apply _ _]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hcoord_int huk_m huk_3 i j]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ hcoord_int huk_m huk_3 i j).symm
  have htend4 : Tendsto (fun k ↦ ∫ z in Q, π (L.φ k) z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1)
      atTop (𝓝 (∫ z in Q, L.π' z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1)) :=
    L.π_weak R hR S hS _ (memLp_of_cont_cs_restrict hQ_fin
      (contDiff_spatialDiv_spacetime hψ_cd).continuous
      (hasCompactSupport_spatialDiv_spacetime hψ_cs))
  have htend_sum := ((htend1.add htend2).sub htend3).sub htend4
  have hlim_sum :
      (∫ z in Q, -⟪L.v z, timeDerivSpacetime ψ z⟫) +
        (∫ z in Q, velGradPairing (L.H z) (spatialVelGrad ψ z)) -
        (∫ z in Q, convPairing (L.v z) (spatialVelGrad ψ z)) -
        (∫ z in Q, L.π' z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
      ∫ z in Q, (-⟪L.v z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (L.H z) (spatialVelGrad ψ z) -
        convPairing (L.v z) (spatialVelGrad ψ z) -
        L.π' z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) := by
    have h12 : IntegrableOn (fun z ↦ -⟪L.v z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (L.H z) (spatialVelGrad ψ z)) Q volume := hvt1.add hvt2
    have h123 : IntegrableOn (fun z ↦ -⟪L.v z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (L.H z) (spatialVelGrad ψ z) -
        convPairing (L.v z) (spatialVelGrad ψ z)) Q volume := h12.sub hvt3
    rw [← integral_add hvt1 hvt2, ← integral_sub h12 hvt3, ← integral_sub h123 hvt4]
  rw [hlim_sum] at htend_sum
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hev_zero : ∀ᶠ k in atTop,
      (∫ z in Q, -⟪u (L.φ k) z, timeDerivSpacetime ψ z⟫) +
        (∫ z in Q, velGradPairing (L.G (L.φ k) z) (spatialVelGrad ψ z)) -
        (∫ z in Q, convPairing (u (L.φ k) z) (spatialVelGrad ψ z)) -
        (∫ z in Q, π (L.φ k) z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = 0 := by
    refine ((hT_sub.eventually_gt_atTop (S + 1)).and hu_ev).mono
      fun k ⟨hkT, huk_m, huk_3, _⟩ ↦ ?_
    have hGk := L.global_G (L.φ k) R hR
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ k)) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)
    obtain ⟨ht1, ht2, ht3, ht4⟩ := integrableOn_momentum_terms hQ_fin huk_m huk_3
      (hGk.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl)) (hGk.2.2.1.mono_set hsub_k)
      (hsw_k.2.2.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl))
      (hsw_k.2.2.2.2.1.mono_set hsub_k) hψ_cd hψ_cs
    have h12 : IntegrableOn (fun z ↦ -⟪u (L.φ k) z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (L.G (L.φ k) z) (spatialVelGrad ψ z)) Q volume := ht1.add ht2
    have h123 : IntegrableOn (fun z ↦ -⟪u (L.φ k) z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (L.G (L.φ k) z) (spatialVelGrad ψ z) -
        convPairing (u (L.φ k) z) (spatialVelGrad ψ z)) Q volume := h12.sub ht3
    rw [← integral_add ht1 ht2, ← integral_sub h12 ht3, ← integral_sub h123 ht4]
    have hmom_k := (hGk.2.2.2.1 ψ hψ_cd hψ_cs (hψ_sub.trans hsub_k)).2
    have hQk_meas : MeasurableSet (unitBall R ×ˢ Ioo (-T (L.φ k)) 0) :=
      (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
    refine (setIntegral_subset_eq_of_sdiff_zero hQ_meas hQk_meas hsub_k fun z hz ↦ ?_).trans hmom_k
    have hnot : z ∉ tsupport ψ := fun hm ↦ hz.2 (hψ_sub hm)
    have hdt0 : timeDerivSpacetime ψ z = 0 := deriv_time_eq_zero_of_notMem_tsupport hnot
    have hvg0 : spatialVelGrad ψ z = 0 := spatialVelGrad_eq_zero_of_notMem_tsupport hnot
    have hdv0 : spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 :=
      spatialDiv_spacetime_eq_zero_of_notMem_tsupport hnot
    rw [hdt0, hvg0, hdv0, inner_zero_right, neg_zero, velGradPairing_apply, convPairing_apply]
    simp
  exact tendsto_nhds_unique htend_sum (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))

end MomentumLimit

/-! ### Local energy inequality and `IsAncientSuitableWeakSolution` assembly -/

section LocalEnergyAndAssembly

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

private lemma integrableOn_localEnergy_pieces {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {φ : Spacetime3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * φ z) Q volume ∧
    IntegrableOn (fun z ↦ velGradNormSq (G z) * φ z) Q volume ∧
    IntegrableOn (fun z ↦ ‖w z‖ ^ 2 *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) Q volume ∧
    IntegrableOn (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume ∧
    IntegrableOn (fun z ↦ p z * ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) Q volume := by
  have hw2 := integrableOn_norm_sq_of_cube hQ_fin hw_m hw_3
  obtain ⟨Cφ, _, hCφ⟩ := exists_bound_of_cont_cs hφ_cd.continuous hφ_cs
  have h1 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * φ z) Q volume :=
    (hw2.const_mul Cφ).mono' ((hw_m.norm.pow 2).mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖), mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z)
          (sq_nonneg _))
  have h2 : IntegrableOn (fun z ↦ velGradNormSq (G z) * φ z) Q volume :=
    (hG_int.const_mul Cφ).mono'
      (hG_int.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velGradNormSq_nonneg _), mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z)
          (velGradNormSq_nonneg _))
  have hdt_cd := contDiff_deriv_time hφ_cd
  have hdt_cs := hasCompactSupport_deriv_time hφ_cs
  have hlap_cd := contDiff_spatialLaplacian hφ_cd
  have hlap_cs := hasCompactSupport_spatialLaplacian hφ_cs
  obtain ⟨Cdt, _, hCdt⟩ := exists_bound_of_cont_cs (hdt_cd.continuous.add hlap_cd.continuous)
    (hdt_cs.add hlap_cs)
  have h3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) Q volume :=
    (hw2.const_mul Cdt).mono'
      ((hw_m.norm.pow 2).mul (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖), mul_comm Cdt]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hCdt z) (sq_nonneg _))
  have hg_cont := continuous_spatialGrad hφ_cd
  have hg_cs := hasCompactSupport_spatialGrad hφ_cs
  obtain ⟨Cg, _, hCg⟩ := exists_bound_of_cont_cs hg_cont hg_cs
  have h4 : IntegrableOn (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume :=
    (hw_3.const_mul Cg).mono'
      ((hw_m.inner hg_cont.aestronglyMeasurable).mul (hw_m.norm.pow 2))
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖)]
        calc |⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| * ‖w z‖ ^ 2
            ≤ (‖w z‖ * Cg) * ‖w z‖ ^ 2 := mul_le_mul_of_nonneg_right
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hCg z) (norm_nonneg _))) (sq_nonneg _)
          _ = Cg * ‖w z‖ ^ 3 := by ring)
  have hwg_lp3 : MemLp (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫)
      (ENNReal.ofReal (3 : ℝ)) (volume.restrict Q) := by
    have hwg_m : AEStronglyMeasurable (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫)
        (volume.restrict Q) := hw_m.inner hg_cont.aestronglyMeasurable
    have hiff := integrable_norm_rpow_iff hwg_m
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at hiff
    refine hiff.mp ?_
    refine (hw_3.const_mul (Cg ^ 3)).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).comp_aestronglyMeasurable
        (continuous_norm.comp_aestronglyMeasurable hwg_m))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| ^ 3
        ≤ (‖w z‖ * Cg) ^ 3 := pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hCg z) (norm_nonneg _))) 3
      _ = Cg ^ 3 * ‖w z‖ ^ 3 := by ring
  have h5 : IntegrableOn (fun z ↦ p z * ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) Q volume := by
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hiff := integrable_norm_rpow_iff hp_m
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at hiff
    have hp_lp : MemLp p (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Q) :=
      hiff.mp (by simp only [Real.norm_eq_abs]; exact hp_int)
    exact PaperLib.Analysis.Normed.Lp.integrable_mul_of_memLp_holderConjugate hpq hp_lp hwg_lp3
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma localEnergy_rhs_eq (w : Spacetime3 → Vec3) (p : Spacetime3 → ℝ)
    (φ : Spacetime3 → ℝ) (z : Spacetime3) :
    (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z)) =
      ‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2 +
        2 * (p z * ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by ring

private lemma localEnergy_weighted_split {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {φ : Spacetime3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    {w₁ : Spacetime3 → ℝ} {M₁ : ℝ} (hw₁_m : Measurable w₁)
    (hw₁_nn : ∀ z, 0 ≤ w₁ z) (hw₁_bd : ∀ z, w₁ z ≤ M₁) :
    ∫ z in Q, w₁ z *
      (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z)) =
      (∫ z in Q, ‖w z‖ ^ 2 * (w₁ z *
          (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) +
        (∫ z in Q, ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) +
        2 * (∫ z in Q, p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by
  obtain ⟨_, _, h3, h4, h5⟩ := integrableOn_localEnergy_pieces hQ_fin hw_m hw_3 hG_int
    hp_m hp_int hφ_cd hφ_cs
  have hmul_bdd : ∀ {f : Spacetime3 → ℝ}, IntegrableOn f Q volume →
      IntegrableOn (fun z ↦ w₁ z * f z) Q volume := fun {f} hf ↦
    (hf.norm.const_mul (max M₁ 0)).mono' (hw₁_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₁_nn z)]
        exact mul_le_mul ((hw₁_bd z).trans (le_max_left _ _)) (by rw [Real.norm_eq_abs])
          (abs_nonneg _) (le_max_right _ _))
  have ha1 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) Q volume :=
    (hmul_bdd h3).congr (Eventually.of_forall fun z ↦ by ring)
  have ha2 : IntegrableOn (fun z ↦ ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2)
      Q volume :=
    (hmul_bdd h4).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [real_inner_smul_right]; ring)
  have ha3 : IntegrableOn (fun z ↦ 2 * (p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫))
      Q volume :=
    ((hmul_bdd h5).const_mul 2).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [real_inner_smul_right]; ring)
  have h12 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) +
      ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume := ha1.add ha2
  have hpt : (fun z ↦ w₁ z *
      (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z))) =
      fun z ↦ (‖w z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) +
        ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) +
        2 * (p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := funext fun z ↦ by
    rw [localEnergy_rhs_eq, real_inner_smul_right]; ring
  rw [hpt, integral_add h12 ha3, integral_add ha1 ha2, integral_const_mul]

/-- Caffarelli–Kohn–Nirenberg local energy inequality for `(L.v, L.H, L.π')` on
$B_R \times (-S, 0]$. -/
theorem InvadingLimits.ae_localEnergy_ineq (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {φ : Spacetime3 → ℝ}
    (hφ : IsLocalEnergyCutoffOn (unitBall R) (-S) φ) :
    ∀ᵐ t ∂volume.restrict (Ioc (-S) 0),
      (∫ x in unitBall R, ‖L.v (x, t)‖ ^ 2 * φ (x, t)) +
        2 * (∫ z in unitBall R ×ˢ Ioo (-S) t, velGradNormSq (L.H z) * φ z) ≤
      ∫ z in unitBall R ×ˢ Ioo (-S) t,
        (‖L.v z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪L.v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖L.v z‖ ^ 2 + 2 * L.π' z)) := by
  obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_nn⟩ := isLocalEnergyCutoffOn_iff.mp hφ
  let B : Set Vec3 := unitBall R
  let I : Set ℝ := Ioo (-S) 0
  let Q : Set Spacetime3 := B ×ˢ I
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, _⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  obtain ⟨hv1, hv2, hv3', hv4', hv5'⟩ := integrableOn_localEnergy_pieces hQ_fin
    (L.v_meas R hR S hS) hv3 (L.H_int R hR S hS)
    (L.π'_meas R hR S hS) (L.π'_int R hR S hS) hφ_cd hφ_cs
  have hvR_int : IntegrableOn (fun z ↦
      ‖L.v z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪L.v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖L.v z‖ ^ 2 + 2 * L.π' z)) Q volume := by
    refine ((hv3'.add hv4').add (hv5'.const_mul 2)).congr (Eventually.of_forall fun z ↦ ?_)
    exact (localEnergy_rhs_eq L.v L.π' φ z).symm
  have hL1_int := (setIntegral_prod_slice hv1).1
  have hL2_int := ((setIntegral_Ioo_swap measurableSet_Ioo Subset.rfl hv2).1).const_mul 2
  have hR_int := (setIntegral_Ioo_swap measurableSet_Ioo Subset.rfl hvR_int).1
  refine ae_le_of_forall_setIntegral_le (hL1_int.add hL2_int) hR_int fun s hs _ ↦ ?_
  let E : Set ℝ := s ∩ I
  have hE : MeasurableSet E := hs.inter measurableSet_Ioo
  have hE_sub : E ⊆ I := inter_subset_right
  have hBE_sub : B ×ˢ E ⊆ Q := prod_mono Subset.rfl hE_sub
  rw [Measure.restrict_restrict hs]
  change (∫ t in E, ((∫ x in B, ‖L.v (x, t)‖ ^ 2 * φ (x, t)) +
      2 * ∫ z in B ×ˢ Ioo (-S) t, velGradNormSq (L.H z) * φ z)) ≤
    ∫ t in E, ∫ z in B ×ˢ Ioo (-S) t,
      (‖L.v z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪L.v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖L.v z‖ ^ 2 + 2 * L.π' z))
  let w₁ : Spacetime3 → ℝ := fun z ↦ volume.real (E ∩ Ioi z.2)
  let M₁ : ℝ := volume.real I
  have hw₁_m : Measurable w₁ := measurable_tail_vol hE_sub
  have hw₁_nn : ∀ z, 0 ≤ w₁ z := fun _ ↦ measureReal_nonneg
  have hw₁_bd : ∀ z, w₁ z ≤ M₁ := tail_vol_le hE_sub
  have hM₁_nn : 0 ≤ M₁ := measureReal_nonneg
  have hv_lhs1_swap := setIntegral_prod_slice (hv1.mono_set hBE_sub)
  have hv_lhs2_swap := setIntegral_Ioo_swap hE hE_sub hv2
  have hv_rhs_swap := setIntegral_Ioo_swap hE hE_sub hvR_int
  rw [integral_add hv_lhs1_swap.1 (hv_lhs2_swap.1.const_mul 2), integral_const_mul,
    hv_lhs1_swap.2, hv_lhs2_swap.2, hv_rhs_swap.2]
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hT_sub.eventually_gt_atTop (S + 1)).and hu_ev)
  let G' : ℕ → Spacetime3 → VelGrad3 := fun k ↦ L.G (L.φ (k + K₀))
  have hsub_k : ∀ k, Q ⊆ B ×ˢ Ioo (-T (L.φ (k + K₀))) 0 := fun k ↦
    prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith [(hK₀ (k + K₀) (by omega)).1]))
  have hGm : ∀ k, AEStronglyMeasurable (G' k) (volume.restrict Q) := fun k ↦
    (L.global_G (L.φ (k + K₀)) R hR).2.1.mono_measure (Measure.restrict_mono (hsub_k k) le_rfl)
  have hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G' k z)) (volume.restrict Q) := fun k ↦
    (L.global_G (L.φ (k + K₀)) R hR).2.2.1.mono_set (hsub_k k)
  have hweak : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict Q) →
      Tendsto (fun k ↦ ∫ z, G' k z i j * h z ∂volume.restrict Q) atTop
        (𝓝 (∫ z, L.H z i j * h z ∂volume.restrict Q)) := fun i j h hh ↦
    (L.G_weak R hR S hS i j h hh).comp (tendsto_add_atTop_nat K₀)
  obtain ⟨Cφ, hCφ_nn, hCφ⟩ := exists_bound_of_cont_cs hφ_cd.continuous hφ_cs
  have hdt_cd := contDiff_deriv_time hφ_cd
  have hdt_cs := hasCompactSupport_deriv_time hφ_cs
  have hlap_cd := contDiff_spatialLaplacian hφ_cd
  have hlap_cs := hasCompactSupport_spatialLaplacian hφ_cs
  obtain ⟨Cdt, hCdt_nn, hCdt⟩ := exists_bound_of_cont_cs (hdt_cd.continuous.add hlap_cd.continuous)
    (hdt_cs.add hlap_cs)
  have hg_cont := continuous_spatialGrad hφ_cd
  have hg_cs := hasCompactSupport_spatialGrad hφ_cs
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_of_cont_cs hg_cont hg_cs
  have ht_L1 : Tendsto (fun k ↦ ∫ z in B ×ˢ E, ‖u (L.φ (k + K₀)) z‖ ^ 2 * φ z) atTop
      (𝓝 (∫ z in B ×ˢ E, ‖L.v z‖ ^ 2 * φ z)) :=
    (L.tendsto_setIntegral_weighted_norm_sq_cyl hT_tend hsw hbdd hR hS hBE_sub hCφ_nn
      hφ_cd.continuous.aestronglyMeasurable fun z ↦ by
        simpa only [Real.norm_eq_abs] using hCφ z).comp (tendsto_add_atTop_nat K₀)
  have hg1_m : AEStronglyMeasurable (fun z ↦ w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) (volume.restrict Q) :=
    hw₁_m.aestronglyMeasurable.mul
      (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable
  have ht_R1 : Tendsto (fun k ↦ ∫ z in Q, ‖u (L.φ (k + K₀)) z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) atTop
      (𝓝 (∫ z in Q, ‖L.v z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)))) :=
    (L.tendsto_setIntegral_weighted_norm_sq_cyl hT_tend hsw hbdd hR hS Subset.rfl
      (mul_nonneg hM₁_nn hCdt_nn) hg1_m
      fun z ↦ by
        rw [abs_mul, abs_of_nonneg (hw₁_nn z)]
        exact mul_le_mul (hw₁_bd z)
          (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hCdt z)
          (abs_nonneg _) hM₁_nn).comp (tendsto_add_atTop_nat K₀)
  let W : Spacetime3 → Vec3 := fun z ↦ w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1
  have hW_m : AEStronglyMeasurable W (volume.restrict Q) :=
    hw₁_m.aestronglyMeasurable.smul hg_cont.aestronglyMeasurable
  have hW_bd : ∀ z, ‖W z‖ ≤ M₁ * Cg := fun z ↦ by
    dsimp only [W]; rw [norm_smul, Real.norm_of_nonneg (hw₁_nn z)]
    exact mul_le_mul (hw₁_bd z) (hCg z) (norm_nonneg _) hM₁_nn
  have ht_R2 : Tendsto (fun k ↦ ∫ z in Q, ⟪u (L.φ (k + K₀)) z, W z⟫ * ‖u (L.φ (k + K₀)) z‖ ^ 2)
      atTop (𝓝 (∫ z in Q, ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2)) :=
    (L.tendsto_setIntegral_weighted_inner_norm_sq_cyl hT_tend hsw hbdd hR hS
      (mul_nonneg hM₁_nn hCg_nn) hW_m hW_bd).comp (tendsto_add_atTop_nat K₀)
  have ht_R3 : Tendsto (fun k ↦ ∫ z in Q, π (L.φ (k + K₀)) z * ⟪u (L.φ (k + K₀)) z, W z⟫)
      atTop (𝓝 (∫ z in Q, L.π' z * ⟪L.v z, W z⟫)) :=
    (L.tendsto_setIntegral_weighted_inner_pressure_cyl hT_tend hsw hbdd hR hS
      hW_m hW_bd).comp (tendsto_add_atTop_nat K₀)
  let rhsSeq : ℕ → ℝ := fun k ↦
    (∫ z in Q, ‖u (L.φ (k + K₀)) z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) +
    (∫ z in Q, ⟪u (L.φ (k + K₀)) z, W z⟫ * ‖u (L.φ (k + K₀)) z‖ ^ 2) +
    2 * (∫ z in Q, π (L.φ (k + K₀)) z * ⟪u (L.φ (k + K₀)) z, W z⟫)
  let rhsLim : ℝ :=
    (∫ z in Q, ‖L.v z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) +
    (∫ z in Q, ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2) +
    2 * (∫ z in Q, L.π' z * ⟪L.v z, W z⟫)
  have hrhs_tend : Tendsto rhsSeq atTop (𝓝 rhsLim) :=
    (ht_R1.add ht_R2).add (ht_R3.const_mul 2)
  have hRHS_lim_eq : (∫ z in Q, w₁ z *
      (‖L.v z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪L.v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖L.v z‖ ^ 2 + 2 * L.π' z))) = rhsLim :=
    localEnergy_weighted_split hQ_fin (L.v_meas R hR S hS) hv3
      (L.H_int R hR S hS) (L.π'_meas R hR S hS) (L.π'_int R hR S hS) hφ_cd hφ_cs
      hw₁_m hw₁_nn hw₁_bd
  let aSeq : ℕ → ℝ := fun k ↦
    (rhsSeq k - ∫ z in B ×ˢ E, ‖u (L.φ (k + K₀)) z‖ ^ 2 * φ z) / 2
  have ha_tend : Tendsto aSeq atTop
      (𝓝 ((rhsLim - ∫ z in B ×ˢ E, ‖L.v z‖ ^ 2 * φ z) / 2)) :=
    (hrhs_tend.sub ht_L1).div_const 2
  have hle_k : ∀ k : ℕ,
      ∫ z in Q, (w₁ z * φ z) * velGradNormSq (G' k z) ≤ aSeq k := by
    intro k
    obtain ⟨hkT, huk_m, huk_3, _⟩ := hK₀ (k + K₀) (by omega)
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (k + K₀)))).2 R hR)
    have hπm_k := hsw_k.2.2.2.1.mono_measure (Measure.restrict_mono (hsub_k k) le_rfl)
    have hπint_k := hsw_k.2.2.2.2.1.mono_set (hsub_k k)
    obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := integrableOn_localEnergy_pieces hQ_fin huk_m huk_3
      (hGint k) hπm_k hπint_k hφ_cd hφ_cs
    have hkR_int : IntegrableOn (fun z ↦
        ‖u (L.φ (k + K₀)) z‖ ^ 2 *
            (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪u (L.φ (k + K₀)) z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
            (‖u (L.φ (k + K₀)) z‖ ^ 2 + 2 * π (L.φ (k + K₀)) z)) Q volume := by
      refine ((hk3.add hk4).add (hk5.const_mul 2)).congr (Eventually.of_forall fun z ↦ ?_)
      exact (localEnergy_rhs_eq _ _ φ z).symm
    have hφ_k : IsLocalEnergyCutoffOn (unitBall R) (-T (L.φ (k + K₀))) φ :=
      isLocalEnergyCutoffOn_iff.mpr ⟨hφ_cd, hφ_cs,
        hφ_sub.trans (prod_mono Subset.rfl (Ioi_subset_Ioi (by linarith))), hφ_nn⟩
    have hae_k := (L.global_G (L.φ (k + K₀)) R hR).2.2.2.2 φ hφ_k
    have hae_E := ae_restrict_of_ae_restrict_of_subset
      (hE_sub.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (by linarith)))) hae_k
    have hswap_l1 := setIntegral_prod_slice (hk1.mono_set hBE_sub)
    have hswap_l2 := setIntegral_Ioo_swap hE hE_sub hk2
    have hswap_r := setIntegral_Ioo_swap hE hE_sub hkR_int
    have hle_ae_E : ∀ᵐ t ∂volume.restrict E,
        (∫ x in B, ‖u (L.φ (k + K₀)) (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in B ×ˢ Ioo (-S) t, velGradNormSq (G' k z) * φ z) ≤
        ∫ z in B ×ˢ Ioo (-S) t,
          (‖u (L.φ (k + K₀)) z‖ ^ 2 *
              (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪u (L.φ (k + K₀)) z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
              (‖u (L.φ (k + K₀)) z‖ ^ 2 + 2 * π (L.φ (k + K₀)) z)) := by
      filter_upwards [ae_restrict_mem hE, hae_E] with t ht hkt
      have hB_m : MeasurableSet B := (isOpen_euclidBall 0 R).measurableSet
      have hsub_t : B ×ˢ Ioo (-S) t ⊆ B ×ˢ Ioo (-T (L.φ (k + K₀))) t :=
        prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
      have hnot_sdiff : ∀ z ∈ (B ×ˢ Ioo (-T (L.φ (k + K₀))) t) \ (B ×ˢ Ioo (-S) t),
          z ∉ tsupport φ := fun z hz hm ↦ by
        have hmem := hφ_sub hm
        exact hz.2 ⟨hz.1.1, hmem.2, hz.1.2.2⟩
      have heq_l : (∫ z in B ×ˢ Ioo (-S) t, velGradNormSq (G' k z) * φ z) =
          ∫ z in B ×ˢ Ioo (-T (L.φ (k + K₀))) t, velGradNormSq (G' k z) * φ z :=
        setIntegral_subset_eq_of_sdiff_zero (hB_m.prod measurableSet_Ioo)
          (hB_m.prod measurableSet_Ioo) hsub_t fun z hz ↦ by
            rw [image_eq_zero_of_notMem_tsupport (hnot_sdiff z hz), mul_zero]
      have heq_r : (∫ z in B ×ˢ Ioo (-S) t,
            (‖u (L.φ (k + K₀)) z‖ ^ 2 *
                (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
              ⟪u (L.φ (k + K₀)) z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
                (‖u (L.φ (k + K₀)) z‖ ^ 2 + 2 * π (L.φ (k + K₀)) z))) =
          ∫ z in B ×ˢ Ioo (-T (L.φ (k + K₀))) t,
            (‖u (L.φ (k + K₀)) z‖ ^ 2 *
                (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
              ⟪u (L.φ (k + K₀)) z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
                (‖u (L.φ (k + K₀)) z‖ ^ 2 + 2 * π (L.φ (k + K₀)) z)) :=
        setIntegral_subset_eq_of_sdiff_zero (hB_m.prod measurableSet_Ioo)
          (hB_m.prod measurableSet_Ioo) hsub_t fun z hz ↦ by
            have hnot := hnot_sdiff z hz
            rw [deriv_time_eq_zero_of_notMem_tsupport hnot,
              spatialLaplacian_eq_zero_of_notMem_tsupport hnot,
              spatialGrad_eq_zero_of_notMem_tsupport hnot]
            simp
      rw [heq_l, heq_r]; exact hkt
    have hsum_l_int : IntegrableOn (fun t ↦
        (∫ x in B, ‖u (L.φ (k + K₀)) (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in B ×ˢ Ioo (-S) t, velGradNormSq (G' k z) * φ z)) E volume :=
      hswap_l1.1.add (hswap_l2.1.const_mul 2)
    have hint_le := integral_mono_ae hsum_l_int hswap_r.1 hle_ae_E
    rw [integral_add hswap_l1.1 (hswap_l2.1.const_mul 2), integral_const_mul,
      hswap_l1.2, hswap_l2.2, hswap_r.2] at hint_le
    have hsplit_k := localEnergy_weighted_split hQ_fin huk_m huk_3 (hGint k)
      hπm_k hπint_k hφ_cd hφ_cs hw₁_m hw₁_nn hw₁_bd
    have hmul_comm : (∫ z in Q, w₁ z * (velGradNormSq (G' k z) * φ z)) =
        ∫ z in Q, (w₁ z * φ z) * velGradNormSq (G' k z) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    rw [hmul_comm] at hint_le
    dsimp only [aSeq]
    linarith [hsplit_k]
  have hw_m : AEStronglyMeasurable (fun z ↦ w₁ z * φ z) (volume.restrict Q) :=
    hw₁_m.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable
  have hw_nn : ∀ᵐ z ∂volume.restrict Q, 0 ≤ w₁ z * φ z :=
    Eventually.of_forall fun z ↦ mul_nonneg (hw₁_nn z) (hφ_nn z)
  have hw_bd : ∀ᵐ z ∂volume.restrict Q, w₁ z * φ z ≤ M₁ * Cφ :=
    Eventually.of_forall fun z ↦
      mul_le_mul (hw₁_bd z) ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCφ z))
        (hφ_nn z) hM₁_nn
  have hlsc := PaperLib.Analysis.IncompressibleNavierStokesRegularity.velGradNormSq_weighted_lsc
    hGm hGint (L.H_meas R hR S hS) (L.H_int R hR S hS)
    hweak hw_m hw_nn hw_bd ha_tend (Eventually.of_forall hle_k)
  have hmul_comm_H : (∫ z in Q, w₁ z * (velGradNormSq (L.H z) * φ z)) =
      ∫ z in Q, (w₁ z * φ z) * velGradNormSq (L.H z) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  rw [hmul_comm_H, hRHS_lim_eq]
  linarith

/-- The diagonal limit pair `(L.v, L.π')` is an ancient suitable weak solution on
$\mathbb{R}^3 \times (-\infty, 0]$. -/
theorem InvadingLimits.isAncientSuitableWeakSolution (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) :
    IsAncientSuitableWeakSolution L.v L.π' := by
  intro S hS R hR
  obtain ⟨a, ha, _, hSa2, hsub_a, _⟩ := cyl_subset_cover hR hS
  obtain ⟨M, hM_nn, hM_ev⟩ := hbdd (0, 0) le_rfl a ha
  have hA_ev : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ k)) (0, 0) a ∧
      scaledEnergyA (u (L.φ k)) (0, 0) a ≤ M := by
    refine (L.φ_mono.tendsto_atTop.eventually hM_ev).mono fun k ⟨hb, hsum⟩ ↦ ⟨hb, ?_⟩
    have hC := essScaledC_nonneg (u (L.φ k)) (0, 0) a
    have hD := essScaledD_nonneg (π (L.φ k)) (0, 0) a
    have hE := essScaledE_nonneg (u (L.φ k)) (0, 0) ha.le
    linarith
  obtain ⟨hv_bdd, hv_Ale⟩ := L.hasSliceL2BoundOn_and_scaledEnergyA_le
    (z₀ := (0, 0)) le_rfl ha hM_nn strictMono_id hA_ev
  have hv_ae_a := ae_setIntegral_ball_norm_sq_le_scaledEnergyA ha hv_bdd
  have hI_sub : Ioo (-S) 0 ⊆ Ioo ((0 : ℝ) - a ^ 2) 0 := by
    rw [zero_sub]; exact Ioo_subset_Ioo_left (by linarith)
  have hv_ae_S : ∀ᵐ t ∂volume.restrict (Ioo (-S) 0),
      MemLp (fun x ↦ L.v (x, t)) 2 (volume.restrict (unitBall R)) ∧
      (∫ x in unitBall R, ‖L.v (x, t)‖ ^ 2) ≤ a * M := by
    refine (ae_restrict_of_ae_restrict_of_subset hI_sub hv_ae_a).mono fun t ⟨hlp, hle⟩ ↦ ?_
    have hsub_ball : unitBall R ⊆ euclidBall (0 : Vec3) a := by
      rwa [← unitBall_def]
    refine ⟨hlp.mono_measure (Measure.restrict_mono hsub_ball le_rfl), ?_⟩
    have hmono : (∫ x in unitBall R, ‖L.v (x, t)‖ ^ 2) ≤
        ∫ x in euclidBall (0 : Vec3) a, ‖L.v (x, t)‖ ^ 2 :=
      setIntegral_mono_set hlp.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_ball)
    exact hmono.trans (hle.trans (mul_le_mul_of_nonneg_left hv_Ale ha.le))
  refine isSuitableWeakSolutionOn_iff.mpr
    ⟨isOpen_euclidBall 0 R, neg_lt_zero.mpr hS,
      L.v_meas R hR S hS, L.π'_meas R hR S hS, L.π'_int R hR S hS,
      fun t ht ↦ L.v_locallyIntegrableOn_slice hT_tend hsw hR hS ⟨ht.1.le, ht.2⟩,
      fun ψ hψ_cd hψ_cs hψ_sub ↦
        L.continuousOn_slice_pairing hT_tend hsw hR hS hψ_cd hψ_cs hψ_sub,
      L.ae_isDistributionalDivFreeOn hT_tend hsw hR hS,
      a * M, L.H, mul_nonneg ha.le hM_nn,
      (hv_ae_S.and (L.ae_hasWeakVelGradOn_limit hT_tend hsw hR hS)).mono
        fun t ⟨⟨hlp, hle⟩, hwg⟩ ↦ ⟨hlp, hle, hwg⟩,
      L.H_meas R hR S hS, L.H_int R hR S hS,
      L.isDistributionalMomentumOn hT_tend hsw hbdd hR hS,
      fun φ hφ ↦ L.ae_localEnergy_ineq hT_tend hsw hbdd hR hS hφ⟩

end LocalEnergyAndAssembly

end IncompressibleNavierStokes

end
