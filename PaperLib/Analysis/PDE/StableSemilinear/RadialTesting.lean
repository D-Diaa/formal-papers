module

public import PaperLib.Analysis.PDE.StableSemilinear.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Radial Testing Inequality for Classical Stable Solutions

This module establishes the **Cabré–Figalli–Ros-Oton–Serra radial testing inequality** for
classical `C²` stable solutions `u` of `-Δ u = f(u)` on an open domain
`Ω ⊆ ℝⁿ = EuclideanSpace ℝ (Fin n)` with a merely locally Lipschitz nonlinearity `f : ℝ → ℝ`.
Testing stability with `(x · ∇ u) η` via dilation difference quotients avoids requiring `u ∈ C³`
or `f ∈ C¹`, and bump mollification together with Rademacher's theorem extends the inequality
from compactly supported `C¹` cutoffs to compactly supported Lipschitz cutoffs `η`.

## Main declarations

- **Radial testing inequality**:
  `radial_testing_ineq_of_isClassicalStableSolution_contDiff`,
  `radial_testing_ineq_of_isClassicalStableSolution`.
- **Non-vacuity witness**:
  `radial_testing_ineq_witness_neg_norm_sq`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Gradient NNReal Topology

/-! ### Calculus, Measurability, and Localization Helpers -/

section Helpers

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem measurable_inner_fun {α : Type*} [MeasurableSpace α]
    {g h : α → E} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x ↦ ⟪g x, h x⟫_ℝ :=
  continuous_inner.measurable.comp (hg.prodMk hh)

private theorem hasDerivAt_one_add_smul (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) • x) x t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).const_add (1 : ℝ)).smul_const x

private theorem inner_basisFun_right (v : E) (i : Fin n) :
    ⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ = v i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private theorem gradient_mul_apply {g h : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ g y * h y) x = h x • ∇ g x + g x • ∇ h x := by
  apply (toDual ℝ E).injective; ext v
  simp only [toDual_gradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    fderiv_fun_mul hg hh]; ring

private theorem gradient_sq_apply {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ g y ^ 2) x = (2 * g x) • ∇ g x := by
  have hsq : (fun y ↦ g y ^ 2) = fun y ↦ g y * g y := by funext y; ring
  rw [hsq, gradient_mul_apply hg hg, ← add_smul, two_mul]

private theorem gradient_mul_sq_apply {g η : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hη : DifferentiableAt ℝ η x) :
    ∇ (fun y ↦ g y * η y ^ 2) x = η x ^ 2 • ∇ g x + (2 * g x * η x) • ∇ η x := by
  have hη2 : DifferentiableAt ℝ (fun y ↦ η y ^ 2) x := hη.pow 2
  rw [gradient_mul_apply hg hη2, gradient_sq_apply hη, smul_smul]; ring_nf

private theorem norm_gradient_mul_sq_sub_inner {c η : E → ℝ} {x : E}
    (hc : DifferentiableAt ℝ c x) (hη : DifferentiableAt ℝ η x) :
    ‖∇ (fun y ↦ c y * η y) x‖ ^ 2 - ⟪∇ c x, ∇ (fun y ↦ c y * η y ^ 2) x⟫_ℝ =
      c x ^ 2 * ‖∇ η x‖ ^ 2 := by
  rw [gradient_mul_apply hc hη, gradient_mul_sq_apply hc hη, norm_add_sq_real, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (∇ η x) (∇ c x), conj_trivial]
  ring

private theorem tsupport_pow_two_subset (η : E → ℝ) :
    tsupport (fun x ↦ η x ^ 2) ⊆ tsupport η :=
  tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by norm_num) η

private theorem integrableOn_indicator_const_compact {L Ω : Set E} (hL : IsCompact L) (c : ℝ) :
    IntegrableOn (L.indicator fun _ ↦ c) Ω volume :=
  ((integrable_indicator_iff hL.measurableSet).2
    (integrableOn_const hL.measure_lt_top.ne)).integrableOn

private theorem integrableOn_of_continuousOn_zero_outside {Ω : Opens E} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    IntegrableOn g Ω volume := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
  refine (integrableOn_indicator_const_compact hK (max M₀ 0)).mono'
    (hg.aestronglyMeasurable Ω.isOpen.measurableSet)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_))
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]; exact (hM₀ x hxK).trans (le_max_left _ _)
  · rw [indicator_of_notMem hxK, hzero x hxK, norm_zero]

private theorem integrableOn_norm_gradient_sq {Ω : Opens E} {ξ : E → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) :
    IntegrableOn (fun x ↦ ‖∇ ξ x‖ ^ 2) Ω volume := by
  have hsupp : HasCompactSupport (fun x ↦ ‖∇ ξ x‖ ^ 2) :=
    hξc.gradient.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp)
  exact ((hξ.continuous_gradient one_ne_zero).norm.pow 2 |>.integrable_of_hasCompactSupport
    hsupp).integrableOn

private theorem integrableOn_lowerDeriv_mul_of_compact {Ω : Opens E} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u g : E → ℝ} (hu : ContinuousOn u Ω) (hg : ContinuousOn g Ω)
    (hsupp : ∀ x, x ∉ K → g x = 0) :
    IntegrableOn (fun x ↦ lowerDeriv f (u x) * g x) Ω volume := by
  obtain ⟨ML₀, hML₀⟩ := locallyBounded_lowerDeriv_of_locallyLipschitz hf
    (hK.image_of_continuousOn (hu.mono hKΩ))
  obtain ⟨Mg₀, hMg₀⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
  have hmeas : AEStronglyMeasurable (fun x ↦ lowerDeriv f (u x) * g x)
      (volume.restrict (Ω : Set _)) :=
    (((measurable_lowerDeriv_of_locallyLipschitz hf).comp_aemeasurable
      (hu.aemeasurable Ω.isOpen.measurableSet)).aestronglyMeasurable).mul
      (hg.aestronglyMeasurable Ω.isOpen.measurableSet)
  refine (integrableOn_indicator_const_compact hK (max ML₀ 0 * max Mg₀ 0)).mono' hmeas
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_))
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hML₀ (u x) (mem_image_of_mem u hxK)).trans (le_max_left _ _))
      (by rw [← Real.norm_eq_abs]; exact (hMg₀ x hxK).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · rw [indicator_of_notMem hxK, hsupp x hxK]; simp

private theorem integral_add3 {μ : Measure E} {f g h : E → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x) + h x ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  change ∫ x, ((f + g) x + h x) ∂μ = _
  rw [integral_add (hf.add hg) hh]
  change (∫ x, (f x + g x) ∂μ) + _ = _
  rw [integral_add hf hg]

private theorem setIntegral_eq_of_zero_outside {U V : Set E} {g : E → ℝ}
    (hU : ∀ x ∉ U, g x = 0) (hV : ∀ x ∉ V, g x = 0) :
    ∫ x in U, g x = ∫ x in V, g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hU,
    setIntegral_eq_integral_of_forall_compl_eq_zero hV]

private theorem setIntegral_inner_gradient_eq_neg_mul_laplacian {Ω : Opens E} {w ψ : E → ℝ}
    (hw : ContDiffOn ℝ 2 w Ω) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    ∫ x in (Ω : Set E), ⟪∇ w x, ∇ ψ x⟫_ℝ = -∫ x in (Ω : Set E), ψ x * Δ w x := by
  obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ :=
    hψc.isCompact.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hψs
  let W : E → ℝ := fun x ↦ χ x * w x
  have hW : ContDiff ℝ 2 W := by
    simpa only [W, smul_eq_mul] using
      hw.contDiff_smul_of_tsupport_subset Ω.isOpen (hχ.of_le (by simp)).contDiffOn hχs
  have hnear : ∀ x ∈ tsupport ψ, W =ᶠ[𝓝 x] w := fun x hx ↦
    (hχ1 x hx).mono fun y hy ↦ by simp [W, hy]
  have h1 : ∀ x, ⟪∇ W x, ∇ ψ x⟫_ℝ = ⟪∇ w x, ∇ ψ x⟫_ℝ := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hnear x hx).gradient_eq]
    · simp [gradient_of_notMem_tsupport hx]
  have h2 : ∀ x, ψ x * Δ W x = ψ x * Δ w x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [(laplacian_congr_nhds (hnear x hx)).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h ↦ hx (hψs h)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)]]
  simpa only [h1, h2] using
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hW hψ hψc

private theorem gradient_comp_smul_right {g : E → ℝ} (c : ℝ) (x : E) :
    ∇ (fun y ↦ g (c • y)) x = c • ∇ g (c • x) :=
  (toDual ℝ _).injective <| by rw [toDual_gradient, map_smul, toDual_gradient, fderiv_comp_smul]

private theorem hessian_symm {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ u) x w⟫_ℝ :=
  isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt v w

private theorem gradient_inner_id_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x = ∇ u x + fderiv ℝ (∇ u) x x := by
  have hgrad := (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  apply (toDual ℝ E).injective; ext v
  have hfd : fderiv ℝ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x v =
      ⟪x, fderiv ℝ (∇ u) x v⟫_ℝ + ⟪v, ∇ u x⟫_ℝ := by
    have h := ((hasFDerivAt_id x).inner ℝ hgrad.hasFDerivAt).fderiv
    change (fderiv ℝ (fun t ↦ ⟪id t, ∇ u t⟫_ℝ) x) v = _
    rw [h]; simp [fderivInnerCLM_apply]
  rw [toDual_gradient, hfd]
  simp only [map_add, add_apply, toDual_apply_apply]
  rw [real_inner_comm v (∇ u x), hessian_symm hu x v, add_comm]

private theorem gradient_half_norm_sq_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x = fderiv ℝ (∇ u) x (∇ u x) := by
  have hgrad := (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2 / 2)
      ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x)) x := by
    refine (((hgrad.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  apply (toDual ℝ E).injective; ext v
  rw [toDual_gradient, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
  rw [hessian_symm hu (∇ u x) v]

private theorem gradient_norm_sq_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x = (2 : ℝ) • fderiv ℝ (∇ u) x (∇ u x) := by
  have heq : (fun y ↦ ‖∇ u y‖ ^ 2) = (2 : ℝ) • fun y ↦ ‖∇ u y‖ ^ 2 / 2 := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, gradient_const_smul, conj_trivial, gradient_half_norm_sq_gradient hu]

private theorem inner_gradient_gradient_inner_id_gradient {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    2 * ⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ =
      2 * ‖∇ u x‖ ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ := by
  rw [gradient_inner_id_gradient hu, gradient_norm_sq_gradient hu, inner_add_right,
    real_inner_self_eq_norm_sq, inner_smul_right, ← hessian_symm hu (∇ u x) x,
    real_inner_comm x]
  ring

private theorem integral_inner_id_gradient_mul_eq {Ω : Opens E} {g ψ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g Ω) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    ∫ x in (Ω : Set E), ⟪x, ∇ g x⟫_ℝ * ψ x =
      (-(n : ℝ) * ∫ x in (Ω : Set E), g x * ψ x) - ∫ x in (Ω : Set E), g x * ⟪x, ∇ ψ x⟫_ℝ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ :=
    hψc.isCompact.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hψs
  let G : E → ℝ := fun x ↦ χ x * g x
  have hG : ContDiff ℝ 1 G := by
    simpa only [G, smul_eq_mul] using
      hg.contDiff_smul_of_tsupport_subset Ω.isOpen (hχ.of_le (by simp)).contDiffOn hχs
  have hnear : ∀ x ∈ tsupport ψ, G =ᶠ[𝓝 x] g := fun x hx ↦
    (hχ1 x hx).mono fun y hy ↦ by simp [G, hy]
  have hi_l : ∀ i : Fin n, Integrable (fun x ↦ x i * (fderiv ℝ G x (b i) * ψ x)) volume :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hψ.continuous)).integrable_of_hasCompactSupport hψc.mul_left.mul_left
  have hi_r : ∀ i : Fin n, Integrable (fun x ↦ x i * (G x * fderiv ℝ ψ x (b i))) volume :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (hG.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left.mul_left
  have hcoord : ∀ i : Fin n, ∫ x, x i * (fderiv ℝ G x (b i) * ψ x) =
      -(∫ x, G x * ψ x) - ∫ x, x i * (G x * fderiv ℝ ψ x (b i)) := fun i ↦ by
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (hG.mul hψ)) hψc.mul_left.mul_left (b i)
    have hFderiv : ∀ x, fderiv ℝ (fun y : E ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i) y * (G y * ψ y)) x (b i) =
        (G x * ψ x + x i * (fderiv ℝ G x (b i) * ψ x)) +
          x i * (G x * fderiv ℝ ψ x (b i)) := fun x ↦ by
      have hfd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
        ((hG.differentiable one_ne_zero x).hasFDerivAt.mul
          (hψ.differentiable one_ne_zero x).hasFDerivAt)
      rw [show (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) y * (G y * ψ y)) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) * (G * ψ) from rfl, hfd.fderiv]
      have hbi : (EuclideanSpace.proj (𝕜 := ℝ) i) (b i) = 1 := by
        simp [b, EuclideanSpace.basisFun_apply]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, hbi]
      change x i * (G x * fderiv ℝ ψ x (b i) + ψ x * fderiv ℝ G x (b i)) + G x * ψ x * 1 = _
      ring
    have hi1 : Integrable (fun x ↦ G x * ψ x) volume :=
      (hG.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    simp_rw [hFderiv] at hzero; rw [integral_add3 hi1 (hi_l i) (hi_r i)] at hzero; linarith
  have hsum_eq : ∫ x, ⟪x, ∇ G x⟫_ℝ * ψ x =
      (-(n : ℝ) * ∫ x, G x * ψ x) - ∫ x, G x * ⟪x, ∇ ψ x⟫_ℝ := by
    have hL : ∀ x, ⟪x, ∇ G x⟫_ℝ * ψ x = ∑ i : Fin n, x i * (fderiv ℝ G x (b i) * ψ x) :=
      fun x ↦ by
        rw [← b.sum_inner_mul_inner x (∇ G x), Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_basisFun_right, real_inner_comm (∇ G x), inner_gradient_left]; ring
    have hR : ∀ x, G x * ⟪x, ∇ ψ x⟫_ℝ = ∑ i : Fin n, x i * (G x * fderiv ℝ ψ x (b i)) :=
      fun x ↦ by
        rw [← b.sum_inner_mul_inner x (∇ ψ x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_basisFun_right, real_inner_comm (∇ ψ x), inner_gradient_left]; ring
    simp_rw [hL, hR]
    rw [integral_finsetSum _ fun i _ ↦ hi_l i, integral_finsetSum _ fun i _ ↦ hi_r i]
    simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hS1 : ∫ x in (Ω : Set _), ⟪x, ∇ g x⟫_ℝ * ψ x = ∫ x, ⟪x, ∇ G x⟫_ℝ * ψ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; by_cases hx : x ∈ tsupport ψ
      · rw [(hnear x hx).gradient_eq]
      · simp [image_eq_zero_of_notMem_tsupport hx])
  have hS2 : ∫ x in (Ω : Set _), g x * ψ x = ∫ x, G x * ψ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; by_cases hx : x ∈ tsupport ψ
      · rw [(hnear x hx).eq_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hx])
  have hS3 : ∫ x in (Ω : Set _), g x * ⟪x, ∇ ψ x⟫_ℝ = ∫ x, G x * ⟪x, ∇ ψ x⟫_ℝ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [gradient_of_notMem_tsupport fun h ↦ hx (hψs h)]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; by_cases hx : x ∈ tsupport ψ
      · rw [(hnear x hx).eq_of_nhds]
      · simp [gradient_of_notMem_tsupport hx])
  rw [hS1, hS2, hS3]; exact hsum_eq

private theorem abs_le_of_mem_uIcc_zero {h h₀ t : ℝ} (hh : |h| ≤ h₀) (ht : t ∈ uIcc (0 : ℝ) h) :
    |t| ≤ h₀ := by
  rw [uIcc_eq_union, mem_union] at ht
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0]; exact h1.trans ((le_abs_self h).trans hh)
  · rw [abs_of_nonpos h1]; linarith [neg_le_abs h]

private theorem eventually_ne_zero_and_abs_le {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ h₀ :=
  eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem
    (Metric.closedBall_mem_nhds (0 : ℝ) hh₀) fun h hh hne ↦
      ⟨hne, by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.1 hh⟩)

private theorem mvt_div_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ φ' : ℝ → F} {h C : ℝ} (hne : h ≠ 0)
    (hdiff : ∀ t ∈ uIcc (0 : ℝ) h, HasDerivAt φ (φ' t) t)
    (hbd : ∀ t ∈ uIcc (0 : ℝ) h, ‖φ' t‖ ≤ C) :
    ‖h⁻¹ • (φ h - φ 0)‖ ≤ C := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd (convex_uIcc 0 h) left_mem_uIcc right_mem_uIcc
  simp only [sub_zero, Real.norm_eq_abs] at hmv
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hne), mul_comm]
  exact hmv

private theorem norm_grad_and_hessian_bounds {Ω : Opens E} {L : Set E} (hL : IsCompact L)
    (hLΩ : L ⊆ Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ∃ Mg MH : ℝ, 0 ≤ Mg ∧ 0 ≤ MH ∧ (∀ y ∈ L, ‖∇ u y‖ ≤ Mg) ∧
      (∀ y ∈ L, ‖fderiv ℝ (∇ u) y‖ ≤ MH) := by
  obtain ⟨Mg₀, hMg₀⟩ := hL.exists_bound_of_continuousOn fun x hx ↦
    ((hu.contDiffAt (Ω.isOpen.mem_nhds (hLΩ hx))).gradient_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨MH₀, hMH₀⟩ := hL.exists_bound_of_continuousOn fun x hx ↦
    ((hu.contDiffAt (Ω.isOpen.mem_nhds (hLΩ hx))).continuousAt_fderiv_gradient
      le_rfl).continuousWithinAt
  exact ⟨max Mg₀ 0, max MH₀ 0, le_max_right _ _, le_max_right _ _,
    fun y hy ↦ (hMg₀ y hy).trans (le_max_left _ _),
    fun y hy ↦ (hMH₀ y hy).trans (le_max_left _ _)⟩

private theorem abs_lip_div_le {f : ℝ → ℝ} {Lf : ℝ≥0} {s : Set ℝ} (hLf : LipschitzOnWith Lf f s)
    {a b h C : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hne : h ≠ 0) (hw : |(a - b) / h| ≤ C) :
    |(f a - f b) / h| ≤ (Lf : ℝ) * C := by
  have hdist := hLf.dist_le_mul a ha b hb
  rw [Real.dist_eq, Real.dist_eq] at hdist
  rw [abs_div, div_le_iff₀ (abs_pos.2 hne)]
  calc |f a - f b| ≤ (Lf : ℝ) * |a - b| := hdist
    _ = (Lf : ℝ) * |(a - b) / h| * |h| := by
        rw [abs_div, mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.2 hne)]
    _ ≤ (Lf : ℝ) * C * |h| := by gcongr

end Helpers

/-! ### Radial Testing Inequality -/

section RadialTesting

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem pohozaev_radial_identity {Ω : Opens E} {u η : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    2 * (∫ x in (Ω : Set E), (-Δ u x) * ⟪x, ∇ u x⟫_ℝ * η x ^ 2) =
      -(n - 2 : ℝ) * (∫ x in (Ω : Set E), ‖∇ u x‖ ^ 2 * η x ^ 2) -
        2 * (∫ x in (Ω : Set E), ‖∇ u x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x) +
        4 * (∫ x in (Ω : Set E), ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) := by
  let c : E → ℝ := fun x ↦ ⟪x, ∇ u x⟫_ℝ
  have hc_c1 : ContDiffOn ℝ 1 c Ω := fun x hx ↦
    (contDiffAt_id.inner ℝ ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
      (m := 1) le_rfl)).contDiffWithinAt
  have hη2_c1 : ContDiff ℝ 1 (fun x ↦ η x ^ 2) := hη.pow 2
  have hη2_supp : tsupport (fun x ↦ η x ^ 2) ⊆ Ω := (tsupport_pow_two_subset η).trans hηs
  let ψ : E → ℝ := fun x ↦ c x * η x ^ 2
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    simpa only [ψ, smul_eq_mul, mul_comm] using
      hc_c1.contDiff_smul_of_tsupport_subset Ω.isOpen hη2_c1.contDiffOn hη2_supp
  have hgreen := setIntegral_inner_gradient_eq_neg_mul_laplacian hu hψ_c1
    (hηc.comp_left (zero_pow two_ne_zero)).mul_left
    ((tsupport_mul_subset_right (f := c) (g := fun x ↦ η x ^ 2)).trans hη2_supp)
  have hlhs_eq :
      2 * (∫ x in (Ω : Set _), (-Δ u x) * ⟪x, ∇ u x⟫_ℝ * η x ^ 2) =
        2 * ∫ x in (Ω : Set _), ⟪∇ u x, ∇ ψ x⟫_ℝ := by
    rw [hgreen, ← integral_neg]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [ψ, c]; ring)
  have hgrad_ψ : ∀ x ∈ (Ω : Set _), 2 * ⟪∇ u x, ∇ ψ x⟫_ℝ =
      (2 * ‖∇ u x‖ ^ 2 * η x ^ 2 + ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ * η x ^ 2) +
        4 * (⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) := fun x hx ↦ by
    have hux := hu.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hcx := (hc_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    rw [show ψ = fun y ↦ c y * η y ^ 2 from rfl,
      gradient_mul_sq_apply hcx (hη.differentiable one_ne_zero x),
      inner_add_right, inner_smul_right, inner_smul_right]
    dsimp only [c]
    calc 2 * (η x ^ 2 * ⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ +
            2 * ⟪x, ∇ u x⟫_ℝ * η x * ⟪∇ u x, ∇ η x⟫_ℝ)
        = (2 * ⟪∇ u x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x⟫_ℝ) * η x ^ 2 +
            4 * (⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) := by ring
      _ = _ := by rw [inner_gradient_gradient_inner_id_gradient hux]; ring
  have hg_c1 : ContDiffOn ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2) Ω := fun x hx ↦
    (((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 1) le_rfl).norm_sq
      ℝ).contDiffWithinAt
  have hibp := integral_inner_id_gradient_mul_eq hg_c1 hη2_c1
    (hηc.comp_left (zero_pow two_ne_zero)) hη2_supp
  have hη2_ibp : ∫ x in (Ω : Set _), ‖∇ u x‖ ^ 2 * ⟪x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ =
      2 * ∫ x in (Ω : Set _), ‖∇ u x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [gradient_sq_apply (hη.differentiable one_ne_zero x), inner_smul_right]; ring)
  have hI1 : IntegrableOn (fun x ↦ 2 * ‖∇ u x‖ ^ 2 * η x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hηc.isCompact hηs
      ((continuousOn_const.mul hg_c1.continuousOn).mul hη2_c1.continuous.continuousOn)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI2 : IntegrableOn (fun x ↦ ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ * η x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hηc.isCompact hηs
      ((show ContinuousOn (fun x ↦ ⟪x, ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x⟫_ℝ) Ω from fun x hx ↦
        (continuousAt_id.inner (((hg_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
          (m := 0) le_rfl).continuousAt)).continuousWithinAt).mul hη2_c1.continuous.continuousOn)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI3 : IntegrableOn (fun x ↦ 4 * (⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x)) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hηc.isCompact hηs
      (fun x hx ↦ by
        have hgu := ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 0)
          (by norm_num)).continuousAt
        exact (continuousAt_const.mul (((continuousAt_id.inner hgu).mul
          (hgu.inner (hη.continuous_gradient one_ne_zero).continuousAt)).mul
            hη.continuous.continuousAt)).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hfactor1 : ∫ x in (Ω : Set _), 2 * ‖∇ u x‖ ^ 2 * η x ^ 2 =
      2 * ∫ x in (Ω : Set _), ‖∇ u x‖ ^ 2 * η x ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hlhs_eq, ← integral_const_mul, setIntegral_congr_fun Ω.isOpen.measurableSet hgrad_ψ,
    integral_add3 hI1 hI2 hI3, hibp, hη2_ibp, hfactor1, integral_const_mul]; ring

private theorem green_dilation_diff_quot {Ω : Opens E} {f : ℝ → ℝ} {u η : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x))
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω)
    {h : ℝ} (hh_ne : h ≠ 0) (hmap : ∀ x ∈ tsupport η, (1 + h) • x ∈ Ω) :
    let w : E → ℝ := fun x ↦ (u ((1 + h) • x) - u x) / h
    ∫ x in (Ω : Set E), ⟪∇ w x, ∇ (fun y ↦ w y * η y ^ 2) x⟫_ℝ =
      ∫ x in (Ω : Set E), ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h +
        (2 + h) * f (u x)) * w x * η x ^ 2 := by
  intro w
  let U : Opens E :=
    ⟨(Ω : Set _) ∩ ((fun y : E ↦ (1 + h) • y) ⁻¹' (Ω : Set _)),
      Ω.isOpen.inter (Ω.isOpen.preimage (continuous_const_smul (1 + h)))⟩
  have hUΩ : (U : Set E) ⊆ (Ω : Set E) := Set.inter_subset_left
  have hKU : tsupport η ⊆ (U : Set E) := fun x hx ↦ ⟨hηs hx, hmap x hx⟩
  have hw_c2 : ContDiffOn ℝ 2 w U :=
    ((hu.comp ((contDiff_id.const_smul (1 + h)).contDiffOn) Set.inter_subset_right).sub
      (hu.mono hUΩ)).div_const h
  have hη2_supp_U : tsupport (fun y ↦ η y ^ 2) ⊆ U := (tsupport_pow_two_subset η).trans hKU
  let ψh : E → ℝ := fun y ↦ w y * η y ^ 2
  have hψh_c1 : ContDiff ℝ 1 ψh := by
    simpa only [ψh, smul_eq_mul, mul_comm] using
      (hw_c2.of_le one_le_two).contDiff_smul_of_tsupport_subset U.isOpen
        (hη.pow 2).contDiffOn hη2_supp_U
  have hψhs_U : tsupport ψh ⊆ U := tsupport_mul_subset_right.trans hη2_supp_U
  have hgU := setIntegral_inner_gradient_eq_neg_mul_laplacian hw_c2 hψh_c1
    (hηc.comp_left (zero_pow two_ne_zero)).mul_left hψhs_U
  have hΔw : ∀ x ∈ U, -Δ w x =
      (1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h + (2 + h) * f (u x) := fun x hx ↦ by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ u ((1 + h) • y)) x :=
      (hu.contDiffAt (Ω.isOpen.mem_nhds hx.2)).comp x (contDiffAt_id.const_smul (1 + h))
    have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt (Ω.isOpen.mem_nhds hx.1)
    have hdiv : w = h⁻¹ • fun y ↦ u ((1 + h) • y) - u y := by
      funext y; simp [w, smul_eq_mul, div_eq_inv_mul]
    have hΔsub : Δ (fun y ↦ u ((1 + h) • y) - u y) x = Δ (fun y ↦ u ((1 + h) • y)) x - Δ u x :=
      h1.laplacian_sub h2
    rw [hdiv, laplacian_smul h⁻¹ (h1.sub h2), hΔsub,
      congrFun (laplacian_comp_smul_right (1 + h) u) x]
    simp only [smul_eq_mul]
    have hΔ1 : Δ u ((1 + h) • x) = -f (u ((1 + h) • x)) := by linarith [hpde _ hx.2]
    have hΔ0 : Δ u x = -f (u x) := by linarith [hpde _ hx.1]
    rw [hΔ1, hΔ0]; field_simp [hh_ne]; ring
  have hstep1 : ∫ x in (Ω : Set E), ⟪∇ w x, ∇ ψh x⟫_ℝ = ∫ x in (U : Set E), ⟪∇ w x, ∇ ψh x⟫_ℝ :=
    setIntegral_eq_of_zero_outside
      (fun x hx ↦ by
        rw [gradient_of_notMem_tsupport fun h' ↦ hx ((hψhs_U.trans hUΩ) h'), inner_zero_right])
      (fun x hx ↦ by
        rw [gradient_of_notMem_tsupport fun h' ↦ hx (hψhs_U h'), inner_zero_right])
  have hstep2 : ∫ x in (U : Set E), -(ψh x * Δ w x) =
      ∫ x in (U : Set E), ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h +
        (2 + h) * f (u x)) * w x * η x ^ 2 :=
    setIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ by
      dsimp only [ψh]
      calc -(w x * η x ^ 2 * Δ w x) = (-Δ w x) * w x * η x ^ 2 := by ring
        _ = _ := by rw [hΔw x hx]
  calc ∫ x in (Ω : Set E), ⟪∇ w x, ∇ (fun y ↦ w y * η y ^ 2) x⟫_ℝ
      = ∫ x in (U : Set E), ⟪∇ w x, ∇ ψh x⟫_ℝ := hstep1
    _ = ∫ x in (U : Set E), -(ψh x * Δ w x) := by rw [hgU, ← integral_neg]
    _ = ∫ x in (U : Set E), ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h +
          (2 + h) * f (u x)) * w x * η x ^ 2 := hstep2
    _ = ∫ x in (Ω : Set E), ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h +
          (2 + h) * f (u x)) * w x * η x ^ 2 :=
        setIntegral_eq_of_zero_outside
          (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := η) fun h' ↦ hx (hKU h')])
          (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := η) fun h' ↦ hx (hηs h')])

private theorem dilation_diff_quot_bounds_and_limits {Ω : Opens E} {K L : Set E} {u : E → ℝ}
    {R h₀ Mg MH : ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hKΩ : K ⊆ Ω) (hLΩ : L ⊆ Ω)
    (hh₀ : 0 < h₀) (hMg0 : 0 ≤ Mg) (hMH0 : 0 ≤ MH)
    (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (hseg : ∀ x ∈ K, ∀ s : ℝ, |s| ≤ h₀ → (1 + s) • x ∈ L)
    (hMg : ∀ y ∈ L, ‖∇ u y‖ ≤ Mg) (hMH : ∀ y ∈ L, ‖fderiv ℝ (∇ u) y‖ ≤ MH) :
    let w : ℝ → E → ℝ := fun h x ↦ (u ((1 + h) • x) - u x) / h
    let c : E → ℝ := fun x ↦ ⟪x, ∇ u x⟫_ℝ
    (∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K, |w h x| ≤ Mg * R) ∧
    (∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K, ‖∇ (w h) x‖ ≤ Mg + MH * R) ∧
    (∀ x ∈ Ω, Tendsto (fun h : ℝ ↦ w h x) (𝓝[≠] 0) (𝓝 (c x))) ∧
    (∀ x ∈ K, Tendsto (fun h : ℝ ↦ ∇ (w h) x) (𝓝[≠] 0) (𝓝 (∇ c x))) := by
  intro w c
  have hgrad_w_eq : ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K,
      ∇ (w h) x = ∇ u ((1 + h) • x) + h⁻¹ • (∇ u ((1 + h) • x) - ∇ u x) := fun h hh_ne hh x hx ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ u ((1 + h) • y)) x :=
      ((hu.contDiffAt (Ω.isOpen.mem_nhds (hLΩ (hseg x hx h hh)))).differentiableAt
        (by norm_num)).comp x ((differentiableAt_id).const_smul (1 + h))
    have h2 := (hu.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx))).differentiableAt (by norm_num)
    have hdiv : w h = h⁻¹ • ((fun y ↦ u ((1 + h) • y)) - u) := by
      funext y; simp [w, smul_eq_mul, div_eq_inv_mul]
    rw [hdiv, gradient_const_smul, conj_trivial, gradient_sub h1 h2, gradient_comp_smul_right,
      add_smul, one_smul, add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ hh_ne,
      one_smul, add_comm]
  refine ⟨fun h hh_ne hh x hx ↦ ?_, fun h hh_ne hh x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hbd := mvt_div_bound (φ := fun t ↦ u ((1 + t) • x))
      (φ' := fun t ↦ ⟪∇ u ((1 + t) • x), x⟫_ℝ) (C := Mg * R) hh_ne
      (fun t ht ↦ by
        have hux := (hu.contDiffAt (Ω.isOpen.mem_nhds (hLΩ (hseg x hx t
          (abs_le_of_mem_uIcc_zero hh ht))))).differentiableAt (by norm_num)
        simpa only [Function.comp_def, inner_gradient_left] using
          hux.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_one_add_smul x t))
      (fun t ht ↦ (norm_inner_le_norm _ _).trans (mul_le_mul
        (hMg _ (hseg x hx t (abs_le_of_mem_uIcc_zero hh ht))) (hKR x hx) (norm_nonneg _) hMg0))
    simpa only [w, add_zero, one_smul, smul_eq_mul, div_eq_inv_mul, Real.norm_eq_abs] using hbd
  · rw [hgrad_w_eq h hh_ne hh x hx]
    have hbd := mvt_div_bound (φ := fun t ↦ ∇ u ((1 + t) • x))
      (φ' := fun t ↦ fderiv ℝ (∇ u) ((1 + t) • x) x) (C := MH * R) hh_ne
      (fun t ht ↦ by
        have hgu := ((hu.contDiffAt (Ω.isOpen.mem_nhds (hLΩ (hseg x hx t
          (abs_le_of_mem_uIcc_zero hh ht))))).gradient_right (m := 1) le_rfl).differentiableAt
          one_ne_zero
        simpa only [Function.comp_def] using
          hgu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_one_add_smul x t))
      (fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hMH _ (hseg x hx t (abs_le_of_mem_uIcc_zero hh ht))) (hKR x hx) (norm_nonneg _) hMH0))
    simp only [add_zero, one_smul] at hbd
    exact (norm_add_le _ _).trans (add_le_add (hMg _ (hseg x hx h hh)) hbd)
  · have hux : HasFDerivAt u (fderiv ℝ u x) ((1 + (0 : ℝ)) • x) := by
      simpa only [add_zero, one_smul] using
        ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ u ((1 + t) • x)) (c x) 0 := by
      have h1 := hux.comp_hasDerivAt 0 (hasDerivAt_one_add_smul x 0)
      have hcx : fderiv ℝ u x x = c x := by
        dsimp only [c]; rw [← inner_gradient_left, real_inner_comm]
      rwa [hcx] at h1
    simpa only [w, zero_add, add_zero, one_smul, slope_def_field, smul_eq_mul,
      div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hd
  · have hux := hu.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx))
    have hgu := (hux.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h1 : Tendsto (fun h : ℝ ↦ ∇ u ((1 + h) • x)) (𝓝[≠] 0) (𝓝 (∇ u x)) :=
      hgu.continuousAt.tendsto.comp (by
        simpa only [add_zero, one_smul] using
          (hasDerivAt_one_add_smul x 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ • (∇ u ((1 + h) • x) - ∇ u x)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (∇ u) x x)) := by
      have hgu0 : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) ((1 + (0 : ℝ)) • x) := by
        simpa only [add_zero, one_smul] using hgu.hasFDerivAt
      have hd : HasDerivAt (fun t : ℝ ↦ ∇ u ((1 + t) • x)) (fderiv ℝ (∇ u) x x) 0 := by
        simpa only [Function.comp_def] using hgu0.comp_hasDerivAt 0 (hasDerivAt_one_add_smul x 0)
      simpa only [zero_add, add_zero, one_smul, slope_def_module, vsub_eq_sub] using
        hasDerivAt_iff_tendsto_slope_zero.1 hd
    rw [gradient_inner_id_gradient hux]
    exact (h1.add h2).congr' ((eventually_ne_zero_and_abs_le hh₀).mono fun h ⟨hne, hh⟩ ↦
      (hgrad_w_eq h hne hh x hx).symm)

private theorem linearized_radial_energy_eq {Ω : Opens E} {f : ℝ → ℝ} {u η : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x)) (hf : LocallyLipschitz f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    ∫ x in (Ω : Set E), ⟪∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ) x, ∇ (fun y ↦ ⟪y, ∇ u y⟫_ℝ * η y ^ 2) x⟫_ℝ =
      (∫ x in (Ω : Set E), lowerDeriv f (u x) * ⟪x, ∇ u x⟫_ℝ ^ 2 * η x ^ 2) +
        2 * ∫ x in (Ω : Set E), f (u x) * ⟪x, ∇ u x⟫_ℝ * η x ^ 2 := by
  set K := tsupport η; have hK : IsCompact K := hηc.isCompact
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hηs
  set L := cthickening δ K; have hL : IsCompact L := hK.cthickening
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left _ _)
  let h₀ : ℝ := min (1 / 2) (δ / (2 * R))
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hseg : ∀ x ∈ K, ∀ s : ℝ, |s| ≤ h₀ → (1 + s) • x ∈ L := fun x hx s hs ↦ by
    refine mem_cthickening_of_dist_le ((1 + s) • x) x δ K hx ?_
    rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖x‖ ≤ (δ / (2 * R)) * R :=
          mul_le_mul (hs.trans (min_le_right _ _)) (hKR x hx) (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp [hR_pos.ne']
      _ ≤ δ := by linarith
  obtain ⟨Mg, MH, hMg0, hMH0, hMg, hMH⟩ := norm_grad_and_hessian_bounds hL hδΩ hu
  obtain ⟨Mη, hMη0, hMη, hMgη⟩ := hη.exists_abs_le_and_norm_gradient_le hηc
  obtain ⟨Lf, hLf⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hL.image_of_continuousOn (hu.continuousOn.mono hδΩ))
  obtain ⟨Mf₀, hMf₀⟩ := hL.exists_bound_of_continuousOn
    (hf.continuous.comp_continuousOn (hu.continuousOn.mono hδΩ))
  let Mf : ℝ := max Mf₀ 0; have hMf0 : 0 ≤ Mf := le_max_right _ _
  have hMf : ∀ y ∈ L, |f (u y)| ≤ Mf := fun y hy ↦ by
    rw [← Real.norm_eq_abs]; exact (hMf₀ y hy).trans (le_max_left _ _)
  let w : ℝ → E → ℝ := fun h x ↦ (u ((1 + h) • x) - u x) / h
  let c : E → ℝ := fun x ↦ ⟪x, ∇ u x⟫_ℝ
  obtain ⟨hw_bound, hgrad_w_bound, hw_tend, hgrad_w_tend⟩ :=
    dilation_diff_quot_bounds_and_limits hu hηs hδΩ hh₀_pos hMg0 hMH0 hKR hseg hMg hMH
  have hwx_d : ∀ h : ℝ, |h| ≤ h₀ → ∀ x ∈ K, DifferentiableAt ℝ (w h) x := fun h hh x hxK ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ u ((1 + h) • y)) x :=
      ((hu.contDiffAt (Ω.isOpen.mem_nhds (hδΩ (hseg x hxK h hh)))).differentiableAt
        (by norm_num)).comp x ((differentiableAt_id).const_smul (1 + h))
    have h2 := (hu.contDiffAt (Ω.isOpen.mem_nhds (hηs hxK))).differentiableAt (by norm_num)
    have hsub : DifferentiableAt ℝ (fun y ↦ u ((1 + h) • y) - u y) x := h1.sub h2
    simpa only [w, div_eq_mul_inv] using hsub.mul_const h⁻¹
  have hlhs_tend : Tendsto (fun h : ℝ ↦ ∫ x in (Ω : Set _),
        ⟪∇ (w h) x, ∇ (fun y ↦ w h y * η y ^ 2) x⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (∫ x in (Ω : Set _), ⟪∇ c x, ∇ (fun y ↦ c y * η y ^ 2) x⟫_ℝ)) := by
    let B : ℝ := (Mg + MH * R) * ((Mg + MH * R) * Mη ^ 2 + 2 * (Mg * R) * Mη * Mη)
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ B)
      (Eventually.of_forall fun _ ↦
        (measurable_inner_fun (measurable_gradient _) (measurable_gradient _)).aestronglyMeasurable)
      ?_ (integrableOn_indicator_const_compact hK B) ?_
    · filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨hne, hh⟩
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_)
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK,
          gradient_mul_sq_apply (hwx_d h hh x hxK) (hη.differentiable one_ne_zero x)]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul (hgrad_w_bound h hne hh x hxK)
          ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by positivity))
        · rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
          exact mul_le_mul (hgrad_w_bound h hne hh x hxK)
            (pow_le_pow_left₀ (abs_nonneg _) (hMη x) 2) (by positivity) (by positivity)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hA : |w h x| * |η x| ≤ Mg * R * Mη :=
            mul_le_mul (hw_bound h hne hh x hxK) (hMη x) (abs_nonneg _) (by positivity)
          calc 2 * |w h x| * |η x| * ‖∇ η x‖ = 2 * (|w h x| * |η x|) * ‖∇ η x‖ := by ring
            _ ≤ 2 * (Mg * R * Mη) * Mη := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
                (hMgη x) (norm_nonneg _) (by positivity)
            _ = 2 * (Mg * R) * Mη * Mη := by ring
      · rw [indicator_of_notMem hxK, gradient_of_notMem_tsupport (fun h' ↦
          hxK (tsupport_pow_two_subset η (tsupport_mul_subset_right h'))),
          inner_zero_right, norm_zero]
    · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x hxΩ ↦ ?_)
      by_cases hxK : x ∈ K
      · have hcx_d : DifferentiableAt ℝ c x :=
          (contDiffAt_id.inner ℝ ((hu.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).gradient_right
            (m := 1) le_rfl)).differentiableAt one_ne_zero
        have hηx := hη.differentiable one_ne_zero x
        refine (hgrad_w_tend x hxK).inner ?_
        rw [gradient_mul_sq_apply hcx_d hηx]
        refine ((tendsto_const_nhds.smul (hgrad_w_tend x hxK)).add
          (((tendsto_const_nhds.mul (hw_tend x hxΩ)).mul tendsto_const_nhds).smul
            tendsto_const_nhds)).congr' ?_
        filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨_, hh⟩
        exact (gradient_mul_sq_apply (hwx_d h hh x hxK) hηx).symm
      · simp_rw [fun h ↦ gradient_of_notMem_tsupport (fun h' ↦
          hxK (tsupport_pow_two_subset η (tsupport_mul_subset_right (f := w h) h'))),
          gradient_of_notMem_tsupport (fun h' ↦
            hxK (tsupport_pow_two_subset η (tsupport_mul_subset_right (f := c) h'))),
          inner_zero_right]
        exact tendsto_const_nhds
  have hchain : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun h : ℝ ↦ (f (u ((1 + h) • x)) - f (u x)) / h) (𝓝[≠] 0)
        (𝓝 (lowerDeriv f (u x) * c x)) :=
    ae_tendsto_comp_div_eq_lowerDeriv_mul hf (U := fun h x ↦ u ((1 + h) • x)) (v := c)
      hw_tend fun x _ h0 ↦ by dsimp only [c]; rw [gradient_eq_zero_iff.2 h0, inner_zero_right]
  have hrhs_tend : Tendsto (fun h : ℝ ↦ ∫ x in (Ω : Set _),
        ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h + (2 + h) * f (u x)) *
          w h x * η x ^ 2) (𝓝[≠] 0)
      (𝓝 (∫ x in (Ω : Set _), (lowerDeriv f (u x) * c x + 2 * f (u x)) * c x * η x ^ 2)) := by
    let B2 : ℝ := ((9 / 4 : ℝ) * (Lf : ℝ) * (Mg * R) + (5 / 2 : ℝ) * Mf) * (Mg * R) * Mη ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ B2) ?_ ?_
      (integrableOn_indicator_const_compact hK B2) ?_
    · filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨_, hh⟩
      have hcont_s : Continuous fun y : E ↦ (1 + h) • y := continuous_const_smul (1 + h)
      let U := (Ω : Set _) ∩ ((fun y : E ↦ (1 + h) • y) ⁻¹' Ω)
      have hU : IsOpen U := Ω.isOpen.inter (Ω.isOpen.preimage hcont_s)
      have hu1 : ContinuousOn (fun x ↦ u ((1 + h) • x)) U :=
        hu.continuousOn.comp hcont_s.continuousOn (fun _ hy ↦ hy.2)
      have hu0 : ContinuousOn u U := hu.continuousOn.mono fun _ hy ↦ hy.1
      have hF : ContinuousOn (fun x ↦
          ((1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h + (2 + h) * f (u x)) * w h x) U :=
        (((continuousOn_const.mul ((hf.continuous.comp_continuousOn hu1).sub
          (hf.continuous.comp_continuousOn hu0))).div_const h).add
          (continuousOn_const.mul (hf.continuous.comp_continuousOn hu0))).mul
          ((hu1.sub hu0).div_const h)
      have hsmul := (contDiffOn_zero.2 hF).contDiff_smul_of_tsupport_subset hU
        ((hη.pow 2).of_le zero_le_one).contDiffOn
        ((tsupport_pow_two_subset η).trans fun x hx ↦ ⟨hηs hx, hδΩ (hseg x hx h hh)⟩)
      exact (hsmul.continuous.congr fun x ↦ by simp [smul_eq_mul, mul_comm]).aestronglyMeasurable
    · filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨hne, hh⟩
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_)
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hh12 := abs_le.1 (hh.trans (min_le_left _ _))
        have h1h : |(1 + h) ^ 2| ≤ 9 / 4 := by
          rw [abs_pow]
          calc |1 + h| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
            _ = 9 / 4 := by norm_num
        have hxL : x ∈ L := self_subset_cthickening K hxK
        have hLip_step := abs_lip_div_le hLf (mem_image_of_mem u (hseg x hxK h hh))
          (mem_image_of_mem u hxL) hne (hw_bound h hne hh x hxK)
        have hterm1 : |(1 + h) ^ 2 * (f (u ((1 + h) • x)) - f (u x)) / h + (2 + h) * f (u x)| ≤
            (9 / 4 : ℝ) * (Lf : ℝ) * (Mg * R) + (5 / 2 : ℝ) * Mf :=
          (abs_add_le _ _).trans (add_le_add
            (by rw [mul_div_assoc, abs_mul, mul_assoc]
                exact mul_le_mul h1h hLip_step (abs_nonneg _) (by norm_num))
            (by rw [abs_mul]
                exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hMf x hxL)
                  (abs_nonneg _) (by norm_num)))
        exact mul_le_mul
          (mul_le_mul hterm1 (hw_bound h hne hh x hxK) (abs_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) (hMη x) 2) (by positivity) (by positivity)
      · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]; simp
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hchain] with x hxΩ hfx
      have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1h : Tendsto (fun h : ℝ ↦ (1 + h) ^ 2) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
        simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2
      have h2h : Tendsto (fun h : ℝ ↦ (2 + h) * f (u x)) (𝓝[≠] 0) (𝓝 (2 * f (u x))) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := (2 : ℝ))).add h0).mul tendsto_const_nhds
      have hprod : Tendsto (fun h : ℝ ↦ (1 + h) ^ 2 * ((f (u ((1 + h) • x)) - f (u x)) / h))
          (𝓝[≠] 0) (𝓝 (lowerDeriv f (u x) * c x)) := by simpa only [one_mul] using h1h.mul hfx
      exact (((hprod.add h2h).mul (hw_tend x hxΩ)).mul tendsto_const_nhds).congr fun h ↦ by ring
  have heq : ∫ x in (Ω : Set _), ⟪∇ c x, ∇ (fun y ↦ c y * η y ^ 2) x⟫_ℝ =
      ∫ x in (Ω : Set _), (lowerDeriv f (u x) * c x + 2 * f (u x)) * c x * η x ^ 2 :=
    tendsto_nhds_unique (hlhs_tend.congr' ((eventually_ne_zero_and_abs_le hh₀_pos).mono fun h
      ⟨hne, hh⟩ ↦ green_dilation_diff_quot hu hpde hη hηc hηs hne fun x hx ↦
        hδΩ (hseg x hx h hh))) hrhs_tend
  have hI1 : IntegrableOn (fun x ↦ lowerDeriv f (u x) * (c x ^ 2 * η x ^ 2)) Ω volume :=
    integrableOn_lowerDeriv_mul_of_compact hK hηs hf hu.continuousOn
      (fun x hx ↦ (((continuousAt_id.inner ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
        (m := 0) (by norm_num)).continuousAt).pow 2).mul
          (hη.continuous.pow 2).continuousAt).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI2 : IntegrableOn (fun x ↦ 2 * (f (u x) * c x * η x ^ 2)) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ (continuousAt_const.mul ((((hf.continuous.comp_continuousOn
        hu.continuousOn).continuousAt (Ω.isOpen.mem_nhds hx)).mul (continuousAt_id.inner
          ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 0)
            (by norm_num)).continuousAt)).mul
          (hη.continuous.pow 2).continuousAt)).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [heq, show ∫ x in (Ω : Set _), (lowerDeriv f (u x) * c x + 2 * f (u x)) * c x * η x ^ 2 =
      ∫ x in (Ω : Set _), (lowerDeriv f (u x) * (c x ^ 2 * η x ^ 2) +
        2 * (f (u x) * c x * η x ^ 2)) from integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    integral_add hI1 hI2, integral_const_mul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- **Cabré–Figalli–Ros-Oton–Serra radial testing inequality (`C¹` cutoffs).**
For any classical `C²` stable solution `u` to `-Δ u = f(u)` on an open domain `Ω ⊆ ℝⁿ` with
locally Lipschitz nonlinearity `f`, and any compactly supported `C¹` cutoff `η` with
`tsupport η ⊆ Ω`,
`(n - 2) ∫ |∇ u|² η² + 2 ∫ |∇ u|² (x · ∇ η) η - 4 ∫ (x · ∇ u)(∇ u · ∇ η) η`
is bounded above by `∫ (x · ∇ u)² |∇ η|²`. -/
theorem radial_testing_ineq_of_isClassicalStableSolution_contDiff
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    (n - 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ u x‖ ^ 2 * η x ^ 2) +
        2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ u x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x) -
        4 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪x, ∇ u x⟫_ℝ ^ 2 * ‖∇ η x‖ ^ 2 := by
  let c : E → ℝ := fun x ↦ ⟪x, ∇ u x⟫_ℝ
  have hc_c1 : ContDiffOn ℝ 1 c Ω := fun x hx ↦
    (contDiffAt_id.inner ℝ ((hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right
      (m := 1) le_rfl)).contDiffWithinAt
  let ξ : E → ℝ := fun x ↦ c x * η x
  have hξ_c1 : ContDiff ℝ 1 ξ := by
    simpa only [ξ, smul_eq_mul, mul_comm] using
      hc_c1.contDiff_smul_of_tsupport_subset Ω.isOpen hη.contDiffOn hηs
  have hstab := hu.stability_of_contDiff_hasCompactSupport hf hξ_c1 hηc.mul_left
    (tsupport_mul_subset_right.trans hηs)
  have hlin := linearized_radial_energy_eq hu.contDiffOn (fun x hx ↦ hu.laplacian_eq hx) hf
    hη hηc hηs
  have hpoh := pohozaev_radial_identity hu.contDiffOn hη hηc hηs
  have hpde_int : ∫ x in (Ω : Set _), f (u x) * c x * η x ^ 2 =
      ∫ x in (Ω : Set _), (-Δ u x) * c x * η x ^ 2 :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hu.laplacian_eq hx]
  have hI_ξ := integrableOn_norm_gradient_sq (Ω := Ω) hξ_c1 hηc.mul_left
  have hI_lin : IntegrableOn (fun x ↦ ⟪∇ c x, ∇ (fun y ↦ c y * η y ^ 2) x⟫_ℝ) Ω volume := by
    have hψ_c1 : ContDiff ℝ 1 (fun y ↦ c y * η y ^ 2) := by
      simpa only [smul_eq_mul, mul_comm] using
        hc_c1.contDiff_smul_of_tsupport_subset Ω.isOpen (hη.pow 2).contDiffOn
          ((tsupport_pow_two_subset η).trans hηs)
    exact integrableOn_of_continuousOn_zero_outside hηc.isCompact hηs
      (fun x hx ↦ (((hc_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 0)
        le_rfl).continuousAt.inner
        (hψ_c1.continuous_gradient one_ne_zero).continuousAt).continuousWithinAt)
      (fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h' ↦
          hx (tsupport_pow_two_subset η (tsupport_mul_subset_right h'))])
  have hdiff_eq : (∫ x in (Ω : Set _), ‖∇ ξ x‖ ^ 2) -
      (∫ x in (Ω : Set _), ⟪∇ c x, ∇ (fun y ↦ c y * η y ^ 2) x⟫_ℝ) =
      ∫ x in (Ω : Set _), c x ^ 2 * ‖∇ η x‖ ^ 2 := by
    rw [← integral_sub hI_ξ hI_lin]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ norm_gradient_mul_sq_sub_inner
      ((hc_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
      (hη.differentiable one_ne_zero x)
  have hstab' : ∫ x in (Ω : Set _), lowerDeriv f (u x) * c x ^ 2 * η x ^ 2 ≤
      ∫ x in (Ω : Set _), ‖∇ ξ x‖ ^ 2 :=
    (le_of_eq (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [ξ]; ring))).trans hstab
  dsimp only [c] at hpde_int hdiff_eq hstab' hlin
  linarith [hstab', hlin, hpoh, hpde_int, hdiff_eq]

/-- **Cabré–Figalli–Ros-Oton–Serra radial testing inequality (Lipschitz cutoffs).**
Extends `radial_testing_ineq_of_isClassicalStableSolution_contDiff` from `C¹` to compactly
supported Lipschitz cutoffs `η` with `tsupport η ⊆ Ω` via bump mollification and Rademacher's
theorem. -/
theorem radial_testing_ineq_of_isClassicalStableSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u η : EuclideanSpace ℝ (Fin n) → ℝ} {K₀ : ℝ≥0}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    (hη : LipschitzWith K₀ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    (n - 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ u x‖ ^ 2 * η x ^ 2) +
        2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ u x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x) -
        4 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪x, ∇ u x⟫_ℝ ^ 2 * ‖∇ η x‖ ^ 2 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hηc.isCompact.exists_cthickening_subset_open Ω.isOpen hηs
  let L := cthickening δ (tsupport η); have hL : IsCompact L := hηc.isCompact.cthickening
  obtain ⟨R₀, hR₀⟩ := hL.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1; have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have hLR : ∀ x ∈ L, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left _ _)
  obtain ⟨Mg, -, hMg0, -, hMg, -⟩ := norm_grad_and_hessian_bounds hL hδΩ hu.contDiffOn
  obtain ⟨S₀, hS₀⟩ := hη.continuous.bounded_above_of_compact_support hηc
  let S : ℝ := max S₀ 0; have hS0 : 0 ≤ S := le_max_right _ _
  have hSη : ∀ x, |η x| ≤ S := fun x ↦ by
    rw [← Real.norm_eq_abs]; exact (hS₀ x).trans (le_max_left _ _)
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  have hρ_out : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hδ
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn := Eventually.of_forall fun k ↦
    (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hδ k).le
  let φ : ℕ → E → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η
  have hφ_c1 : ∀ k, ContDiff ℝ 1 (φ k) := fun k ↦
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ ((ρ k).contDiff_normed (n := 1))
      hη.continuous.locallyIntegrable
  have hφ_supp : ∀ k, tsupport (φ k) ⊆ L := fun k ↦ by
    have h1 : Function.support (φ k) ⊆ thickening (ρ k).rOut (tsupport η) :=
      (support_convolution_subset _).trans <| by
        rw [(ρ k).support_normed_eq, ← ball_add_zero]; exact add_subset_add_left (subset_tsupport η)
    have hle : (ρ k).rOut ≤ δ := by
      rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ.le (by linarith)
    exact (closure_mono h1).trans ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_mono hle _))
  have hunif : TendstoUniformly φ η atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_out hη.uniformContinuous
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgrad_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ∇ (φ k) x) atTop (𝓝 (∇ η x)) := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ fderiv ℝ (φ k) x (b i)) atTop (𝓝 (fderiv ℝ η x (b i))) := fun i ↦ by
      filter_upwards [hη.ae_tendsto_fderiv_normed_convolution_apply hρ_out hρ_ratio (b i),
        hη.ae_differentiableAt (μ := volume)] with x hx hd
      simpa only [hd.lineDeriv_eq_fderiv] using hx
    filter_upwards [ae_all_iff.2 hcoord] with x hx
    have hrep : ∀ g : E → ℝ, ∇ g x = ∑ i : Fin n, fderiv ℝ g x (b i) • b i := fun g ↦ by
      conv_lhs => rw [← b.sum_repr' (∇ g x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (∇ g x), inner_gradient_left]
    rw [hrep η]; simp_rw [hrep (φ _)]
    exact tendsto_finsetSum _ fun i _ ↦ (hx i).smul_const (b i)
  let G : ℝ := Real.sqrt n * (K₀ : ℝ); have hG0 : 0 ≤ G := by positivity
  have hgrad_bound : ∀ k x, ‖∇ (φ k) x‖ ≤ G := fun k x ↦ by
    have hsq : ‖∇ (φ k) x‖ ^ 2 ≤ (n : ℝ) * (K₀ : ℝ) ^ 2 := by
      rw [← b.sum_sq_inner_left (∇ (φ k) x)]
      calc ∑ i : Fin n, ⟪∇ (φ k) x, b i⟫_ℝ ^ 2
          ≤ ∑ _i : Fin n, (K₀ : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [inner_gradient_left]
            have hle := hη.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ k) x (b i)
            rw [b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs] at hle
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (n : ℝ) * (K₀ : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ‖∇ (φ k) x‖ = Real.sqrt (‖∇ (φ k) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((n : ℝ) * (K₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = G := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq K₀.coe_nonneg]
  have hφ_ev : ∀ᶠ k in atTop, ∀ x, |φ k x| ≤ S + 1 := by
    filter_upwards [tendstoUniformly_iff.1 hunif 1 one_pos] with k hk x
    have hd := hk x; rw [dist_comm, Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (φ k x) (η x), hSη x]
  have hDct : ∀ (F : ℕ → E → ℝ) (F₀ : E → ℝ) (C : ℝ),
      (∀ k, Measurable (F k)) →
      (∀ᶠ k in atTop, ∀ x, x ∈ L → |F k x| ≤ C) →
      (∀ k x, x ∉ L → F k x = 0) →
      (∀ᵐ x ∂volume.restrict (Ω : Set _), Tendsto (fun k ↦ F k x) atTop (𝓝 (F₀ x))) →
      Tendsto (fun k ↦ ∫ x in (Ω : Set _), F k x) atTop (𝓝 (∫ x in (Ω : Set _), F₀ x)) :=
    fun F F₀ C hm hbd hz hlim ↦ tendsto_integral_filter_of_dominated_convergence
      (L.indicator fun _ ↦ C) (Eventually.of_forall fun k ↦ (hm k).aestronglyMeasurable)
      (hbd.mono fun k hk ↦ (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ by
        by_cases hxL : x ∈ L
        · rw [indicator_of_mem hxL, Real.norm_eq_abs]; exact hk x hxL
        · rw [indicator_of_notMem hxL, hz k x hxL, norm_zero]))
      (integrableOn_indicator_const_compact hL C) hlim
  have hT1 := hDct (fun k x ↦ ‖∇ u x‖ ^ 2 * φ k x ^ 2) (fun x ↦ ‖∇ u x‖ ^ 2 * η x ^ 2)
    (Mg ^ 2 * (S + 1) ^ 2)
    (fun k ↦ ((measurable_gradient u).norm.pow_const 2).mul
      ((hφ_c1 k).continuous.measurable.pow_const 2))
    (hφ_ev.mono fun k hk x hxL ↦ by
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMg x hxL) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hk x) 2) (by positivity) (by positivity))
    (fun k x hxL ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxL (hφ_supp k h)])
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦
      tendsto_const_nhds.mul ((hunif.tendsto_at x).pow 2)))
  have hT2 := hDct (fun k x ↦ ‖∇ u x‖ ^ 2 * ⟪x, ∇ (φ k) x⟫_ℝ * φ k x)
    (fun x ↦ ‖∇ u x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x) (Mg ^ 2 * (R * G) * (S + 1))
    (fun k ↦ (((measurable_gradient u).norm.pow_const 2).mul
      (measurable_inner_fun measurable_id (measurable_gradient (φ k)))).mul
      (hφ_c1 k).continuous.measurable)
    (hφ_ev.mono fun k hk x hxL ↦ by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
      have h1 : |⟪x, ∇ (φ k) x⟫_ℝ| ≤ R * G := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm x _).trans
          (mul_le_mul (hLR x hxL) (hgrad_bound k x) (norm_nonneg _) hR0)
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMg x hxL) 2) h1
        (abs_nonneg _) (by positivity)) (hk x) (abs_nonneg _) (by positivity))
    (fun k x hxL ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxL (hφ_supp k h)])
    ((ae_restrict_of_ae hgrad_ae).mono fun x hx ↦
      (tendsto_const_nhds.mul (tendsto_const_nhds.inner hx)).mul (hunif.tendsto_at x))
  have hT3 := hDct (fun k x ↦ ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ (φ k) x⟫_ℝ * φ k x)
    (fun x ↦ ⟪x, ∇ u x⟫_ℝ * ⟪∇ u x, ∇ η x⟫_ℝ * η x) ((R * Mg) * (Mg * G) * (S + 1))
    (fun k ↦ ((measurable_inner_fun measurable_id (measurable_gradient u)).mul
      (measurable_inner_fun (measurable_gradient u) (measurable_gradient (φ k)))).mul
      (hφ_c1 k).continuous.measurable)
    (hφ_ev.mono fun k hk x hxL ↦ by
      rw [abs_mul, abs_mul]
      have h1 : |⟪x, ∇ u x⟫_ℝ| ≤ R * Mg := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm x _).trans
          (mul_le_mul (hLR x hxL) (hMg x hxL) (norm_nonneg _) hR0)
      have h2 : |⟪∇ u x, ∇ (φ k) x⟫_ℝ| ≤ Mg * G := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm (∇ u x) _).trans
          (mul_le_mul (hMg x hxL) (hgrad_bound k x) (norm_nonneg _) hMg0)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        (hk x) (abs_nonneg _) (by positivity))
    (fun k x hxL ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxL (hφ_supp k h)])
    ((ae_restrict_of_ae hgrad_ae).mono fun x hx ↦
      (tendsto_const_nhds.mul (tendsto_const_nhds.inner hx)).mul (hunif.tendsto_at x))
  have hT4 := hDct (fun k x ↦ ⟪x, ∇ u x⟫_ℝ ^ 2 * ‖∇ (φ k) x‖ ^ 2)
    (fun x ↦ ⟪x, ∇ u x⟫_ℝ ^ 2 * ‖∇ η x‖ ^ 2) ((R * Mg) ^ 2 * G ^ 2)
    (fun k ↦ ((measurable_inner_fun measurable_id (measurable_gradient u)).pow_const 2).mul
      ((measurable_gradient (φ k)).norm.pow_const 2))
    (Eventually.of_forall fun k x hxL ↦ by
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (norm_nonneg _)]
      have h1 : |⟪x, ∇ u x⟫_ℝ| ≤ R * Mg := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm x _).trans
          (mul_le_mul (hLR x hxL) (hMg x hxL) (norm_nonneg _) hR0)
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bound k x) 2) (by positivity) (by positivity))
    (fun k x hxL ↦ by simp [gradient_of_notMem_tsupport fun h ↦ hxL (hφ_supp k h)])
    ((ae_restrict_of_ae hgrad_ae).mono fun _ hx ↦ tendsto_const_nhds.mul (hx.norm.pow 2))
  exact le_of_tendsto_of_tendsto'
    (((hT1.const_mul (n - 2 : ℝ)).add (hT2.const_mul 2)).sub (hT3.const_mul 4)) hT4 fun k ↦
    radial_testing_ineq_of_isClassicalStableSolution_contDiff hu hf
      (hφ_c1 k) (hL.of_isClosed_subset (isClosed_tsupport _) (hφ_supp k))
      ((hφ_supp k).trans hδΩ)

end RadialTesting

/-! ### Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for `radial_testing_ineq_of_isClassicalStableSolution`: on `ℝⁿ`, the
classical stable solution `u(x) = -‖x‖²` to `-Δ u = 2n` admits a nontrivial compactly
supported Lipschitz cutoff `η` satisfying the radial testing inequality. -/
theorem radial_testing_ineq_witness_neg_norm_sq {n : ℕ} :
    ∃ (η : EuclideanSpace ℝ (Fin n) → ℝ) (K₀ : ℝ≥0),
      η 0 = 1 ∧ LipschitzWith K₀ η ∧ HasCompactSupport η ∧
      (n - 2 : ℝ) *
          (∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ^ 2 * η x ^ 2) +
        2 * (∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ^ 2 * ⟪x, ∇ η x⟫_ℝ * η x) -
        4 * (∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
            ⟪x, ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x⟫_ℝ *
              ⟪∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x, ∇ η x⟫_ℝ * η x) ≤
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        ⟪x, ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x⟫_ℝ ^ 2 * ‖∇ η x‖ ^ 2 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb1 : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin n) → ℝ) := b.contDiff
  obtain ⟨S, hS⟩ := (hb1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hLip : LipschitzWith ⟨max S 0, le_max_right _ _⟩ (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (hb1.differentiable one_ne_zero) fun x ↦ by
      change ‖fderiv ℝ (b : _ → ℝ) x‖ ≤ max S 0; exact (hS x).trans (le_max_left _ _)
  refine ⟨b, ⟨max S 0, le_max_right _ _⟩, b.one_of_mem_closedBall (mem_closedBall_self zero_le_one),
    hLip, b.hasCompactSupport, ?_⟩
  exact radial_testing_ineq_of_isClassicalStableSolution
    (isClassicalStableSolution_neg_norm_sq ⊤) (LocallyLipschitz.const _)
    hLip b.hasCompactSupport (subset_univ _)

end Witness

end TauCeti.PDE
