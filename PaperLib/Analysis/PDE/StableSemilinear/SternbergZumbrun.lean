module

public import PaperLib.Analysis.PDE.StableSemilinear.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Sternberg–Zumbrun Geometric Stability Inequality

This module establishes the **Sternberg–Zumbrun geometric stability inequality** for classical
`C²` stable solutions `u` of `-Δ u = f(u)` on an open domain `Ω ⊆ ℝⁿ = EuclideanSpace ℝ (Fin n)`
with a merely locally Lipschitz nonlinearity `f : ℝ → ℝ`, together with the associated pointwise
Hessian, geometric curvature, and tangential-Laplacian linear algebra identities and inequalities.
Testing stability with `√(‖∇ u‖² + ε²) η` via translation difference quotients avoids requiring
`u ∈ C³` or `f ∈ C¹`, and passing to the limit `ε ↓ 0` yields the sharp curvature bound.

## Main declarations

- **Hessian and geometric curvature quantities**:
  `hessianFrobSq`, `hessianFrobSq_def`, `hessianFrobSq_const`,
  `geometricCurvatureSq`, `geometricCurvatureSq_def`, `geometricCurvatureSq_const`,
  `tangentialLaplacian`, `tangentialLaplacian_def`, `tangentialLaplacian_const`.
- **Pointwise Hessian inequalities**:
  `geometricCurvatureSq_nonneg`,
  `tangentialLaplacian_sq_le_of_gradient_ne_zero`,
  `tangentialLaplacian_sq_le_dim_mul`,
  `hessianFrobSq_le_two_mul_laplacian_sq_add`.
- **Sternberg–Zumbrun geometric stability inequality**:
  `sternberg_zumbrun_of_isClassicalStableSolution`.
- **Non-vacuity witness**:
  `sternberg_zumbrun_witness_neg_norm_sq`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient NNReal Topology

/-! ### Calculus, Measurability, and Localization Helpers -/

section Helpers

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem measurable_inner_fun {α : Type*} [MeasurableSpace α]
    {g h : α → E} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x ↦ ⟪g x, h x⟫_ℝ :=
  continuous_inner.measurable.comp (hg.prodMk hh)

private theorem hasDerivAt_add_smul (x e : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • e) e t :=
  (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const e :
    HasDerivAt (fun s : ℝ ↦ s • e) e t).const_add x

private theorem inner_basisFun_right (v : E) (i : Fin n) :
    ⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ = v i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

private theorem inner_basisFun_left (v : E) (i : Fin n) :
    ⟪EuclideanSpace.basisFun (Fin n) ℝ i, v⟫_ℝ = v i := by
  rw [real_inner_comm, inner_basisFun_right]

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

private theorem gradient_comp_add_right {g : E → ℝ} (v x : E) :
    ∇ (fun y ↦ g (y + v)) x = ∇ g (x + v) :=
  (toDual ℝ _).injective <| by rw [toDual_gradient, toDual_gradient, fderiv_comp_add_right]

private theorem hessian_symm {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ u) x w⟫_ℝ :=
  isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt v w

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

private theorem hasFDerivAt_gradient_coord {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin n) :
    HasFDerivAt (fun y ↦ ∇ u y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (∇ u) x)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

private theorem contDiffAt_gradient_coord {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin n) :
    ContDiffAt ℝ 1 (fun y ↦ ∇ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (hu.gradient_right (m := 1) le_rfl)

private theorem gradient_coord_eq_hessian_basis {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin n) :
    ∇ (fun y ↦ ∇ u y i) x = fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  apply (toDual ℝ E).injective; ext v
  rw [toDual_gradient, (hasFDerivAt_gradient_coord hu i).fderiv]
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  change (fderiv ℝ (∇ u) x v) i = _
  rw [← inner_basisFun_right, hessian_symm hu v, real_inner_comm]

private theorem laplacian_eq_sum_hessian_diag {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = ∑ i : Fin n, fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i) i := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_sum_fderiv_fderiv_apply b
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ fderiv ℝ u y (b i)) = fun y ↦ ∇ u y i := by
    funext y; rw [← inner_gradient_left, inner_basisFun_right]
  rw [heq, (hasFDerivAt_gradient_coord hu i).fderiv]; rfl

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

/-! ### Hessian Curvature Quantities & Sternberg–Zumbrun Inequality -/

section SternbergZumbrun

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Squared Frobenius (Hilbert–Schmidt) norm of the Hessian of `u` at `x`:
`‖D² u(x)‖_F² = ∑ᵢ ‖∇ (∂ᵢ u)(x)‖²`. -/
def hessianFrobSq (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2

/-- Unfolding lemma for `hessianFrobSq`. -/
theorem hessianFrobSq_def (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianFrobSq u x = ∑ i : Fin n, ‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 :=
  rfl

/-- The squared Frobenius Hessian norm of a constant function vanishes. -/
@[simp]
theorem hessianFrobSq_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianFrobSq (fun _ ↦ c) x = 0 := by
  simp [hessianFrobSq_def]

/-- Geometric curvature density `𝒜² = |D² u|² - |∇(|∇ u|)|²` (equal to `|D² u|²` where `∇ u = 0`),
expressed without square-root singularities as
`hessianFrobSq u x - if ∇ u x = 0 then 0 else ‖∇ (‖∇ u‖² / 2) x‖² / ‖∇ u x‖²`. -/
def geometricCurvatureSq (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hessianFrobSq u x -
    if ∇ u x = 0 then 0 else ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / ‖∇ u x‖ ^ 2

/-- Unfolding lemma for `geometricCurvatureSq`. -/
theorem geometricCurvatureSq_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    geometricCurvatureSq u x =
      hessianFrobSq u x -
        if ∇ u x = 0 then 0 else ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / ‖∇ u x‖ ^ 2 :=
  rfl

/-- The geometric curvature density of a constant function vanishes. -/
@[simp]
theorem geometricCurvatureSq_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    geometricCurvatureSq (fun _ ↦ c) x = 0 := by
  simp [geometricCurvatureSq_def]

/-- Tangential Laplacian `Δ_T u = Δ u - D² u(ν, ν)` along the level set of `u` at `x`, where
`ν = ∇ u / ‖∇ u‖` (and equal to `Δ u x` where `∇ u x = 0`). -/
def tangentialLaplacian (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δ u x - if ∇ u x = 0 then 0 else ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ u x⟫_ℝ / ‖∇ u x‖ ^ 2

/-- Unfolding lemma for `tangentialLaplacian`. -/
theorem tangentialLaplacian_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentialLaplacian u x =
      Δ u x - if ∇ u x = 0 then 0 else ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ u x⟫_ℝ / ‖∇ u x‖ ^ 2 :=
  rfl

/-- The tangential Laplacian of a constant function vanishes. -/
@[simp]
theorem tangentialLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialLaplacian (fun _ ↦ c) x = 0 := by
  simp [tangentialLaplacian_def]

private theorem hessianFrobSq_eq_sum_hessian {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    hessianFrobSq u x =
      ∑ i : Fin n, ‖fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [gradient_coord_eq_hessian_basis hu i]

private theorem continuousAt_hessianFrobSq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (hessianFrobSq u) x :=
  tendsto_finsetSum _ fun i _ ↦
    ((contDiffAt_gradient_coord hu i).gradient_right (m := 0) le_rfl).continuousAt.norm.pow 2

private theorem sum_norm_sq_orthonormalBasis_eq {H : E →L[ℝ] E}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ E) :
    ∑ i : Fin n, ‖H (b₁ i)‖ ^ 2 = ∑ j : Fin n, ‖H (b₂ j)‖ ^ 2 := by
  let Hstar := ContinuousLinearMap.adjoint H
  have haux : ∀ b : OrthonormalBasis (Fin n) ℝ E,
      ∑ i : Fin n, ‖H (b i)‖ ^ 2 = ∑ k : Fin n, ‖Hstar (b₂ k)‖ ^ 2 := fun b ↦ by
    simp_rw [← b₂.sum_sq_inner_left (H (b _))]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← b.sum_sq_inner_left (Hstar (b₂ k))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right H (b i) (b₂ k), real_inner_comm]
  rw [haux b₁, haux b₂]

private theorem sum_inner_orthonormalBasis_eq {H : E →L[ℝ] E}
    (b₁ b₂ : OrthonormalBasis (Fin n) ℝ E) :
    ∑ i : Fin n, ⟪H (b₁ i), b₁ i⟫_ℝ = ∑ j : Fin n, ⟪H (b₂ j), b₂ j⟫_ℝ := by
  have h1 : ∀ i : Fin n, ⟪H (b₁ i), b₁ i⟫_ℝ =
      ∑ j : Fin n, ⟪b₂ j, b₁ i⟫_ℝ * ⟪H (b₂ j), b₁ i⟫_ℝ := fun i ↦ by
    calc ⟪H (b₁ i), b₁ i⟫_ℝ = ⟪H (∑ j, ⟪b₂ j, b₁ i⟫_ℝ • b₂ j), b₁ i⟫_ℝ := by rw [b₂.sum_repr']
      _ = ∑ j : Fin n, ⟪b₂ j, b₁ i⟫_ℝ * ⟪H (b₂ j), b₁ i⟫_ℝ := by
            rw [map_sum, sum_inner]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_left, conj_trivial]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← b₁.sum_inner_mul_inner (H (b₂ j)) (b₂ j)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b₁ i), mul_comm]

private theorem exists_orthonormalBasis_with_unit {e : E} (he : ‖e‖ = 1) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n), b i₀ = e := by
  have he_ne : e ≠ 0 := by intro h; rw [h, norm_zero] at he; norm_num at he
  have hpos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; exact he_ne (Subsingleton.elim e 0)
  let i₀ : Fin n := ⟨0, hpos⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ e) := by
    rw [orthonormal_iff_ite]; intro x y
    have hxy : x = y := Subtype.ext ((mem_singleton_iff.1 x.2).trans (mem_singleton_iff.1 y.2).symm)
    subst hxy; simp [he]
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, i₀, hb i₀ (mem_singleton i₀)⟩

private theorem hessian_adapted_basis {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hg : ∇ u x ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n),
      hessianFrobSq u x = ∑ i : Fin n, ‖fderiv ℝ (∇ u) x (b i)‖ ^ 2 ∧
      geometricCurvatureSq u x = ∑ i ∈ Finset.univ.erase i₀, ‖fderiv ℝ (∇ u) x (b i)‖ ^ 2 ∧
      tangentialLaplacian u x = ∑ i ∈ Finset.univ.erase i₀, ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ ∧
      hessianFrobSq u x = geometricCurvatureSq u x + ‖fderiv ℝ (∇ u) x (b i₀)‖ ^ 2 ∧
      ⟪fderiv ℝ (∇ u) x (b i₀), b i₀⟫_ℝ = Δ u x - tangentialLaplacian u x := by
  have hgn : 0 < ‖∇ u x‖ := norm_pos_iff.2 hg
  let e : E := ‖∇ u x‖⁻¹ • ∇ u x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hgn.ne']
  obtain ⟨b, i₀, hbi₀⟩ := exists_orthonormalBasis_with_unit he
  have hFrob : hessianFrobSq u x = ∑ i : Fin n, ‖fderiv ℝ (∇ u) x (b i)‖ ^ 2 := by
    rw [hessianFrobSq_eq_sum_hessian hu]
    exact sum_norm_sq_orthonormalBasis_eq (EuclideanSpace.basisFun (Fin n) ℝ) b
  have hΔ : Δ u x = ∑ i : Fin n, ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ := by
    rw [laplacian_eq_sum_hessian_diag hu]
    have hbase : ∑ i : Fin n, fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i) i =
        ∑ i : Fin n, ⟪fderiv ℝ (∇ u) x (EuclideanSpace.basisFun (Fin n) ℝ i),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ (inner_basisFun_right _ i).symm
    rw [hbase]; exact sum_inner_orthonormalBasis_eq (EuclideanSpace.basisFun (Fin n) ℝ) b
  have hHe_sq :
      ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / ‖∇ u x‖ ^ 2 = ‖fderiv ℝ (∇ u) x (b i₀)‖ ^ 2 := by
    rw [gradient_half_norm_sq_gradient hu, hbi₀]
    simp only [e, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hgn, mul_pow,
      inv_pow, div_eq_inv_mul]
  have hHee : ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ u x⟫_ℝ / ‖∇ u x‖ ^ 2 =
      ⟪fderiv ℝ (∇ u) x (b i₀), b i₀⟫_ℝ := by
    rw [gradient_half_norm_sq_gradient hu, hbi₀]
    simp only [e, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; field_simp [hgn.ne']
  refine ⟨b, i₀, hFrob, ?_, ?_, ?_, ?_⟩
  · simp only [geometricCurvatureSq_def, hg, ↓reduceIte, hFrob, hHe_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  · simp only [tangentialLaplacian_def, hg, ↓reduceIte, hΔ, hHee]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  · simp only [geometricCurvatureSq_def, hg, ↓reduceIte, hHe_sq]; ring
  · simp only [tangentialLaplacian_def, hg, ↓reduceIte, hHee]; ring

/-- At any `C²` point `x`, `0 ≤ geometricCurvatureSq u x`. -/
theorem geometricCurvatureSq_nonneg {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    0 ≤ geometricCurvatureSq u x := by
  by_cases hg : ∇ u x = 0
  · simp only [geometricCurvatureSq_def, hg, ↓reduceIte, sub_zero, hessianFrobSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨_, _, -, hG, -, -, -⟩ := hessian_adapted_basis hu hg
    rw [hG]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- At any `C²` point `x` where `∇ u x ≠ 0`,
`(tangentialLaplacian u x)² ≤ (n - 1) * geometricCurvatureSq u x`. -/
theorem tangentialLaplacian_sq_le_of_gradient_ne_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hg : ∇ u x ≠ 0) :
    tangentialLaplacian u x ^ 2 ≤ ((n : ℝ) - 1) * geometricCurvatureSq u x := by
  obtain ⟨b, i₀, -, hG, hT, -, -⟩ := hessian_adapted_basis hu hg
  set S : Finset (Fin n) := Finset.univ.erase i₀
  have hS_card : (S.card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_of_lt i₀.isLt), Nat.cast_one]
  rw [hT, hG, ← hS_card]
  calc (∑ i ∈ S, ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ) ^ 2
      ≤ (S.card : ℝ) * ∑ i ∈ S, ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖fderiv ℝ (∇ u) x (b i)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
        have hcs : |⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ| ≤ ‖fderiv ℝ (∇ u) x (b i)‖ := by
          rw [← Real.norm_eq_abs]
          simpa only [b.orthonormal.norm_eq_one i, mul_one] using
            norm_inner_le_norm (fderiv ℝ (∇ u) x (b i)) (b i)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- Unconditional tangential-Laplacian bound at any `C²` point `x`:
`(tangentialLaplacian u x)² ≤ n * geometricCurvatureSq u x`. -/
theorem tangentialLaplacian_sq_le_dim_mul {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    tangentialLaplacian u x ^ 2 ≤ (n : ℝ) * geometricCurvatureSq u x := by
  by_cases hg : ∇ u x = 0
  · simp only [tangentialLaplacian_def, geometricCurvatureSq_def, hg, ↓reduceIte, sub_zero]
    rw [laplacian_eq_sum_hessian_diag hu, hessianFrobSq_eq_sum_hessian hu]
    set b := EuclideanSpace.basisFun (Fin n) ℝ; set H := fderiv ℝ (∇ u) x
    calc (∑ i : Fin n, H (b i) i) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, (H (b i) i) ^ 2 := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ H (b i) i))
      _ ≤ (n : ℝ) * ∑ i : Fin n, ‖H (b i)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (H (b i)) i) 2
  · linarith [tangentialLaplacian_sq_le_of_gradient_ne_zero hu hg, geometricCurvatureSq_nonneg hu]

/-- Pointwise Hessian control by the Laplacian and geometric curvature density at any `C²` point:
`hessianFrobSq u x ≤ 2 * (Δ u x)² + 2 * n * geometricCurvatureSq u x`. -/
theorem hessianFrobSq_le_two_mul_laplacian_sq_add {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    hessianFrobSq u x ≤ 2 * (Δ u x) ^ 2 + 2 * (n : ℝ) * geometricCurvatureSq u x := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [hessianFrobSq_def, Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero,
      mul_zero, zero_mul, add_zero]
    positivity
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
  by_cases hg : ∇ u x = 0
  · have hG : geometricCurvatureSq u x = hessianFrobSq u x := by
      simp [geometricCurvatureSq_def, hg]
    have hnn : 0 ≤ hessianFrobSq u x := hG ▸ geometricCurvatureSq_nonneg hu
    rw [hG]; nlinarith [sq_nonneg (Δ u x)]
  · obtain ⟨b, i₀, -, hG, -, hFrob_eq, hT_rel⟩ := hessian_adapted_basis hu hg
    set H := fderiv ℝ (∇ u) x; set S : Finset (Fin n) := Finset.univ.erase i₀
    have hHe_decomp : ‖H (b i₀)‖ ^ 2 =
        ⟪H (b i₀), b i₀⟫_ℝ ^ 2 + ∑ i ∈ S, ⟪H (b i₀), b i⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_inner_left (H (b i₀)), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hoff_le : ∑ i ∈ S, ⟪H (b i₀), b i⟫_ℝ ^ 2 ≤ geometricCurvatureSq u x := by
      rw [hG]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hessian_symm hu (b i₀) (b i), real_inner_comm]
      have hcs : |⟪H (b i), b i₀⟫_ℝ| ≤ ‖H (b i)‖ := by
        rw [← Real.norm_eq_abs]
        simpa only [b.orthonormal.norm_eq_one i₀, mul_one] using norm_inner_le_norm (H (b i)) (b i₀)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hHee_sq : ⟪H (b i₀), b i₀⟫_ℝ ^ 2 ≤ 2 * (Δ u x) ^ 2 + 2 * tangentialLaplacian u x ^ 2 := by
      rw [hT_rel]; nlinarith [sq_nonneg (Δ u x + tangentialLaplacian u x)]
    linarith [tangentialLaplacian_sq_le_of_gradient_ne_zero hu hg]

private theorem green_translation_diff_quot {Ω : Opens E} {f : ℝ → ℝ} {u ψ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    {e : E} {h : ℝ} (hh_ne : h ≠ 0) (hmap : ∀ x ∈ tsupport ψ, x + h • e ∈ Ω) :
    let w : E → ℝ := fun x ↦ (u (x + h • e) - u x) / h
    ∫ x in (Ω : Set E), ⟪∇ w x, ∇ ψ x⟫_ℝ =
      ∫ x in (Ω : Set E), ((f (u (x + h • e)) - f (u x)) / h) * ψ x := by
  intro w
  let U : Opens E :=
    ⟨(Ω : Set _) ∩ ((fun y : E ↦ y + h • e) ⁻¹' (Ω : Set _)),
      Ω.isOpen.inter (Ω.isOpen.preimage (continuous_add_const (h • e)))⟩
  have hUΩ : (U : Set E) ⊆ (Ω : Set E) := Set.inter_subset_left
  have hKU : tsupport ψ ⊆ (U : Set E) := fun x hx ↦ ⟨hψs hx, hmap x hx⟩
  have hw_c2 : ContDiffOn ℝ 2 w U :=
    ((hu.comp ((contDiff_id.add contDiff_const).contDiffOn) Set.inter_subset_right).sub
      (hu.mono hUΩ)).div_const h
  have hgU := setIntegral_inner_gradient_eq_neg_mul_laplacian hw_c2 hψ hψc hKU
  have hΔw : ∀ x ∈ U, -Δ w x = (f (u (x + h • e)) - f (u x)) / h := fun x hx ↦ by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ u (y + h • e)) x :=
      (hu.contDiffAt (Ω.isOpen.mem_nhds hx.2)).comp x (contDiffAt_id.add contDiffAt_const)
    have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt (Ω.isOpen.mem_nhds hx.1)
    have hdiv : w = h⁻¹ • fun y ↦ u (y + h • e) - u y := by
      funext y; simp [w, smul_eq_mul, div_eq_inv_mul]
    have hΔsub : Δ (fun y ↦ u (y + h • e) - u y) x = Δ (fun y ↦ u (y + h • e)) x - Δ u x :=
      h1.laplacian_sub h2
    rw [hdiv, laplacian_smul h⁻¹ (h1.sub h2), hΔsub,
      congrFun (laplacian_comp_add_right u (h • e)) x]
    simp only [smul_eq_mul]; field_simp [hh_ne]; linarith [hpde _ hx.2, hpde _ hx.1]
  rw [setIntegral_eq_of_zero_outside
        (fun x hx ↦ by simp [gradient_of_notMem_tsupport fun h' ↦ hx (hψs h')])
        (fun x hx ↦ by simp [gradient_of_notMem_tsupport fun h' ↦ hx (hKU h')]),
      hgU, ← integral_neg,
      setIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ by
        calc -(ψ x * Δ w x) = (-Δ w x) * ψ x := by ring
          _ = _ := by rw [hΔw x hx]]
  exact setIntegral_eq_of_zero_outside
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hKU h')])
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hψs h')])

private theorem linearized_coord_energy_eq {Ω : Opens E} {f : ℝ → ℝ} {u ψ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x))
    (hf : LocallyLipschitz f) (i : Fin n)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    ∫ x in (Ω : Set E), ⟪∇ (fun y ↦ ∇ u y i) x, ∇ ψ x⟫_ℝ =
      ∫ x in (Ω : Set E), lowerDeriv f (u x) * (∇ u x i) * ψ x := by
  set e := EuclideanSpace.basisFun (Fin n) ℝ i
  set K := tsupport ψ; have hK : IsCompact K := hψc.isCompact
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hψs
  set L := cthickening δ K; have hL : IsCompact L := hK.cthickening
  let h₀ : ℝ := δ / 2; have hh₀_pos : 0 < h₀ := by positivity
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
  have hseg : ∀ x ∈ K, ∀ s : ℝ, |s| ≤ h₀ → x + s • e ∈ L := fun x hx s hs ↦ by
    refine mem_cthickening_of_dist_le (x + s • e) x δ K hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    exact hs.trans (by dsimp only [h₀]; linarith)
  obtain ⟨Mg, MH, hMg0, hMH0, hMg, hMH⟩ := norm_grad_and_hessian_bounds hL hδΩ hu
  obtain ⟨Mψ, -, hMψ, hMgψ⟩ := hψ.exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨Lf, hLf⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hL.image_of_continuousOn (hu.continuousOn.mono hδΩ))
  let w : ℝ → E → ℝ := fun h x ↦ (u (x + h • e) - u x) / h
  let ui : E → ℝ := fun x ↦ ∇ u x i
  have hw_bound : ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K, |w h x| ≤ Mg := fun h hh_ne hh x hx ↦ by
    have hbd := mvt_div_bound (φ := fun t ↦ u (x + t • e)) (φ' := fun t ↦ ⟪∇ u (x + t • e), e⟫_ℝ)
      (C := Mg) hh_ne
      (fun t ht ↦ by
        have hux := (hu.contDiffAt (Ω.isOpen.mem_nhds (hδΩ (hseg x hx t
          (abs_le_of_mem_uIcc_zero hh ht))))).differentiableAt (by norm_num)
        simpa only [Function.comp_def, inner_gradient_left] using
          hux.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x e t))
      (fun t ht ↦ (norm_inner_le_norm _ _).trans (by
        rw [he_norm, mul_one]; exact hMg _ (hseg x hx t (abs_le_of_mem_uIcc_zero hh ht))))
    simpa only [w, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul, Real.norm_eq_abs] using hbd
  have hgrad_w_eq : ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K,
      ∇ (w h) x = h⁻¹ • (∇ u (x + h • e) - ∇ u x) := fun h _ hh x hx ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ u (y + h • e)) x :=
      ((hu.contDiffAt (Ω.isOpen.mem_nhds (hδΩ (hseg x hx h hh)))).differentiableAt
        (by norm_num)).comp x (differentiableAt_id.add (differentiableAt_const _))
    have h2 := (hu.contDiffAt (Ω.isOpen.mem_nhds (hψs hx))).differentiableAt (by norm_num)
    have hdiv : w h = h⁻¹ • ((fun y ↦ u (y + h • e)) - u) := by
      funext y; simp [w, smul_eq_mul, div_eq_inv_mul]
    rw [hdiv, gradient_const_smul, conj_trivial, gradient_sub h1 h2, gradient_comp_add_right]
  have hgrad_w_bound : ∀ h : ℝ, h ≠ 0 → |h| ≤ h₀ → ∀ x ∈ K,
      ‖∇ (w h) x‖ ≤ MH := fun h hh_ne hh x hx ↦ by
    rw [hgrad_w_eq h hh_ne hh x hx]
    have hbd := mvt_div_bound (φ := fun t ↦ ∇ u (x + t • e))
      (φ' := fun t ↦ fderiv ℝ (∇ u) (x + t • e) e) (C := MH) hh_ne
      (fun t ht ↦ by
        have hgu := ((hu.contDiffAt (Ω.isOpen.mem_nhds (hδΩ (hseg x hx t
          (abs_le_of_mem_uIcc_zero hh ht))))).gradient_right (m := 1) le_rfl).differentiableAt
          one_ne_zero
        simpa only [Function.comp_def] using
          hgu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x e t))
      (fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [he_norm, mul_one]; exact hMH _ (hseg x hx t (abs_le_of_mem_uIcc_zero hh ht))))
    simpa only [zero_smul, add_zero] using hbd
  have hw_tend : ∀ x ∈ Ω, Tendsto (fun h : ℝ ↦ w h x) (𝓝[≠] 0) (𝓝 (ui x)) := fun x hx ↦ by
    have hux : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using
        ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (ui x) 0 := by
      have h1 := hux.comp_hasDerivAt 0 (hasDerivAt_add_smul x e 0)
      have hui : fderiv ℝ u x e = ui x := by
        dsimp only [ui, e]; rw [← inner_gradient_left, inner_basisFun_right]
      rwa [hui] at h1
    simpa only [w, zero_add, zero_smul, add_zero, slope_def_field, smul_eq_mul,
      div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hgrad_w_tend : ∀ x ∈ K, Tendsto (fun h : ℝ ↦ ∇ (w h) x) (𝓝[≠] 0) (𝓝 (∇ ui x)) :=
    fun x hx ↦ by
      have hux := hu.contDiffAt (Ω.isOpen.mem_nhds (hψs hx))
      have hgu : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using
          ((hux.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have hd : HasDerivAt (fun t : ℝ ↦ ∇ u (x + t • e)) (fderiv ℝ (∇ u) x e) 0 := by
        simpa only [Function.comp_def] using hgu.comp_hasDerivAt 0 (hasDerivAt_add_smul x e 0)
      have hts : Tendsto (fun h : ℝ ↦ h⁻¹ • (∇ u (x + h • e) - ∇ u x)) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ (∇ u) x e)) := by
        simpa only [zero_add, zero_smul, add_zero, slope_def_module, vsub_eq_sub] using
          hasDerivAt_iff_tendsto_slope_zero.1 hd
      rw [show ∇ ui x = fderiv ℝ (∇ u) x e from gradient_coord_eq_hessian_basis hux i]
      exact hts.congr' ((eventually_ne_zero_and_abs_le hh₀_pos).mono fun h ⟨hne, hh⟩ ↦
        (hgrad_w_eq h hne hh x hx).symm)
  have hlhs_tend : Tendsto (fun h : ℝ ↦ ∫ x in (Ω : Set _), ⟪∇ (w h) x, ∇ ψ x⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (∫ x in (Ω : Set _), ⟪∇ ui x, ∇ ψ x⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ MH * Mψ)
      (Eventually.of_forall fun _ ↦
        (measurable_inner_fun (measurable_gradient _) (measurable_gradient ψ)).aestronglyMeasurable)
      ?_ (integrableOn_indicator_const_compact hK (MH * Mψ))
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ by
        by_cases hxK : x ∈ K
        · exact (hgrad_w_tend x hxK).inner tendsto_const_nhds
        · simp_rw [gradient_of_notMem_tsupport hxK, inner_zero_right]; exact tendsto_const_nhds))
    filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨hne, hh⟩
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_)
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hgrad_w_bound h hne hh x hxK) (hMgψ x) (norm_nonneg _) hMH0)
    · rw [indicator_of_notMem hxK, gradient_of_notMem_tsupport hxK, inner_zero_right, norm_zero]
  have hchain : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun h : ℝ ↦ (f (u (x + h • e)) - f (u x)) / h) (𝓝[≠] 0)
        (𝓝 (lowerDeriv f (u x) * ui x)) :=
    ae_tendsto_comp_div_eq_lowerDeriv_mul hf (U := fun h x ↦ u (x + h • e)) (v := ui)
      hw_tend fun x _ h0 ↦ by dsimp only [ui]; rw [gradient_eq_zero_iff.2 h0]; rfl
  have hrhs_tend : Tendsto (fun h : ℝ ↦ ∫ x in (Ω : Set _),
        ((f (u (x + h • e)) - f (u x)) / h) * ψ x) (𝓝[≠] 0)
      (𝓝 (∫ x in (Ω : Set _), lowerDeriv f (u x) * ui x * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun _ ↦ (Lf : ℝ) * Mg * Mψ) ?_ ?_
      (integrableOn_indicator_const_compact hK ((Lf : ℝ) * Mg * Mψ))
      (hchain.mono fun _ hx ↦ hx.mul tendsto_const_nhds)
    · filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨_, hh⟩
      let U := (Ω : Set _) ∩ ((fun y : E ↦ y + h • e) ⁻¹' Ω)
      have hU : IsOpen U := Ω.isOpen.inter (Ω.isOpen.preimage (continuous_add_const (h • e)))
      have hu1 : ContinuousOn (fun x ↦ u (x + h • e)) U :=
        hu.continuousOn.comp (continuous_add_const (h • e)).continuousOn (fun _ hy ↦ hy.2)
      have hF : ContinuousOn (fun x ↦ (f (u (x + h • e)) - f (u x)) / h) U :=
        ((hf.continuous.comp_continuousOn hu1).sub
          (hf.continuous.comp_continuousOn (hu.continuousOn.mono fun _ hy ↦ hy.1))).div_const h
      have hsmul := (contDiffOn_zero.2 hF).contDiff_smul_of_tsupport_subset hU
        (hψ.of_le zero_le_one).contDiffOn fun x hx ↦ ⟨hψs hx, hδΩ (hseg x hx h hh)⟩
      exact (hsmul.continuous.congr fun x ↦ by simp [smul_eq_mul, mul_comm]).aestronglyMeasurable
    · filter_upwards [eventually_ne_zero_and_abs_le hh₀_pos] with h ⟨hne, hh⟩
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_)
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_lip_div_le hLf (mem_image_of_mem u (hseg x hxK h hh))
          (mem_image_of_mem u (self_subset_cthickening K hxK)) hne (hw_bound h hne hh x hxK))
          (hMψ x) (abs_nonneg _) (mul_nonneg Lf.coe_nonneg hMg0)
      · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]; simp
  exact tendsto_nhds_unique (hlhs_tend.congr' ((eventually_ne_zero_and_abs_le hh₀_pos).mono fun h
    ⟨hne, hh⟩ ↦ green_translation_diff_quot hu hpde hψ hψc hψs hne fun x hx ↦
      hδΩ (hseg x hx h hh))) hrhs_tend

private theorem linearized_grad_norm_sq_energy_eq {Ω : Opens E} {f : ℝ → ℝ} {u η : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpde : ∀ x ∈ Ω, -Δ u x = f (u x)) (hf : LocallyLipschitz f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    (∫ x in (Ω : Set E), hessianFrobSq u x * η x ^ 2) +
      (∫ x in (Ω : Set E), ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) =
      ∫ x in (Ω : Set E), lowerDeriv f (u x) * ‖∇ u x‖ ^ 2 * η x ^ 2 := by
  set K := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη2_c1 : ContDiff ℝ 1 (fun x ↦ η x ^ 2) := hη.pow 2
  have hη2_supp : tsupport (fun x ↦ η x ^ 2) ⊆ Ω := (tsupport_pow_two_subset η).trans hηs
  have hgu_c1 : ContDiffOn ℝ 1 (∇ u) Ω := fun x hx ↦
    ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt
  have hterm : ∀ i : Fin n,
      ∫ x in (Ω : Set _), (‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 * η x ^ 2 +
          (∇ u x i) * ⟪∇ (fun y ↦ ∇ u y i) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) =
        ∫ x in (Ω : Set _), lowerDeriv f (u x) * ((∇ u x i) ^ 2 * η x ^ 2) := fun i ↦ by
    have hui_c1 : ContDiffOn ℝ 1 (fun y ↦ ∇ u y i) Ω := fun x hx ↦
      (contDiffAt_gradient_coord (hu.contDiffAt (Ω.isOpen.mem_nhds hx)) i).contDiffWithinAt
    let ψi : E → ℝ := fun y ↦ ∇ u y i * η y ^ 2
    have hψi_c1 : ContDiff ℝ 1 ψi := by
      simpa only [ψi, smul_eq_mul, mul_comm] using
        hui_c1.contDiff_smul_of_tsupport_subset Ω.isOpen hη2_c1.contDiffOn hη2_supp
    have hlin := linearized_coord_energy_eq hu hpde hf i hψi_c1
      (hηc.comp_left (zero_pow two_ne_zero)).mul_left
      (tsupport_mul_subset_right.trans hη2_supp)
    refine (setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_).symm.trans
      (hlin.trans (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [ψi]; ring)))
    rw [show ψi = fun y ↦ ∇ u y i * η y ^ 2 from rfl,
      gradient_mul_apply ((hui_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
        (hη2_c1.differentiable one_ne_zero x),
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hI_L : ∀ i : Fin n, IntegrableOn (fun x ↦
        ‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 * η x ^ 2 +
          (∇ u x i) * ⟪∇ (fun y ↦ ∇ u y i) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) Ω volume := fun i ↦
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ by
        have hui := contDiffAt_gradient_coord (hu.contDiffAt (Ω.isOpen.mem_nhds hx)) i
        have hgui := (hui.gradient_right (m := 0) le_rfl).continuousAt
        exact (((hgui.norm.pow 2).mul hη2_c1.continuous.continuousAt).add
          (hui.continuousAt.mul
            (hgui.inner (hη2_c1.continuous_gradient one_ne_zero).continuousAt))).continuousWithinAt)
      (fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx,
          gradient_of_notMem_tsupport fun h' ↦ hx (tsupport_pow_two_subset η h')])
  have hI_R : ∀ i : Fin n, IntegrableOn (fun x ↦
        lowerDeriv f (u x) * ((∇ u x i) ^ 2 * η x ^ 2)) Ω volume := fun i ↦
    integrableOn_lowerDeriv_mul_of_compact hK hηs hf hu.continuousOn
      (fun x hx ↦ (((contDiffAt_gradient_coord (hu.contDiffAt
        (Ω.isOpen.mem_nhds hx)) i).continuousAt.pow 2).mul
          hη2_c1.continuous.continuousAt).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hsum_eq :
      ∫ x in (Ω : Set _), ∑ i : Fin n, (‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 * η x ^ 2 +
          (∇ u x i) * ⟪∇ (fun y ↦ ∇ u y i) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) =
        ∫ x in (Ω : Set _), ∑ i : Fin n, lowerDeriv f (u x) * ((∇ u x i) ^ 2 * η x ^ 2) := by
    rw [integral_finsetSum _ fun i _ ↦ hI_L i, integral_finsetSum _ fun i _ ↦ hI_R i]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hL_pt : ∀ x ∈ (Ω : Set _),
      ∑ i : Fin n, (‖∇ (fun y ↦ ∇ u y i) x‖ ^ 2 * η x ^ 2 +
          (∇ u x i) * ⟪∇ (fun y ↦ ∇ u y i) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) =
        hessianFrobSq u x * η x ^ 2 +
          ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ := fun x hx ↦ by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hessianFrobSq_def]; congr 1
    have hux := hu.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hgrad_half : ∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x =
        ∑ i : Fin n, (∇ u x i) • ∇ (fun y ↦ ∇ u y i) x := by
      rw [gradient_half_norm_sq_gradient hux]
      set b := EuclideanSpace.basisFun (Fin n) ℝ
      conv_lhs => rw [← b.sum_repr' (∇ u x), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, inner_basisFun_left, gradient_coord_eq_hessian_basis hux i]
    rw [hgrad_half, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, conj_trivial]
  have hI_Frob : IntegrableOn (fun x ↦ hessianFrobSq u x * η x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ ((continuousAt_hessianFrobSq (hu.contDiffAt (Ω.isOpen.mem_nhds hx))).mul
        hη2_c1.continuous.continuousAt).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI_mix : IntegrableOn
      (fun x ↦ ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ ((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).div_const 2
        |>.gradient_right (m := 0) le_rfl).continuousAt.inner
        (hη2_c1.continuous_gradient one_ne_zero).continuousAt).continuousWithinAt)
      (fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h' ↦ hx (tsupport_pow_two_subset η h')])
  rw [setIntegral_congr_fun Ω.isOpen.measurableSet hL_pt, integral_add hI_Frob hI_mix] at hsum_eq
  refine hsum_eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private theorem sternberg_zumbrun_regularized_step {Ω : Opens E} {f : ℝ → ℝ} {u η : E → ℝ}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (Ω : Set _), (hessianFrobSq u x -
        ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2) +
      (∫ x in (Ω : Set _), lowerDeriv f (u x) * ε ^ 2 * η x ^ 2) ≤
    ∫ x in (Ω : Set _), (‖∇ u x‖ ^ 2 + ε ^ 2) * ‖∇ η x‖ ^ 2 := by
  set K := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη2_c1 : ContDiff ℝ 1 (fun x ↦ η x ^ 2) := hη.pow 2
  have hgu_c1 : ContDiffOn ℝ 1 (∇ u) Ω := fun x hx ↦
    ((hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 1)
      le_rfl).contDiffWithinAt
  have hcoord_sum := linearized_grad_norm_sq_energy_eq hu.contDiffOn
    (fun x hx ↦ hu.laplacian_eq hx) hf hη hηc hηs
  let r : E → ℝ := fun x ↦ Real.sqrt (‖∇ u x‖ ^ 2 + ε ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun _ ↦ Real.sqrt_pos.2 (by positivity)
  have hr_sq : ∀ x, r x ^ 2 = ‖∇ u x‖ ^ 2 + ε ^ 2 := fun _ ↦ Real.sq_sqrt (by positivity)
  have hr_c1 : ContDiffOn ℝ 1 r Ω := fun x hx ↦
    ((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).add contDiffAt_const).sqrt
      (by positivity)).contDiffWithinAt
  let ξ : E → ℝ := fun x ↦ r x * η x
  have hξ_c1 : ContDiff ℝ 1 ξ := by
    simpa only [ξ, smul_eq_mul, mul_comm] using
      hr_c1.contDiff_smul_of_tsupport_subset Ω.isOpen hη.contDiffOn hηs
  have hstab := hu.stability_of_contDiff_hasCompactSupport hf hξ_c1 hηc.mul_left
    (tsupport_mul_subset_right.trans hηs)
  have hgrad_ξ_sq : ∀ x ∈ (Ω : Set _), ‖∇ ξ x‖ ^ 2 =
      (‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2 +
        ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ +
        (‖∇ u x‖ ^ 2 + ε ^ 2) * ‖∇ η x‖ ^ 2 := fun x hx ↦ by
    have hux := hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hx)
    have harg_d : DifferentiableAt ℝ (fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) x :=
      (((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).add
        contDiffAt_const).differentiableAt one_ne_zero
    have hga : ∇ (fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) x = (2 : ℝ) • ∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x := by
      have hsq_d : DifferentiableAt ℝ (fun y ↦ ‖∇ u y‖ ^ 2) x :=
        ((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).differentiableAt one_ne_zero
      change ∇ ((fun y ↦ ‖∇ u y‖ ^ 2) + fun _ ↦ ε ^ 2) x = _
      rw [gradient_add hsq_d (differentiableAt_const (ε ^ 2)), gradient_fun_const, add_zero,
        gradient_norm_sq_gradient hux, gradient_half_norm_sq_gradient hux]
    have hrg : ∇ r x = (r x)⁻¹ • ∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x := by
      have hcomp : HasGradientAt r ((1 / (2 * r x)) • ∇ (fun y ↦ ‖∇ u y‖ ^ 2 + ε ^ 2) x) x := by
        simpa only [Function.comp_def, r] using
          (Real.hasDerivAt_sqrt (by positivity)).comp_hasGradientAt harg_d.hasGradientAt
      rw [hcomp.gradient, hga, smul_smul]; congr 1; field_simp [(hr_pos x).ne']
    have hη_d := hη.differentiable one_ne_zero x
    rw [show ξ = fun y ↦ r y * η y from rfl,
      gradient_mul_apply ((hr_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
        hη_d, norm_add_sq_real, hrg, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (hr_pos x), mul_pow, mul_pow,
      mul_pow, inv_pow, sq_abs, hr_sq x, inner_smul_left, inner_smul_right, inner_smul_left,
      conj_trivial, conj_trivial, gradient_sq_apply hη_d, inner_smul_right]
    field_simp [(hr_pos x).ne']
  have hI_Frob : IntegrableOn (fun x ↦ hessianFrobSq u x * η x ^ 2) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ ((continuousAt_hessianFrobSq (hu.contDiffOn.contDiffAt
        (Ω.isOpen.mem_nhds hx))).mul hη2_c1.continuous.continuousAt).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI_mix : IntegrableOn
      (fun x ↦ ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ ((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).div_const 2
        |>.gradient_right (m := 0) le_rfl).continuousAt.inner
        (hη2_c1.continuous_gradient one_ne_zero).continuousAt).continuousWithinAt)
      (fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h' ↦ hx (tsupport_pow_two_subset η h')])
  have hI_frac : IntegrableOn
      (fun x ↦ (‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2)
      Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ (((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).div_const 2
        |>.gradient_right (m := 0) le_rfl).continuousAt.norm.pow 2).div
        (((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt.norm.pow 2).add
          continuousAt_const)
        (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))) |>.mul
        hη2_c1.continuous.continuousAt).continuousWithinAt)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI_3 : IntegrableOn (fun x ↦ (‖∇ u x‖ ^ 2 + ε ^ 2) * ‖∇ η x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_zero_outside hK hηs
      (fun x hx ↦ ((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt.norm.pow 2).add
        continuousAt_const).mul
        ((hη.continuous_gradient one_ne_zero).continuousAt.norm.pow 2)).continuousWithinAt)
      (fun x hx ↦ by simp [gradient_of_notMem_tsupport hx])
  have hI_l1 : IntegrableOn (fun x ↦ lowerDeriv f (u x) * (‖∇ u x‖ ^ 2 * η x ^ 2)) Ω volume :=
    integrableOn_lowerDeriv_mul_of_compact hK hηs hf hu.contDiffOn.continuousOn
      ((hgu_c1.continuousOn.norm.pow 2).mul hη2_c1.continuous.continuousOn)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hI_l2 : IntegrableOn (fun x ↦ lowerDeriv f (u x) * (ε ^ 2 * η x ^ 2)) Ω volume :=
    integrableOn_lowerDeriv_mul_of_compact hK hηs hf hu.contDiffOn.continuousOn
      (continuousOn_const.mul hη2_c1.continuous.continuousOn)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
  have hlhs_eq : ∫ x in (Ω : Set _), lowerDeriv f (u x) * (ξ x) ^ 2 =
      (∫ x in (Ω : Set _), lowerDeriv f (u x) * ‖∇ u x‖ ^ 2 * η x ^ 2) +
      (∫ x in (Ω : Set _), lowerDeriv f (u x) * ε ^ 2 * η x ^ 2) := by
    rw [show ∫ x in (Ω : Set _), lowerDeriv f (u x) * (ξ x) ^ 2 =
          ∫ x in (Ω : Set _), (lowerDeriv f (u x) * (‖∇ u x‖ ^ 2 * η x ^ 2) +
            lowerDeriv f (u x) * (ε ^ 2 * η x ^ 2)) from
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [ξ]; rw [mul_pow, hr_sq x]; ring),
      integral_add hI_l1 hI_l2]
    congr 1 <;> exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hrhs_eq : ∫ x in (Ω : Set _), ‖∇ ξ x‖ ^ 2 =
      (∫ x in (Ω : Set _),
        (‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2) +
      (∫ x in (Ω : Set _), ⟪∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x, ∇ (fun y ↦ η y ^ 2) x⟫_ℝ) +
      (∫ x in (Ω : Set _), (‖∇ u x‖ ^ 2 + ε ^ 2) * ‖∇ η x‖ ^ 2) := by
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet hgrad_ξ_sq, integral_add3 hI_frac hI_mix hI_3]
  have hsub_eq : ∫ x in (Ω : Set _), (hessianFrobSq u x -
        ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2 =
      (∫ x in (Ω : Set _), hessianFrobSq u x * η x ^ 2) -
      (∫ x in (Ω : Set _),
        (‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + ε ^ 2)) * η x ^ 2) := by
    rw [← integral_sub hI_Frob hI_frac]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hlhs_eq, hrhs_eq] at hstab; rw [hsub_eq]; linarith

/-- **Sternberg–Zumbrun geometric stability inequality.**
For any classical `C²` stable solution `u` to `-Δ u = f(u)` on an open domain `Ω ⊆ ℝⁿ` with
locally Lipschitz nonlinearity `f`, and any compactly supported `C¹` cutoff `η` with
`tsupport η ⊆ Ω`,
`∫_Ω geometricCurvatureSq u x * η x ^ 2 ≤ ∫_Ω ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2`. -/
theorem sternberg_zumbrun_of_isClassicalStableSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), geometricCurvatureSq u x * η x ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2 := by
  set K := tsupport η; have hK : IsCompact K := hηc.isCompact
  have hη2_c1 : ContDiff ℝ 1 (fun x ↦ η x ^ 2) := hη.pow 2
  have hgu_c1 : ContDiffOn ℝ 1 (∇ u) Ω := fun x hx ↦
    ((hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 1)
      le_rfl).contDiffWithinAt
  obtain ⟨Mη, -, hMη, -⟩ := hη.exists_abs_le_and_norm_gradient_le hηc
  obtain ⟨MF₀, hMF₀⟩ := hK.exists_bound_of_continuousOn fun x hx ↦
    (continuousAt_hessianFrobSq (hu.contDiffOn.contDiffAt
      (Ω.isOpen.mem_nhds (hηs hx)))).continuousWithinAt
  let MF : ℝ := max MF₀ 0
  have hε_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLim1 : Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set _),
        (hessianFrobSq u x - ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 /
          (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) * η x ^ 2) atTop
      (𝓝 (∫ x in (Ω : Set _), geometricCurvatureSq u x * η x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ ↦ MF * Mη ^ 2)
      (fun k ↦ (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        (((continuousAt_hessianFrobSq (hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hx))).sub
          (((((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).norm_sq ℝ).div_const 2
            |>.gradient_right (m := 0) le_rfl).continuousAt.norm.pow 2).div
            (((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt.norm.pow 2).add
              continuousAt_const)
            (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))))).mul
          hη2_c1.continuous.continuousAt).continuousWithinAt) Ω.isOpen.measurableSet))
      (integrableOn_indicator_const_compact hK (MF * Mη ^ 2))
      (fun k ↦ (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x hxΩ ↦ ?_))
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x hxΩ ↦ ?_))
    · by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul, abs_pow]
        have hux := hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hxΩ)
        have hge : geometricCurvatureSq u x ≤ hessianFrobSq u x -
            ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 / (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) := by
          rw [geometricCurvatureSq_def]
          by_cases hg : ∇ u x = 0
          · simp only [hg, ↓reduceIte, sub_zero]
            rw [gradient_half_norm_sq_gradient hux, hg, map_zero, norm_zero]; simp
          · simp only [hg, ↓reduceIte]
            linarith [div_le_div_of_nonneg_left (sq_nonneg ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖)
              (pow_pos (norm_pos_iff.2 hg) 2)
              (le_add_of_nonneg_right (sq_nonneg ((1 : ℝ) / ((k : ℝ) + 1))))]
        have hle : hessianFrobSq u x - ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 /
            (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ≤ hessianFrobSq u x :=
          sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))
        have habs : |hessianFrobSq u x - ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 /
            (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)| ≤ MF := by
          rw [abs_of_nonneg ((geometricCurvatureSq_nonneg hux).trans hge)]
          exact hle.trans ((le_abs_self _).trans
            (by rw [← Real.norm_eq_abs]; exact (hMF₀ x hxK).trans (le_max_left _ _)))
        exact mul_le_mul habs (pow_le_pow_left₀ (abs_nonneg _) (hMη x) 2)
          (by positivity) (le_max_right _ _)
      · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]; simp
    · have hux := hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hxΩ)
      rw [geometricCurvatureSq_def]
      by_cases hg : ∇ u x = 0
      · simp only [hg, ↓reduceIte, sub_zero]
        have hnum0 : ‖∇ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) x‖ ^ 2 = 0 := by
          rw [gradient_half_norm_sq_gradient hux, hg, map_zero, norm_zero, zero_pow two_ne_zero]
        simp_rw [hnum0, zero_div, sub_zero]; exact tendsto_const_nhds
      · simp only [hg, ↓reduceIte]
        have hden : Tendsto (fun k : ℕ ↦ ‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) atTop
            (𝓝 (‖∇ u x‖ ^ 2)) := by
          simpa only [zero_pow two_ne_zero, add_zero] using
            tendsto_const_nhds.add (hε_tend.pow 2)
        exact (tendsto_const_nhds.sub
          (tendsto_const_nhds.div hden (pow_ne_zero 2 (norm_ne_zero_iff.2 hg)))).mul
          tendsto_const_nhds
  have hLim2 : Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set _),
        lowerDeriv f (u x) * (1 / ((k : ℝ) + 1)) ^ 2 * η x ^ 2) atTop (𝓝 0) := by
    have hfact : ∀ k : ℕ, ∫ x in (Ω : Set _),
          lowerDeriv f (u x) * (1 / ((k : ℝ) + 1)) ^ 2 * η x ^ 2 =
        (1 / ((k : ℝ) + 1)) ^ 2 * ∫ x in (Ω : Set _), lowerDeriv f (u x) * η x ^ 2 := fun _ ↦ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    simp_rw [hfact]
    simpa only [zero_pow two_ne_zero, zero_mul] using (hε_tend.pow 2).mul tendsto_const_nhds
  have hLim3 : Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set _),
        (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) * ‖∇ η x‖ ^ 2) atTop
      (𝓝 (∫ x in (Ω : Set _), ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2)) := by
    have hI_A : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2) Ω volume :=
      integrableOn_of_continuousOn_zero_outside hK hηs
        (fun x hx ↦ (((hgu_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt.norm.pow 2).mul
          ((hη.continuous_gradient one_ne_zero).continuousAt.norm.pow 2)).continuousWithinAt)
        (fun x hx ↦ by simp [gradient_of_notMem_tsupport hx])
    have hI_B := integrableOn_norm_gradient_sq (Ω := Ω) hη hηc
    have hsplit : ∀ k : ℕ, ∫ x in (Ω : Set _),
          (‖∇ u x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) * ‖∇ η x‖ ^ 2 =
        (∫ x in (Ω : Set _), ‖∇ u x‖ ^ 2 * ‖∇ η x‖ ^ 2) +
        (1 / ((k : ℝ) + 1)) ^ 2 * ∫ x in (Ω : Set _), ‖∇ η x‖ ^ 2 := fun _ ↦ by
      rw [← integral_const_mul, ← integral_add hI_A (hI_B.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    simp_rw [hsplit]
    simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using
      tendsto_const_nhds.add ((hε_tend.pow 2).mul tendsto_const_nhds)
  have hlhs := hLim1.add hLim2; rw [add_zero] at hlhs
  exact le_of_tendsto_of_tendsto' hlhs hLim3 fun k ↦
    sternberg_zumbrun_regularized_step hu hf hη hηc hηs (by positivity)

end SternbergZumbrun

/-! ### Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for `sternberg_zumbrun_of_isClassicalStableSolution`: on `ℝⁿ`, the
classical stable solution `u(x) = -‖x‖²` to `-Δ u = 2n` admits a nontrivial smooth compactly
supported bump `η` satisfying the Sternberg–Zumbrun geometric stability inequality. -/
theorem sternberg_zumbrun_witness_neg_norm_sq {n : ℕ} :
    ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
      η 0 = 1 ∧ ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
          geometricCurvatureSq (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x * η x ^ 2 ≤
        ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2) x‖ ^ 2 * ‖∇ η x‖ ^ 2 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.one_of_mem_closedBall (mem_closedBall_self zero_le_one), b.contDiff,
    b.hasCompactSupport, ?_⟩
  exact sternberg_zumbrun_of_isClassicalStableSolution
    (isClassicalStableSolution_neg_norm_sq ⊤) (LocallyLipschitz.const _)
    b.contDiff b.hasCompactSupport (subset_univ _)

end Witness

end TauCeti.PDE
