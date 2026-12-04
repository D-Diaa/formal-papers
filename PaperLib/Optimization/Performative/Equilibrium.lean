module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Function-Gap Sensitivity and Composite Performative Equilibrium

This module develops reusable infrastructure for performative optimization equilibria and
function-gap sensitivity across shifting probability distributions and composite objectives
`f x y + r y` on real inner product, Hilbert, and finite-dimensional normed spaces:

- **Function-gap sensitivity**: mean-value bounds on `|(f₁ y - f₁ x) - (f₂ y - f₂ x)|` under
  segmentwise gradient bounds (`abs_sub_sub_sub_le_of_hasFDerivAt`), together with `1`-Wasserstein
  and `ε`-sensitive distribution specializations
  (`abs_integral_sub_sub_integral_sub_le_of_wassersteinEDist_le`,
  `abs_integral_sub_sub_integral_sub_le_of_isEpsilonSensitive`).
- **Composite performative equilibrium & stability**: `Performative.IsCompositeEquilibrium`, Fermat
  necessary optimality without convexity of the smooth term
  (`neg_mem_subdifferential_of_forall_erealCompositeObj_le`), composite quadratic growth, and
  composite minimizer perturbation without convexity of `f₂`
  (`norm_sub_le_of_forall_erealCompositeObj_le`).
- **Banach contraction existence & linear convergence**: the best-response map `compositeBestResp`,
  `ContractingWith` of `TauCeti.proxGradStep` and `compositeBestResp`, global existence and
  uniqueness of composite performative equilibria under `M < α` and `β * ε < α`, and linear
  convergence of repeated minimization iterates at rate `(M / α) ^ t` (and `(β * ε / α) ^ t`).
- **Compact convex existence via Kakutani**: equilibrium existence for jointly continuous
  fiberwise-convex objectives on nonempty compact convex sets
  (`exists_isMinOn_of_continuousOn_convexOn`) and its expected-loss specializations using
  `ε`-sensitivity.
- **Nontrivial separation & sharpness witnesses**: positive quadratic equilibrium witness on `ℝ`,
  nonexistence sharpness witness at `ε * β / α = 1`, and compact non-lsc counterexample.

## Main declarations

- `Performative.abs_sub_sub_sub_le_of_hasFDerivAt`,
  `Performative.abs_integral_sub_sub_integral_sub_le_of_wassersteinEDist_le`,
  `Performative.abs_integral_sub_sub_integral_sub_le_of_isEpsilonSensitive`.
- `Performative.IsCompositeEquilibrium`, `Performative.isCompositeEquilibrium_def`,
  `Performative.isCompositeEquilibrium_iff`, `Performative.IsCompositeEquilibrium.ne_bot`,
  `Performative.IsCompositeEquilibrium.ne_top`, `Performative.IsCompositeEquilibrium.le`,
  `Performative.isCompositeEquilibrium_zero_right_iff`,
  `Performative.isCompositeEquilibrium_ite_iff`.
- `Performative.neg_mem_subdifferential_of_forall_erealCompositeObj_le`,
  `Performative.compositeObj_add_half_mul_norm_sq_le`,
  `Performative.eq_of_forall_erealCompositeObj_le_of_strongConvexOn`,
  `Performative.norm_sub_le_of_forall_erealCompositeObj_le`.
- `Performative.compositeBestResp`, `Performative.compositeBestResp_def`,
  `Performative.contractingWith_proxGradStep`,
  `Performative.existsUnique_forall_erealCompositeObj_le`,
  `Performative.isCompositeEquilibrium_iff_compositeBestResp_eq`,
  `Performative.contractingWith_compositeBestResp`,
  `Performative.existsUnique_isCompositeEquilibrium`,
  `Performative.dist_iterate_compositeBestResp_le`,
  `Performative.tendsto_iterate_compositeBestResp`,
  `Performative.contractingWith_compositeBestResp_expected_loss`,
  `Performative.existsUnique_isCompositeEquilibrium_expected_loss`,
  `Performative.dist_iterate_compositeBestResp_expected_loss_le`,
  `Performative.tendsto_iterate_compositeBestResp_expected_loss`.
- `Performative.exists_isMinOn_of_continuousOn_convexOn`,
  `Performative.continuousOn_uncurry_integral_of_isEpsilonSensitive`,
  `Performative.exists_isMinOn_expected_loss_of_continuousOn`,
  `Performative.exists_isMinOn_expected_loss_of_isEpsilonSensitive`.
- `Performative.exists_isCompositeEquilibrium_real_quadratic`,
  `Performative.not_exists_isCompositeEquilibrium_dirac_shift`,
  `Performative.not_exists_isCompositeEquilibrium_non_lsc_compact`,
  `Performative.exists_nontrivial_isCompositeEquilibrium_and_not`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Performative

/-! ### Function-gap sensitivity under gradient and `W₁` perturbations -/

section FunctionGapSensitivity

/-- **Function-gap sensitivity from segmentwise gradient bounds**: if `f₁, f₂ : E → ℝ` on a real
inner product space `E` have Fréchet gradients `g₁ z` and `g₂ z` along `segment ℝ x y` with
`‖g₁ z - g₂ z‖ ≤ M` for all `z ∈ segment ℝ x y`, then
`|(f₁ y - f₁ x) - (f₂ y - f₂ x)| ≤ M * ‖y - x‖`. -/
theorem abs_sub_sub_sub_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E} {M : ℝ} {x y : E}
    (hf₁ : ∀ z ∈ segment ℝ x y, HasFDerivAt f₁ (innerSL ℝ (g₁ z)) z)
    (hf₂ : ∀ z ∈ segment ℝ x y, HasFDerivAt f₂ (innerSL ℝ (g₂ z)) z)
    (hM : ∀ z ∈ segment ℝ x y, ‖g₁ z - g₂ z‖ ≤ M) :
    |(f₁ y - f₁ x) - (f₂ y - f₂ x)| ≤ M * ‖y - x‖ := by
  have hdiff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (f₁ - f₂) z := fun z hz ↦
    ((hf₁ z hz).sub (hf₂ z hz)).differentiableAt
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (f₁ - f₂) z‖ ≤ M := fun z hz ↦ by
    have hdf : HasFDerivAt (f₁ - f₂) (innerSL ℝ (g₁ z - g₂ z)) z := by
      simpa only [map_sub] using (hf₁ z hz).sub (hf₂ z hz)
    rw [hdf.fderiv, innerSL_apply_norm]
    exact hM z hz
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hrew : ‖(f₁ - f₂) y - (f₁ - f₂) x‖ = |(f₁ y - f₁ x) - (f₂ y - f₂ x)| := by
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply]
    congr 1
    ring
  rwa [← hrew]

/-- **Function-gap sensitivity under `1`-Wasserstein perturbations**: if `ℓ : E → Z → ℝ` has
expected gradients `∫ z, g w z ∂μ` and `∫ z, g w z ∂ν` along `segment ℝ u v`,
`TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r` (`0 ≤ r`), and `z ↦ g w z` is `β`-Lipschitz
(`0 ≤ β`) and Bochner integrable against `μ` and `ν` on `segment ℝ u v`, then
`|(∫ z, ℓ u z ∂μ - ∫ z, ℓ v z ∂μ) - (∫ z, ℓ u z ∂ν - ∫ z, ℓ v z ∂ν)| ≤ β * r * ‖u - v‖`. -/
theorem abs_integral_sub_sub_integral_sub_le_of_wassersteinEDist_le {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {μ ν : Measure Z} {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) {ℓ : E → Z → ℝ} {g : E → Z → E}
    {u v : E}
    (hℓ₁ : ∀ w ∈ segment ℝ u v,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂μ) (innerSL ℝ (∫ z, g w z ∂μ)) w)
    (hℓ₂ : ∀ w ∈ segment ℝ u v,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂ν) (innerSL ℝ (∫ z, g w z ∂ν)) w)
    (hg_lip : ∀ w ∈ segment ℝ u v, ∀ z₁ z₂ : Z, ‖g w z₁ - g w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hμ : ∀ w ∈ segment ℝ u v, Integrable (g w) μ)
    (hν : ∀ w ∈ segment ℝ u v, Integrable (g w) ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r) :
    |(∫ z, ℓ u z ∂μ - ∫ z, ℓ v z ∂μ) - (∫ z, ℓ u z ∂ν - ∫ z, ℓ v z ∂ν)| ≤
      β * r * ‖u - v‖ := by
  have hM : ∀ w ∈ segment ℝ v u, ‖∫ z, g w z ∂μ - ∫ z, g w z ∂ν‖ ≤ β * r := fun w hw ↦ by
    rw [segment_symm] at hw
    exact norm_integral_sub_integral_le_of_wassersteinEDist_le hβ hr (hg_lip w hw)
      (hμ w hw) (hν w hw) hd hW
  have hgap := abs_sub_sub_sub_le_of_hasFDerivAt
    (fun w hw ↦ hℓ₁ w (segment_symm ℝ u v ▸ hw))
    (fun w hw ↦ hℓ₂ w (segment_symm ℝ u v ▸ hw)) hM
  simpa only [norm_sub_rev] using hgap

/-- **State-dependent expected-loss function-gap sensitivity**: if `D : X → Measure Z` is
`ε`-sensitive, `0 ≤ β`, and along `segment ℝ u v` the expected objectives under `D x` and `D y`
have expected gradients `∫ z, g w z ∂(D x)` and `∫ z, g w z ∂(D y)` with `g w ·` `β`-Lipschitz
and Bochner integrable against `D x` and `D y`, then
`|(∫ z, ℓ u z ∂(D x) - ∫ z, ℓ v z ∂(D x)) - (∫ z, ℓ u z ∂(D y) - ∫ z, ℓ v z ∂(D y))| ≤`
`β * ε * dist x y * ‖u - v‖`. -/
theorem abs_integral_sub_sub_integral_sub_le_of_isEpsilonSensitive {X E Z : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z]
    [PseudoMetricSpace Z] {D : X → Measure Z} {ε β : ℝ} (hD : IsEpsilonSensitive D ε)
    (hβ : 0 ≤ β) {ℓ : E → Z → ℝ} {g : E → Z → E} {x y : X} {u v : E}
    (hℓ₁ : ∀ w ∈ segment ℝ u v,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, g w z ∂(D x))) w)
    (hℓ₂ : ∀ w ∈ segment ℝ u v,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D y)) (innerSL ℝ (∫ z, g w z ∂(D y))) w)
    (hg_lip : ∀ w ∈ segment ℝ u v, ∀ z₁ z₂ : Z, ‖g w z₁ - g w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hx : ∀ w ∈ segment ℝ u v, Integrable (g w) (D x))
    (hy : ∀ w ∈ segment ℝ u v, Integrable (g w) (D y)) :
    |(∫ z, ℓ u z ∂(D x) - ∫ z, ℓ v z ∂(D x)) - (∫ z, ℓ u z ∂(D y) - ∫ z, ℓ v z ∂(D y))| ≤
      β * ε * dist x y * ‖u - v‖ := by
  have h := abs_integral_sub_sub_integral_sub_le_of_wassersteinEDist_le hβ
    (mul_nonneg hD.nonneg dist_nonneg) hℓ₁ hℓ₂ hg_lip hd hx hy (hD.wassersteinEDist_le x y)
  rwa [← mul_assoc] at h

end FunctionGapSensitivity

/-! ### Composite performative equilibrium, Fermat optimality, and minimizer stability -/

section CompositeEquilibrium

/-- A point `xBar : H` is a *composite performative equilibrium* for the state-dependent smooth
loss `f : H → H → ℝ` and extended-real regularizer `r : H → EReal` if `r xBar` is finite
(`r xBar ≠ ⊥ ∧ r xBar ≠ ⊤`) and `xBar` globally minimizes `TauCeti.erealCompositeObj (f xBar) r`.
-/
def IsCompositeEquilibrium {H : Type*} (f : H → H → ℝ) (r : H → EReal) (xBar : H) : Prop :=
  (r xBar ≠ ⊥ ∧ r xBar ≠ ⊤) ∧
    ∀ y : H, TauCeti.erealCompositeObj (f xBar) r xBar ≤ TauCeti.erealCompositeObj (f xBar) r y

/-- Definitional unfolding of `IsCompositeEquilibrium`. -/
theorem isCompositeEquilibrium_def {H : Type*} (f : H → H → ℝ) (r : H → EReal) (xBar : H) :
    IsCompositeEquilibrium f r xBar ↔
      (r xBar ≠ ⊥ ∧ r xBar ≠ ⊤) ∧
        ∀ y : H,
          TauCeti.erealCompositeObj (f xBar) r xBar ≤ TauCeti.erealCompositeObj (f xBar) r y :=
  Iff.rfl

/-- Characterization of `IsCompositeEquilibrium`. -/
@[simp, grind =]
theorem isCompositeEquilibrium_iff {H : Type*} {f : H → H → ℝ} {r : H → EReal} {xBar : H} :
    IsCompositeEquilibrium f r xBar ↔
      (r xBar ≠ ⊥ ∧ r xBar ≠ ⊤) ∧
        ∀ y : H,
          TauCeti.erealCompositeObj (f xBar) r xBar ≤ TauCeti.erealCompositeObj (f xBar) r y :=
  Iff.rfl

/-- At a composite performative equilibrium `xBar`, `r xBar ≠ ⊥`. -/
theorem IsCompositeEquilibrium.ne_bot {H : Type*} {f : H → H → ℝ} {r : H → EReal} {xBar : H}
    (h : IsCompositeEquilibrium f r xBar) : r xBar ≠ ⊥ :=
  h.1.1

/-- At a composite performative equilibrium `xBar`, `r xBar ≠ ⊤`. -/
theorem IsCompositeEquilibrium.ne_top {H : Type*} {f : H → H → ℝ} {r : H → EReal} {xBar : H}
    (h : IsCompositeEquilibrium f r xBar) : r xBar ≠ ⊤ :=
  h.1.2

/-- Global optimality inequality extracted from `IsCompositeEquilibrium`. -/
theorem IsCompositeEquilibrium.le {H : Type*} {f : H → H → ℝ} {r : H → EReal} {xBar : H}
    (h : IsCompositeEquilibrium f r xBar) (y : H) :
    TauCeti.erealCompositeObj (f xBar) r xBar ≤ TauCeti.erealCompositeObj (f xBar) r y :=
  h.2 y

/-- A composite performative equilibrium minimizes `TauCeti.erealCompositeObj (f xBar) r` globally.
-/
theorem IsCompositeEquilibrium.isMinOn_erealCompositeObj {H : Type*} {f : H → H → ℝ}
    {r : H → EReal} {xBar : H} (h : IsCompositeEquilibrium f r xBar) :
    IsMinOn (TauCeti.erealCompositeObj (f xBar) r) univ xBar :=
  isMinOn_univ_iff.2 h.2

/-- Real-valued composite optimality inequality at finite regularizer points `y` (`r y ≠ ⊥`,
`r y ≠ ⊤`). -/
theorem IsCompositeEquilibrium.compositeObj_le {H : Type*} {f : H → H → ℝ} {r : H → EReal}
    {xBar : H} (h : IsCompositeEquilibrium f r xBar) {y : H} (hy_bot : r y ≠ ⊥)
    (hy_top : r y ≠ ⊤) :
    TauCeti.compositeObj (f xBar) r xBar ≤ TauCeti.compositeObj (f xBar) r y := by
  have hle := h.le y
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj h.ne_bot h.ne_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj hy_bot hy_top, EReal.coe_le_coe_iff] at hle

/-- With zero regularizer `r = 0`, `IsCompositeEquilibrium f 0 xBar` reduces to global minimization
of `f xBar`. -/
theorem isCompositeEquilibrium_zero_right_iff {H : Type*} {f : H → H → ℝ} {xBar : H} :
    IsCompositeEquilibrium f 0 xBar ↔ ∀ y : H, f xBar xBar ≤ f xBar y := by
  simp [isCompositeEquilibrium_iff]

/-- For a real regularizer `r₀ : H → ℝ` extended by `⊤` outside `K : Set H`,
`IsCompositeEquilibrium` coincides with constrained minimization on `K`. -/
theorem isCompositeEquilibrium_ite_iff {H : Type*} {K : Set H} [DecidablePred (· ∈ K)]
    {f : H → H → ℝ} {r₀ : H → ℝ} {xBar : H} :
    IsCompositeEquilibrium f (fun y ↦ if y ∈ K then (r₀ y : EReal) else ⊤) xBar ↔
      xBar ∈ K ∧ IsMinOn (fun y ↦ f xBar y + r₀ y) K xBar := by
  rw [isCompositeEquilibrium_iff]
  constructor
  · rintro ⟨⟨_, hx_top⟩, hmin⟩
    have hxK : xBar ∈ K := by
      by_contra hx
      simp [hx] at hx_top
    refine ⟨hxK, isMinOn_iff.2 fun y hy ↦ ?_⟩
    have hle := hmin y
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def] at hle
    simpa [hxK, hy, ← EReal.coe_add, EReal.coe_le_coe_iff] using hle
  · rintro ⟨hxK, hmin⟩
    refine ⟨⟨by simp [hxK], by simp [hxK]⟩, fun y ↦ ?_⟩
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
    by_cases hy : y ∈ K
    · have hle := isMinOn_iff.1 hmin y hy
      simpa [hxK, hy, ← EReal.coe_add, EReal.coe_le_coe_iff] using hle
    · simp [hy]

section OptimalityAndStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Fermat necessary optimality without convexity of `f`**: if `r : H → EReal` is proper with
convex real epigraph, `f : H → ℝ` has Fréchet gradient `g xBar` at `xBar`, and `xBar` globally
minimizes `TauCeti.erealCompositeObj f r`, then
`-g xBar ∈ TauCeti.subdifferential (innerₗ H) r xBar`.
(Unlike `TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le`, `f` is not assumed
convex.) -/
theorem neg_mem_subdifferential_of_forall_erealCompositeObj_le {f : H → ℝ} {g : H → H}
    {r : H → EReal} {xBar : H} (hr : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hf_deriv : HasFDerivAt f (innerSL ℝ (g xBar)) xBar)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f r xBar ≤ TauCeti.erealCompositeObj f r z) :
    -g xBar ∈ TauCeti.subdifferential (innerₗ H) r xBar := by
  obtain ⟨z₀, hz₀⟩ := hr.exists_ne_top
  have hx_top : r xBar ≠ ⊤ := fun htop ↦ by
    have hle := hmin z₀
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top,
      top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hr.ne_bot
    hx_top).2 fun z hz ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) xBar z
  have hderiv : HasDerivAt φ ⟪g xBar, z - xBar⟫_ℝ 0 := by
    have hd : HasFDerivAt f (innerSL ℝ (g xBar))
        (AffineMap.lineMap (k := ℝ) xBar z (0 : ℝ)) := by
      rwa [AffineMap.lineMap_apply_zero]
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) (0 : ℝ) hd
      AffineMap.hasDerivAt_lineMap
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g xBar, z - xBar⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (r xBar).toReal - (r z).toReal ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := AffineMap.lineMap (k := ℝ) xBar z t
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hr_conv hx_top hz (sub_nonneg.2 ht.2.le)
      ht.1.le (sub_add_cancel 1 t)
    rw [← AffineMap.lineMap_apply_module (k := ℝ) xBar z t] at hw_epi
    have hw_top : r w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_real := EReal.toReal_le_toReal hw_epi (hr.ne_bot w) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hw_real
    have hmin_w := hmin w
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hr.ne_bot xBar) hx_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hr.ne_bot w) hw_top,
      EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def] at hmin_w
    simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
    rw [le_div_iff₀ ht.1]
    change ((r xBar).toReal - (r z).toReal) * t ≤ f w - f xBar
    nlinarith
  linarith [ge_of_tendsto hslope_lim hslope_ge]

/-- **Composite quadratic growth**: if `f` is `α`-strongly convex on `{y | r y ≠ ⊤}` with
Fréchet gradient `g xBar` at `xBar`, `r` is proper with convex real epigraph, and `xBar` globally
minimizes `TauCeti.erealCompositeObj f r`, then for every `y` with `r y ≠ ⊤`,
`TauCeti.compositeObj f r xBar + (α / 2) * ‖y - xBar‖ ^ 2 ≤ TauCeti.compositeObj f r y`. -/
theorem compositeObj_add_half_mul_norm_sq_le {α : ℝ} {f : H → ℝ} {g : H → H} {r : H → EReal}
    {xBar : H} (hr : TauCeti.IsProper r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hf : StrongConvexOn {y | r y ≠ ⊤} α f)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (g xBar)) xBar)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f r xBar ≤ TauCeti.erealCompositeObj f r z) :
    ∀ y : H, r y ≠ ⊤ →
      TauCeti.compositeObj f r xBar + (α / 2) * ‖y - xBar‖ ^ 2 ≤ TauCeti.compositeObj f r y := by
  have hsub := neg_mem_subdifferential_of_forall_erealCompositeObj_le hr hr_conv hf_deriv hmin
  have hx_top : r xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub
  intro y hy
  have hr_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hy
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hr_le
  have hf_le := hf.add_add_le_of_hasFDerivWithinAt hx_top hy hf_deriv.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at hf_le
  simp only [TauCeti.compositeObj_def]
  linarith

/-- **Uniqueness of composite minimizers under strong convexity**: if `0 < α`, `r` is proper with
convex real epigraph, `f` is `α`-strongly convex on `{y | r y ≠ ⊤}` with Fréchet gradients at
`x₁` and `x₂`, and both `x₁` and `x₂` globally minimize `TauCeti.erealCompositeObj f r`, then
`x₁ = x₂`. -/
theorem eq_of_forall_erealCompositeObj_le_of_strongConvexOn {α : ℝ} {f : H → ℝ} {g : H → H}
    {r : H → EReal} {x₁ x₂ : H} (hα : 0 < α) (hr : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hf : StrongConvexOn {y | r y ≠ ⊤} α f)
    (hf_x₁ : HasFDerivAt f (innerSL ℝ (g x₁)) x₁)
    (hf_x₂ : HasFDerivAt f (innerSL ℝ (g x₂)) x₂)
    (hmin₁ : ∀ z : H, TauCeti.erealCompositeObj f r x₁ ≤ TauCeti.erealCompositeObj f r z)
    (hmin₂ : ∀ z : H, TauCeti.erealCompositeObj f r x₂ ≤ TauCeti.erealCompositeObj f r z) :
    x₁ = x₂ := by
  have hx₁_top : r x₁ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (neg_mem_subdifferential_of_forall_erealCompositeObj_le hr hr_conv hf_x₁ hmin₁)
  have hx₂_top : r x₂ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (neg_mem_subdifferential_of_forall_erealCompositeObj_le hr hr_conv hf_x₂ hmin₂)
  have hq₁ := compositeObj_add_half_mul_norm_sq_le hr hr_conv hf hf_x₁ hmin₁ x₂ hx₂_top
  have hq₂ := compositeObj_add_half_mul_norm_sq_le hr hr_conv hf hf_x₂ hmin₂ x₁ hx₁_top
  rw [norm_sub_rev x₁ x₂] at hq₂
  have hsq : α * ‖x₂ - x₁‖ ^ 2 ≤ 0 := by linarith
  have hnorm0 : ‖x₂ - x₁‖ = 0 := by
    have hle : ‖x₂ - x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hα
    exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

/-- **Composite minimizer perturbation without convexity of `f₂`**: if `f₁` is `α`-strongly convex
(`0 < α`) on `{y | r y ≠ ⊤}` with Fréchet gradients `g₁ x₁` at `x₁` and `g₁ x₂` at `x₂`, `f₂`
has Fréchet gradient `g₂ x₂` at `x₂`, `x₁` minimizes `f₁ + r`, `x₂` minimizes `f₂ + r`, `r` is
proper with convex real epigraph, and `‖g₁ x₂ - g₂ x₂‖ ≤ M`, then `‖x₁ - x₂‖ ≤ M / α`. -/
theorem norm_sub_le_of_forall_erealCompositeObj_le {α M : ℝ} {f₁ f₂ : H → ℝ} {g₁ g₂ : H → H}
    {r : H → EReal} {x₁ x₂ : H} (hα : 0 < α) (hr : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hf₁ : StrongConvexOn {y | r y ≠ ⊤} α f₁)
    (hf₁_x₁ : HasFDerivAt f₁ (innerSL ℝ (g₁ x₁)) x₁)
    (hf₁_x₂ : HasFDerivAt f₁ (innerSL ℝ (g₁ x₂)) x₂)
    (hf₂_x₂ : HasFDerivAt f₂ (innerSL ℝ (g₂ x₂)) x₂)
    (hmin₁ : ∀ z : H, TauCeti.erealCompositeObj f₁ r x₁ ≤ TauCeti.erealCompositeObj f₁ r z)
    (hmin₂ : ∀ z : H, TauCeti.erealCompositeObj f₂ r x₂ ≤ TauCeti.erealCompositeObj f₂ r z)
    (hM : ‖g₁ x₂ - g₂ x₂‖ ≤ M) :
    ‖x₁ - x₂‖ ≤ M / α := by
  have hsub₁ := neg_mem_subdifferential_of_forall_erealCompositeObj_le hr hr_conv hf₁_x₁ hmin₁
  have hsub₂ := neg_mem_subdifferential_of_forall_erealCompositeObj_le hr hr_conv hf₂_x₂ hmin₂
  have hx₁_top : r x₁ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub₁
  have hx₂_top : r x₂ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub₂
  have hmono_r := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hsub₁ hsub₂
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right] at hmono_r
  have h1 := hf₁.add_add_le_of_hasFDerivWithinAt hx₁_top hx₂_top hf₁_x₁.hasFDerivWithinAt
  have h2 := hf₁.add_add_le_of_hasFDerivWithinAt hx₂_top hx₁_top hf₁_x₂.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev x₂ x₁] at h1
  have hmono_f₁ : α * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g₁ x₁ - g₁ x₂, x₁ - x₂⟫_ℝ := by
    have hneg : ⟪g₁ x₁, x₂ - x₁⟫_ℝ = -⟪g₁ x₁, x₁ - x₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left]
    linarith
  have hsub_inner : ⟪g₁ x₁, x₁ - x₂⟫_ℝ ≤ ⟪g₂ x₂, x₁ - x₂⟫_ℝ := by
    have hL : ⟪g₁ x₁, x₁ - x₂⟫_ℝ = -⟪x₂ - x₁, g₁ x₁⟫_ℝ := by
      rw [real_inner_comm, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_left]
    have hR : ⟪g₂ x₂, x₁ - x₂⟫_ℝ = -⟪x₂ - x₁, g₂ x₂⟫_ℝ := by
      rw [real_inner_comm, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_left]
    rw [hL, hR]
    exact hmono_r
  have hbound : α * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g₂ x₂ - g₁ x₂, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left] at hmono_f₁ ⊢
    linarith
  have hcs : ⟪g₂ x₂ - g₁ x₂, x₁ - x₂⟫_ℝ ≤ M * ‖x₁ - x₂‖ :=
    (real_inner_le_norm _ _).trans
      (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hsq : α * ‖x₁ - x₂‖ ^ 2 ≤ M * ‖x₁ - x₂‖ := hbound.trans hcs
  by_cases hzero : ‖x₁ - x₂‖ = 0
  · rw [hzero]
    exact div_nonneg ((norm_nonneg _).trans hM) hα.le
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [le_div_iff₀ hα]
    have hmul : (‖x₁ - x₂‖ * α) * ‖x₁ - x₂‖ ≤ M * ‖x₁ - x₂‖ := by linarith [sq ‖x₁ - x₂‖]
    exact le_of_mul_le_mul_right hmul hpos

end OptimalityAndStability

end CompositeEquilibrium

/-! ### Best-response contraction and composite performative equilibrium existence -/

section BestResponseAndContraction

/-- Canonical composite best-response map selecting a global minimizer of
`TauCeti.erealCompositeObj (f x) r` in the effective domain of `r` whenever one exists, and
defaulting to `x` otherwise. -/
noncomputable def compositeBestResp {H : Type*} (f : H → H → ℝ) (r : H → EReal) (x : H) : H := by
  classical
  exact if h : ∃ xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj (f x) r xHat ≤ TauCeti.erealCompositeObj (f x) r y
    then h.choose else x

/-- Definitional `dite` formula for `compositeBestResp`. -/
theorem compositeBestResp_def {H : Type*} (f : H → H → ℝ) (r : H → EReal) (x : H) :
    compositeBestResp f r x = by
      classical
      exact if h : ∃ xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
          ∀ y : H, TauCeti.erealCompositeObj (f x) r xHat ≤ TauCeti.erealCompositeObj (f x) r y
        then h.choose else x :=
  rfl

/-- Outside the set of states `x` admitting a finite-regularizer composite minimizer,
`compositeBestResp f r x` defaults to `x`. -/
theorem compositeBestResp_of_not_exists {H : Type*} {f : H → H → ℝ} {r : H → EReal} {x : H}
    (h : ¬ ∃ xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj (f x) r xHat ≤ TauCeti.erealCompositeObj (f x) r y) :
    compositeBestResp f r x = x := by
  classical
  rw [compositeBestResp_def]
  exact dite_eq_right h

/-- Whenever a finite-regularizer minimizer of `TauCeti.erealCompositeObj (f x) r` exists,
`compositeBestResp f r x` attains finite regularizer value and globally minimizes
`TauCeti.erealCompositeObj (f x) r`. -/
theorem compositeBestResp_spec_of_exists {H : Type*} {f : H → H → ℝ} {r : H → EReal} {x : H}
    (h : ∃ xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj (f x) r xHat ≤ TauCeti.erealCompositeObj (f x) r y) :
    (r (compositeBestResp f r x) ≠ ⊥ ∧ r (compositeBestResp f r x) ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj (f x) r (compositeBestResp f r x) ≤
        TauCeti.erealCompositeObj (f x) r y := by
  classical
  have hd : compositeBestResp f r x = h.choose := by
    rw [compositeBestResp_def]
    exact dite_eq_left h
  rw [hd]
  exact h.choose_spec

/-- Any fixed point of `compositeBestResp f r` at a state admitting a finite-regularizer minimizer
is a composite performative equilibrium. -/
theorem isCompositeEquilibrium_of_compositeBestResp_eq {H : Type*} {f : H → H → ℝ}
    {r : H → EReal} {xBar : H}
    (h : ∃ xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj (f xBar) r xHat ≤
        TauCeti.erealCompositeObj (f xBar) r y)
    (hfix : compositeBestResp f r xBar = xBar) :
    IsCompositeEquilibrium f r xBar := by
  rw [isCompositeEquilibrium_iff]
  have hspec := compositeBestResp_spec_of_exists h
  rwa [hfix] at hspec

section HilbertContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma strongConvexOn_setOf_ne_top {α : ℝ} {f : H → ℝ} {r : H → EReal}
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hf : StrongConvexOn univ α f) :
    StrongConvexOn {y | r y ≠ ⊤} α f :=
  ⟨TauCeti.convex_setOf_ne_top hr_conv,
    fun _ _ _ _ _ _ ha hb hab ↦ hf.2 (mem_univ _) (mem_univ _) ha hb hab⟩

/-- **Banach contraction of the proximal-gradient operator**: for an `α`-strongly convex
(`0 < α`), `L`-smooth (`0 < L`) function `f₀` with gradient `g₀` and a proper, lower
semicontinuous, epigraph-convex `r`, `TauCeti.proxGradStep g₀ r γ` is a strict contraction with
factor `1 - α * γ` whenever `0 < γ`, `(γ : ℝ) ≤ 2 / (α + L)`, and `α * (γ : ℝ) ≤ 1`. -/
theorem contractingWith_proxGradStep {α L : ℝ} {f₀ : H → ℝ} {g₀ : H → H} {r : H → EReal}
    {γ : ℝ≥0} (hα : 0 < α) (hL : 0 < L) (hf₀ : StrongConvexOn univ α f₀)
    (hsmooth : TauCeti.HasLipschitzGrad L f₀ g₀) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hγ : 0 < γ) (hγ_le : (γ : ℝ) ≤ 2 / (α + L)) (hαγ : α * (γ : ℝ) ≤ 1)
    [CompleteSpace H] :
    ContractingWith (Real.toNNReal (1 - α * (γ : ℝ))) (TauCeti.proxGradStep g₀ r γ) := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hαγ_pos : 0 < α * (γ : ℝ) := mul_pos hα hγ_pos
  have h1_lt : 1 - α * (γ : ℝ) < 1 := sub_lt_self 1 hαγ_pos
  refine ⟨Real.toNNReal_lt_one.2 h1_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.coe_toNNReal (1 - α * (γ : ℝ)) (sub_nonneg.2 hαγ)]
  have hprox := (TauCeti.lipschitzWith_proximalMap hr hr_conv hr_lsc hγ).dist_le_mul
    (u - (γ : ℝ) • g₀ u) (v - (γ : ℝ) • g₀ v)
  rw [NNReal.coe_one, one_mul, dist_eq_norm,
    ← TauCeti.proxGradStep_def g₀ r γ u, ← TauCeti.proxGradStep_def g₀ r γ v] at hprox
  have hgrad := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hα hL hf₀
    hsmooth hγ_pos.le hγ_le hαγ u v
  simp only [dist_eq_norm] at hprox ⊢
  exact hprox.trans hgrad

/-- **Existence and uniqueness of composite minimizers on a Hilbert space**: if `0 < α`, `f₀` is
`α`-strongly convex on `Set.univ` and `L`-smooth (`TauCeti.HasLipschitzGrad L f₀ g₀`), and `r` is
proper, lower semicontinuous, and epigraph-convex on a complete real Hilbert space `H`, then
`TauCeti.erealCompositeObj f₀ r` admits a unique global minimizer in `{y | r y ≠ ⊥ ∧ r y ≠ ⊤}`. -/
theorem existsUnique_forall_erealCompositeObj_le [CompleteSpace H] {α L : ℝ} {f₀ : H → ℝ}
    {g₀ : H → H} {r : H → EReal} (hα : 0 < α) (hf₀ : StrongConvexOn univ α f₀)
    (hsmooth : TauCeti.HasLipschitzGrad L f₀ g₀) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) :
    ∃! xHat : H, (r xHat ≠ ⊥ ∧ r xHat ≠ ⊤) ∧
      ∀ y : H, TauCeti.erealCompositeObj f₀ r xHat ≤ TauCeti.erealCompositeObj f₀ r y := by
  let L' : ℝ := max L α
  have hL' : 0 < L' := hα.trans_le (le_max_right L α)
  have hsmooth' : TauCeti.HasLipschitzGrad L' f₀ g₀ := hsmooth.mono (le_max_left L α)
  have hsum_pos : 0 < α + L' := add_pos hα hL'
  let γ_real : ℝ := 1 / (α + L')
  have hγ_pos : 0 < γ_real := one_div_pos.2 hsum_pos
  let γ : ℝ≥0 := ⟨γ_real, hγ_pos.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hγ_pos
  have hγ_le : (γ : ℝ) ≤ 2 / (α + L') :=
    div_le_div_of_nonneg_right one_le_two hsum_pos.le
  have hαγ : α * (γ : ℝ) ≤ 1 := by
    change α * (1 / (α + L')) ≤ 1
    rw [mul_one_div, div_le_one hsum_pos]
    linarith [hL'.le]
  have hcontr := contractingWith_proxGradStep hα hL' hf₀ hsmooth' hr hr_lsc hr_conv hγ hγ_le hαγ
  set T : H → H := TauCeti.proxGradStep g₀ r γ
  let xHat : H := hcontr.fixedPoint T
  have hfix : T xHat = xHat := hcontr.fixedPoint_isFixedPt
  have hf₀_conv : ConvexOn ℝ univ f₀ :=
    hf₀.convexOn (fun z ↦ mul_nonneg (div_nonneg hα.le zero_le_two) (sq_nonneg z))
  have hmin : ∀ y : H, TauCeti.erealCompositeObj f₀ r xHat ≤ TauCeti.erealCompositeObj f₀ r y :=
    (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hr hr_lsc hr_conv hγ hf₀_conv
      hsmooth.hasFDerivAt xHat).1 hfix
  have hx_top : r xHat ≠ ⊤ := by
    rw [← hfix]
    exact TauCeti.apply_proxGradStep_ne_top g₀ hr hr_lsc hr_conv hγ xHat
  refine ⟨xHat, ⟨⟨hr.ne_bot xHat, hx_top⟩, hmin⟩, fun y hy ↦ ?_⟩
  exact eq_of_forall_erealCompositeObj_le_of_strongConvexOn hα hr hr_conv
    (strongConvexOn_setOf_ne_top hr_conv hf₀) (hsmooth.hasFDerivAt y) (hsmooth.hasFDerivAt xHat)
    hy.2 hmin

section BestRespProperties

variable [CompleteSpace H] {α L : ℝ} {f : H → H → ℝ} {g : H → H → H} {r : H → EReal}

/-- Under Hilbert strong convexity, `L`-smoothness, and proper lsc convexity of `r`,
`compositeBestResp f r x` is not `⊥` under `r`. -/
theorem compositeBestResp_ne_bot (hα : 0 < α) (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (x : H) :
    r (compositeBestResp f r x) ≠ ⊥ :=
  (compositeBestResp_spec_of_exists
    (existsUnique_forall_erealCompositeObj_le hα (hf x) (hsmooth x) hr hr_lsc hr_conv).exists).1.1

/-- Under Hilbert strong convexity, `L`-smoothness, and proper lsc convexity of `r`,
`compositeBestResp f r x` lies in the effective domain `{y | r y ≠ ⊤}`. -/
theorem compositeBestResp_ne_top (hα : 0 < α) (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (x : H) :
    r (compositeBestResp f r x) ≠ ⊤ :=
  (compositeBestResp_spec_of_exists
    (existsUnique_forall_erealCompositeObj_le hα (hf x) (hsmooth x) hr hr_lsc hr_conv).exists).1.2

/-- Under Hilbert strong convexity, `L`-smoothness, and proper lsc convexity of `r`,
`compositeBestResp f r x` globally minimizes `TauCeti.erealCompositeObj (f x) r`. -/
theorem compositeBestResp_le (hα : 0 < α) (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (x y : H) :
    TauCeti.erealCompositeObj (f x) r (compositeBestResp f r x) ≤
      TauCeti.erealCompositeObj (f x) r y :=
  (compositeBestResp_spec_of_exists
    (existsUnique_forall_erealCompositeObj_le hα (hf x) (hsmooth x) hr hr_lsc hr_conv).exists).2 y

/-- Uniqueness identification for `compositeBestResp`: any global minimizer of
`TauCeti.erealCompositeObj (f x) r` coincides with `compositeBestResp f r x`. -/
theorem compositeBestResp_eq_of_forall_erealCompositeObj_le (hα : 0 < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    {x xHat : H}
    (hmin : ∀ y : H, TauCeti.erealCompositeObj (f x) r xHat ≤ TauCeti.erealCompositeObj (f x) r y) :
    compositeBestResp f r x = xHat :=
  eq_of_forall_erealCompositeObj_le_of_strongConvexOn hα hr hr_conv
    (strongConvexOn_setOf_ne_top hr_conv (hf x))
    ((hsmooth x).hasFDerivAt (compositeBestResp f r x)) ((hsmooth x).hasFDerivAt xHat)
    (compositeBestResp_le hα hf hsmooth hr hr_lsc hr_conv x) hmin

/-- **Fixed-point characterization of composite performative equilibrium**: under strong convexity,
`L`-smoothness, and proper lsc convexity of `r`, `xBar` is a composite performative equilibrium if
and only if `compositeBestResp f r xBar = xBar`. -/
theorem isCompositeEquilibrium_iff_compositeBestResp_eq (hα : 0 < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (xBar : H) :
    IsCompositeEquilibrium f r xBar ↔ compositeBestResp f r xBar = xBar := by
  constructor
  · intro heq
    exact compositeBestResp_eq_of_forall_erealCompositeObj_le hα hf hsmooth hr hr_lsc hr_conv heq.le
  · intro hfix
    exact isCompositeEquilibrium_of_compositeBestResp_eq
      (existsUnique_forall_erealCompositeObj_le hα (hf xBar) (hsmooth xBar) hr hr_lsc
        hr_conv).exists hfix

/-- **Best-response Lipschitz sensitivity**: if `f x` is `α`-strongly convex (`0 < α`) and
`L`-smooth with gradient `g x`, `r` is proper, lsc, and epigraph-convex, and
`‖g x w - g y w‖ ≤ M * dist x y` for all `x, y, w : H`, then
`dist (compositeBestResp f r x) (compositeBestResp f r y) ≤ (M / α) * dist x y`. -/
theorem dist_compositeBestResp_le {M : ℝ} (hα : 0 < α) (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y) (x y : H) :
    dist (compositeBestResp f r x) (compositeBestResp f r y) ≤ (M / α) * dist x y := by
  rw [dist_eq_norm]
  simpa only [mul_div_right_comm] using norm_sub_le_of_forall_erealCompositeObj_le hα hr hr_conv
    (strongConvexOn_setOf_ne_top hr_conv (hf x))
    ((hsmooth x).hasFDerivAt (compositeBestResp f r x))
    ((hsmooth x).hasFDerivAt (compositeBestResp f r y))
    ((hsmooth y).hasFDerivAt (compositeBestResp f r y))
    (compositeBestResp_le hα hf hsmooth hr hr_lsc hr_conv x)
    (compositeBestResp_le hα hf hsmooth hr hr_lsc hr_conv y)
    (hM x y (compositeBestResp f r y))

/-- **`ContractingWith` for the composite best-response map**: when `0 ≤ M < α` and
`‖g x w - g y w‖ ≤ M * dist x y`, `compositeBestResp f r` is a Banach contraction with constant
`Real.toNNReal (M / α)`. -/
theorem contractingWith_compositeBestResp {M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) (hMα : M < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y) :
    ContractingWith (Real.toNNReal (M / α)) (compositeBestResp f r) := by
  refine ⟨Real.toNNReal_lt_one.2 ((div_lt_one hα).2 hMα),
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal (M / α) (div_nonneg hM0 hα.le)]
  exact dist_compositeBestResp_le hα hf hsmooth hr hr_lsc hr_conv hM x y

/-- **Existence and uniqueness of composite performative equilibrium under contraction (`M < α`)**:
on a complete real Hilbert space `H`, if `0 ≤ M < α`, `r` is proper, lower semicontinuous, and
epigraph-convex, `f x` is `α`-strongly convex and `L`-smooth with gradient `g x`, and
`‖g x w - g y w‖ ≤ M * dist x y`, then there exists a unique composite performative equilibrium
`xBar : H`. -/
theorem existsUnique_isCompositeEquilibrium {M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) (hMα : M < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y) :
    ∃! xBar : H, IsCompositeEquilibrium f r xBar := by
  have hcontr := contractingWith_compositeBestResp hα hM0 hMα hf hsmooth hr hr_lsc hr_conv hM
  let xBar : H := hcontr.fixedPoint (compositeBestResp f r)
  have hxBar : IsCompositeEquilibrium f r xBar :=
    (isCompositeEquilibrium_iff_compositeBestResp_eq hα hf hsmooth hr hr_lsc hr_conv xBar).2
      hcontr.fixedPoint_isFixedPt
  refine ⟨xBar, hxBar, fun y hy ↦ ?_⟩
  exact hcontr.fixedPoint_unique
    ((isCompositeEquilibrium_iff_compositeBestResp_eq hα hf hsmooth hr hr_lsc hr_conv y).1 hy)

/-- **Linear convergence of repeated composite minimization**: under `0 ≤ M`, iterates
`(compositeBestResp f r)^[t] x₀` satisfy the geometric bound `(M / α) ^ t * dist x₀ xBar` at any
composite performative equilibrium `xBar`. -/
theorem dist_iterate_compositeBestResp_le {M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y)
    {xBar : H} (hxBar : IsCompositeEquilibrium f r xBar) (x₀ : H) (t : ℕ) :
    dist ((compositeBestResp f r)^[t] x₀) xBar ≤ (M / α) ^ t * dist x₀ xBar := by
  have hfix : compositeBestResp f r xBar = xBar :=
    (isCompositeEquilibrium_iff_compositeBestResp_eq hα hf hsmooth hr hr_lsc hr_conv xBar).1 hxBar
  have hrate : 0 ≤ M / α := div_nonneg hM0 hα.le
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hstep := dist_compositeBestResp_le hα hf hsmooth hr hr_lsc hr_conv hM
      ((compositeBestResp f r)^[t] x₀) xBar
    rw [hfix] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hrate)

/-- **A priori geometric iterate bound for repeated composite minimization**. -/
theorem apriori_dist_iterate_compositeBestResp_le {M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) (hMα : M < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y)
    {xBar : H} (hxBar : IsCompositeEquilibrium f r xBar) (x₀ : H) (t : ℕ) :
    dist ((compositeBestResp f r)^[t] x₀) xBar ≤
      dist x₀ (compositeBestResp f r x₀) * (M / α) ^ t / (1 - M / α) := by
  have hcontr := contractingWith_compositeBestResp hα hM0 hMα hf hsmooth hr hr_lsc hr_conv hM
  have hfix : compositeBestResp f r xBar = xBar :=
    (isCompositeEquilibrium_iff_compositeBestResp_eq hα hf hsmooth hr hr_lsc hr_conv xBar).1 hxBar
  have huniq : xBar = hcontr.fixedPoint (compositeBestResp f r) :=
    hcontr.fixedPoint_unique hfix
  rw [huniq]
  simpa only [Real.coe_toNNReal (M / α) (div_nonneg hM0 hα.le)] using
    hcontr.apriori_dist_iterate_fixedPoint_le x₀ t

/-- **Convergence of repeated composite minimization**: under `0 ≤ M < α`,
`Tendsto (fun t ↦ (compositeBestResp f r)^[t] x₀) atTop (𝓝 xBar)`. -/
theorem tendsto_iterate_compositeBestResp {M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) (hMα : M < α)
    (hf : ∀ x, StrongConvexOn univ α (f x))
    (hsmooth : ∀ x, TauCeti.HasLipschitzGrad L (f x) (g x)) (hr : TauCeti.IsProper r)
    (hr_lsc : LowerSemicontinuous r) (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hM : ∀ x y w : H, ‖g x w - g y w‖ ≤ M * dist x y)
    {xBar : H} (hxBar : IsCompositeEquilibrium f r xBar) (x₀ : H) :
    Tendsto (fun t ↦ (compositeBestResp f r)^[t] x₀) atTop (𝓝 xBar) := by
  have hcontr := contractingWith_compositeBestResp hα hM0 hMα hf hsmooth hr hr_lsc hr_conv hM
  have hfix : compositeBestResp f r xBar = xBar :=
    (isCompositeEquilibrium_iff_compositeBestResp_eq hα hf hsmooth hr hr_lsc hr_conv xBar).1 hxBar
  have huniq : xBar = hcontr.fixedPoint (compositeBestResp f r) :=
    hcontr.fixedPoint_unique hfix
  rw [huniq]
  exact hcontr.tendsto_iterate_fixedPoint x₀

end BestRespProperties

end HilbertContraction

section ExpectedLossContraction

variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Z]

private lemma expected_loss_strongConvexOn {D : H → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    {α : ℝ} {ℓ : H → Z → ℝ} (hℓ : ∀ z : Z, StrongConvexOn univ α (fun w ↦ ℓ w z))
    (hintℓ : ∀ x w : H, Integrable (ℓ w) (D x)) (x : H) :
    StrongConvexOn univ α (fun w ↦ ∫ z, ℓ w z ∂(D x)) :=
  strongConvexOn_integral convex_univ hℓ (fun w _ ↦ hintℓ x w)

private lemma expected_loss_hasLipschitzGrad {D : H → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    {L : ℝ} {ℓ : H → Z → ℝ} {gℓ : H → Z → H} (hL : 0 ≤ L)
    (hderiv : ∀ x w : H,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, gℓ w z ∂(D x))) w)
    (hg_x : ∀ w₁ w₂ : H, ∀ z : Z, ‖gℓ w₁ z - gℓ w₂ z‖ ≤ L * ‖w₁ - w₂‖)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x)) (x : H) :
    TauCeti.HasLipschitzGrad L (fun w ↦ ∫ z, ℓ w z ∂(D x)) (fun w ↦ ∫ z, gℓ w z ∂(D x)) :=
  ⟨hL, hderiv x, fun w₁ w₂ ↦
    norm_integral_sub_integral_le_of_pointwise (hg_x w₁ w₂) (hintg x w₁) (hintg x w₂)⟩

section

variable [PseudoMetricSpace Z]

private lemma expected_loss_grad_shift {D : H → Measure Z} {ε β : ℝ}
    (hD : IsEpsilonSensitive D ε) (hβ : 0 ≤ β) {gℓ : H → Z → H}
    (hg_z : ∀ w : H, ∀ z₁ z₂ : Z, ‖gℓ w z₁ - gℓ w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x)) (x y w : H) :
    ‖∫ z, gℓ w z ∂(D x) - ∫ z, gℓ w z ∂(D y)‖ ≤ (β * ε) * dist x y :=
  norm_integral_grad_sub_le_of_isEpsilonSensitive hD hβ (hg_z w) hd (hintg x w) (hintg y w)

variable [CompleteSpace H]

/-- **Expected-loss best-response contraction (`β * ε < α`)**: for an `ε`-sensitive family
`D : H → Measure Z` of probability measures, `α`-strongly convex (`0 < α`) and `L`-smooth
pointwise losses `ℓ · z` with `β`-Lipschitz-in-`z` gradients `gℓ w ·`, and proper lsc convex `r`,
the composite expected-loss best-response map is `ContractingWith (Real.toNNReal (β * ε / α))`. -/
theorem contractingWith_compositeBestResp_expected_loss {D : H → Measure Z}
    [∀ x, IsProbabilityMeasure (D x)] {ε α β L : ℝ} (hD : IsEpsilonSensitive D ε)
    (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hcontr : β * ε < α) {ℓ : H → Z → ℝ}
    {gℓ : H → Z → H} {r : H → EReal} (hr : TauCeti.IsProper r) (hr_lsc : LowerSemicontinuous r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hℓ_sc : ∀ z : Z, StrongConvexOn univ α (fun w ↦ ℓ w z))
    (hintℓ : ∀ x w : H, Integrable (ℓ w) (D x))
    (hderiv : ∀ x w : H,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, gℓ w z ∂(D x))) w)
    (hg_x : ∀ w₁ w₂ : H, ∀ z : Z, ‖gℓ w₁ z - gℓ w₂ z‖ ≤ L * ‖w₁ - w₂‖)
    (hg_z : ∀ w : H, ∀ z₁ z₂ : Z, ‖gℓ w z₁ - gℓ w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x)) :
    ContractingWith (Real.toNNReal (β * ε / α))
      (compositeBestResp (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r) :=
  contractingWith_compositeBestResp hα (mul_nonneg hβ hD.nonneg) hcontr
    (expected_loss_strongConvexOn hℓ_sc hintℓ)
    (expected_loss_hasLipschitzGrad hL hderiv hg_x hintg) hr hr_lsc hr_conv
    (expected_loss_grad_shift hD hβ hg_z hd hintg)

/-- **Existence and uniqueness of expected-loss composite performative equilibrium under
`β * ε < α`**. -/
theorem existsUnique_isCompositeEquilibrium_expected_loss {D : H → Measure Z}
    [∀ x, IsProbabilityMeasure (D x)] {ε α β L : ℝ} (hD : IsEpsilonSensitive D ε)
    (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hcontr : β * ε < α) {ℓ : H → Z → ℝ}
    {gℓ : H → Z → H} {r : H → EReal} (hr : TauCeti.IsProper r) (hr_lsc : LowerSemicontinuous r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hℓ_sc : ∀ z : Z, StrongConvexOn univ α (fun w ↦ ℓ w z))
    (hintℓ : ∀ x w : H, Integrable (ℓ w) (D x))
    (hderiv : ∀ x w : H,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, gℓ w z ∂(D x))) w)
    (hg_x : ∀ w₁ w₂ : H, ∀ z : Z, ‖gℓ w₁ z - gℓ w₂ z‖ ≤ L * ‖w₁ - w₂‖)
    (hg_z : ∀ w : H, ∀ z₁ z₂ : Z, ‖gℓ w z₁ - gℓ w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x)) :
    ∃! xBar : H, IsCompositeEquilibrium (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r xBar :=
  existsUnique_isCompositeEquilibrium hα (mul_nonneg hβ hD.nonneg) hcontr
    (expected_loss_strongConvexOn hℓ_sc hintℓ)
    (expected_loss_hasLipschitzGrad hL hderiv hg_x hintg) hr hr_lsc hr_conv
    (expected_loss_grad_shift hD hβ hg_z hd hintg)

/-- **Linear convergence of repeated minimization for expected-loss composite equilibria**:
`(compositeBestResp (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r)^[t] x₀` satisfies the geometric bound
`(β * ε / α) ^ t * dist x₀ xBar` at any composite equilibrium `xBar`. -/
theorem dist_iterate_compositeBestResp_expected_loss_le {D : H → Measure Z}
    [∀ x, IsProbabilityMeasure (D x)] {ε α β L : ℝ} (hD : IsEpsilonSensitive D ε)
    (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) {ℓ : H → Z → ℝ}
    {gℓ : H → Z → H} {r : H → EReal} (hr : TauCeti.IsProper r) (hr_lsc : LowerSemicontinuous r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hℓ_sc : ∀ z : Z, StrongConvexOn univ α (fun w ↦ ℓ w z))
    (hintℓ : ∀ x w : H, Integrable (ℓ w) (D x))
    (hderiv : ∀ x w : H,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, gℓ w z ∂(D x))) w)
    (hg_x : ∀ w₁ w₂ : H, ∀ z : Z, ‖gℓ w₁ z - gℓ w₂ z‖ ≤ L * ‖w₁ - w₂‖)
    (hg_z : ∀ w : H, ∀ z₁ z₂ : Z, ‖gℓ w z₁ - gℓ w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x))
    {xBar : H} (hxBar : IsCompositeEquilibrium (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r xBar)
    (x₀ : H) (t : ℕ) :
    dist ((compositeBestResp (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r)^[t] x₀) xBar ≤
      (β * ε / α) ^ t * dist x₀ xBar :=
  dist_iterate_compositeBestResp_le hα (mul_nonneg hβ hD.nonneg)
    (expected_loss_strongConvexOn hℓ_sc hintℓ)
    (expected_loss_hasLipschitzGrad hL hderiv hg_x hintg) hr hr_lsc hr_conv
    (expected_loss_grad_shift hD hβ hg_z hd hintg) hxBar x₀ t

/-- **Convergence of repeated expected-loss composite minimization** under `β * ε < α`. -/
theorem tendsto_iterate_compositeBestResp_expected_loss {D : H → Measure Z}
    [∀ x, IsProbabilityMeasure (D x)] {ε α β L : ℝ} (hD : IsEpsilonSensitive D ε)
    (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hcontr : β * ε < α) {ℓ : H → Z → ℝ}
    {gℓ : H → Z → H} {r : H → EReal} (hr : TauCeti.IsProper r) (hr_lsc : LowerSemicontinuous r)
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hℓ_sc : ∀ z : Z, StrongConvexOn univ α (fun w ↦ ℓ w z))
    (hintℓ : ∀ x w : H, Integrable (ℓ w) (D x))
    (hderiv : ∀ x w : H,
      HasFDerivAt (fun a ↦ ∫ z, ℓ a z ∂(D x)) (innerSL ℝ (∫ z, gℓ w z ∂(D x))) w)
    (hg_x : ∀ w₁ w₂ : H, ∀ z : Z, ‖gℓ w₁ z - gℓ w₂ z‖ ≤ L * ‖w₁ - w₂‖)
    (hg_z : ∀ w : H, ∀ z₁ z₂ : Z, ‖gℓ w z₁ - gℓ w z₂‖ ≤ β * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg : ∀ x w : H, Integrable (gℓ w) (D x))
    {xBar : H} (hxBar : IsCompositeEquilibrium (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r xBar)
    (x₀ : H) :
    Tendsto (fun t ↦ (compositeBestResp (fun x w ↦ ∫ z, ℓ w z ∂(D x)) r)^[t] x₀) atTop
      (𝓝 xBar) :=
  tendsto_iterate_compositeBestResp hα (mul_nonneg hβ hD.nonneg) hcontr
    (expected_loss_strongConvexOn hℓ_sc hintℓ)
    (expected_loss_hasLipschitzGrad hL hderiv hg_x hintg) hr hr_lsc hr_conv
    (expected_loss_grad_shift hD hβ hg_z hd hintg) hxBar x₀

end

end ExpectedLossContraction

end BestResponseAndContraction

/-! ### Compact convex existence via Kakutani's fixed-point theorem -/

section CompactConvexKakutani

/-- **Compact convex performative equilibrium via Kakutani**: on a nonempty compact convex subset
`K` of a finite-dimensional real normed space `E`, if `φ : E → E → ℝ` is jointly continuous on
`K ×ˢ K` (`ContinuousOn φ.uncurry (K ×ˢ K)`) and convex on `K` in its second argument for each
`x ∈ K`, then there exists `xBar ∈ K` minimizing `φ xBar` on `K`. -/
theorem exists_isMinOn_of_continuousOn_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {φ : E → E → ℝ} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hcont : ContinuousOn φ.uncurry (K ×ˢ K)) (hconv : ∀ x ∈ K, ConvexOn ℝ K (φ x)) :
    ∃ xBar ∈ K, IsMinOn (φ xBar) K xBar := by
  let Φ : E → Set E := fun x ↦ {y ∈ K | IsMinOn (φ x) K y}
  have hΦ_sub : ∀ x ∈ K, Φ x ⊆ K := fun x _ _ hy ↦ hy.1
  have hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty := fun x hx ↦ by
    have hcont_x : ContinuousOn (φ x) K :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
    obtain ⟨y, hyK, hy_min⟩ := hK_compact.exists_isMinOn hne hcont_x
    exact ⟨y, hyK, hy_min⟩
  have hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x) := fun x hx y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    refine ⟨hK_convex hy₁.1 hy₂.1 ha hb hab, isMinOn_iff.2 fun z hz ↦ ?_⟩
    have hc := (hconv x hx).2 hy₁.1 hy₂.1 ha hb hab
    have h1 : φ x y₁ ≤ φ x z := isMinOn_iff.1 hy₁.2 z hz
    have h2 : φ x y₂ ≤ φ x z := isMinOn_iff.1 hy₂.2 z hz
    simp only [smul_eq_mul] at hc
    have hlin : a * φ x y₁ + b * φ x y₂ ≤ (a + b) * φ x z := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    rw [hab, one_mul] at hlin
    exact hc.trans hlin
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff_seq]
    intro xseq yseq x y hx hy hxseq hyseq hmem htx hty
    refine ⟨hy, isMinOn_iff.2 fun z hz ↦ ?_⟩
    have h_le : ∀ n : ℕ, φ (xseq n) (yseq n) ≤ φ (xseq n) z := fun n ↦
      isMinOn_iff.1 (hmem n).2 z hz
    have hlim_lhs : Tendsto (fun n ↦ φ (xseq n) (yseq n)) atTop (𝓝 (φ x y)) := by
      have hpair : Tendsto (fun n ↦ (xseq n, yseq n)) atTop (𝓝[K ×ˢ K] (x, y)) :=
        tendsto_nhdsWithin_iff.2
          ⟨htx.prodMk_nhds hty, Eventually.of_forall fun n ↦ ⟨hxseq n, hyseq n⟩⟩
      exact (hcont (x, y) ⟨hx, hy⟩).tendsto.comp hpair
    have hlim_rhs : Tendsto (fun n ↦ φ (xseq n) z) atTop (𝓝 (φ x z)) := by
      have hpair : Tendsto (fun n ↦ (xseq n, z)) atTop (𝓝[K ×ˢ K] (x, z)) :=
        tendsto_nhdsWithin_iff.2
          ⟨htx.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun n ↦ ⟨hxseq n, hz⟩⟩
      exact (hcont (x, z) ⟨hx, hz⟩).tendsto.comp hpair
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall h_le)
  obtain ⟨xBar, hxBar⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex hne hK_compact hK_convex
    hΦ_closed hΦ_ne hΦ_convex hΦ_sub
  exact ⟨xBar, hxBar.mem, hxBar.mem_apply.2⟩

/-- **Joint continuity of expected loss under `ε`-sensitivity**: if `D : X → Measure Z` is
`ε`-sensitive, `ℓ y ·` is uniformly `L_z`-Lipschitz in `z` on `K_y` (`0 ≤ L_z`), integrable
against `D x` for `(x, y) ∈ K_x ×ˢ K_y`, and `y ↦ ∫ z, ℓ y z ∂(D x)` is continuous on `K_y` for
each fixed `x ∈ K_x`, then `(x, y) ↦ ∫ z, ℓ y z ∂(D x)` is continuous on `K_x ×ˢ K_y`. -/
theorem continuousOn_uncurry_integral_of_isEpsilonSensitive {X E Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace E] [MeasurableSpace Z] [PseudoMetricSpace Z] {D : X → Measure Z}
    {ε L_z : ℝ} (hD : IsEpsilonSensitive D ε) (hL_z : 0 ≤ L_z) {K_x : Set X} {K_y : Set E}
    {ℓ : E → Z → ℝ}
    (hℓ_lip : ∀ y ∈ K_y, ∀ z₁ z₂ : Z, |ℓ y z₁ - ℓ y z₂| ≤ L_z * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint : ∀ x ∈ K_x, ∀ y ∈ K_y, Integrable (ℓ y) (D x))
    (hcont_y : ∀ x ∈ K_x, ContinuousOn (fun y ↦ ∫ z, ℓ y z ∂(D x)) K_y) :
    ContinuousOn (fun p : X × E ↦ ∫ z, ℓ p.2 z ∂(D p.1)) (K_x ×ˢ K_y) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hden : 0 < L_z * ε + 1 := by
    have := mul_nonneg hL_z hD.nonneg
    linarith
  set δ₁ : ℝ := (η / 2) / (L_z * ε + 1)
  have hδ₁ : 0 < δ₁ := div_pos (half_pos hη) hden
  have hcont₀ := Metric.continuousWithinAt_iff.1 (hcont_y x₀ hx₀ y₀ hy₀) (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hcont₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, y⟩ hxy hdist ↦ ?_⟩
  rcases hxy with ⟨hx, hy⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hx_lt : dist x x₀ < δ₁ := lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have hy_lt : dist y y₀ < δ₂ := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have h1 : |∫ z, ℓ y z ∂(D x) - ∫ z, ℓ y z ∂(D x₀)| < η / 2 := by
    have hkr := abs_integral_sub_integral_le_of_isEpsilonSensitive hD hL_z (hℓ_lip y hy) hd
      (hint x hx y hy) (hint x₀ hx₀ y hy)
    have hmul : L_z * ε * dist x x₀ < (L_z * ε + 1) * δ₁ := by
      calc L_z * ε * dist x x₀ ≤ (L_z * ε + 1) * dist x x₀ :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L_z * ε + 1) * δ₁ := mul_lt_mul_of_pos_left hx_lt hden
    have hval : (L_z * ε + 1) * δ₁ = η / 2 := mul_div_cancel₀ (η / 2) hden.ne'
    exact hkr.trans_lt (hmul.trans_eq hval)
  have h2 : |∫ z, ℓ y z ∂(D x₀) - ∫ z, ℓ y₀ z ∂(D x₀)| < η / 2 := by
    simpa only [Real.dist_eq] using hball₂ hy hy_lt
  rw [Real.dist_eq]
  calc |∫ z, ℓ y z ∂(D x) - ∫ z, ℓ y₀ z ∂(D x₀)|
      ≤ |∫ z, ℓ y z ∂(D x) - ∫ z, ℓ y z ∂(D x₀)| +
          |∫ z, ℓ y z ∂(D x₀) - ∫ z, ℓ y₀ z ∂(D x₀)| := abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

/-- **Compact convex expected-loss equilibrium via Kakutani**: on a nonempty compact convex
`K ⊆ E` in a finite-dimensional real normed space `E`, if `(x, y) ↦ ∫ z, ℓ y z ∂(D x) + r y` is
continuous on `K ×ˢ K`, `D x` is a probability measure for `x ∈ K`, `ℓ · z` and `r` are convex
on `K`, and `ℓ y` is `D x`-integrable for `x, y ∈ K`, then there exists `xBar ∈ K` minimizing
`y ↦ ∫ z, ℓ y z ∂(D xBar) + r y` on `K`. -/
theorem exists_isMinOn_expected_loss_of_continuousOn {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z] {K : Set E}
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {r : E → ℝ} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hprob : ∀ x ∈ K, IsProbabilityMeasure (D x))
    (hint : ∀ x ∈ K, ∀ y ∈ K, Integrable (ℓ y) (D x))
    (hℓ_conv : ∀ z : Z, ConvexOn ℝ K (fun y ↦ ℓ y z)) (hr_conv : ConvexOn ℝ K r)
    (hcont : ContinuousOn (fun p : E × E ↦ ∫ z, ℓ p.2 z ∂(D p.1) + r p.2) (K ×ˢ K)) :
    ∃ xBar ∈ K, IsMinOn (fun y ↦ ∫ z, ℓ y z ∂(D xBar) + r y) K xBar := by
  have hconv_obj : ∀ x ∈ K, ConvexOn ℝ K (fun y ↦ ∫ z, ℓ y z ∂(D x) + r y) := fun x hx ↦ by
    let _ : IsProbabilityMeasure (D x) := hprob x hx
    have hsc := strongConvexOn_integral hK_convex (fun z ↦ strongConvexOn_zero.2 (hℓ_conv z))
      (hint x hx)
    exact (strongConvexOn_zero.1 hsc).add hr_conv
  exact exists_isMinOn_of_continuousOn_convexOn hne hK_compact hK_convex hcont hconv_obj

/-- **Compact convex expected-loss equilibrium under `ε`-sensitivity**: deduces joint continuity
of `(x, y) ↦ ∫ z, ℓ y z ∂(D x) + r y` from `ε`-sensitivity of `D`, uniform `L_z`-Lipschitzness of
`ℓ y ·` on `K`, fiberwise continuity `ContinuousOn (fun y ↦ ∫ z, ℓ y z ∂(D x)) K`, and
`ContinuousOn r K`. -/
theorem exists_isMinOn_expected_loss_of_isEpsilonSensitive {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {K : Set E} {D : E → Measure Z} {ε L_z : ℝ} {ℓ : E → Z → ℝ} {r : E → ℝ}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hD : IsEpsilonSensitive D ε) (hL_z : 0 ≤ L_z)
    (hprob : ∀ x ∈ K, IsProbabilityMeasure (D x))
    (hℓ_lip : ∀ y ∈ K, ∀ z₁ z₂ : Z, |ℓ y z₁ - ℓ y z₂| ≤ L_z * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hint : ∀ x ∈ K, ∀ y ∈ K, Integrable (ℓ y) (D x))
    (hℓ_conv : ∀ z : Z, ConvexOn ℝ K (fun y ↦ ℓ y z)) (hr_conv : ConvexOn ℝ K r)
    (hcont_y : ∀ x ∈ K, ContinuousOn (fun y ↦ ∫ z, ℓ y z ∂(D x)) K)
    (hcont_r : ContinuousOn r K) :
    ∃ xBar ∈ K, IsMinOn (fun y ↦ ∫ z, ℓ y z ∂(D xBar) + r y) K xBar := by
  have hcont_int := continuousOn_uncurry_integral_of_isEpsilonSensitive hD hL_z hℓ_lip hd hint
    hcont_y
  have hcont_r_prod : ContinuousOn (fun p : E × E ↦ r p.2) (K ×ˢ K) :=
    hcont_r.comp continuous_snd.continuousOn fun p hp ↦ hp.2
  exact exists_isMinOn_expected_loss_of_continuousOn hne hK_compact hK_convex hprob hint hℓ_conv
    hr_conv (hcont_int.add hcont_r_prod)

end CompactConvexKakutani

/-! ### Nontrivial witnesses, sharpness, and counterexamples -/

section Witnesses

private lemma strongConvexOn_half_sub_sq (z : ℝ) :
    StrongConvexOn univ (1 : ℝ) (fun y : ℝ ↦ (y - z) ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hlin : (a * x + b * y - z) ^ 2 / 2 - 1 / 2 * (a * x + b * y) ^ 2 =
      a * ((x - z) ^ 2 / 2 - 1 / 2 * x ^ 2) + b * ((y - z) ^ 2 / 2 - 1 / 2 * y ^ 2) := by
    have hz : (a + b) * (z ^ 2 / 2) = z ^ 2 / 2 := by rw [hab, one_mul]
    linarith
  exact hlin.le

private lemma hasLipschitzGrad_half_sub_sq (z : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun y : ℝ ↦ (y - z) ^ 2 / 2) (fun y : ℝ ↦ y - z) := by
  refine ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ by simp⟩
  have hsub : HasFDerivAt (fun u : ℝ ↦ u - z) (ContinuousLinearMap.id ℝ ℝ - 0) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const (𝕜 := ℝ) z y)
  have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt (y - z)).comp y hsub
  have heq : ((fun x : ℝ ↦ ‖x‖ ^ 2 / 2) ∘ fun u ↦ u - z) = fun u ↦ (u - z) ^ 2 / 2 := by
    ext u
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq] at hd
  refine hd.congr_fderiv ?_
  ext
  simp

/-- **Positive quadratic performative equilibrium witness on `ℝ`**: for
`D(x) = Measure.dirac (x / 2)`, `ℓ(y, z) = (y - z) ^ 2 / 2`, and `r = 0`, `D` is
`(1 / 2)`-sensitive, the expected loss is `1`-strongly convex and `1`-smooth with `β = 1`,
`β * ε = 1 / 2 < 1`, and `0` is the unique composite performative equilibrium. -/
theorem exists_isCompositeEquilibrium_real_quadratic :
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x / 2)
    let ℓ : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
    let gℓ : ℝ → ℝ → ℝ := fun y z ↦ y - z
    IsEpsilonSensitive D (1 / 2) ∧
      (∀ z : ℝ, StrongConvexOn univ 1 (fun y ↦ ℓ y z)) ∧
      (∀ w z₁ z₂ : ℝ, ‖gℓ w z₁ - gℓ w z₂‖ ≤ 1 * dist z₁ z₂) ∧
      (1 : ℝ) * (1 / 2) < 1 ∧
      IsCompositeEquilibrium (fun x y ↦ ∫ z, ℓ y z ∂(D x)) 0 0 ∧
      ∀ xBar : ℝ, IsCompositeEquilibrium (fun x y ↦ ∫ z, ℓ y z ∂(D x)) 0 xBar → xBar = 0 := by
  dsimp only
  let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x / 2)
  let ℓ : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
  let gℓ : ℝ → ℝ → ℝ := fun y z ↦ y - z
  have hD : IsEpsilonSensitive D (1 / 2) := by
    rw [isEpsilonSensitive_dirac_iff]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have hdiv : x / 2 - x' / 2 = (1 / 2) * (x - x') := by ring
    rw [hdiv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hℓ_sc : ∀ z : ℝ, StrongConvexOn univ 1 (fun y ↦ ℓ y z) := strongConvexOn_half_sub_sq
  have hg_z : ∀ w z₁ z₂ : ℝ, ‖gℓ w z₁ - gℓ w z₂‖ ≤ 1 * dist z₁ z₂ := fun w z₁ z₂ ↦ by
    simp [gℓ, Real.dist_eq, abs_sub_comm]
  have hcontr : (1 : ℝ) * (1 / 2) < 1 := by norm_num
  have h0 : IsCompositeEquilibrium (fun x y ↦ ∫ z, ℓ y z ∂(D x)) 0 0 := by
    rw [isCompositeEquilibrium_zero_right_iff]
    intro y
    simp only [D, ℓ, integral_dirac]
    norm_num
    positivity
  refine ⟨hD, hℓ_sc, hg_z, hcontr, h0, fun xBar hxBar ↦ ?_⟩
  have hle := (isCompositeEquilibrium_zero_right_iff.1 hxBar) (xBar / 2)
  simp only [integral_dirac, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  have hsq : (xBar - xBar / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  linarith [sq_eq_zero_iff.1 hsq]

/-- **Sharpness witness at `ε * β / α = 1`**: for `D(x) = Measure.dirac (x + 1)`,
`ℓ(y, z) = (y - z) ^ 2 / 2`, and `r = 0`, we have `ε = 1`, `β = 1`, `α = 1`, so `ε * β / α = 1`,
yet no composite performative equilibrium exists. -/
theorem not_exists_isCompositeEquilibrium_dirac_shift :
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x + 1)
    let ℓ : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
    let gℓ : ℝ → ℝ → ℝ := fun y z ↦ y - z
    IsEpsilonSensitive D 1 ∧
      (∀ z : ℝ, StrongConvexOn univ 1 (fun y ↦ ℓ y z)) ∧
      (∀ z : ℝ, TauCeti.HasLipschitzGrad 1 (fun y ↦ ℓ y z) (fun y ↦ gℓ y z)) ∧
      (∀ w z₁ z₂ : ℝ, ‖gℓ w z₁ - gℓ w z₂‖ ≤ 1 * dist z₁ z₂) ∧
      (1 : ℝ) * 1 / 1 = 1 ∧
      ¬ ∃ xBar : ℝ, IsCompositeEquilibrium (fun x y ↦ ∫ z, ℓ y z ∂(D x)) 0 xBar := by
  dsimp only
  let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x + 1)
  let ℓ : ℝ → ℝ → ℝ := fun y z ↦ (y - z) ^ 2 / 2
  let gℓ : ℝ → ℝ → ℝ := fun y z ↦ y - z
  have hD : IsEpsilonSensitive D 1 := by
    rw [isEpsilonSensitive_dirac_iff]
    refine ⟨zero_le_one, fun x x' ↦ ?_⟩
    simp [Real.dist_eq]
  refine ⟨hD, strongConvexOn_half_sub_sq, hasLipschitzGrad_half_sub_sq,
    fun w z₁ z₂ ↦ by simp [Real.dist_eq, abs_sub_comm], by norm_num, ?_⟩
  rintro ⟨xBar, hxBar⟩
  have hle := (isCompositeEquilibrium_zero_right_iff.1 hxBar) (xBar + 1)
  simp only [integral_dirac, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  norm_num at hle

/-- **Compact non-lower-semicontinuous counterexample**: on `K = Set.Icc (0 : ℝ) 1`, the
regularizer `r(0) = 1`, `r(t) = t` for `t ∈ (0, 1]`, and `r(t) = ⊤` outside `K` is proper and
epigraph-convex with nonempty compact effective domain `K`, yet fails lower semicontinuity and
admits no composite performative equilibrium even for `ℓ = 0` and `D = fun _ ↦ Measure.dirac 0`. -/
theorem not_exists_isCompositeEquilibrium_non_lsc_compact :
    let r : ℝ → EReal :=
      fun t ↦ if t = 0 then (1 : EReal) else if t ∈ Icc (0 : ℝ) 1 then (t : EReal) else ⊤
    TauCeti.IsProper r ∧
      Convex ℝ {p : ℝ × ℝ | r p.1 ≤ p.2} ∧
      {t : ℝ | r t ≠ ⊤} = Icc (0 : ℝ) 1 ∧
      IsCompact (Icc (0 : ℝ) 1) ∧
      (Icc (0 : ℝ) 1).Nonempty ∧
      ¬ LowerSemicontinuous r ∧
      ¬ ∃ xBar : ℝ,
        IsCompositeEquilibrium (fun _ _ ↦ ∫ _z, (0 : ℝ) ∂(Measure.dirac (0 : ℝ))) r xBar := by
  dsimp only
  let r : ℝ → EReal :=
    fun t ↦ if t = 0 then (1 : EReal) else if t ∈ Icc (0 : ℝ) 1 then (t : EReal) else ⊤
  have hr0 : r 0 = ((1 : ℝ) : EReal) := by
    dsimp only [r]
    simp
  have hr_pos : ∀ {t : ℝ}, t ≠ 0 → t ∈ Icc (0 : ℝ) 1 → r t = (t : EReal) := by
    intro t ht0 htI
    simp [r, ht0, htI.1, htI.2]
  have hr_out : ∀ {t : ℝ}, t ∉ Icc (0 : ℝ) 1 → r t = ⊤ := by
    intro t htI
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have ht0 : t ≠ 0 := fun h ↦ htI (h ▸ h0_mem)
    simp only [r, ht0, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact (htI h).elim
  have hr_proper : TauCeti.IsProper r := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun t ↦ ?_, 0, by rw [hr0]; exact EReal.coe_ne_top 1⟩
    by_cases ht0 : t = 0
    · rw [ht0, hr0]; exact EReal.coe_ne_bot 1
    · by_cases htI : t ∈ Icc (0 : ℝ) 1
      · rw [hr_pos ht0 htI]; exact EReal.coe_ne_bot t
      · rw [hr_out htI]; simp
  have hdom : {t : ℝ | r t ≠ ⊤} = Icc (0 : ℝ) 1 := by
    ext t
    by_cases ht0 : t = 0
    · rw [ht0]
      simp only [mem_ofPred_eq, hr0, ne_eq, EReal.coe_ne_top, not_false_eq_true, mem_Icc,
        le_refl, zero_le_one, and_self]
    · by_cases htI : t ∈ Icc (0 : ℝ) 1
      · simp [hr_pos ht0 htI, htI]
      · simp [hr_out htI, htI]
  have hr_conv : Convex ℝ {p : ℝ × ℝ | r p.1 ≤ p.2} := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ a b ha hb hab
    change r (a * x₁ + b * x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
    change r x₁ ≤ (y₁ : EReal) at hp₁
    change r x₂ ≤ (y₂ : EReal) at hp₂
    have hx₁_top : r x₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top y₁) hp₁
    have hx₂_top : r x₂ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top y₂) hp₂
    have hx₁I : x₁ ∈ Icc (0 : ℝ) 1 := by rw [← hdom]; exact hx₁_top
    have hx₂I : x₂ ∈ Icc (0 : ℝ) 1 := by rw [← hdom]; exact hx₂_top
    have hcombI : a * x₁ + b * x₂ ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx₁I hx₂I ha hb hab
    have hle_coe : ∀ t ∈ Icc (0 : ℝ) 1, (t : EReal) ≤ r t := fun t ht ↦ by
      by_cases ht0 : t = 0
      · rw [ht0, hr0]; norm_num
      · rw [hr_pos ht0 ht]
    have hx₁_le : x₁ ≤ y₁ := EReal.coe_le_coe_iff.1 ((hle_coe x₁ hx₁I).trans hp₁)
    have hx₂_le : x₂ ≤ y₂ := EReal.coe_le_coe_iff.1 ((hle_coe x₂ hx₂I).trans hp₂)
    by_cases hc0 : a * x₁ + b * x₂ = 0
    · rw [hc0, hr0]
      have h1_ge : 1 ≤ y₁ ∨ a = 0 := by
        by_cases ha0 : a = 0
        · exact Or.inr ha0
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hax1 : a * x₁ = 0 := by nlinarith [hx₁I.1, hx₂I.1]
          have hx10 : x₁ = 0 := (mul_eq_zero.1 hax1).resolve_left ha_pos.ne'
          refine Or.inl ?_
          rw [hx10, hr0, EReal.coe_le_coe_iff] at hp₁
          exact hp₁
      have h2_ge : 1 ≤ y₂ ∨ b = 0 := by
        by_cases hb0 : b = 0
        · exact Or.inr hb0
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hbx2 : b * x₂ = 0 := by nlinarith [hx₁I.1, hx₂I.1]
          have hx20 : x₂ = 0 := (mul_eq_zero.1 hbx2).resolve_left hb_pos.ne'
          refine Or.inl ?_
          rw [hx20, hr0, EReal.coe_le_coe_iff] at hp₂
          exact hp₂
      have hy_ge : 1 ≤ a * y₁ + b * y₂ := by
        rcases h1_ge with h1 | rfl
        · rcases h2_ge with h2 | rfl
          · nlinarith
          · rw [zero_mul, add_zero]; rw [add_zero] at hab; rw [hab, one_mul]; exact h1
        · rcases h2_ge with h2 | rfl
          · rw [zero_mul, zero_add]; rw [zero_add] at hab; rw [hab, one_mul]; exact h2
          · linarith
      exact EReal.coe_le_coe_iff.2 hy_ge
    · rw [hr_pos hc0 hcombI, EReal.coe_le_coe_iff]
      nlinarith
  have hnot_lsc : ¬ LowerSemicontinuous r := by
    intro hlsc
    have hlt : ((1 / 2 : ℝ) : EReal) < r 0 := by
      rw [hr0, EReal.coe_lt_coe_iff]
      norm_num
    have hev := hlsc 0 ((1 / 2 : ℝ) : EReal) hlt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht_pos] using hn
    have hr_t : ((1 / 2 : ℝ) : EReal) < r t := hball hdist
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le⟩
    rw [hr_pos ht_pos.ne' ht_mem, EReal.coe_lt_coe_iff] at hr_t
    have ht_lt_half : t ≤ 1 / 2 := by
      have hge : (2 : ℝ) ≤ (n : ℝ) + 1 ∨ n = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · exact Or.inr rfl
        · exact Or.inl (by exact_mod_cast Nat.succ_le_succ hn_pos)
      rcases hge with hge | rfl
      · exact one_div_le_one_div_of_le (by norm_num) hge
      · exfalso
        have h1lt : (1 : ℝ) < δ := by simpa [t] using hn
        have h12_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have h12_dist : dist (1 / 2 : ℝ) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
          linarith
        have hr12 : ((1 / 2 : ℝ) : EReal) < r (1 / 2) := hball h12_dist
        rw [hr_pos (by norm_num) h12_mem, EReal.coe_lt_coe_iff] at hr12
        exact (lt_irrefl _) hr12
    linarith
  refine ⟨hr_proper, hr_conv, hdom, isCompact_Icc, ⟨0, left_mem_Icc.2 zero_le_one⟩, hnot_lsc, ?_⟩
  rintro ⟨xBar, hxBar⟩
  have hxBar_mem : xBar ∈ Icc (0 : ℝ) 1 := by
    rw [← hdom]
    exact hxBar.ne_top
  by_cases hx0 : xBar = 0
  · have hle := hxBar.le (1 / 2)
    have h0eq : ∫ _z, (0 : ℝ) ∂(Measure.dirac (0 : ℝ)) = 0 := by simp
    simp only [h0eq, TauCeti.erealCompositeObj_def, EReal.coe_zero, zero_add] at hle
    change r xBar ≤ r (1 / 2) at hle
    have h12_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    rw [hx0, hr0, hr_pos (by norm_num) h12_mem, EReal.coe_le_coe_iff] at hle
    linarith
  · have hx_pos : 0 < xBar := lt_of_le_of_ne hxBar_mem.1 (Ne.symm hx0)
    have hx_half_pos : 0 < xBar / 2 := half_pos hx_pos
    have hx_half_mem : xBar / 2 ∈ Icc (0 : ℝ) 1 := ⟨hx_half_pos.le, by linarith [hxBar_mem.2]⟩
    have hle := hxBar.le (xBar / 2)
    have h0eq : ∫ _z, (0 : ℝ) ∂(Measure.dirac (0 : ℝ)) = 0 := by simp
    simp only [h0eq, TauCeti.erealCompositeObj_def, EReal.coe_zero, zero_add] at hle
    change r xBar ≤ r (xBar / 2) at hle
    rw [hr_pos hx0 hxBar_mem, hr_pos hx_half_pos.ne' hx_half_mem, EReal.coe_le_coe_iff] at hle
    linarith

/-- **Non-vacuity and non-tautology witnesses for `IsCompositeEquilibrium`** on any nontrivial
normed additive commutative group `H`. -/
theorem exists_nontrivial_isCompositeEquilibrium_and_not {H : Type*} [NormedAddCommGroup H]
    [Nontrivial H] :
    (∃ (f : H → H → ℝ) (r : H → EReal) (xBar : H), IsCompositeEquilibrium f r xBar) ∧
      (∃ (f : H → H → ℝ) (r : H → EReal), ¬ ∃ xBar : H, IsCompositeEquilibrium f r xBar) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨fun _ y ↦ ‖y‖ ^ 2 / 2, 0, 0, ?_⟩,
    ⟨fun x y ↦ ‖y - (x + v)‖ ^ 2 / 2, 0, ?_⟩⟩
  · rw [isCompositeEquilibrium_zero_right_iff]
    intro y
    simp only [norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  · rintro ⟨xBar, hxBar⟩
    have hle := (isCompositeEquilibrium_zero_right_iff.1 hxBar) (xBar + v)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div] at hle
    have hv_pos : 0 < ‖xBar - (xBar + v)‖ ^ 2 / 2 := by
      have heq : xBar - (xBar + v) = -v := by abel
      rw [heq, norm_neg]
      have hvp := norm_pos_iff.2 hv
      positivity
    linarith

end Witnesses

end Performative
