/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Convex.MongeAmpere.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.MongeAmpere.Cone
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Alexandrov Hessian Determinants and Conjugate Monge–Ampère Identities

Let `E` be a finite-dimensional real inner product space equipped with an additive Haar measure
`μ` (for example `volume`). This module builds on `TauCeti.Analysis.Convex.Alexandrov`,
`TauCeti.Analysis.Convex.FenchelMoreau`, and `TauCeti.Analysis.Convex.MongeAmpere.Decomposition`
to establish four reusable components of Aleksandrov Monge–Ampère duality:

1. **Alexandrov Hessian operator and determinant**: `Convex.HasAlexandrovHessian f x A` records
   that `x` lies in the interior of the effective domain of `f : E → EReal`, `A` is a positive
   continuous linear endomorphism of `E`, and the subdifferential of `f` admits the uniform
   first-order expansion `y' = ∇(toReal ∘ f)(x) + A (x' - x) + o(‖x' - x‖)` near `x`. When `f`
   is convex and never `⊥`, this operator is unique and exists at `μ`-almost every point of the
   effective domain. We define the totalized `Convex.alexandrovHessian` and
   `Convex.alexandrovHessianDet` (explicitly set to `0` at points where no Alexandrov Hessian
   exists, including in dimension `0`), identify the Radon–Nikodym derivative of
   `mongeAmpereMeasure μ f` with `ENNReal.ofReal ∘ alexandrovHessianDet f` everywhere on `E`,
   and prove `AEMeasurable` regularity.
2. **Total mass and support localization of conjugate Monge–Ampère measures**: for a lower
   semicontinuous convex `u : E → EReal` never taking `⊥` whose Fenchel conjugate
   `u⋆ = fenchelConjugate (innerₗ E) u` is everywhere finite, we prove the total mass identity
   `mongeAmpereMeasure μ u⋆ univ = μ {x | u x ≠ ⊤}`, support localization onto closed supersets of
   `∂u(interior {x | u x ≠ ⊤})`, and the exact equivalence between
   `(mongeAmpereMeasure μ u⋆).support ⊆ closedBall 0 M` and `LipschitzOnWith M` of `toReal ∘ u` on
   `interior {x | u x ≠ ⊤}`.
3. **Conjugate Alexandrov Hessian inversion and change-of-variables integral identities**: at any
   point `x` where `u` has an invertible Alexandrov Hessian `A`, the conjugate `u⋆` has Alexandrov
   Hessian `A⁻¹` at `∇(toReal ∘ u)(x)` with determinant `(det A)⁻¹`. Combining this with
   `TauCeti.withDensity_image_gradient_eq_setLIntegral` yields the Lebesgue and Bochner integral
   identities relating `∫_{dom u} g(det D² u) dμ` and
   `∫_{E} det D² u⋆ · g(1 / det D² u⋆) dμ` for functions vanishing at `0`.
4. **Concrete witnesses**: the self-dual quadratic `x ↦ ‖x‖² / 2` (with unit Alexandrov Hessian
   and `MA = μ`) and the norm cone `x ↦ ‖x‖` (with `det D² u = 0` almost everywhere in positive
   dimension yet singular Dirac Monge–Ampère measure).

## Main declarations

* `Convex.HasAlexandrovHessian`, `Convex.alexandrovHessian`, `Convex.alexandrovHessianDet`,
  `Convex.hasAlexandrovHessian_iff`, `Convex.alexandrovHessian_def`,
  `Convex.alexandrovHessianDet_def`, `Convex.HasAlexandrovHessian.unique`,
  `Convex.HasAlexandrovHessian.alexandrovHessian_eq`,
  `Convex.HasAlexandrovHessian.alexandrovHessianDet_eq`,
  `Convex.alexandrovHessianDet_nonneg`,
  `Convex.alexandrovHessian_eq_zero_of_not_exists`,
  `Convex.alexandrovHessianDet_eq_zero_of_not_exists`,
  `Convex.alexandrovHessianDet_eq_zero_of_notMem_interior`,
  `Convex.hasAlexandrovHessian_of_hasFDerivAt_gradient`,
  `Convex.alexandrovHessianDet_eq_det_fderiv_gradient`,
  `Convex.ae_hasAlexandrovHessian`,
  `Convex.rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet`,
  `Convex.toReal_rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet`,
  `Convex.aemeasurable_alexandrovHessianDet`.
* `Convex.mongeAmpereMeasure_fenchelConjugate_univ`,
  `Convex.support_mongeAmpereMeasure_fenchelConjugate_subset_of_isClosed`,
  `Convex.lipschitzOnWith_interior_iff_forall_mem_subdifferential_norm_le`,
  `Convex.support_mongeAmpereMeasure_fenchelConjugate_subset_of_lipschitzOnWith`,
  `Convex.lipschitzOnWith_interior_of_support_mongeAmpereMeasure_fenchelConjugate_subset`,
  `Convex.support_mongeAmpereMeasure_fenchelConjugate_subset_iff_lipschitzOnWith`.
* `Convex.HasAlexandrovHessian.fenchelConjugate_inv`,
  `Convex.lintegral_comp_alexandrovHessianDet_eq_fenchelConjugate`,
  `Convex.integral_comp_alexandrovHessianDet_eq_fenchelConjugate`.
* `Convex.fenchelConjugate_half_norm_sq`, `Convex.hasAlexandrovHessian_half_norm_sq`,
  `Convex.alexandrovHessian_half_norm_sq`, `Convex.alexandrovHessianDet_half_norm_sq`,
  `Convex.mongeAmpereMeasure_half_norm_sq`,
  `Convex.ae_alexandrovHessianDet_norm_eq_zero`,
  `Convex.mongeAmpereMeasure_norm_singleton_zero_real`.
-/

public section

noncomputable section

namespace Convex

open Filter MeasureTheory Measure Set Metric Module TauCeti
open scoped Topology ENNReal NNReal InnerProductSpace Gradient

/-! ### Alexandrov Hessian operator and determinant -/

section AlexandrovHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `HasAlexandrovHessian f x A` means that `x` lies in the interior of the effective domain of
`f : E → EReal`, `A : E →L[ℝ] E` is a positive operator, and every subgradient `y'` at points
`x'` near `x` satisfies `y' = ∇(toReal ∘ f)(x) + A (x' - x) + o(‖x' - x‖)`. -/
def HasAlexandrovHessian (f : E → EReal) (x : E) (A : E →L[ℝ] E) : Prop :=
  x ∈ interior {z | f z ≠ ⊤} ∧ A.IsPositive ∧
    ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) f x',
      ‖y' - gradient (fun z ↦ (f z).toReal) x - A (x' - x)‖ ≤ ε * ‖x' - x‖

/-- Characterization of `HasAlexandrovHessian`. -/
@[simp, grind =]
theorem hasAlexandrovHessian_iff {f : E → EReal} {x : E} {A : E →L[ℝ] E} :
    HasAlexandrovHessian f x A ↔
      x ∈ interior {z | f z ≠ ⊤} ∧ A.IsPositive ∧
        ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) f x',
          ‖y' - gradient (fun z ↦ (f z).toReal) x - A (x' - x)‖ ≤ ε * ‖x' - x‖ :=
  Iff.rfl

/-- The Alexandrov Hessian operator of `f : E → EReal` at `x`, chosen via `HasAlexandrovHessian`
when it exists and set to `0` otherwise. -/
def alexandrovHessian (f : E → EReal) (x : E) : E →L[ℝ] E :=
  @dite _ (∃ A, HasAlexandrovHessian f x A) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- The defining formula for `alexandrovHessian`. -/
theorem alexandrovHessian_def (f : E → EReal) (x : E) :
    alexandrovHessian f x =
      @dite _ (∃ A, HasAlexandrovHessian f x A) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- The Alexandrov Hessian determinant of `f : E → EReal` at `x`, equal to `A.det` when
`HasAlexandrovHessian f x A` holds and explicitly set to `0` otherwise (even in dimension `0`). -/
def alexandrovHessianDet (f : E → EReal) (x : E) : ℝ :=
  @dite _ (∃ A, HasAlexandrovHessian f x A) (Classical.propDecidable _)
    (fun h ↦ h.choose.det) (fun _ ↦ 0)

/-- The defining formula for `alexandrovHessianDet`. -/
theorem alexandrovHessianDet_def (f : E → EReal) (x : E) :
    alexandrovHessianDet f x =
      @dite _ (∃ A, HasAlexandrovHessian f x A) (Classical.propDecidable _)
        (fun h ↦ h.choose.det) (fun _ ↦ 0) := by
  rfl

/-- Where no Alexandrov Hessian exists, `alexandrovHessian f x = 0`. -/
theorem alexandrovHessian_eq_zero_of_not_exists {f : E → EReal} {x : E}
    (h : ¬∃ A, HasAlexandrovHessian f x A) : alexandrovHessian f x = 0 := by
  rw [alexandrovHessian_def, dite_eq_right fun h' ↦ (h h').elim]

/-- Where no Alexandrov Hessian exists, `alexandrovHessianDet f x = 0`. -/
theorem alexandrovHessianDet_eq_zero_of_not_exists {f : E → EReal} {x : E}
    (h : ¬∃ A, HasAlexandrovHessian f x A) : alexandrovHessianDet f x = 0 := by
  rw [alexandrovHessianDet_def, dite_eq_right fun h' ↦ (h h').elim]

/-- Outside the interior of the effective domain, `alexandrovHessianDet f x = 0`. -/
theorem alexandrovHessianDet_eq_zero_of_notMem_interior {f : E → EReal} {x : E}
    (hx : x ∉ interior {z | f z ≠ ⊤}) : alexandrovHessianDet f x = 0 :=
  alexandrovHessianDet_eq_zero_of_not_exists fun ⟨_, hA⟩ ↦ hx hA.1

end AlexandrovHessian

section AlexandrovHessianFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniqueness of the Alexandrov Hessian.** For a convex `f : E → EReal` never taking `⊥`, at
most one operator satisfies `HasAlexandrovHessian f x A`. -/
theorem HasAlexandrovHessian.unique {f : E → EReal} {x : E} {A B : E →L[ℝ] E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hA : HasAlexandrovHessian f x A) (hB : HasAlexandrovHessian f x B) : A = B :=
  eq_of_forall_mem_subdifferential_norm_sub_le
    (eventually_nonempty_subdifferential hf hbot (mem_interior_iff_mem_nhds.1 hA.1)) hA.2.2 hB.2.2

/-- If `HasAlexandrovHessian f x A` holds for a convex `f` never taking `⊥`, then
`alexandrovHessian f x = A`. -/
theorem HasAlexandrovHessian.alexandrovHessian_eq {f : E → EReal} {x : E} {A : E →L[ℝ] E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hA : HasAlexandrovHessian f x A) : alexandrovHessian f x = A := by
  have hex : ∃ B, HasAlexandrovHessian f x B := ⟨A, hA⟩
  rw [alexandrovHessian_def, dite_eq_left hex]
  exact hex.choose_spec.unique hf hbot hA

/-- If `HasAlexandrovHessian f x A` holds for a convex `f` never taking `⊥`, then
`alexandrovHessianDet f x = A.det`. -/
theorem HasAlexandrovHessian.alexandrovHessianDet_eq {f : E → EReal} {x : E} {A : E →L[ℝ] E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    (hA : HasAlexandrovHessian f x A) : alexandrovHessianDet f x = A.det := by
  have hex : ∃ B, HasAlexandrovHessian f x B := ⟨A, hA⟩
  rw [alexandrovHessianDet_def, dite_eq_left hex, hex.choose_spec.unique hf hbot hA]

/-- The Alexandrov Hessian determinant is always nonnegative. -/
theorem alexandrovHessianDet_nonneg (f : E → EReal) (x : E) :
    0 ≤ alexandrovHessianDet f x := by
  rw [alexandrovHessianDet_def]
  split_ifs with h
  · exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 h.choose_spec.2.1).det_nonneg
  · exact le_rfl

/-- At a point `x` in the interior of the effective domain of a convex `f : E → EReal` (never `⊥`)
near which `toReal ∘ f` is differentiable and whose gradient has Fréchet derivative `A` at `x`,
`f` has Alexandrov Hessian `A`. -/
theorem hasAlexandrovHessian_of_hasFDerivAt_gradient {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤})
    (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    {A : E →L[ℝ] E} (hA : HasFDerivAt (gradient fun w ↦ (f w).toReal) A x) :
    HasAlexandrovHessian f x A := by
  refine ⟨hx, (ContinuousLinearMap.isPositive_toLinearMap_iff A).1
    (isPositive_of_hasFDerivAt_gradient hf hbot hx hd hA), fun ε hε ↦ ?_⟩
  filter_upwards [hA.isLittleO.bound hε, isOpen_interior.mem_nhds hx, hd]
    with x' hx' hx'D hdx' y' hy'
  rwa [← gradient_toReal_eq_of_mem_subdifferential hy' (mem_interior_iff_mem_nhds.1 hx'D) hdx']

/-- At a twice differentiable interior point of a convex `f : E → EReal` (never `⊥`), the
Alexandrov Hessian determinant coincides with `det (fderiv ℝ (∇ (toReal ∘ f)) x)`. -/
theorem alexandrovHessianDet_eq_det_fderiv_gradient {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤})
    (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    (hd₂ : DifferentiableAt ℝ (gradient fun w ↦ (f w).toReal) x) :
    alexandrovHessianDet f x = (fderiv ℝ (gradient fun w ↦ (f w).toReal) x).det :=
  (hasAlexandrovHessian_of_hasFDerivAt_gradient hf hbot hx hd
    hd₂.hasFDerivAt).alexandrovHessianDet_eq hf hbot

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Almost-everywhere existence of the Alexandrov Hessian.** For a convex `f : E → EReal` never
taking `⊥`, `HasAlexandrovHessian f x (alexandrovHessian f x)` holds at `μ`-almost every point of
the effective domain `{x | f x ≠ ⊤}`. -/
theorem ae_hasAlexandrovHessian {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ → HasAlexandrovHessian f x (alexandrovHessian f x) := by
  filter_upwards
    [ae_existsUnique_isPositive_forall_mem_subdifferential_norm_sub_le (μ := μ) hf hbot,
    (convex_setOf_ne_top hf).ae_mem_interior (μ := μ)] with x hA hint hfx
  obtain ⟨A, ⟨hpos, hexp⟩, -⟩ := hA hfx
  have hhas : HasAlexandrovHessian f x A := ⟨hint hfx, hpos, hexp⟩
  rwa [hhas.alexandrovHessian_eq hf hbot]

/-- **Radon–Nikodym identification of the Alexandrov Monge–Ampère measure.** For any convex
`f : E → EReal` never taking `⊥` and any additive Haar measure `μ`, the Radon–Nikodym derivative
`d(MA_f)/dμ` equals `ENNReal.ofReal ∘ alexandrovHessianDet f` `μ`-almost everywhere on `E`. -/
theorem rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥) :
    (mongeAmpereMeasure μ f).rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (alexandrovHessianDet f x) := by
  have hH : ∀ᵐ x ∂μ, x ∈ interior {z | f z ≠ ⊤} →
      ∃ y, ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) f x',
        ‖y' - y - alexandrovHessian f x (x' - x)‖ ≤ ε * ‖x' - x‖ := by
    filter_upwards [ae_hasAlexandrovHessian μ hf hbot] with x hx hxD
    exact ⟨_, (hx (interior_subset hxD)).2.2⟩
  refine (rnDeriv_mongeAmpereMeasure_ae_eq μ hf hbot hH).trans ?_
  filter_upwards [ae_hasAlexandrovHessian μ hf hbot] with x hx
  by_cases hxD : x ∈ interior {z | f z ≠ ⊤}
  · simp only [indicator_of_mem hxD]
    rw [(hx (interior_subset hxD)).alexandrovHessianDet_eq hf hbot]
  · simp only [indicator_of_notMem hxD, alexandrovHessianDet_eq_zero_of_notMem_interior hxD,
      ENNReal.ofReal_zero]

/-- Real-valued Radon–Nikodym identification: `toReal ∘ d(MA_f)/dμ =ᵐ[μ] alexandrovHessianDet f`. -/
theorem toReal_rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥) :
    (fun x ↦ ((mongeAmpereMeasure μ f).rnDeriv μ x).toReal) =ᵐ[μ] alexandrovHessianDet f := by
  filter_upwards [rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet μ hf hbot] with x hx
  rw [hx, ENNReal.toReal_ofReal (alexandrovHessianDet_nonneg f x)]

/-- The Alexandrov Hessian determinant of a convex `f : E → EReal` (never `⊥`) is `μ`-almost
everywhere measurable. -/
theorem aemeasurable_alexandrovHessianDet {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥) :
    AEMeasurable (alexandrovHessianDet f) μ :=
  ((Measure.measurable_rnDeriv (mongeAmpereMeasure μ f) μ).ennreal_toReal).aemeasurable.congr
    (toReal_rnDeriv_mongeAmpereMeasure_ae_eq_alexandrovHessianDet μ hf hbot)

end AlexandrovHessianFiniteDim

/-! ### Total mass and support localization of conjugate Monge–Ampère measures -/

section ConjugateSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Conjugate-subgradient reciprocity for the self-dual inner-product pairing under Fenchel–Moreau
hypotheses. -/
private lemma mem_subdifferential_fenchelConjugate_innerₗ_iff {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥) {x y : E} :
    x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) u) y ↔
      y ∈ subdifferential (innerₗ E) u x := by
  have hfm : fenchelConjugate (innerₗ E).flip (fenchelConjugate (innerₗ E) u) x = u x := by
    rw [flip_innerₗ]
    exact congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hu hlsc hbot) x
  simpa only [flip_innerₗ] using mem_subdifferential_fenchelConjugate_iff (innerₗ E) hfm

/-- **Characterization of Lipschitz continuity on the interior of the effective domain via uniform
subgradient norm bounds.** Let `u : E → EReal` have convex real epigraph and never take `⊥`. Then
`toReal ∘ u` is `M`-Lipschitz on `D = interior {x | u x ≠ ⊤}` if and only if every subgradient of
`u` at every point of `D` has norm at most `M`. -/
theorem lipschitzOnWith_interior_iff_forall_mem_subdifferential_norm_le {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ x, u x ≠ ⊥) {M : ℝ≥0} :
    LipschitzOnWith M (fun x ↦ (u x).toReal) (interior {x | u x ≠ ⊤}) ↔
      ∀ x ∈ interior {x | u x ≠ ⊤}, ∀ y ∈ subdifferential (innerₗ E) u x, ‖y‖ ≤ M := by
  set D := interior {x | u x ≠ ⊤}
  rw [lipschitzOnWith_iff_dist_le_mul]
  constructor
  · intro hlip x hx y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    set t := r / (2 * ‖y‖)
    have ht : 0 < t := by positivity
    set x' := x + t • y
    have hx' : x' ∈ D := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      calc t * ‖y‖ = r / 2 := by simp only [t]; field_simp
        _ < r := half_lt_self hr)
    have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hy (interior_subset hx')
    rw [innerₗ_apply_apply, show x' - x = t • y by simp [x'], real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hsub
    have hdist := hlip x' hx' x hx
    rw [Real.dist_eq, dist_eq_norm, show x' - x = t • y by simp [x'], norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hdist
    have hle : t * ‖y‖ ^ 2 ≤ (M : ℝ) * (t * ‖y‖) := by linarith [(abs_le.1 hdist).2]
    have hmul : (t * ‖y‖) * ‖y‖ ≤ (t * ‖y‖) * (M : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul (mul_pos ht hypos)
  · intro hbd x hx y hy
    have hstep (a b : E) (ha : a ∈ D) (hb : b ∈ D) :
        (u a).toReal - (u b).toReal ≤ (M : ℝ) * ‖a - b‖ := by
      obtain ⟨p, hp⟩ := nonempty_subdifferential_of_mem_interior hu hbot ha
      have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hp (interior_subset hb)
      rw [innerₗ_apply_apply] at hsub
      have hcs : |⟪b - a, p⟫_ℝ| ≤ (M : ℝ) * ‖a - b‖ := by
        calc |⟪b - a, p⟫_ℝ| ≤ ‖b - a‖ * ‖p‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖b - a‖ * (M : ℝ) := mul_le_mul_of_nonneg_left (hbd a ha p hp) (norm_nonneg _)
          _ = (M : ℝ) * ‖a - b‖ := by rw [norm_sub_rev, mul_comm]
      linarith [(abs_le.1 hcs).1]
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h2 := hstep y x hy hx
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, hstep x y hx hy⟩

/-- A convex function on an open set `D` is Lipschitz on any compact convex subset `K ⊆ D`. -/
private lemma exists_lipschitzOnWith_of_convexOn_isCompact {D K : Set E} (hDo : IsOpen D)
    {f : E → ℝ} (hf : ConvexOn ℝ D f) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  classical
  set g : E → EReal := fun z ↦ if z ∈ D then (f z : EReal) else ⊤
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hf
  have hg_int : interior {z | g z ≠ ⊤} = D := by rw [setOf_ite_ne_top, hDo.interior_eq]
  obtain ⟨R, hR⟩ :=
    exists_norm_le_of_mem_subdifferential hg_conv ite_ne_bot hK (hg_int.symm ▸ hKD)
  set L : ℝ≥0 := Real.toNNReal (max R 0)
  have hRL : R ≤ (L : ℝ) := (le_max_left R 0).trans (by simp [L])
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  have hstep (a b : E) (ha : a ∈ K) (hb : b ∈ K) : f a - f b ≤ (L : ℝ) * ‖a - b‖ := by
    obtain ⟨p, hp⟩ :=
      nonempty_subdifferential_of_mem_interior hg_conv ite_ne_bot (hg_int.symm ▸ hKD ha)
    have hsub := (mem_subdifferential_ite_iff (innerₗ E) (hKD ha)).1 hp b (hKD hb)
    rw [innerₗ_apply_apply] at hsub
    have hcs : |⟪b - a, p⟫_ℝ| ≤ (L : ℝ) * ‖a - b‖ := by
      calc |⟪b - a, p⟫_ℝ| ≤ ‖b - a‖ * ‖p‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖b - a‖ * (L : ℝ) :=
            mul_le_mul_of_nonneg_left ((hR a ha p hp).trans hRL) (norm_nonneg _)
        _ = (L : ℝ) * ‖a - b‖ := by rw [norm_sub_rev, mul_comm]
    linarith [(abs_le.1 hcs).1]
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h2 := hstep y x hy hx
  rw [norm_sub_rev] at h2
  exact ⟨by linarith, hstep x y hx hy⟩

/-- If `f` is convex on an open convex set `D` and `‖∇ f x‖ ≤ M` at `μ`-almost every
`x ∈ D`, then `f` is `M`-Lipschitz on `D`. -/
private lemma lipschitzOnWith_of_convexOn_of_ae_norm_gradient_le
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hDo : IsOpen D) (hDc : Convex ℝ D) {f : E → ℝ} (hf : ConvexOn ℝ D f)
    {M : ℝ≥0} (hbd : ∀ᵐ x ∂μ, x ∈ D → DifferentiableAt ℝ f x ∧ ‖gradient f x‖ ≤ M) :
    LipschitzOnWith M f D := by
  have hcont : ContinuousOn f D := by
    simpa only [hDo.interior_eq] using hf.continuousOn_interior
  -- Define a measurable null set `N ⊆ E` covering the bad points of `D`.
  set B : Set E := {x ∈ D | ¬(DifferentiableAt ℝ f x ∧ ‖gradient f x‖ ≤ M)}
  have hB0 : μ B = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hbd.mono fun x hx hmem ↦ hmem.2 (hx hmem.1))
  set N := toMeasurable μ B
  have hNm : MeasurableSet N := measurableSet_toMeasurable μ B
  have hN0 : μ N = 0 := by rwa [measure_toMeasurable]
  refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  -- Pick `r > 0` so both `closedBall x r` and `closedBall y r` lie inside `D`.
  obtain ⟨r₁, hr₁, hball₁⟩ := nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hx)
  obtain ⟨r₂, hr₂, hball₂⟩ := nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hy)
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  -- Every segment `t ↦ x + w + t • (y - x)` for `w ∈ closedBall 0 r` and `t ∈ [0, 1]` stays in `D`.
  have hseg : ∀ w ∈ closedBall (0 : E) r, ∀ t ∈ Icc (0 : ℝ) 1,
      x + w + t • (y - x) ∈ D := by
    intro w hw t ht
    have hw' : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
    have hxw : x + w ∈ D := hball₁ (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hw'.trans (min_le_left _ _))
    have hyw : y + w ∈ D := hball₂ (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hw'.trans (min_le_right _ _))
    have hline : x + w + t • (y - x) = (1 - t) • (x + w) + t • (y + w) := by module
    rw [hline]
    exact hDc hxw hyw (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  -- By Fubini on `(μ, volume)` and translation invariance of `μ`, for `μ`-a.e. `w`,
  -- `x + w + t • (y - x) ∉ N` for `volume`-a.e. `t ∈ [0, 1]`.
  have hmeas : MeasurableSet {p : E × ℝ | x + p.1 + p.2 • (y - x) ∉ N} :=
    hNm.compl.preimage (by fun_prop)
  have hae_comm : ∀ᵐ w ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), x + w + t • (y - x) ∉ N := by
    refine (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ)) hmeas).2 ?_
    refine Eventually.of_forall fun t ↦ ?_
    have hshift : μ ((fun w : E ↦ x + t • (y - x) + w) ⁻¹' N) = 0 := by
      rw [measure_preimage_add μ (x + t • (y - x)) N, hN0]
    refine (measure_eq_zero_iff_ae_notMem.1 hshift).mono fun w hw ↦ ?_
    simpa only [mem_preimage, add_right_comm] using hw
  -- Integrate along the segment for every good translation `w ∈ closedBall 0 r`.
  have hgood_bound : ∀ w ∈ closedBall (0 : E) r,
      (∀ᵐ t ∂(volume : Measure ℝ), x + w + t • (y - x) ∉ N) →
      |f (y + w) - f (x + w)| ≤ (M : ℝ) * ‖y - x‖ := by
    intro w hw hwt
    let γ : ℝ → E := fun t ↦ x + w + t • (y - x)
    have hKcomp : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image (by fun_prop)
    have hKD : γ '' Icc (0 : ℝ) 1 ⊆ D := by
      rintro _ ⟨t, ht, rfl⟩
      exact hseg w hw t ht
    obtain ⟨K, hKlip⟩ := exists_lipschitzOnWith_of_convexOn_isCompact hDo hf hKcomp hKD
    have hγlip : LipschitzWith ‖y - x‖₊ γ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
      exact le_rfl
    have hcomp_lip : LipschitzOnWith (K * ‖y - x‖₊) (f ∘ γ) (Icc 0 1) :=
      hKlip.comp (hγlip.lipschitzOnWith (s := Icc 0 1)) (mapsTo_image γ (Icc 0 1))
    have hac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 :=
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcomp_lip).absolutelyContinuousOnInterval
    have hftc := hac.integral_deriv_eq_sub
    have hγ0 : (f ∘ γ) 0 = f (x + w) := by simp [γ]
    have hγ1 : (f ∘ γ) 1 = f (y + w) := by
      simp only [Function.comp_apply, γ, one_smul]
      congr 1
      abel
    rw [hγ0, hγ1] at hftc
    have hderiv_bound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ‖deriv (f ∘ γ) t‖ ≤ (M : ℝ) * ‖y - x‖ := by
      refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
      filter_upwards [hwt] with t ht htIoc
      have hmemD : γ t ∈ D := hseg w hw t (Ioc_subset_Icc_self htIoc)
      have hgood : DifferentiableAt ℝ f (γ t) ∧ ‖gradient f (γ t)‖ ≤ M := by
        by_contra hbad
        exact ht (subset_toMeasurable μ B ⟨hmemD, hbad⟩)
      have hγd : HasDerivAt γ (y - x) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) ((1 : ℝ) • (y - x)) t :=
          (hasDerivAt_id t).smul_const (y - x)
        rw [one_smul] at h1
        exact h1.const_add (x + w)
      have hfd : HasDerivAt (f ∘ γ) ⟪gradient f (γ t), y - x⟫_ℝ t := by
        have hcomp := HasFDerivAt.comp_hasDerivAt t hgood.1.hasGradientAt.hasFDerivAt hγd
        simpa only [InnerProductSpace.toDual_apply_apply] using hcomp
      rw [hfd.deriv, Real.norm_eq_abs]
      calc |⟪gradient f (γ t), y - x⟫_ℝ| ≤ ‖gradient f (γ t)‖ * ‖y - x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (M : ℝ) * ‖y - x‖ := mul_le_mul_of_nonneg_right hgood.2 (norm_nonneg _)
    rw [← hftc, ← Real.norm_eq_abs, intervalIntegral.integral_of_le zero_le_one]
    calc ‖∫ t in Ioc (0 : ℝ) 1, deriv (f ∘ γ) t‖
        ≤ ∫ t in Ioc (0 : ℝ) 1, ‖deriv (f ∘ γ) t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, ((M : ℝ) * ‖y - x‖) := by
          refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            zero_le_one).1 hac.intervalIntegrable_deriv).norm
            (integrableOn_const (by simp)) hderiv_bound
      _ = (M : ℝ) * ‖y - x‖ := by
          simp [Measure.real, Real.volume_Ioc]
  -- Pick a sequence `w n → 0` of good translations in `ball 0 (min r (1 / (n + 1)))`.
  have hex : ∀ n : ℕ, ∃ w ∈ ball (0 : E) (min r (1 / ((n : ℝ) + 1))),
      ∀ᵐ t ∂(volume : Measure ℝ), x + w + t • (y - x) ∉ N := fun n ↦ by
    have hpos : (0 : ℝ) < min r (1 / ((n : ℝ) + 1)) := lt_min hr (by positivity)
    exact Measure.exists_mem_of_measure_ne_zero_of_ae (measure_ball_pos μ 0 hpos).ne'
      (ae_restrict_of_ae hae_comm)
  choose w hw hw_ae using hex
  have hw_tendsto : Tendsto w atTop (𝓝 (0 : E)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hn := mem_ball_zero_iff.1 (hw n)
    simpa only [sub_zero] using hn.le.trans (min_le_right _ _)
  have hfx_lim : Tendsto (fun n ↦ f (x + w n)) atTop (𝓝 (f x)) := by
    have hcontx : ContinuousAt f x := hcont.continuousAt (hDo.mem_nhds hx)
    have hlim : Tendsto (fun n ↦ x + w n) atTop (𝓝 x) := by
      simpa only [add_zero] using tendsto_const_nhds.add hw_tendsto
    exact hcontx.tendsto.comp hlim
  have hfy_lim : Tendsto (fun n ↦ f (y + w n)) atTop (𝓝 (f y)) := by
    have hconty : ContinuousAt f y := hcont.continuousAt (hDo.mem_nhds hy)
    have hlim : Tendsto (fun n ↦ y + w n) atTop (𝓝 y) := by
      simpa only [add_zero] using tendsto_const_nhds.add hw_tendsto
    exact hconty.tendsto.comp hlim
  have hdiff_lim : Tendsto (fun n ↦ |f (y + w n) - f (x + w n)|) atTop (𝓝 |f y - f x|) :=
    (hfy_lim.sub hfx_lim).abs
  have hle : |f y - f x| ≤ (M : ℝ) * ‖y - x‖ := by
    refine le_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ ?_)
    have hwn : w n ∈ closedBall (0 : E) r :=
      ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hw n))
    exact hgood_bound (w n) hwn (hw_ae n)
  rwa [abs_sub_comm, norm_sub_rev]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Total mass of the conjugate Monge–Ampère measure.** Let `u : E → EReal` have convex real
epigraph, be lower semicontinuous, and never take `⊥`, and assume its Fenchel conjugate
`u⋆ = fenchelConjugate (innerₗ E) u` is finite everywhere. Then for every additive Haar measure
`μ`, the total mass of the Monge–Ampère measure of `u⋆` equals the `μ`-measure of the effective
domain `{x | u x ≠ ⊤}`. -/
theorem mongeAmpereMeasure_fenchelConjugate_univ {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥) :
    mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u) univ = μ {x | u x ≠ ⊤} := by
  have hstar_dom : interior {y | fenchelConjugate (innerₗ E) u y ≠ ⊤} = univ := by
    simp [hstar_top]
  rw [mongeAmpereMeasure_apply μ (convex_epigraph_fenchelConjugate (innerₗ E) u) hstar_bot
    AbsolutelyContinuous.rfl MeasurableSet.univ, hstar_dom, inter_univ]
  have hsub₁ : interior {x | u x ≠ ⊤} ⊆
      subgradientImage (innerₗ E) (fenchelConjugate (innerₗ E) u) univ := by
    intro x hx
    obtain ⟨y, hy⟩ := nonempty_subdifferential_of_mem_interior hu hbot hx
    exact (mem_subgradientImage_iff _).2
      ⟨y, mem_univ y, (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).2 hy⟩
  have hsub₂ : subgradientImage (innerₗ E) (fenchelConjugate (innerₗ E) u) univ ⊆
      {x | u x ≠ ⊤} := by
    intro x hx
    obtain ⟨y, -, hy⟩ := (mem_subgradientImage_iff _).1 hx
    exact ne_top_of_mem_subdifferential (innerₗ E)
      ((mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).1 hy)
  have hint_eq : μ (interior {x | u x ≠ ⊤}) = μ {x | u x ≠ ⊤} :=
    measure_interior_of_null_frontier ((convex_setOf_ne_top hu).addHaar_frontier μ)
  exact le_antisymm (measure_mono hsub₂) (hint_eq ▸ measure_mono hsub₁)

/-- **Support localization of the conjugate Monge–Ampère measure.** Let `u : E → EReal` have convex
real epigraph, be lower semicontinuous, and never take `⊥`, with everywhere-finite Fenchel
conjugate `u⋆`. Every closed set `K` containing the subgradient image
`∂u(interior {x | u x ≠ ⊤})` contains the support of `mongeAmpereMeasure μ u⋆`. -/
theorem support_mongeAmpereMeasure_fenchelConjugate_subset_of_isClosed {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥)
    {K : Set E} (hK : IsClosed K)
    (hsub : subgradientImage (innerₗ E) u (interior {x | u x ≠ ⊤}) ⊆ K) :
    (mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u)).support ⊆ K := by
  refine Measure.support_subset_of_isClosed hK ?_
  change mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u) Kᶜ = 0
  have hstar_dom : interior {y | fenchelConjugate (innerₗ E) u y ≠ ⊤} = univ := by
    simp [hstar_top]
  rw [mongeAmpereMeasure_apply μ (convex_epigraph_fenchelConjugate (innerₗ E) u) hstar_bot
    AbsolutelyContinuous.rfl hK.measurableSet.compl, hstar_dom, inter_univ]
  refine measure_mono_null (fun x hx ↦ ?_) ((convex_setOf_ne_top hu).addHaar_frontier μ)
  obtain ⟨y, hyK, hxy⟩ := (mem_subgradientImage_iff _).1 hx
  have hyx : y ∈ subdifferential (innerₗ E) u x :=
    (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).1 hxy
  have hxdom : x ∈ {z | u z ≠ ⊤} := ne_top_of_mem_subdifferential (innerₗ E) hyx
  refine ⟨subset_closure hxdom, fun hxint ↦ hyK ?_⟩
  exact hsub ((mem_subgradientImage_iff _).2 ⟨x, hxint, hyx⟩)

/-- If `toReal ∘ u` is `M`-Lipschitz on `interior {x | u x ≠ ⊤}`, then the support of the conjugate
Monge–Ampère measure `mongeAmpereMeasure μ u⋆` is contained in `closedBall 0 M`. -/
theorem support_mongeAmpereMeasure_fenchelConjugate_subset_of_lipschitzOnWith {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥) {M : ℝ≥0}
    (hlip : LipschitzOnWith M (fun x ↦ (u x).toReal) (interior {x | u x ≠ ⊤})) :
    (mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u)).support ⊆ closedBall 0 M := by
  refine support_mongeAmpereMeasure_fenchelConjugate_subset_of_isClosed μ hu hlsc hbot
    hstar_top hstar_bot isClosed_closedBall ?_
  intro y hy
  obtain ⟨x, hx, hyx⟩ := (mem_subgradientImage_iff _).1 hy
  rw [mem_closedBall_zero_iff]
  exact (lipschitzOnWith_interior_iff_forall_mem_subdifferential_norm_le hu hbot).1 hlip x hx y hyx

/-- **Converse support-to-Lipschitz bound.** If the support of the conjugate Monge–Ampère measure
`mongeAmpereMeasure μ u⋆` lies in `closedBall 0 M`, then `toReal ∘ u` is `M`-Lipschitz on
`interior {x | u x ≠ ⊤}` (and hence all subgradients on the interior have norm at most `M`). -/
theorem lipschitzOnWith_interior_of_support_mongeAmpereMeasure_fenchelConjugate_subset
    {u : E → EReal} (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥) {M : ℝ≥0}
    (hsupp : (mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u)).support ⊆ closedBall 0 M) :
    LipschitzOnWith M (fun x ↦ (u x).toReal) (interior {x | u x ≠ ⊤}) := by
  set D := interior {x | u x ≠ ⊤}
  have hstar_dom : interior {y | fenchelConjugate (innerₗ E) u y ≠ ⊤} = univ := by
    simp [hstar_top]
  have hcompl0 : mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u) (closedBall (0 : E) M)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hsupp) Measure.measure_compl_support
  rw [mongeAmpereMeasure_apply μ (convex_epigraph_fenchelConjugate (innerₗ E) u) hstar_bot
    AbsolutelyContinuous.rfl isClosed_closedBall.measurableSet.compl, hstar_dom, inter_univ]
    at hcompl0
  have hae_sub : ∀ᵐ x ∂μ, x ∉ subgradientImage (innerₗ E)
      (fenchelConjugate (innerₗ E) u) (closedBall (0 : E) M)ᶜ :=
    measure_eq_zero_iff_ae_notMem.1 hcompl0
  refine lipschitzOnWith_of_convexOn_of_ae_norm_gradient_le μ isOpen_interior
    (convex_setOf_ne_top hu).interior
    ((convexOn_toReal hu hbot).subset interior_subset (convex_setOf_ne_top hu).interior) ?_
  filter_upwards [(convexOn_toReal hu hbot).ae_differentiableAt_of_mem_interior (μ := μ), hae_sub]
    with x hdiff hnot hxD
  have hdx : DifferentiableAt ℝ (fun z ↦ (u z).toReal) x := hdiff hxD
  refine ⟨hdx, ?_⟩
  by_contra hgt
  push Not at hgt
  have hgrad : gradient (fun z ↦ (u z).toReal) x ∈ subdifferential (innerₗ E) u x :=
    gradient_toReal_mem_subdifferential hu hbot (interior_subset hxD) hdx
  have hmem : x ∈ subgradientImage (innerₗ E)
      (fenchelConjugate (innerₗ E) u) (closedBall (0 : E) M)ᶜ :=
    (mem_subgradientImage_iff _).2 ⟨gradient (fun z ↦ (u z).toReal) x,
      by simp [not_le.2 hgt],
      (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).2 hgrad⟩
  exact hnot hmem

/-- **Exact equivalence between conjugate Monge–Ampère support radius and interior Lipschitz
constant.** For a lower semicontinuous convex `u : E → EReal` never taking `⊥` with
everywhere-finite Fenchel conjugate `u⋆`, `(mongeAmpereMeasure μ u⋆).support ⊆ closedBall 0 M`
holds if and only if `toReal ∘ u` is `M`-Lipschitz on `interior {x | u x ≠ ⊤}`. -/
theorem support_mongeAmpereMeasure_fenchelConjugate_subset_iff_lipschitzOnWith {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥) {M : ℝ≥0} :
    (mongeAmpereMeasure μ (fenchelConjugate (innerₗ E) u)).support ⊆ closedBall 0 M ↔
      LipschitzOnWith M (fun x ↦ (u x).toReal) (interior {x | u x ≠ ⊤}) :=
  ⟨lipschitzOnWith_interior_of_support_mongeAmpereMeasure_fenchelConjugate_subset μ hu hlsc hbot
    hstar_top hstar_bot,
   support_mongeAmpereMeasure_fenchelConjugate_subset_of_lipschitzOnWith μ hu hlsc hbot
    hstar_top hstar_bot⟩

end ConjugateSupport

/-! ### Conjugate Alexandrov Hessian inversion and integral identities -/

section ConjugateIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `f` is convex, finite near `y`, and `∂f(y) = {x}`, then all subgradients at points `y'`
near `y` converge uniformly to `x` as `y' → y`. -/
private lemma eventually_forall_mem_subdifferential_norm_sub_le_of_singleton {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ z, f z ≠ ⊥) {x y : E}
    (hy : y ∈ interior {z | f z ≠ ⊤}) (huniq : subdifferential (innerₗ E) f y = {x})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y' in 𝓝 y, ∀ x' ∈ subdifferential (innerₗ E) f y', ‖x' - x‖ ≤ δ := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hy)
  have hcomp : IsCompact {z : E × E | z.1 ∈ closedBall y r ∧
      z.2 ∈ subdifferential (innerₗ E) f z.1} :=
    isCompact_setOf_mem_subdifferential hf hbot (isCompact_closedBall y r) hball
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ y' ∈ ball y (min r (1 / ((n : ℝ) + 1))),
      ∃ x' ∈ subdifferential (innerₗ E) f y', δ < ‖x' - x‖ := by
    intro n
    have hpos : (0 : ℝ) < min r (1 / ((n : ℝ) + 1)) := lt_min hr (by positivity)
    by_contra hall
    push Not at hall
    exact hnot (Filter.eventually_of_mem (ball_mem_nhds y hpos) hall)
  choose yn hyn xn hxn hfar using hbad
  have hmem : ∀ n, (yn n, xn n) ∈ {z : E × E | z.1 ∈ closedBall y r ∧
      z.2 ∈ subdifferential (innerₗ E) f z.1} := fun n ↦
    ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hyn n)), hxn n⟩
  obtain ⟨⟨y₀, x₀⟩, ⟨-, hx₀⟩, φ, hφmono, hφlim⟩ := hcomp.tendsto_subseq hmem
  have hyn_lim : Tendsto yn atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (mem_ball.1 (hyn n)).le.trans (min_le_right _ _)
  have hy₀ : y₀ = y :=
    tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφlim)
      (hyn_lim.comp hφmono.tendsto_atTop)
  subst hy₀
  have hx₀_eq : x₀ = x := by
    rw [huniq, mem_singleton_iff] at hx₀
    exact hx₀
  subst hx₀_eq
  have hx_lim : Tendsto (fun n ↦ ‖xn (φ n) - x₀‖) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n ↦ xn (φ n)) atTop (𝓝 x₀) :=
      continuous_snd.continuousAt.tendsto.comp hφlim
    have h2 : Tendsto (fun n ↦ xn (φ n) - x₀) atTop (𝓝 (x₀ - x₀)) :=
      h1.sub (tendsto_const_nhds (x := x₀))
    simpa only [sub_self, norm_zero] using h2.norm
  have hle : δ ≤ 0 := ge_of_tendsto hx_lim (Eventually.of_forall fun n ↦ (hfar (φ n)).le)
  linarith

omit [FiniteDimensional ℝ E] in
/-- The inverse of an invertible positive continuous linear map is positive. -/
private lemma isPositive_symm_of_isPositive {A : E ≃L[ℝ] E}
    (hA : (A : E →L[ℝ] E).IsPositive) : (A.symm : E →L[ℝ] E).IsPositive := by
  have hlin : (A.toLinearEquiv : E →ₗ[ℝ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff (A : E →L[ℝ] E)).2 hA
  exact (ContinuousLinearMap.isPositive_toLinearMap_iff (A.symm : E →L[ℝ] E)).1
    (LinearEquiv.isPositive_symm_iff.2 hlin)

/-- On a finite-dimensional real space, an endomorphism with nonzero determinant is a continuous
linear equivalence. -/
private def equivOfDetNeZero {A : E →L[ℝ] E} (hdet : A.det ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective A
    (not_not.1 (mt LinearMap.det_eq_zero_iff_ker_ne_bot.2 hdet))
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
      (LinearMap.ker_eq_bot.1 (not_not.1 (mt LinearMap.det_eq_zero_iff_ker_ne_bot.2 hdet)))))

/-- **Inversion of the Alexandrov Hessian under Fenchel conjugation.** Let `u : E → EReal` have
convex real epigraph, be lower semicontinuous, and never take `⊥`, with `u⋆` finite in a
neighborhood of `y = ∇(toReal ∘ u)(x)` and never `⊥`. If `u` has an invertible Alexandrov Hessian
`A` at `x` (`A.det ≠ 0`), then there exists a continuous linear equivalence `e : E ≃L[ℝ] E` with
`(e : E →L[ℝ] E) = A` such that `u⋆` has Alexandrov Hessian `e.symm` at `y`, with
`∇(toReal ∘ u⋆)(y) = x` and `alexandrovHessianDet u⋆ y = (alexandrovHessianDet u x)⁻¹`. -/
theorem HasAlexandrovHessian.fenchelConjugate_inv {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ z, u z ≠ ⊥) {x : E} {A : E →L[ℝ] E} (hA : HasAlexandrovHessian u x A)
    (hdet : A.det ≠ 0)
    (hstar_bot : ∀ w, fenchelConjugate (innerₗ E) u w ≠ ⊥)
    (hy_int : gradient (fun z ↦ (u z).toReal) x ∈
      interior {w | fenchelConjugate (innerₗ E) u w ≠ ⊤}) :
    let y := gradient (fun z ↦ (u z).toReal) x
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧
      HasAlexandrovHessian (fenchelConjugate (innerₗ E) u) y (e.symm : E →L[ℝ] E) ∧
      gradient (fun w ↦ (fenchelConjugate (innerₗ E) u w).toReal) y = x ∧
      alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y = (alexandrovHessianDet u x)⁻¹ := by
  intro y
  set e : E ≃L[ℝ] E := equivOfDetNeZero hdet
  have hAe : (e : E →L[ℝ] E) = A := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hstar_conv := convex_epigraph_fenchelConjugate (innerₗ E) u
  have hne_u := eventually_nonempty_subdifferential hu hbot (mem_interior_iff_mem_nhds.1 hA.1)
  have hsub_u : subdifferential (innerₗ E) u x = {y} :=
    subdifferential_eq_singleton_gradient_of_forall_mem_subdifferential_norm_sub_le hne_u hA.2.2
  have hyx : y ∈ subdifferential (innerₗ E) u x := by rw [hsub_u]; exact mem_singleton y
  have hxy : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) u) y :=
    (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).2 hyx
  -- First show `∂u⋆(y) = {x}` using `apply_sub_eq_zero_of_forall_mem_subdifferential_norm_sub_le`.
  have hsub_star : subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) u) y = {x} := by
    refine eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨x, hxy⟩, fun x₁ hx₁ ↦ ?_⟩
    have hyx₁ : y ∈ subdifferential (innerₗ E) u x₁ :=
      (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).1 hx₁
    have hkill : A (x₁ - x) = 0 :=
      apply_sub_eq_zero_of_forall_mem_subdifferential_norm_sub_le hu hyx hyx₁ hA.2.2
    have he0 : e (x₁ - x) = 0 := by
      change (e : E →L[ℝ] E) (x₁ - x) = 0
      rwa [hAe]
    exact sub_eq_zero.1 (e.injective (by simpa using he0))
  -- Invert the uniform first-order subdifferential expansion of `u` at `x` around `y`.
  have hcont : ∀ δ > 0, ∀ᶠ y' in 𝓝 y,
      ∀ x' ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) u) y', ‖x' - x‖ ≤ δ :=
    fun δ hδ ↦ eventually_forall_mem_subdifferential_norm_sub_le_of_singleton hstar_conv hstar_bot
      hy_int hsub_star hδ
  have hexp_star : ∀ ε > 0, ∀ᶠ y' in 𝓝 y,
      ∀ x' ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) u) y',
        ‖x' - x - (e.symm : E →L[ℝ] E) (y' - y)‖ ≤ ε * ‖y' - y‖ := by
    intro ε hε
    set M := ‖(e.symm : E →L[ℝ] E)‖
    set η := min (1 / (2 * (M + 1))) (ε / (2 * (M + 1) ^ 2))
    have hη : 0 < η := by positivity
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hA.2.2 η hη)
    filter_upwards [hcont (ρ / 2) (half_pos hρ)] with y' hy' x' hx'
    have hx'ball : dist x' x < ρ :=
      (dist_eq_norm x' x).trans_lt ((hy' x' hx').trans_lt (half_lt_self hρ))
    have hy'x' : y' ∈ subdifferential (innerₗ E) u x' :=
      (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).1 hx'
    have hb := hball hx'ball y' hy'x'
    set r := y' - y - A (x' - x)
    have hr : ‖r‖ ≤ η * ‖x' - x‖ := hb
    have h1 : e.symm (A (x' - x)) = x' - x := by
      have : A (x' - x) = e (x' - x) := by rw [← hAe]; rfl
      rw [this, e.symm_apply_apply]
    have hsplit : x' - x - e.symm (y' - y) = -e.symm r := by
      have hsr : e.symm r = e.symm (y' - y) - (x' - x) := by
        rw [show r = (y' - y) - A (x' - x) from rfl, map_sub, h1]
      rw [hsr]
      abel
    have hMr : ‖e.symm r‖ ≤ M * (η * ‖x' - x‖) :=
      ((e.symm : E →L[ℝ] E).le_opNorm r).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    have hMη : M * η ≤ 1 / 2 := by
      calc M * η ≤ M * (1 / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg (e.symm : E →L[ℝ] E)]
    have hxle : ‖x' - x‖ ≤ 2 * M * ‖y' - y‖ := by
      have h2 : ‖x' - x‖ ≤ M * ‖y' - y‖ + M * (η * ‖x' - x‖) := by
        calc ‖x' - x‖ = ‖e.symm (y' - y) - e.symm r‖ := by
              rw [show e.symm (y' - y) - e.symm r = x' - x by
                have := congrArg (· + e.symm (y' - y)) hsplit
                simp only [sub_add_cancel] at this
                rw [this]; abel]
          _ ≤ ‖e.symm (y' - y)‖ + ‖e.symm r‖ := norm_sub_le _ _
          _ ≤ M * ‖y' - y‖ + M * (η * ‖x' - x‖) :=
            add_le_add ((e.symm : E →L[ℝ] E).le_opNorm _) hMr
      nlinarith [norm_nonneg (x' - x)]
    rw [ContinuousLinearEquiv.coe_coe, hsplit, norm_neg]
    calc ‖e.symm r‖ ≤ M * (η * ‖x' - x‖) := hMr
      _ ≤ M * (η * (2 * M * ‖y' - y‖)) := by gcongr
      _ = 2 * M ^ 2 * η * ‖y' - y‖ := by ring
      _ ≤ ε * ‖y' - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc 2 * M ^ 2 * η ≤ 2 * (M + 1) ^ 2 * (ε / (2 * (M + 1) ^ 2)) := by
              gcongr
              · nlinarith [norm_nonneg (e.symm : E →L[ℝ] E)]
              · exact min_le_right _ _
          _ = ε := by
            have : M + 1 ≠ 0 := by positivity
            field_simp
  have hne_star :=
    eventually_nonempty_subdifferential hstar_conv hstar_bot (mem_interior_iff_mem_nhds.1 hy_int)
  have hgrad_star : gradient (fun w ↦ (fenchelConjugate (innerₗ E) u w).toReal) y = x :=
    (hasGradientAt_toReal_of_forall_mem_subdifferential_norm_sub_le hne_star hexp_star).gradient
  have hpos_star : (e.symm : E →L[ℝ] E).IsPositive :=
    isPositive_symm_of_isPositive (hAe.symm ▸ hA.2.1)
  have hhas_star : HasAlexandrovHessian (fenchelConjugate (innerₗ E) u) y (e.symm : E →L[ℝ] E) :=
    ⟨hy_int, hpos_star, by simpa only [hgrad_star] using hexp_star⟩
  refine ⟨e, hAe, hhas_star, hgrad_star, ?_⟩
  rw [hhas_star.alexandrovHessianDet_eq hstar_conv hstar_bot,
    hA.alexandrovHessianDet_eq hu hbot, ContinuousLinearEquiv.det_coe_symm, hAe]

/-- Any measurable subset `K` of a set `T` on which the subdifferential of a convex `f` is the
single gradient with positive Alexandrov Hessian `H y` having `det (H y) ≠ 0`, and whose gradient
image is `μ`-null, is itself `μ`-null. -/
private lemma measure_eq_zero_of_image_gradient_eq_zero
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {H H' : E → E →L[ℝ] E} (hH'm : Measurable H') {T K : Set E}
    (hKm : MeasurableSet K) (hKT : K ⊆ T) (hH_eq : ∀ y ∈ T, H y = H' y)
    (hdet_ne : ∀ y ∈ K, (H y).det ≠ 0)
    (hT : ∀ y ∈ T, subdifferential (innerₗ E) f y = {(∇ fun z ↦ (f z).toReal) y} ∧
      (H y).IsPositive ∧ ∀ ε > 0, ∀ᶠ y' in 𝓝 y, ∀ x' ∈ subdifferential (innerₗ E) f y',
        ‖x' - (∇ fun z ↦ (f z).toReal) y - H y (y' - y)‖ ≤ ε * ‖y' - y‖)
    (himg0 : μ ((∇ fun z ↦ (f z).toReal) '' K) = 0) :
    μ K = 0 := by
  have hcovK := withDensity_image_gradient_eq_setLIntegral μ hf (H := H) (t := K)
    (by
      rw [inter_eq_left.2 (fun y hy ↦ hdet_ne y hy)]
      exact hKm)
    (fun y hy ↦ hT y (hKT hy)) 1
  simp only [withDensity_one, Pi.one_apply, mul_one] at hcovK
  have hcovK0 : ∫⁻ y in K, ENNReal.ofReal (H y).det ∂μ = 0 := hcovK ▸ himg0
  have hmeas_det : AEMeasurable (fun y ↦ ENNReal.ofReal (H y).det) (μ.restrict K) := by
    refine (ENNReal.measurable_ofReal.comp
      (ContinuousLinearMap.continuous_det.measurable.comp hH'm)).aemeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    simp only [Function.comp_apply, hH_eq y (hKT hy)]
  have hae0 := (setLIntegral_eq_zero_iff' hKm hmeas_det).1 hcovK0
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae0] with y hy hyK
  have hpos : 0 < (H y).det := lt_of_le_of_ne
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 (hT y (hKT hyK)).2.1).det_nonneg
    (hdet_ne y hyK).symm
  exact (ENNReal.ofReal_pos.2 hpos).ne' (hy hyK)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Conjugate Alexandrov Hessian determinant integral identity (Lebesgue integral form).**
Let `u : E → EReal` have convex real epigraph, be lower semicontinuous, and never take `⊥`, with
everywhere-finite Fenchel conjugate `u⋆ = fenchelConjugate (innerₗ E) u`. For any additive Haar
measure `μ` and any measurable function `g : ℝ → ℝ≥0∞` satisfying `g 0 = 0`,
```
∫⁻ x in {x | u x ≠ ⊤}, g (alexandrovHessianDet u x) ∂μ =
  ∫⁻ y, (if alexandrovHessianDet u⋆ y ≤ 0 then 0
         else ENNReal.ofReal (alexandrovHessianDet u⋆ y) *
                g (1 / alexandrovHessianDet u⋆ y)) ∂μ.
```
-/
theorem lintegral_comp_alexandrovHessianDet_eq_fenchelConjugate {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hg0 : g 0 = 0) :
    ∫⁻ x in {x | u x ≠ ⊤}, g (alexandrovHessianDet u x) ∂μ =
      ∫⁻ y, (if alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y ≤ 0 then 0
             else ENNReal.ofReal (alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y) *
               g (1 / alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y)) ∂μ := by
  set ustar := fenchelConjugate (innerₗ E) u
  have hstar_conv : Convex ℝ {p : E × ℝ | ustar p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ E) u
  have hstar_lsc : LowerSemicontinuous ustar := lowerSemicontinuous_fenchelConjugate_innerₗ u
  have hstar_dom : interior {y | ustar y ≠ ⊤} = univ := by simp [hstar_top]
  have hfm : fenchelConjugate (innerₗ E) ustar = u :=
    fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hu hlsc hbot
  set D := interior {x | u x ≠ ⊤}
  set G := gradient fun x ↦ (u x).toReal
  set Gstar := gradient fun y ↦ (ustar y).toReal
  set Hu := alexandrovHessian u
  set Hstar := alexandrovHessian ustar
  set w : E → ℝ≥0∞ := fun y ↦
    if alexandrovHessianDet ustar y ≤ 0 then 0
    else ENNReal.ofReal (alexandrovHessianDet ustar y) * g (1 / alexandrovHessianDet ustar y)
  -- Extract full-measure measurable sets `S ⊆ D` and `T ⊆ univ` for `u` and `u⋆`.
  have hHu : ∀ᵐ x ∂μ, x ∈ D → ∃ y, ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
      ∀ y' ∈ subdifferential (innerₗ E) u x', ‖y' - y - Hu x (x' - x)‖ ≤ ε * ‖x' - x‖ := by
    filter_upwards [ae_hasAlexandrovHessian μ hu hbot] with x hx hxD
    exact ⟨_, (hx (interior_subset hxD)).2.2⟩
  obtain ⟨S, hSm, hSD, hDS, hS, Hu', hHu'm, hHuS⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient μ hu hbot hHu
  have hHstar : ∀ᵐ y ∂μ, y ∈ interior {z | ustar z ≠ ⊤} → ∃ x, ∀ ε > 0, ∀ᶠ y' in 𝓝 y,
      ∀ x' ∈ subdifferential (innerₗ E) ustar y',
        ‖x' - x - Hstar y (y' - y)‖ ≤ ε * ‖y' - y‖ := by
    filter_upwards [ae_hasAlexandrovHessian μ hstar_conv hstar_bot] with y hy hyD
    exact ⟨_, (hy (interior_subset hyD)).2.2⟩
  obtain ⟨T, hTm, -, hUT, hT, Hstar', hHstar'm, hHstarT⟩ :=
    exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient μ hstar_conv hstar_bot hHstar
  rw [hstar_dom] at hUT
  set Spos := S ∩ {x | (Hu x).det ≠ 0}
  set Tpos := T ∩ {y | (Hstar y).det ≠ 0}
  have hSpos_m : MeasurableSet Spos := by
    have heq : Spos = S ∩ {x | (Hu' x).det ≠ 0} := by
      ext x; simp only [Spos, mem_inter_iff, mem_ofPred_eq]
      exact and_congr_right fun hx ↦ by rw [hHuS x hx]
    exact heq ▸ hSm.inter ((measurableSet_singleton 0).compl.preimage
      (ContinuousLinearMap.continuous_det.measurable.comp hHu'm))
  have hTpos_m : MeasurableSet Tpos := by
    have heq : Tpos = T ∩ {y | (Hstar' y).det ≠ 0} := by
      ext y; simp only [Tpos, mem_inter_iff, mem_ofPred_eq]
      exact and_congr_right fun hy ↦ by rw [hHstarT y hy]
    exact heq ▸ hTm.inter ((measurableSet_singleton 0).compl.preimage
      (ContinuousLinearMap.continuous_det.measurable.comp hHstar'm))
  have hS_has : ∀ x ∈ S, HasAlexandrovHessian u x (Hu x) := fun x hx ↦
    ⟨hSD hx, (hS x hx).2.1, (hS x hx).2.2⟩
  have hT_has : ∀ y ∈ T, HasAlexandrovHessian ustar y (Hstar y) := fun y hy ↦
    ⟨by rw [hstar_dom]; exact mem_univ y, (hT y hy).2.1, (hT y hy).2.2⟩
  -- Step 1: Reduce the LHS integral from `{x | u x ≠ ⊤}` to `Spos`.
  have hLHS : ∫⁻ x in {x | u x ≠ ⊤}, g (alexandrovHessianDet u x) ∂μ =
      ∫⁻ x in Spos, g (alexandrovHessianDet u x) ∂μ := by
    rw [setLIntegral_congr (interior_ae_eq_of_null_frontier
      ((convex_setOf_ne_top hu).addHaar_frontier μ)).symm, setLIntegral_congr hDS,
      ← lintegral_inter_add_sdiff _ S hSpos_m, inter_eq_right.2 inter_subset_left]
    have hzero : ∫⁻ x in S \ Spos, g (alexandrovHessianDet u x) ∂μ = 0 := by
      refine (setLIntegral_eq_zero_iff' (hSm.diff hSpos_m)
        (hg.comp_aemeasurable (aemeasurable_alexandrovHessianDet μ hu hbot)).restrict).2
        (ae_of_all _ fun x hx ↦ ?_)
      have hdet0 : (Hu x).det = 0 := by by_contra hne; exact hx.2 ⟨hx.1, hne⟩
      simp only [Function.comp_apply, (hS_has x hx.1).alexandrovHessianDet_eq hu hbot, hdet0, hg0]
    rw [hzero, add_zero]
  -- Step 2: Apply `withDensity_image_gradient_eq_setLIntegral` to `u` on `Spos` with weight `w`.
  have hcov_Spos : μ.withDensity w (G '' Spos) =
      ∫⁻ x in Spos, g (alexandrovHessianDet u x) ∂μ := by
    rw [withDensity_image_gradient_eq_setLIntegral μ hu (H := Hu) (t := Spos)
      (by rwa [inter_eq_left.2 inter_subset_right]) (fun x hx ↦ hS x hx.1) w]
    refine setLIntegral_congr_fun hSpos_m fun x hx ↦ ?_
    have hhas := hS_has x hx.1
    have hdet_pos : 0 < (Hu x).det := lt_of_le_of_ne
      ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hhas.2.1).det_nonneg hx.2.symm
    obtain ⟨_, -, -, -, hdet_inv⟩ := hhas.fenchelConjugate_inv hu hlsc hbot hx.2 hstar_bot
      (by rw [hstar_dom]; exact mem_univ _)
    have hdet_u : alexandrovHessianDet u x = (Hu x).det := hhas.alexandrovHessianDet_eq hu hbot
    have hdet_star : alexandrovHessianDet ustar (G x) = ((Hu x).det)⁻¹ := by
      simpa only [hdet_u] using hdet_inv
    change ENNReal.ofReal (Hu x).det * w (G x) = g (alexandrovHessianDet u x)
    simp only [w, hdet_star, one_div, inv_inv, hdet_u, not_le.2 (inv_pos.2 hdet_pos), ↓reduceIte]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hdet_pos.le, mul_inv_cancel₀ hx.2,
      ENNReal.ofReal_one, one_mul]
  -- Step 3: Show `μ (Tpos \ G '' Spos) = 0` via change of variables along `Gstar`.
  have hTpos_diff_null : μ (Tpos \ G '' Spos) = 0 := by
    have hsub_union : Tpos \ G '' Spos ⊆
        (Tpos ∩ Gstar ⁻¹' Dᶜ) ∪ (Tpos ∩ Gstar ⁻¹' (D \ S)) := by
      intro y ⟨hyTpos, hyNot⟩
      by_cases hyD : Gstar y ∈ D
      · right
        refine ⟨hyTpos, hyD, fun hyS ↦ hyNot ?_⟩
        have hhas_star := hT_has y hyTpos.1
        obtain ⟨_, -, -, hgrad_u, hdet_u_inv⟩ := hhas_star.fenchelConjugate_inv
          hstar_conv hstar_lsc hstar_bot hyTpos.2 (by simpa only [hfm] using hbot)
          (by simpa only [hfm] using hyD)
        simp only [hfm] at hgrad_u hdet_u_inv
        have hdet_u_ne : (Hu (Gstar y)).det ≠ 0 := by
          rw [← (hS_has _ hyS).alexandrovHessianDet_eq hu hbot, hdet_u_inv,
            hhas_star.alexandrovHessianDet_eq hstar_conv hstar_bot]
          exact inv_ne_zero hyTpos.2
        exact ⟨Gstar y, ⟨hyS, hdet_u_ne⟩, hgrad_u⟩
      · exact Or.inl ⟨hyTpos, hyD⟩
    have hGm : Measurable Gstar := measurable_gradient _
    have hA_null : μ (Tpos ∩ Gstar ⁻¹' Dᶜ) = 0 := by
      refine measure_eq_zero_of_image_gradient_eq_zero μ hstar_conv hHstar'm
        (hTpos_m.inter (hGm measurableSet_interior.compl))
        (inter_subset_left.trans inter_subset_left) hHstarT (fun _ hy ↦ hy.1.2) hT ?_
      refine measure_mono_null ?_ ((convex_setOf_ne_top hu).addHaar_frontier μ)
      rintro x ⟨y, ⟨hyTpos, hyDc⟩, rfl⟩
      have hxy : Gstar y ∈ subdifferential (innerₗ E) ustar y := by
        rw [(hT y hyTpos.1).1]; exact mem_singleton _
      have hyx := (mem_subdifferential_fenchelConjugate_innerₗ_iff hu hlsc hbot).1 hxy
      exact ⟨subset_closure (ne_top_of_mem_subdifferential (innerₗ E) hyx), hyDc⟩
    have hB_null : μ (Tpos ∩ Gstar ⁻¹' (D \ S)) = 0 := by
      refine measure_eq_zero_of_image_gradient_eq_zero μ hstar_conv hHstar'm
        (hTpos_m.inter (hGm (measurableSet_interior.diff hSm)))
        (inter_subset_left.trans inter_subset_left) hHstarT (fun _ hy ↦ hy.1.2) hT ?_
      refine measure_mono_null ?_ (ae_eq_set.1 hDS).1
      rintro x ⟨y, ⟨-, hyDS⟩, rfl⟩
      exact hyDS
    exact measure_mono_null hsub_union (measure_union_null hA_null hB_null)
  -- Step 4: Identify `μ.withDensity w (G '' Spos)` with `∫⁻ y, w y ∂μ`.
  have hTU : μ Tᶜ = 0 := by
    have h := (ae_eq_set.1 hUT).1
    rwa [Set.compl_eq_univ_sdiff]
  have hw_ae_meas : AEMeasurable w μ := by
    have hdetm := aemeasurable_alexandrovHessianDet μ hstar_conv hstar_bot
    set d := hdetm.mk (alexandrovHessianDet ustar)
    have hdm : Measurable d := hdetm.measurable_mk
    have hw_meas : Measurable fun y ↦
        if d y ≤ 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (d y) * g (1 / d y) :=
      Measurable.ite (measurableSet_Iic.preimage hdm) measurable_const
        ((ENNReal.measurable_ofReal.comp hdm).mul (hg.comp (measurable_const.div hdm)))
    refine hw_meas.aemeasurable.congr ?_
    filter_upwards [hdetm.ae_eq_mk] with y hy
    have hy' : d y = alexandrovHessianDet ustar y := hy.symm
    simp only [w, hy']
  have hGSpos_ae : (G '' Spos : Set E) =ᵐ[μ] Tpos := by
    refine ae_eq_set.2 ⟨?_, hTpos_diff_null⟩
    refine measure_mono_null (fun y hy ↦ ?_) hTU
    obtain ⟨⟨x, hxSpos, rfl⟩, hyNotTpos⟩ := hy
    intro hyT
    refine hyNotTpos ⟨hyT, ?_⟩
    change (Hstar (G x)).det ≠ 0
    obtain ⟨_, -, -, -, hdet_inv⟩ := (hS_has x hxSpos.1).fenchelConjugate_inv hu hlsc hbot
      hxSpos.2 hstar_bot (by rw [hstar_dom]; exact mem_univ _)
    rw [← (hT_has (G x) hyT).alexandrovHessianDet_eq hstar_conv hstar_bot]
    have hdet_star : alexandrovHessianDet ustar (G x) = (alexandrovHessianDet u x)⁻¹ := hdet_inv
    rw [hdet_star, (hS_has x hxSpos.1).alexandrovHessianDet_eq hu hbot]
    exact inv_ne_zero hxSpos.2
  have hGSpos_nm : NullMeasurableSet (G '' Spos) μ := hTpos_m.nullMeasurableSet.congr hGSpos_ae.symm
  have hRHS : μ.withDensity w (G '' Spos) = ∫⁻ y, w y ∂μ := by
    rw [withDensity_apply' w (G '' Spos)]
    have hcompl : ∫⁻ y in (G '' Spos)ᶜ, w y ∂μ = 0 := by
      refine (lintegral_eq_zero_iff' hw_ae_meas.restrict).2 ?_
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hTU),
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hTpos_diff_null),
        ae_restrict_mem₀ hGSpos_nm.compl] with y hyTc hyDiff hyNot
      have hyT : y ∈ T := not_not.1 hyTc
      have hdet0 : (Hstar y).det = 0 := by by_contra hne; exact hyDiff ⟨⟨hyT, hne⟩, hyNot⟩
      have hd0 : alexandrovHessianDet ustar y = 0 := by
        rw [(hT_has y hyT).alexandrovHessianDet_eq hstar_conv hstar_bot, hdet0]
      simp [w, hd0]
    rw [← lintegral_add_compl₀ w hGSpos_nm, hcompl, add_zero]
  rw [hLHS, ← hcov_Spos, hRHS]

/-- **Conjugate Alexandrov Hessian determinant integral identity (Bochner integral form).**
Let `u : E → EReal` have convex real epigraph, be lower semicontinuous, and never take `⊥`, with
everywhere-finite Fenchel conjugate `u⋆ = fenchelConjugate (innerₗ E) u`. For any additive Haar
measure `μ` and any measurable function `ζ : ℝ → ℝ` that is nonnegative on `[0, ∞)` with `ζ 0 = 0`,
```
∫ x in {x | u x ≠ ⊤}, ζ (alexandrovHessianDet u x) ∂μ =
  ∫ y, (if alexandrovHessianDet u⋆ y ≤ 0 then 0
        else alexandrovHessianDet u⋆ y * ζ (1 / alexandrovHessianDet u⋆ y)) ∂μ.
```
-/
theorem integral_comp_alexandrovHessianDet_eq_fenchelConjugate {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hlsc : LowerSemicontinuous u)
    (hbot : ∀ x, u x ≠ ⊥)
    (hstar_top : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊤)
    (hstar_bot : ∀ y, fenchelConjugate (innerₗ E) u y ≠ ⊥)
    {ζ : ℝ → ℝ} (hζ : Measurable ζ) (hζ_nonneg : ∀ t ≥ 0, 0 ≤ ζ t) (hζ0 : ζ 0 = 0) :
    ∫ x in {x | u x ≠ ⊤}, ζ (alexandrovHessianDet u x) ∂μ =
      ∫ y, (if alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y ≤ 0 then 0
            else alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y *
              ζ (1 / alexandrovHessianDet (fenchelConjugate (innerₗ E) u) y)) ∂μ := by
  set ustar := fenchelConjugate (innerₗ E) u
  have hstar_conv : Convex ℝ {p : E × ℝ | ustar p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ E) u
  have hLHS_nn : 0 ≤ᵐ[μ.restrict {x | u x ≠ ⊤}] fun x ↦ ζ (alexandrovHessianDet u x) :=
    Eventually.of_forall fun x ↦ hζ_nonneg _ (alexandrovHessianDet_nonneg u x)
  have hLHS_meas : AEStronglyMeasurable (fun x ↦ ζ (alexandrovHessianDet u x))
      (μ.restrict {x | u x ≠ ⊤}) :=
    (hζ.comp_aemeasurable
      (aemeasurable_alexandrovHessianDet μ hu hbot)).restrict.aestronglyMeasurable
  have hRHS_nn : 0 ≤ᵐ[μ] fun y ↦
      if alexandrovHessianDet ustar y ≤ 0 then 0
      else alexandrovHessianDet ustar y * ζ (1 / alexandrovHessianDet ustar y) := by
    refine Eventually.of_forall fun y ↦ ?_
    change (0 : ℝ) ≤ if alexandrovHessianDet ustar y ≤ 0 then 0
      else alexandrovHessianDet ustar y * ζ (1 / alexandrovHessianDet ustar y)
    split_ifs with h
    · exact le_rfl
    · have hpos : 0 < alexandrovHessianDet ustar y := not_le.1 h
      exact mul_nonneg hpos.le (hζ_nonneg _ (by positivity))
  have hRHS_meas : AEStronglyMeasurable
      (fun y ↦ if alexandrovHessianDet ustar y ≤ 0 then 0
        else alexandrovHessianDet ustar y * ζ (1 / alexandrovHessianDet ustar y)) μ := by
    have hdetm := aemeasurable_alexandrovHessianDet μ hstar_conv hstar_bot
    set d := hdetm.mk (alexandrovHessianDet ustar)
    have hdm : Measurable d := hdetm.measurable_mk
    have hm : Measurable fun y ↦
        if d y ≤ 0 then (0 : ℝ) else d y * ζ (1 / d y) :=
      Measurable.ite (measurableSet_Iic.preimage hdm) measurable_const
        (hdm.mul (hζ.comp (measurable_const.div hdm)))
    refine (hm.aemeasurable.congr ?_).aestronglyMeasurable
    filter_upwards [hdetm.ae_eq_mk] with y hy
    have hy' : d y = alexandrovHessianDet ustar y := hy.symm
    simp only [hy']
  rw [integral_eq_lintegral_of_nonneg_ae hLHS_nn hLHS_meas,
    integral_eq_lintegral_of_nonneg_ae hRHS_nn hRHS_meas]
  congr 1
  have hlin := lintegral_comp_alexandrovHessianDet_eq_fenchelConjugate μ hu hlsc hbot
    hstar_top hstar_bot (g := fun t ↦ ENNReal.ofReal (ζ t))
    (ENNReal.measurable_ofReal.comp hζ) (by simp [hζ0])
  rw [hlin]
  refine lintegral_congr fun y ↦ ?_
  split_ifs with h
  · simp
  · have hpos : 0 < alexandrovHessianDet ustar y := not_le.1 h
    rw [ENNReal.ofReal_mul hpos.le]

end ConjugateIntegral

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Self-duality of the unit quadratic.** On any real inner product space, the Fenchel conjugate
of `x ↦ ‖x‖² / 2` with respect to the inner product pairing is itself. -/
theorem fenchelConjugate_half_norm_sq (y : E) :
    fenchelConjugate (innerₗ E) (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  · calc ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
        = (innerₗ E y y : EReal) - ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
          rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub]
          congr 1
          ring
      _ ≤ fenchelConjugate (innerₗ E) (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y :=
          sub_le_fenchelConjugate (innerₗ E) (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y y

private lemma convex_epigraph_half_norm_sq :
    Convex ℝ {p : E × ℝ | ((‖p.1‖ ^ 2 / 2 : ℝ) : EReal) ≤ p.2} := by
  have h := convexOn_mul_norm_sq_add (s := (univ : Set E)) convex_univ (a := 1) zero_le_one 0
  have h' : ConvexOn ℝ univ fun z : E ↦ ‖z‖ ^ 2 / 2 := by
    convert h using 1
    ext z
    ring
  simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 h'

variable [FiniteDimensional ℝ E]

/-- The unit quadratic `x ↦ ‖x‖² / 2` has Alexandrov Hessian equal to the identity operator at
every point `x : E`. -/
theorem hasAlexandrovHessian_half_norm_sq (x : E) :
    HasAlexandrovHessian (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x
      (ContinuousLinearMap.id ℝ E) := by
  have hgrad_eq : (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal).toReal) =
      fun z : E ↦ 1 / 2 * ‖z‖ ^ 2 + 0 := by
    ext z
    simp [EReal.toReal_coe]
    ring
  have hgrad : (gradient fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal).toReal) = id := by
    ext z
    rw [hgrad_eq, gradient_mul_norm_sq_add 1 0 z, one_smul, id_eq]
  refine hasAlexandrovHessian_of_hasFDerivAt_gradient convex_epigraph_half_norm_sq
    (fun _ ↦ EReal.coe_ne_bot _) (by simp) (Eventually.of_forall fun z ↦ ?_) ?_
  · rw [hgrad_eq]
    exact (hasGradientAt_mul_norm_sq_add 1 0 z).differentiableAt
  · rw [hgrad]
    exact hasFDerivAt_id x

/-- The Alexandrov Hessian of `x ↦ ‖x‖² / 2` is the identity operator everywhere. -/
theorem alexandrovHessian_half_norm_sq (x : E) :
    alexandrovHessian (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x =
      ContinuousLinearMap.id ℝ E :=
  (hasAlexandrovHessian_half_norm_sq x).alexandrovHessian_eq convex_epigraph_half_norm_sq
    (fun _ ↦ EReal.coe_ne_bot _)

/-- The Alexandrov Hessian determinant of `x ↦ ‖x‖² / 2` is identically `1`. -/
theorem alexandrovHessianDet_half_norm_sq (x : E) :
    alexandrovHessianDet (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x = 1 := by
  rw [(hasAlexandrovHessian_half_norm_sq x).alexandrovHessianDet_eq convex_epigraph_half_norm_sq
    (fun _ ↦ EReal.coe_ne_bot _)]
  simp [ContinuousLinearMap.det]

/-- The Aleksandrov Monge–Ampère measure of the unit quadratic `x ↦ ‖x‖² / 2` with respect to any
additive Haar measure `μ` is `μ` itself. -/
theorem mongeAmpereMeasure_half_norm_sq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    mongeAmpereMeasure μ (fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) = μ := by
  have h := mongeAmpereMeasure_ite_mul_norm_sq_add μ isOpen_univ convex_univ
    (a := 1) zero_le_one 0
  have hfun : (fun z : E ↦ if z ∈ (univ : Set E) then ((1 / 2 * ‖z‖ ^ 2 + 0 : ℝ) : EReal)
      else ⊤) = fun z : E ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext z
    simp only [mem_univ, ite_true, add_zero, one_div]
    congr 1
    ring
  simpa only [hfun, one_pow, ENNReal.ofReal_one, one_smul, Measure.restrict_univ] using h

/-- **Degenerate-Hessian cone witness.** In positive dimension, the norm cone `x ↦ ‖x‖` has
Alexandrov Hessian determinant `0` at `μ`-almost every point for any additive Haar measure `μ`. -/
theorem ae_alexandrovHessianDet_norm_eq_zero [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, alexandrovHessianDet (fun z : E ↦ ((‖z‖ : ℝ) : EReal)) x = 0 := by
  have hconv : Convex ℝ {p : E × ℝ | ((‖p.1‖ : ℝ) : EReal) ≤ p.2} := by
    have h : ConvexOn ℝ (univ : Set E) fun z : E ↦ ‖z‖ := by
      simpa only [dist_zero_right] using convexOn_dist (0 : E) convex_univ
    simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 h
  have hfun : (fun z : E ↦ ((‖z‖ : ℝ) : EReal).toReal) = fun z : E ↦ 1 * ‖z - 0‖ := by
    ext z
    simp
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with x hx
  have hx0 : x ≠ 0 := hx
  rw [alexandrovHessianDet_eq_det_fderiv_gradient hconv (fun _ ↦ EReal.coe_ne_bot _) (by simp)]
  · rw [hfun]
    exact det_fderiv_gradient_mul_norm_sub_eq_zero 1 hx0
  · filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
    rw [hfun]
    exact (hasGradientAt_mul_norm_sub 1 hz).differentiableAt
  · rw [hfun]
    exact differentiableAt_gradient_mul_norm_sub 1 hx0

/-- On `ℝ`, the norm cone `x ↦ ‖x‖` has Aleksandrov Monge–Ampère mass `2` at the origin (showing
that the singular part is nonzero even though `alexandrovHessianDet` vanishes almost everywhere). -/
theorem mongeAmpereMeasure_norm_singleton_zero_real :
    mongeAmpereMeasure (volume : Measure ℝ) (fun z : ℝ ↦ ((‖z‖ : ℝ) : EReal)) {0} = 2 := by
  have h := mongeAmpereMeasure_mul_norm_sub (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) AbsolutelyContinuous.rfl (r := 1) zero_le_one (0 : ℝ)
  have hfun : (fun z : ℝ ↦ ((1 * ‖z - 0‖ : ℝ) : EReal)) = fun z : ℝ ↦ ((‖z‖ : ℝ) : EReal) := by
    ext z
    simp
  rw [hfun] at h
  rw [h, _root_.smul_apply, dirac_apply_of_mem (mem_singleton (0 : ℝ)), smul_eq_mul, mul_one,
    Real.volume_closedBall]
  norm_num

end Witnesses

end Convex
