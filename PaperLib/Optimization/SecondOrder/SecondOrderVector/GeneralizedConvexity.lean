module

public import PaperLib.Optimization.SecondOrder.SecondOrderVector.DirectionalDeriv
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pointwise Generalized Convexity and Directional Derivative Inequalities

This module develops pointwise generalized convexity notions at a reference point `xBar` with
respect to a domain `X` under standard Lean axioms, connecting global sublevel convexity
(`QuasiconvexOn`) to first- and second-order directional derivative inequalities (`fderiv`, Hilbert
`gradient`, and `demyanovPevnyiDeriv`), together with hierarchy implications and separating
witnesses.

## Main definitions

- `PaperLib.Optimization.IsQuasiconvexAt`: pointwise quasiconvexity at `xBar` relative to `X` over
  any real vector space.
- `PaperLib.Optimization.IsPseudoconvexAt`: pointwise pseudoconvexity at `xBar` relative to `X`.
- `PaperLib.Optimization.IsTwoPseudoconvexAt`: pointwise $2$-pseudoconvexity at `xBar` relative to
  `X` (Ginchev–Guerraggio–Rocca).
- `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`: pointwise strict $2$-pseudoconvexity at `xBar`
  relative to `X` (Ginchev–Ivanov).
- `PaperLib.Optimization.IsQuasiinvexAt`: Hanson quasiinvexity at `xBar` relative to `X` and
  kernel `η`.

## Main results

- `PaperLib.Optimization.QuasiconvexOn.isQuasiconvexAt`,
  `PaperLib.Optimization.quasiconvexOn_iff_forall_isQuasiconvexAt`: global-to-pointwise
  projection and exact equivalence on convex sets `X`.
- `PaperLib.Optimization.IsQuasiconvexAt.fderiv_sub_nonpos`,
  `PaperLib.Optimization.IsQuasiconvexAt.fderiv_sub_nonpos_of_isOpen`,
  `PaperLib.Optimization.IsQuasiconvexAt.inner_gradient_sub_nonpos`,
  `PaperLib.Optimization.IsQuasiconvexAt.inner_gradient_sub_nonpos_of_isOpen`,
  `PaperLib.Optimization.IsQuasiconvexAt.demyanovPevnyiDeriv_sub_nonpos`,
  `PaperLib.Optimization.IsQuasiconvexAt.demyanovPevnyiDeriv_sub_nonpos_gradient`: Mangasarian
  first-order and second-order quasiconvexity inequalities in Fréchet and Hilbert gradient forms.
- `PaperLib.Optimization.isPseudoconvexAt_iff_gradient`,
  `PaperLib.Optimization.isTwoPseudoconvexAt_iff_gradient`,
  `PaperLib.Optimization.isStrictTwoPseudoconvexAt_iff_gradient`,
  `PaperLib.Optimization.isQuasiinvexAt_iff_gradient`: Hilbert gradient characterizations of the
  pointwise generalized convexity classes.
- `PaperLib.Optimization.IsPseudoconvexAt.isTwoPseudoconvexAt`,
  `PaperLib.Optimization.IsStrictTwoPseudoconvexAt.isTwoPseudoconvexAt`,
  `PaperLib.Optimization.IsQuasiconvexAt.isQuasiinvexAt_sub`: hierarchy implications.
- `PaperLib.Optimization.isTwoPseudoconvexAt_mul_abs_not_pseudoconvex`,
  `PaperLib.Optimization.isPseudoconvexAt_fst_not_strictTwoPseudoconvex`,
  `PaperLib.Optimization.isQuasiinvexAt_cubic_not_quasiconvex`: separating witnesses.

## References

- O. L. Mangasarian, *Nonlinear Programming*, Society for Industrial and Applied Mathematics
  (1994), `doi:10.1137/1.9781611971255`.
- J. Jahn, *Vector Optimization*, Springer (2004), `doi:10.1007/978-3-540-24828-6`.
- M. A. Hanson, *On sufficiency of the Kuhn-Tucker conditions*, J. Math. Anal. Appl. (1981),
  `doi:10.1016/0022-247x(81)90123-2`.
- S. Schaible, *Second-order characterizations of pseudoconvex quadratic functions*, J. Optim.
  Theory Appl. (1977), `doi:10.1007/bf00932540`.
- A. Ben-Tal and J. Zowe, *Directional derivatives in nonsmooth optimization*, J. Optim. Theory
  Appl. (1985), `doi:10.1007/bf00942193`.
-/

public section

namespace PaperLib.Optimization

open Filter Topology
open scoped InnerProductSpace

/-! ### Pointwise quasiconvexity (`IsQuasiconvexAt`) -/

section QuasiconvexAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `φ` is quasiconvex at `xBar` with respect to `X` if for every `y ∈ X` with `φ y ≤ φ xBar`
and every `t ∈ [0, 1]` whose convex combination `(1 - t) • xBar + t • y` belongs to `X`, one has
`φ (xBar + t • (y - xBar)) ≤ φ xBar`. -/
@[expose]
def IsQuasiconvexAt (X : Set E) (φ : E → ℝ) (xBar : E) : Prop :=
  ∀ y ∈ X, φ y ≤ φ xBar → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (1 - t) • xBar + t • y ∈ X → φ (xBar + t • (y - xBar)) ≤ φ xBar

/-- Definitional equality for `PaperLib.Optimization.IsQuasiconvexAt`. -/
theorem isQuasiconvexAt_def (X : Set E) (φ : E → ℝ) (xBar : E) :
    IsQuasiconvexAt X φ xBar =
      (∀ y ∈ X, φ y ≤ φ xBar → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • xBar + t • y ∈ X → φ (xBar + t • (y - xBar)) ≤ φ xBar) := rfl

/-- Logical characterization of `PaperLib.Optimization.IsQuasiconvexAt`. -/
@[grind =]
theorem isQuasiconvexAt_iff {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsQuasiconvexAt X φ xBar ↔
      ∀ y ∈ X, φ y ≤ φ xBar → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • xBar + t • y ∈ X → φ (xBar + t • (y - xBar)) ≤ φ xBar := Iff.rfl

/-- Application projection for `PaperLib.Optimization.IsQuasiconvexAt`. -/
theorem IsQuasiconvexAt.apply {X : Set E} {φ : E → ℝ} {xBar y : E} {t : ℝ}
    (h : IsQuasiconvexAt X φ xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hmem : (1 - t) • xBar + t • y ∈ X) :
    φ (xBar + t • (y - xBar)) ≤ φ xBar :=
  h y hy hle t ht hmem

/-- Global sublevel quasiconvexity `QuasiconvexOn ℝ X φ` implies pointwise quasiconvexity at
every point `xBar ∈ X`. -/
theorem QuasiconvexOn.isQuasiconvexAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : QuasiconvexOn ℝ X φ) (hxBar : xBar ∈ X) : IsQuasiconvexAt X φ xBar := by
  intro y hy hle t ht _
  have hconv := h (φ xBar) ⟨hxBar, le_rfl⟩ ⟨hy, hle⟩
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hpt : (1 - t) • xBar + t • y = xBar + t • (y - xBar) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  simpa only [Set.mem_ofPred_eq, hpt] using hconv.2

/-- On a convex set `X`, global sublevel quasiconvexity `QuasiconvexOn ℝ X φ` is equivalent to
pointwise quasiconvexity `IsQuasiconvexAt X φ x` at every `x ∈ X`. -/
theorem quasiconvexOn_iff_forall_isQuasiconvexAt {X : Set E} {φ : E → ℝ} (hX : Convex ℝ X) :
    QuasiconvexOn ℝ X φ ↔ ∀ x ∈ X, IsQuasiconvexAt X φ x := by
  constructor
  · exact fun h x hx ↦ QuasiconvexOn.isQuasiconvexAt h hx
  · intro h
    rw [quasiconvexOn_iff_le_max]
    refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_le : b ≤ 1 := by linarith
    have ha_eq : a = 1 - b := by linarith
    have hmem : a • x + b • y ∈ X := hX hx hy ha hb hab
    rcases le_total (φ y) (φ x) with hle | hle
    · have hpt : a • x + b • y = x + b • (y - x) := by
        rw [ha_eq, sub_smul, one_smul, smul_sub]
        abel
      have hval := (h x hx).apply hy hle ⟨hb, hb_le⟩ (by rwa [← ha_eq])
      rw [hpt]
      exact hval.trans (le_max_left _ _)
    · have ha_le : a ≤ 1 := by linarith
      have hb_eq : b = 1 - a := by linarith
      have hmem_y : (1 - a) • y + a • x ∈ X := by
        simpa only [← hb_eq, add_comm] using hmem
      have hpt : a • x + b • y = y + a • (x - y) := by
        rw [hb_eq, sub_smul, one_smul, smul_sub]
        abel
      have hval := (h y hy).apply hx hle ⟨ha, ha_le⟩ hmem_y
      rw [hpt]
      exact hval.trans (le_max_right _ _)

end QuasiconvexAt

/-! ### Mangasarian first-order and second-order quasiconvexity inequalities -/

section QuasiconvexInequalities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eventually_ray_le_of_isQuasiconvexAt {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : X ∈ 𝓝 xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (xBar + t • (y - xBar)) - φ xBar ≤ 0 := by
  have hc : Continuous (fun t : ℝ ↦ (1 - t) • xBar + t • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hc0 : ((1 : ℝ) - 0) • xBar + (0 : ℝ) • y = xBar := by simp
  have hevX : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) • xBar + t • y ∈ X := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 - t) • xBar + t • y) (𝓝[>] 0) (𝓝 xBar) := by
      simpa only [hc0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h0.eventually hX
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 := by
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
    exact hlt.mono fun _ ht ↦ ht.le
  filter_upwards [self_mem_nhdsWithin, hev1, hevX] with t (ht : 0 < t) ht1 htX
  exact sub_nonpos.mpr (hqc.apply hy hle ⟨ht.le, ht1⟩ htX)

/-- **Mangasarian first-order characterization**: if `φ` is quasiconvex at `xBar` with respect to
`X`, `X ∈ 𝓝 xBar`, and `φ` is differentiable at `xBar`, then `φ y ≤ φ xBar` for `y ∈ X` implies
`fderiv ℝ φ xBar (y - xBar) ≤ 0`. -/
theorem IsQuasiconvexAt.fderiv_sub_nonpos {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : X ∈ 𝓝 xBar) (hdiff : DifferentiableAt ℝ φ xBar)
    (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    fderiv ℝ φ xBar (y - xBar) ≤ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ φ (xBar + t • (y - xBar)))
      (fderiv ℝ φ xBar (y - xBar)) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ xBar + t • (y - xBar)) (y - xBar) 0 := by
      simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xBar)).const_add xBar
    have hx0 : xBar + (0 : ℝ) • (y - xBar) = xBar := by simp
    have hf : HasFDerivAt φ (fderiv ℝ φ xBar) (xBar + (0 : ℝ) • (y - xBar)) := by
      rw [hx0]
      exact hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hg
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (xBar + t • (y - xBar)) - φ xBar))
      (𝓝[>] 0) (𝓝 (fderiv ℝ φ xBar (y - xBar))) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hline.tendsto_slope_zero_right
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin, eventually_ray_le_of_isQuasiconvexAt hqc hX hy hle] with
    t (ht : 0 < t) hle_t
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hle_t

/-- Open-domain form of `PaperLib.Optimization.IsQuasiconvexAt.fderiv_sub_nonpos`. -/
theorem IsQuasiconvexAt.fderiv_sub_nonpos_of_isOpen {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : IsOpen X) (hxBar : xBar ∈ X)
    (hdiff : DifferentiableAt ℝ φ xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    fderiv ℝ φ xBar (y - xBar) ≤ 0 :=
  hqc.fderiv_sub_nonpos (hX.mem_nhds hxBar) hdiff hy hle

/-- **Second-order nonpositivity for quasiconvex functions**: if `φ` is quasiconvex at `xBar` with
respect to `X ∈ 𝓝 xBar`, `y ∈ X` satisfies `φ y ≤ φ xBar` and `fderiv ℝ φ xBar (y - xBar) = 0`,
and `φ` is second-order directionally differentiable at `xBar` in direction `y - xBar`, then
`demyanovPevnyiDeriv φ xBar (y - xBar) ≤ 0`. -/
theorem IsQuasiconvexAt.demyanovPevnyiDeriv_sub_nonpos {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : X ∈ 𝓝 xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar)
    (hslope : fderiv ℝ φ xBar (y - xBar) = 0)
    (hd2 : SecondOrderDirDiffAt φ xBar (y - xBar)) :
    demyanovPevnyiDeriv φ xBar (y - xBar) ≤ 0 := by
  refine hd2.demyanovPevnyiDeriv_nonpos_of_eventually_le ?_
  filter_upwards [eventually_ray_le_of_isQuasiconvexAt hqc hX hy hle] with t hle_t
  simpa only [hslope, mul_zero, sub_zero] using hle_t

end QuasiconvexInequalities

section QuasiconvexInequalitiesGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert gradient form of `PaperLib.Optimization.IsQuasiconvexAt.fderiv_sub_nonpos`. -/
theorem IsQuasiconvexAt.inner_gradient_sub_nonpos {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : X ∈ 𝓝 xBar) (hdiff : DifferentiableAt ℝ φ xBar)
    (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    ⟪gradient φ xBar, y - xBar⟫_ℝ ≤ 0 := by
  rw [← hdiff.hasGradientAt.fderiv_apply]
  exact hqc.fderiv_sub_nonpos hX hdiff hy hle

/-- Open-domain Hilbert gradient form of
`PaperLib.Optimization.IsQuasiconvexAt.fderiv_sub_nonpos_of_isOpen`. -/
theorem IsQuasiconvexAt.inner_gradient_sub_nonpos_of_isOpen {X : Set E} {φ : E → ℝ} {xBar y : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : IsOpen X) (hxBar : xBar ∈ X)
    (hdiff : DifferentiableAt ℝ φ xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    ⟪gradient φ xBar, y - xBar⟫_ℝ ≤ 0 :=
  hqc.inner_gradient_sub_nonpos (hX.mem_nhds hxBar) hdiff hy hle

/-- Hilbert gradient form of
`PaperLib.Optimization.IsQuasiconvexAt.demyanovPevnyiDeriv_sub_nonpos` on an open set `X`. -/
theorem IsQuasiconvexAt.demyanovPevnyiDeriv_sub_nonpos_gradient {X : Set E} {φ : E → ℝ}
    {xBar y : E} (hqc : IsQuasiconvexAt X φ xBar) (hX : IsOpen X) (hxBar : xBar ∈ X)
    (hdiff : DifferentiableAt ℝ φ xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar)
    (hgrad : ⟪gradient φ xBar, y - xBar⟫_ℝ = 0)
    (hd2 : SecondOrderDirDiffAt φ xBar (y - xBar)) :
    demyanovPevnyiDeriv φ xBar (y - xBar) ≤ 0 := by
  have hslope : fderiv ℝ φ xBar (y - xBar) = 0 := by
    rwa [hdiff.hasGradientAt.fderiv_apply]
  exact hqc.demyanovPevnyiDeriv_sub_nonpos (hX.mem_nhds hxBar) hy hle hslope hd2

end QuasiconvexInequalitiesGradient

/-! ### Pointwise pseudoconvexity, $2$-pseudoconvexity, strict $2$-pseudoconvexity, and
quasiinvexity -/

section GeneralizedConvexityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ` is pseudoconvex at `xBar` with respect to `X` if `φ` is differentiable at `xBar` and for
every `y ∈ X`, `φ y < φ xBar` implies `fderiv ℝ φ xBar (y - xBar) < 0`. -/
@[expose]
def IsPseudoconvexAt (X : Set E) (φ : E → ℝ) (xBar : E) : Prop :=
  DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) < 0

/-- Definitional equality for `PaperLib.Optimization.IsPseudoconvexAt`. -/
theorem isPseudoconvexAt_def (X : Set E) (φ : E → ℝ) (xBar : E) :
    IsPseudoconvexAt X φ xBar =
      (DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) < 0) := rfl

/-- Logical characterization of `PaperLib.Optimization.IsPseudoconvexAt`. -/
@[grind =]
theorem isPseudoconvexAt_iff {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) < 0 := Iff.rfl

/-- Differentiability projection for `PaperLib.Optimization.IsPseudoconvexAt`. -/
theorem IsPseudoconvexAt.differentiableAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : IsPseudoconvexAt X φ xBar) : DifferentiableAt ℝ φ xBar := h.1

/-- First-order strict inequality projection for `PaperLib.Optimization.IsPseudoconvexAt`. -/
theorem IsPseudoconvexAt.fderiv_sub_neg {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsPseudoconvexAt X φ xBar) (hy : y ∈ X) (hlt : φ y < φ xBar) :
    fderiv ℝ φ xBar (y - xBar) < 0 := h.2 y hy hlt

/-- `φ` is $2$-pseudoconvex at `xBar` with respect to `X` (Ginchev–Guerraggio–Rocca 2006) if `φ`
is differentiable at `xBar`, `φ y < φ xBar` implies `fderiv ℝ φ xBar (y - xBar) ≤ 0` for `y ∈ X`,
and whenever `y ∈ X` satisfies `φ y < φ xBar` and `fderiv ℝ φ xBar (y - xBar) = 0`, `φ` is
second-order directionally differentiable at `xBar` in direction `y - xBar` with
`demyanovPevnyiDeriv φ xBar (y - xBar) < 0`. -/
@[expose]
def IsTwoPseudoconvexAt (X : Set E) (φ : E → ℝ) (xBar : E) : Prop :=
  DifferentiableAt ℝ φ xBar ∧
    (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
    (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
      SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0)

/-- Definitional equality for `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem isTwoPseudoconvexAt_def (X : Set E) (φ : E → ℝ) (xBar : E) :
    IsTwoPseudoconvexAt X φ xBar =
      (DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
        (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0)) :=
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
@[grind =]
theorem isTwoPseudoconvexAt_iff {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsTwoPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
        (∀ y ∈ X, φ y < φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0) :=
  Iff.rfl

/-- Differentiability projection for `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem IsTwoPseudoconvexAt.differentiableAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : IsTwoPseudoconvexAt X φ xBar) : DifferentiableAt ℝ φ xBar := h.1

/-- First-order nonpositivity projection for `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem IsTwoPseudoconvexAt.fderiv_sub_nonpos {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hlt : φ y < φ xBar) :
    fderiv ℝ φ xBar (y - xBar) ≤ 0 := h.2.1 y hy hlt

/-- Second-order directional differentiability projection for
`PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem IsTwoPseudoconvexAt.secondOrderDirDiffAt {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hlt : φ y < φ xBar)
    (h0 : fderiv ℝ φ xBar (y - xBar) = 0) :
    SecondOrderDirDiffAt φ xBar (y - xBar) := (h.2.2 y hy hlt h0).1

/-- Second-order strict negativity projection for `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem IsTwoPseudoconvexAt.demyanovPevnyiDeriv_sub_neg {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hlt : φ y < φ xBar)
    (h0 : fderiv ℝ φ xBar (y - xBar) = 0) :
    demyanovPevnyiDeriv φ xBar (y - xBar) < 0 := (h.2.2 y hy hlt h0).2

/-- `φ` is strictly $2$-pseudoconvex at `xBar` with respect to `X` (Ginchev–Ivanov 2008) if `φ`
is differentiable at `xBar`, `φ y ≤ φ xBar` implies `fderiv ℝ φ xBar (y - xBar) ≤ 0` for
`y ∈ X \ {xBar}`, and whenever `y ∈ X \ {xBar}` satisfies `φ y ≤ φ xBar` and
`fderiv ℝ φ xBar (y - xBar) = 0`, `φ` is second-order directionally differentiable at `xBar` in
direction `y - xBar` with `demyanovPevnyiDeriv φ xBar (y - xBar) < 0`. -/
@[expose]
def IsStrictTwoPseudoconvexAt (X : Set E) (φ : E → ℝ) (xBar : E) : Prop :=
  DifferentiableAt ℝ φ xBar ∧
    (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
    (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
      SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0)

/-- Definitional equality for `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem isStrictTwoPseudoconvexAt_def (X : Set E) (φ : E → ℝ) (xBar : E) :
    IsStrictTwoPseudoconvexAt X φ xBar =
      (DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0)) :=
  rfl

/-- Logical characterization of `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
@[grind =]
theorem isStrictTwoPseudoconvexAt_iff {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsStrictTwoPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) ≤ 0) ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → fderiv ℝ φ xBar (y - xBar) = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar) ∧ demyanovPevnyiDeriv φ xBar (y - xBar) < 0) :=
  Iff.rfl

/-- Differentiability projection for `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem IsStrictTwoPseudoconvexAt.differentiableAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : IsStrictTwoPseudoconvexAt X φ xBar) : DifferentiableAt ℝ φ xBar := h.1

/-- First-order nonpositivity projection for `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem IsStrictTwoPseudoconvexAt.fderiv_sub_nonpos {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsStrictTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hne : y ≠ xBar) (hle : φ y ≤ φ xBar) :
    fderiv ℝ φ xBar (y - xBar) ≤ 0 := h.2.1 y hy hne hle

/-- Second-order directional differentiability projection for
`PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem IsStrictTwoPseudoconvexAt.secondOrderDirDiffAt {X : Set E} {φ : E → ℝ} {xBar y : E}
    (h : IsStrictTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hne : y ≠ xBar) (hle : φ y ≤ φ xBar)
    (h0 : fderiv ℝ φ xBar (y - xBar) = 0) :
    SecondOrderDirDiffAt φ xBar (y - xBar) := (h.2.2 y hy hne hle h0).1

/-- Second-order strict negativity projection for
`PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem IsStrictTwoPseudoconvexAt.demyanovPevnyiDeriv_sub_neg {X : Set E} {φ : E → ℝ}
    {xBar y : E} (h : IsStrictTwoPseudoconvexAt X φ xBar) (hy : y ∈ X) (hne : y ≠ xBar)
    (hle : φ y ≤ φ xBar) (h0 : fderiv ℝ φ xBar (y - xBar) = 0) :
    demyanovPevnyiDeriv φ xBar (y - xBar) < 0 := (h.2.2 y hy hne hle h0).2

/-- `φ` is quasiinvex at `xBar` with respect to `X` and kernel `η : E → E → E` (Hanson) if `φ`
is differentiable at `xBar` and `φ y ≤ φ xBar` implies `fderiv ℝ φ xBar (η y xBar) ≤ 0` for all
`y ∈ X`. -/
@[expose]
def IsQuasiinvexAt (X : Set E) (η : E → E → E) (φ : E → ℝ) (xBar : E) : Prop :=
  DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y ≤ φ xBar → fderiv ℝ φ xBar (η y xBar) ≤ 0

/-- Definitional equality for `PaperLib.Optimization.IsQuasiinvexAt`. -/
theorem isQuasiinvexAt_def (X : Set E) (η : E → E → E) (φ : E → ℝ) (xBar : E) :
    IsQuasiinvexAt X η φ xBar =
      (DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y ≤ φ xBar → fderiv ℝ φ xBar (η y xBar) ≤ 0) := rfl

/-- Logical characterization of `PaperLib.Optimization.IsQuasiinvexAt`. -/
@[grind =]
theorem isQuasiinvexAt_iff {X : Set E} {η : E → E → E} {φ : E → ℝ} {xBar : E} :
    IsQuasiinvexAt X η φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y ≤ φ xBar → fderiv ℝ φ xBar (η y xBar) ≤ 0 :=
  Iff.rfl

/-- Differentiability projection for `PaperLib.Optimization.IsQuasiinvexAt`. -/
theorem IsQuasiinvexAt.differentiableAt {X : Set E} {η : E → E → E} {φ : E → ℝ} {xBar : E}
    (h : IsQuasiinvexAt X η φ xBar) : DifferentiableAt ℝ φ xBar := h.1

/-- First-order inequality projection for `PaperLib.Optimization.IsQuasiinvexAt`. -/
theorem IsQuasiinvexAt.fderiv_nonpos {X : Set E} {η : E → E → E} {φ : E → ℝ} {xBar y : E}
    (h : IsQuasiinvexAt X η φ xBar) (hy : y ∈ X) (hle : φ y ≤ φ xBar) :
    fderiv ℝ φ xBar (η y xBar) ≤ 0 := h.2 y hy hle

end GeneralizedConvexityDefs

section GeneralizedConvexityGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert gradient characterization of `PaperLib.Optimization.IsPseudoconvexAt`. -/
theorem isPseudoconvexAt_iff_gradient {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y < φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ < 0 := by
  refine and_congr_right fun hdiff ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  rw [hdiff.hasGradientAt.fderiv_apply]

/-- Hilbert gradient characterization of `PaperLib.Optimization.IsTwoPseudoconvexAt`. -/
theorem isTwoPseudoconvexAt_iff_gradient {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsTwoPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, φ y < φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar)) ∧
        (∀ y ∈ X, φ y < φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ ≤ 0) ∧
        (∀ y ∈ X, φ y < φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ = 0 →
          demyanovPevnyiDeriv φ xBar (y - xBar) < 0) := by
  refine and_congr_right fun hdiff ↦ ?_
  have heq : ∀ y : E, fderiv ℝ φ xBar (y - xBar) = ⟪gradient φ xBar, y - xBar⟫_ℝ :=
    fun y ↦ hdiff.hasGradientAt.fderiv_apply
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy hlt h0 ↦ (h2 y hy hlt ((heq y).trans h0)).1,
      fun y hy hlt ↦ (heq y) ▸ h1 y hy hlt,
      fun y hy hlt h0 ↦ (h2 y hy hlt ((heq y).trans h0)).2⟩
  · rintro ⟨hd2, h1, h2⟩
    refine ⟨fun y hy hlt ↦ (heq y).symm ▸ h1 y hy hlt,
      fun y hy hlt h0 ↦ ⟨hd2 y hy hlt ((heq y).symm.trans h0),
        h2 y hy hlt ((heq y).symm.trans h0)⟩⟩

/-- Hilbert gradient characterization of `PaperLib.Optimization.IsStrictTwoPseudoconvexAt`. -/
theorem isStrictTwoPseudoconvexAt_iff_gradient {X : Set E} {φ : E → ℝ} {xBar : E} :
    IsStrictTwoPseudoconvexAt X φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ = 0 →
          SecondOrderDirDiffAt φ xBar (y - xBar)) ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ ≤ 0) ∧
        (∀ y ∈ X, y ≠ xBar → φ y ≤ φ xBar → ⟪gradient φ xBar, y - xBar⟫_ℝ = 0 →
          demyanovPevnyiDeriv φ xBar (y - xBar) < 0) := by
  refine and_congr_right fun hdiff ↦ ?_
  have heq : ∀ y : E, fderiv ℝ φ xBar (y - xBar) = ⟪gradient φ xBar, y - xBar⟫_ℝ :=
    fun y ↦ hdiff.hasGradientAt.fderiv_apply
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy hne hle h0 ↦ (h2 y hy hne hle ((heq y).trans h0)).1,
      fun y hy hne hle ↦ (heq y) ▸ h1 y hy hne hle,
      fun y hy hne hle h0 ↦ (h2 y hy hne hle ((heq y).trans h0)).2⟩
  · rintro ⟨hd2, h1, h2⟩
    refine ⟨fun y hy hne hle ↦ (heq y).symm ▸ h1 y hy hne hle,
      fun y hy hne hle h0 ↦ ⟨hd2 y hy hne hle ((heq y).symm.trans h0),
        h2 y hy hne hle ((heq y).symm.trans h0)⟩⟩

/-- Hilbert gradient characterization of `PaperLib.Optimization.IsQuasiinvexAt`. -/
theorem isQuasiinvexAt_iff_gradient {X : Set E} {η : E → E → E} {φ : E → ℝ} {xBar : E} :
    IsQuasiinvexAt X η φ xBar ↔
      DifferentiableAt ℝ φ xBar ∧ ∀ y ∈ X, φ y ≤ φ xBar → ⟪gradient φ xBar, η y xBar⟫_ℝ ≤ 0 := by
  refine and_congr_right fun hdiff ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  rw [hdiff.hasGradientAt.fderiv_apply]

end GeneralizedConvexityGradient

/-! ### Hierarchy and separating witnesses -/

section Hierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every pseudoconvex function at `xBar` is $2$-pseudoconvex at `xBar`. -/
theorem IsPseudoconvexAt.isTwoPseudoconvexAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : IsPseudoconvexAt X φ xBar) : IsTwoPseudoconvexAt X φ xBar :=
  ⟨h.differentiableAt,
    fun _ hy hlt ↦ (h.fderiv_sub_neg hy hlt).le,
    fun _ hy hlt h0 ↦ absurd h0 (h.fderiv_sub_neg hy hlt).ne⟩

/-- Every strictly $2$-pseudoconvex function at `xBar` is $2$-pseudoconvex at `xBar`. -/
theorem IsStrictTwoPseudoconvexAt.isTwoPseudoconvexAt {X : Set E} {φ : E → ℝ} {xBar : E}
    (h : IsStrictTwoPseudoconvexAt X φ xBar) : IsTwoPseudoconvexAt X φ xBar := by
  refine ⟨h.differentiableAt, fun y hy hlt ↦ ?_, fun y hy hlt h0 ↦ ?_⟩
  · have hne : y ≠ xBar := fun heq ↦ (heq ▸ hlt).false
    exact h.fderiv_sub_nonpos hy hne hlt.le
  · have hne : y ≠ xBar := fun heq ↦ (heq ▸ hlt).false
    exact ⟨h.secondOrderDirDiffAt hy hne hlt.le h0,
      h.demyanovPevnyiDeriv_sub_neg hy hne hlt.le h0⟩

/-- Every differentiable function that is quasiconvex at `xBar` on a neighborhood `X ∈ 𝓝 xBar` is
quasiinvex at `xBar` with respect to the standard difference kernel `η y x = y - x`. -/
theorem IsQuasiconvexAt.isQuasiinvexAt_sub {X : Set E} {φ : E → ℝ} {xBar : E}
    (hqc : IsQuasiconvexAt X φ xBar) (hX : X ∈ 𝓝 xBar) (hdiff : DifferentiableAt ℝ φ xBar) :
    IsQuasiinvexAt X (fun y x ↦ y - x) φ xBar :=
  ⟨hdiff, fun _ hy hle ↦ hqc.fderiv_sub_nonpos hX hdiff hy hle⟩

end Hierarchy

section Witnesses

/-- **Separating witness ($2$-pseudoconvex and strictly $2$-pseudoconvex vs. pseudoconvex)**:
`x ↦ x * |x|` at `0` on `Set.univ : Set ℝ` is strictly $2$-pseudoconvex (hence $2$-pseudoconvex)
yet fails to be pseudoconvex at `0`. -/
theorem isTwoPseudoconvexAt_mul_abs_not_pseudoconvex :
    IsStrictTwoPseudoconvexAt (Set.univ : Set ℝ) (fun x : ℝ ↦ x * |x|) 0 ∧
      IsTwoPseudoconvexAt (Set.univ : Set ℝ) (fun x : ℝ ↦ x * |x|) 0 ∧
      ¬ IsPseudoconvexAt (Set.univ : Set ℝ) (fun x : ℝ ↦ x * |x|) 0 := by
  have hderiv0 : HasDerivAt (fun x : ℝ ↦ x * |x|) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]
  have hfderiv0 : fderiv ℝ (fun x : ℝ ↦ x * |x|) 0 = 0 := by
    rw [hderiv0.hasFDerivAt.fderiv]
    ext
    simp
  have hstrict : IsStrictTwoPseudoconvexAt (Set.univ : Set ℝ) (fun x : ℝ ↦ x * |x|) 0 := by
    refine ⟨hderiv0.differentiableAt, fun y _ _ _ ↦ ?_, fun y _ hne hle _ ↦ ?_⟩
    · rw [hfderiv0]
      rfl
    · have hy_neg : y < 0 := by
        rcases lt_trichotomy y 0 with hlt | rfl | hgt
        · exact hlt
        · exact absurd rfl hne
        · exfalso
          have hpos : 0 < y * |y| := mul_pos hgt (abs_pos.mpr hgt.ne')
          simp only [zero_mul, abs_zero] at hle
          linarith
      have hdp := hasDemyanovPevnyiDeriv_mul_abs_zero (y - 0)
      refine ⟨hdp.secondOrderDirDiffAt, ?_⟩
      rw [hdp.demyanovPevnyiDeriv_eq, sub_zero, abs_of_neg hy_neg]
      nlinarith
  refine ⟨hstrict, hstrict.isTwoPseudoconvexAt, fun hpseudo ↦ ?_⟩
  have hlt : (-1 : ℝ) * |-1| < (0 : ℝ) * |0| := by norm_num
  have hneg := hpseudo.fderiv_sub_neg (Set.mem_univ (-1)) hlt
  rw [hfderiv0] at hneg
  exact lt_irrefl (0 : ℝ) hneg

/-- **Separating witness (pseudoconvex and $2$-pseudoconvex vs. strictly $2$-pseudoconvex)**:
the first coordinate functional `x ↦ x 0` on `EuclideanSpace ℝ (Fin 2)` at `0` is pseudoconvex
(hence $2$-pseudoconvex) on `Set.univ`, yet fails to be strictly $2$-pseudoconvex at `0`. -/
theorem isPseudoconvexAt_fst_not_strictTwoPseudoconvex :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    IsPseudoconvexAt Set.univ φ 0 ∧
      IsTwoPseudoconvexAt Set.univ φ 0 ∧
      ¬ IsStrictTwoPseudoconvexAt Set.univ φ 0 := by
  dsimp only
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hφ_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = proj₀ := rfl
  have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 = proj₀ := by
    rw [hφ_eq, ContinuousLinearMap.fderiv]
  have hpseudo : IsPseudoconvexAt Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 := by
    refine ⟨proj₀.differentiableAt, fun y _ hlt ↦ ?_⟩
    rw [hfderiv]
    simpa [proj₀] using hlt
  refine ⟨hpseudo, hpseudo.isTwoPseudoconvexAt, fun hstrict ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun z ↦ z 1) h0
    simp [e₁] at h1
  have he₁_le : e₁ 0 ≤ (0 : EuclideanSpace ℝ (Fin 2)) 0 := by simp [e₁]
  have he₁_fderiv :
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 (e₁ - 0) = 0 := by
    rw [hfderiv]
    simp [proj₀, e₁]
  have hdp_neg := hstrict.demyanovPevnyiDeriv_sub_neg (Set.mem_univ e₁) he₁_ne he₁_le he₁_fderiv
  have hdp_zero : demyanovPevnyiDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 (e₁ - 0) = 0 := by
    rw [hφ_eq]
    exact (ContinuousLinearMap.hasDemyanovPevnyiDeriv proj₀ 0 (e₁ - 0)).demyanovPevnyiDeriv_eq
  rw [hdp_zero] at hdp_neg
  exact lt_irrefl (0 : ℝ) hdp_neg

/-- **Separating witness (quasiinvex vs. quasiconvex)**: the cubic `g(x) = -x ^ 3 + x ^ 2` at `0`
on `Set.univ : Set ℝ` is quasiinvex at `0` for every kernel `η : ℝ → ℝ → ℝ`, yet is not
quasiconvex at `0`. -/
theorem isQuasiinvexAt_cubic_not_quasiconvex :
    let g : ℝ → ℝ := fun x ↦ -x ^ 3 + x ^ 2
    (∀ η : ℝ → ℝ → ℝ, IsQuasiinvexAt Set.univ η g 0) ∧
      ¬ IsQuasiconvexAt Set.univ g 0 := by
  dsimp only
  let g : ℝ → ℝ := fun x ↦ -x ^ 3 + x ^ 2
  have hg_deriv : HasDerivAt g 0 0 := by
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hsum : HasDerivAt ((fun x : ℝ ↦ -x ^ 3) + fun x : ℝ ↦ x ^ 2) (-0 + 0) 0 :=
      h3.neg.add h2
    have hfun : ((fun x : ℝ ↦ -x ^ 3) + fun x : ℝ ↦ x ^ 2) = g := rfl
    rw [hfun, neg_zero, add_zero] at hsum
    exact hsum
  have hg_fderiv : fderiv ℝ g 0 = 0 := by
    rw [hg_deriv.hasFDerivAt.fderiv]
    ext
    simp
  refine ⟨fun η ↦ ⟨hg_deriv.differentiableAt, fun _ _ _ ↦ ?_⟩, fun hqc ↦ ?_⟩
  · rw [hg_fderiv]
    rfl
  · have hle : g 2 ≤ g 0 := by norm_num [g]
    have ht : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hval := hqc.apply (Set.mem_univ (2 : ℝ)) hle ht (Set.mem_univ _)
    norm_num [g] at hval

end Witnesses

end PaperLib.Optimization
