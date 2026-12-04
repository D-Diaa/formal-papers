/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Strong

/-!
# Chen Smoothing Calculus, Univariate Smoothers, and Vial `ρ`-Convexity

Reusable smoothing-approximation calculus in the sense of Chen (2012), standard univariate
Huber and quadratic-square-root smoothers for `(·)_+` and `|·|`, Vial `ρ`-convexity bridges to
`StrongConvexOn` and `IsWeaklyConvex`, composite weak convexity under `HasLipschitzGrad`,
sublevel strong-convexity gradient bounds, and separation/sharpness witnesses.

## Main declarations (`namespace NonsmoothOptimization`)

* **Chen smoothing functions & maps**: `IsSmoothingFunction`, `IsSmoothingMap`,
  `IsSmoothingMap.continuous`, `IsSmoothingFunction.continuous`,
  `IsSmoothingFunction.{const,neg,add,sub,smul,sum,comp,comp_real}`,
  `IsSmoothingMap.{const,neg,add,sub,smul,sum,prodMk,pi,comp}`.
* **Univariate smoothers**: `huberPosPart`, `huberPosPartDeriv`, `quadSqrtPosPart`,
  `huberAbs`, `huberAbsDeriv`, `quadSqrtAbs`, with convexity, `1`-Lipschitzness, exact derivative
  and gradient-Lipschitz bounds, uniform error bounds (`μ / 8`, `μ`, `μ / 4`, `2 * μ`),
  $C^1$ / $C^\omega$ regularity, Chen smoothing proofs, and inner-product affine composition
  gradient-Lipschitz theorems (`hasLipschitzGrad_one_sub_huberAbs_comp_inner`,
  `hasLipschitzGrad_huberAbs_comp_inner`, `hasLipschitzGrad_huberPosPart_comp_inner`).
* **Vial `ρ`-convexity, composite weak convexity & sublevel bounds**: `IsRhoConvexOn`,
  `IsRhoConvex`, `isRhoConvex_iff_exists_convexOn`, `isRhoConvex_iff_isWeaklyConvex`,
  `IsRhoConvex.{add,smul,mono}`, `isRhoConvex_norm_sub_sq`,
  `isWeaklyConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad`,
  `isRhoConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad`,
  `exists_pos_mu_grad_bounds_of_strongConvexOn_sublevel`.
* **Witnesses**: `not_differentiableAt_huberPosPartDeriv`, `not_differentiableAt_huberAbsDeriv`,
  `not_isSmoothingFunction_max_zero`, `not_isRhoConvex_dcTent`,
  `exists_nontrivial_isRhoConvex_comp_huberAbs`, `exists_nontrivial_sublevel_sc_grad_bounds`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Chen (2012) Smoothing Functions and Smoothing Maps -/

section ChenSmoothing

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `fS : E → ℝ → ℝ` is a Chen (2012) smoothing function for `f : E → ℝ` if `x ↦ fS x μ` is
`C^1` for every `μ > 0` and `fS p.1 p.2 → f ω` as `(p.1, p.2) → (ω, 0⁺)`. -/
def IsSmoothingFunction (fS : E → ℝ → ℝ) (f : E → ℝ) : Prop :=
  (∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ fS x μ)) ∧
    ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ fS p.1 p.2)
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (f ω))

/-- Defining condition for `IsSmoothingFunction`. -/
theorem isSmoothingFunction_def (fS : E → ℝ → ℝ) (f : E → ℝ) :
    IsSmoothingFunction fS f =
      ((∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ fS x μ)) ∧
        ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ fS p.1 p.2)
          (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (f ω))) := rfl

/-- Characterization of `IsSmoothingFunction`. -/
@[simp, grind =]
theorem isSmoothingFunction_iff {fS : E → ℝ → ℝ} {f : E → ℝ} :
    IsSmoothingFunction fS f ↔
      (∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ fS x μ)) ∧
        ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ fS p.1 p.2)
          (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (f ω)) := Iff.rfl

/-- `hS : E → ℝ → F` is a Chen (2012) smoothing map for `h : E → F` if `x ↦ hS x μ` is `C^1`
for every `μ > 0` and `hS p.1 p.2 → h ω` as `(p.1, p.2) → (ω, 0⁺)`. -/
def IsSmoothingMap (hS : E → ℝ → F) (h : E → F) : Prop :=
  (∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ hS x μ)) ∧
    ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ hS p.1 p.2)
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (h ω))

/-- Defining condition for `IsSmoothingMap`. -/
theorem isSmoothingMap_def (hS : E → ℝ → F) (h : E → F) :
    IsSmoothingMap hS h =
      ((∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ hS x μ)) ∧
        ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ hS p.1 p.2)
          (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (h ω))) := rfl

/-- Characterization of `IsSmoothingMap`. -/
@[simp, grind =]
theorem isSmoothingMap_iff {hS : E → ℝ → F} {h : E → F} :
    IsSmoothingMap hS h ↔
      (∀ μ : ℝ, 0 < μ → ContDiff ℝ 1 (fun x ↦ hS x μ)) ∧
        ∀ ω : E, Filter.Tendsto (fun p : E × ℝ ↦ hS p.1 p.2)
          (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (h ω)) := Iff.rfl

/-- For real-valued families, `IsSmoothingFunction` coincides with `IsSmoothingMap`. -/
theorem isSmoothingFunction_iff_isSmoothingMap {fS : E → ℝ → ℝ} {f : E → ℝ} :
    IsSmoothingFunction fS f ↔ IsSmoothingMap fS f := Iff.rfl

/-- View a real-valued `IsSmoothingFunction` as an `IsSmoothingMap` into `ℝ`. -/
theorem IsSmoothingFunction.isSmoothingMap {fS : E → ℝ → ℝ} {f : E → ℝ}
    (hf : IsSmoothingFunction fS f) : IsSmoothingMap fS f := hf

/-- Extract `C^1` regularity at `μ > 0` from `IsSmoothingMap`. -/
theorem IsSmoothingMap.contDiff {hS : E → ℝ → F} {h : E → F} (hh : IsSmoothingMap hS h)
    {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ 1 (fun x ↦ hS x μ) := hh.1 μ hμ

/-- Extract `C^1` regularity at `μ > 0` from `IsSmoothingFunction`. -/
theorem IsSmoothingFunction.contDiff {fS : E → ℝ → ℝ} {f : E → ℝ}
    (hf : IsSmoothingFunction fS f) {μ : ℝ} (hμ : 0 < μ) : ContDiff ℝ 1 (fun x ↦ fS x μ) :=
  hf.1 μ hμ

/-- Extract joint convergence from `IsSmoothingMap`. -/
theorem IsSmoothingMap.tendsto {hS : E → ℝ → F} {h : E → F} (hh : IsSmoothingMap hS h)
    (ω : E) :
    Filter.Tendsto (fun p : E × ℝ ↦ hS p.1 p.2)
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (h ω)) := hh.2 ω

/-- Extract joint convergence from `IsSmoothingFunction`. -/
theorem IsSmoothingFunction.tendsto {fS : E → ℝ → ℝ} {f : E → ℝ}
    (hf : IsSmoothingFunction fS f) (ω : E) :
    Filter.Tendsto (fun p : E × ℝ ↦ fS p.1 p.2)
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (f ω)) := hf.2 ω

/-- Any map admitting a Chen smoothing map is globally continuous. -/
theorem IsSmoothingMap.continuous {hS : E → ℝ → F} {h : E → F} (hh : IsSmoothingMap hS h) :
    Continuous h := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU, S, hSmem, hbd⟩ := Filter.mem_prod_iff.1 <|
    (Metric.tendsto_nhds.1 (hh.tendsto ω)) (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset hU fun x hx ↦ ?_
  obtain ⟨Wx, hWx, Sx, hSx, hbdx⟩ := Filter.mem_prod_iff.1 <|
    (Metric.tendsto_nhds.1 (hh.tendsto x)) (ε / 2) (half_pos hε)
  have hne : (S ∩ Sx).Nonempty :=
    Filter.nonempty_of_mem (Filter.inter_mem hSmem hSx)
  obtain ⟨μ, hμS, hμSx⟩ := hne
  have h1 : dist (hS x μ) (h ω) < ε / 2 := hbd (mk_mem_prod hx hμS)
  have h2 : dist (hS x μ) (h x) < ε / 2 := hbdx (mk_mem_prod (mem_of_mem_nhds hWx) hμSx)
  calc dist (h x) (h ω) ≤ dist (h x) (hS x μ) + dist (hS x μ) (h ω) := dist_triangle _ _ _
    _ = dist (hS x μ) (h x) + dist (hS x μ) (h ω) := by rw [dist_comm (h x)]
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- Any function admitting a Chen smoothing function is globally continuous. -/
theorem IsSmoothingFunction.continuous {fS : E → ℝ → ℝ} {f : E → ℝ}
    (hf : IsSmoothingFunction fS f) : Continuous f := hf.isSmoothingMap.continuous

/-- Constant maps admit constant smoothing maps. -/
theorem IsSmoothingMap.const (c : F) :
    IsSmoothingMap (fun (_ : E) (_ : ℝ) ↦ c) (fun (_ : E) ↦ c) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ ↦ tendsto_const_nhds⟩

/-- Constant functions admit constant smoothing functions. -/
theorem IsSmoothingFunction.const (c : ℝ) :
    IsSmoothingFunction (fun (_ : E) (_ : ℝ) ↦ c) (fun (_ : E) ↦ c) :=
  IsSmoothingMap.const c

/-- Negation preserves Chen smoothing maps. -/
theorem IsSmoothingMap.neg {hS : E → ℝ → F} {h : E → F} (hh : IsSmoothingMap hS h) :
    IsSmoothingMap (fun x μ ↦ -hS x μ) (fun x ↦ -h x) :=
  ⟨fun _ hμ ↦ (hh.contDiff hμ).neg, fun ω ↦ (hh.tendsto ω).neg⟩

/-- Negation preserves Chen smoothing functions. -/
theorem IsSmoothingFunction.neg {fS : E → ℝ → ℝ} {f : E → ℝ} (hf : IsSmoothingFunction fS f) :
    IsSmoothingFunction (fun x μ ↦ -fS x μ) (fun x ↦ -f x) := hf.isSmoothingMap.neg

/-- Addition preserves Chen smoothing maps. -/
theorem IsSmoothingMap.add {hS₁ hS₂ : E → ℝ → F} {h₁ h₂ : E → F}
    (hh₁ : IsSmoothingMap hS₁ h₁) (hh₂ : IsSmoothingMap hS₂ h₂) :
    IsSmoothingMap (fun x μ ↦ hS₁ x μ + hS₂ x μ) (fun x ↦ h₁ x + h₂ x) :=
  ⟨fun _ hμ ↦ (hh₁.contDiff hμ).add (hh₂.contDiff hμ),
    fun ω ↦ (hh₁.tendsto ω).add (hh₂.tendsto ω)⟩

/-- Addition preserves Chen smoothing functions. -/
theorem IsSmoothingFunction.add {fS₁ fS₂ : E → ℝ → ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : IsSmoothingFunction fS₁ f₁) (hf₂ : IsSmoothingFunction fS₂ f₂) :
    IsSmoothingFunction (fun x μ ↦ fS₁ x μ + fS₂ x μ) (fun x ↦ f₁ x + f₂ x) :=
  hf₁.isSmoothingMap.add hf₂.isSmoothingMap

/-- Subtraction preserves Chen smoothing maps. -/
theorem IsSmoothingMap.sub {hS₁ hS₂ : E → ℝ → F} {h₁ h₂ : E → F}
    (hh₁ : IsSmoothingMap hS₁ h₁) (hh₂ : IsSmoothingMap hS₂ h₂) :
    IsSmoothingMap (fun x μ ↦ hS₁ x μ - hS₂ x μ) (fun x ↦ h₁ x - h₂ x) :=
  ⟨fun _ hμ ↦ (hh₁.contDiff hμ).sub (hh₂.contDiff hμ),
    fun ω ↦ (hh₁.tendsto ω).sub (hh₂.tendsto ω)⟩

/-- Subtraction preserves Chen smoothing functions. -/
theorem IsSmoothingFunction.sub {fS₁ fS₂ : E → ℝ → ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : IsSmoothingFunction fS₁ f₁) (hf₂ : IsSmoothingFunction fS₂ f₂) :
    IsSmoothingFunction (fun x μ ↦ fS₁ x μ - fS₂ x μ) (fun x ↦ f₁ x - f₂ x) :=
  hf₁.isSmoothingMap.sub hf₂.isSmoothingMap

/-- Scalar multiplication by a real constant preserves Chen smoothing maps. -/
theorem IsSmoothingMap.smul (c : ℝ) {hS : E → ℝ → F} {h : E → F} (hh : IsSmoothingMap hS h) :
    IsSmoothingMap (fun x μ ↦ c • hS x μ) (fun x ↦ c • h x) :=
  ⟨fun _ hμ ↦ contDiff_const.smul (hh.contDiff hμ), fun ω ↦ (hh.tendsto ω).const_smul c⟩

/-- Scalar multiplication by a real constant preserves Chen smoothing functions. -/
theorem IsSmoothingFunction.smul (c : ℝ) {fS : E → ℝ → ℝ} {f : E → ℝ}
    (hf : IsSmoothingFunction fS f) :
    IsSmoothingFunction (fun x μ ↦ c * fS x μ) (fun x ↦ c * f x) :=
  hf.isSmoothingMap.smul c

/-- Finite sums preserve Chen smoothing maps. -/
theorem IsSmoothingMap.sum {ι : Type*} (s : Finset ι) {hS : ι → E → ℝ → F} {h : ι → E → F}
    (hh : ∀ i ∈ s, IsSmoothingMap (hS i) (h i)) :
    IsSmoothingMap (fun x μ ↦ ∑ i ∈ s, hS i x μ) (fun x ↦ ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsSmoothingMap.const (0 : F)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hh a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

/-- Finite sums preserve Chen smoothing functions. -/
theorem IsSmoothingFunction.sum {ι : Type*} (s : Finset ι) {fS : ι → E → ℝ → ℝ} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsSmoothingFunction (fS i) (f i)) :
    IsSmoothingFunction (fun x μ ↦ ∑ i ∈ s, fS i x μ) (fun x ↦ ∑ i ∈ s, f i x) :=
  IsSmoothingMap.sum s hf

/-- Pair product preserves Chen smoothing maps. -/
theorem IsSmoothingMap.prodMk {hS₁ : E → ℝ → F} {h₁ : E → F} {hS₂ : E → ℝ → G} {h₂ : E → G}
    (hh₁ : IsSmoothingMap hS₁ h₁) (hh₂ : IsSmoothingMap hS₂ h₂) :
    IsSmoothingMap (fun x μ ↦ (hS₁ x μ, hS₂ x μ)) (fun x ↦ (h₁ x, h₂ x)) :=
  ⟨fun _ hμ ↦ (hh₁.contDiff hμ).prodMk (hh₂.contDiff hμ),
    fun ω ↦ (hh₁.tendsto ω).prodMk_nhds (hh₂.tendsto ω)⟩

/-- Finite coordinatewise families of smoothing maps yield smoothing maps into pi spaces. -/
theorem IsSmoothingMap.pi {ι : Type*} [Fintype ι] {hS : ι → E → ℝ → ℝ} {h : ι → E → ℝ}
    (hh : ∀ i : ι, IsSmoothingFunction (hS i) (h i)) :
    IsSmoothingMap (fun x μ i ↦ hS i x μ) (fun x i ↦ h i x) :=
  ⟨fun _ hμ ↦ contDiff_pi.2 fun i ↦ (hh i).contDiff hμ,
    fun ω ↦ tendsto_pi_nhds.2 fun i ↦ (hh i).tendsto ω⟩

/-- **Chen (2012) composition theorem for smoothing maps**: composing a smoothing map `gS` for
`g : F → G` with a smoothing map `hS` for `h : E → F` yields a smoothing map for `g ∘ h`. -/
theorem IsSmoothingMap.comp {gS : F → ℝ → G} {g : F → G} {hS : E → ℝ → F} {h : E → F}
    (hg : IsSmoothingMap gS g) (hh : IsSmoothingMap hS h) :
    IsSmoothingMap (fun x μ ↦ gS (hS x μ) μ) (fun x ↦ g (h x)) := by
  refine ⟨fun μ hμ ↦ (hg.contDiff hμ).comp (hh.contDiff hμ), fun ω ↦ ?_⟩
  have hprod : Filter.Tendsto (fun p : E × ℝ ↦ (hS p.1 p.2, p.2))
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0))
      (nhds (h ω) ×ˢ nhdsWithin 0 (Set.Ioi 0)) :=
    (hh.tendsto ω).prodMk tendsto_snd
  exact (hg.tendsto (h ω)).comp hprod

/-- **Chen (2012) Theorem 1**: composing a smoothing function `gS` for `g : F → ℝ` with a
smoothing map `hS` for `h : E → F` produces a smoothing function for `x ↦ g (h x)`. -/
theorem IsSmoothingFunction.comp {gS : F → ℝ → ℝ} {g : F → ℝ} {hS : E → ℝ → F} {h : E → F}
    (hg : IsSmoothingFunction gS g) (hh : IsSmoothingMap hS h) :
    IsSmoothingFunction (fun x μ ↦ gS (hS x μ) μ) (fun x ↦ g (h x)) :=
  IsSmoothingMap.comp hg.isSmoothingMap hh

/-- Scalar specialization of Chen (2012) Theorem 1 for `F = ℝ`. -/
theorem IsSmoothingFunction.comp_real {gS : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {hS : E → ℝ → ℝ} {h : E → ℝ}
    (hg : IsSmoothingFunction gS g) (hh : IsSmoothingFunction hS h) :
    IsSmoothingFunction (fun x μ ↦ gS (hS x μ) μ) (fun x ↦ g (h x)) :=
  hg.comp hh.isSmoothingMap

end ChenSmoothing

/-! ### 2. Univariate Smoothers (`huberPosPart`, `quadSqrtPosPart`, `huberAbs`, `quadSqrtAbs`) -/

section UnivariateSmoothers

/-- Huber `C^{1,1}` smoothing function for `t ↦ max 0 t`. -/
def huberPosPart (t μ : ℝ) : ℝ :=
  if |t| ≥ μ / 2 then max 0 t else t ^ 2 / (2 * μ) + t / 2 + μ / 8

/-- Explicit derivative of `t ↦ huberPosPart t μ` for `μ > 0`. -/
def huberPosPartDeriv (t μ : ℝ) : ℝ :=
  max 0 (min 1 (t / μ + 1 / 2))

/-- Real-analytic (`C^ω`) quadratic-square-root smoothing function for `t ↦ max 0 t`. -/
def quadSqrtPosPart (t μ : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + 4 * μ ^ 2)) / 2

/-- Huber `C^{1,1}` smoothing function for `t ↦ |t|`. -/
def huberAbs (t μ : ℝ) : ℝ :=
  if |t| ≥ μ / 2 then |t| else t ^ 2 / μ + μ / 4

/-- Explicit derivative of `t ↦ huberAbs t μ` for `μ > 0`. -/
def huberAbsDeriv (t μ : ℝ) : ℝ :=
  max (-1) (min 1 (2 * t / μ))

/-- Real-analytic (`C^ω`) quadratic-square-root smoothing function for `t ↦ |t|`. -/
def quadSqrtAbs (t μ : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + 4 * μ ^ 2)

/-- Defining formula for `huberPosPart`. -/
theorem huberPosPart_def (t μ : ℝ) :
    huberPosPart t μ =
      if |t| ≥ μ / 2 then max 0 t else t ^ 2 / (2 * μ) + t / 2 + μ / 8 := rfl

/-- Defining formula for `huberPosPartDeriv`. -/
theorem huberPosPartDeriv_def (t μ : ℝ) :
    huberPosPartDeriv t μ = max 0 (min 1 (t / μ + 1 / 2)) := rfl

/-- Defining formula for `quadSqrtPosPart`. -/
theorem quadSqrtPosPart_def (t μ : ℝ) :
    quadSqrtPosPart t μ = (t + Real.sqrt (t ^ 2 + 4 * μ ^ 2)) / 2 := rfl

/-- Defining formula for `huberAbs`. -/
theorem huberAbs_def (t μ : ℝ) :
    huberAbs t μ = if |t| ≥ μ / 2 then |t| else t ^ 2 / μ + μ / 4 := rfl

/-- Defining formula for `huberAbsDeriv`. -/
theorem huberAbsDeriv_def (t μ : ℝ) :
    huberAbsDeriv t μ = max (-1) (min 1 (2 * t / μ)) := rfl

/-- Defining formula for `quadSqrtAbs`. -/
theorem quadSqrtAbs_def (t μ : ℝ) :
    quadSqrtAbs t μ = Real.sqrt (t ^ 2 + 4 * μ ^ 2) := rfl

/-- Outside the quadratic band `|t| < μ / 2`, `huberPosPart t μ` equals `max 0 t`. -/
@[simp, grind =]
theorem huberPosPart_of_ge {t μ : ℝ} (h : μ / 2 ≤ |t|) :
    huberPosPart t μ = max 0 t := by
  rw [huberPosPart_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

/-- Inside the quadratic band `|t| < μ / 2`, `huberPosPart t μ` equals the quadratic piece. -/
theorem huberPosPart_of_lt {t μ : ℝ} (h : |t| < μ / 2) :
    huberPosPart t μ = t ^ 2 / (2 * μ) + t / 2 + μ / 8 := by
  rw [huberPosPart_def, ite_eq_right_iff]
  exact fun hp ↦ absurd hp (not_le.2 h)

/-- Outside the quadratic band `|t| < μ / 2`, `huberAbs t μ` equals `|t|`. -/
@[simp, grind =]
theorem huberAbs_of_ge {t μ : ℝ} (h : μ / 2 ≤ |t|) :
    huberAbs t μ = |t| := by
  rw [huberAbs_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

/-- Inside the quadratic band `|t| < μ / 2`, `huberAbs t μ` equals `t ^ 2 / μ + μ / 4`. -/
theorem huberAbs_of_lt {t μ : ℝ} (h : |t| < μ / 2) :
    huberAbs t μ = t ^ 2 / μ + μ / 4 := by
  rw [huberAbs_def, ite_eq_right_iff]
  exact fun hp ↦ absurd hp (not_le.2 h)

/-- Evenness of `huberAbs` in `t`. -/
@[simp, grind =]
theorem huberAbs_neg (t μ : ℝ) : huberAbs (-t) μ = huberAbs t μ := by
  simp [huberAbs_def]

/-- Evenness of `quadSqrtAbs` in `t`. -/
@[simp, grind =]
theorem quadSqrtAbs_neg (t μ : ℝ) : quadSqrtAbs (-t) μ = quadSqrtAbs t μ := by
  simp [quadSqrtAbs_def]

/-- Value of `huberPosPart` at `t = 0` for `μ > 0`. -/
@[simp, grind =]
theorem huberPosPart_zero_left {μ : ℝ} (hμ : 0 < μ) : huberPosPart 0 μ = μ / 8 := by
  rw [huberPosPart_of_lt (by simpa using half_pos hμ)]
  ring

/-- Value of `huberAbs` at `t = 0` for `μ > 0`. -/
@[simp, grind =]
theorem huberAbs_zero_left {μ : ℝ} (hμ : 0 < μ) : huberAbs 0 μ = μ / 4 := by
  rw [huberAbs_of_lt (by simpa using half_pos hμ)]
  ring

/-- Value of `quadSqrtPosPart` at `t = 0` for `μ ≥ 0`. -/
@[simp, grind =]
theorem quadSqrtPosPart_zero_left {μ : ℝ} (hμ : 0 ≤ μ) : quadSqrtPosPart 0 μ = μ := by
  rw [quadSqrtPosPart_def, zero_pow two_ne_zero, zero_add, zero_add,
    show 4 * μ ^ 2 = (2 * μ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- Value of `quadSqrtAbs` at `t = 0` for `μ ≥ 0`. -/
@[simp, grind =]
theorem quadSqrtAbs_zero_left {μ : ℝ} (hμ : 0 ≤ μ) : quadSqrtAbs 0 μ = 2 * μ := by
  rw [quadSqrtAbs_def, zero_pow two_ne_zero, zero_add,
    show 4 * μ ^ 2 = (2 * μ) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- Symmetric decomposition `huberAbs t μ = huberPosPart t μ + huberPosPart (-t) μ`. -/
theorem huberAbs_eq_huberPosPart_add (t μ : ℝ) :
    huberAbs t μ = huberPosPart t μ + huberPosPart (-t) μ := by
  by_cases h : |t| ≥ μ / 2
  · have h' : |-t| ≥ μ / 2 := by simpa [abs_neg] using h
    rw [huberAbs_of_ge h, huberPosPart_of_ge h, huberPosPart_of_ge h']
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right ht, max_eq_left (neg_nonpos.2 ht), add_zero]
    · rw [abs_of_nonpos ht, max_eq_left ht, max_eq_right (neg_nonneg.2 ht), zero_add]
  · have hlt : |t| < μ / 2 := not_le.1 h
    have hlt' : |-t| < μ / 2 := by simpa [abs_neg] using hlt
    rw [huberAbs_of_lt hlt, huberPosPart_of_lt hlt, huberPosPart_of_lt hlt']
    ring

/-- Symmetric decomposition `quadSqrtAbs t μ = quadSqrtPosPart t μ + quadSqrtPosPart (-t) μ`. -/
theorem quadSqrtAbs_eq_quadSqrtPosPart_add (t μ : ℝ) :
    quadSqrtAbs t μ = quadSqrtPosPart t μ + quadSqrtPosPart (-t) μ := by
  rw [quadSqrtAbs_def, quadSqrtPosPart_def, quadSqrtPosPart_def, neg_sq]
  ring

/-- Derivative decomposition `huberAbsDeriv t μ = huberPosPartDeriv t μ - huberPosPartDeriv (-t) μ`.
-/
theorem huberAbsDeriv_eq_huberPosPartDeriv_sub (t μ : ℝ) :
    huberAbsDeriv t μ = huberPosPartDeriv t μ - huberPosPartDeriv (-t) μ := by
  rw [huberAbsDeriv_def, huberPosPartDeriv_def, huberPosPartDeriv_def]
  set u := t / μ
  rw [show -t / μ = -u by ring, show 2 * t / μ = 2 * u by ring]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma hasDerivAt_of_eq_or_eq {f f₁ f₂ : ℝ → ℝ} {d x : ℝ}
    (hf₁ : HasDerivAt f₁ d x) (hf₂ : HasDerivAt f₂ d x)
    (hx₁ : f x = f₁ x) (hx₂ : f x = f₂ x)
    (hev : ∀ᶠ y in 𝓝 x, f y = f₁ y ∨ f y = f₂ y) :
    HasDerivAt f d x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hf₁.tendsto_slope) ε hε
  have h2 := (Metric.tendsto_nhds.1 hf₂.tendsto_slope) ε hε
  have hev' : ∀ᶠ y in 𝓝[≠] x, f y = f₁ y ∨ f y = f₂ y := nhdsWithin_le_nhds hev
  filter_upwards [h1, h2, hev'] with y hy1 hy2 hy_eq
  rcases hy_eq with hfy | hfy
  · rwa [show slope f x y = slope f₁ x y by simp [slope, hfy, hx₁]]
  · rwa [show slope f x y = slope f₂ x y by simp [slope, hfy, hx₂]]

private lemma not_differentiableAt_of_slope_ne {f : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hgt : Tendsto (slope f x) (𝓝[>] x) (𝓝 d₁))
    (hlt : Tendsto (slope f x) (𝓝[<] x) (𝓝 d₂))
    (hne : d₁ ≠ d₂) : ¬ DifferentiableAt ℝ f x := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope
  have h1 : deriv f x = d₁ :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy)) hgt
  have h2 : deriv f x = d₂ :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ hy ↦ ne_of_lt hy)) hlt
  exact hne (h1.symm.trans h2)

private lemma hasDerivAt_huberQuad (t μ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * μ) + s / 2 + μ / 8) (t / μ + 1 / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * μ)) (t / μ) t := by
    convert ((hasDerivAt_pow 2 t).div_const (2 * μ)) using 1
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · field_simp; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  exact (h1.add h2).add_const (μ / 8)

private lemma huberPosPart_eq_self_of_ge {t μ : ℝ} (hμ : 0 < μ) (ht : μ / 2 ≤ t) :
    huberPosPart t μ = t := by
  have hnonneg : 0 ≤ t := (half_pos hμ).le.trans ht
  rw [huberPosPart_of_ge (by rwa [abs_of_nonneg hnonneg]), max_eq_right hnonneg]

private lemma huberPosPart_eq_zero_of_le {t μ : ℝ} (hμ : 0 < μ) (ht : t ≤ -(μ / 2)) :
    huberPosPart t μ = 0 := by
  have hnonpos : t ≤ 0 := ht.trans (neg_nonpos.2 (half_pos hμ).le)
  rw [huberPosPart_of_ge (by rw [abs_of_nonpos hnonpos]; linarith), max_eq_left hnonpos]

private lemma huberPosPartDeriv_of_ge {t μ : ℝ} (hμ : 0 < μ) (ht : μ / 2 ≤ t) :
    huberPosPartDeriv t μ = 1 := by
  rw [huberPosPartDeriv_def, min_eq_left (by
    have := div_le_div_of_nonneg_right ht hμ.le
    linarith [show μ / 2 / μ = 1 / 2 by field_simp]), max_eq_right (by norm_num)]

private lemma huberPosPartDeriv_of_le {t μ : ℝ} (hμ : 0 < μ) (ht : t ≤ -(μ / 2)) :
    huberPosPartDeriv t μ = 0 := by
  have hle : t / μ + 1 / 2 ≤ 0 := by
    have := div_le_div_of_nonneg_right ht hμ.le
    linarith [show -(μ / 2) / μ = -(1 / 2) by field_simp]
  rw [huberPosPartDeriv_def, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma huberPosPartDeriv_of_mem {t μ : ℝ} (hμ : 0 < μ)
    (ht₁ : -(μ / 2) ≤ t) (ht₂ : t ≤ μ / 2) :
    huberPosPartDeriv t μ = t / μ + 1 / 2 := by
  have h0 : 0 ≤ t / μ + 1 / 2 := by
    have := div_le_div_of_nonneg_right ht₁ hμ.le
    linarith [show -(μ / 2) / μ = -(1 / 2) by field_simp]
  have h1 : t / μ + 1 / 2 ≤ 1 := by
    have := div_le_div_of_nonneg_right ht₂ hμ.le
    linarith [show μ / 2 / μ = 1 / 2 by field_simp]
  rw [huberPosPartDeriv_def, min_eq_right h1, max_eq_right h0]

/-- Exact derivative of `t ↦ huberPosPart t μ` at every `t : ℝ` for `μ > 0`. -/
theorem hasDerivAt_huberPosPart {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun s ↦ huberPosPart s μ) (huberPosPartDeriv t μ) t := by
  rcases lt_trichotomy t (μ / 2) with hlt | rfl | hgt
  · rcases lt_trichotomy t (-(μ / 2)) with hlt2 | rfl | hgt2
    · rw [huberPosPartDeriv_of_le hμ hlt2.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt2] with s hs
      exact huberPosPart_eq_zero_of_le hμ hs.le
    · rw [huberPosPartDeriv_of_le hμ le_rfl]
      have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * μ) + s / 2 + μ / 8) 0 (-(μ / 2)) := by
        convert hasDerivAt_huberQuad (-(μ / 2)) μ using 1
        field_simp; ring
      refine hasDerivAt_of_eq_or_eq (hasDerivAt_const _ (0 : ℝ)) hq
        (huberPosPart_eq_zero_of_le hμ le_rfl)
        (by rw [huberPosPart_eq_zero_of_le hμ le_rfl]; field_simp; ring) ?_
      filter_upwards [Iio_mem_nhds (by linarith : -(μ / 2) < μ / 2)] with s hs
      rcases le_or_gt s (-(μ / 2)) with hs_le | hs_gt
      · exact Or.inl (huberPosPart_eq_zero_of_le hμ hs_le)
      · exact Or.inr (huberPosPart_of_lt (abs_lt.2 ⟨hs_gt, hs⟩))
    · rw [huberPosPartDeriv_of_mem hμ hgt2.le hlt.le]
      refine (hasDerivAt_huberQuad t μ).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hlt] with s hs
      exact huberPosPart_of_lt (abs_lt.2 hs)
  · rw [huberPosPartDeriv_of_ge hμ le_rfl]
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * μ) + s / 2 + μ / 8) 1 (μ / 2) := by
      convert hasDerivAt_huberQuad (μ / 2) μ using 1
      field_simp; ring
    refine hasDerivAt_of_eq_or_eq (hasDerivAt_id (μ / 2)) hq
      (huberPosPart_eq_self_of_ge hμ le_rfl)
      (by rw [huberPosPart_eq_self_of_ge hμ le_rfl]; field_simp; ring) ?_
    filter_upwards [Ioi_mem_nhds (by linarith : -(μ / 2) < μ / 2)] with s hs
    rcases le_or_gt (μ / 2) s with hs_ge | hs_lt
    · exact Or.inl (huberPosPart_eq_self_of_ge hμ hs_ge)
    · exact Or.inr (huberPosPart_of_lt (abs_lt.2 ⟨hs, hs_lt⟩))
  · rw [huberPosPartDeriv_of_ge hμ hgt.le]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact huberPosPart_eq_self_of_ge hμ hs.le

/-- Nonnegativity of `huberPosPartDeriv t μ`. -/
theorem huberPosPartDeriv_nonneg (t μ : ℝ) : 0 ≤ huberPosPartDeriv t μ :=
  le_max_left _ _

/-- Upper bound `huberPosPartDeriv t μ ≤ 1`. -/
theorem huberPosPartDeriv_le_one (t μ : ℝ) : huberPosPartDeriv t μ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Monotonicity of `t ↦ huberPosPartDeriv t μ` for `μ > 0`. -/
theorem monotone_huberPosPartDeriv {μ : ℝ} (hμ : 0 < μ) :
    Monotone (fun t ↦ huberPosPartDeriv t μ) := fun _ _ hst ↦
  max_le_max_left 0 (min_le_min_left 1 (add_le_add_left (div_le_div_of_nonneg_right hst hμ.le) _))

private lemma abs_clamp_sub_clamp_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]

/-- `(1 / μ)`-Lipschitz continuity of `t ↦ huberPosPartDeriv t μ` for `μ > 0`. -/
theorem lipschitz_huberPosPartDeriv {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |huberPosPartDeriv t μ - huberPosPartDeriv s μ| ≤ (1 / μ) * |t - s| := by
  calc |huberPosPartDeriv t μ - huberPosPartDeriv s μ|
      ≤ |(t / μ + 1 / 2) - (s / μ + 1 / 2)| := abs_clamp_sub_clamp_le 0 1 _ _
    _ = (1 / μ) * |t - s| := by
      rw [show (t / μ + 1 / 2) - (s / μ + 1 / 2) = (1 / μ) * (t - s) by ring, abs_mul,
        abs_of_pos (one_div_pos.2 hμ)]

/-- Global convexity of `t ↦ huberPosPart t μ` for `μ > 0`. -/
theorem convexOn_huberPosPart {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (fun t ↦ huberPosPart t μ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_huberPosPart hμ t).differentiableAt) fun x y hxy ↦ ?_
  rw [(hasDerivAt_huberPosPart hμ x).deriv, (hasDerivAt_huberPosPart hμ y).deriv]
  exact monotone_huberPosPartDeriv hμ hxy

/-- Global `1`-Lipschitz continuity of `t ↦ huberPosPart t μ` for `μ > 0`. -/
theorem lipschitz_huberPosPart {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |huberPosPart t μ - huberPosPart s μ| ≤ |t - s| := by
  have hlip : LipschitzWith 1 (fun r ↦ huberPosPart r μ) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r ↦ (hasDerivAt_huberPosPart hμ r).differentiableAt) fun r ↦ ?_
    rw [(hasDerivAt_huberPosPart hμ r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, abs_of_nonneg (huberPosPartDeriv_nonneg r μ)]
    exact huberPosPartDeriv_le_one r μ
  simpa [Real.dist_eq] using hlip.dist_le_mul t s

/-- `max 0 t ≤ huberPosPart t μ` for `μ > 0`. -/
theorem max_le_huberPosPart {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    max 0 t ≤ huberPosPart t μ := by
  by_cases h : |t| ≥ μ / 2
  · rw [huberPosPart_of_ge h]
  · rw [huberPosPart_of_lt (not_le.1 h)]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht]
      have hsq : 0 ≤ (t - μ / 2) ^ 2 / (2 * μ) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : t ^ 2 / (2 * μ) + t / 2 + μ / 8 - t = (t - μ / 2) ^ 2 / (2 * μ) := by
        field_simp; ring
      linarith
    · rw [max_eq_left ht]
      have hid : t ^ 2 / (2 * μ) + t / 2 + μ / 8 = (t + μ / 2) ^ 2 / (2 * μ) := by
        field_simp; ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (by positivity)

/-- Uniform approximation bound `|huberPosPart t μ - max 0 t| ≤ μ / 8` for `μ > 0`. -/
theorem abs_huberPosPart_sub_max_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    |huberPosPart t μ - max 0 t| ≤ μ / 8 := by
  rw [abs_of_nonneg (sub_nonneg.2 (max_le_huberPosPart hμ t))]
  by_cases h : |t| ≥ μ / 2
  · rw [huberPosPart_of_ge h, sub_self]
    positivity
  · have hlt : |t| < μ / 2 := not_le.1 h
    have hbd := abs_lt.1 hlt
    rw [huberPosPart_of_lt hlt]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht,
        show t ^ 2 / (2 * μ) + t / 2 + μ / 8 - t =
          (t - μ / 2) ^ 2 / (2 * μ) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (t - μ / 2) ^ 2 ≤ (μ / 2) ^ 2 := by nlinarith
      nlinarith
    · rw [max_eq_left ht, sub_zero,
        show t ^ 2 / (2 * μ) + t / 2 + μ / 8 =
          (t + μ / 2) ^ 2 / (2 * μ) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (t + μ / 2) ^ 2 ≤ (μ / 2) ^ 2 := by nlinarith
      nlinarith

private lemma tendsto_of_uniform_err {fS : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (herr : ∀ μ t : ℝ, 0 < μ → |fS t μ - f t| ≤ c * μ) (ω : ℝ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ fS p.1 p.2)
      (nhds ω ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (f ω)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf_at : Filter.Tendsto f (nhds ω) (nhds (f ω)) := hf.continuousAt
  have h1 : ∀ᶠ x in nhds ω, dist (f x) (f ω) < ε / 2 :=
    (Metric.tendsto_nhds.1 hf_at) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < μ ∧ (|c| + 1) * μ < ε / 2 := by
    have hlt : Filter.Tendsto (fun μ : ℝ ↦ (|c| + 1) * μ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((tendsto_id : Filter.Tendsto (fun μ : ℝ ↦ μ) (nhds 0) (nhds 0)).const_mul
        (|c| + 1)).mono_left nhdsWithin_le_nhds
    exact Filter.eventually_and.2 ⟨self_mem_nhdsWithin,
      (Metric.tendsto_nhds.1 hlt) (ε / 2) (half_pos hε) |>.mono fun μ hμ ↦ by
        rw [Real.dist_eq, sub_zero] at hμ
        exact (le_abs_self _).trans_lt hμ⟩
  filter_upwards [Filter.prod_mem_prod h1 h2] with p ⟨hx, hμpos, hμbd⟩
  have hcle : c * p.2 ≤ (|c| + 1) * p.2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hμpos.le
  calc dist (fS p.1 p.2) (f ω)
      ≤ dist (fS p.1 p.2) (f p.1) + dist (f p.1) (f ω) := dist_triangle _ _ _
    _ < c * p.2 + ε / 2 :=
        add_lt_add_of_le_of_lt (by rw [Real.dist_eq]; exact herr p.2 p.1 hμpos) hx
    _ ≤ (|c| + 1) * p.2 + ε / 2 := by linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- `huberPosPart` is a Chen smoothing function for `t ↦ max 0 t`. -/
theorem isSmoothingFunction_huberPosPart :
    IsSmoothingFunction huberPosPart (fun t ↦ max 0 t) := by
  refine ⟨fun μ hμ ↦ contDiff_one_iff_deriv.2 ⟨fun t ↦
      (hasDerivAt_huberPosPart hμ t).differentiableAt, ?_⟩, ?_⟩
  · have heq : deriv (fun t ↦ huberPosPart t μ) = fun t ↦ huberPosPartDeriv t μ :=
      funext fun t ↦ (hasDerivAt_huberPosPart hμ t).deriv
    rw [heq]
    unfold huberPosPartDeriv
    fun_prop
  · refine tendsto_of_uniform_err (c := 1 / 8) (continuous_const.max continuous_id)
      (fun _ t hμ ↦ (abs_huberPosPart_sub_max_le hμ t).trans_eq (by ring))

/-- `t ↦ huberPosPartDeriv t μ` fails to be differentiable at `t = μ / 2` for `μ > 0`,
demonstrating that Huber smoothing is `C^{1,1}` without being `C^2`. -/
theorem not_differentiableAt_huberPosPartDeriv {μ : ℝ} (hμ : 0 < μ) :
    ¬ DifferentiableAt ℝ (fun t ↦ huberPosPartDeriv t μ) (μ / 2) := by
  refine not_differentiableAt_of_slope_ne (d₁ := 0) (d₂ := 1 / μ) ?_ ?_
    (one_div_ne_zero hμ.ne').symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : μ / 2 < t := ht
    rw [slope_def_field, huberPosPartDeriv_of_ge hμ ht'.le,
      huberPosPartDeriv_of_ge hμ le_rfl, sub_self, zero_div]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -(μ / 2) < μ / 2)] with t ⟨ht1, ht2⟩
    rw [slope_def_field, huberPosPartDeriv_of_mem hμ ht1.le ht2.le,
      huberPosPartDeriv_of_ge hμ le_rfl]
    have hne : t - μ / 2 ≠ 0 := sub_ne_zero.2 ht2.ne
    have hnum : t / μ + 1 / 2 - 1 = (1 / μ) * (t - μ / 2) := by field_simp; ring
    rw [hnum, mul_div_cancel_right₀ _ hne]

private lemma sq_add_four_sq_pos (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < t ^ 2 + 4 * μ ^ 2 := by positivity

/-- `t ↦ quadSqrtAbs t μ` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) for `μ > 0`. -/
theorem contDiff_top_quadSqrtAbs {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ⊤ (fun t ↦ quadSqrtAbs t μ) := by
  unfold quadSqrtAbs
  refine ((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦ ?_
  exact (sq_add_four_sq_pos t hμ).ne'

/-- `t ↦ quadSqrtPosPart t μ` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) for `μ > 0`. -/
theorem contDiff_top_quadSqrtPosPart {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ⊤ (fun t ↦ quadSqrtPosPart t μ) := by
  have h1 : ContDiff ℝ ⊤ (fun t ↦ (t + quadSqrtAbs t μ) / 2) :=
    (contDiff_id.add (contDiff_top_quadSqrtAbs hμ)).div_const 2
  simpa [quadSqrtPosPart_def, quadSqrtAbs_def] using h1

/-- Exact derivative of `t ↦ quadSqrtAbs t μ` for `μ > 0`. -/
theorem hasDerivAt_quadSqrtAbs {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun s ↦ quadSqrtAbs s μ) (t / quadSqrtAbs t μ) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 4 * μ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (4 * μ ^ 2)
  simp only [quadSqrtAbs_def]
  convert hpoly.sqrt (sq_add_four_sq_pos t hμ).ne' using 1
  have hpos : 0 < Real.sqrt (t ^ 2 + 4 * μ ^ 2) := Real.sqrt_pos.2 (sq_add_four_sq_pos t hμ)
  field_simp

/-- Exact derivative of `t ↦ quadSqrtPosPart t μ` for `μ > 0`. -/
theorem hasDerivAt_quadSqrtPosPart {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun s ↦ quadSqrtPosPart s μ) ((1 + t / quadSqrtAbs t μ) / 2) t := by
  have hsum := ((hasDerivAt_id t).add (hasDerivAt_quadSqrtAbs hμ t)).div_const 2
  simpa [quadSqrtPosPart_def, quadSqrtAbs_def] using hsum

/-- Global convexity of `t ↦ quadSqrtAbs t μ` for all `μ : ℝ`. -/
theorem convexOn_quadSqrtAbs (μ : ℝ) :
    ConvexOn ℝ Set.univ (fun t ↦ quadSqrtAbs t μ) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadSqrtAbs_def]
  set r₁ := Real.sqrt (t₁ ^ 2 + 4 * μ ^ 2)
  set r₂ := Real.sqrt (t₂ ^ 2 + 4 * μ ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hcs_sq : (t₁ * t₂ + 4 * μ ^ 2) ^ 2 ≤ (t₁ ^ 2 + 4 * μ ^ 2) * (t₂ ^ 2 + 4 * μ ^ 2) := by
    nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg μ]
  have hcs : t₁ * t₂ + 4 * μ ^ 2 ≤ r₁ * r₂ := by
    have hsq := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_mul (by positivity)] at hsq
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact hsq)
  have htarget_sq : (a * t₁ + b * t₂) ^ 2 + 4 * μ ^ 2 ≤ (a * r₁ + b * r₂) ^ 2 := by
    have hr₁sq : r₁ ^ 2 = t₁ ^ 2 + 4 * μ ^ 2 := Real.sq_sqrt (by positivity)
    have hr₂sq : r₂ ^ 2 = t₂ ^ 2 + 4 * μ ^ 2 := Real.sq_sqrt (by positivity)
    have hab_cs : a * b * (t₁ * t₂ + 4 * μ ^ 2) ≤ a * b * (r₁ * r₂) :=
      mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb)
    calc (a * t₁ + b * t₂) ^ 2 + 4 * μ ^ 2
        = (a * t₁ + b * t₂) ^ 2 + (a + b) ^ 2 * (4 * μ ^ 2) := by rw [hab, one_pow, one_mul]
      _ = a ^ 2 * (t₁ ^ 2 + 4 * μ ^ 2) + b ^ 2 * (t₂ ^ 2 + 4 * μ ^ 2) +
          2 * (a * b * (t₁ * t₂ + 4 * μ ^ 2)) := by ring
      _ = a ^ 2 * r₁ ^ 2 + b ^ 2 * r₂ ^ 2 + 2 * (a * b * (t₁ * t₂ + 4 * μ ^ 2)) := by
          rw [hr₁sq, hr₂sq]
      _ ≤ a ^ 2 * r₁ ^ 2 + b ^ 2 * r₂ ^ 2 + 2 * (a * b * (r₁ * r₂)) := by linarith
      _ = (a * r₁ + b * r₂) ^ 2 := by ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, htarget_sq⟩

/-- Global convexity of `t ↦ quadSqrtPosPart t μ` for all `μ : ℝ`. -/
theorem convexOn_quadSqrtPosPart (μ : ℝ) :
    ConvexOn ℝ Set.univ (fun t ↦ quadSqrtPosPart t μ) := by
  have hlin : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t) := convexOn_id convex_univ
  have hsum := (hlin.add (convexOn_quadSqrtAbs μ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert hsum using 1
  ext t
  simp only [Pi.add_apply, smul_eq_mul, quadSqrtPosPart_def, quadSqrtAbs_def]
  ring

/-- Global `1`-Lipschitz continuity of `t ↦ quadSqrtAbs t μ` for `μ > 0`. -/
theorem lipschitz_quadSqrtAbs {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |quadSqrtAbs t μ - quadSqrtAbs s μ| ≤ |t - s| := by
  have hlip : LipschitzWith 1 (fun r ↦ quadSqrtAbs r μ) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r ↦ (hasDerivAt_quadSqrtAbs hμ r).differentiableAt) fun r ↦ ?_
    rw [(hasDerivAt_quadSqrtAbs hμ r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, quadSqrtAbs_def, abs_div,
      abs_of_pos (Real.sqrt_pos.2 (sq_add_four_sq_pos r hμ))]
    refine (div_le_one (Real.sqrt_pos.2 (sq_add_four_sq_pos r hμ))).2 ?_
    calc |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ Real.sqrt (r ^ 2 + 4 * μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])
  simpa [Real.dist_eq] using hlip.dist_le_mul t s

/-- Global `1`-Lipschitz continuity of `t ↦ quadSqrtPosPart t μ` for `μ > 0`. -/
theorem lipschitz_quadSqrtPosPart {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |quadSqrtPosPart t μ - quadSqrtPosPart s μ| ≤ |t - s| := by
  have hlip : LipschitzWith 1 (fun r ↦ quadSqrtPosPart r μ) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r ↦ (hasDerivAt_quadSqrtPosPart hμ r).differentiableAt) fun r ↦ ?_
    rw [(hasDerivAt_quadSqrtPosPart hμ r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, quadSqrtAbs_def]
    have hpos : 0 < Real.sqrt (r ^ 2 + 4 * μ ^ 2) :=
      Real.sqrt_pos.2 (sq_add_four_sq_pos r hμ)
    have hratio : |r / Real.sqrt (r ^ 2 + 4 * μ ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])
    rw [abs_le] at hratio ⊢
    constructor <;> linarith
  simpa [Real.dist_eq] using hlip.dist_le_mul t s

/-- Uniform error bound `|quadSqrtAbs t μ - |t|| ≤ 2 * μ` for `μ > 0`. -/
theorem abs_quadSqrtAbs_sub_abs_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    |quadSqrtAbs t μ - (|t|)| ≤ 2 * μ := by
  rw [quadSqrtAbs_def]
  have hlow : |t| ≤ Real.sqrt (t ^ 2 + 4 * μ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])
  have hupp : Real.sqrt (t ^ 2 + 4 * μ ^ 2) ≤ |t| + 2 * μ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs t, abs_nonneg t, hμ.le]
  rw [abs_of_nonneg (sub_nonneg.2 hlow)]
  linarith

/-- Uniform error bound `|quadSqrtPosPart t μ - max 0 t| ≤ μ` for `μ > 0`. -/
theorem abs_quadSqrtPosPart_sub_max_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    |quadSqrtPosPart t μ - max 0 t| ≤ μ := by
  have hmax : max 0 t = (t + |t|) / 2 := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht, abs_of_nonneg ht]; ring
    · rw [max_eq_left ht, abs_of_nonpos ht]; ring
  rw [quadSqrtPosPart_def, hmax, show (t + Real.sqrt (t ^ 2 + 4 * μ ^ 2)) / 2 - (t + |t|) / 2 =
    (quadSqrtAbs t μ - |t|) / 2 by simp [quadSqrtAbs_def]; ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_quadSqrtAbs_sub_abs_le hμ t]

/-- `quadSqrtPosPart` is a Chen smoothing function for `t ↦ max 0 t`. -/
theorem isSmoothingFunction_quadSqrtPosPart :
    IsSmoothingFunction quadSqrtPosPart (fun t ↦ max 0 t) :=
  ⟨fun _ hμ ↦ (contDiff_top_quadSqrtPosPart hμ).of_le le_top,
    tendsto_of_uniform_err (c := 1) (continuous_const.max continuous_id)
      (fun μ t hμ ↦ by simpa using abs_quadSqrtPosPart_sub_max_le hμ t)⟩

/-- `quadSqrtAbs` is a Chen smoothing function for `t ↦ |t|`. -/
theorem isSmoothingFunction_quadSqrtAbs :
    IsSmoothingFunction quadSqrtAbs abs :=
  ⟨fun _ hμ ↦ (contDiff_top_quadSqrtAbs hμ).of_le le_top,
    tendsto_of_uniform_err (c := 2) continuous_abs (fun _ t hμ ↦ abs_quadSqrtAbs_sub_abs_le hμ t)⟩

/-- Exact derivative of `t ↦ huberAbs t μ` for `μ > 0`. -/
theorem hasDerivAt_huberAbs {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (fun s ↦ huberAbs s μ) (huberAbsDeriv t μ) t := by
  have heq : (fun s ↦ huberAbs s μ) = fun s ↦ huberPosPart s μ + huberPosPart (-s) μ :=
    funext fun s ↦ huberAbs_eq_huberPosPart_add s μ
  have hneg : HasDerivAt (fun s ↦ huberPosPart (-s) μ) (-huberPosPartDeriv (-t) μ) t := by
    simpa [Function.comp_def] using (hasDerivAt_huberPosPart hμ (-t)).comp t (hasDerivAt_neg t)
  rw [heq, huberAbsDeriv_eq_huberPosPartDeriv_sub, sub_eq_add_neg]
  exact (hasDerivAt_huberPosPart hμ t).add hneg

/-- Magnitude bound `|huberAbsDeriv t μ| ≤ 1`. -/
theorem abs_huberAbsDeriv_le_one (t μ : ℝ) : |huberAbsDeriv t μ| ≤ 1 := by
  rw [huberAbsDeriv_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Monotonicity of `t ↦ huberAbsDeriv t μ` for `μ > 0`. -/
theorem monotone_huberAbsDeriv {μ : ℝ} (hμ : 0 < μ) :
    Monotone (fun t ↦ huberAbsDeriv t μ) := fun _ _ hst ↦
  max_le_max_left (-1) (min_le_min_left 1
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) hμ.le))

/-- `(2 / μ)`-Lipschitz continuity of `t ↦ huberAbsDeriv t μ` for `μ > 0`. -/
theorem lipschitz_huberAbsDeriv {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |huberAbsDeriv t μ - huberAbsDeriv s μ| ≤ (2 / μ) * |t - s| := by
  calc |huberAbsDeriv t μ - huberAbsDeriv s μ|
      ≤ |2 * t / μ - 2 * s / μ| := abs_clamp_sub_clamp_le (-1) 1 _ _
    _ = (2 / μ) * |t - s| := by
      rw [show 2 * t / μ - 2 * s / μ = (2 / μ) * (t - s) by ring, abs_mul,
        abs_of_pos (div_pos (by norm_num) hμ)]

/-- Global convexity of `t ↦ huberAbs t μ` for `μ > 0`. -/
theorem convexOn_huberAbs {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (fun t ↦ huberAbs t μ) := by
  have heq : (fun t ↦ huberAbs t μ) = (fun t ↦ huberPosPart t μ) + (fun t ↦ huberPosPart (-t) μ) :=
    funext fun t ↦ huberAbs_eq_huberPosPart_add t μ
  rw [heq]
  have hneg : ConvexOn ℝ Set.univ (fun t ↦ huberPosPart (-t) μ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
    exact (convexOn_huberPosPart hμ).2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  exact (convexOn_huberPosPart hμ).add hneg

/-- Global `1`-Lipschitz continuity of `t ↦ huberAbs t μ` for `μ > 0`. -/
theorem lipschitz_huberAbs {μ : ℝ} (hμ : 0 < μ) (t s : ℝ) :
    |huberAbs t μ - huberAbs s μ| ≤ |t - s| := by
  have hlip : LipschitzWith 1 (fun r ↦ huberAbs r μ) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun r ↦ (hasDerivAt_huberAbs hμ r).differentiableAt) fun r ↦ ?_
    rw [(hasDerivAt_huberAbs hμ r).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one]
    exact abs_huberAbsDeriv_le_one r μ
  simpa [Real.dist_eq] using hlip.dist_le_mul t s

/-- Uniform error bound `|huberAbs t μ - |t|| ≤ μ / 4` for `μ > 0`. -/
theorem abs_huberAbs_sub_abs_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    |huberAbs t μ - (|t|)| ≤ μ / 4 := by
  have habs : |t| = max 0 t + max 0 (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right ht, max_eq_left (neg_nonpos.2 ht), add_zero]
    · rw [abs_of_nonpos ht, max_eq_left ht, max_eq_right (neg_nonneg.2 ht), zero_add]
  rw [huberAbs_eq_huberPosPart_add, habs, show (huberPosPart t μ + huberPosPart (-t) μ) -
      (max 0 t + max 0 (-t)) = (huberPosPart t μ - max 0 t) +
      (huberPosPart (-t) μ - max 0 (-t)) by ring]
  calc |(huberPosPart t μ - max 0 t) + (huberPosPart (-t) μ - max 0 (-t))|
      ≤ |huberPosPart t μ - max 0 t| + |huberPosPart (-t) μ - max 0 (-t)| := abs_add_le _ _
    _ ≤ μ / 8 + μ / 8 := add_le_add (abs_huberPosPart_sub_max_le hμ t)
        (abs_huberPosPart_sub_max_le hμ (-t))
    _ = μ / 4 := by ring

/-- `huberAbs` is a Chen smoothing function for `t ↦ |t|`. -/
theorem isSmoothingFunction_huberAbs : IsSmoothingFunction huberAbs abs := by
  have h1 := isSmoothingFunction_huberPosPart
  have hneg : IsSmoothingFunction (fun (t _ : ℝ) ↦ -t) (fun t ↦ -t) :=
    ⟨fun _ _ ↦ contDiff_neg, fun ω ↦
      (continuous_neg.continuousAt.tendsto.comp
        (tendsto_fst : Filter.Tendsto (Prod.fst : ℝ × ℝ → ℝ)
          (nhds ω ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ω)))⟩
  have h2 : IsSmoothingFunction (fun t μ ↦ huberPosPart (-t) μ) (fun t ↦ max 0 (-t)) :=
    h1.comp_real hneg
  have heq : huberAbs = fun t μ ↦ huberPosPart t μ + huberPosPart (-t) μ :=
    funext₂ huberAbs_eq_huberPosPart_add
  have habs : (abs : ℝ → ℝ) = fun t ↦ max 0 t + max 0 (-t) := funext fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right ht, max_eq_left (neg_nonpos.2 ht), add_zero]
    · rw [abs_of_nonpos ht, max_eq_left ht, max_eq_right (neg_nonneg.2 ht), zero_add]
  rw [heq, habs]
  exact h1.add h2

/-- `t ↦ huberAbsDeriv t μ` fails to be differentiable at `t = μ / 2` for `μ > 0`. -/
theorem not_differentiableAt_huberAbsDeriv {μ : ℝ} (hμ : 0 < μ) :
    ¬ DifferentiableAt ℝ (fun t ↦ huberAbsDeriv t μ) (μ / 2) := by
  refine not_differentiableAt_of_slope_ne (d₁ := 0) (d₂ := 2 / μ) ?_ ?_
    (div_ne_zero (by norm_num) hμ.ne').symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : μ / 2 < t := ht
    have h1 : huberAbsDeriv t μ = 1 := by
      rw [huberAbsDeriv_def, min_eq_left (by
        have := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht'.le (by norm_num : (0 : ℝ) ≤ 2)) hμ.le
        linarith [show 2 * (μ / 2) / μ = 1 by field_simp]), max_eq_right (by norm_num)]
    have h0 : huberAbsDeriv (μ / 2) μ = 1 := by
      rw [huberAbsDeriv_def, show 2 * (μ / 2) / μ = 1 by field_simp, min_self,
        max_eq_right (by norm_num)]
    rw [slope_def_field, h1, h0, sub_self, zero_div]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -(μ / 2) < μ / 2)] with t ⟨ht1, ht2⟩
    have h_mid : huberAbsDeriv t μ = 2 * t / μ := by
      have hlo : -1 ≤ 2 * t / μ := by
        have := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht1.le (by norm_num : (0 : ℝ) ≤ 2)) hμ.le
        linarith [show 2 * -(μ / 2) / μ = -1 by field_simp]
      have hhi : 2 * t / μ ≤ 1 := by
        have := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht2.le (by norm_num : (0 : ℝ) ≤ 2)) hμ.le
        linarith [show 2 * (μ / 2) / μ = 1 by field_simp]
      rw [huberAbsDeriv_def, min_eq_right hhi, max_eq_right hlo]
    have h0 : huberAbsDeriv (μ / 2) μ = 1 := by
      rw [huberAbsDeriv_def, show 2 * (μ / 2) / μ = 1 by field_simp, min_self,
        max_eq_right (by norm_num)]
    rw [slope_def_field, h_mid, h0]
    have hne : t - μ / 2 ≠ 0 := sub_ne_zero.2 ht2.ne
    have hnum : 2 * t / μ - 1 = (2 / μ) * (t - μ / 2) := by field_simp
    rw [hnum, mul_div_cancel_right₀ _ hne]

section InnerAffineSmoothers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasLipschitzGrad_comp_inner_add {φ φ' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (u : E) (b₀ : ℝ) (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hlip : ∀ t s : ℝ, |φ' t - φ' s| ≤ K * |t - s|) :
    TauCeti.HasLipschitzGrad (K * ‖u‖ ^ 2)
      (fun w ↦ φ (⟪u, w⟫ + b₀)) (fun w ↦ (φ' (⟪u, w⟫ + b₀)) • u) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by positivity, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : E ↦ ⟪u, x⟫ + b₀) (innerSL ℝ u) w :=
      (innerSL ℝ u).hasFDerivAt.add_const b₀
    refine ((hφ (⟪u, w⟫ + b₀)).comp_hasFDerivAt w hlin).congr_fderiv ?_
    ext v
    simp
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 := hlip (⟪u, w₁⟫ + b₀) (⟪u, w₂⟫ + b₀)
    have h2 : |(⟪u, w₁⟫ + b₀) - (⟪u, w₂⟫ + b₀)| ≤ ‖u‖ * ‖w₁ - w₂‖ := by
      rw [show (⟪u, w₁⟫ + b₀) - (⟪u, w₂⟫ + b₀) = ⟪u, w₁ - w₂⟫ by rw [inner_sub_right]; ring]
      exact abs_real_inner_le_norm u (w₁ - w₂)
    calc |φ' (⟪u, w₁⟫ + b₀) - φ' (⟪u, w₂⟫ + b₀)| * ‖u‖
        ≤ (K * |(⟪u, w₁⟫ + b₀) - (⟪u, w₂⟫ + b₀)|) * ‖u‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
      _ ≤ (K * (‖u‖ * ‖w₁ - w₂‖)) * ‖u‖ := by gcongr
      _ = (K * ‖u‖ ^ 2) * ‖w₁ - w₂‖ := by ring

/-- Affine inner-product composition `w ↦ huberPosPart (⟪u, w⟫ + b₀) μ` has
`(‖u‖ ^ 2 / μ)`-Lipschitz gradient for `μ > 0`. -/
theorem hasLipschitzGrad_huberPosPart_comp_inner (u : E) (b₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (‖u‖ ^ 2 / μ)
      (fun w ↦ huberPosPart (⟪u, w⟫ + b₀) μ)
      (fun w ↦ (huberPosPartDeriv (⟪u, w⟫ + b₀) μ) • u) := by
  simpa only [one_div, inv_mul_eq_div] using hasLipschitzGrad_comp_inner_add (K := 1 / μ)
    (by positivity) u b₀ (hasDerivAt_huberPosPart hμ) (lipschitz_huberPosPartDeriv hμ)

/-- Affine inner-product composition `w ↦ huberAbs (⟪u, w⟫ + b₀) μ` has
`(2 * ‖u‖ ^ 2 / μ)`-Lipschitz gradient for `μ > 0`. -/
theorem hasLipschitzGrad_huberAbs_comp_inner (u : E) (b₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (2 * ‖u‖ ^ 2 / μ)
      (fun w ↦ huberAbs (⟪u, w⟫ + b₀) μ)
      (fun w ↦ (huberAbsDeriv (⟪u, w⟫ + b₀) μ) • u) := by
  simpa only [div_mul_eq_mul_div] using hasLipschitzGrad_comp_inner_add (K := 2 / μ)
    (by positivity) u b₀ (hasDerivAt_huberAbs hμ) (lipschitz_huberAbsDeriv hμ)

/-- Affine inner-product residual `w ↦ 1 - huberAbs (⟪u, w⟫ + b₀) μ` has
`(2 * ‖u‖ ^ 2 / μ)`-Lipschitz gradient `w ↦ (-huberAbsDeriv (⟪u, w⟫ + b₀) μ) • u`. -/
theorem hasLipschitzGrad_one_sub_huberAbs_comp_inner (u : E) (b₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (2 * ‖u‖ ^ 2 / μ)
      (fun w ↦ 1 - huberAbs (⟪u, w⟫ + b₀) μ)
      (fun w ↦ (-huberAbsDeriv (⟪u, w⟫ + b₀) μ) • u) := by
  have hbase := hasLipschitzGrad_huberAbs_comp_inner u b₀ hμ
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨hbase.nonneg, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · exact ((hasFDerivAt_const (1 : ℝ) w).sub (hbase.hasFDerivAt w)).congr_fderiv
      (by ext v; simp [neg_smul])
  · simpa only [neg_smul, neg_sub_neg, norm_sub_rev] using hbase.lipschitz w₁ w₂

end InnerAffineSmoothers

end UnivariateSmoothers

/-! ### 3. Vial `ρ`-Convexity, Composite Weak Convexity, and Sublevel Bounds -/

section VialRhoConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vial's `ρ`-convexity on `s`: `f` is `StrongConvexOn s (2 * ρ) f`, unifying strong convexity
(`ρ > 0`), ordinary convexity (`ρ = 0`), and weak convexity (`ρ < 0`). -/
def IsRhoConvexOn (ρ : ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  StrongConvexOn s (2 * ρ) f

/-- Defining condition for `IsRhoConvexOn`. -/
theorem isRhoConvexOn_def (ρ : ℝ) (s : Set E) (f : E → ℝ) :
    IsRhoConvexOn ρ s f = StrongConvexOn s (2 * ρ) f := rfl

/-- Characterization of `IsRhoConvexOn`. -/
@[simp, grind =]
theorem isRhoConvexOn_iff {ρ : ℝ} {s : Set E} {f : E → ℝ} :
    IsRhoConvexOn ρ s f ↔ StrongConvexOn s (2 * ρ) f := Iff.rfl

/-- Global Vial `ρ`-convexity: `IsRhoConvexOn ρ Set.univ f`. -/
def IsRhoConvex (ρ : ℝ) (f : E → ℝ) : Prop :=
  IsRhoConvexOn ρ Set.univ f

/-- Defining condition for `IsRhoConvex`. -/
theorem isRhoConvex_def (ρ : ℝ) (f : E → ℝ) :
    IsRhoConvex ρ f = IsRhoConvexOn ρ Set.univ f := rfl

/-- Characterization of `IsRhoConvex`. -/
@[simp, grind =]
theorem isRhoConvex_iff {ρ : ℝ} {f : E → ℝ} :
    IsRhoConvex ρ f ↔ StrongConvexOn Set.univ (2 * ρ) f := Iff.rfl

/-- Unfolding `IsRhoConvex` to `IsRhoConvexOn` on `Set.univ`. -/
theorem isRhoConvex_iff_isRhoConvexOn {ρ : ℝ} {f : E → ℝ} :
    IsRhoConvex ρ f ↔ IsRhoConvexOn ρ Set.univ f := Iff.rfl

/-- `IsRhoConvexOn ρ s f` holds iff `ω ↦ f ω - ρ * ‖ω‖ ^ 2` is convex on `s`. -/
theorem isRhoConvexOn_iff_convexOn {ρ : ℝ} {s : Set E} {f : E → ℝ} :
    IsRhoConvexOn ρ s f ↔ ConvexOn ℝ s (fun ω ↦ f ω - ρ * ‖ω‖ ^ 2) := by
  rw [isRhoConvexOn_iff, strongConvexOn_iff_convex]
  simp only [show (2 * ρ) / (2 : ℝ) = ρ by ring]

/-- `IsRhoConvex ρ f` holds iff `ω ↦ f ω - ρ * ‖ω‖ ^ 2` is globally convex. -/
theorem isRhoConvex_iff_convexOn {ρ : ℝ} {f : E → ℝ} :
    IsRhoConvex ρ f ↔ ConvexOn ℝ Set.univ (fun ω ↦ f ω - ρ * ‖ω‖ ^ 2) :=
  isRhoConvexOn_iff_convexOn

/-- Vial's quadratic-shift characterization: `IsRhoConvex ρ f` holds iff
`f ω = g ω + ρ * ‖ω‖ ^ 2` for some globally convex `g : E → ℝ`. -/
theorem isRhoConvex_iff_exists_convexOn {ρ : ℝ} {f : E → ℝ} :
    IsRhoConvex ρ f ↔
      ∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ ω : E, f ω = g ω + ρ * ‖ω‖ ^ 2 := by
  rw [isRhoConvex_iff_convexOn]
  refine ⟨fun h ↦ ⟨fun ω ↦ f ω - ρ * ‖ω‖ ^ 2, h, fun ω ↦ by ring⟩, ?_⟩
  rintro ⟨g, hg, hfg⟩
  convert hg using 1
  ext ω
  rw [hfg ω]
  ring

/-- Bridge between Vial `ρ`-convexity on `s` and `(-2 * ρ)`-weak convexity on `s`. -/
theorem isRhoConvexOn_iff_isWeaklyConvexOn {ρ : ℝ} {s : Set E} {f : E → ℝ} :
    IsRhoConvexOn ρ s f ↔ IsWeaklyConvexOn (-2 * ρ) s f := by
  rw [isRhoConvexOn_iff_convexOn, isWeaklyConvexOn_iff]
  convert Iff.rfl using 2
  ext x
  ring

/-- Global bridge: `IsRhoConvex ρ f ↔ IsWeaklyConvex (-2 * ρ) f`. -/
theorem isRhoConvex_iff_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} :
    IsRhoConvex ρ f ↔ IsWeaklyConvex (-2 * ρ) f :=
  isRhoConvexOn_iff_isWeaklyConvexOn

/-- Downward monotonicity of `IsRhoConvexOn` in `ρ`. -/
theorem IsRhoConvexOn.mono {ρ₁ ρ₂ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsRhoConvexOn ρ₂ s f) (hρ : ρ₁ ≤ ρ₂) : IsRhoConvexOn ρ₁ s f :=
  (isRhoConvexOn_iff.1 hf).mono (by linarith)

/-- Downward monotonicity of `IsRhoConvex` in `ρ`. -/
theorem IsRhoConvex.mono {ρ₁ ρ₂ : ℝ} {f : E → ℝ}
    (hf : IsRhoConvex ρ₂ f) (hρ : ρ₁ ≤ ρ₂) : IsRhoConvex ρ₁ f :=
  IsRhoConvexOn.mono hf hρ

/-- Subset restriction for `IsRhoConvexOn`. -/
theorem IsRhoConvexOn.mono_set {ρ : ℝ} {s t : Set E} {f : E → ℝ}
    (hf : IsRhoConvexOn ρ t f) (hst : s ⊆ t) (hs : Convex ℝ s) : IsRhoConvexOn ρ s f :=
  (isRhoConvexOn_iff_isWeaklyConvexOn.1 hf).mono_set hst hs |>
    isRhoConvexOn_iff_isWeaklyConvexOn.2

/-- Global Vial `ρ`-convexity implies Vial `ρ`-convexity on any convex subset. -/
theorem IsRhoConvex.isRhoConvexOn {ρ : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsRhoConvex ρ f) (hs : Convex ℝ s) : IsRhoConvexOn ρ s f :=
  hf.mono_set (subset_univ s) hs

/-- Addition adds Vial `ρ`-convexity moduli on `s`. -/
theorem IsRhoConvexOn.add {ρ₁ ρ₂ : ℝ} {s : Set E} {f g : E → ℝ}
    (hf : IsRhoConvexOn ρ₁ s f) (hg : IsRhoConvexOn ρ₂ s g) :
    IsRhoConvexOn (ρ₁ + ρ₂) s (f + g) := by
  rw [isRhoConvexOn_iff_convexOn] at hf hg ⊢
  convert hf.add hg using 1
  ext x
  simp only [Pi.add_apply]
  ring

/-- Global addition adds Vial `ρ`-convexity moduli. -/
theorem IsRhoConvex.add {ρ₁ ρ₂ : ℝ} {f g : E → ℝ}
    (hf : IsRhoConvex ρ₁ f) (hg : IsRhoConvex ρ₂ g) :
    IsRhoConvex (ρ₁ + ρ₂) (f + g) :=
  IsRhoConvexOn.add hf hg

/-- Nonnegative scalar multiplication scales Vial `ρ`-convexity on `s`. -/
theorem IsRhoConvexOn.smul {ρ c : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsRhoConvexOn ρ s f) (hc : 0 ≤ c) :
    IsRhoConvexOn (c * ρ) s (c • f) := by
  rw [isRhoConvexOn_iff_isWeaklyConvexOn] at hf ⊢
  simpa [show -(2 * (c * ρ)) = c * (-2 * ρ) by ring, neg_mul] using hf.smul hc

/-- Nonnegative scalar multiplication scales global Vial `ρ`-convexity. -/
theorem IsRhoConvex.smul {ρ c : ℝ} {f : E → ℝ}
    (hf : IsRhoConvex ρ f) (hc : 0 ≤ c) : IsRhoConvex (c * ρ) (c • f) :=
  IsRhoConvexOn.smul hf hc

/-- Shifted squared norm `x ↦ ρ * ‖x - x₀‖ ^ 2` is Vial `ρ`-convex for every `ρ : ℝ`. -/
theorem isRhoConvex_norm_sub_sq (ρ : ℝ) (x₀ : E) :
    IsRhoConvex ρ (fun x ↦ ρ * ‖x - x₀‖ ^ 2) := by
  rw [isRhoConvex_iff_convexOn]
  have hlin : (fun x : E ↦ ρ * ‖x - x₀‖ ^ 2 - ρ * ‖x‖ ^ 2) =
      fun x ↦ ⟪(-2 * ρ) • x₀, x⟫ + ρ * ‖x₀‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x x₀]
    ring
  rw [hlin]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  linarith [show ρ * ‖x₀‖ ^ 2 = a * (ρ * ‖x₀‖ ^ 2) + b * (ρ * ‖x₀‖ ^ 2) by
    rw [← add_mul, hab, one_mul]]

/-- Sharp composite weak convexity: if `c : E → ℝ` has `L_c`-Lipschitz Fréchet gradient `gc`
and `h : ℝ → ℝ` is convex and `L_h`-Lipschitz, then `x ↦ h (c x)` is `(L_h * L_c)`-weakly
convex on `E`. -/
theorem isWeaklyConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad
    {c : E → ℝ} {gc : E → E} {h : ℝ → ℝ} {L_c L_h : ℝ}
    (hc : TauCeti.HasLipschitzGrad L_c c gc)
    (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_lip : ∀ s t : ℝ, |h s - h t| ≤ L_h * |s - t|) :
    IsWeaklyConvex (L_h * L_c) (fun x ↦ h (c x)) := by
  rw [isWeaklyConvex_iff_secant]
  intro x y a b ha hb hab
  set z := a • x + b • y
  have hconv : h (a * c x + b * c y) ≤ a * h (c x) + b * h (c y) := by
    simpa [smul_eq_mul] using hh_conv.2 (mem_univ (c x)) (mem_univ (c y)) ha hb hab
  have hquad_x := hc.abs_sub_sub_inner_le z x
  have hquad_y := hc.abs_sub_sub_inner_le z y
  have hx_z : x - z = b • (x - y) := by
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hy_z : y - z = (-a) • (x - y) := by
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hlin_zero : a * ⟪gc z, x - z⟫ + b * ⟪gc z, y - z⟫ = 0 := by
    rw [hx_z, hy_z, real_inner_smul_right, real_inner_smul_right]
    ring
  have hnorm_sum : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hx_z, hy_z, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ha, mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2)
        = a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
  have herr_c : |a * c x + b * c y - c z| ≤ (L_c / 2) * a * b * ‖x - y‖ ^ 2 := by
    have hexpr : a * c x + b * c y - c z =
        a * (c x - c z - ⟪gc z, x - z⟫) + b * (c y - c z - ⟪gc z, y - z⟫) := by
      have hc_id : c z = a * c z + b * c z := by rw [← add_mul, hab, one_mul]
      linarith [hlin_zero]
    rw [hexpr]
    calc |a * (c x - c z - ⟪gc z, x - z⟫) + b * (c y - c z - ⟪gc z, y - z⟫)|
        ≤ |a * (c x - c z - ⟪gc z, x - z⟫)| + |b * (c y - c z - ⟪gc z, y - z⟫)| :=
          abs_add_le _ _
      _ = a * |c x - c z - ⟪gc z, x - z⟫| + b * |c y - c z - ⟪gc z, y - z⟫| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (L_c / 2 * ‖x - z‖ ^ 2) + b * (L_c / 2 * ‖y - z‖ ^ 2) := by gcongr
      _ = (L_c / 2) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by ring
      _ = (L_c / 2) * a * b * ‖x - y‖ ^ 2 := by rw [hnorm_sum]; ring
  have hLh : 0 ≤ L_h := by
    have h10 := hh_lip 1 0
    simp only [sub_zero, abs_one, mul_one] at h10
    exact (abs_nonneg _).trans h10
  have hstep := (le_abs_self (h (c z) - h (a * c x + b * c y))).trans (hh_lip _ _)
  rw [abs_sub_comm] at hstep
  have hmul := mul_le_mul_of_nonneg_left herr_c hLh
  linarith [show L_h * ((L_c / 2) * a * b * ‖x - y‖ ^ 2) =
    (L_h * L_c / 2) * a * b * ‖x - y‖ ^ 2 by ring]

/-- **Composite weak convexity in Vial `ρ`-convexity form**: under `HasLipschitzGrad L_c c gc`
(`0 < L_c`), global convexity of `h`, and `L_h`-Lipschitz continuity of `h` (`0 < L_h`),
`x ↦ h (c x)` is Vial `(-L_h * L_c)`-convex (since `-L_h * L_c ≤ -(L_h * L_c) / 2`). -/
theorem isRhoConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad
    {c : E → ℝ} {gc : E → E} {h : ℝ → ℝ} {L_c L_h : ℝ}
    (hc : TauCeti.HasLipschitzGrad L_c c gc) (hLc : 0 < L_c)
    (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_lip : ∀ s t : ℝ, |h s - h t| ≤ L_h * |s - t|) (hLh : 0 < L_h) :
    IsRhoConvex (-L_h * L_c) (fun x ↦ h (c x)) := by
  have hwc := isWeaklyConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad hc hh_conv hh_lip
  have hrho_half : IsRhoConvex (-(L_h * L_c) / 2) (fun x ↦ h (c x)) := by
    rw [isRhoConvex_iff_isWeaklyConvex, show -2 * (-(L_h * L_c) / 2) = L_h * L_c by ring]
    exact hwc
  exact hrho_half.mono (by nlinarith)

/-- Strong convexity on a set `s` implies strong monotonicity of the gradient field `g` on `s`. -/
theorem strongConvexOn_grad_monotone_on {s : Set E} {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn s m f)
    (hgrad : ∀ x ∈ s, HasFDerivWithinAt f (innerSL ℝ (g x)) s x)
    {ω ω' : E} (hω : ω ∈ s) (hω' : ω' ∈ s) :
    m * ‖ω - ω'‖ ^ 2 ≤ ⟪g ω - g ω', ω - ω'⟫ := by
  have h1 := hf.add_add_le_of_hasFDerivWithinAt hω hω' (hgrad ω hω)
  have h2 := hf.add_add_le_of_hasFDerivWithinAt hω' hω (hgrad ω' hω')
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev ω' ω, show ω' - ω = -(ω - ω') by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- **Sublevel strong convexity gradient bounds**: on a sublevel set `{x | f x ≤ γ}`,
`m`-strong convexity (`0 < m`) together with `L`-Lipschitz gradient field `g` within the
sublevel yields positive strong-monotonicity modulus `μ > 0` and quadratic upper bound
`⟪g ω - g ω', ω - ω'⟫ ≤ L * ‖ω - ω'‖ ^ 2` for all `ω, ω' ∈ {x | f x ≤ γ}`. -/
theorem exists_pos_mu_grad_bounds_of_strongConvexOn_sublevel
    {f : E → ℝ} {g : E → E} {γ m L : ℝ}
    (hf_sc : StrongConvexOn {x | f x ≤ γ} m f) (hm : 0 < m)
    (hgrad : ∀ x ∈ {x | f x ≤ γ}, HasFDerivWithinAt f (innerSL ℝ (g x)) {x | f x ≤ γ} x)
    (hlip : ∀ x ∈ {x | f x ≤ γ}, ∀ y ∈ {x | f x ≤ γ}, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    ∃ μ > 0, ∀ ω ∈ {x | f x ≤ γ}, ∀ ω' ∈ {x | f x ≤ γ},
      μ * ‖ω - ω'‖ ^ 2 ≤ ⟪g ω - g ω', ω - ω'⟫ ∧
        ⟪g ω - g ω', ω - ω'⟫ ≤ L * ‖ω - ω'‖ ^ 2 := by
  refine ⟨m, hm, fun ω hω ω' hω' ↦ ⟨strongConvexOn_grad_monotone_on hf_sc hgrad hω hω', ?_⟩⟩
  calc ⟪g ω - g ω', ω - ω'⟫
      ≤ ‖g ω - g ω'‖ * ‖ω - ω'‖ := real_inner_le_norm _ _
    _ ≤ (L * ‖ω - ω'‖) * ‖ω - ω'‖ :=
        mul_le_mul_of_nonneg_right (hlip ω hω ω' hω') (norm_nonneg _)
    _ = L * ‖ω - ω'‖ ^ 2 := by ring

end VialRhoConvexity

/-! ### 4. Separation, Sharpness, and Non-Vacuity Witnesses -/

section Witnesses

/-- `t ↦ max 0 t` is not differentiable at `0`, so the constant family `(t, _) ↦ max 0 t` is
not a Chen smoothing function. -/
theorem not_isSmoothingFunction_max_zero :
    ¬ IsSmoothingFunction (fun (t _ : ℝ) ↦ max 0 t) (fun t ↦ max 0 t) := by
  intro h
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ max 0 t) 0 :=
    ((h.contDiff zero_lt_one).differentiable (by norm_num)) 0
  refine not_differentiableAt_of_slope_ne (f := fun t : ℝ ↦ max 0 t) (x := 0)
    (d₁ := 1) (d₂ := 0) ?_ ?_ one_ne_zero hdiff
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp [slope_def_field, max_eq_right ht'.le, div_self ht'.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < (0 : ℝ) := ht
    simp [slope_def_field, max_eq_left ht'.le]

/-- **DC tent negative witness**: `t ↦ max 0 (1 - |t|)` is a difference of convex functions yet
fails to be Vial `ρ`-convex (and hence fails to be weakly convex) for every `ρ : ℝ`. -/
theorem not_isRhoConvex_dcTent :
    ∀ ρ : ℝ, ¬ IsRhoConvex ρ (fun t : ℝ ↦ max 0 (1 - |t|)) := by
  intro ρ hρ
  rw [isRhoConvex_iff_isWeaklyConvex, isWeaklyConvex_iff_secant] at hρ
  set δ : ℝ := 1 / (2 * (|ρ| + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg ρ]
  have hδ_le_one : δ ≤ 1 := hδ_le_half.trans (by norm_num)
  have hc := hρ δ (-δ) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • δ + (1 / 2 : ℝ) • (-δ) = 0 := by ring
  have hval_pos : max 0 (1 - |δ|) = 1 - δ := by
    rw [abs_of_pos hδ_pos, max_eq_right (by linarith)]
  have hval_neg : max 0 (1 - |-δ|) = 1 - δ := by
    rw [abs_neg, abs_of_pos hδ_pos, max_eq_right (by linarith)]
  have hval_zero : max 0 (1 - |(0 : ℝ)|) = 1 := by simp
  rw [hmid, hval_zero, hval_pos, hval_neg, show δ - (-δ) = 2 * δ by ring,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ)] at hc
  have hρδ : |ρ * δ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hδ_pos, show |ρ| * (1 / (2 * (|ρ| + 1))) =
      (|ρ| / (|ρ| + 1)) / 2 by field_simp]
    have hratio : |ρ| / (|ρ| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg ρ])
    linarith
  have hneg_ρδ : -(1 / 2) ≤ ρ * δ := (abs_le.1 hρδ).1
  nlinarith

/-- Positive composite weak-convexity witness on any nontrivial real inner product space `E`:
`w ↦ huberAbs (‖w‖ ^ 2 / 2) μ` is Vial `(-1)`-convex for every `μ > 0`. -/
theorem exists_nontrivial_isRhoConvex_comp_huberAbs
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ x y : E, huberAbs (‖x‖ ^ 2 / 2) μ ≠ huberAbs (‖y‖ ^ 2 / 2) μ ∧
      IsRhoConvex (-1 : ℝ) (fun w : E ↦ huberAbs (‖w‖ ^ 2 / 2) μ) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let v : E := (Real.sqrt (2 * μ) / ‖u‖) • u
  have hv_norm : ‖v‖ ^ 2 / 2 = μ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne', Real.sq_sqrt (by positivity)]
    ring
  refine ⟨0, v, ?_, ?_⟩
  · have h0 : huberAbs (‖(0 : E)‖ ^ 2 / 2) μ = μ / 4 := by simp [hμ]
    have hv : huberAbs (‖v‖ ^ 2 / 2) μ = μ := by
      rw [hv_norm, huberAbs_of_ge (by rw [abs_of_pos hμ]; linarith), abs_of_pos hμ]
    rw [h0, hv]
    linarith
  · simpa using isRhoConvex_comp_of_convex_lipschitz_of_hasLipschitzGrad
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)) zero_lt_one
      (convexOn_huberAbs hμ) (fun s t ↦ by simpa using lipschitz_huberAbs hμ s t) zero_lt_one

/-- Positive sublevel strong-convexity gradient-bound witness on any nontrivial real inner
product space `E` for `f x = ‖x‖ ^ 2 / 2` and `g = id`. -/
theorem exists_nontrivial_sublevel_sc_grad_bounds
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (g : E → E) (γ m L μ : ℝ),
      0 < μ ∧ (∃ ω ω' : E, ω ≠ ω' ∧ f ω ≤ γ ∧ f ω' ≤ γ) ∧
      StrongConvexOn {x | f x ≤ γ} m f ∧
      (∀ ω ∈ {x | f x ≤ γ}, ∀ ω' ∈ {x | f x ≤ γ},
        μ * ‖ω - ω'‖ ^ 2 ≤ ⟪g ω - g ω', ω - ω'⟫ ∧
          ⟪g ω - g ω', ω - ω'⟫ ≤ L * ‖ω - ω'‖ ^ 2) := by
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hf_rho : IsRhoConvex (1 / 2 : ℝ) f := by
    simpa [f, div_eq_inv_mul, mul_comm] using isRhoConvex_norm_sub_sq (1 / 2 : ℝ) (0 : E)
  have hf_sc_univ : StrongConvexOn Set.univ 1 f := by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using isRhoConvex_iff.1 hf_rho
  have hf_sc : StrongConvexOn {x | f x ≤ 1} 1 f :=
    ⟨by simpa using ConvexOn.convex_le (hf_sc_univ.convexOn (fun _ ↦ by positivity)) 1,
      fun x _ y _ a b ha hb hab ↦ hf_sc_univ.2 (mem_univ x) (mem_univ y) ha hb hab⟩
  have hs := TauCeti.hasLipschitzGrad_half_norm_sq (E := E)
  obtain ⟨μ, hμ, hbd⟩ := exists_pos_mu_grad_bounds_of_strongConvexOn_sublevel hf_sc zero_lt_one
    (fun x _ ↦ (hs.hasFDerivAt x).hasFDerivWithinAt) (fun x _ y _ ↦ hs.lipschitz x y)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let v : E := (1 / ‖u‖) • u
  have hv_ne : (0 : E) ≠ v := by
    intro h0
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hu_pos.le),
        one_div_mul_cancel hu_pos.ne']
    rw [← h0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hfv : f v ≤ 1 := by
    simp only [f]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hu_pos.le),
      one_div_mul_cancel hu_pos.ne']
    norm_num
  exact ⟨f, id, 1, 1, 1, μ, hμ, ⟨0, v, hv_ne, by simp [f], hfv⟩, hf_sc, hbd⟩

end Witnesses

end NonsmoothOptimization

end
