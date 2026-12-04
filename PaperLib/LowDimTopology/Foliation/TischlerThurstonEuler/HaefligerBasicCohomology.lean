/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Foliation.Leaf

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Haefliger's Analytic Obstruction and Basic Cohomology of Foliations

This module develops two foundational pillars of smooth foliation theory on manifolds under
standard Lean axioms:

1. **Haefliger's analytic obstruction and the smooth Reeb contrast**: symmetric one-sided
   transverse holonomy germs, real-analytic rigidity via the identity theorem, `C¹` transversals
   (and their codimension-one normal complement property), coupled leaf-tangent holonomy transport
   rectangles, canonical transverse real-analytic foliation atlases (`TransverseAnalyticAtlas`) and
   atlas-compatible analytic transversals, the theorem that holonomy along an analytic transversal
   is real-analytic at `0`, the resulting analytic obstruction to one-sided holonomy, the global
   compact exact-foliation obstruction, the sharp `C^∞` Reeb holonomy contrast, and holonomy
   rigidity on the vertical product foliation of `ℝ × ℝ`.
2. **Basic cohomology of foliations**: horizontal and basic differential forms on
   `TauCeti.Foliation`, Cartan's magic formula characterization, the basic exterior derivative
   satisfying `d_B ∘ d_B = 0`, basic cohomology `H^k_B(M, 𝓕)` with its canonical map into de Rham
   cohomology, leafwise constancy of basic 0-forms, and non-trivial basic forms on the vertical
   foliation of `ℝ × ℝ`.

## Main definitions

* `PaperLib.LowDimTopology.Foliation.IsOneSidedHolonomyGerm`: a map `h : ℝ → ℝ` equal to the
  identity on `[0, ε)` or `(-ε, 0]` (`ε > 0`) while failing to be the identity arbitrarily close
  to `0` on the opposite side.
* `PaperLib.LowDimTopology.Foliation.FoliationTransversal`: a `C¹` curve passing through `x₀` at
  `0` with velocity transverse to `𝓕.distribution x₀` (spanning a normal complement in codimension
  one).
* `PaperLib.LowDimTopology.Foliation.FoliationHolonomyTransport`: a `C¹` leaf-tangent loop at `x₀`
  paired with a 1-parameter leaf-tangent transport rectangle realizing the holonomy return germ
  along a 1-dimensional transversal `τ`.
* `PaperLib.LowDimTopology.Foliation.TransverseAnalyticAtlas`: an open cover by `C¹` local
  transverse coordinate submersions whose differential kernels equal `𝓕.distribution` and whose
  transition cocycles are real-analytic.
* `PaperLib.LowDimTopology.Foliation.TransverseAnalyticAtlas.IsAnalyticTransversal`: a `C¹`
  transversal whose transverse coordinate in a chart of `𝒜` is real-analytic at `0`.
* `PaperLib.LowDimTopology.Foliation.IsTransverselyAnalyticFoliation`: existence of a transverse
  real-analytic foliation atlas on `𝓕`.
* `PaperLib.LowDimTopology.Foliation.reebOneSidedHolonomy`: the explicit `C^∞` Reeb one-sided
  holonomy germ `t ↦ t + expNegInvGlue (-t)`.
* `PaperLib.LowDimTopology.Foliation.verticalLineFoliation`: the product foliation of `ℝ × ℝ` by
  vertical lines `{x} × ℝ`.
* `PaperLib.LowDimTopology.Foliation.IsHorizontalForm`,
  `PaperLib.LowDimTopology.Foliation.IsBasicForm`, `PaperLib.LowDimTopology.Foliation.basicForms`:
  horizontal and basic differential forms for a foliation `𝓕`.
* `PaperLib.LowDimTopology.Foliation.basicExtDeriv`,
  `PaperLib.LowDimTopology.Foliation.BasicCohomology`,
  `PaperLib.LowDimTopology.Foliation.basicCohomologyToDeRham`: the basic exterior derivative,
  basic cohomology spaces `H^k_B(M, 𝓕)`, and the canonical linear map to de Rham cohomology.

## Main results

* `PaperLib.LowDimTopology.Foliation.not_analyticOnNhd_of_isOneSidedHolonomyGerm`,
  `PaperLib.LowDimTopology.Foliation.not_analyticAt_zero_of_isOneSidedHolonomyGerm`: real-analytic
  rigidity of one-sided holonomy germs.
* `PaperLib.LowDimTopology.Foliation.isCompl_distribution_span_velocity_of_codimOne`: in
  codimension one, any `FoliationTransversal` spans a complement to `𝓕.distribution x₀`.
* `PaperLib.LowDimTopology.Foliation.FoliationHolonomyTransport.sameLeaf_transversal`: genuine
  leafwise coupling `𝓕.SameLeaf (τ.curve t) (τ.curve (T.holonomy t))` of holonomy transport.
* `PaperLib.LowDimTopology.Foliation.TransverseAnalyticAtlas.analyticAt_holonomy`: holonomy along
  any `𝒜`-analytic transversal is real-analytic at `0`.
* `PaperLib.LowDimTopology.Foliation.no_oneSidedHolonomy_of_transverseAnalytic`: no `𝒜`-analytic
  transversal admits a one-sided holonomy germ.
* `PaperLib.LowDimTopology.Foliation.no_exactCodim1Foliation_compact`: global obstruction to
  globally exact codimension-one foliations on compact nonempty boundaryless manifolds.
* `PaperLib.LowDimTopology.Foliation.contDiff_reebOneSidedHolonomy`,
  `PaperLib.LowDimTopology.Foliation.isOneSidedHolonomyGerm_reebOneSidedHolonomy`,
  `PaperLib.LowDimTopology.Foliation.not_analyticAt_zero_reebOneSidedHolonomy`: sharp `C^∞` Reeb
  contrast.
* `PaperLib.LowDimTopology.Foliation.verticalLineFoliation_holonomy_eventuallyEq_id`: holonomy
  rigidity on the product vertical foliation of `ℝ × ℝ`.
* `PaperLib.LowDimTopology.Foliation.IsBasicForm.mlieDerivForm_eq_zero`,
  `PaperLib.LowDimTopology.Foliation.isBasicForm_of_interior_and_mlieDerivForm_eq_zero`: Cartan's
  magic formula characterization of basic forms.
* `PaperLib.LowDimTopology.Foliation.basicExtDeriv_comp_basicExtDeriv`: `d_B ∘ d_B = 0`.
* `PaperLib.LowDimTopology.Foliation.isBasicForm_zero_const_on_leaf`: every basic 0-form is
  constant along each leaf of `𝓕`.

## References

* André Haefliger, *Structures feuilletées et cohomologie à valeur dans un faisceau de groupoïdes*,
  Commentarii Mathematici Helvetici 32 (1958), 248–329, doi:10.1007/BF02564582.
* André Haefliger, *Variétés feuilletées*, Annali della Scuola Normale Superiore di Pisa. Classe
  di Scienze. Serie III 16 (1962), 367–397.
* Georges Reeb, *Sur certaines propriétés topologiques des variétés feuilletées*, Hermann, Paris,
  1952.
* Philippe Tondeur, *Geometry of Foliations*, Monographs in Mathematics 90, Birkhäuser, Basel,
  1997, Ch. 4, ISBN 978-3-7643-5741-2, doi:10.1007/978-3-0348-8914-8.

## Tags

foliation, Haefliger, holonomy, Reeb, basic cohomology, Cartan magic formula
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace PaperLib.LowDimTopology.Foliation

/-! ### 1. Haefliger's Analytic Obstruction and the Smooth Reeb Contrast -/

section Haefliger

/-- A map `h : ℝ → ℝ` is a *one-sided holonomy germ* at `0` if it coincides with the identity on
some one-sided half-open interval `[0, ε)` or `(-ε, 0]` (`ε > 0`) while failing to be the identity
on every open neighborhood on the opposite side of `0`. -/
def IsOneSidedHolonomyGerm (h : ℝ → ℝ) : Prop :=
  (∃ ε > 0, (∀ t ∈ Set.Ico (0 : ℝ) ε, h t = t) ∧ (∀ δ > 0, ∃ t ∈ Set.Ioo (-δ) 0, h t ≠ t)) ∨
  (∃ ε > 0, (∀ t ∈ Set.Ioc (-ε) (0 : ℝ), h t = t) ∧ (∀ δ > 0, ∃ t ∈ Set.Ioo 0 δ, h t ≠ t))

/-- Every one-sided holonomy germ fixes `0`. -/
theorem IsOneSidedHolonomyGerm.map_zero {h : ℝ → ℝ} (hh : IsOneSidedHolonomyGerm h) : h 0 = 0 := by
  rcases hh with ⟨ε, hε, hpos, -⟩ | ⟨ε, hε, hneg, -⟩
  · exact hpos 0 ⟨le_rfl, hε⟩
  · exact hneg 0 ⟨neg_lt_zero.mpr hε, le_rfl⟩

/-- The identity map is not a one-sided holonomy germ. -/
@[simp] theorem not_isOneSidedHolonomyGerm_id : ¬ IsOneSidedHolonomyGerm (id : ℝ → ℝ) := by
  rintro (⟨_, _, -, hneg⟩ | ⟨_, _, -, hpos⟩)
  · obtain ⟨t, -, ht⟩ := hneg 1 one_pos
    exact ht rfl
  · obtain ⟨t, -, ht⟩ := hpos 1 one_pos
    exact ht rfl

/-- Real-analytic rigidity: no function `h : ℝ → ℝ` satisfying `IsOneSidedHolonomyGerm h` can be
real-analytic on any open interval `(-r, r)` (`r > 0`). -/
theorem not_analyticOnNhd_of_isOneSidedHolonomyGerm {h : ℝ → ℝ} (hh : IsOneSidedHolonomyGerm h)
    {r : ℝ} (hr : 0 < r) : ¬ AnalyticOnNhd ℝ h (Set.Ioo (-r) r) := by
  intro hanal
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  rcases hh with ⟨ε, hε, hpos, hneg⟩ | ⟨ε, hε, hneg, hpos⟩
  · have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), h t = id t := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h0V, hVU⟩ := hU
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
      let t : ℝ := min (η / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (half_pos hη) (half_pos hε)
      have ht_mem_V : t ∈ V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hη))
      have ht_mem_U : t ∈ U := hVU ⟨ht_mem_V, ne_of_gt ht_pos⟩
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) ε :=
        ⟨ht_pos.le, (min_le_right _ _).trans_lt (half_lt_self hε)⟩
      exact ⟨t, ht_mem_U, hpos t ht_Ico⟩
    have heq : Set.EqOn h id (Set.Ioo (-r) r) :=
      hanal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id isPreconnected_Ioo h0_mem hfreq
    obtain ⟨t, ht_Ioo, hne⟩ := hneg r hr
    exact hne (heq ⟨ht_Ioo.1, ht_Ioo.2.trans hr⟩)
  · have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), h t = id t := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h0V, hVU⟩ := hU
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
      let s : ℝ := min (η / 2) (ε / 2)
      have hs_pos : 0 < s := lt_min (half_pos hη) (half_pos hε)
      have ht_mem_V : -s ∈ V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hη))
      have ht_mem_U : -s ∈ U := hVU ⟨ht_mem_V, neg_ne_zero.mpr hs_pos.ne'⟩
      have ht_Ioc : -s ∈ Set.Ioc (-ε) (0 : ℝ) :=
        ⟨neg_lt_neg ((min_le_right _ _).trans_lt (half_lt_self hε)), neg_nonpos.mpr hs_pos.le⟩
      exact ⟨-s, ht_mem_U, hneg (-s) ht_Ioc⟩
    have heq : Set.EqOn h id (Set.Ioo (-r) r) :=
      hanal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id isPreconnected_Ioo h0_mem hfreq
    obtain ⟨t, ht_Ioo, hne⟩ := hpos r hr
    exact hne (heq ⟨(neg_lt_zero.mpr hr).trans ht_Ioo.1, ht_Ioo.2⟩)

/-- Real-analytic rigidity at a point: no one-sided holonomy germ can be real-analytic at `0`. -/
theorem not_analyticAt_zero_of_isOneSidedHolonomyGerm {h : ℝ → ℝ}
    (hh : IsOneSidedHolonomyGerm h) : ¬ AnalyticAt ℝ h 0 := by
  intro hanal
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ h t := hanal.eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  apply not_analyticOnNhd_of_isOneSidedHolonomyGerm hh hr
  intro t ht
  apply hball
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ht

section FoliationHolonomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (n + 1) M] {p : ℕ}

/-- A 1-dimensional `C¹` transverse curve passing through `x₀` at parameter `0` in a foliated
manifold `(M, 𝓕)`. When `𝓕` has codimension one (`Module.finrank ℝ E = p + 1`), its initial
velocity spans a complement to `𝓕.distribution x₀`, making it a full transverse slice. -/
@[ext] structure FoliationTransversal (𝓕 : TauCeti.Foliation I n M p) (x₀ : M) where
  /-- The underlying `C¹` transversal curve. -/
  curve : ℝ → M
  /-- Global `C¹` regularity of the transversal curve. -/
  contMDiff_curve : ContMDiff 𝓘(ℝ, ℝ) I 1 curve
  /-- Basepoint condition `curve 0 = x₀`. -/
  curve_zero : curve 0 = x₀
  /-- Transversality at `t = 0`: velocity does not lie in `𝓕.distribution x₀`. -/
  transverse : Manifold.curveVelocity I curve 0 ∉ 𝓕.distribution x₀

/-- The initial velocity of any `FoliationTransversal` is nonzero. -/
theorem FoliationTransversal.velocity_ne_zero {𝓕 : TauCeti.Foliation I n M p} {x₀ : M}
    (τ : FoliationTransversal 𝓕 x₀) :
    Manifold.curveVelocity I τ.curve 0 ≠ 0 :=
  fun h0 ↦ τ.transverse (h0 ▸ Submodule.zero_mem (𝓕.distribution x₀))

/-- For a codimension-one foliation (`finrank ℝ E = p + 1`), the normal fiber
`TangentSpace I x ⧸ 𝓕.distribution x` is one-dimensional at every point `x`. -/
theorem finrank_normalSpace_eq_one_of_codimOne [FiniteDimensional ℝ E]
    (𝓕 : TauCeti.Foliation I n M p) (hcodim : Module.finrank ℝ E = p + 1) (x : M) :
    Module.finrank ℝ (TangentSpace I x ⧸ 𝓕.distribution x) = 1 := by
  have hadd := Submodule.finrank_quotient_add_finrank (𝓕.distribution x)
  have hdist : Module.finrank ℝ (𝓕.distribution x) = p := 𝓕.finrank_distribution x
  have htan : Module.finrank ℝ (TangentSpace I x) = p + 1 := hcodim
  omega

/-- For a codimension-one foliation (`finrank ℝ E = p + 1`), the initial velocity of any
`FoliationTransversal` spans a one-dimensional complement to `𝓕.distribution x₀`. -/
theorem isCompl_distribution_span_velocity_of_codimOne [FiniteDimensional ℝ E]
    {𝓕 : TauCeti.Foliation I n M p} (hcodim : Module.finrank ℝ E = p + 1)
    {x₀ : M} (τ : FoliationTransversal 𝓕 x₀) :
    IsCompl (𝓕.distribution x₀)
      (Submodule.span ℝ {(Manifold.curveVelocity I τ.curve 0 : TangentSpace I x₀)}) := by
  let v : TangentSpace I x₀ := Manifold.curveVelocity I τ.curve 0
  have hdisj : Disjoint (𝓕.distribution x₀) (Submodule.span ℝ {v}) := by
    rw [Submodule.disjoint_span_singleton]
    intro hv
    exact absurd hv τ.transverse
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 :=
    finrank_span_singleton τ.velocity_ne_zero
  have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq
    (𝓕.distribution x₀) (Submodule.span ℝ {v})
  rw [hdisj.eq_bot, finrank_bot, add_zero, 𝓕.finrank_distribution x₀, hfin_span] at hfin_sup
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff]
  exact Submodule.eq_top_of_finrank_eq (hfin_sup.trans hcodim.symm)

/-- A `C¹` leaf-tangent loop based at `x₀` in a foliation `𝓕`, paired with a genuine 1-parameter
leaf-tangent transport rectangle `transport : ℝ → ℝ → M` realizing the transverse holonomy
return germ `holonomy : ℝ → ℝ` along a 1-dimensional `C¹` transversal `τ` (representing a full
transverse slice when `𝓕` has codimension one). -/
@[ext] structure FoliationHolonomyTransport (𝓕 : TauCeti.Foliation I n M p) (x₀ : M)
    (τ : FoliationTransversal 𝓕 x₀) where
  /-- The underlying continuous base loop in `M` based at `x₀`. -/
  loop : Path x₀ x₀
  /-- Smooth (`C¹`) parametrization of `loop` on `[0, 1]` everywhere tangent to `𝓕.distribution`. -/
  curve : ℝ → M
  /-- `C¹` regularity of the parametrizing curve on `[0, 1]`. -/
  contMDiffOn_curve : ContMDiffOn 𝓘(ℝ, ℝ) I 1 curve (Set.Icc 0 1)
  /-- Tangency of `curve` to the foliation distribution on `[0, 1]`. -/
  tangent_curve :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Manifold.curveVelocityWithin I curve (Set.Icc 0 1) s ∈ 𝓕.distribution (curve s)
  /-- Compatibility of `loop` with `curve` on `[0, 1]`. -/
  loop_eq_curve : ∀ s : unitInterval, loop s = curve s
  /-- Radius `ε > 0` of the transverse holonomy neighborhood. -/
  ε : ℝ
  /-- Positivity of `ε`. -/
  ε_pos : 0 < ε
  /-- Transverse holonomy return germ along `loop` relative to the transversal `τ`. -/
  holonomy : ℝ → ℝ
  /-- The base leaf at `t = 0` is fixed by the holonomy map. -/
  holonomy_zero : holonomy 0 = 0
  /-- Continuity of the holonomy map at `0`. -/
  continuousAt_holonomy : ContinuousAt holonomy 0
  /-- One-parameter leaf-tangent holonomy transport rectangle `(t, s) ↦ transport t s`. -/
  transport : ℝ → ℝ → M
  /-- Joint continuity of the holonomy transport rectangle on `(-ε, ε) × [0, 1]`. -/
  continuousOn_transport :
    ContinuousOn (Function.uncurry transport) (Set.Ioo (-ε) ε ×ˢ Set.Icc 0 1)
  /-- Each transport slice `s ↦ transport t s` is `C¹` on `[0, 1]` for `t ∈ (-ε, ε)`. -/
  contMDiffOn_transport :
    ∀ t ∈ Set.Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (transport t) (Set.Icc 0 1)
  /-- Each transport slice `s ↦ transport t s` is everywhere tangent to `𝓕.distribution`. -/
  tangent_transport :
    ∀ t ∈ Set.Ioo (-ε) ε, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Manifold.curveVelocityWithin I (transport t) (Set.Icc 0 1) s ∈
        𝓕.distribution (transport t s)
  /-- Left edge condition `transport t 0 = τ.curve t`. -/
  transport_zero_right : ∀ t ∈ Set.Ioo (-ε) ε, transport t 0 = τ.curve t
  /-- Right edge condition `transport t 1 = τ.curve (holonomy t)`. -/
  transport_one_right : ∀ t ∈ Set.Ioo (-ε) ε, transport t 1 = τ.curve (holonomy t)
  /-- Base slice condition `transport 0 s = curve s`. -/
  transport_zero_left : ∀ s ∈ Set.Icc (0 : ℝ) 1, transport 0 s = curve s

/-- Every point on the base loop of a `FoliationHolonomyTransport` lies in the leaf of `x₀`. -/
theorem FoliationHolonomyTransport.sameLeaf_loop {𝓕 : TauCeti.Foliation I n M p} {x₀ : M}
    {τ : FoliationTransversal 𝓕 x₀} (T : FoliationHolonomyTransport 𝓕 x₀ τ) (s : unitInterval) :
    𝓕.SameLeaf x₀ (T.loop s) := by
  have h0' : x₀ = T.curve 0 := by simpa using T.loop_eq_curve 0
  have hsl : 𝓕.SameLeaf (T.curve 0) (T.curve s) :=
    𝓕.sameLeaf_of_contMDiffOn_of_tangent T.contMDiffOn_curve T.tangent_curve
      ⟨le_rfl, zero_le_one⟩ s.2
  rw [T.loop_eq_curve s]
  exact (Eq.subst (motive := fun z ↦ 𝓕.SameLeaf x₀ z) h0'
    (TauCeti.Foliation.SameLeaf.refl 𝓕 x₀)).trans hsl

/-- The leaf-tangent transport rectangle genuinely couples the holonomy map to `𝓕` and `τ`: for
every `t ∈ (-T.ε, T.ε)`, `τ.curve t` and `τ.curve (T.holonomy t)` lie in the same leaf of `𝓕`. -/
theorem FoliationHolonomyTransport.sameLeaf_transversal {𝓕 : TauCeti.Foliation I n M p} {x₀ : M}
    {τ : FoliationTransversal 𝓕 x₀} (T : FoliationHolonomyTransport 𝓕 x₀ τ) :
    ∀ t ∈ Set.Ioo (-T.ε) T.ε, 𝓕.SameLeaf (τ.curve t) (τ.curve (T.holonomy t)) := by
  intro t ht
  have hsl := 𝓕.sameLeaf_of_contMDiffOn_of_tangent (T.contMDiffOn_transport t ht)
    (T.tangent_transport t ht) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [T.transport_zero_right t ht, T.transport_one_right t ht] at hsl

/-- A *transverse real-analytic foliation atlas* for a codimension-one foliation `𝓕` consists of
an open cover `{domain i}` of `M` and local `C¹` transverse coordinate submersions
`coord i : M → ℝ` whose differential kernels equal `𝓕.distribution` on `domain i`, such that on
every overlap `domain i ∩ domain j` the local transition cocycle between `coord i` and `coord j`
is real-analytic. -/
structure TransverseAnalyticAtlas (𝓕 : TauCeti.Foliation I n M p) (ι : Type*) where
  /-- Open chart domains covering `M`. -/
  domain : ι → Set M
  /-- Openness of each chart domain. -/
  isOpen_domain : ∀ i, IsOpen (domain i)
  /-- The chart domains cover `M`. -/
  iUnion_domain : (⋃ i, domain i) = Set.univ
  /-- Local transverse coordinate submersions. -/
  coord : ι → M → ℝ
  /-- `C¹` regularity of each local transverse coordinate on its chart domain. -/
  contMDiffOn_coord : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (coord i) (domain i)
  /-- Non-degeneracy (submersiveness) of each local transverse coordinate on its chart domain. -/
  mfderiv_ne_zero : ∀ i, ∀ x ∈ domain i, mfderiv I 𝓘(ℝ, ℝ) (coord i) x ≠ 0
  /-- Compatibility with `𝓕`: the differential kernel of `coord i` equals `𝓕.distribution`. -/
  ker_mfderiv_eq : ∀ i, ∀ x ∈ domain i,
    LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) (coord i) x).toLinearMap = 𝓕.distribution x
  /-- Real-analyticity of transverse transition cocycles on overlaps. -/
  transition_analytic : ∀ i j, ∀ x ∈ domain i ∩ domain j,
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (coord i x) ∧ ∀ᶠ y in 𝓝 x, coord j y = g (coord i y)

/-- A foliation admitting a `TransverseAnalyticAtlas` on a finite-dimensional nonempty manifold
necessarily has codimension one (`finrank ℝ E = p + 1`). -/
theorem TransverseAnalyticAtlas.codimOne [FiniteDimensional ℝ E] [Nonempty M] {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) :
    Module.finrank ℝ E = p + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (𝒜.iUnion_domain.symm ▸ Set.mem_univ x)
  let L : TangentSpace I x →ₗ[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) (𝒜.coord i) x).toLinearMap
  have hL_ne : L ≠ 0 := fun h0 ↦
    𝒜.mfderiv_ne_zero i x hxi (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
  have hv0 : ∃ v : TangentSpace I x, L v ≠ 0 := by
    by_contra h
    push Not at h
    exact hL_ne (LinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hv0
  have hrange_top : LinearMap.range L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    exact ⟨(r / L v₀) • v₀, by rw [L.map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange_top, finrank_top, Module.finrank_self] at hrank
  have hker : Module.finrank ℝ (LinearMap.ker L) = p := by
    change Module.finrank ℝ (LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) (𝒜.coord i) x).toLinearMap) = p
    rw [𝒜.ker_mfderiv_eq i x hxi]
    exact 𝓕.finrank_distribution x
  rw [hker] at hrank
  change 1 + p = Module.finrank ℝ E at hrank
  omega

/-- A foliation `𝓕` is *transversely real-analytic* if it admits a transverse real-analytic
foliation atlas. -/
def IsTransverselyAnalyticFoliation (𝓕 : TauCeti.Foliation I n M p) : Prop :=
  Nonempty (TransverseAnalyticAtlas 𝓕 M)

/-- Reindexing an `ι`-indexed `TransverseAnalyticAtlas` yields `IsTransverselyAnalyticFoliation`.
-/
theorem TransverseAnalyticAtlas.isTransverselyAnalyticFoliation {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) :
    IsTransverselyAnalyticFoliation 𝓕 := by
  choose idx hidx using fun x : M ↦ Set.mem_iUnion.mp (𝒜.iUnion_domain.symm ▸ Set.mem_univ x)
  exact ⟨{
    domain := fun x ↦ 𝒜.domain (idx x)
    isOpen_domain := fun x ↦ 𝒜.isOpen_domain (idx x)
    iUnion_domain := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hidx x⟩
    coord := fun x ↦ 𝒜.coord (idx x)
    contMDiffOn_coord := fun x ↦ 𝒜.contMDiffOn_coord (idx x)
    mfderiv_ne_zero := fun x ↦ 𝒜.mfderiv_ne_zero (idx x)
    ker_mfderiv_eq := fun x ↦ 𝒜.ker_mfderiv_eq (idx x)
    transition_analytic := fun x y ↦ 𝒜.transition_analytic (idx x) (idx y) }⟩

/-- A `C¹` transversal `τ` at `x₀` is *transversely real-analytic* relative to an atlas `𝒜` if its
transverse coordinate `𝒜.coord i ∘ τ.curve` is real-analytic at `0` in some chart `i` containing
`x₀`. -/
def TransverseAnalyticAtlas.IsAnalyticTransversal {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) {x₀ : M}
    (τ : FoliationTransversal 𝓕 x₀) : Prop :=
  ∃ i : ι, x₀ ∈ 𝒜.domain i ∧ AnalyticAt ℝ (𝒜.coord i ∘ τ.curve) 0

/-- Compatibility with transition cocycles: `𝒜.IsAnalyticTransversal τ` holds iff
`𝒜.coord j ∘ τ.curve` is real-analytic at `0` in *every* chart `j` containing `x₀`. -/
theorem TransverseAnalyticAtlas.isAnalyticTransversal_iff_forall {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) {x₀ : M}
    (τ : FoliationTransversal 𝓕 x₀) :
    𝒜.IsAnalyticTransversal τ ↔
      ∀ j : ι, x₀ ∈ 𝒜.domain j → AnalyticAt ℝ (𝒜.coord j ∘ τ.curve) 0 := by
  constructor
  · rintro ⟨i, hxi, hi⟩ j hxj
    obtain ⟨g, hg_anal, hg_ev⟩ := 𝒜.transition_analytic i j x₀ ⟨hxi, hxj⟩
    have hg_ev' : ∀ᶠ y in 𝓝 (τ.curve 0), 𝒜.coord j y = g (𝒜.coord i y) := by rwa [τ.curve_zero]
    have hev : (𝒜.coord j ∘ τ.curve) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ g (𝒜.coord i (τ.curve t)) :=
      τ.contMDiff_curve.continuous.continuousAt.tendsto.eventually hg_ev'
    have hg0 : AnalyticAt ℝ g (𝒜.coord i (τ.curve 0)) := by simpa [τ.curve_zero] using hg_anal
    exact (AnalyticAt.comp (g := g) (f := 𝒜.coord i ∘ τ.curve) hg0 hi).congr hev.symm
  · intro hall
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (𝒜.iUnion_domain.symm ▸ Set.mem_univ x₀)
    exact ⟨i, hxi, hall i hxi⟩

private lemma analyticAt_localInverse_of_deriv_ne_zero {ψ : ℝ → ℝ} {a : ℝ}
    (hψ : AnalyticAt ℝ ψ a) (hderiv : deriv ψ a ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (ψ a) ∧ ∀ᶠ t in 𝓝 a, g (ψ t) = t := by
  let i : ℝ ≃L[ℝ] ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 (deriv ψ a) hderiv)
  have hsf : HasStrictFDerivAt ψ (i : ℝ →L[ℝ] ℝ) a :=
    hψ.hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n ↦ iteratedDeriv n ψ a / ↑n.factorial)
  have hp : HasFPowerSeriesAt ψ p a := hψ.hasFPowerSeriesAt
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (i : ℝ →L[ℝ] ℝ) := by
    have hf1 : (continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1) = (i : ℝ →L[ℝ] ℝ) :=
      hp.hasFDerivAt.unique hsf.hasFDerivAt
    rw [← hf1]
    exact (LinearIsometryEquiv.symm_apply_apply (continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1)).symm
  have hp_e : HasFPowerSeriesAt (hsf.toOpenPartialHomeomorph ψ) p a := by
    rwa [hsf.toOpenPartialHomeomorph_coe]
  have hsymm_ps := (hsf.toOpenPartialHomeomorph ψ).hasFPowerSeriesAt_symm
    hsf.mem_toOpenPartialHomeomorph_source hp_e hp1
  have hval : (hsf.toOpenPartialHomeomorph ψ) a = ψ a := by rw [hsf.toOpenPartialHomeomorph_coe]
  rw [hval] at hsymm_ps
  exact ⟨hsf.localInverse ψ i a, hsymm_ps.analyticAt, hsf.eventually_left_inverse⟩

private lemma mvt_coord_const_of_tangent {𝓕 : TauCeti.Foliation I n M p}
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U)
    (hker : ∀ x ∈ U, LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap = 𝓕.distribution x)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 1))
    (htan : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Manifold.curveVelocityWithin I γ (Set.Icc 0 1) s ∈ 𝓕.distribution (γ s))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hsub : ∀ s ∈ Set.Icc a b, γ s ∈ U) :
    f (γ b) = f (γ a) := by
  have : IsManifold I 1 M := IsManifold.of_le (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rfl
  · have hcont : ContinuousOn (f ∘ γ) (Set.Icc a b) :=
      hf.continuousOn.comp (hγ.continuousOn.mono (Set.Icc_subset_Icc ha0 hb1)) hsub
    have hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt (f ∘ γ) 0 s := fun s hs ↦ by
      have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩
      have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs01.1 hs01.2
      have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
        (hγ.mdifferentiableOn one_ne_zero s (Set.Ioo_subset_Icc_self hs01)).mdifferentiableAt
          hIcc_nhds
      have hf_at : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ s) :=
        (hf.mdifferentiableOn one_ne_zero (γ s) (hsub s (Set.Ioo_subset_Icc_self hs)))
          |>.mdifferentiableAt (hU.mem_nhds (hsub s (Set.Ioo_subset_Icc_self hs)))
      have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) s
          ((mfderiv I 𝓘(ℝ, ℝ) f (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s)) :=
        hf_at.hasMFDerivAt.comp s hγ_at.hasMFDerivAt
      let L : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) f (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s)
      have hfd : HasFDerivAt (f ∘ γ) L s := hcomp.hasFDerivAt
      have hd : HasDerivAt (f ∘ γ) (L 1) s := hfd.hasDerivAt
      have hL1 : L 1 = mfderiv I 𝓘(ℝ, ℝ) f (γ s) (Manifold.curveVelocity I γ s) :=
        congrArg (mfderiv I 𝓘(ℝ, ℝ) f (γ s)) Manifold.curveVelocity_apply.symm
      have hmem_ker : Manifold.curveVelocity I γ s ∈
          LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) f (γ s)).toLinearMap := by
        rw [hker (γ s) (hsub s (Set.Ioo_subset_Icc_self hs)),
          ← Manifold.curveVelocityWithin_of_mem_nhds hIcc_nhds]
        exact htan s (Set.Ioo_subset_Icc_self hs01)
      have hzero : L 1 = 0 := hL1.trans hmem_ker
      rwa [hzero] at hd
    obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (fun _ ↦ 0) hab_lt hcont hderiv
    have := congrArg (· * (b - a)) hslope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab_lt.ne'), zero_mul] at this
    exact sub_eq_zero.mp this.symm

/-- **Holonomy Analyticity along Analytic Transversals**: for any transverse real-analytic
foliation atlas `𝒜` of `𝓕`, any `𝒜`-analytic transversal `τ` at `x₀`, and any leaf-tangent
holonomy transport `T` along `τ`, the holonomy return germ `T.holonomy` is real-analytic at `0`. -/
theorem TransverseAnalyticAtlas.analyticAt_holonomy {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) {x₀ : M}
    {τ : FoliationTransversal 𝓕 x₀} (hτ : 𝒜.IsAnalyticTransversal τ)
    (T : FoliationHolonomyTransport 𝓕 x₀ τ) :
    AnalyticAt ℝ T.holonomy 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
  let F : ℝ × unitInterval → M := fun p ↦ T.transport p.1 p.2
  have hF_at : ∀ s : unitInterval, ContinuousAt F (0, s) := fun s ↦ by
    have hF_on : ContinuousOn F (Set.Ioo (-T.ε) T.ε ×ˢ Set.univ) :=
      T.continuousOn_transport.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, p.2.2⟩
    exact hF_on.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨neg_lt_zero.mpr T.ε_pos, T.ε_pos⟩, Set.mem_univ s⟩)
  -- Step 1: Propagate analyticity of `t ↦ 𝒜.coord i (T.transport t s)` along `s ∈ [0, 1]`.
  let Good : unitInterval → Prop := fun s ↦
    ∃ i : ι, T.curve s ∈ 𝒜.domain i ∧ AnalyticAt ℝ (fun t ↦ 𝒜.coord i (T.transport t s)) 0
  have hchart : ∀ (s : unitInterval) (i j : ι), T.curve s ∈ 𝒜.domain i → T.curve s ∈ 𝒜.domain j →
      AnalyticAt ℝ (fun t ↦ 𝒜.coord i (T.transport t s)) 0 →
      AnalyticAt ℝ (fun t ↦ 𝒜.coord j (T.transport t s)) 0 := by
    intro s i j hsi hsj hi
    obtain ⟨g, hg_anal, hg_ev⟩ := 𝒜.transition_analytic i j (T.curve s) ⟨hsi, hsj⟩
    have hcont_t : ContinuousAt (fun t ↦ T.transport t s) 0 :=
      (hF_at s).comp (f := fun t : ℝ ↦ (t, s)) (continuous_id.prodMk continuous_const).continuousAt
    have hts_zero : T.transport 0 s = T.curve s := T.transport_zero_left s s.2
    have hg_ev' : ∀ᶠ y in 𝓝 (T.transport 0 s), 𝒜.coord j y = g (𝒜.coord i y) := by rwa [hts_zero]
    have hev_t : (fun t ↦ 𝒜.coord j (T.transport t s)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ g (𝒜.coord i (T.transport t s)) := hcont_t.tendsto.eventually hg_ev'
    have hg0 : AnalyticAt ℝ g (𝒜.coord i (T.transport 0 s)) := by simpa [hts_zero] using hg_anal
    exact (AnalyticAt.comp (g := g) (f := fun t ↦ 𝒜.coord i (T.transport t s)) hg0 hi).congr
      hev_t.symm
  -- Step 2: Show `Good 0` from `hτ`.
  obtain ⟨i₀, hx₀, hi₀⟩ := hτ
  have hGood0 : Good 0 := by
    refine ⟨i₀, ((T.loop_eq_curve (0 : unitInterval)).symm.trans T.loop.source).symm ▸ hx₀,
      hi₀.congr ?_⟩
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr T.ε_pos) T.ε_pos] with t ht
    change 𝒜.coord i₀ (τ.curve t) = 𝒜.coord i₀ (T.transport t 0)
    rw [T.transport_zero_right t ht]
  -- Step 3: Show `Good` is locally constant on `unitInterval`, hence `Good 1` by connectedness.
  have hlocal : ∀ s : unitInterval, ∃ r > 0, ∀ s' ∈ Metric.ball s r, Good s' ↔ Good s := by
    intro s
    obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp (𝒜.iUnion_domain.symm ▸ Set.mem_univ (T.curve s))
    have hpre : F ⁻¹' 𝒜.domain i ∈ 𝓝 ((0 : ℝ), s) :=
      (hF_at s).preimage_mem_nhds ((𝒜.isOpen_domain i).mem_nhds (by
        change T.transport 0 s ∈ 𝒜.domain i; rwa [T.transport_zero_left s s.2]))
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨δ₀, hδ₀, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨r, hr, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    let δ : ℝ := min δ₀ T.ε
    refine ⟨r, hr, fun s' hs' ↦ ?_⟩
    have hs'_dom : T.curve s' ∈ 𝒜.domain i := by
      have hF_mem : F (0, s') ∈ 𝒜.domain i :=
        hU_sub ⟨hball₁ (Metric.mem_ball_self hδ₀), hball₂ hs'⟩
      change T.transport 0 s' ∈ 𝒜.domain i at hF_mem; rwa [T.transport_zero_left s' s'.2] at hF_mem
    have hev_coord : (fun t ↦ 𝒜.coord i (T.transport t s')) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ 𝒜.coord i (T.transport t s) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hδ₀ T.ε_pos)) (lt_min hδ₀ T.ε_pos)]
        with t ht
      have ht_eps : t ∈ Set.Ioo (-T.ε) T.ε :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have ht_U₁ : t ∈ U₁ := hball₁ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
      have hsub_seg : ∀ u ∈ Set.Icc (min (s : ℝ) s') (max (s : ℝ) s'),
          T.transport t u ∈ 𝒜.domain i := fun u hu ↦ by
        let u' : unitInterval :=
          ⟨u, ⟨(le_min s.2.1 s'.2.1).trans hu.1, hu.2.trans (max_le s.2.2 s'.2.2)⟩⟩
        have hu'_ball : u' ∈ Metric.ball s r := by
          rw [Metric.mem_ball]
          have hdist : dist u' s ≤ dist s' s := by
            change |u - (s : ℝ)| ≤ |(s' : ℝ) - (s : ℝ)|
            rcases le_total (s : ℝ) s' with hss' | hss'
            · rw [min_eq_left hss', max_eq_right hss'] at hu
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hss')]
              linarith [hu.2]
            · rw [min_eq_right hss', max_eq_left hss'] at hu
              rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hss')]
              linarith [hu.1]
          exact hdist.trans_lt hs'
        have hu'_U₂ : u' ∈ U₂ := hball₂ hu'_ball
        exact hU_sub (a := (t, u')) ⟨ht_U₁, hu'_U₂⟩
      have hmvt := mvt_coord_const_of_tangent (𝒜.isOpen_domain i) (𝒜.contMDiffOn_coord i)
        (𝒜.ker_mfderiv_eq i) (T.contMDiffOn_transport t ht_eps) (T.tangent_transport t ht_eps)
        (le_min s.2.1 s'.2.1) min_le_max (max_le s.2.2 s'.2.2) hsub_seg
      rcases le_total (s : ℝ) s' with hss' | hss'
      · simpa [min_eq_left hss', max_eq_right hss'] using hmvt
      · simpa [min_eq_right hss', max_eq_left hss'] using hmvt.symm
    exact ⟨fun ⟨j, hs'j, hj⟩ ↦ ⟨i, hsi, (hchart s' j i hs'j hs'_dom hj).congr hev_coord⟩,
      fun ⟨j, hsj, hj⟩ ↦ ⟨i, hs'_dom, (hchart s j i hsj hsi hj).congr hev_coord.symm⟩⟩
  have hclopen : IsClopen {s : unitInterval | Good s} := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro s hs; obtain ⟨r, hr, hiff⟩ := hlocal s
      exact ⟨r, hr, fun s' hs' hG ↦ hs ((hiff s' hs').mp hG)⟩
    · rw [Metric.isOpen_iff]
      intro s hs; obtain ⟨r, hr, hiff⟩ := hlocal s
      exact ⟨r, hr, fun s' hs' ↦ (hiff s' hs').mpr hs⟩
  have hGood_univ : {s : unitInterval | Good s} = Set.univ := by
    refine (isClopen_iff.mp hclopen).resolve_left fun hemp ↦ ?_
    have h0 : (0 : unitInterval) ∈ ({s | Good s} : Set unitInterval) := hGood0
    rw [hemp] at h0; exact h0
  have hGood1 : Good 1 := by
    change (1 : unitInterval) ∈ ({s | Good s} : Set unitInterval); rw [hGood_univ]; trivial
  -- Step 4: Unpack `Good 1` and apply the real-analytic inverse function theorem.
  obtain ⟨i₁, hi₁_dom, hi₁_anal⟩ := hGood1
  have hcurve1 : T.curve 1 = x₀ := (T.loop_eq_curve (1 : unitInterval)).symm.trans T.loop.target
  have hi₀_trans : AnalyticAt ℝ (fun t ↦ 𝒜.coord i₀ (T.transport t 1)) 0 :=
    hchart 1 i₁ i₀ hi₁_dom (hcurve1.symm ▸ hx₀) hi₁_anal
  let ψ : ℝ → ℝ := 𝒜.coord i₀ ∘ τ.curve
  have hcomp_anal : AnalyticAt ℝ (fun t ↦ ψ (T.holonomy t)) 0 := by
    refine hi₀_trans.congr ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr T.ε_pos) T.ε_pos] with t ht
    change 𝒜.coord i₀ (T.transport t 1) = 𝒜.coord i₀ (τ.curve (T.holonomy t))
    rw [T.transport_one_right t ht]
  have hderiv_ne : deriv ψ 0 ≠ 0 := by
    have hcoord_at : MDifferentiableAt I 𝓘(ℝ, ℝ) (𝒜.coord i₀) (τ.curve 0) := by
      rw [τ.curve_zero]
      exact ((𝒜.contMDiffOn_coord i₀).mdifferentiableOn one_ne_zero x₀ hx₀).mdifferentiableAt
        ((𝒜.isOpen_domain i₀).mem_nhds hx₀)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ 0
        ((mfderiv I 𝓘(ℝ, ℝ) (𝒜.coord i₀) (τ.curve 0)).comp (mfderiv 𝓘(ℝ, ℝ) I τ.curve 0)) :=
      hcoord_at.hasMFDerivAt.comp 0 ((τ.contMDiff_curve.mdifferentiable one_ne_zero) 0).hasMFDerivAt
    let L : ℝ →L[ℝ] ℝ :=
      (mfderiv I 𝓘(ℝ, ℝ) (𝒜.coord i₀) (τ.curve 0)).comp (mfderiv 𝓘(ℝ, ℝ) I τ.curve 0)
    have hfd : HasFDerivAt ψ L 0 := hcomp.hasFDerivAt
    have hd : HasDerivAt ψ (L (1 : ℝ)) 0 := hfd.hasDerivAt
    rw [hd.deriv]
    intro h0
    have hker := 𝒜.ker_mfderiv_eq i₀ x₀ hx₀
    rw [← τ.curve_zero] at hker
    have hmem_dist : Manifold.curveVelocity I τ.curve 0 ∈ 𝓕.distribution (τ.curve 0) := by
      rw [← hker]
      change mfderiv I 𝓘(ℝ, ℝ) (𝒜.coord i₀) (τ.curve 0) (Manifold.curveVelocity I τ.curve 0) = 0
      rw [Manifold.curveVelocity_apply]
      exact h0
    rw [τ.curve_zero] at hmem_dist
    exact τ.transverse hmem_dist
  obtain ⟨g, hg_anal, hg_inv⟩ := analyticAt_localInverse_of_deriv_ne_zero hi₀ hderiv_ne
  have hg_inv' : ∀ᶠ u in 𝓝 (T.holonomy 0), g (ψ u) = u := by rw [T.holonomy_zero]; exact hg_inv
  have hg_hol : (fun t ↦ g (ψ (T.holonomy t))) =ᶠ[𝓝 (0 : ℝ)] T.holonomy :=
    T.continuousAt_holonomy.tendsto.eventually hg_inv'
  have hg0 : AnalyticAt ℝ g (ψ (T.holonomy 0)) := by rw [T.holonomy_zero]; exact hg_anal
  exact (AnalyticAt.comp (g := g) (f := fun t ↦ ψ (T.holonomy t)) hg0 hcomp_anal).congr hg_hol

/-- **Analytic Obstruction to One-Sided Holonomy**: relative to a transverse real-analytic atlas
`𝒜` of `𝓕`, no `𝒜`-analytic transversal `τ` and leaf-tangent holonomy transport `T` along `τ`
can exhibit a one-sided holonomy germ. -/
theorem no_oneSidedHolonomy_of_transverseAnalytic {ι : Type*}
    {𝓕 : TauCeti.Foliation I n M p} (𝒜 : TransverseAnalyticAtlas 𝓕 ι) {x₀ : M}
    {τ : FoliationTransversal 𝓕 x₀} (hτ : 𝒜.IsAnalyticTransversal τ)
    (T : FoliationHolonomyTransport 𝓕 x₀ τ) :
    ¬ IsOneSidedHolonomyGerm T.holonomy :=
  fun h1 ↦ not_analyticAt_zero_of_isOneSidedHolonomyGerm h1 (𝒜.analyticAt_holonomy hτ T)

/-- **Global Compact Exact-Foliation Obstruction**: no compact nonempty boundaryless smooth
manifold admits a `C¹` function `f : M → ℝ` whose differential kernel equals a codimension-one
foliation `𝓕` everywhere. -/
theorem no_exactCodim1Foliation_compact [CompactSpace M] [Nonempty M] [I.Boundaryless]
    (𝓕 : TauCeti.Foliation I n M p) (hcodim : Module.finrank ℝ E = p + 1)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hker : ∀ x : M, LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap = 𝓕.distribution x) :
    False := by
  have : IsManifold I 1 M := IsManifold.of_le (le_add_self : (1 : ℕ∞ω) ≤ n + 1)
  -- Step 1: Attain a global maximum `x₀` of `f` on compact nonempty `M`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  -- Step 2: Pull back `f` to the boundaryless chart at `x₀` to force `mfderiv f x₀ = 0`.
  have hcomp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x₀) ((mfderiv I 𝓘(ℝ, ℝ) f x₀).comp (ContinuousLinearMap.id ℝ E)) := by
    have hf' : HasMFDerivAt I 𝓘(ℝ, ℝ) f ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
        (mfderiv I 𝓘(ℝ, ℝ) f x₀) := by
      rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
      exact (hf.mdifferentiable one_ne_zero x₀).hasMFDerivAt
    exact hf'.comp (extChartAt I x₀ x₀) (TauCeti.hasMFDerivAt_extChartAt_symm_self x₀)
  have hmax : IsMaxOn (f ∘ (extChartAt I x₀).symm) Set.univ (extChartAt I x₀ x₀) := by
    intro z _
    change f ((extChartAt I x₀).symm z) ≤ f ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
    rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
    exact hx₀ (Set.mem_univ _)
  have hzero : mfderiv I 𝓘(ℝ, ℝ) f x₀ = 0 := by
    have hfd := (hmax.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero hcomp.hasFDerivAt
    ext v
    exact DFunLike.congr_fun hfd v
  -- Step 3: Compare dimensions of `𝓕.distribution x₀ = ⊤` (`p` vs `p + 1`).
  have htop : 𝓕.distribution x₀ = ⊤ := by
    rw [← hker x₀, hzero]
    exact LinearMap.ker_zero
  have hfin := congrArg (fun S : Submodule ℝ (TangentSpace I x₀) ↦ Module.finrank ℝ S) htop
  rw [𝓕.finrank_distribution x₀, finrank_top] at hfin
  change p = Module.finrank ℝ E at hfin
  omega

end FoliationHolonomy

/-- Explicit smooth (`C^∞`) Reeb one-sided holonomy germ `t ↦ t + expNegInvGlue (-t)`: equal to
the identity on `[0, ∞)` and strictly greater than `t` on `(-∞, 0)`. -/
def reebOneSidedHolonomy (t : ℝ) : ℝ :=
  t + expNegInvGlue (-t)

/-- `reebOneSidedHolonomy` coincides with the identity on `[0, ∞)`. -/
theorem reebOneSidedHolonomy_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    reebOneSidedHolonomy t = t := by
  unfold reebOneSidedHolonomy
  rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr ht), add_zero]

/-- `reebOneSidedHolonomy` is strictly greater than `t` on `(-∞, 0)`. -/
theorem lt_reebOneSidedHolonomy_of_neg {t : ℝ} (ht : t < 0) :
    t < reebOneSidedHolonomy t := by
  have hpos : 0 < expNegInvGlue (-t) := expNegInvGlue.pos_of_pos (neg_pos.mpr ht)
  unfold reebOneSidedHolonomy
  linarith

/-- `reebOneSidedHolonomy` fixes `0`. -/
@[simp] theorem reebOneSidedHolonomy_zero : reebOneSidedHolonomy 0 = 0 :=
  reebOneSidedHolonomy_of_nonneg le_rfl

/-- Sharp `C^∞` Reeb contrast: `reebOneSidedHolonomy` is globally `C^∞`. -/
@[fun_prop] theorem contDiff_reebOneSidedHolonomy : ContDiff ℝ ∞ reebOneSidedHolonomy :=
  contDiff_id.add (expNegInvGlue.contDiff.comp contDiff_neg)

/-- Sharp `C^∞` Reeb contrast: `reebOneSidedHolonomy` is a one-sided holonomy germ at `0`. -/
theorem isOneSidedHolonomyGerm_reebOneSidedHolonomy :
    IsOneSidedHolonomyGerm reebOneSidedHolonomy := by
  refine Or.inl ⟨1, one_pos, fun t ht ↦ reebOneSidedHolonomy_of_nonneg ht.1, fun δ hδ ↦ ?_⟩
  refine ⟨-(δ / 2), ⟨by linarith, by linarith⟩, ?_⟩
  exact ne_of_gt (lt_reebOneSidedHolonomy_of_neg (by linarith))

/-- Sharp `C^∞` Reeb contrast: `reebOneSidedHolonomy` fails to be real-analytic at `0`. -/
theorem not_analyticAt_zero_reebOneSidedHolonomy : ¬ AnalyticAt ℝ reebOneSidedHolonomy 0 :=
  not_analyticAt_zero_of_isOneSidedHolonomyGerm isOneSidedHolonomyGerm_reebOneSidedHolonomy

private lemma mfderiv_prodFst (x : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).hasMFDerivAt.mfderiv

private lemma exists_injOn_Ioo_of_deriv_ne_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hderiv_ne : deriv φ 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Set.InjOn φ (Set.Ioo (-δ) δ) := by
  have hderiv_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  rcases lt_or_gt_of_ne hderiv_ne with hlt | hgt
  · have hev : ∀ᶠ y in 𝓝 (0 : ℝ), deriv φ y < 0 :=
      hderiv_cont.continuousAt.eventually_lt continuousAt_const hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, (strictAntiOn_of_deriv_neg (convex_Ioo (-δ) δ) hφ.continuous.continuousOn
      fun y hy ↦ hball ?_).injOn⟩
    rw [interior_Ioo] at hy
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hy
  · have hev : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < deriv φ y :=
      continuousAt_const.eventually_lt hderiv_cont.continuousAt hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, (strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) hφ.continuous.continuousOn
      fun y hy ↦ hball ?_).injOn⟩
    rw [interior_Ioo] at hy
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hy

/-- The vertical line subspace `{0} × ℝ ⊆ ℝ × ℝ`. -/
def verticalLineSubspace : Submodule ℝ (ℝ × ℝ) :=
  LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)

/-- Membership characterization for `verticalLineSubspace`. -/
@[simp] theorem mem_verticalLineSubspace_iff (v : ℝ × ℝ) :
    v ∈ verticalLineSubspace ↔ v.1 = 0 :=
  Iff.rfl

/-- `verticalLineSubspace` has dimension `1`. -/
theorem finrank_verticalLineSubspace : Module.finrank ℝ verticalLineSubspace = 1 := by
  have hlin : verticalLineSubspace ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1.2
      invFun := fun y ↦ ⟨(0, y), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
        change x = 0 at hx
        subst hx; rfl
      right_inv := fun _ ↦ rfl }
  rw [hlin.finrank_eq, Module.finrank_self]

/-- The product foliation of `ℝ × ℝ` by vertical lines `{x} × ℝ`, constructed via
`TauCeti.Foliation.ofSubmodule`. -/
def verticalLineFoliation :
    TauCeti.Foliation 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) (Module.finrank ℝ verticalLineSubspace) :=
  TauCeti.Foliation.ofSubmodule verticalLineSubspace (by simp)

/-- Distribution of `verticalLineFoliation` at every point equals `verticalLineSubspace`. -/
@[simp] theorem verticalLineFoliation_distribution (x : ℝ × ℝ) :
    verticalLineFoliation.distribution x = verticalLineSubspace :=
  TauCeti.Foliation.ofSubmodule_distribution verticalLineSubspace (by simp) x

/-- Leaf equivalence for `verticalLineFoliation`: points lie on the same leaf iff their first
coordinates coincide. -/
@[simp] theorem verticalLineFoliation_sameLeaf_iff (x y : ℝ × ℝ) :
    verticalLineFoliation.SameLeaf x y ↔ y.1 = x.1 := by
  change (TauCeti.Foliation.ofSubmodule verticalLineSubspace (by simp)).SameLeaf x y ↔ _
  rw [TauCeti.Foliation.sameLeaf_ofSubmodule_iff, mem_verticalLineSubspace_iff]
  exact sub_eq_zero

/-- Codimension-one verification for `verticalLineFoliation` on `ℝ × ℝ`. -/
theorem finrank_prod_eq_verticalLine_add_one :
    Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ verticalLineSubspace + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_verticalLineSubspace]

/-- Non-compact contrast to `no_exactCodim1Foliation_compact`: on non-compact `ℝ × ℝ`, the
differential kernel of `Prod.fst` equals `verticalLineFoliation.distribution` everywhere. -/
theorem verticalLineFoliation_exact_noncompact (x : ℝ × ℝ) :
    LinearMap.ker (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst x).toLinearMap =
      verticalLineFoliation.distribution x := by
  rw [verticalLineFoliation_distribution, mfderiv_prodFst]
  rfl

/-- Concrete horizontal `C¹` transversal `t ↦ (x₀.1 + t, x₀.2)` through `x₀` for
`verticalLineFoliation`. -/
def verticalLineTransversal (x₀ : ℝ × ℝ) :
    FoliationTransversal verticalLineFoliation x₀ where
  curve := fun t ↦ (x₀.1 + t, x₀.2)
  contMDiff_curve :=
    ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff.of_le le_top
  curve_zero := by simp
  transverse := by
    have hd : HasDerivAt (fun t : ℝ ↦ (x₀.1 + t, x₀.2)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add x₀.1).prodMk (hasDerivAt_const 0 x₀.2)
    have hvel : Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (x₀.1 + t, x₀.2)) 0 = (1, 0) := by
      rw [Manifold.curveVelocity_eq_deriv, hd.deriv]
    intro hmem
    rw [verticalLineFoliation_distribution] at hmem
    have hmem' : (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (x₀.1 + t, x₀.2)) 0 : ℝ × ℝ) ∈
        verticalLineSubspace := hmem
    rw [hvel] at hmem'
    change ((1 : ℝ), (0 : ℝ)) ∈ verticalLineSubspace at hmem'
    rw [mem_verticalLineSubspace_iff] at hmem'
    exact one_ne_zero hmem'

/-- Concrete leaf-tangent holonomy transport witness for the constant loop at `x₀` along
`verticalLineTransversal x₀` in `verticalLineFoliation`. -/
def verticalLineConstTransport (x₀ : ℝ × ℝ) :
    FoliationHolonomyTransport verticalLineFoliation x₀ (verticalLineTransversal x₀) where
  loop := Path.refl x₀
  curve := fun _ ↦ x₀
  contMDiffOn_curve := contMDiffOn_const
  tangent_curve := fun _ _ ↦ by
    rw [Manifold.curveVelocityWithin_const]
    exact Submodule.zero_mem _
  loop_eq_curve := fun _ ↦ rfl
  ε := 1
  ε_pos := one_pos
  holonomy := id
  holonomy_zero := rfl
  continuousAt_holonomy := continuousAt_id
  transport := fun t _ ↦ (verticalLineTransversal x₀).curve t
  continuousOn_transport :=
    ((verticalLineTransversal x₀).contMDiff_curve.continuous.comp continuous_fst).continuousOn
  contMDiffOn_transport := fun _ _ ↦ contMDiffOn_const
  tangent_transport := fun _ _ _ _ ↦ by
    rw [Manifold.curveVelocityWithin_const]
    exact Submodule.zero_mem _
  transport_zero_right := fun _ _ ↦ rfl
  transport_one_right := fun _ _ ↦ rfl
  transport_zero_left := fun _ _ ↦ (verticalLineTransversal x₀).curve_zero

/-- **Holonomy rigidity on the vertical foliation of `ℝ × ℝ`**: for every `x₀ : ℝ × ℝ`, every
`C¹` transversal `τ : FoliationTransversal verticalLineFoliation x₀`, and every
`FoliationHolonomyTransport` `T` along `τ`, leaf-tangent transport forces
`T.holonomy =ᶠ[𝓝 0] id`. -/
theorem verticalLineFoliation_holonomy_eventuallyEq_id (x₀ : ℝ × ℝ)
    (τ : FoliationTransversal verticalLineFoliation x₀)
    (T : FoliationHolonomyTransport verticalLineFoliation x₀ τ) :
    T.holonomy =ᶠ[𝓝 (0 : ℝ)] id := by
  -- Step 1: Project `τ` to the transverse coordinate `φ t = (τ.curve t).1` and check `φ' 0 ≠ 0`.
  let φ : ℝ → ℝ := fun t ↦ (τ.curve t).1
  have hcurve_cd : ContDiff ℝ 1 τ.curve := τ.contMDiff_curve.contDiff
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_fst.comp hcurve_cd
  have hderiv_ne : deriv φ 0 ≠ 0 := by
    have hd_curve : HasDerivAt τ.curve (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) τ.curve 0) 0 := by
      rw [Manifold.curveVelocity_eq_deriv]
      exact (hcurve_cd.differentiable one_ne_zero 0).hasDerivAt
    have hd_φ : HasDerivAt φ (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ) τ.curve 0).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_curve
    rw [hd_φ.deriv]
    intro h0
    apply τ.transverse
    rw [verticalLineFoliation_distribution]
    exact (mem_verticalLineSubspace_iff _).mpr h0
  -- Step 2: Obtain local injectivity of `φ` on `(-δ, δ)` and combine with leafwise transport.
  obtain ⟨δ, hδ, hφ_inj⟩ := exists_injOn_Ioo_of_deriv_ne_zero hφ_cd hderiv_ne
  have hIoo_δ : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hIoo_ε : Set.Ioo (-T.ε) T.ε ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr T.ε_pos) T.ε_pos
  have hhol_mem : T.holonomy ⁻¹' Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := by
    refine T.continuousAt_holonomy.preimage_mem_nhds ?_
    rwa [T.holonomy_zero]
  filter_upwards [hIoo_ε, hIoo_δ, hhol_mem] with t ht_ε ht_δ hht_δ
  have hsl := T.sameLeaf_transversal t ht_ε
  rw [verticalLineFoliation_sameLeaf_iff] at hsl
  exact hφ_inj hht_δ ht_δ hsl

/-- Canonical single-chart transverse real-analytic atlas on `verticalLineFoliation` given by the
first coordinate projection `Prod.fst : ℝ × ℝ → ℝ`. -/
def verticalLineAnalyticAtlas : TransverseAnalyticAtlas verticalLineFoliation Unit where
  domain _ := Set.univ
  isOpen_domain _ := isOpen_univ
  iUnion_domain := by ext; simp
  coord _ := Prod.fst
  contMDiffOn_coord _ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.of_le
      (by decide : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn
  mfderiv_ne_zero _ x _ := by
    rw [mfderiv_prodFst]
    intro h0
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L ((1 : ℝ), (0 : ℝ))) h0
    change (1 : ℝ) = (0 : ℝ) at h1
    exact one_ne_zero h1
  ker_mfderiv_eq _ x _ := verticalLineFoliation_exact_noncompact x
  transition_analytic _ _ x _ := ⟨id, analyticAt_id, Eventually.of_forall fun _ ↦ rfl⟩

/-- Positive producer witness: `verticalLineFoliation` on `ℝ × ℝ` admits a transverse real-analytic
foliation atlas. -/
theorem isTransverselyAnalyticFoliation_verticalLineFoliation :
    IsTransverselyAnalyticFoliation verticalLineFoliation :=
  verticalLineAnalyticAtlas.isTransverselyAnalyticFoliation

/-- `verticalLineTransversal x₀` is a transversely real-analytic transversal relative to
`verticalLineAnalyticAtlas`. -/
theorem isAnalyticTransversal_verticalLineTransversal (x₀ : ℝ × ℝ) :
    verticalLineAnalyticAtlas.IsAnalyticTransversal (verticalLineTransversal x₀) := by
  refine ⟨(), Set.mem_univ x₀, ?_⟩
  change AnalyticAt ℝ (fun t : ℝ ↦ x₀.1 + t) 0
  exact analyticAt_const.add analyticAt_id

/-- Non-analytic `C^∞` reparametrization witness: `t ↦ (x₀.1 + reebOneSidedHolonomy t, x₀.2)`
is a valid `C^∞` `FoliationTransversal` of `verticalLineFoliation`, yet is not transversely
real-analytic relative to `verticalLineAnalyticAtlas`. -/
def reebReparamVerticalTransversal (x₀ : ℝ × ℝ) :
    FoliationTransversal verticalLineFoliation x₀ where
  curve := fun t ↦ (x₀.1 + reebOneSidedHolonomy t, x₀.2)
  contMDiff_curve :=
    ((contDiff_const.add contDiff_reebOneSidedHolonomy).prodMk contDiff_const).contMDiff.of_le
      (by decide : (1 : ℕ∞ω) ≤ ∞)
  curve_zero := by simp
  transverse := by
    have hconst_one : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    have hreeb_within : HasDerivWithinAt reebOneSidedHolonomy 1 (Set.Ici (0 : ℝ)) 0 :=
      hconst_one.congr (fun t ht ↦ reebOneSidedHolonomy_of_nonneg ht) reebOneSidedHolonomy_zero
    have hreeb_diff : DifferentiableAt ℝ reebOneSidedHolonomy 0 :=
      contDiff_reebOneSidedHolonomy.differentiable (by simp) 0
    have hderiv_reeb : deriv reebOneSidedHolonomy 0 = 1 :=
      (hreeb_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hreeb_within.derivWithin (uniqueDiffWithinAt_Ici 0))
    have hderiv_curve :
        HasDerivAt (fun t ↦ (x₀.1 + reebOneSidedHolonomy t, x₀.2)) (1, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x₀.1 + reebOneSidedHolonomy t) (0 + 1) 0 :=
        (hasDerivAt_const 0 x₀.1).add (hderiv_reeb ▸ hreeb_diff.hasDerivAt)
      rw [zero_add] at h1
      exact h1.prodMk (hasDerivAt_const 0 x₀.2)
    have hvel : Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ)
        (fun t ↦ (x₀.1 + reebOneSidedHolonomy t, x₀.2)) 0 = (1, 0) := by
      rw [Manifold.curveVelocity_eq_deriv, hderiv_curve.deriv]
    intro hmem
    rw [verticalLineFoliation_distribution] at hmem
    have hmem' : (Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ)
        (fun t ↦ (x₀.1 + reebOneSidedHolonomy t, x₀.2)) 0 : ℝ × ℝ) ∈ verticalLineSubspace :=
      hmem
    rw [hvel] at hmem'
    change ((1 : ℝ), (0 : ℝ)) ∈ verticalLineSubspace at hmem'
    rw [mem_verticalLineSubspace_iff] at hmem'
    exact one_ne_zero hmem'

/-- `reebReparamVerticalTransversal x₀` is not `verticalLineAnalyticAtlas`-analytic at `0`,
illustrating why transverse real-analyticity must be tested only on atlas-analytic transversals. -/
theorem not_isAnalyticTransversal_reebReparamVerticalTransversal (x₀ : ℝ × ℝ) :
    ¬ verticalLineAnalyticAtlas.IsAnalyticTransversal (reebReparamVerticalTransversal x₀) := by
  rintro ⟨_, _, hanal⟩
  dsimp [verticalLineAnalyticAtlas, reebReparamVerticalTransversal] at hanal
  apply not_analyticAt_zero_reebOneSidedHolonomy
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ (x₀.1 + reebOneSidedHolonomy t) - x₀.1) 0 :=
    hanal.sub analyticAt_const
  simpa [add_sub_cancel_left] using hsub

/-- No leaf-tangent holonomy transport on `verticalLineFoliation` exhibits a one-sided holonomy
germ. -/
theorem not_isOneSidedHolonomyGerm_verticalLineFoliation (x₀ : ℝ × ℝ)
    (τ : FoliationTransversal verticalLineFoliation x₀)
    (T : FoliationHolonomyTransport verticalLineFoliation x₀ τ) :
    ¬ IsOneSidedHolonomyGerm T.holonomy :=
  fun h1 ↦ not_analyticAt_zero_of_isOneSidedHolonomyGerm h1
    (analyticAt_id.congr (verticalLineFoliation_holonomy_eventuallyEq_id x₀ τ T).symm)

end Haefliger

/-! ### 2. Basic Cohomology of Foliations -/

section HorizontalForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I (n + 1) M] {p : ℕ}

/-- A smooth `k`-form `φ` is *horizontal* for a foliation `𝓕` if contracting with any tangent
vector in `𝓕.distribution x` annihilates `φ` (vacuously true for `k = 0`). -/
def IsHorizontalForm (𝓕 : TauCeti.Foliation I n M p) :
    ∀ {k : ℕ}, SmoothForm I M ℝ k → Prop
  | 0, _ => True
  | _ + 1, φ =>
      ∀ (x : M) (v : TangentSpace I x), v ∈ 𝓕.distribution x →
        ∀ w, φ.1 x (Matrix.vecCons v w) = 0

/-- Every smooth 0-form is horizontal. -/
@[simp] theorem isHorizontalForm_zero (𝓕 : TauCeti.Foliation I n M p)
    (φ : SmoothForm I M ℝ 0) : IsHorizontalForm 𝓕 φ :=
  trivial

/-- Characterization of horizontality in positive degree `k + 1`. -/
theorem isHorizontalForm_succ_iff (𝓕 : TauCeti.Foliation I n M p) {k : ℕ}
    (φ : SmoothForm I M ℝ (k + 1)) :
    IsHorizontalForm 𝓕 φ ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ 𝓕.distribution x →
        ∀ w : Fin k → TangentSpace I x, φ.1 x (Matrix.vecCons v w) = 0 :=
  Iff.rfl

/-- The zero `k`-form is horizontal. -/
@[simp] theorem isHorizontalForm_zero_form (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    IsHorizontalForm 𝓕 (0 : SmoothForm I M ℝ k) := by
  cases k with
  | zero => trivial
  | succ m =>
    intro x v _ w
    simp

/-- Sum of horizontal `k`-forms is horizontal. -/
theorem IsHorizontalForm.add {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ η : SmoothForm I M ℝ k} (hφ : IsHorizontalForm 𝓕 φ) (hη : IsHorizontalForm 𝓕 η) :
    IsHorizontalForm 𝓕 (φ + η) := by
  cases k with
  | zero => trivial
  | succ m =>
    intro x v hv w
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hφ x v hv w, hη x v hv w, add_zero]

/-- Scalar multiple of a horizontal `k`-form is horizontal. -/
theorem IsHorizontalForm.smul {𝓕 : TauCeti.Foliation I n M p} {k : ℕ} (c : ℝ)
    {φ : SmoothForm I M ℝ k} (hφ : IsHorizontalForm 𝓕 φ) :
    IsHorizontalForm 𝓕 (c • φ) := by
  cases k with
  | zero => trivial
  | succ m =>
    intro x v hv w
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      hφ x v hv w, smul_zero]

/-- Interior contraction of a horizontal `(k + 1)`-form with any tangent vector field vanishes. -/
theorem IsHorizontalForm.interior_eq_zero {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ (k + 1)} (hφ : IsHorizontalForm 𝓕 φ)
    {V : (x : M) → TangentSpace I x} (hVtan : ∀ x, V x ∈ 𝓕.distribution x) :
    RoughForm.interior V φ.1 = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  rw [RoughForm.interior_apply]
  exact hφ x (V x) (hVtan x) w

end HorizontalForms

section BasicCohomology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [IsManifold I (n + 1) M] {p : ℕ}

/-- A smooth `k`-form `φ` is *basic* for a foliation `𝓕` if both `φ` and its exterior derivative
`mextDerivₗ I k φ` are horizontal for `𝓕`. By Cartan's magic formula this is equivalent to
horizontality together with invariance under the Lie derivative along all smooth vector fields
tangent to `𝓕`. -/
def IsBasicForm (𝓕 : TauCeti.Foliation I n M p) {k : ℕ} (φ : SmoothForm I M ℝ k) : Prop :=
  IsHorizontalForm 𝓕 φ ∧ IsHorizontalForm 𝓕 (mextDerivₗ I k φ)

/-- Definitional characterization of `IsBasicForm`. -/
theorem isBasicForm_iff (𝓕 : TauCeti.Foliation I n M p) {k : ℕ}
    (φ : SmoothForm I M ℝ k) :
    IsBasicForm 𝓕 φ ↔ IsHorizontalForm 𝓕 φ ∧ IsHorizontalForm 𝓕 (mextDerivₗ I k φ) :=
  Iff.rfl

/-- Every basic form is horizontal. -/
theorem IsBasicForm.isHorizontalForm {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : IsBasicForm 𝓕 φ) :
    IsHorizontalForm 𝓕 φ :=
  hφ.1

/-- The exterior derivative of a basic form is horizontal. -/
theorem IsBasicForm.isHorizontalForm_mextDerivₗ {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : IsBasicForm 𝓕 φ) :
    IsHorizontalForm 𝓕 (mextDerivₗ I k φ) :=
  hφ.2

/-- Characterization of basic 0-forms: `mextDeriv f.1` vanishes on `𝓕.distribution`. -/
theorem isBasicForm_zero_iff (𝓕 : TauCeti.Foliation I n M p) (f : SmoothForm I M ℝ 0) :
    IsBasicForm 𝓕 f ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ 𝓕.distribution x → mextDeriv f.1 x ![v] = 0 := by
  constructor
  · intro hf x v hv
    have h := hf.2 x v hv Fin.elim0
    rw [mextDerivₗ_apply] at h
    convert h using 2
    ext i; fin_cases i; rfl
  · intro h
    refine ⟨trivial, fun x v hv w ↦ ?_⟩
    rw [mextDerivₗ_apply]
    have hw : Matrix.vecCons v w = ![v] := by ext i; fin_cases i; rfl
    rw [hw]
    exact h x v hv

/-- Interior product of a basic `(k + 1)`-form with any tangent vector field vanishes. -/
theorem IsBasicForm.interior_eq_zero {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ (k + 1)} (hφ : IsBasicForm 𝓕 φ)
    {V : (x : M) → TangentSpace I x} (hVtan : ∀ x, V x ∈ 𝓕.distribution x) :
    RoughForm.interior V φ.1 = 0 :=
  hφ.1.interior_eq_zero hVtan

/-- Lie derivative of a basic `k`-form along any differentiable vector field tangent to `𝓕`
vanishes, via Cartan's magic formula. -/
theorem IsBasicForm.mlieDerivForm_eq_zero {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : IsBasicForm 𝓕 φ)
    {V : (x : M) → TangentSpace I x}
    (hV : MDifferentiable I I.tangent (fun y ↦ (V y : TangentBundle I M)))
    (hVtan : ∀ x, V x ∈ 𝓕.distribution x) :
    mlieDerivForm V φ.1 = 0 := by
  have hd : RoughForm.interior V (mextDeriv φ.1) = 0 := by
    have h := hφ.2.interior_eq_zero hVtan
    simpa [mextDerivₗ_apply] using h
  cases k with
  | zero =>
    rw [mlieDerivForm_eq_interior_mextDeriv, hd]
  | succ m =>
    rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hV, hd,
      hφ.1.interior_eq_zero hVtan, mextDeriv_zero, add_zero]

/-- Converse Cartan characterization: if every tangent vector in `𝓕.distribution x` extends to a
differentiable tangent vector field `V`, then any smooth form annihilated by interior product and
Lie derivative along all differentiable tangent vector fields is basic. -/
theorem isBasicForm_of_interior_and_mlieDerivForm_eq_zero {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k}
    (hext : ∀ (x : M) (v : TangentSpace I x), v ∈ 𝓕.distribution x →
      ∃ V : (y : M) → TangentSpace I y,
        MDifferentiable I I.tangent (fun y ↦ (V y : TangentBundle I M)) ∧
          (∀ y, V y ∈ 𝓕.distribution y) ∧ V x = v)
    (hhor : match k, φ with
      | 0, _ => True
      | _ + 1, φ =>
          ∀ (V : (y : M) → TangentSpace I y),
            MDifferentiable I I.tangent (fun y ↦ (V y : TangentBundle I M)) →
              (∀ y, V y ∈ 𝓕.distribution y) → RoughForm.interior V φ.1 = 0)
    (hlie : ∀ (V : (y : M) → TangentSpace I y),
      MDifferentiable I I.tangent (fun y ↦ (V y : TangentBundle I M)) →
        (∀ y, V y ∈ 𝓕.distribution y) → mlieDerivForm V φ.1 = 0) :
    IsBasicForm 𝓕 φ := by
  cases k with
  | zero =>
    refine ⟨trivial, fun x v hv w ↦ ?_⟩
    obtain ⟨V, hV, hVtan, hVx⟩ := hext x v hv
    have hL := hlie V hV hVtan
    rw [mlieDerivForm_eq_interior_mextDeriv] at hL
    have hev := congrArg (fun η : RoughForm I M ℝ 0 ↦ η x w) hL
    rw [RoughForm.interior_apply, hVx] at hev
    rw [mextDerivₗ_apply]
    simpa using hev
  | succ m =>
    refine ⟨fun x v hv w ↦ ?_, fun x v hv w ↦ ?_⟩
    · obtain ⟨V, hV, hVtan, hVx⟩ := hext x v hv
      have hi := congrArg (fun η : RoughForm I M ℝ m ↦ η x w) (hhor V hV hVtan)
      rw [RoughForm.interior_apply, hVx] at hi
      simpa using hi
    · obtain ⟨V, hV, hVtan, hVx⟩ := hext x v hv
      have hL := hlie V hV hVtan
      rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hV, hhor V hV hVtan,
        mextDeriv_zero, add_zero] at hL
      have hev := congrArg (fun η : RoughForm I M ℝ (m + 1) ↦ η x w) hL
      rw [RoughForm.interior_apply, hVx] at hev
      rw [mextDerivₗ_apply]
      simpa using hev

/-- The real vector space `Ω^k_B(M, 𝓕)` of basic `k`-forms of a foliation `𝓕`. -/
def basicForms (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    Submodule ℝ (SmoothForm I M ℝ k) where
  carrier := {φ | IsBasicForm 𝓕 φ}
  zero_mem' := by
    refine ⟨isHorizontalForm_zero_form 𝓕 k, ?_⟩
    rw [map_zero]
    exact isHorizontalForm_zero_form 𝓕 (k + 1)
  add_mem' := fun hφ hη ↦ by
    refine ⟨hφ.1.add hη.1, ?_⟩
    rw [map_add]
    exact hφ.2.add hη.2
  smul_mem' := fun c _ hφ ↦ by
    refine ⟨hφ.1.smul c, ?_⟩
    rw [map_smul]
    exact hφ.2.smul c

/-- Membership characterization for `basicForms 𝓕 k`. -/
@[simp] theorem mem_basicForms_iff (𝓕 : TauCeti.Foliation I n M p) {k : ℕ}
    (φ : SmoothForm I M ℝ k) :
    φ ∈ basicForms 𝓕 k ↔ IsBasicForm 𝓕 φ :=
  Iff.rfl

/-- The exterior derivative sends basic `k`-forms to basic `(k + 1)`-forms, because `d² = 0`. -/
theorem IsBasicForm.mextDerivₗ_basic {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : IsBasicForm 𝓕 φ) :
    IsBasicForm 𝓕 (TauCeti.mextDerivₗ I k φ) := by
  refine ⟨hφ.2, ?_⟩
  have hdd : TauCeti.mextDerivₗ I (k + 1) (TauCeti.mextDerivₗ I k φ) = 0 :=
    congrArg (fun L : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 2) ↦ L φ)
      (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) k)
  rw [hdd]
  exact isHorizontalForm_zero_form 𝓕 (k + 2)

/-- The basic exterior derivative `d_B : Ω^k_B(M, 𝓕) →ₗ[ℝ] Ω^{k+1}_B(M, 𝓕)`. -/
def basicExtDeriv (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    basicForms 𝓕 k →ₗ[ℝ] basicForms 𝓕 (k + 1) where
  toFun φ := ⟨TauCeti.mextDerivₗ I k φ.1, φ.2.mextDerivₗ_basic⟩
  map_add' _ _ := Subtype.ext (map_add (TauCeti.mextDerivₗ I k) _ _)
  map_smul' c _ := Subtype.ext (map_smul (TauCeti.mextDerivₗ I k) c _)

/-- Underlying smooth form of `basicExtDeriv 𝓕 k φ`. -/
@[simp] theorem coe_basicExtDeriv (𝓕 : TauCeti.Foliation I n M p) (k : ℕ)
    (φ : basicForms 𝓕 k) :
    (basicExtDeriv 𝓕 k φ : SmoothForm I M ℝ (k + 1)) = TauCeti.mextDerivₗ I k φ.1 := by
  rfl

/-- The basic differential squares to zero: `d_B ∘ d_B = 0`. -/
theorem basicExtDeriv_comp_basicExtDeriv (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    (basicExtDeriv 𝓕 (k + 1)).comp (basicExtDeriv 𝓕 k) = 0 := by
  ext φ x v
  have h0 : TauCeti.mextDerivₗ I (k + 1) (TauCeti.mextDerivₗ I k φ.1) = 0 :=
    congrArg (fun L : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 2) ↦ L φ.1)
      (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) k)
  change (TauCeti.mextDerivₗ I (k + 1) (TauCeti.mextDerivₗ I k φ.1)).1 x v = 0
  rw [h0]; rfl

/-- The submodule `Z^k_B(M, 𝓕)` of closed basic `k`-forms in `SmoothForm I M ℝ k`. -/
def basicClosedForms (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    Submodule ℝ (SmoothForm I M ℝ k) :=
  basicForms 𝓕 k ⊓ closedForms I M k

/-- Membership characterization for `basicClosedForms 𝓕 k`. -/
theorem mem_basicClosedForms_iff (𝓕 : TauCeti.Foliation I n M p) (k : ℕ)
    (φ : SmoothForm I M ℝ k) :
    φ ∈ basicClosedForms 𝓕 k ↔ IsBasicForm 𝓕 φ ∧ TauCeti.mextDerivₗ I k φ = 0 := by
  simp only [basicClosedForms, Submodule.mem_inf, mem_basicForms_iff,
    mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- Every closed basic form is a basic form. -/
theorem isBasicForm_of_mem_basicClosedForms {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ basicClosedForms 𝓕 k) :
    IsBasicForm 𝓕 φ :=
  ((mem_basicClosedForms_iff 𝓕 k φ).mp hφ).1

/-- Every closed basic form is a closed smooth form in `closedForms I M k`. -/
theorem mem_closedForms_of_mem_basicClosedForms {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ basicClosedForms 𝓕 k) :
    φ ∈ closedForms I M k :=
  (mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mpr ((mem_basicClosedForms_iff 𝓕 k φ).mp hφ).2

/-- The submodule `B^k_B(M, 𝓕)` of exact basic `k`-forms in `SmoothForm I M ℝ k`. -/
def basicExactForms (𝓕 : TauCeti.Foliation I n M p) :
    (k : ℕ) → Submodule ℝ (SmoothForm I M ℝ k)
  | 0 => ⊥
  | k + 1 => (basicForms 𝓕 k).map (TauCeti.mextDerivₗ I k)

/-- Exact basic 0-forms are trivial. -/
@[simp] theorem basicExactForms_zero (𝓕 : TauCeti.Foliation I n M p) :
    basicExactForms 𝓕 0 = ⊥ := by
  rfl

/-- Exact basic `(k + 1)`-forms are the image of basic `k`-forms under `mextDerivₗ I k`. -/
@[simp] theorem basicExactForms_succ (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    basicExactForms 𝓕 (k + 1) = (basicForms 𝓕 k).map (TauCeti.mextDerivₗ I k) := by
  rfl

/-- Every exact basic `k`-form is closed: `B^k_B(M, 𝓕) ≤ Z^k_B(M, 𝓕)`. -/
theorem basicExactForms_le_basicClosedForms (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    basicExactForms 𝓕 k ≤ basicClosedForms 𝓕 k := by
  cases k with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨η, hη, rfl⟩
    rw [mem_basicClosedForms_iff]
    refine ⟨((mem_basicForms_iff 𝓕 η).mp hη).mextDerivₗ_basic, ?_⟩
    exact congrArg (fun L : SmoothForm I M ℝ m →ₗ[ℝ] SmoothForm I M ℝ (m + 2) ↦ L η)
      (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) m)

/-- Every exact basic `k`-form is exact in the ambient de Rham complex. -/
theorem mem_exactForms_of_mem_basicExactForms {𝓕 : TauCeti.Foliation I n M p} {k : ℕ}
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ basicExactForms 𝓕 k) :
    φ ∈ exactForms I M k := by
  cases k with
  | zero =>
    rw [basicExactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨η, -, rfl⟩ := hφ
    rw [exactForms_succ]
    exact ⟨η, rfl⟩

/-- The `k`-th basic cohomology `H^k_B(M, 𝓕) = Z^k_B(M, 𝓕) / B^k_B(M, 𝓕)` of a foliation `𝓕`. -/
@[expose] def BasicCohomology (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) : Type _ :=
  basicClosedForms 𝓕 k ⧸ (basicExactForms 𝓕 k).comap (basicClosedForms 𝓕 k).subtype

/-- Additive commutative group structure on `BasicCohomology 𝓕 k`. -/
instance instAddCommGroupBasicCohomology (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    AddCommGroup (BasicCohomology 𝓕 k) :=
  Submodule.Quotient.addCommGroup _

/-- Real vector space structure on `BasicCohomology 𝓕 k`. -/
instance instModuleBasicCohomology (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    Module ℝ (BasicCohomology 𝓕 k) :=
  Submodule.Quotient.module _

/-- Canonical quotient map sending a closed basic `k`-form to its basic cohomology class. -/
def BasicCohomology.mk (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    basicClosedForms 𝓕 k →ₗ[ℝ] BasicCohomology 𝓕 k :=
  Submodule.mkQ _

/-- Surjectivity of `BasicCohomology.mk`. -/
theorem BasicCohomology.mk_surjective (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    Function.Surjective (BasicCohomology.mk 𝓕 k) :=
  Submodule.mkQ_surjective _

/-- A closed basic `k`-form has zero basic cohomology class iff it is basic-exact. -/
@[simp] theorem BasicCohomology.mk_eq_zero_iff (𝓕 : TauCeti.Foliation I n M p) (k : ℕ)
    (φ : basicClosedForms 𝓕 k) :
    BasicCohomology.mk 𝓕 k φ = 0 ↔ φ.1 ∈ basicExactForms 𝓕 k := by
  change Submodule.Quotient.mk φ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

private def basicClosedToClosedLinearMap (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    basicClosedForms 𝓕 k →ₗ[ℝ] closedForms I M k where
  toFun φ := ⟨φ.1, mem_closedForms_of_mem_basicClosedForms φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical homomorphism `H^k_B(M, 𝓕) →ₗ[ℝ] H^k_dR(M)` from basic cohomology to de Rham
cohomology induced by the inclusion of basic closed forms into closed forms. -/
def basicCohomologyToDeRham (𝓕 : TauCeti.Foliation I n M p) (k : ℕ) :
    BasicCohomology 𝓕 k →ₗ[ℝ] deRhamCohomology I M k :=
  Submodule.liftQ
    ((basicExactForms 𝓕 k).comap (basicClosedForms 𝓕 k).subtype)
    ((deRhamCohomology.mk I k).comp (basicClosedToClosedLinearMap 𝓕 k))
    (fun φ hφ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact (deRhamCohomology.mk_eq_zero_iff I k _).mpr
        (mem_exactForms_of_mem_basicExactForms hφ))

/-- Action of `basicCohomologyToDeRham` on cohomology classes represented by closed basic forms. -/
@[simp] theorem basicCohomologyToDeRham_mk (𝓕 : TauCeti.Foliation I n M p) (k : ℕ)
    (φ : basicClosedForms 𝓕 k) :
    basicCohomologyToDeRham 𝓕 k (BasicCohomology.mk 𝓕 k φ) =
      deRhamCohomology.mk I k ⟨φ.1, mem_closedForms_of_mem_basicClosedForms φ.2⟩ := by
  rfl

private lemma smoothForm_zero_mdifferentiable_eval (f : SmoothForm I M ℝ 0) :
    MDifferentiable I 𝓘(ℝ, ℝ) (fun x : M ↦ f.1 x Fin.elim0) := fun x ↦ by
  have h := f.mdifferentiableAt_apply_vectorField (V := fun i _ ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) (x := x)
  have heq : (fun y : M ↦ f.1 y (fun i : Fin 0 ↦ Fin.elim0 i)) =
      fun y : M ↦ f.1 y Fin.elim0 := by
    funext y; congr 1
  rwa [heq] at h

/-- Every basic 0-form is constant along each leaf of `𝓕`. -/
theorem isBasicForm_zero_const_on_leaf {𝓕 : TauCeti.Foliation I n M p}
    {f : SmoothForm I M ℝ 0} (hf : IsBasicForm 𝓕 f) {x y : M} (hxy : 𝓕.SameLeaf x y) :
    f.1 x Fin.elim0 = f.1 y Fin.elim0 := by
  -- Step 1: Extract the underlying scalar function `f₀` and reduce by leaf-relation induction.
  let f₀ : M → ℝ := fun z ↦ f.1 z Fin.elim0
  have hf₀_diff : MDifferentiable I 𝓘(ℝ, ℝ) f₀ := smoothForm_zero_mdifferentiable_eval f
  have hf₀_cont : Continuous f₀ := hf₀_diff.continuous
  have hf_eq : f.1 = RoughForm.ofFunction I f₀ := by
    funext z; apply ContinuousAlternatingMap.ext; intro u
    rw [RoughForm.ofFunction_apply]
    congr 1; ext i; exact Fin.elim0 i
  have hbasic := (isBasicForm_zero_iff 𝓕 f).mp hf
  refine hxy.induction_on (motive := fun a b ↦ f₀ a = f₀ b)
    (fun a b hab ↦ ?_) (fun _ ↦ rfl) (fun _ _ _ h ↦ h.symm)
    (fun _ _ _ _ _ h1 h2 ↦ h1.trans h2)
  -- Step 2: Show `(f₀ ∘ γ)' = 0` on `(0, 1)` for a `C¹` leaf-tangent curve `γ`, then apply MVT.
  obtain ⟨γ, hγ, htan, hγ0, hγ1⟩ := 𝓕.joinedByTangentCurve_iff.mp hab
  let g : ℝ → ℝ := f₀ ∘ γ
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hf₀_cont.comp_continuousOn hγ.continuousOn
  have hg_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
    have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Set.Icc 0 1) t :=
      hγ.mdifferentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)
    have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_mdiff.mdifferentiableAt hIcc_nhds
    have hvel_eq : Manifold.curveVelocityWithin I γ (Set.Icc 0 1) t =
        Manifold.curveVelocity I γ t := Manifold.curveVelocityWithin_of_mem_nhds hIcc_nhds
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t
        ((mfderiv I 𝓘(ℝ, ℝ) f₀ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t)) :=
      (hf₀_diff (γ t)).hasMFDerivAt.comp t hγ_at.hasMFDerivAt
    let L : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) f₀ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t)
    have hfd : HasFDerivAt g L t := hcomp.hasFDerivAt
    have hd : HasDerivAt g (L 1) t := hfd.hasDerivAt
    have hL1 : L 1 = mfderiv I 𝓘(ℝ, ℝ) f₀ (γ t) (Manifold.curveVelocity I γ t) :=
      congrArg (mfderiv I 𝓘(ℝ, ℝ) f₀ (γ t)) Manifold.curveVelocity_apply.symm
    have hzero : L 1 = 0 := by
      rw [hL1, ← hvel_eq, ← mextDeriv_ofFunction_apply f₀ (γ t), ← hf_eq]
      exact hbasic (γ t) _ (htan t (Set.Ioo_subset_Icc_self ht))
    rwa [hzero] at hd
  obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) zero_lt_one hg_cont hg_hasDeriv
  have hsub : g 1 - g 0 = 0 := by
    simpa [sub_zero, div_one] using hslope.symm
  have heq : g 0 = g 1 := (sub_eq_zero.mp hsub).symm
  simpa [g, hγ0, hγ1] using heq

private lemma contMDiff_prodFst_model :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff

/-- Non-constant basic 0-form `p ↦ p.1` on `ℝ × ℝ` foliated by vertical lines `{x} × ℝ`. -/
def verticalLineFstZeroForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 0 :=
  SmoothForm.ofFunction (⟨Prod.fst, contMDiff_prodFst_model⟩ :
    C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)

private lemma verticalLineFstZeroForm_toRoughForm :
    verticalLineFstZeroForm.1 = RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) Prod.fst :=
  SmoothForm.coe_ofFunction (⟨Prod.fst, contMDiff_prodFst_model⟩ :
    C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯)

/-- Evaluation formula for `verticalLineFstZeroForm`. -/
@[simp] theorem verticalLineFstZeroForm_apply (p : ℝ × ℝ)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    verticalLineFstZeroForm.1 p v = p.1 := by
  rw [verticalLineFstZeroForm_toRoughForm, RoughForm.ofFunction_apply]

/-- `verticalLineFstZeroForm` is a basic 0-form for `verticalLineFoliation`. -/
theorem isBasicForm_verticalLineFstZeroForm :
    IsBasicForm verticalLineFoliation verticalLineFstZeroForm := by
  rw [isBasicForm_zero_iff]
  intro x v hv
  rw [verticalLineFoliation, TauCeti.Foliation.ofSubmodule_distribution] at hv
  rw [verticalLineFstZeroForm_toRoughForm, mextDeriv_ofFunction_apply, mfderiv_prodFst]
  exact hv

/-- Non-vacuity witness: `verticalLineFstZeroForm` is non-constant on `ℝ × ℝ`. -/
theorem verticalLineFstZeroForm_nonconstant :
    verticalLineFstZeroForm.1 (0, 0) Fin.elim0 ≠ verticalLineFstZeroForm.1 (1, 0) Fin.elim0 := by
  simp [verticalLineFstZeroForm_apply]

/-- Non-zero closed basic 1-form `dx = d(p ↦ p.1)` on `ℝ × ℝ` foliated by vertical lines. -/
def verticalLineDxOneForm : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 0 verticalLineFstZeroForm

/-- Evaluation formula for `verticalLineDxOneForm`. -/
@[simp] theorem verticalLineDxOneForm_apply (p : ℝ × ℝ)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    verticalLineDxOneForm.1 p v = (v 0).1 := by
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, verticalLineDxOneForm, mextDerivₗ_apply, verticalLineFstZeroForm_toRoughForm,
    mextDeriv_ofFunction_apply, mfderiv_prodFst]
  rfl

/-- `verticalLineDxOneForm` is a basic 1-form for `verticalLineFoliation`. -/
theorem isBasicForm_verticalLineDxOneForm :
    IsBasicForm verticalLineFoliation verticalLineDxOneForm :=
  isBasicForm_verticalLineFstZeroForm.mextDerivₗ_basic

/-- `verticalLineDxOneForm` is a closed basic 1-form. -/
theorem mem_basicClosedForms_verticalLineDxOneForm :
    verticalLineDxOneForm ∈ basicClosedForms verticalLineFoliation 1 := by
  rw [mem_basicClosedForms_iff]
  refine ⟨isBasicForm_verticalLineDxOneForm, ?_⟩
  exact congrArg
    (fun L : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 0 →ₗ[ℝ] SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 2 ↦
      L verticalLineFstZeroForm)
    (mextDerivₗ_comp_mextDerivₗ (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (F := ℝ) 0)

/-- Non-vacuity witness: `verticalLineDxOneForm` is non-zero (`dx(1, 0) = 1 ≠ 0`). -/
theorem verticalLineDxOneForm_ne_zero : verticalLineDxOneForm ≠ 0 := by
  intro h0
  let p₀ : ℝ × ℝ := (0, 0)
  let v₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := ((1 : ℝ), (0 : ℝ))
  have hev := congrArg (fun φ : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 ↦ φ.1 p₀ ![v₀]) h0
  rw [verticalLineDxOneForm_apply] at hev
  change (1 : ℝ) = 0 at hev
  exact one_ne_zero hev

end BasicCohomology

end PaperLib.LowDimTopology.Foliation
