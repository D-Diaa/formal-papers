/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import PaperLib.LinearAlgebra.Grassmannian.TotallyRealExtension
import TauCeti.LinearAlgebra.TotallyReal.Frame

/-!
# Graphical Charts and Operator Slope Criteria for Maximal Totally Real Submodules

Given an `R`-module `E` equipped with an `R`-linear endomorphism `J : E →ₗ[R] E`, a submodule
`L₀ ≤ E`, and an `R`-linear endomorphism `T : Module.End R L₀`, the graphical inclusion
`PaperLib.Submodule.graphIncl J L₀ T : L₀ →ₗ[R] E` sends `x ↦ (x : E) + J (T x : E)`, with range
the graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T ≤ E`. When `L₀` is maximal
totally real (`E = L₀ ⊕ J(L₀)`), `PaperLib.Submodule.graphSubmodule J L₀ T` is unconditionally
complementary to the vertical fiber `L₀.map J`. When moreover `J ∘ₗ J = -id`, this establishes an
exact bijection `PaperLib.IsMaximalTotallyReal.graphChartEquiv hL₀ hJ` between `Module.End R L₀`
and `{L : Submodule R E // IsCompl L (L₀.map J)}` with inverse given by the graphical slope
`PaperLib.IsMaximalTotallyReal.graphSlope hL₀`.

Under `J ∘ₗ J = -id`, the intersection and complementarity of
`PaperLib.Submodule.graphSubmodule J L₀ T` with the horizontal basepoint `L₀` correspond
respectively to `ker T` and invertibility of `T`, whereas total reality, `J`-genericity, and
maximal total reality of `PaperLib.Submodule.graphSubmodule J L₀ T` correspond respectively to
injectivity, surjectivity, and bijectivity (invertibility in `Module.End R L₀`) of `id + T²`.
Unlike the symplectic Lagrangian setting, complementarity to `L₀.map J` does not force total
reality: on `(ℝ × ℝ) × (ℝ × ℝ)` with the standard product complex structure, the skew-swap slope
yields a graph complementary to `L₀.map J` that is `J`-invariant rather than totally real.
Conversely, over any ordered field `K`, if `L₀` is finite-dimensional and carries a
positive-definite bilinear form for which `T` is self-adjoint, `1 + T ^ 2` is automatically a unit
and `PaperLib.Submodule.graphSubmodule J L₀ T` is maximal totally real.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.graphIncl`: computable graphical inclusion `x ↦ (x : E) + J (T x : E)`.
* `PaperLib.Submodule.graphSubmodule`: computable graphical submodule
  `range (PaperLib.Submodule.graphIncl J L₀ T)`.
* `PaperLib.IsMaximalTotallyReal.graphSlope`: graphical slope `-P_{L₀} ∘ J ∘ Q_L|_{L₀}` of a
  submodule `L` complementary to `L₀.map J`.
* `PaperLib.IsMaximalTotallyReal.graphLinearEquiv`: linear equivalence
  `L₀ ≃ₗ[R] PaperLib.Submodule.graphSubmodule J L₀ T`.
* `PaperLib.IsMaximalTotallyReal.graphChartEquiv`: exact equivalence between `Module.End R L₀` and
  `{L : Submodule R E // IsCompl L (L₀.map J)}` under `J ∘ₗ J = -id`.
* `PaperLib.IsMaximalTotallyReal.prodLinearEquiv`: direct-sum linear equivalence
  `(L₀ × L₀) ≃ₗ[R] E` sending `(u, v) ↦ (u : E) + J (v : E)` under `J ∘ₗ J = -id`.
* `PaperLib.IsMaximalTotallyReal.graphDoubledBlock`: the `2 × 2` block endomorphism
  `(x, y) ↦ (x - T y, T x + y)` on `L₀ × L₀`.
* `PaperLib.prodTopBotSkewSwapSlope`: skew-swap slope on `(M × M) × (M × M)` with `id + T₀² = 0`.

## Main results

* `PaperLib.IsMaximalTotallyReal.isCompl_graphSubmodule_map`: complementarity of
  `PaperLib.Submodule.graphSubmodule J L₀ T` and `L₀.map J`.
* `PaperLib.IsMaximalTotallyReal.graphSlope_graphSubmodule`,
  `PaperLib.IsMaximalTotallyReal.graphSubmodule_graphSlope`: mutual inverse laws for the graphical
  chart bijection under `J ∘ₗ J = -id`.
* `PaperLib.IsMaximalTotallyReal.graphSubmodule_inf_self`,
  `PaperLib.IsMaximalTotallyReal.disjoint_graphSubmodule_self_iff`,
  `PaperLib.IsMaximalTotallyReal.codisjoint_graphSubmodule_self_iff`,
  `PaperLib.IsMaximalTotallyReal.isCompl_graphSubmodule_self_iff`,
  `PaperLib.IsMaximalTotallyReal.isCompl_graphSubmodule_self_iff_isUnit`: intersection and
  transversality of `PaperLib.Submodule.graphSubmodule J L₀ T` with `L₀` via `T`.
* `PaperLib.IsMaximalTotallyReal.isTotallyReal_graphSubmodule_iff`,
  `PaperLib.IsMaximalTotallyReal.graphSubmodule_sup_map_eq_top_iff`,
  `PaperLib.IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_iff`,
  `PaperLib.IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_iff_isUnit`: criteria for
  total reality, `J`-genericity, and maximal total reality via `1 + T²`.
* `PaperLib.not_isTotallyReal_graphSubmodule_prodTopBotSkewSwapSlope_real`: non-tautology
  counterexample on `(ℝ × ℝ) × (ℝ × ℝ)` where `PaperLib.Submodule.graphSubmodule J L₀ T₀` is
  complementary to `L₀.map J` yet `J`-invariant and not totally real.
* `PaperLib.isUnit_one_add_sq_of_posDef_of_isSelfAdjoint`,
  `PaperLib.IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_of_posDef_of_isSelfAdjoint`,
  `PaperLib.isMaximalTotallyReal_graphSubmodule_id_skewSwap_real`: positive-definite self-adjoint
  sufficiency over ordered fields and active maximal totally real witness on `ℝ × ℝ`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511779.001.0001`.
* M. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  `doi:10.1007/3-7643-7575-2`.
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  `doi:10.1016/0040-9383(93)90052-w`.

## Tags

totally real subspace, graphical chart, operator slope, Grassmannian, positive-definite
self-adjoint operator
-/

public section

namespace PaperLib

open TauCeti

/-! ### 1. Graphical Inclusions, Graphical Submodules, and Operator Slope -/

namespace Submodule

section GraphDefs

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]

/-- For an `R`-linear endomorphism `J : E →ₗ[R] E`, a submodule `L₀ ≤ E`, and an `R`-linear
endomorphism `T : Module.End R L₀`, the graphical inclusion
`PaperLib.Submodule.graphIncl J L₀ T : L₀ →ₗ[R] E` sends `x ∈ L₀` to `(x : E) + J (T x : E)`. -/
def graphIncl (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) (T : _root_.Module.End R L₀) :
    L₀ →ₗ[R] E :=
  L₀.subtype + J ∘ₗ L₀.subtype ∘ₗ T

/-- Definitional formula for `PaperLib.Submodule.graphIncl J L₀ T`. -/
theorem graphIncl_def (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) (T : _root_.Module.End R L₀) :
    graphIncl J L₀ T = L₀.subtype + J ∘ₗ L₀.subtype ∘ₗ T := by
  rfl

/-- Evaluation of `PaperLib.Submodule.graphIncl J L₀ T` at `x : L₀` is
`(x : E) + J (T x : E)`. -/
@[simp, grind =]
theorem graphIncl_apply (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E)
    (T : _root_.Module.End R L₀) (x : L₀) :
    graphIncl J L₀ T x = (x : E) + J (T x : E) := by
  rfl

/-- The graphical inclusion of the zero endomorphism `0 : Module.End R L₀` is `L₀.subtype`. -/
@[simp, grind =]
theorem graphIncl_zero (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) :
    graphIncl J L₀ 0 = L₀.subtype := by
  ext x
  simp [graphIncl]

/-- The graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T ≤ E` associated to
`T : Module.End R L₀` is the range `{x + J(T x) | x ∈ L₀}` of
`PaperLib.Submodule.graphIncl J L₀ T`. -/
def graphSubmodule (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) (T : _root_.Module.End R L₀) :
    _root_.Submodule R E :=
  _root_.LinearMap.range (graphIncl J L₀ T)

/-- Definitional unfolding of `PaperLib.Submodule.graphSubmodule J L₀ T` as
`LinearMap.range (PaperLib.Submodule.graphIncl J L₀ T)`. -/
theorem graphSubmodule_def (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E)
    (T : _root_.Module.End R L₀) :
    graphSubmodule J L₀ T = _root_.LinearMap.range (graphIncl J L₀ T) := by
  rfl

/-- Membership characterization of `PaperLib.Submodule.graphSubmodule J L₀ T`: a vector `v : E`
lies in the graph if and only if `v = (x : E) + J (T x : E)` for some `x : L₀`. -/
@[grind =]
theorem mem_graphSubmodule (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E)
    (T : _root_.Module.End R L₀) {v : E} :
    v ∈ graphSubmodule J L₀ T ↔ ∃ x : L₀, (x : E) + J (T x : E) = v := by
  simp [graphSubmodule_def]

/-- Every vector `PaperLib.Submodule.graphIncl J L₀ T x` belongs to
`PaperLib.Submodule.graphSubmodule J L₀ T`. -/
theorem graphIncl_mem_graphSubmodule (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E)
    (T : _root_.Module.End R L₀) (x : L₀) :
    graphIncl J L₀ T x ∈ graphSubmodule J L₀ T :=
  _root_.LinearMap.mem_range_self (graphIncl J L₀ T) x

/-- The graphical submodule of `0 : Module.End R L₀` is `L₀` itself. -/
@[simp, grind =]
theorem graphSubmodule_zero (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) :
    graphSubmodule J L₀ 0 = L₀ := by
  rw [graphSubmodule_def, graphIncl_zero, _root_.Submodule.range_subtype]

end GraphDefs

/-- Two endomorphisms `S, T : Module.End R L₀` have the same graphical inclusion if and only if
`J` agrees on `(S x : E)` and `(T x : E)` for every `x : L₀`. -/
theorem graphIncl_eq_iff_map_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (J : E →ₗ[R] E) (L₀ : _root_.Submodule R E) {S T : _root_.Module.End R L₀} :
    graphIncl J L₀ S = graphIncl J L₀ T ↔ ∀ x : L₀, J (S x : E) = J (T x : E) := by
  constructor
  · intro h x
    have hx := _root_.LinearMap.congr_fun h x
    simp only [graphIncl_apply] at hx
    exact add_left_cancel hx
  · intro h
    ext x
    simp [h x]

end Submodule

namespace IsMaximalTotallyReal

section Defs

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  {J : E →ₗ[R] E} {L₀ : _root_.Submodule R E}

/-- Given a submodule `L ≤ E` complementary to `L₀.map J`, its graphical slope relative to
`(J, L₀)` is the endomorphism `x ↦ -P_{L₀}(J(Q_L(x)))` of `L₀`, where `Q_L` is the projection
onto `L` along `L₀.map J` and `P_{L₀}` is the projection onto `L₀` along `L₀.map J`. -/
noncomputable def graphSlope (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) : _root_.Module.End R L₀ :=
  -(L₀.projectionOnto (L₀.map J) hL₀.isCompl ∘ₗ J ∘ₗ L.projection (L₀.map J) hL ∘ₗ L₀.subtype)

/-- Definitional formula for `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL` as a composite of
projections and `J`. -/
theorem graphSlope_def (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) :
    graphSlope hL₀ hL =
      -(L₀.projectionOnto (L₀.map J) hL₀.isCompl ∘ₗ J ∘ₗ L.projection (L₀.map J) hL ∘ₗ
        L₀.subtype) := by
  rfl

/-- Evaluation formula for `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL` at `x : L₀`. -/
@[simp, grind =]
theorem graphSlope_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) (x : L₀) :
    graphSlope hL₀ hL x =
      -L₀.projectionOnto (L₀.map J) hL₀.isCompl (J (L.projection (L₀.map J) hL x)) := by
  rfl

/-- Coercing `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL x` to `E` replaces
`L₀.projectionOnto` by `L₀.projection`. -/
theorem coe_graphSlope_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) (x : L₀) :
    (graphSlope hL₀ hL x : E) =
      -L₀.projection (L₀.map J) hL₀.isCompl (J (L.projection (L₀.map J) hL x)) := by
  simp [graphSlope_apply]

/-- Composing `L₀.subtype` with `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL` recovers the
ambient projection composite
`-(L₀.projection (L₀.map J) hL₀.isCompl ∘ₗ J ∘ₗ L.projection (L₀.map J) hL ∘ₗ L₀.subtype)`. -/
theorem subtype_comp_graphSlope (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    {L : _root_.Submodule R E} (hL : IsCompl L (L₀.map J)) :
    L₀.subtype ∘ₗ graphSlope hL₀ hL =
      -(L₀.projection (L₀.map J) hL₀.isCompl ∘ₗ J ∘ₗ L.projection (L₀.map J) hL ∘ₗ
        L₀.subtype) := by
  ext x
  exact coe_graphSlope_apply hL₀ hL x

/-! ### 2. Injectivity and Complementarity to `L₀.map J` (Without `J² = -id`) -/

/-- Because `L₀` is disjoint from `L₀.map J`, the graphical inclusion
`PaperLib.Submodule.graphIncl J L₀ T` is injective for every `T : Module.End R L₀` (without any
square hypothesis on `J`). -/
theorem graphIncl_injective (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) :
    Function.Injective (PaperLib.Submodule.graphIncl J L₀ T) := by
  rw [← _root_.LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [_root_.LinearMap.mem_ker, PaperLib.Submodule.graphIncl_apply] at hx
  have hxE : (x : E) = 0 := by
    refine _root_.Submodule.disjoint_def.1 hL₀.disjoint (x : E) x.2 ?_
    have hneg : (x : E) = J (-(T x : E)) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hx
    rw [hneg]
    exact ⟨-(T x : E), _root_.Submodule.neg_mem _ (T x).2, rfl⟩
  exact Subtype.ext hxE

/-- Left-composing `PaperLib.Submodule.graphIncl J L₀ T` with the projection
`L₀.projectionOnto (L₀.map J) hL₀.isCompl` recovers the identity on `L₀`. -/
@[grind =]
theorem projectionOnto_comp_graphIncl (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) :
    L₀.projectionOnto (L₀.map J) hL₀.isCompl ∘ₗ PaperLib.Submodule.graphIncl J L₀ T =
      _root_.LinearMap.id := by
  ext x
  have hJTx : J (T x : E) ∈ L₀.map J := ⟨(T x : E), (T x).2, rfl⟩
  simp [_root_.Submodule.projection_apply_of_mem_right hL₀.isCompl hJTx]

/-- Evaluating `L₀.projectionOnto (L₀.map J) hL₀.isCompl` on
`PaperLib.Submodule.graphIncl J L₀ T x` yields `x`. -/
@[grind =]
theorem projectionOnto_graphIncl_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) (x : L₀) :
    L₀.projectionOnto (L₀.map J) hL₀.isCompl (PaperLib.Submodule.graphIncl J L₀ T x) = x :=
  _root_.LinearMap.congr_fun (projectionOnto_comp_graphIncl hL₀ T) x

/-- Evaluating `L₀.projection (L₀.map J) hL₀.isCompl` on
`PaperLib.Submodule.graphIncl J L₀ T x` yields `(x : E)`. -/
@[grind =]
theorem projection_graphIncl_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) (x : L₀) :
    L₀.projection (L₀.map J) hL₀.isCompl (PaperLib.Submodule.graphIncl J L₀ T x) = (x : E) := by
  simpa using congrArg Subtype.val (projectionOnto_graphIncl_apply hL₀ T x)

/-- The canonical `R`-linear equivalence `L₀ ≃ₗ[R] PaperLib.Submodule.graphSubmodule J L₀ T`
induced by the injective graphical inclusion `PaperLib.Submodule.graphIncl J L₀ T`, with explicit
inverse given by restricting `L₀.projectionOnto (L₀.map J) hL₀.isCompl` to
`PaperLib.Submodule.graphSubmodule J L₀ T`. -/
noncomputable def graphLinearEquiv (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) :
    L₀ ≃ₗ[R] PaperLib.Submodule.graphSubmodule J L₀ T :=
  _root_.LinearEquiv.ofLinearMap
    ((PaperLib.Submodule.graphIncl J L₀ T).codRestrict
      (PaperLib.Submodule.graphSubmodule J L₀ T)
      (PaperLib.Submodule.graphIncl_mem_graphSubmodule J L₀ T))
    (L₀.projectionOnto (L₀.map J) hL₀.isCompl ∘ₗ
      (PaperLib.Submodule.graphSubmodule J L₀ T).subtype)
    (_root_.LinearMap.ext fun y ↦ by
      obtain ⟨x, hx⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ T).1 y.2
      apply Subtype.ext
      have hy : (y : E) = PaperLib.Submodule.graphIncl J L₀ T x := by
        rw [PaperLib.Submodule.graphIncl_apply, hx]
      simp [hy, projectionOnto_graphIncl_apply hL₀ T x, -PaperLib.Submodule.graphIncl_apply])
    (_root_.LinearMap.ext fun x ↦ by
      simpa only [_root_.LinearMap.comp_apply, _root_.Submodule.coe_subtype,
        _root_.LinearMap.codRestrict_apply, _root_.LinearMap.id_apply] using
        projectionOnto_graphIncl_apply hL₀ T x)

/-- Coercing `PaperLib.IsMaximalTotallyReal.graphLinearEquiv hL₀ T x` to `E` yields
`(x : E) + J (T x : E)`. -/
@[simp, grind =]
theorem coe_graphLinearEquiv_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) (x : L₀) :
    (graphLinearEquiv hL₀ T x : E) = (x : E) + J (T x : E) :=
  PaperLib.Submodule.graphIncl_apply J L₀ T x

/-- Evaluation of `(PaperLib.IsMaximalTotallyReal.graphLinearEquiv hL₀ T).symm` applies
`L₀.projectionOnto (L₀.map J) hL₀.isCompl` to the coerced vector in `E`. -/
@[simp, grind =]
theorem graphLinearEquiv_symm_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) (y : PaperLib.Submodule.graphSubmodule J L₀ T) :
    (graphLinearEquiv hL₀ T).symm y = L₀.projectionOnto (L₀.map J) hL₀.isCompl (y : E) := by
  rfl

/-- Every graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T` is complementary to
`L₀.map J` inside `E` (without requiring `J² = -id`). -/
theorem isCompl_graphSubmodule_map (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) :
    IsCompl (PaperLib.Submodule.graphSubmodule J L₀ T) (L₀.map J) := by
  constructor
  · rw [_root_.Submodule.disjoint_def]
    intro v hv hvJ
    obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ T).1 hv
    rcases hvJ with ⟨y, hy, hJy⟩
    have hx : (x : E) = 0 := by
      refine _root_.Submodule.disjoint_def.1 hL₀.disjoint (x : E) x.2 ?_
      refine ⟨y - (T x : E), _root_.Submodule.sub_mem _ hy (T x).2, ?_⟩
      rw [map_sub, hJy, add_sub_cancel_right]
    have hx0 : x = 0 := Subtype.ext hx
    simp [hx0]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    have hw : w ∈ L₀ ⊔ L₀.map J := by
      rw [hL₀.sup_eq_top]
      trivial
    rcases _root_.Submodule.mem_sup.1 hw with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    refine _root_.Submodule.mem_sup.2 ⟨a + J (T ⟨a, ha⟩ : E),
      (PaperLib.Submodule.mem_graphSubmodule J L₀ T).2 ⟨⟨a, ha⟩, rfl⟩,
      J (b - (T ⟨a, ha⟩ : E)),
      ⟨b - (T ⟨a, ha⟩ : E), _root_.Submodule.sub_mem _ hb (T ⟨a, ha⟩).2, rfl⟩,
      ?_⟩
    rw [map_sub, add_assoc, add_sub_cancel]

/-- For every `x ∈ L₀`, the projection of `(x : E)` onto
`PaperLib.Submodule.graphSubmodule J L₀ T` along `L₀.map J` is `(x : E) + J (T x : E)`. -/
theorem projection_graphSubmodule_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (T : _root_.Module.End R L₀) (x : L₀) :
    (PaperLib.Submodule.graphSubmodule J L₀ T).projection (L₀.map J)
      (isCompl_graphSubmodule_map hL₀ T) x = (x : E) + J (T x : E) := by
  have hdecomp : (x : E) = ((x : E) + J (T x : E)) + (-J (T x : E)) := by abel
  have hleft : (x : E) + J (T x : E) ∈ PaperLib.Submodule.graphSubmodule J L₀ T :=
    (PaperLib.Submodule.mem_graphSubmodule J L₀ T).2 ⟨x, rfl⟩
  have hright : -J (T x : E) ∈ L₀.map J :=
    _root_.Submodule.neg_mem _ ⟨(T x : E), (T x).2, rfl⟩
  conv_lhs => rw [hdecomp]
  rw [map_add,
    _root_.Submodule.projection_apply_of_mem_left (isCompl_graphSubmodule_map hL₀ T) hleft,
    _root_.Submodule.projection_apply_of_mem_right (isCompl_graphSubmodule_map hL₀ T) hright,
    add_zero]

end Defs

/-! ### 3. Transverse Chart Bijection Under `J ∘ₗ J = -id` -/

section ChartBijection

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
  {J : E →ₗ[R] E} {L₀ : _root_.Submodule R E}

/-- Under `J ∘ₗ J = -id`, the graphical slope of `PaperLib.Submodule.graphSubmodule J L₀ T`
recovers `T`. -/
@[simp, grind =]
theorem graphSlope_graphSubmodule (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    graphSlope hL₀ (isCompl_graphSubmodule_map hL₀ T) = T := by
  apply _root_.LinearMap.ext
  intro x
  apply Subtype.ext
  rw [coe_graphSlope_apply, projection_graphSubmodule_apply hL₀, map_add,
    show J (J (T x : E)) = -(T x : E) from _root_.LinearMap.congr_fun hJ _]
  have hJx : J (x : E) ∈ L₀.map J := ⟨(x : E), x.2, rfl⟩
  rw [map_add, _root_.Submodule.projection_apply_of_mem_right hL₀.isCompl hJx, zero_add,
    map_neg, _root_.Submodule.projection_apply_of_mem_left hL₀.isCompl (T x).2, neg_neg]

/-- Under `J ∘ₗ J = -id`, for any submodule `L` complementary to `L₀.map J` and any `x ∈ L₀`,
the projection of `(x : E)` onto `L` along `L₀.map J` equals
`PaperLib.Submodule.graphIncl J L₀ (PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL) x`. -/
theorem projection_eq_graphIncl_graphSlope (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) (x : L₀) :
    L.projection (L₀.map J) hL x = PaperLib.Submodule.graphIncl J L₀ (graphSlope hL₀ hL) x := by
  have hmem : (x : E) - L.projection (L₀.map J) hL x ∈ L₀.map J :=
    _root_.Submodule.sub_projection_mem hL (x : E)
  rcases hmem with ⟨y, hy, hy_eq⟩
  have hproj : L.projection (L₀.map J) hL x = (x : E) - J y := by
    have h1 : (x : E) = J y + L.projection (L₀.map J) hL x := eq_add_of_sub_eq hy_eq.symm
    exact eq_sub_of_add_eq' h1.symm
  have hslope : (graphSlope hL₀ hL x : E) = -y := by
    rw [coe_graphSlope_apply, hproj, map_sub,
      show J (J y) = -y from _root_.LinearMap.congr_fun hJ y, sub_neg_eq_add, map_add]
    have hJx : J (x : E) ∈ L₀.map J := ⟨(x : E), x.2, rfl⟩
    rw [_root_.Submodule.projection_apply_of_mem_right hL₀.isCompl hJx, zero_add,
      _root_.Submodule.projection_apply_of_mem_left hL₀.isCompl hy]
  rw [PaperLib.Submodule.graphIncl_apply, hslope, map_neg, hproj, sub_eq_add_neg]

/-- Under `J ∘ₗ J = -id`, every submodule `L` complementary to `L₀.map J` is the graphical
submodule of its slope `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ hL`. -/
@[simp, grind =]
theorem graphSubmodule_graphSlope (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) {L : _root_.Submodule R E}
    (hL : IsCompl L (L₀.map J)) :
    PaperLib.Submodule.graphSubmodule J L₀ (graphSlope hL₀ hL) = L := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ _).1 hv
    have h := projection_eq_graphIncl_graphSlope hL₀ hJ hL x
    rw [PaperLib.Submodule.graphIncl_apply] at h
    rw [← h]
    exact _root_.Submodule.projection_apply_mem hL (x : E)
  · intro u hu
    have hu_top : u ∈ L₀ ⊔ L₀.map J := by
      rw [hL₀.sup_eq_top]
      trivial
    rcases _root_.Submodule.mem_sup.1 hu_top with ⟨a, ha, b, hb, rfl⟩
    have hproj_sum :
        L.projection (L₀.map J) hL (a + b) = L.projection (L₀.map J) hL a := by
      rw [map_add, _root_.Submodule.projection_apply_of_mem_right hL hb, add_zero]
    have hproj_u : L.projection (L₀.map J) hL (a + b) = a + b :=
      _root_.Submodule.projection_apply_of_mem_left hL hu
    rw [PaperLib.Submodule.mem_graphSubmodule]
    refine ⟨⟨a, ha⟩, ?_⟩
    have h := projection_eq_graphIncl_graphSlope hL₀ hJ hL ⟨a, ha⟩
    rw [PaperLib.Submodule.graphIncl_apply] at h
    exact h.symm.trans (hproj_sum.symm.trans hproj_u)

/-- Under `J ∘ₗ J = -id`, the graphical slope of `L₀` itself is `0`. -/
@[simp, grind =]
theorem graphSlope_self (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    graphSlope hL₀ hL₀.isCompl = 0 := by
  have h0 : PaperLib.Submodule.graphSubmodule J L₀ 0 = L₀ :=
    PaperLib.Submodule.graphSubmodule_zero J L₀
  have h1 := congrArg (fun M : {L : _root_.Submodule R E // IsCompl L (L₀.map J)} ↦
    graphSlope hL₀ M.2) (Subtype.ext h0 :
      (⟨PaperLib.Submodule.graphSubmodule J L₀ 0, isCompl_graphSubmodule_map hL₀ 0⟩ :
        {L : _root_.Submodule R E // IsCompl L (L₀.map J)}) = ⟨L₀, hL₀.isCompl⟩)
  exact h1.symm.trans (graphSlope_graphSubmodule hL₀ hJ 0)

/-- The transverse graphical chart equivalence between `Module.End R L₀` and the subtype
`{L : Submodule R E // IsCompl L (L₀.map J)}` of submodules complementary to `L₀.map J`, sending
`T` to `PaperLib.Submodule.graphSubmodule J L₀ T` with inverse
`L ↦ PaperLib.IsMaximalTotallyReal.graphSlope hL₀ L.2`. -/
noncomputable def graphChartEquiv (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    _root_.Module.End R L₀ ≃ {L : _root_.Submodule R E // IsCompl L (L₀.map J)} where
  toFun T := ⟨PaperLib.Submodule.graphSubmodule J L₀ T, isCompl_graphSubmodule_map hL₀ T⟩
  invFun L := graphSlope hL₀ L.2
  left_inv T := graphSlope_graphSubmodule hL₀ hJ T
  right_inv L := Subtype.ext (graphSubmodule_graphSlope hL₀ hJ L.2)

/-- Coercing `PaperLib.IsMaximalTotallyReal.graphChartEquiv hL₀ hJ T` to a submodule yields
`PaperLib.Submodule.graphSubmodule J L₀ T`. -/
@[simp, grind =]
theorem coe_graphChartEquiv_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    ((graphChartEquiv hL₀ hJ T : {L : _root_.Submodule R E // IsCompl L (L₀.map J)}) :
      _root_.Submodule R E) = PaperLib.Submodule.graphSubmodule J L₀ T := by
  rfl

/-- Applying `(PaperLib.IsMaximalTotallyReal.graphChartEquiv hL₀ hJ).symm` to a complementary
submodule `L` returns its graphical slope `PaperLib.IsMaximalTotallyReal.graphSlope hL₀ L.2`. -/
@[simp, grind =]
theorem graphChartEquiv_symm_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (L : {L : _root_.Submodule R E // IsCompl L (L₀.map J)}) :
    (graphChartEquiv hL₀ hJ).symm L = graphSlope hL₀ L.2 := by
  rfl

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀` is injective on
`Module.End R L₀`. -/
theorem graphSubmodule_injective (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    Function.Injective (PaperLib.Submodule.graphSubmodule J L₀) := by
  intro S T hST
  apply (graphChartEquiv hL₀ hJ).injective
  exact Subtype.ext hST

/-- Under `J ∘ₗ J = -id`, two graphical submodules coincide if and only if their slopes
coincide. -/
theorem graphSubmodule_inj (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) {S T : _root_.Module.End R L₀} :
    PaperLib.Submodule.graphSubmodule J L₀ S = PaperLib.Submodule.graphSubmodule J L₀ T ↔
      S = T :=
  (graphSubmodule_injective hL₀ hJ).eq_iff

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T = L₀` if and only if
`T = 0`. -/
theorem graphSubmodule_eq_self_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) {T : _root_.Module.End R L₀} :
    PaperLib.Submodule.graphSubmodule J L₀ T = L₀ ↔ T = 0 := by
  refine ⟨fun h ↦ (graphSubmodule_inj hL₀ hJ).1
    (h.trans (PaperLib.Submodule.graphSubmodule_zero J L₀).symm), ?_⟩
  rintro rfl
  exact PaperLib.Submodule.graphSubmodule_zero J L₀

/-! ### 4. Intersection and Complementarity with the Basepoint `L₀` -/

/-- Under `J ∘ₗ J = -id`, the intersection `(PaperLib.Submodule.graphSubmodule J L₀ T) ⊓ L₀` is
the image of `LinearMap.ker T` under `L₀.subtype`. -/
theorem graphSubmodule_inf_self (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    PaperLib.Submodule.graphSubmodule J L₀ T ⊓ L₀ = (_root_.LinearMap.ker T).map L₀.subtype := by
  ext v
  simp only [_root_.Submodule.mem_inf, PaperLib.Submodule.mem_graphSubmodule,
    _root_.Submodule.mem_map, _root_.LinearMap.mem_ker, _root_.Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨x, rfl⟩, hvL₀⟩
    have hJTx_mem : J (T x : E) ∈ L₀ := by
      have hsub : ((x : E) + J (T x : E)) - (x : E) ∈ L₀ := _root_.Submodule.sub_mem _ hvL₀ x.2
      simpa using hsub
    have hJTx_zero : J (T x : E) = 0 :=
      _root_.Submodule.disjoint_def.1 hL₀.disjoint _ hJTx_mem ⟨(T x : E), (T x).2, rfl⟩
    have hTx_zero : T x = 0 := by
      apply Subtype.ext
      exact PaperLib.LinearMap.injective_of_comp_self_eq_neg_id hJ (by simpa using hJTx_zero)
    refine ⟨x, hTx_zero, ?_⟩
    simp [hJTx_zero]
  · rintro ⟨x, hx0, rfl⟩
    exact ⟨⟨x, by simp [hx0]⟩, x.2⟩

/-- Symmetric form `L₀ ⊓ PaperLib.Submodule.graphSubmodule J L₀ T =
(LinearMap.ker T).map L₀.subtype`. -/
theorem self_inf_graphSubmodule (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    L₀ ⊓ PaperLib.Submodule.graphSubmodule J L₀ T = (_root_.LinearMap.ker T).map L₀.subtype := by
  rw [inf_comm, graphSubmodule_inf_self hL₀ hJ T]

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` is disjoint from `L₀` if and
only if `T` is injective. -/
theorem disjoint_graphSubmodule_self_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    Disjoint (PaperLib.Submodule.graphSubmodule J L₀ T) L₀ ↔ Function.Injective T := by
  rw [disjoint_iff, graphSubmodule_inf_self hL₀ hJ T, ← _root_.LinearMap.ker_eq_bot]
  refine ⟨fun h ↦ eq_bot_iff.2 fun x hx ↦ ?_, fun h ↦ by simp [h]⟩
  have hxE : (x : E) ∈ (_root_.LinearMap.ker T).map L₀.subtype := ⟨x, hx, rfl⟩
  rw [h, _root_.Submodule.mem_bot] at hxE
  exact Subtype.ext hxE

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` and `L₀` span `E`
codisjointly if and only if `T` is surjective. -/
theorem codisjoint_graphSubmodule_self_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    Codisjoint (PaperLib.Submodule.graphSubmodule J L₀ T) L₀ ↔ Function.Surjective T := by
  rw [codisjoint_iff, eq_top_iff]
  constructor
  · intro htop b
    have hJb : J (b : E) ∈ PaperLib.Submodule.graphSubmodule J L₀ T ⊔ L₀ :=
      htop _root_.Submodule.mem_top
    rcases _root_.Submodule.mem_sup.1 hJb with ⟨u, hu, y, hy, hxy⟩
    obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ T).1 hu
    have hJ_eq : J ((b : E) - (T x : E)) = (x : E) + y := by
      rw [map_sub, ← hxy]
      abel
    have hzero : J ((b : E) - (T x : E)) = 0 := by
      refine _root_.Submodule.disjoint_def.1 hL₀.disjoint _ ?_
        ⟨(b : E) - (T x : E), _root_.Submodule.sub_mem _ b.2 (T x).2, rfl⟩
      rw [hJ_eq]
      exact _root_.Submodule.add_mem _ x.2 hy
    have hb_eq : (b : E) - (T x : E) = 0 :=
      PaperLib.LinearMap.injective_of_comp_self_eq_neg_id hJ (by simpa using hzero)
    exact ⟨x, Subtype.ext (sub_eq_zero.1 hb_eq).symm⟩
  · intro hsurj w _
    have hw : w ∈ L₀ ⊔ L₀.map J := by
      rw [hL₀.sup_eq_top]
      trivial
    rcases _root_.Submodule.mem_sup.1 hw with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := hsurj ⟨b, hb⟩
    have hJbx : J b = J (T x : E) := congrArg (fun z : L₀ ↦ J (z : E)) hx.symm
    refine _root_.Submodule.mem_sup.2 ⟨(x : E) + J (T x : E),
      (PaperLib.Submodule.mem_graphSubmodule J L₀ T).2 ⟨x, rfl⟩,
      a - (x : E), _root_.Submodule.sub_mem _ ha x.2, ?_⟩
    rw [hJbx]
    abel

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` and `L₀` are complementary
(`E = Γ(T) ⊕ L₀`) if and only if `T` is bijective. -/
theorem isCompl_graphSubmodule_self_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    IsCompl (PaperLib.Submodule.graphSubmodule J L₀ T) L₀ ↔ Function.Bijective T := by
  rw [isCompl_iff, disjoint_graphSubmodule_self_iff hL₀ hJ T,
    codisjoint_graphSubmodule_self_iff hL₀ hJ T, Function.Bijective]

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` and `L₀` are complementary
if and only if `T` is a unit in `Module.End R L₀`. -/
theorem isCompl_graphSubmodule_self_iff_isUnit (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    IsCompl (PaperLib.Submodule.graphSubmodule J L₀ T) L₀ ↔ IsUnit T := by
  rw [isCompl_graphSubmodule_self_iff hL₀ hJ T, _root_.Module.End.isUnit_iff]

/-! ### 5. Doubled Frame Decomposition and the `id + T²` Maximal Total Reality Criterion -/

/-- Under `J ∘ₗ J = -id`, a maximal totally real submodule `L₀` induces the canonical `R`-linear
direct-sum equivalence `PaperLib.IsMaximalTotallyReal.prodLinearEquiv hL₀ hJ : (L₀ × L₀) ≃ₗ[R] E`
sending `(u, v)` to `(u : E) + J (v : E)`, with inverse `w ↦ (P_{L₀}(w), -P_{L₀}(J w))`. -/
noncomputable def prodLinearEquiv (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) : (L₀ × L₀) ≃ₗ[R] E :=
  _root_.LinearEquiv.ofLinearMap
    (L₀.subtype.coprod (J ∘ₗ L₀.subtype))
    ((L₀.projectionOnto (L₀.map J) hL₀.isCompl).prod
      (-(L₀.projectionOnto (L₀.map J) hL₀.isCompl ∘ₗ J)))
    (_root_.LinearMap.ext fun v ↦ by
      simpa [sub_eq_add_neg] using hL₀.sub_map_projection_map hJ v)
    (_root_.LinearMap.ext fun p ↦ by
      rcases p with ⟨u, w⟩
      have hJJ : J (J (w : E)) = -(w : E) := _root_.LinearMap.congr_fun hJ (w : E)
      have hJw : J (w : E) ∈ L₀.map J := ⟨w, w.2, rfl⟩
      have hJu : J (u : E) ∈ L₀.map J := ⟨u, u.2, rfl⟩
      ext
      · simp [_root_.Submodule.projection_apply_of_mem_right hL₀.isCompl hJw]
      · simp [hJJ, _root_.Submodule.projection_apply_of_mem_right hL₀.isCompl hJu])

/-- Definitional formula for
`(PaperLib.IsMaximalTotallyReal.prodLinearEquiv hL₀ hJ).toLinearMap`. -/
theorem toLinearMap_prodLinearEquiv (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    (prodLinearEquiv hL₀ hJ).toLinearMap = L₀.subtype.coprod (J ∘ₗ L₀.subtype) := by
  rfl

/-- Evaluation of `PaperLib.IsMaximalTotallyReal.prodLinearEquiv hL₀ hJ` on `p : L₀ × L₀` is
`(p.1 : E) + J (p.2 : E)`. -/
@[simp, grind =]
theorem prodLinearEquiv_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (p : L₀ × L₀) :
    prodLinearEquiv hL₀ hJ p = (p.1 : E) + J (p.2 : E) := by
  rfl

/-- Evaluation of `(PaperLib.IsMaximalTotallyReal.prodLinearEquiv hL₀ hJ).symm` decomposes
`v : E` into its `(L₀, J(L₀))` projection coordinates `(P_{L₀} v, -P_{L₀} (J v))`. -/
@[simp, grind =]
theorem prodLinearEquiv_symm_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (v : E) :
    (prodLinearEquiv hL₀ hJ).symm v =
      (L₀.projectionOnto (L₀.map J) hL₀.isCompl v,
        -L₀.projectionOnto (L₀.map J) hL₀.isCompl (J v)) := by
  rfl

/-- The `2 × 2` block endomorphism `(x, y) ↦ (x - T y, T x + y)` on `L₀ × L₀` representing the
doubled frame of `PaperLib.Submodule.graphIncl J L₀ T` in `(L₀, J(L₀))` coordinates. -/
def graphDoubledBlock (T : _root_.Module.End R L₀) : _root_.Module.End R (L₀ × L₀) :=
  (_root_.LinearMap.fst R L₀ L₀ - T ∘ₗ _root_.LinearMap.snd R L₀ L₀).prod
    (T ∘ₗ _root_.LinearMap.fst R L₀ L₀ + _root_.LinearMap.snd R L₀ L₀)

/-- Definitional formula for `PaperLib.IsMaximalTotallyReal.graphDoubledBlock T`. -/
theorem graphDoubledBlock_def (T : _root_.Module.End R L₀) :
    graphDoubledBlock T =
      (_root_.LinearMap.fst R L₀ L₀ - T ∘ₗ _root_.LinearMap.snd R L₀ L₀).prod
        (T ∘ₗ _root_.LinearMap.fst R L₀ L₀ + _root_.LinearMap.snd R L₀ L₀) := by
  rfl

/-- Evaluation of `PaperLib.IsMaximalTotallyReal.graphDoubledBlock T` on `p : L₀ × L₀` is
`(p.1 - T p.2, T p.1 + p.2)`. -/
@[simp, grind =]
theorem graphDoubledBlock_apply (T : _root_.Module.End R L₀) (p : L₀ × L₀) :
    graphDoubledBlock T p = (p.1 - T p.2, T p.1 + p.2) := by
  rfl

/-- Under `J ∘ₗ J = -id`, the doubled frame
`(PaperLib.Submodule.graphIncl J L₀ T).coprod (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T)` factors
as `PaperLib.IsMaximalTotallyReal.prodLinearEquiv hL₀ hJ` composed with
`PaperLib.IsMaximalTotallyReal.graphDoubledBlock T`. -/
theorem graphIncl_coprod_eq_prodLinearEquiv_comp_graphDoubledBlock
    (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (T : _root_.Module.End R L₀) :
    (PaperLib.Submodule.graphIncl J L₀ T).coprod (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T) =
      (prodLinearEquiv hL₀ hJ).toLinearMap ∘ₗ graphDoubledBlock T := by
  apply _root_.LinearMap.ext
  rintro ⟨x, y⟩
  have hJJ : J (J (T y : E)) = -(T y : E) := _root_.LinearMap.congr_fun hJ _
  simp only [_root_.LinearMap.coprod_apply, PaperLib.Submodule.graphIncl_apply,
    _root_.LinearMap.comp_apply, _root_.LinearEquiv.coe_coe, prodLinearEquiv_apply,
    graphDoubledBlock_apply, _root_.Submodule.coe_sub, _root_.Submodule.coe_add, map_add, hJJ]
  abel

/-- Pointwise identity
`(PaperLib.Submodule.graphIncl J L₀ T).coprod (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T) (x, y) =
((x - T y : L₀) : E) + J ((T x + y : L₀) : E)`. -/
theorem graphIncl_coprod_apply (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) (p : L₀ × L₀) :
    (PaperLib.Submodule.graphIncl J L₀ T).coprod (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T) p =
      ((p.1 - T p.2 : L₀) : E) + J ((T p.1 + p.2 : L₀) : E) := by
  rw [graphIncl_coprod_eq_prodLinearEquiv_comp_graphDoubledBlock hL₀ hJ T]
  rfl

/-- `PaperLib.IsMaximalTotallyReal.graphDoubledBlock T` is injective on `L₀ × L₀` if and only if
`LinearMap.id + T ∘ₗ T` is injective on `L₀`. -/
theorem injective_graphDoubledBlock_iff (T : _root_.Module.End R L₀) :
    Function.Injective (graphDoubledBlock T) ↔
      Function.Injective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  rw [← _root_.LinearMap.ker_eq_bot, ← _root_.LinearMap.ker_eq_bot, eq_bot_iff, eq_bot_iff]
  constructor
  · intro h y hy
    rw [_root_.LinearMap.mem_ker, _root_.LinearMap.add_apply, _root_.LinearMap.id_apply,
      _root_.LinearMap.comp_apply] at hy
    have hpair : (T y, y) ∈ _root_.LinearMap.ker (graphDoubledBlock T) := by
      rw [_root_.LinearMap.mem_ker, graphDoubledBlock_apply, sub_self, add_comm, hy]
      rfl
    exact congrArg Prod.snd (h hpair)
  · intro h p hp
    rcases p with ⟨x, y⟩
    rw [_root_.LinearMap.mem_ker, graphDoubledBlock_apply, Prod.mk_eq_zero] at hp
    have hx : x = T y := sub_eq_zero.1 hp.1
    have hy_ker : y ∈ _root_.LinearMap.ker (_root_.LinearMap.id +
      T ∘ₗ T : _root_.Module.End R L₀) :=
      by
        rw [_root_.LinearMap.mem_ker, _root_.LinearMap.add_apply, _root_.LinearMap.id_apply,
          _root_.LinearMap.comp_apply, ← hx, add_comm]
        exact hp.2
    have hy0 : y = 0 := h hy_ker
    subst hy0
    simp [hx]

/-- `PaperLib.IsMaximalTotallyReal.graphDoubledBlock T` is surjective on `L₀ × L₀` if and only if
`LinearMap.id + T ∘ₗ T` is surjective on `L₀`. -/
theorem surjective_graphDoubledBlock_iff (T : _root_.Module.End R L₀) :
    Function.Surjective (graphDoubledBlock T) ↔
      Function.Surjective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  constructor
  · intro h v
    obtain ⟨⟨x, y⟩, hxy⟩ := h (0, v)
    rw [graphDoubledBlock_apply, Prod.mk.injEq] at hxy
    have hx : x = T y := sub_eq_zero.1 hxy.1
    refine ⟨y, ?_⟩
    rw [_root_.LinearMap.add_apply, _root_.LinearMap.id_apply, _root_.LinearMap.comp_apply, ← hx,
      add_comm]
    exact hxy.2
  · intro h ⟨u, v⟩
    obtain ⟨y, hy⟩ := h (v - T u)
    rw [_root_.LinearMap.add_apply, _root_.LinearMap.id_apply, _root_.LinearMap.comp_apply] at hy
    refine ⟨(u + T y, y), ?_⟩
    rw [graphDoubledBlock_apply]
    refine Prod.ext (add_sub_cancel_right u (T y)) ?_
    change T (u + T y) + y = v
    rw [map_add]
    calc
      T u + T (T y) + y = T u + (y + T (T y)) := by abel
      _ = T u + (v - T u) := by rw [hy]
      _ = v := add_sub_cancel _ _

/-- `PaperLib.IsMaximalTotallyReal.graphDoubledBlock T` is bijective on `L₀ × L₀` if and only if
`LinearMap.id + T ∘ₗ T` is bijective on `L₀`. -/
theorem bijective_graphDoubledBlock_iff (T : _root_.Module.End R L₀) :
    Function.Bijective (graphDoubledBlock T) ↔
      Function.Bijective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  rw [Function.Bijective, Function.Bijective, injective_graphDoubledBlock_iff,
    surjective_graphDoubledBlock_iff]

/-- Under `J ∘ₗ J = -id`, the graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T` is
totally real with respect to `J` if and only if `LinearMap.id + T ∘ₗ T` is injective on `L₀`. -/
theorem isTotallyReal_graphSubmodule_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    TauCeti.IsTotallyReal J (PaperLib.Submodule.graphSubmodule J L₀ T) ↔
      Function.Injective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  rw [← injective_graphDoubledBlock_iff T]
  have hfact := graphIncl_coprod_eq_prodLinearEquiv_comp_graphDoubledBlock hL₀ hJ T
  have hinj_equiv :
      Function.Injective
          ((PaperLib.Submodule.graphIncl J L₀ T).coprod
            (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T)) ↔
        Function.Injective (graphDoubledBlock T) := by
    rw [hfact, _root_.LinearMap.coe_comp, _root_.LinearEquiv.coe_coe]
    exact (prodLinearEquiv hL₀ hJ).injective.of_comp_iff (graphDoubledBlock T)
  rw [← hinj_equiv, TauCeti.isTotallyReal_iff]
  have hrange : _root_.LinearMap.range (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T) =
      (PaperLib.Submodule.graphSubmodule J L₀ T).map J := by
    rw [PaperLib.Submodule.graphSubmodule_def, _root_.LinearMap.range_comp]
  have hinjA : Function.Injective (PaperLib.Submodule.graphIncl J L₀ T) :=
    graphIncl_injective hL₀ T
  have hinjJA : Function.Injective (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T) :=
    (PaperLib.LinearMap.injective_of_comp_self_eq_neg_id hJ).comp hinjA
  constructor
  · intro hdisj
    rw [← _root_.LinearMap.ker_eq_bot, _root_.LinearMap.ker_coprod_of_disjoint_range]
    · simp [_root_.LinearMap.ker_eq_bot.mpr hinjA, _root_.LinearMap.ker_eq_bot.mpr hinjJA]
    · rwa [hrange, ← PaperLib.Submodule.graphSubmodule_def]
  · intro hinj
    rw [_root_.Submodule.disjoint_def]
    intro v hv hvJ
    rw [PaperLib.Submodule.graphSubmodule_def] at hv hvJ
    rcases hv with ⟨x, rfl⟩
    rcases hvJ with ⟨_, ⟨y, rfl⟩, hyx⟩
    have hker :
        (x, -y) ∈ _root_.LinearMap.ker
          ((PaperLib.Submodule.graphIncl J L₀ T).coprod
            (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T)) := by
      rw [_root_.LinearMap.mem_ker, _root_.LinearMap.coprod_apply, _root_.LinearMap.comp_apply,
        map_neg, map_neg, hyx, add_neg_cancel]
    rw [_root_.LinearMap.ker_eq_bot.2 hinj, _root_.Submodule.mem_bot] at hker
    have hx : x = 0 := congrArg Prod.fst hker
    simp [hx]

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` and its `J`-image span `E`
(`J`-genericity) if and only if `LinearMap.id + T ∘ₗ T` is surjective on `L₀`. -/
theorem graphSubmodule_sup_map_eq_top_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    PaperLib.Submodule.graphSubmodule J L₀ T ⊔ (PaperLib.Submodule.graphSubmodule J L₀ T).map J =
        ⊤ ↔
      Function.Surjective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  rw [← surjective_graphDoubledBlock_iff T]
  have hfact := graphIncl_coprod_eq_prodLinearEquiv_comp_graphDoubledBlock hL₀ hJ T
  have hsurj_equiv :
      Function.Surjective
          ((PaperLib.Submodule.graphIncl J L₀ T).coprod
            (J ∘ₗ PaperLib.Submodule.graphIncl J L₀ T)) ↔
        Function.Surjective (graphDoubledBlock T) := by
    rw [hfact, _root_.LinearMap.coe_comp, _root_.LinearEquiv.coe_coe]
    exact ⟨fun h q ↦ by
      obtain ⟨p, hp⟩ := h (prodLinearEquiv hL₀ hJ q)
      exact ⟨p, (prodLinearEquiv hL₀ hJ).injective hp⟩,
      fun h ↦ (prodLinearEquiv hL₀ hJ).surjective.comp h⟩
  rw [← hsurj_equiv, ← _root_.LinearMap.range_eq_top, _root_.LinearMap.range_coprod,
    _root_.LinearMap.range_comp (PaperLib.Submodule.graphIncl J L₀ T) J,
    PaperLib.Submodule.graphSubmodule_def]

/-- Codisjointness formulation of `J`-genericity for `PaperLib.Submodule.graphSubmodule J L₀ T`. -/
theorem codisjoint_graphSubmodule_map_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    Codisjoint (PaperLib.Submodule.graphSubmodule J L₀ T)
        ((PaperLib.Submodule.graphSubmodule J L₀ T).map J) ↔
      Function.Surjective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  rw [codisjoint_iff, graphSubmodule_sup_map_eq_top_iff hL₀ hJ T]

/-- Under `J ∘ₗ J = -id`, the graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T` is
maximal totally real with respect to `J` if and only if `LinearMap.id + T ∘ₗ T` is bijective on
`L₀`. -/
theorem isMaximalTotallyReal_graphSubmodule_iff (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    TauCeti.IsMaximalTotallyReal J (PaperLib.Submodule.graphSubmodule J L₀ T) ↔
      Function.Bijective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End R L₀) := by
  have hinjA : Function.Injective (PaperLib.Submodule.graphIncl J L₀ T) :=
    graphIncl_injective hL₀ T
  have hinjJA : Function.Injective (J ∘ PaperLib.Submodule.graphIncl J L₀ T) :=
    (PaperLib.LinearMap.injective_of_comp_self_eq_neg_id hJ).comp hinjA
  rw [PaperLib.Submodule.graphSubmodule_def,
    ← TauCeti.bijective_coprod_iff_isMaximalTotallyReal_range hinjA hinjJA,
    graphIncl_coprod_eq_prodLinearEquiv_comp_graphDoubledBlock hL₀ hJ T,
    _root_.LinearMap.coe_comp, _root_.LinearEquiv.coe_coe,
    (prodLinearEquiv hL₀ hJ).bijective.of_comp_iff' (graphDoubledBlock T),
    bijective_graphDoubledBlock_iff]

/-- Under `J ∘ₗ J = -id`, `PaperLib.Submodule.graphSubmodule J L₀ T` is maximal totally real with
respect to `J` if and only if `1 + T ^ 2` is a unit in the endomorphism ring `Module.End R L₀`. -/
theorem isMaximalTotallyReal_graphSubmodule_iff_isUnit (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (T : _root_.Module.End R L₀) :
    TauCeti.IsMaximalTotallyReal J (PaperLib.Submodule.graphSubmodule J L₀ T) ↔
      IsUnit (1 + T ^ 2) := by
  have heq : (1 + T ^ 2 : _root_.Module.End R L₀) = _root_.LinearMap.id + T ∘ₗ T := by
    rw [_root_.Module.End.one_eq_id, sq, _root_.Module.End.mul_eq_comp]
  rw [heq, isMaximalTotallyReal_graphSubmodule_iff hL₀ hJ T, _root_.Module.End.isUnit_iff]

end ChartBijection

end IsMaximalTotallyReal

/-! ### 6. Non-Tautology Counterexample and Positive-Definite Self-Adjoint Sufficiency -/

section CounterexampleAndPosDef

/-- On the doubled product `(M × M) × (M × M)` with horizontal basepoint
`L₀ = (⊤ : Submodule R (M × M)).prod ⊥`, the skew-swap operator `(m₁, m₂) ↦ (-m₂, m₁)` on the
first factor defines an `R`-linear slope `PaperLib.prodTopBotSkewSwapSlope : Module.End R L₀`
satisfying `id + T₀² = 0`. -/
def prodTopBotSkewSwapSlope {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    _root_.Module.End R (((⊤ : _root_.Submodule R (M × M)).prod
      (⊥ : _root_.Submodule R (M × M))) : _root_.Submodule R ((M × M) × (M × M))) :=
  let L₀ : _root_.Submodule R ((M × M) × (M × M)) := (⊤ : _root_.Submodule R (M × M)).prod ⊥
  ((_root_.LinearMap.inl R (M × M) (M × M)).codRestrict L₀ fun _ ↦ ⟨trivial, rfl⟩) ∘ₗ
    (_root_.LinearEquiv.skewSwap R M M).toLinearMap ∘ₗ
    _root_.LinearMap.fst R (M × M) (M × M) ∘ₗ L₀.subtype

/-- Definitional formula for `PaperLib.prodTopBotSkewSwapSlope`. -/
theorem prodTopBotSkewSwapSlope_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    prodTopBotSkewSwapSlope (R := R) (M := M) =
      let L₀ : _root_.Submodule R ((M × M) × (M × M)) := (⊤ : _root_.Submodule R (M × M)).prod ⊥
      ((_root_.LinearMap.inl R (M × M) (M × M)).codRestrict L₀ fun _ ↦ ⟨trivial, rfl⟩) ∘ₗ
        (_root_.LinearEquiv.skewSwap R M M).toLinearMap ∘ₗ
        _root_.LinearMap.fst R (M × M) (M × M) ∘ₗ L₀.subtype := by
  rfl

/-- Coerced evaluation of `PaperLib.prodTopBotSkewSwapSlope` applies `(x₁, x₂) ↦ (-x₂, x₁)` on
the first factor and `0` on the second factor. -/
@[simp, grind =]
theorem coe_prodTopBotSkewSwapSlope_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (x : (((⊤ : _root_.Submodule R (M × M)).prod (⊥ : _root_.Submodule R (M × M))) :
      _root_.Submodule R ((M × M) × (M × M)))) :
    (prodTopBotSkewSwapSlope x : (M × M) × (M × M)) =
      ((-(x : (M × M) × (M × M)).1.2, (x : (M × M) × (M × M)).1.1), 0) := by
  rfl

/-- The skew-swap slope `PaperLib.prodTopBotSkewSwapSlope` satisfies `id + T₀² = 0`. -/
@[simp]
theorem id_add_sq_prodTopBotSkewSwapSlope {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    (_root_.LinearMap.id +
        prodTopBotSkewSwapSlope (R := R) (M := M) ∘ₗ
          prodTopBotSkewSwapSlope (R := R) (M := M) :
      _root_.Module.End R (((⊤ : _root_.Submodule R (M × M)).prod
        (⊥ : _root_.Submodule R (M × M))) : _root_.Submodule R ((M × M) × (M × M)))) = 0 := by
  apply _root_.LinearMap.ext
  intro x
  have hx2 : (x : (M × M) × (M × M)).2 = 0 := x.2.2
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext <;> simp
  · simp [hx2]

/-- For `J = (LinearEquiv.skewSwap R (M × M) (M × M)).toLinearMap` and
`L₀ = (⊤ : Submodule R (M × M)).prod ⊥`, the graphical submodule of
`PaperLib.prodTopBotSkewSwapSlope` is `J`-invariant (`(Γ(T₀)).map J = Γ(T₀)`). -/
theorem map_graphSubmodule_prodTopBotSkewSwapSlope {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] :
    let J := (_root_.LinearEquiv.skewSwap R (M × M) (M × M)).toLinearMap
    let L₀ : _root_.Submodule R ((M × M) × (M × M)) := (⊤ : _root_.Submodule R (M × M)).prod ⊥
    (PaperLib.Submodule.graphSubmodule J L₀ prodTopBotSkewSwapSlope).map J =
      PaperLib.Submodule.graphSubmodule J L₀ prodTopBotSkewSwapSlope := by
  intro J L₀
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ _).1 hv
    have hx2 : (x : (M × M) × (M × M)).2 = 0 := x.2.2
    rw [PaperLib.Submodule.mem_graphSubmodule]
    refine ⟨-prodTopBotSkewSwapSlope x, ?_⟩
    apply Prod.ext
    · apply Prod.ext <;> simp [J, L₀, hx2]
    · apply Prod.ext <;> simp [J, L₀, hx2]
  · intro hw
    obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ _).1 hw
    have hx2 : (x : (M × M) × (M × M)).2 = 0 := x.2.2
    refine ⟨PaperLib.Submodule.graphIncl J L₀ prodTopBotSkewSwapSlope (prodTopBotSkewSwapSlope x),
      PaperLib.Submodule.graphIncl_mem_graphSubmodule J L₀ _ _, ?_⟩
    apply Prod.ext
    · apply Prod.ext <;> simp [J, L₀]
    · apply Prod.ext <;> simp [J, L₀, hx2]

/-- Concrete non-tautology counterexample on `(ℝ × ℝ) × (ℝ × ℝ)`: with
`J = (LinearEquiv.skewSwap ℝ (ℝ × ℝ) (ℝ × ℝ)).toLinearMap`,
`L₀ = (⊤ : Submodule ℝ (ℝ × ℝ)).prod ⊥`, and `T₀ = PaperLib.prodTopBotSkewSwapSlope`, the
graphical submodule `PaperLib.Submodule.graphSubmodule J L₀ T₀` is complementary to `L₀.map J`,
yet is `J`-invariant and fails to be totally real. -/
theorem not_isTotallyReal_graphSubmodule_prodTopBotSkewSwapSlope_real :
    let J := (_root_.LinearEquiv.skewSwap ℝ (ℝ × ℝ) (ℝ × ℝ)).toLinearMap
    let L₀ : _root_.Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ)) := (⊤ : _root_.Submodule ℝ (ℝ × ℝ)).prod ⊥
    let T₀ : _root_.Module.End ℝ L₀ := prodTopBotSkewSwapSlope
    IsCompl (PaperLib.Submodule.graphSubmodule J L₀ T₀) (L₀.map J) ∧
      (PaperLib.Submodule.graphSubmodule J L₀ T₀).map J =
        PaperLib.Submodule.graphSubmodule J L₀ T₀ ∧
      ¬ TauCeti.IsTotallyReal J (PaperLib.Submodule.graphSubmodule J L₀ T₀) := by
  intro J L₀ T₀
  have hL₀ : TauCeti.IsMaximalTotallyReal J L₀ :=
    TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
  refine ⟨IsMaximalTotallyReal.isCompl_graphSubmodule_map hL₀ T₀,
    map_graphSubmodule_prodTopBotSkewSwapSlope, ?_⟩
  rw [IsMaximalTotallyReal.isTotallyReal_graphSubmodule_iff hL₀
      PaperLib.LinearEquiv.skewSwap_toLinearMap_comp_self T₀,
    id_add_sq_prodTopBotSkewSwapSlope]
  intro hinj
  let e₁ : L₀ := ⟨((1, 0), (0, 0)), ⟨trivial, rfl⟩⟩
  have he₁ : e₁ = 0 := hinj (by simp)
  have h10 : (1 : ℝ) = 0 := congrArg (fun z : L₀ ↦ (z : (ℝ × ℝ) × (ℝ × ℝ)).1.1) he₁
  exact one_ne_zero h10

/-- Over an ordered field `K`, if `M` is finite-dimensional and admits a positive-definite
`K`-bilinear form `g` with respect to which `T : Module.End K M` is self-adjoint
(`∀ x y, g (T x) y = g x (T y)`), then `1 + T ^ 2` is a unit in `Module.End K M`. -/
theorem isUnit_one_add_sq_of_posDef_of_isSelfAdjoint
    {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {g : _root_.LinearMap.BilinForm K M} (hg : ∀ x : M, x ≠ 0 → 0 < g x x)
    {T : _root_.Module.End K M} (hT : ∀ x y : M, g (T x) y = g x (T y)) :
    IsUnit (1 + T ^ 2) := by
  have hinj : Function.Injective (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End K M) := by
    rw [← _root_.LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [_root_.LinearMap.mem_ker, _root_.LinearMap.add_apply, _root_.LinearMap.id_apply,
      _root_.LinearMap.comp_apply] at hx
    by_contra hx0
    have hgx : 0 < g x x := hg x hx0
    have hgTx : 0 ≤ g (T x) (T x) := by
      rcases eq_or_ne (T x) 0 with h0 | hne
      · simp [h0]
      · exact (hg (T x) hne).le
    have hsum : g x x + g (T x) (T x) = 0 := by
      calc
        g x x + g (T x) (T x) = g x x + g x (T (T x)) := by rw [hT]
        _ = g x (x + T (T x)) := (map_add (g x) x (T (T x))).symm
        _ = g x 0 := by rw [hx]
        _ = 0 := map_zero (g x)
    exact (add_pos_of_pos_of_nonneg hgx hgTx).ne' hsum
  have heq : (1 + T ^ 2 : _root_.Module.End K M) = _root_.LinearMap.id + T ∘ₗ T := by
    rw [_root_.Module.End.one_eq_id, sq, _root_.Module.End.mul_eq_comp]
  rw [heq]
  exact (_root_.Module.End.isUnit_iff (_root_.LinearMap.id + T ∘ₗ T : _root_.Module.End K M)).2
    ⟨hinj, _root_.LinearMap.injective_iff_surjective.1 hinj⟩

/-- Over an ordered field `K`, if `L₀ ≤ E` is a finite-dimensional maximal totally real subspace
for `J ∘ₗ J = -id` carrying a positive-definite `K`-bilinear form `g` for which
`T : Module.End K L₀` is self-adjoint, then `PaperLib.Submodule.graphSubmodule J L₀ T` is
automatically maximal totally real for `J`. -/
theorem IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_of_posDef_of_isSelfAdjoint
    {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] {J : E →ₗ[K] E} {L₀ : _root_.Submodule K E}
    (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    [FiniteDimensional K L₀]
    {g : _root_.LinearMap.BilinForm K L₀} (hg : ∀ x : L₀, x ≠ 0 → 0 < g x x)
    {T : _root_.Module.End K L₀} (hT : ∀ x y : L₀, g (T x) y = g x (T y)) :
    TauCeti.IsMaximalTotallyReal J (PaperLib.Submodule.graphSubmodule J L₀ T) :=
  (IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_iff_isUnit hL₀ hJ T).2
    (isUnit_one_add_sq_of_posDef_of_isSelfAdjoint hg hT)

/-- Concrete positive witness on `ℝ × ℝ` with `J = (LinearEquiv.skewSwap ℝ ℝ ℝ).toLinearMap`,
`L₀ = (⊤ : Submodule ℝ ℝ).prod ⊥`, and `T = LinearMap.id`: the diagonal graphical subspace
`PaperLib.Submodule.graphSubmodule J L₀ LinearMap.id` is maximal totally real and simultaneously
complementary to both `L₀` and `L₀.map J`. -/
theorem isMaximalTotallyReal_graphSubmodule_id_skewSwap_real :
    let J := (_root_.LinearEquiv.skewSwap ℝ ℝ ℝ).toLinearMap
    let L₀ : _root_.Submodule ℝ (ℝ × ℝ) := (⊤ : _root_.Submodule ℝ ℝ).prod ⊥
    TauCeti.IsMaximalTotallyReal J
        (PaperLib.Submodule.graphSubmodule J L₀ (_root_.LinearMap.id : _root_.Module.End ℝ L₀)) ∧
      IsCompl
        (PaperLib.Submodule.graphSubmodule J L₀ (_root_.LinearMap.id : _root_.Module.End ℝ L₀))
        L₀ ∧
      IsCompl
        (PaperLib.Submodule.graphSubmodule J L₀ (_root_.LinearMap.id : _root_.Module.End ℝ L₀))
        (L₀.map J) := by
  intro J L₀
  have hL₀ : TauCeti.IsMaximalTotallyReal J L₀ :=
    TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
  let g : _root_.LinearMap.BilinForm ℝ L₀ :=
    (_root_.LinearMap.mul ℝ ℝ).compl₁₂
      (_root_.LinearMap.fst ℝ ℝ ℝ ∘ₗ L₀.subtype)
      (_root_.LinearMap.fst ℝ ℝ ℝ ∘ₗ L₀.subtype)
  have hg : ∀ x : L₀, x ≠ 0 → 0 < g x x := by
    intro x hx
    have hx1 : (x : ℝ × ℝ).1 ≠ 0 := by
      intro h0
      apply hx
      exact Subtype.ext (Prod.ext h0 x.2.2)
    change 0 < (x : ℝ × ℝ).1 * (x : ℝ × ℝ).1
    exact mul_self_pos.2 hx1
  have hT : ∀ x y : L₀,
      g ((_root_.LinearMap.id : _root_.Module.End ℝ L₀) x) y =
        g x ((_root_.LinearMap.id : _root_.Module.End ℝ L₀) y) :=
    fun _ _ ↦ rfl
  refine ⟨IsMaximalTotallyReal.isMaximalTotallyReal_graphSubmodule_of_posDef_of_isSelfAdjoint hL₀
      PaperLib.LinearEquiv.skewSwap_toLinearMap_comp_self hg hT,
    (IsMaximalTotallyReal.isCompl_graphSubmodule_self_iff hL₀
      PaperLib.LinearEquiv.skewSwap_toLinearMap_comp_self
      (_root_.LinearMap.id : _root_.Module.End ℝ L₀)).2 Function.bijective_id,
    IsMaximalTotallyReal.isCompl_graphSubmodule_map hL₀
      (_root_.LinearMap.id : _root_.Module.End ℝ L₀)⟩

end CounterexampleAndPosDef

end PaperLib
