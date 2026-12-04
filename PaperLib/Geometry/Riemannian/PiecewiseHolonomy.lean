/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CartanHadamard
public import PaperLib.Geometry.Riemannian.CurveParallelTransport
public import PaperLib.Geometry.Riemannian.ParallelTransport

import TauCeti.Geometry.Manifold.Orientation.Cover.FundamentalGroup

/-!
# Piecewise Smooth Curves, Dual Parallel Transport, and Holonomy Groups

This module develops piecewise smooth curve parallel transport, cotangent dual parallel
transport, and holonomy groups on smooth Riemannian manifolds (`IsRiemannianManifold`) and
Cartan–Hadamard manifolds (`Manifold.IsHadamardManifold`):

1. **Tangent-space casts and piecewise smooth curves**: `Manifold.tangentSpaceCastIso`,
   `Manifold.SmoothCurveSegment`, and `Manifold.PiecewiseSmoothCurve`, with `ofSmooth`, `concat`,
   and `reverse` combinators.
2. **Piecewise parallel transport**: `Manifold.listParallelTransport` and
   `Manifold.piecewiseParallelTransport`, together with single-segment, concatenation, and reversal
   laws.
3. **Dual parallel transport and holonomy**: `Manifold.hadamardGeodesicParallelTransport`
   unifying smooth, piecewise, and geodesic parallel transport on Cartan–Hadamard manifolds,
   `Manifold.piecewiseDualParallelTransport` on `StrongDual ℝ (TangentSpace I ·)`,
   `Manifold.hadamardDualParallelTransport` along unique Hadamard geodesics, and the holonomy
   subgroup `Manifold.holonomyGroup`, proving `Manifold.det_eq_one_of_mem_holonomyGroup`
   (`Hol_x(M) ⊆ SO(T_x M)` on simply connected manifolds).

## Main declarations

* `Manifold.tangentSpaceCastIso`, `Manifold.SmoothCurveSegment`, `Manifold.PiecewiseSmoothCurve`.
* `Manifold.piecewiseParallelTransport`, `Manifold.piecewiseParallelTransport_concat`,
  `Manifold.piecewiseParallelTransport_reverse`.
* `Manifold.hadamardGeodesicParallelTransport`,
  `Manifold.hadamardGeodesicParallelTransport_eq_piecewiseParallelTransport`,
  `Manifold.hadamardGeodesicParallelTransport_eq_geodesicParallelTransport`.
* `Manifold.piecewiseDualParallelTransport`, `Manifold.hadamardDualParallelTransport`.
* `Manifold.holonomyGroup`, `Manifold.mem_holonomyGroup_iff`,
  `Manifold.det_eq_one_of_mem_holonomyGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Tangent-space casts and piecewise smooth curves -/

section CastIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma tangentSpaceCast_self (x : M) (v : TangentSpace I x) :
    tangentSpaceCast I x x v = v := rfl

private lemma tangentSpaceCast_trans {x y z : M} (h₁ : x = y) (h₂ : y = z)
    (v : TangentSpace I x) :
    tangentSpaceCast I y z (tangentSpaceCast I x y v) = tangentSpaceCast I x z v := by
  subst h₁
  subst h₂
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Linear isometry equivalence between tangent spaces at provably equal basepoints. -/
def tangentSpaceCastIso {x y : M} (h : x = y) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y where
  toLinearEquiv := (tangentSpaceCast I x y).toLinearEquiv
  norm_map' v := by
    subst h
    rfl

/-- Definitional formula for `tangentSpaceCastIso`. -/
theorem tangentSpaceCastIso_def {x y : M} (h : x = y) (v : TangentSpace I x) :
    tangentSpaceCastIso I h v = tangentSpaceCast I x y v := by
  rw [tangentSpaceCastIso]
  rfl

/-- Applying `tangentSpaceCastIso` reduces to `tangentSpaceCast`. -/
@[simp]
theorem tangentSpaceCastIso_apply {x y : M} (h : x = y) (v : TangentSpace I x) :
    tangentSpaceCastIso I h v = tangentSpaceCast I x y v := by
  rw [tangentSpaceCastIso]
  rfl

/-- `tangentSpaceCastIso` along a self-equality is the identity isometry. -/
@[simp]
theorem tangentSpaceCastIso_refl (x : M) (h : x = x) :
    tangentSpaceCastIso I h = LinearIsometryEquiv.refl ℝ (TangentSpace I x) := by
  ext v
  exact tangentSpaceCast_self I x v

/-- Inverse of `tangentSpaceCastIso`. -/
@[simp]
theorem tangentSpaceCastIso_symm {x y : M} (h : x = y) :
    (tangentSpaceCastIso I h).symm = tangentSpaceCastIso I h.symm := by
  subst h
  ext v
  rfl

/-- Composition of `tangentSpaceCastIso` along transitive basepoint equalities. -/
@[simp]
theorem tangentSpaceCastIso_trans {x y z : M} (h₁ : x = y) (h₂ : y = z) :
    (tangentSpaceCastIso I h₁).trans (tangentSpaceCastIso I h₂) =
      tangentSpaceCastIso I (h₁.trans h₂) := by
  subst h₁
  subst h₂
  ext v
  simp

end CastIsometry

section PiecewiseCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

section Structures

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth (`C^∞`) parameterized curve segment restricted to a compact interval `[a, b]`. -/
structure SmoothCurveSegment where
  /-- Underlying global smooth curve `γ : ℝ → M`. -/
  curve : ℝ → M
  /-- Global `C^∞` regularity of `curve`. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ curve
  /-- Left parameter endpoint. -/
  a : ℝ
  /-- Right parameter endpoint. -/
  b : ℝ
  /-- Orientation of the parameter interval `[a, b]`. -/
  hab : a ≤ b

/-- A piecewise `C^∞` curve represented as a nonempty finite list of smooth curve segments with
matching consecutive endpoints. -/
structure PiecewiseSmoothCurve where
  /-- Nonempty finite list of smooth segments. -/
  segments : List (SmoothCurveSegment I M)
  /-- Nonemptiness of the segment list. -/
  nonempty : segments ≠ []
  /-- Consecutive segment endpoint matching. -/
  chain : segments.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a)

end Structures

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Reversal of a smooth curve segment: `t ↦ s.curve (-t)` on `[-s.b, -s.a]`. -/
@[expose] def SmoothCurveSegment.reverse (s : SmoothCurveSegment I M) : SmoothCurveSegment I M where
  curve t := s.curve (-t)
  smooth := s.smooth.comp contDiff_neg.contMDiff
  a := -s.b
  b := -s.a
  hab := neg_le_neg s.hab

/-- Definitional unfolding of `SmoothCurveSegment.reverse`. -/
theorem SmoothCurveSegment.reverse_def (s : SmoothCurveSegment I M) :
    s.reverse = ⟨fun t ↦ s.curve (-t), s.smooth.comp contDiff_neg.contMDiff,
      -s.b, -s.a, neg_le_neg s.hab⟩ := by
  rw [SmoothCurveSegment.reverse]

@[simp]
theorem SmoothCurveSegment.reverse_curve (s : SmoothCurveSegment I M) (t : ℝ) :
    s.reverse.curve t = s.curve (-t) := by
  rw [SmoothCurveSegment.reverse]

@[simp]
theorem SmoothCurveSegment.reverse_a (s : SmoothCurveSegment I M) :
    s.reverse.a = -s.b := by
  rw [SmoothCurveSegment.reverse]

@[simp]
theorem SmoothCurveSegment.reverse_b (s : SmoothCurveSegment I M) :
    s.reverse.b = -s.a := by
  rw [SmoothCurveSegment.reverse]

/-- Initial point of a piecewise smooth curve. -/
@[expose] def PiecewiseSmoothCurve.start (c : PiecewiseSmoothCurve I M) : M :=
  (c.segments.head c.nonempty).curve (c.segments.head c.nonempty).a

/-- Definitional unfolding of `PiecewiseSmoothCurve.start`. -/
theorem PiecewiseSmoothCurve.start_def (c : PiecewiseSmoothCurve I M) :
    c.start = (c.segments.head c.nonempty).curve (c.segments.head c.nonempty).a := by
  rw [PiecewiseSmoothCurve.start]

/-- Terminal point of a piecewise smooth curve. -/
@[expose] def PiecewiseSmoothCurve.finish (c : PiecewiseSmoothCurve I M) : M :=
  (c.segments.getLast c.nonempty).curve (c.segments.getLast c.nonempty).b

/-- Definitional unfolding of `PiecewiseSmoothCurve.finish`. -/
theorem PiecewiseSmoothCurve.finish_def (c : PiecewiseSmoothCurve I M) :
    c.finish = (c.segments.getLast c.nonempty).curve (c.segments.getLast c.nonempty).b := by
  rw [PiecewiseSmoothCurve.finish]

section OfSmooth

variable (I)

/-- Single-segment piecewise smooth curve built from a global `C^∞` curve on `[a, b]`. -/
@[expose] def PiecewiseSmoothCurve.ofSmooth (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (hab : a ≤ b) : PiecewiseSmoothCurve I M where
  segments := [⟨γ, hγ, a, b, hab⟩]
  nonempty := List.cons_ne_nil _ _
  chain := List.isChain_singleton _

/-- Definitional unfolding of `PiecewiseSmoothCurve.ofSmooth`. -/
theorem PiecewiseSmoothCurve.ofSmooth_def (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (hab : a ≤ b) :
    PiecewiseSmoothCurve.ofSmooth I γ hγ a b hab =
      ⟨[⟨γ, hγ, a, b, hab⟩], List.cons_ne_nil _ _, List.isChain_singleton _⟩ := by
  rw [PiecewiseSmoothCurve.ofSmooth]

@[simp]
theorem PiecewiseSmoothCurve.ofSmooth_segments (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (hab : a ≤ b) :
    (PiecewiseSmoothCurve.ofSmooth I γ hγ a b hab).segments = [⟨γ, hγ, a, b, hab⟩] := by
  rw [PiecewiseSmoothCurve.ofSmooth]

@[simp]
theorem PiecewiseSmoothCurve.ofSmooth_start (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (hab : a ≤ b) :
    (PiecewiseSmoothCurve.ofSmooth I γ hγ a b hab).start = γ a := by
  dsimp [PiecewiseSmoothCurve.start, PiecewiseSmoothCurve.ofSmooth]

@[simp]
theorem PiecewiseSmoothCurve.ofSmooth_finish (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (hab : a ≤ b) :
    (PiecewiseSmoothCurve.ofSmooth I γ hγ a b hab).finish = γ b := by
  dsimp [PiecewiseSmoothCurve.finish, PiecewiseSmoothCurve.ofSmooth]

end OfSmooth

/-- Concatenation of two piecewise smooth curves satisfying `c₁.finish = c₂.start`. -/
@[expose] def PiecewiseSmoothCurve.concat (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) : PiecewiseSmoothCurve I M where
  segments := c₁.segments ++ c₂.segments
  nonempty := List.append_ne_nil_of_left_ne_nil c₁.nonempty _
  chain := c₁.chain.append c₂.chain fun s₁ hs₁ s₂ hs₂ ↦ by
    have hs₁' : s₁ = c₁.segments.getLast c₁.nonempty := (Option.some.inj (by
      simpa [List.getLast?_eq_some_getLast c₁.nonempty] using hs₁)).symm
    have hs₂' : s₂ = c₂.segments.head c₂.nonempty := (Option.some.inj (by
      simpa [List.head?_eq_some_head c₂.nonempty] using hs₂)).symm
    subst hs₁'
    subst hs₂'
    exact h

/-- Definitional unfolding of `PiecewiseSmoothCurve.concat`. -/
theorem PiecewiseSmoothCurve.concat_def (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) :
    (c₁.concat c₂ h).segments = c₁.segments ++ c₂.segments := by
  rw [PiecewiseSmoothCurve.concat]

@[simp]
theorem PiecewiseSmoothCurve.concat_segments (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) :
    (c₁.concat c₂ h).segments = c₁.segments ++ c₂.segments := by
  rw [PiecewiseSmoothCurve.concat]

@[simp]
theorem PiecewiseSmoothCurve.concat_start (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) :
    (c₁.concat c₂ h).start = c₁.start := by
  rw [PiecewiseSmoothCurve.start_def, PiecewiseSmoothCurve.start_def]
  exact congrArg (fun s : SmoothCurveSegment I M ↦ s.curve s.a)
    (List.head_append_of_ne_nil c₁.nonempty)

@[simp]
theorem PiecewiseSmoothCurve.concat_finish (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) :
    (c₁.concat c₂ h).finish = c₂.finish := by
  rw [PiecewiseSmoothCurve.finish_def, PiecewiseSmoothCurve.finish_def]
  exact congrArg (fun s : SmoothCurveSegment I M ↦ s.curve s.b)
    (List.getLast_append_of_ne_nil (c₁.concat c₂ h).nonempty c₂.nonempty)

/-- Reversal of a piecewise smooth curve, reversing both segment order and parameterization. -/
@[expose] def PiecewiseSmoothCurve.reverse (c : PiecewiseSmoothCurve I M) :
    PiecewiseSmoothCurve I M where
  segments := (c.segments.map SmoothCurveSegment.reverse).reverse
  nonempty := by
    simp [c.nonempty]
  chain := by
    rw [List.isChain_reverse, List.isChain_map]
    refine c.chain.imp fun s₁ s₂ h ↦ ?_
    simpa [SmoothCurveSegment.reverse_curve, SmoothCurveSegment.reverse_a,
      SmoothCurveSegment.reverse_b] using h.symm

/-- Definitional unfolding of `PiecewiseSmoothCurve.reverse`. -/
theorem PiecewiseSmoothCurve.reverse_def (c : PiecewiseSmoothCurve I M) :
    c.reverse.segments = (c.segments.map SmoothCurveSegment.reverse).reverse := by
  rw [PiecewiseSmoothCurve.reverse]

@[simp]
theorem PiecewiseSmoothCurve.reverse_segments (c : PiecewiseSmoothCurve I M) :
    c.reverse.segments = (c.segments.map SmoothCurveSegment.reverse).reverse := by
  rw [PiecewiseSmoothCurve.reverse]

@[simp]
theorem PiecewiseSmoothCurve.reverse_start (c : PiecewiseSmoothCurve I M) :
    c.reverse.start = c.finish := by
  rw [PiecewiseSmoothCurve.start_def, PiecewiseSmoothCurve.finish_def]
  have hm : c.segments.map SmoothCurveSegment.reverse ≠ [] := by simp [c.nonempty]
  have hhead : (c.reverse.segments).head c.reverse.nonempty =
      (c.segments.getLast c.nonempty).reverse := by
    simp [PiecewiseSmoothCurve.reverse_segments, List.head_reverse, List.getLast_map hm]
  simp only [hhead, SmoothCurveSegment.reverse_curve, SmoothCurveSegment.reverse_a, neg_neg]

@[simp]
theorem PiecewiseSmoothCurve.reverse_finish (c : PiecewiseSmoothCurve I M) :
    c.reverse.finish = c.start := by
  rw [PiecewiseSmoothCurve.finish_def, PiecewiseSmoothCurve.start_def]
  have hm : c.segments.map SmoothCurveSegment.reverse ≠ [] := by simp [c.nonempty]
  have hlast : (c.reverse.segments).getLast c.reverse.nonempty =
      (c.segments.head c.nonempty).reverse := by
    simp [PiecewiseSmoothCurve.reverse_segments, List.getLast_reverse, List.head_map hm]
  simp only [hlast, SmoothCurveSegment.reverse_curve, SmoothCurveSegment.reverse_b, neg_neg]

end PiecewiseCurves

section PiecewiseParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma parallelTransport_reverse_segment {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) :
    (tangentSpaceCastIso I (by simp : γ b = γ (-(-b)))).trans
      ((RiemannianGeometry.parallelTransport (hγ.comp contDiff_neg.contMDiff) (-b) (-a)).trans
        (tangentSpaceCastIso I (by simp : γ (-(-a)) = γ a))) =
      (RiemannianGeometry.parallelTransport hγ a b).symm := by
  ext w
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    tangentSpaceCastIso_apply, tangentSpaceCastIso_apply, RiemannianGeometry.parallelTransport_symm,
    RiemannianGeometry.parallelTransport_def, RiemannianGeometry.parallelTransport_def]
  let γrev : ℝ → M := fun t ↦ γ (-t)
  let hγrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ γrev := hγ.comp contDiff_neg.contMDiff
  let W : ∀ t : ℝ, TangentSpace I (γrev t) :=
    fun t ↦ RiemannianGeometry.parallelSection hγ b w (-t)
  have hW_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γrev t) (W t)) :=
    (RiemannianGeometry.contMDiff_parallelSection hγ b w).comp contDiff_neg.contMDiff
  have hW_coord : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γrev W (γrev t)) t :=
    fun t ↦ differentiableAt_sectionCoord γrev W ((hW_sm t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hW_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γrev W t = 0 := fun t ↦ by
    have hγc : DifferentiableAt ℝ (extChartAt I (γ (-t)) ∘ γ) (-t) :=
      ((contMDiffAt_extChartAt' (mem_chart_source H (γ (-t)))).comp (-t)
        hγ.contMDiffAt).contDiffAt.differentiableAt (by simp)
    have hPc : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (RiemannianGeometry.parallelSection hγ b w) (γ (-t))) (-t) :=
      differentiableAt_sectionCoord γ _
        ((RiemannianGeometry.contMDiff_parallelSection hγ b w (-t)).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hcomp := alongCurve_comp (leviCivitaConnection I M) γ
      (RiemannianGeometry.parallelSection hγ b w) Neg.neg
      differentiableAt_id.neg hγc hPc
    rw [RiemannianGeometry.alongCurve_parallelSection, smul_zero] at hcomp
    exact hcomp
  have hW_init : W (-b) = tangentSpaceCast I (γ b) (γ (-(-b))) w := by
    dsimp only [W]
    have h1 : HEq (RiemannianGeometry.parallelSection hγ b w (-(-b)))
        (RiemannianGeometry.parallelSection hγ b w b) := by
      have hnb : -(-b) = b := neg_neg b
      rw [hnb]
    exact eq_of_heq (h1.trans ((heq_of_eq
      (RiemannianGeometry.parallelSection_apply_self hγ b w)).trans
      (TauCeti.heq_tangentSpaceCast (by simp : γ b = γ (-(-b))) w).symm))
  have heq := CovariantDerivative.eq_curveParallelSection_of_alongCurve_eq_zero
    (leviCivitaConnection I M) RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
    hγrev hW_coord hW_par hW_init (-a)
  have hpt :
      RiemannianGeometry.parallelSection hγrev (-b)
        (tangentSpaceCast I (γ b) (γ (-(-b))) w) (-a) = W (-a) := heq.symm
  rw [hpt]
  dsimp only [W]
  have h2 : HEq (RiemannianGeometry.parallelSection hγ b w (-(-a)))
      (RiemannianGeometry.parallelSection hγ b w a) := by
    have hna : -(-a) = a := neg_neg a
    rw [hna]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (by simp : γ (-(-a)) = γ a) _).trans h2)

/-- Parallel transport linear isometry equivalence along a nonempty chained list of smooth
curve segments. -/
@[expose] def listParallelTransport :
    ∀ (l : List (SmoothCurveSegment I M)) (hl : l ≠ [])
      (_hc : l.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a)),
      TangentSpace I ((l.head hl).curve (l.head hl).a) ≃ₗᵢ[ℝ]
        TangentSpace I ((l.getLast hl).curve (l.getLast hl).b)
  | [], hl, _ => False.elim (hl rfl)
  | [s], _, _ => RiemannianGeometry.parallelTransport s.smooth s.a s.b
  | s :: t :: rest, _, hc =>
      let hst : s.curve s.b = t.curve t.a := (List.isChain_cons_cons.mp hc).1
      let hrest : (t :: rest).IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
        (List.isChain_cons_cons.mp hc).2
      (RiemannianGeometry.parallelTransport s.smooth s.a s.b).trans
        ((tangentSpaceCastIso I hst).trans
          (listParallelTransport (t :: rest) (List.cons_ne_nil t rest) hrest))

/-- Single-segment evaluation of `listParallelTransport`. -/
@[simp]
theorem listParallelTransport_singleton (s : SmoothCurveSegment I M)
    (hl : [s] ≠ [] := List.cons_ne_nil s [])
    (hc : [s].IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) := List.isChain_singleton _) :
    listParallelTransport I [s] hl hc = RiemannianGeometry.parallelTransport s.smooth s.a s.b := by
  rw [listParallelTransport]

private lemma listParallelTransport_cons_cons_aux
    (s t : SmoothCurveSegment I M) (rest : List (SmoothCurveSegment I M))
    (hc : (s :: t :: rest).IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (v : TangentSpace I (s.curve s.a)) :
    listParallelTransport I (s :: t :: rest) (List.cons_ne_nil _ _) hc v =
      (listParallelTransport I (t :: rest) (List.cons_ne_nil t rest)
        (List.isChain_cons_cons.mp hc).2)
        (tangentSpaceCast I (s.curve s.b) (t.curve t.a)
          (RiemannianGeometry.parallelTransport s.smooth s.a s.b v)) := rfl

/-- Recursive step of `listParallelTransport` on a multi-segment chain. -/
theorem listParallelTransport_cons_cons
    (s t : SmoothCurveSegment I M) (rest : List (SmoothCurveSegment I M))
    (hc : (s :: t :: rest).IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (v : TangentSpace I (s.curve s.a)) :
    listParallelTransport I (s :: t :: rest) (List.cons_ne_nil _ _) hc v =
      (listParallelTransport I (t :: rest) (List.cons_ne_nil t rest)
        (List.isChain_cons_cons.mp hc).2)
        (tangentSpaceCast I (s.curve s.b) (t.curve t.a)
          (RiemannianGeometry.parallelTransport s.smooth s.a s.b v)) :=
  listParallelTransport_cons_cons_aux I s t rest hc v

private lemma listParallelTransport_append
    (l₁ l₂ : List (SmoothCurveSegment I M)) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hc₁ : l₁.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (hc₂ : l₂.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (hlink : (l₁.getLast hl₁).curve (l₁.getLast hl₁).b =
      (l₂.head hl₂).curve (l₂.head hl₂).a) :
    let hl₁₂ : l₁ ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hl₁ l₂
    let hc₁₂ : (l₁ ++ l₂).IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
      hc₁.append hc₂ fun s₁ hs₁ s₂ hs₂ ↦ by
        have hs₁' : s₁ = l₁.getLast hl₁ := (Option.some.inj (by
          simpa [List.getLast?_eq_some_getLast hl₁] using hs₁)).symm
        have hs₂' : s₂ = l₂.head hl₂ := (Option.some.inj (by
          simpa [List.head?_eq_some_head hl₂] using hs₂)).symm
        subst hs₁'
        subst hs₂'
        exact hlink
    (tangentSpaceCastIso I (congrArg (fun s : SmoothCurveSegment I M ↦ s.curve s.a)
        (List.head_append_of_ne_nil hl₁)).symm).trans
      ((listParallelTransport I (l₁ ++ l₂) hl₁₂ hc₁₂).trans
        (tangentSpaceCastIso I (congrArg (fun s : SmoothCurveSegment I M ↦ s.curve s.b)
          (List.getLast_append_of_ne_nil hl₁₂ hl₂)))) =
      (listParallelTransport I l₁ hl₁ hc₁).trans
        ((tangentSpaceCastIso I hlink).trans (listParallelTransport I l₂ hl₂ hc₂)) := by
  induction l₁ with
  | nil => exact False.elim (hl₁ rfl)
  | cons s rest ih =>
    rcases rest with _ | ⟨t, rest'⟩
    · rcases l₂ with _ | ⟨u, l₂'⟩
      · exact False.elim (hl₂ rfl)
      · ext v
        dsimp only [listParallelTransport]
        simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply]
        rfl
    · intro hl₁₂ hc₁₂
      have hst : s.curve s.b = t.curve t.a := (List.isChain_cons_cons.mp hc₁).1
      have htr : (t :: rest').IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
        (List.isChain_cons_cons.mp hc₁).2
      have ih' := ih (List.cons_ne_nil t rest') htr hlink
      ext v
      have ih_v := DFunLike.congr_fun ih'
        (tangentSpaceCast I (s.curve s.b) (t.curve t.a)
          (RiemannianGeometry.parallelTransport s.smooth s.a s.b v))
      dsimp only [listParallelTransport]
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at ih_v ⊢
      exact ih_v

private lemma listParallelTransport_heq
    {l₁ l₂ : List (SmoothCurveSegment I M)} (heq : l₁ = l₂)
    (hl₁ : l₁ ≠ []) (hc₁ : l₁.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (hl₂ : l₂ ≠ []) (hc₂ : l₂.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    {v₁ : TangentSpace I ((l₁.head hl₁).curve (l₁.head hl₁).a)}
    {v₂ : TangentSpace I ((l₂.head hl₂).curve (l₂.head hl₂).a)}
    (hv : HEq v₁ v₂) :
    HEq (listParallelTransport I l₁ hl₁ hc₁ v₁) (listParallelTransport I l₂ hl₂ hc₂ v₂) := by
  subst heq
  cases hv
  rfl

private lemma listParallelTransport_reverse
    (l : List (SmoothCurveSegment I M)) (hl : l ≠ [])
    (hc : l.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a)) :
    let lr := (l.map SmoothCurveSegment.reverse).reverse
    have hlr : lr ≠ [] := by simp [lr, hl]
    have hcr : lr.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) := by
      rw [List.isChain_reverse, List.isChain_map]
      exact hc.imp fun s₁ s₂ h ↦ by
        simpa [SmoothCurveSegment.reverse_curve, SmoothCurveSegment.reverse_a,
          SmoothCurveSegment.reverse_b] using h.symm
    have hstart : (lr.head hlr).curve (lr.head hlr).a =
        (l.getLast hl).curve (l.getLast hl).b := by
      have hh : lr.head hlr = (l.getLast hl).reverse := by
        dsimp only [lr]
        rw [List.head_reverse, List.getLast_map]
      rw [hh]
      simp
    have hfinish : (lr.getLast hlr).curve (lr.getLast hlr).b =
        (l.head hl).curve (l.head hl).a := by
      have hg : lr.getLast hlr = (l.head hl).reverse := by
        dsimp only [lr]
        rw [List.getLast_reverse, List.head_map]
      rw [hg]
      simp
    (tangentSpaceCastIso I hstart.symm).trans
      ((listParallelTransport I lr hlr hcr).trans (tangentSpaceCastIso I hfinish)) =
      (listParallelTransport I l hl hc).symm := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons s rest ih =>
    rcases rest with _ | ⟨t, rest'⟩
    · intro lr hlr hcr hstart hfinish
      ext w
      let w₀ : TangentSpace I (s.curve s.b) := w
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply]
      refine eq_of_heq ((TauCeti.heq_tangentSpaceCast hfinish _).trans ?_)
      have hlr_eq : lr = [s.reverse] := by simp [lr]
      have hsr : s.curve s.b = s.reverse.curve s.reverse.a := by simp
      have hin : HEq
          (tangentSpaceCast I (s.curve s.b) ((lr.head hlr).curve (lr.head hlr).a) w)
          (tangentSpaceCast I (s.curve s.b) (s.reverse.curve s.reverse.a) w₀) :=
        (TauCeti.heq_tangentSpaceCast hstart.symm w).trans
          (TauCeti.heq_tangentSpaceCast hsr w₀).symm
      have hcon := listParallelTransport_heq I hlr_eq hlr hcr
        (List.cons_ne_nil s.reverse []) (List.isChain_singleton _) hin
      have hrev_w := DFunLike.congr_fun (parallelTransport_reverse_segment I s.smooth s.a s.b) w₀
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at hrev_w
      have hrf : s.reverse.curve s.reverse.b = s.curve s.a := by simp
      have hrev_heq : HEq
          (RiemannianGeometry.parallelTransport s.reverse.smooth s.reverse.a s.reverse.b
            (tangentSpaceCast I (s.curve s.b) (s.reverse.curve s.reverse.a) w₀))
          ((RiemannianGeometry.parallelTransport s.smooth s.a s.b).symm w₀) :=
        (TauCeti.heq_tangentSpaceCast hrf _).symm.trans (heq_of_eq hrev_w)
      exact hcon.trans hrev_heq
    · intro lr hlr hcr hstart hfinish
      have hst : s.curve s.b = t.curve t.a := (List.isChain_cons_cons.mp hc).1
      have htr : (t :: rest').IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
        (List.isChain_cons_cons.mp hc).2
      have ih' := ih (List.cons_ne_nil t rest') htr
      let lr_tail := ((t :: rest').map SmoothCurveSegment.reverse).reverse
      have hlr_tail : lr_tail ≠ [] := by simp [lr_tail]
      have hcr_tail : lr_tail.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) := by
        rw [List.isChain_reverse, List.isChain_map]
        exact htr.imp fun s₁ s₂ h ↦ by
          simpa [SmoothCurveSegment.reverse_curve, SmoothCurveSegment.reverse_a,
            SmoothCurveSegment.reverse_b] using h.symm
      have hlr_eq : lr = lr_tail ++ [s.reverse] := by
        simp [lr, lr_tail, List.map_cons, List.reverse_cons]
      have htail_head_eq : (lr_tail.head hlr_tail).curve (lr_tail.head hlr_tail).a =
          ((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b := by
        have hh : lr_tail.head hlr_tail =
            ((t :: rest').getLast (List.cons_ne_nil t rest')).reverse := by
          dsimp only [lr_tail]
          rw [List.head_reverse, List.getLast_map]
        simp [hh]
      have htail_last_eq : (lr_tail.getLast hlr_tail).curve (lr_tail.getLast hlr_tail).b =
          t.curve t.a := by
        have hg : lr_tail.getLast hlr_tail = t.reverse := by
          dsimp only [lr_tail]
          rw [List.getLast_reverse, List.head_map]
          rfl
        simp [hg]
      have hlink : (lr_tail.getLast hlr_tail).curve (lr_tail.getLast hlr_tail).b =
          s.reverse.curve s.reverse.a := by
        simpa [htail_last_eq] using hst.symm
      have hc_app :
          (lr_tail ++ [s.reverse]).IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
        hcr_tail.append (List.isChain_singleton _) fun s₁ hs₁ s₂ hs₂ ↦ by
          have hs₁' : s₁ = lr_tail.getLast hlr_tail := (Option.some.inj (by
            simpa [List.getLast?_eq_some_getLast hlr_tail] using hs₁)).symm
          have hs₂' : s₂ = s.reverse := (Option.some.inj (by simpa using hs₂)).symm
          subst hs₁'
          subst hs₂'
          exact hlink
      have hl_app : lr_tail ++ [s.reverse] ≠ [] := List.append_ne_nil_of_left_ne_nil hlr_tail _
      have happ := listParallelTransport_append I lr_tail [s.reverse] hlr_tail
        (List.cons_ne_nil _ _) hcr_tail (List.isChain_singleton _) hlink
      have hsrev := parallelTransport_reverse_segment I s.smooth s.a s.b
      ext w
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply]
      refine eq_of_heq ((TauCeti.heq_tangentSpaceCast hfinish _).trans ?_)
      let w' : TangentSpace I
          (((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b) := w
      let u₀ : TangentSpace I (t.curve t.a) :=
        (listParallelTransport I (t :: rest') (List.cons_ne_nil t rest') htr).symm w'
      let v₀ : TangentSpace I ((lr_tail.head hlr_tail).curve (lr_tail.head hlr_tail).a) :=
        tangentSpaceCast I
          (((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b)
          ((lr_tail.head hlr_tail).curve (lr_tail.head hlr_tail).a) w'
      have happ_head : (lr_tail.head hlr_tail).curve (lr_tail.head hlr_tail).a =
          ((lr_tail ++ [s.reverse]).head hl_app).curve
            ((lr_tail ++ [s.reverse]).head hl_app).a :=
        congrArg (fun u : SmoothCurveSegment I M ↦ u.curve u.a)
          (List.head_append_of_ne_nil hlr_tail).symm
      let v₁ : TangentSpace I
          (((lr_tail ++ [s.reverse]).head hl_app).curve
            ((lr_tail ++ [s.reverse]).head hl_app).a) :=
        tangentSpaceCast I
          ((lr_tail.head hlr_tail).curve (lr_tail.head hlr_tail).a)
          (((lr_tail ++ [s.reverse]).head hl_app).curve
            ((lr_tail ++ [s.reverse]).head hl_app).a) v₀
      have hin1 : HEq
          (tangentSpaceCast I
            (((s :: t :: rest').getLast hl).curve ((s :: t :: rest').getLast hl).b)
            ((lr.head hlr).curve (lr.head hlr).a) w)
          v₁ :=
        (TauCeti.heq_tangentSpaceCast hstart.symm w).trans
          ((TauCeti.heq_tangentSpaceCast happ_head v₀).trans
            (TauCeti.heq_tangentSpaceCast htail_head_eq.symm w')).symm
      have hcon1 := listParallelTransport_heq I hlr_eq hlr hcr hl_app hc_app hin1
      have happ_w := DFunLike.congr_fun happ v₀
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at happ_w
      have happ_last :
          ((lr_tail ++ [s.reverse]).getLast hl_app).curve
            ((lr_tail ++ [s.reverse]).getLast hl_app).b =
            ([s.reverse].getLast (List.cons_ne_nil s.reverse [])).curve
              ([s.reverse].getLast (List.cons_ne_nil s.reverse [])).b :=
        congrArg (fun u : SmoothCurveSegment I M ↦ u.curve u.b)
          (List.getLast_append_of_ne_nil hl_app (List.cons_ne_nil s.reverse []))
      have hcon2 : HEq (listParallelTransport I (lr_tail ++ [s.reverse]) hl_app hc_app v₁)
          ((listParallelTransport I [s.reverse] (List.cons_ne_nil _ _)
            (List.isChain_singleton _))
            (tangentSpaceCast I ((lr_tail.getLast hlr_tail).curve (lr_tail.getLast hlr_tail).b)
              (s.reverse.curve s.reverse.a)
              ((listParallelTransport I lr_tail hlr_tail hcr_tail) v₀))) :=
        (TauCeti.heq_tangentSpaceCast happ_last _).symm.trans (heq_of_eq happ_w)
      have hih_w := DFunLike.congr_fun ih' w'
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at hih_w
      have hu_heq : HEq ((listParallelTransport I lr_tail hlr_tail hcr_tail) v₀) u₀ :=
        (TauCeti.heq_tangentSpaceCast htail_last_eq _).symm.trans (heq_of_eq hih_w)
      have hsr_eq : s.curve s.b = s.reverse.curve s.reverse.a := by simp
      have hv2_eq :
          tangentSpaceCast I ((lr_tail.getLast hlr_tail).curve (lr_tail.getLast hlr_tail).b)
            (s.reverse.curve s.reverse.a)
            ((listParallelTransport I lr_tail hlr_tail hcr_tail) v₀) =
          tangentSpaceCast I (s.curve s.b) (s.reverse.curve s.reverse.a)
            (tangentSpaceCast I (t.curve t.a) (s.curve s.b) u₀) :=
        eq_of_heq ((TauCeti.heq_tangentSpaceCast hlink _).trans
          (hu_heq.trans ((TauCeti.heq_tangentSpaceCast hsr_eq _).trans
            (TauCeti.heq_tangentSpaceCast hst.symm u₀)).symm))
      have hrev_w := DFunLike.congr_fun hsrev
        (tangentSpaceCast I (t.curve t.a) (s.curve s.b) u₀)
      simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at hrev_w
      have hrf_eq : s.reverse.curve s.reverse.b = s.curve s.a := by simp
      have hcon3 : HEq
          ((listParallelTransport I [s.reverse] (List.cons_ne_nil _ _)
            (List.isChain_singleton _))
            (tangentSpaceCast I ((lr_tail.getLast hlr_tail).curve (lr_tail.getLast hlr_tail).b)
              (s.reverse.curve s.reverse.a)
              ((listParallelTransport I lr_tail hlr_tail hcr_tail) v₀)))
          ((RiemannianGeometry.parallelTransport s.smooth s.a s.b).symm
            (tangentSpaceCast I (t.curve t.a) (s.curve s.b) u₀)) := by
        rw [hv2_eq]
        exact (TauCeti.heq_tangentSpaceCast hrf_eq _).symm.trans (heq_of_eq hrev_w)
      have hlist_eq :
          (listParallelTransport I (s :: t :: rest') hl hc).symm w =
            (RiemannianGeometry.parallelTransport s.smooth s.a s.b).symm
              (tangentSpaceCast I (t.curve t.a) (s.curve s.b) u₀) := by
        refine (listParallelTransport I (s :: t :: rest') hl hc).symm_apply_eq.mpr ?_
        rw [listParallelTransport_cons_cons,
          (RiemannianGeometry.parallelTransport s.smooth s.a s.b).apply_symm_apply,
          tangentSpaceCast_trans I hst.symm hst, tangentSpaceCast_self]
        exact ((listParallelTransport I (t :: rest')
          (List.cons_ne_nil t rest') htr).apply_symm_apply w').symm
      rw [hlist_eq]
      exact hcon1.trans (hcon2.trans hcon3)

/-- Parallel transport linear isometry equivalence along a piecewise smooth curve. -/
def piecewiseParallelTransport (c : PiecewiseSmoothCurve I M) :
    TangentSpace I c.start ≃ₗᵢ[ℝ] TangentSpace I c.finish :=
  listParallelTransport I c.segments c.nonempty c.chain

/-- Definitional unfolding of `piecewiseParallelTransport`. -/
theorem piecewiseParallelTransport_def (c : PiecewiseSmoothCurve I M) :
    piecewiseParallelTransport I c =
      listParallelTransport I c.segments c.nonempty c.chain := by
  rw [piecewiseParallelTransport]

/-- Evaluating `piecewiseParallelTransport` on a tangent vector. -/
@[simp]
theorem piecewiseParallelTransport_apply (c : PiecewiseSmoothCurve I M)
    (v : TangentSpace I c.start) :
    piecewiseParallelTransport I c v =
      listParallelTransport I c.segments c.nonempty c.chain v := by
  rw [piecewiseParallelTransport]
  rfl

/-- Parallel transport along a single-segment piecewise curve agrees with smooth parallel
transport along that curve. -/
@[simp]
theorem piecewiseParallelTransport_ofSmooth (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (hab : a ≤ b) :
    piecewiseParallelTransport I (PiecewiseSmoothCurve.ofSmooth I γ hγ a b hab) =
      RiemannianGeometry.parallelTransport hγ a b := by
  rw [piecewiseParallelTransport_def]
  rfl

/-- Parallel transport along a concatenation of two piecewise smooth curves equals the
composition of their parallel transports (up to basepoint casts). -/
theorem piecewiseParallelTransport_concat (c₁ c₂ : PiecewiseSmoothCurve I M)
    (h : c₁.finish = c₂.start) :
    (tangentSpaceCastIso I (c₁.concat_start c₂ h).symm).trans
      ((piecewiseParallelTransport I (c₁.concat c₂ h)).trans
        (tangentSpaceCastIso I (c₁.concat_finish c₂ h))) =
      (piecewiseParallelTransport I c₁).trans
        ((tangentSpaceCastIso I h).trans (piecewiseParallelTransport I c₂)) := by
  rw [piecewiseParallelTransport_def, piecewiseParallelTransport_def,
    piecewiseParallelTransport_def]
  dsimp only [PiecewiseSmoothCurve.concat, PiecewiseSmoothCurve.start, PiecewiseSmoothCurve.finish]
  exact listParallelTransport_append I c₁.segments c₂.segments c₁.nonempty c₂.nonempty
    c₁.chain c₂.chain h

/-- Parallel transport along a reversed piecewise smooth curve is the inverse parallel
transport (up to basepoint casts). -/
theorem piecewiseParallelTransport_reverse (c : PiecewiseSmoothCurve I M) :
    (tangentSpaceCastIso I c.reverse_start.symm).trans
      ((piecewiseParallelTransport I c.reverse).trans
        (tangentSpaceCastIso I c.reverse_finish)) =
      (piecewiseParallelTransport I c).symm := by
  rw [piecewiseParallelTransport_def, piecewiseParallelTransport_def]
  exact listParallelTransport_reverse I c.segments c.nonempty c.chain

end PiecewiseParallelTransport

/-! ### 2. Dual parallel transport and holonomy group -/

section DualAndHolonomy

private def strongDualEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V ≃ₗᵢ[ℝ] W) :
    StrongDual ℝ W ≃ₗᵢ[ℝ] StrongDual ℝ V where
  toFun α := α.comp T.toLinearIsometry.toContinuousLinearMap
  invFun β := β.comp T.symm.toLinearIsometry.toContinuousLinearMap
  left_inv α := by ext w; simp
  right_inv β := by ext v; simp
  map_add' α₁ α₂ := by ext v; simp
  map_smul' r α := by ext v; simp
  norm_map' α := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg α) fun v ↦ ?_
      simpa [T.norm_map] using α.le_opNorm (T v)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      simpa [T.apply_symm_apply, T.symm.norm_map] using
        (α.comp T.toLinearIsometry.toContinuousLinearMap).le_opNorm (T.symm w)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Dual parallel transport along a piecewise smooth curve `c`, acting by precomposition on
covectors `T^*_{c.finish} M → T^*_{c.start} M`. -/
def piecewiseDualParallelTransport (c : PiecewiseSmoothCurve I M) :
    StrongDual ℝ (TangentSpace I c.finish) ≃ₗᵢ[ℝ] StrongDual ℝ (TangentSpace I c.start) :=
  strongDualEquiv (piecewiseParallelTransport I c)

/-- Definitional unfolding of `piecewiseDualParallelTransport`. -/
theorem piecewiseDualParallelTransport_def (c : PiecewiseSmoothCurve I M) :
    ⇑(piecewiseDualParallelTransport I c) = fun α ↦
      α.comp (piecewiseParallelTransport I c).toLinearIsometry.toContinuousLinearMap := by
  rw [piecewiseDualParallelTransport]
  rfl

/-- Evaluating `piecewiseDualParallelTransport` on a covector and a tangent vector. -/
@[simp]
theorem piecewiseDualParallelTransport_apply (c : PiecewiseSmoothCurve I M)
    (α : StrongDual ℝ (TangentSpace I c.finish)) (v : TangentSpace I c.start) :
    piecewiseDualParallelTransport I c α v = α (piecewiseParallelTransport I c v) := by
  rw [piecewiseDualParallelTransport]
  rfl

section HadamardDual

variable [I.Boundaryless] {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N] [ConnectedSpace N] [SimplyConnectedSpace N] [CompleteSpace N]
  [IsHadamardManifold I N]

private lemma isGeodesicCurve_hadamardGeodesic (x y : N) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y)) := by
  rw [← isGeodesicCurveOn_univ]
  have hfrom := isGeodesicCurveOnFrom_maximalGeodesic_univ x (hadamardLog I x y)
  have heq : maximalGeodesic I N x (hadamardLog I x y) =
      fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y) :=
    funext fun t ↦ (riemannianExp_smul x (hadamardLog I x y) t).symm
  exact heq ▸ hfrom.isGeodesicCurveOn

/-- **Parallel transport along the unique Hadamard geodesic** from `x` to `y`, defined via
`RiemannianGeometry.parallelTransport` so it agrees directly with both
`piecewiseParallelTransport` and `geodesicParallelTransport`. -/
def hadamardGeodesicParallelTransport (x y : N) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y :=
  let γ : ℝ → N := fun t ↦ riemannianExp I N x (t • hadamardLog I x y)
  (tangentSpaceCastIso I (by simp [γ] : x = γ 0)).trans
    ((RiemannianGeometry.parallelTransport
      (isGeodesicCurve_hadamardGeodesic I x y).contMDiff_infty 0 1).trans
      (tangentSpaceCastIso I (by simp [γ, riemannianExp_hadamardLog] : γ 1 = y)))

/-- Definitional unfolding of `hadamardGeodesicParallelTransport`. -/
theorem hadamardGeodesicParallelTransport_def (x y : N)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y))) :
    hadamardGeodesicParallelTransport I x y =
      (tangentSpaceCastIso I
        (by simp : x = riemannianExp I N x ((0 : ℝ) • hadamardLog I x y))).trans
        ((RiemannianGeometry.parallelTransport hγ 0 1).trans
          (tangentSpaceCastIso I (by simp [riemannianExp_hadamardLog] :
            riemannianExp I N x ((1 : ℝ) • hadamardLog I x y) = y))) := by
  rw [hadamardGeodesicParallelTransport]

/-- `hadamardGeodesicParallelTransport` agrees with `piecewiseParallelTransport` along the
single-segment Hadamard geodesic curve on `[0, 1]`. -/
theorem hadamardGeodesicParallelTransport_eq_piecewiseParallelTransport (x y : N)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y))) :
    let c := PiecewiseSmoothCurve.ofSmooth I
      (fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y)) hγ 0 1 zero_le_one
    hadamardGeodesicParallelTransport I x y =
      (tangentSpaceCastIso I (by simp [c] : x = c.start)).trans
        ((piecewiseParallelTransport I c).trans
          (tangentSpaceCastIso I (by simp [c, riemannianExp_hadamardLog] : c.finish = y))) := by
  rw [hadamardGeodesicParallelTransport_def I x y hγ]
  rfl

/-- `hadamardGeodesicParallelTransport` agrees with `geodesicParallelTransport` along the unique
Hadamard geodesic segment `[0, 1]`. -/
theorem hadamardGeodesicParallelTransport_eq_geodesicParallelTransport (x y : N)
    (hγ : IsGeodesicCurveOn I
      (fun t : ℝ ↦ riemannianExp I N x (t • hadamardLog I x y)) (Icc 0 1))
    (v : TangentSpace I x) :
    hadamardGeodesicParallelTransport I x y v =
      tangentSpaceCast I (riemannianExp I N x ((1 : ℝ) • hadamardLog I x y)) y
        (geodesicParallelTransport hγ zero_le_one
          (tangentSpaceCast I x (riemannianExp I N x ((0 : ℝ) • hadamardLog I x y)) v)) := by
  have hgeo := isGeodesicCurve_hadamardGeodesic I x y
  rw [hadamardGeodesicParallelTransport_def I x y hgeo.contMDiff_infty,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    tangentSpaceCastIso_apply, tangentSpaceCastIso_apply,
    RiemannianGeometry.parallelTransport_eq_geodesicParallelTransport hgeo zero_lt_one]

/-- Geodesic parallel transport from `x` to `x` is the identity isometry. -/
@[simp]
theorem hadamardGeodesicParallelTransport_self (x : N) :
    hadamardGeodesicParallelTransport I x x = LinearIsometryEquiv.refl ℝ (TangentSpace I x) := by
  ext v
  let γ : ℝ → N := fun t ↦ riemannianExp I N x (t • hadamardLog I x x)
  have hγ_const : γ = fun _ ↦ x := funext fun t ↦ by simp [γ]
  have hγ_sm := (isGeodesicCurve_hadamardGeodesic I x x).contMDiff_infty
  let W : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ tangentSpaceCast I x (γ t) v
  have hW_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) := by
    have heq : (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (W t)) =
        fun _ ↦ TotalSpace.mk' E x v := funext fun t ↦
      TotalSpace.ext (congrFun hγ_const t)
        (TauCeti.heq_tangentSpaceCast (congrFun hγ_const t) v).symm
    rw [heq]
    exact contMDiff_const
  have hW_coord : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t := fun t ↦
    differentiableAt_sectionCoord γ W ((hW_sm t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hW_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I N) γ W t = 0 := fun t ↦ by
    rw [← alongCurveWithin_univ, alongCurveWithin_apply, alongCurveInChartWithin_apply]
    have heq_coord : sectionCoord ℝ (F := E) γ W (γ t) =
        fun _ ↦ (trivializationAt E (TangentSpace I) (γ t) ⟨x, v⟩).2 := funext fun s ↦ by
      have hs_mem : γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
        rw [congrFun hγ_const s, ← congrFun hγ_const t]
        exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
      rw [sectionCoord_apply,
        (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply_of_mem (R := ℝ)
          hs_mem]
      exact congrArg (fun p : TangentBundle I N ↦
        (trivializationAt E (TangentSpace I) (γ t) p).2)
        (TotalSpace.ext (congrFun hγ_const s)
          (TauCeti.heq_tangentSpaceCast (congrFun hγ_const s) v).symm)
    have heq_chart : extChartAt I (γ t) ∘ γ = fun _ ↦ extChartAt I (γ t) x :=
      funext fun s ↦ congrArg (extChartAt I (γ t)) (congrFun hγ_const s)
    rw [heq_coord, heq_chart, derivWithin_fun_const, derivWithin_fun_const,
      Pi.zero_apply, map_zero, add_zero, map_zero]
  have hW0 : W 0 = tangentSpaceCast I x (γ 0) v := rfl
  have heq := CovariantDerivative.eq_curveParallelSection_of_alongCurve_eq_zero
    (leviCivitaConnection I N) RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
    hγ_sm hW_coord hW_par hW0 1
  rw [hadamardGeodesicParallelTransport_def I x x hγ_sm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    tangentSpaceCastIso_apply, tangentSpaceCastIso_apply,
    RiemannianGeometry.parallelTransport_def, RiemannianGeometry.parallelSection_def]
  change tangentSpaceCast I (γ 1) x
    (curveParallelSection (leviCivitaConnection I N)
      RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn hγ_sm 0
      (tangentSpaceCast I x (γ 0) v) 1) = v
  rw [← heq]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (I := I) (congrFun hγ_const 1) _).trans
    (TauCeti.heq_tangentSpaceCast (I := I) (congrFun hγ_const 1) v))

private lemma riemannianExp_hadamardLog_sub_one_eq (x y : N) (t : ℝ) :
    riemannianExp I N x (t • hadamardLog I x y) =
      riemannianExp I N y ((1 - t) • hadamardLog I y x) := by
  let γ : ℝ → N := fun s ↦ riemannianExp I N x (s • hadamardLog I x y)
  have hgeo := isGeodesicCurve_hadamardGeodesic I x y
  have hgeo_on : IsGeodesicCurveOn I γ (Ioo (min 0 t - 1) (max 1 t + 1)) :=
    (isGeodesicCurveOn_univ.mpr hgeo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have h1_mem : (1 : ℝ) ∈ Ioo (min 0 t - 1) (max 1 t + 1) :=
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 1 t]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (min 0 t - 1) (max 1 t + 1) :=
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 1 t]⟩
  have ht_mem : t ∈ Ioo (min 0 t - 1) (max 1 t + 1) :=
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 1 t]⟩
  have hγ1 : γ 1 = y := by simp [γ, riemannianExp_hadamardLog]
  have hmax : ∀ s ∈ Ioo (min 0 t - 1) (max 1 t + 1),
      maximalGeodesic I N (γ 1) (curveVelocity I γ 1) (s - 1) = γ s := fun s hs ↦
    hgeo_on.maximalGeodesic_sub_eq h1_mem hs
  have hcast_exp : ∀ {p q : N} (hpq : p = q) (w : TangentSpace I p) (s : ℝ),
      maximalGeodesic I N p w s = riemannianExp I N q (s • tangentSpaceCast I p q w) :=
    fun hpq w s ↦ by
      subst hpq
      change maximalGeodesic I N _ w s = riemannianExp I N _ (s • w)
      rw [riemannianExp_smul]
  let v₁ : TangentSpace I y := tangentSpaceCast I (γ 1) y (curveVelocity I γ 1)
  have h0_eq : riemannianExp I N y ((-1 : ℝ) • v₁) = x := by
    have hm := hmax 0 h0_mem
    rw [zero_sub, hcast_exp hγ1] at hm
    simpa [γ] using hm
  have hv₁ : v₁ = -hadamardLog I y x := by
    have hlog : (-1 : ℝ) • v₁ = hadamardLog I y x := by
      rw [← h0_eq, hadamardLog_riemannianExp]
    simpa [neg_one_smul] using congrArg Neg.neg hlog
  have hmt := hmax t ht_mem
  rw [hcast_exp hγ1] at hmt
  change riemannianExp I N y ((t - 1) • v₁) = γ t at hmt
  rw [hv₁, smul_neg, ← neg_smul, neg_sub] at hmt
  exact hmt.symm

/-- Geodesic parallel transport from `x` to `y` maps `log_x y` to `-log_y x`. -/
theorem hadamardGeodesicParallelTransport_hadamardLog (x y : N) :
    hadamardGeodesicParallelTransport I x y (hadamardLog I x y) = -hadamardLog I y x := by
  let γ : ℝ → N := fun s ↦ riemannianExp I N x (s • hadamardLog I x y)
  have hgeo := isGeodesicCurve_hadamardGeodesic I x y
  have hvel := RiemannianGeometry.parallelTransport_curveVelocity_of_isGeodesicCurve hgeo 0 1
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, riemannianExp_hadamardLog]
  have hv0 : tangentSpaceCast I x (γ 0) (hadamardLog I x y) = curveVelocity I γ 0 := by
    have hc := TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero (I := I) x (hadamardLog I x y)
    change tangentSpaceCast I x (γ 0) (hadamardLog I x y) = curveVelocity I γ 0
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hγ0.symm (hadamardLog I x y)).trans
      (heq_of_eq hc.symm))
  have hgeo_on : IsGeodesicCurveOn I γ (Ioo (-1) 2) :=
    (isGeodesicCurveOn_univ.mpr hgeo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have h0_eq : riemannianExp I N y ((-1 : ℝ) • tangentSpaceCast I (γ 1) y (curveVelocity I γ 1)) =
      x := by
    have hm := hgeo_on.maximalGeodesic_sub_eq (show (1 : ℝ) ∈ Ioo (-1) 2 by norm_num)
      (show (0 : ℝ) ∈ Ioo (-1) 2 by norm_num)
    rw [zero_sub] at hm
    have hcast_exp : ∀ {p q : N} (hpq : p = q) (w : TangentSpace I p) (s : ℝ),
        maximalGeodesic I N p w s = riemannianExp I N q (s • tangentSpaceCast I p q w) :=
      fun hpq w s ↦ by
        subst hpq
        change maximalGeodesic I N _ w s = riemannianExp I N _ (s • w)
        rw [riemannianExp_smul]
    rw [hcast_exp hγ1] at hm
    simpa [γ] using hm
  have hv1 : tangentSpaceCast I (γ 1) y (curveVelocity I γ 1) = -hadamardLog I y x := by
    have hlog :
        (-1 : ℝ) • tangentSpaceCast I (γ 1) y (curveVelocity I γ 1) = hadamardLog I y x := by
      rw [← h0_eq, hadamardLog_riemannianExp]
    simpa [neg_one_smul] using congrArg Neg.neg hlog
  rw [hadamardGeodesicParallelTransport_def I x y hgeo.contMDiff_infty,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    tangentSpaceCastIso_apply, tangentSpaceCastIso_apply]
  change tangentSpaceCast I (γ 1) y
    (RiemannianGeometry.parallelTransport hgeo.contMDiff_infty 0 1
      (tangentSpaceCast I x (γ 0) (hadamardLog I x y))) = -hadamardLog I y x
  rw [hv0, hvel, hv1]

omit [I.Boundaryless] [IsRiemannianManifold I N] [ConnectedSpace N] [SimplyConnectedSpace N]
  [CompleteSpace N] [IsHadamardManifold I N] in
private lemma alongCurve_eq_zero_of_eq {γ₁ γ₂ : ℝ → N} {V₁ : ∀ t, TangentSpace I (γ₁ t)}
    (heq : ∀ u : ℝ, γ₁ u = γ₂ u) (t : ℝ)
    (hzero : alongCurve (leviCivitaConnection I N) γ₁ V₁ t = 0) :
    alongCurve (leviCivitaConnection I N) γ₂
      (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq t
  have hev_sec : sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t) =
      sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t) := by
    ext u
    have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
        TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
      TotalSpace.ext (heq u) (TauCeti.heq_tangentSpaceCast (heq u) (V₁ u)).symm
    rw [sectionCoord_apply, sectionCoord_apply]
    exact congrArg (fun z : TangentBundle I N ↦
      (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.2) htot
  have hinchart : alongCurveInChartWithin (leviCivitaConnection I N) γ₁ V₁ univ (γ₂ t) t =
      alongCurveInChartWithin (leviCivitaConnection I N) γ₂
        (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) univ (γ₂ t) t := by
    have hchart : extChartAt I (γ₂ t) ∘ γ₁ = extChartAt I (γ₂ t) ∘ γ₂ := by
      funext u
      exact congrArg (extChartAt I (γ₂ t)) (heq u)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      hev_sec, hchart, hpt]
  rw [← alongCurveWithin_univ] at hzero ⊢
  rw [alongCurveWithin_apply, ← hinchart]
  rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin (leviCivitaConnection I N) γ₁ V₁ univ (γ₁ t) t =
      alongCurveInChartWithin (leviCivitaConnection I N) γ₁ V₁ univ (γ₂ t) t := by
    rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : N), q = γ₂ t → ∀ z : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q z)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) z) := by
    intro q hq z
    subst hq
    rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

/-- Reversing the Hadamard geodesic inverts `hadamardGeodesicParallelTransport`. -/
@[simp]
theorem hadamardGeodesicParallelTransport_symm (x y : N) :
    (hadamardGeodesicParallelTransport I x y).symm = hadamardGeodesicParallelTransport I y x := by
  ext w
  rw [LinearIsometryEquiv.symm_apply_eq]
  let γ : ℝ → N := fun t ↦ riemannianExp I N x (t • hadamardLog I x y)
  let σ : ℝ → N := fun t ↦ riemannianExp I N y (t • hadamardLog I y x)
  have hγ_geo := isGeodesicCurve_hadamardGeodesic I x y
  have hσ_geo := isGeodesicCurve_hadamardGeodesic I y x
  have hrev : ∀ t : ℝ, σ (1 - t) = γ t := fun t ↦
    (riemannianExp_hadamardLog_sub_one_eq I x y t).symm
  let w₀ : TangentSpace I (σ 0) := tangentSpaceCast I y (σ 0) w
  let W : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t ↦ tangentSpaceCast I (σ (1 - t)) (γ t)
      (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀ (1 - t))
  have hW_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) := by
    have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ (1 : ℝ) - t) :=
      ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff
    have hcomp := (RiemannianGeometry.contMDiff_parallelSection hσ_geo.contMDiff_infty 0 w₀).comp
      hsub
    exact hcomp.congr fun t ↦ TotalSpace.ext (hrev t).symm
      (TauCeti.heq_tangentSpaceCast (hrev t) _)
  have hW_coord : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t := fun t ↦
    differentiableAt_sectionCoord γ W ((hW_sm t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hW_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I N) γ W t = 0 := fun t ↦ by
    let φ : ℝ → ℝ := fun s ↦ 1 - s
    have hφ : DifferentiableAt ℝ φ t := (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
    have hσc : DifferentiableAt ℝ (extChartAt I (σ (φ t)) ∘ σ) (φ t) :=
      ((contMDiffAt_extChartAt' (mem_chart_source H (σ (φ t)))).comp (φ t)
        hσ_geo.contMDiff_infty.contMDiffAt).contDiffAt.differentiableAt (by simp)
    have hVc : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) σ
          (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀) (σ (φ t)))
        (φ t) :=
      differentiableAt_sectionCoord σ _
        ((RiemannianGeometry.contMDiff_parallelSection hσ_geo.contMDiff_infty 0 w₀
          (φ t)).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hcomp := alongCurve_comp (leviCivitaConnection I N) σ
      (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀) φ hφ hσc hVc
    rw [RiemannianGeometry.alongCurve_parallelSection, smul_zero] at hcomp
    exact alongCurve_eq_zero_of_eq I hrev t hcomp
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, riemannianExp_hadamardLog]
  have hσ0 : σ 0 = y := by simp [σ]
  have hσ1 : σ 1 = x := by simp [σ, riemannianExp_hadamardLog]
  have hW0 : W 0 = tangentSpaceCast I x (γ 0) (hadamardGeodesicParallelTransport I y x w) := by
    rw [hadamardGeodesicParallelTransport_def I y x hσ_geo.contMDiff_infty,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      tangentSpaceCastIso_apply, tangentSpaceCastIso_apply,
      RiemannianGeometry.parallelTransport_def]
    dsimp only [W]
    have hpar_eq : HEq
        (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀ ((1 : ℝ) - 0))
        (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀ 1) := by
      have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
      rw [h10]
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (hrev 0) _).trans
      (hpar_eq.trans ((TauCeti.heq_tangentSpaceCast hσ1 _).symm.trans
        (TauCeti.heq_tangentSpaceCast (I := I) hγ0 _).symm)))
  have heq := CovariantDerivative.eq_curveParallelSection_of_alongCurve_eq_zero
    (leviCivitaConnection I N) RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
    hγ_geo.contMDiff_infty hW_coord hW_par hW0 1
  rw [hadamardGeodesicParallelTransport_def I x y hγ_geo.contMDiff_infty,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    tangentSpaceCastIso_apply, tangentSpaceCastIso_apply,
    RiemannianGeometry.parallelTransport_def,
    RiemannianGeometry.parallelSection_def hγ_geo.contMDiff_infty]
  change w = tangentSpaceCast I (γ 1) y
    (curveParallelSection (leviCivitaConnection I N)
      RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn hγ_geo.contMDiff_infty 0
      (tangentSpaceCast I x (γ 0) (hadamardGeodesicParallelTransport I y x w)) 1)
  rw [← heq]
  dsimp only [W]
  have hpar0 : HEq
      (RiemannianGeometry.parallelSection hσ_geo.contMDiff_infty 0 w₀ ((1 : ℝ) - 1)) w := by
    have h11 : (1 : ℝ) - 1 = 0 := sub_self 1
    rw [h11, RiemannianGeometry.parallelSection_apply_self]
    exact TauCeti.heq_tangentSpaceCast (I := I) hσ0 w
  exact eq_of_heq (((TauCeti.heq_tangentSpaceCast hγ1 _).trans
    (TauCeti.heq_tangentSpaceCast (hrev 1) _)).trans hpar0).symm

/-- Dual parallel transport `τ_{x → y}^* : T^*_y N ≃ₗᵢ T^*_x N` along the unique geodesic
segment from `x` to `y` on a Hadamard manifold. -/
def hadamardDualParallelTransport (x y : N) :
    StrongDual ℝ (TangentSpace I y) ≃ₗᵢ[ℝ] StrongDual ℝ (TangentSpace I x) :=
  strongDualEquiv (hadamardGeodesicParallelTransport I x y)

/-- Definitional unfolding of `hadamardDualParallelTransport`. -/
theorem hadamardDualParallelTransport_def (x y : N) :
    ⇑(hadamardDualParallelTransport I x y) = fun α ↦
      α.comp (hadamardGeodesicParallelTransport I x y).toLinearIsometry.toContinuousLinearMap := by
  rw [hadamardDualParallelTransport]
  rfl

/-- Evaluating `hadamardDualParallelTransport` on a covector and a tangent vector. -/
@[simp]
theorem hadamardDualParallelTransport_apply (x y : N) (α : StrongDual ℝ (TangentSpace I y))
    (v : TangentSpace I x) :
    hadamardDualParallelTransport I x y α v = α (hadamardGeodesicParallelTransport I x y v) := by
  rw [hadamardDualParallelTransport]
  rfl

/-- Dual parallel transport from a point to itself is the identity. -/
@[simp]
theorem hadamardDualParallelTransport_self (x : N) :
    hadamardDualParallelTransport I x x =
      LinearIsometryEquiv.refl ℝ (StrongDual ℝ (TangentSpace I x)) := by
  ext α v
  simp [hadamardGeodesicParallelTransport_self]

/-- Inverse of `hadamardDualParallelTransport`. -/
@[simp]
theorem hadamardDualParallelTransport_symm (x y : N) :
    (hadamardDualParallelTransport I x y).symm = hadamardDualParallelTransport I y x := by
  refine LinearIsometryEquiv.ext fun α ↦ (hadamardDualParallelTransport I x y).symm_apply_eq.mpr ?_
  ext v
  rw [hadamardDualParallelTransport_apply, hadamardDualParallelTransport_apply,
    ← hadamardGeodesicParallelTransport_symm, LinearIsometryEquiv.symm_apply_apply]

end HadamardDual

variable (M) in
/-- The **holonomy group** at `x : M`, consisting of parallel transports around closed piecewise
smooth loops based at `x`. -/
def holonomyGroup (x : M) : Subgroup (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x) where
  carrier :=
    { g | ∃ (c : PiecewiseSmoothCurve I M) (hs : c.start = x) (hf : c.finish = x),
      g = (tangentSpaceCastIso I hs.symm).trans
        ((piecewiseParallelTransport I c).trans (tangentSpaceCastIso I hf)) }
  one_mem' := by
    let c := PiecewiseSmoothCurve.ofSmooth I (fun _ ↦ x) contMDiff_const 0 0 le_rfl
    refine ⟨c, rfl, rfl, ?_⟩
    ext v
    simp only [LinearIsometryEquiv.one_def, LinearIsometryEquiv.trans_apply,
      tangentSpaceCastIso_apply]
    change v = tangentSpaceCast I c.finish x
      (piecewiseParallelTransport I c (tangentSpaceCast I x c.start v))
    rw [piecewiseParallelTransport_ofSmooth, RiemannianGeometry.parallelTransport_refl]
    change v = tangentSpaceCast I x x (tangentSpaceCast I x x v)
    rw [tangentSpaceCast_self, tangentSpaceCast_self]
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hs₁, hf₁, rfl⟩ ⟨c₂, hs₂, hf₂, rfl⟩
    let hlink : c₂.finish = c₁.start := hf₂.trans hs₁.symm
    refine ⟨c₂.concat c₁ hlink, (c₂.concat_start c₁ hlink).trans hs₂,
      (c₂.concat_finish c₁ hlink).trans hf₁, ?_⟩
    have hcat_v := DFunLike.congr_fun (piecewiseParallelTransport_concat I c₂ c₁ hlink)
    simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply] at hcat_v
    ext v
    simp only [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply,
      tangentSpaceCastIso_apply]
    rw [tangentSpaceCast_trans I hf₂ hs₁.symm, ← hcat_v (tangentSpaceCast I x c₂.start v),
      tangentSpaceCast_trans I (c₂.concat_finish c₁ hlink) hf₁,
      tangentSpaceCast_trans I hs₂.symm (c₂.concat_start c₁ hlink).symm]
  inv_mem' := by
    rintro g ⟨c, hs, hf, rfl⟩
    refine ⟨c.reverse, c.reverse_start.trans hf, c.reverse_finish.trans hs, ?_⟩
    have hrev_v := DFunLike.congr_fun (piecewiseParallelTransport_reverse I c)
    ext v
    simp only [LinearIsometryEquiv.inv_def, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply, tangentSpaceCastIso_symm]
    rw [← hrev_v (tangentSpaceCast I x c.finish v)]
    simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIso_apply]
    rw [tangentSpaceCast_trans I c.reverse_finish hs,
      tangentSpaceCast_trans I hf.symm c.reverse_start.symm]

variable (M) in
/-- Membership characterization for `holonomyGroup`. -/
theorem mem_holonomyGroup_iff (x : M) (g : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x) :
    g ∈ holonomyGroup I M x ↔
      ∃ (c : PiecewiseSmoothCurve I M) (hs : c.start = x) (hf : c.finish = x),
        g = (tangentSpaceCastIso I hs.symm).trans
          ((piecewiseParallelTransport I c).trans (tangentSpaceCastIso I hf)) :=
  Iff.rfl

variable (M) in
/-- Carrier-set unfolding identity for `holonomyGroup`. -/
theorem holonomyGroup_eq (x : M) :
    (holonomyGroup I M x : Set (TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x)) =
      { g | ∃ (c : PiecewiseSmoothCurve I M) (hs : c.start = x) (hf : c.finish = x),
        g = (tangentSpaceCastIso I hs.symm).trans
          ((piecewiseParallelTransport I c).trans (tangentSpaceCastIso I hf)) } :=
  Set.ext fun g ↦ mem_holonomyGroup_iff I M x g

private lemma orientation_map_parallelTransport {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ)
    (o : TauCeti.Manifold.Orientation I M (Fin (Module.finrank ℝ E))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E))
      (RiemannianGeometry.parallelTransport hγ a b).toLinearEquiv
      (o.orientationAt (γ a)) = o.orientationAt (γ b) := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hm0
    have : DiscreteTopology M := discreteTopology_iff_forall_isOpen.mpr fun s ↦
      isOpen_iff_mem_nhds.mpr fun x hx ↦
        Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x) fun y hy ↦
          ((extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _)) ▸ hx
    have hγba : γ b = γ a := (isPreconnected_univ.image γ hγ.continuous.continuousOn).subsingleton
      (mem_image_of_mem γ (mem_univ b)) (mem_image_of_mem γ (mem_univ a))
    have hsub_zero : ∀ (x y : M), y = x → ∀ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
        _root_.Orientation.map (Fin (Module.finrank ℝ E)) L (o.orientationAt x) =
          o.orientationAt y := by
      intro x y hyx L; subst hyx
      have : Subsingleton (TangentSpace I y) := (Module.finrank_zero_iff (R := ℝ)).mp
        ((TauCeti.finrank_tangentSpace (I := I) y).trans hm0)
      rw [show L = LinearEquiv.refl ℝ (TangentSpace I y) from
        LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _]; simp
    exact hsub_zero (γ a) (γ b) hγba (RiemannianGeometry.parallelTransport hγ a b).toLinearEquiv
  · have : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp hm_pos
    let hfact_a : Fact (Module.finrank ℝ (TangentSpace I (γ a)) = Module.finrank ℝ E) :=
      o.fact_finrank_tangentSpace (γ a)
    let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ a)) :=
      ((stdOrthonormalBasis ℝ (TangentSpace I (γ a))).reindex
        (finCongr hfact_a.out)).adjustToOrientation (o.orientationAt (γ a))
    have hb₀_or : b₀.toBasis.orientation = o.orientationAt (γ a) :=
      OrthonormalBasis.orientation_adjustToOrientation _ _
    let f (t : ℝ) : ℝ := riemannianVolumeForm o (γ t)
      (fun i ↦ RiemannianGeometry.parallelSection hγ a (b₀ i) t)
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hf_cont : Continuous f := by
      have hvol := (isSmoothForm_riemannianVolumeForm (n := (∞ : ℕ∞ω)) o).contMDiff.comp
        (hγ.of_le (by simp))
      have heval := ContMDiff.continuousAlternatingMap_bundle_apply
        (F₁ := E) (F₂ := ℝ) (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ)
        (b := γ) (v := fun i t ↦ RiemannianGeometry.parallelSection hγ a (b₀ i) t) hvol
        (fun i ↦ (RiemannianGeometry.contMDiff_parallelSection hγ a (b₀ i)).of_le (by simp))
      exact continuous_iff_continuousAt.mpr fun t ↦ by
        simpa [f] using ((contMDiffAt_totalSpace_iff.mp (heval t)).2).continuousAt
    have hf_abs : ∀ t : ℝ, |f t| = 1 := fun t ↦ by
      have horth_t : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E) ↦
          RiemannianGeometry.parallelSection hγ a (b₀ i) t) := by
        rw [orthonormal_iff_ite]; intro i j
        have hpt : ∀ k, RiemannianGeometry.parallelSection hγ a (b₀ k) t =
            RiemannianGeometry.parallelTransport hγ a t (b₀ k) :=
          fun k ↦ (RiemannianGeometry.parallelTransport_def hγ a t (b₀ k)).symm
        rw [hpt i, hpt j, LinearIsometryEquiv.inner_map_map]
        exact orthonormal_iff_ite.mp b₀.orthonormal i j
      let bt : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)) :=
        OrthonormalBasis.mk horth_t (horth_t.linearIndependent.span_eq_top_of_card_eq_finrank
          (o.finrank_tangentSpace_eq (γ t)).symm).ge
      have hbt_coe : (bt : Fin (Module.finrank ℝ E) → TangentSpace I (γ t)) =
          fun i ↦ RiemannianGeometry.parallelSection hγ a (b₀ i) t := by ext i; simp [bt]
      simpa only [f, ← hbt_coe] using abs_riemannianVolumeForm_apply_orthonormal o (γ t) bt
    have hfa : f a = 1 := by
      have heq_a : (fun i : Fin (Module.finrank ℝ E) ↦
          RiemannianGeometry.parallelSection hγ a (b₀ i) a) = b₀ :=
        funext fun i ↦ RiemannianGeometry.parallelSection_apply_self hγ a (b₀ i)
      simpa only [f, heq_a] using riemannianVolumeForm_apply_orthonormal o (γ a) b₀ hb₀_or
    have hfb : f b = 1 := by
      by_contra hfb_ne
      have hfb_neg : f b = -1 := ((abs_eq (zero_le_one' ℝ)).mp (hf_abs b)).resolve_left hfb_ne
      rcases le_total a b with hab | hba
      · obtain ⟨t, _, hft⟩ := intermediate_value_Icc' hab hf_cont.continuousOn
          (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨by linarith, by linarith⟩)
        have habs_zero := hf_abs t; rw [hft, abs_zero] at habs_zero; norm_num at habs_zero
      · obtain ⟨t, _, hft⟩ := intermediate_value_Icc hba hf_cont.continuousOn
          (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨by linarith, by linarith⟩)
        have habs_zero := hf_abs t; rw [hft, abs_zero] at habs_zero; norm_num at habs_zero
    let b₁ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ b)) :=
      b₀.map (RiemannianGeometry.parallelTransport hγ a b)
    have hb₁_vol : riemannianVolumeForm o (γ b) b₁ = 1 := by
      simpa only [f, show (b₁ : Fin (Module.finrank ℝ E) → TangentSpace I (γ b)) =
        fun i ↦ RiemannianGeometry.parallelSection hγ a (b₀ i) b from funext fun i ↦ by
          simp [b₁, RiemannianGeometry.parallelTransport_def]] using hfb
    have hb₁_or : b₁.toBasis.orientation = o.orientationAt (γ b) := by
      by_contra hne; linarith [riemannianVolumeForm_apply_orthonormal_of_opposite o (γ b) b₁ hne]
    rw [← hb₀_or, ← Module.Basis.orientation_map,
      ← (Module.Basis.eq_of_apply_eq fun i ↦ by simp [b₁] :
        b₁.toBasis = b₀.toBasis.map (RiemannianGeometry.parallelTransport hγ a b).toLinearEquiv),
      hb₁_or]

private lemma orientation_map_listParallelTransport
    (l : List (SmoothCurveSegment I M)) (hl : l ≠ [])
    (hc : l.IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a))
    (o : TauCeti.Manifold.Orientation I M (Fin (Module.finrank ℝ E))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E))
      (listParallelTransport I l hl hc).toLinearEquiv
      (o.orientationAt ((l.head hl).curve (l.head hl).a)) =
      o.orientationAt ((l.getLast hl).curve (l.getLast hl).b) := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons s rest ih =>
    rcases rest with _ | ⟨t, rest'⟩
    · exact orientation_map_parallelTransport I s.smooth s.a s.b o
    · have hst : s.curve s.b = t.curve t.a := (List.isChain_cons_cons.mp hc).1
      have htr : (t :: rest').IsChain (fun s₁ s₂ ↦ s₁.curve s₁.b = s₂.curve s₂.a) :=
        (List.isChain_cons_cons.mp hc).2
      have ih' := ih (List.cons_ne_nil t rest') htr
      have hstep := orientation_map_parallelTransport I s.smooth s.a s.b o
      have hcast : _root_.Orientation.map (Fin (Module.finrank ℝ E))
          (tangentSpaceCastIso I hst).toLinearEquiv (o.orientationAt (s.curve s.b)) =
          o.orientationAt (t.curve t.a) := by
        generalize hy : t.curve t.a = y at hst ⊢
        cases hst
        simp
      let L₁ : TangentSpace I (s.curve s.a) ≃ₗ[ℝ] TangentSpace I (s.curve s.b) :=
        (RiemannianGeometry.parallelTransport s.smooth s.a s.b).toLinearEquiv
      let L₂ : TangentSpace I (s.curve s.b) ≃ₗ[ℝ] TangentSpace I (t.curve t.a) :=
        (tangentSpaceCastIso I hst).toLinearEquiv
      let L₃ : TangentSpace I (t.curve t.a) ≃ₗ[ℝ]
          TangentSpace I (((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b) :=
        (listParallelTransport I (t :: rest') (List.cons_ne_nil t rest') htr).toLinearEquiv
      have hmap : _root_.Orientation.map (Fin (Module.finrank ℝ E)) (L₁.trans (L₂.trans L₃))
          (o.orientationAt (s.curve s.a)) =
          o.orientationAt (((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b) := by
        rw [_root_.Orientation.map_trans, _root_.Orientation.map_trans, hstep, hcast]
        exact ih'
      have hEq : (listParallelTransport I (s :: t :: rest') hl hc).toLinearEquiv =
          L₁.trans (L₂.trans L₃) := by
        ext v
        exact DFunLike.congr_fun
          (congrArg LinearIsometryEquiv.toLinearEquiv
            (rfl : listParallelTransport I (s :: t :: rest') hl hc = _)) v
      exact (congrArg (fun (L : TangentSpace I (s.curve s.a) ≃ₗ[ℝ]
          TangentSpace I (((t :: rest').getLast (List.cons_ne_nil t rest')).curve
            ((t :: rest').getLast (List.cons_ne_nil t rest')).b)) ↦
          _root_.Orientation.map (Fin (Module.finrank ℝ E)) L (o.orientationAt (s.curve s.a)))
        hEq).trans hmap

/-- Every holonomy transformation on a simply connected (hence orientable) manifold preserves
orientation and thus has determinant `1` (`Hol_x(M) ⊆ SO(T_x M)`). -/
theorem det_eq_one_of_mem_holonomyGroup [SimplyConnectedSpace M] {x : M}
    {g : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x} (hg : g ∈ holonomyGroup I M x) :
    LinearMap.det g.toLinearMap = 1 := by
  obtain ⟨c, hs, hf, rfl⟩ := (mem_holonomyGroup_iff I M x g).mp hg
  obtain ⟨o⟩ := (TauCeti.Manifold.orientable_of_simplyConnectedSpace (I := I)
    (M := M)).nonempty_orientation
  have hlist := orientation_map_listParallelTransport I c.segments c.nonempty c.chain o
  have hmap : _root_.Orientation.map (Fin (Module.finrank ℝ E))
      ((tangentSpaceCastIso I hs.symm).trans
        ((piecewiseParallelTransport I c).trans (tangentSpaceCastIso I hf))).toLinearEquiv
      (o.orientationAt x) = o.orientationAt x := by
    rw [LinearIsometryEquiv.toLinearEquiv_trans, _root_.Orientation.map_trans,
      LinearIsometryEquiv.toLinearEquiv_trans, _root_.Orientation.map_trans]
    have hs_cast : _root_.Orientation.map (Fin (Module.finrank ℝ E))
        (tangentSpaceCastIso I hs.symm).toLinearEquiv (o.orientationAt x) =
        o.orientationAt c.start := by
      cases hs
      simp
    have hf_cast : _root_.Orientation.map (Fin (Module.finrank ℝ E))
        (tangentSpaceCastIso I hf).toLinearEquiv (o.orientationAt c.finish) =
        o.orientationAt x := by
      cases hf
      simp
    rw [hs_cast]
    change _root_.Orientation.map _ (tangentSpaceCastIso I hf).toLinearEquiv
        (_root_.Orientation.map _
          (listParallelTransport I c.segments c.nonempty c.chain).toLinearEquiv
          (o.orientationAt
            ((c.segments.head c.nonempty).curve (c.segments.head c.nonempty).a))) =
      o.orientationAt x
    rw [hlist]
    exact hf_cast
  exact (LinearIsometryEquiv.orientation_map_eq_self_iff_det_eq_one (o.orientationAt x)
    (by simp [TauCeti.finrank_tangentSpace]) _).mp hmap

end DualAndHolonomy

end Manifold
