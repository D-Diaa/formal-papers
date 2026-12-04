/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ComplexMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Complex Connections and Levi-Civita Connections of Complex Metrics

Complex covariant derivatives on `ℂ ⊗[ℝ] TM` over smooth real manifolds `M`, torsion, metric
compatibility, Koszul characterization, existence, uniqueness, smoothness, scaling invariance, and
agreement with the complexified real Levi-Civita connection.

## Main declarations

- `Manifold.ComplexConnection`, `Manifold.ComplexConnection.torsion`,
  `Manifold.ComplexConnection.IsTorsionFree`, `Manifold.ContMDiffComplexConnection`:
  complex covariant derivatives on `ℂ ⊗[ℝ] TM` and their smoothness.
- `Manifold.ComplexMetric.IsMetricCompatible`, `Manifold.ComplexMetric.IsLeviCivitaConnection`,
  `Manifold.ComplexMetric.complexKoszul`, `Manifold.ComplexMetric.isLeviCivitaConnection_iff`,
  `Manifold.ComplexMetric.IsLeviCivitaConnection.uniqueness`: Koszul characterization and
  uniqueness of the Levi-Civita connection.
- `Manifold.ComplexMetric.leviCivitaConnection`,
  `Manifold.ComplexMetric.isLeviCivitaConnection_leviCivitaConnection`,
  `Manifold.ComplexMetric.instContMDiffComplexConnection_leviCivitaConnection`: existence and
  smoothness of the complex Levi-Civita connection.
- `Manifold.ComplexMetric.leviCivitaConnection_ofNondegenerateMetric_one_tmul`,
  `Manifold.ComplexMetric.leviCivitaConnection_smul`,
  `Manifold.ComplexMetric.const_leviCivitaConnection_eq_zero`: bridges to real metrics, constant
  rescalings, and vanishing on constant vector fields for flat constant metrics.
-/

public section

open Bundle FiberBundle Filter Set TensorProduct VectorField
open scoped ContDiff Manifold TensorProduct Topology

noncomputable section

namespace Manifold

section ComplexConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I M) in
/-- A complex covariant derivative on `ℂ ⊗[ℝ] TM`. -/
structure ComplexConnection where
  /-- Action `∇ Y x v = (∇_v Y)_x`. -/
  cov : (Π x : M, ℂ ⊗[ℝ] TangentSpace I x) →
    (Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x))
  /-- Additivity in the differentiated complex vector field at differentiable points. -/
  add_on : ∀ {Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M},
    IsMDiffAtComplexVectorField I Y x → IsMDiffAtComplexVectorField I Y' x →
    cov (Y + Y') x = cov Y x + cov Y' x
  /-- Leibniz rule with respect to `ℂ`-valued functions differentiable at `x`. -/
  leibniz_on : ∀ {f : M → ℂ} {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M},
    MDifferentiableAt I 𝓘(ℝ, ℂ) f x → IsMDiffAtComplexVectorField I Y x →
    cov (f • Y) x = f x • cov Y x + (complexMvfderiv I f x).smulRight (Y x)

namespace ComplexConnection

instance : CoeFun (ComplexConnection I M)
    fun _ ↦ (Π x : M, ℂ ⊗[ℝ] TangentSpace I x) →
      (Π x : M, (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x)) where
  coe := ComplexConnection.cov

@[ext] theorem ext {cov₁ cov₂ : ComplexConnection I M} (h : ∀ Y x v, cov₁ Y x v = cov₂ Y x v) :
    cov₁ = cov₂ := by
  cases cov₁; cases cov₂; congr 1; funext Y x; exact LinearMap.ext (h Y x)

theorem add (cov : ComplexConnection I M) {Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hY : IsMDiffAtComplexVectorField I Y x) (hY' : IsMDiffAtComplexVectorField I Y' x) :
    cov (Y + Y') x = cov Y x + cov Y' x := cov.add_on hY hY'

theorem leibniz (cov : ComplexConnection I M) {f : M → ℂ}
    {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hY : IsMDiffAtComplexVectorField I Y x)
    (v : ℂ ⊗[ℝ] TangentSpace I x) :
    cov (f • Y) x v = f x • cov Y x v + complexMvfderiv I f x v • Y x := by
  simpa using LinearMap.congr_fun (cov.leibniz_on hf hY) v

theorem const_smul (cov : ComplexConnection I M) (c : ℂ)
    {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} (hY : IsMDiffAtComplexVectorField I Y x) :
    cov (c • Y) x = c • cov Y x := by
  have h := cov.leibniz_on (f := fun _ ↦ c) mdifferentiableAt_const hY
  change cov (c • Y) x = c • cov Y x + (complexMvfderiv I (fun _ ↦ c) x).smulRight (Y x) at h
  simpa [complexMvfderiv_const] using h

@[simp] theorem zero (cov : ComplexConnection I M) (x : M) :
    cov (0 : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) x = 0 := by
  simpa using cov.const_smul 0 (IsMDiffAtComplexVectorField.zero x)

theorem neg (cov : ComplexConnection I M) {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hY : IsMDiffAtComplexVectorField I Y x) : cov (-Y) x = -cov Y x := by
  simpa using cov.const_smul (-1 : ℂ) hY

theorem sub (cov : ComplexConnection I M) {Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hY : IsMDiffAtComplexVectorField I Y x) (hY' : IsMDiffAtComplexVectorField I Y' x) :
    cov (Y - Y') x = cov Y x - cov Y' x := by
  rw [sub_eq_add_neg, cov.add hY hY'.neg, cov.neg hY', sub_eq_add_neg]

theorem congr_of_eventuallyEq (cov : ComplexConnection I M)
    {Y Y' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hY : IsMDiffAtComplexVectorField I Y x) (hYY' : ∀ᶠ y in 𝓝 x, Y y = Y' y) :
    cov Y x = cov Y' x := by
  classical
  obtain ⟨s, hss, hs_open, hxs⟩ := mem_nhds_iff.mp hYY'
  let ψ : M → ℂ := fun y ↦ if y ∈ s then 1 else 0
  have hψ1 : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) :=
    eventually_of_mem (hs_open.mem_nhds hxs) fun y hy ↦ by simp [ψ, hy]
  have hψ0 : ψ • (Y - Y') = 0 := funext fun y ↦ by
    by_cases hy : y ∈ s
    · simp [ψ, hy, sub_eq_zero.mpr (hss hy)]
    · simp [ψ, hy]
  have hY' := hY.congr_of_eventuallyEq hYY'
  have hL := cov.leibniz_on (mdifferentiableAt_const.congr_of_eventuallyEq hψ1) (hY.sub hY')
  rw [hψ0, cov.zero, complexMvfderiv_congr_of_eventuallyEq hψ1, complexMvfderiv_const] at hL
  have hdiff : cov (Y - Y') x = 0 := by
    have hx1 : ψ x = 1 := by simp [ψ, hxs]
    refine LinearMap.ext fun v ↦ ?_; simpa [hx1] using (LinearMap.congr_fun hL v).symm
  rw [cov.sub hY hY', sub_eq_zero] at hdiff; exact hdiff

/-- Torsion of a complex connection `cov`. -/
def torsion (cov : ComplexConnection I M) (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    ℂ ⊗[ℝ] TangentSpace I x :=
  cov Y x (X x) - cov X x (Y x) - TauCeti.complexMlieBracket I X Y x

theorem torsion_def (cov : ComplexConnection I M) (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x)
    (x : M) : cov.torsion X Y x =
      cov Y x (X x) - cov X x (Y x) - TauCeti.complexMlieBracket I X Y x := by rfl

theorem torsion_swap (cov : ComplexConnection I M) (X Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x)
    (x : M) : cov.torsion X Y x = -cov.torsion Y X x := by
  simp only [torsion_def, TauCeti.complexMlieBracket_swap_apply (Z := X) (W := Y)]; abel

@[simp] theorem torsion_self (cov : ComplexConnection I M)
    (X : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) : cov.torsion X X x = 0 := by
  have hs := TauCeti.complexMlieBracket_swap_apply (I := I) (Z := X) (W := X) (x := x)
  have h2 : (2 : ℂ) • TauCeti.complexMlieBracket I X X x = 0 := by
    rw [two_smul]; nth_rw 2 [hs]; simp
  simp [torsion_def, (smul_eq_zero.mp h2).resolve_left two_ne_zero]

/-- A complex connection is torsion free if `∇_X Y - ∇_Y X = [X, Y]` on differentiable complex
vector fields. -/
def IsTorsionFree (cov : ComplexConnection I M) : Prop :=
  ∀ ⦃x : M⦄ ⦃X Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
    IsMDiffAtComplexVectorField I X x → IsMDiffAtComplexVectorField I Y x →
    cov.torsion X Y x = 0

theorem isTorsionFree_def (cov : ComplexConnection I M) :
    cov.IsTorsionFree ↔ ∀ ⦃x : M⦄ ⦃X Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
      IsMDiffAtComplexVectorField I X x → IsMDiffAtComplexVectorField I Y x →
      cov.torsion X Y x = 0 := Iff.rfl

@[simp] theorem isTorsionFree_iff (cov : ComplexConnection I M) :
    cov.IsTorsionFree ↔ ∀ ⦃x : M⦄ ⦃X Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
      IsMDiffAtComplexVectorField I X x → IsMDiffAtComplexVectorField I Y x →
      cov Y x (X x) - cov X x (Y x) = TauCeti.complexMlieBracket I X Y x := by
  simp only [IsTorsionFree, torsion_def, sub_eq_zero]

end ComplexConnection

variable (I M) in
/-- Smoothness of a complex connection. -/
class ContMDiffComplexConnection (cov : ComplexConnection I M) : Prop where
  contMDiff_apply : ∀ {Y X : Π x : M, ℂ ⊗[ℝ] TangentSpace I x},
    ContMDiffComplexVectorField I Y → ContMDiffComplexVectorField I X →
    ContMDiffComplexVectorField I (fun x ↦ cov Y x (X x))

namespace ComplexMetric

/-- Compatibility of a complex connection `cov` with a complex metric `g`. -/
def IsMetricCompatible (g : ComplexMetric I M) (cov : ComplexConnection I M) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
    IsMDiffAtComplexVectorField I Y x → IsMDiffAtComplexVectorField I Z x →
    ∀ v : ℂ ⊗[ℝ] TangentSpace I x,
      complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x v =
        g.complexify x (cov Y x v) (Z x) + g.complexify x (Y x) (cov Z x v)

theorem isMetricCompatible_def (g : ComplexMetric I M) (cov : ComplexConnection I M) :
    g.IsMetricCompatible cov ↔
      ∀ ⦃x : M⦄ ⦃Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
        IsMDiffAtComplexVectorField I Y x → IsMDiffAtComplexVectorField I Z x →
        ∀ v : ℂ ⊗[ℝ] TangentSpace I x,
          complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x v =
            g.complexify x (cov Y x v) (Z x) + g.complexify x (Y x) (cov Z x v) := Iff.rfl

theorem isMetricCompatible_iff (g : ComplexMetric I M) (cov : ComplexConnection I M) :
    g.IsMetricCompatible cov ↔
      ∀ ⦃x : M⦄ ⦃X Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
        IsMDiffAtComplexVectorField I X x → IsMDiffAtComplexVectorField I Y x →
        IsMDiffAtComplexVectorField I Z x →
        complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x (X x) =
          g.complexify x (cov Y x (X x)) (Z x) + g.complexify x (Y x) (cov Z x (X x)) := by
  refine ⟨fun h _ X Y Z _ hY hZ ↦ h hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  obtain ⟨X, hX, hXx⟩ := IsMDiffAtComplexVectorField.exists_eq v
  simpa only [hXx] using h hX hY hZ

/-- A complex connection is a Levi-Civita connection of `g` if it is metric compatible and
torsion free. -/
structure IsLeviCivitaConnection (g : ComplexMetric I M) (cov : ComplexConnection I M) : Prop where
  /-- Compatibility with the complex metric `g`. -/
  isMetricCompatible : g.IsMetricCompatible cov
  /-- Vanishing of the complex torsion. -/
  isTorsionFree : cov.IsTorsionFree

theorem isLeviCivitaConnection_def (g : ComplexMetric I M) (cov : ComplexConnection I M) :
    g.IsLeviCivitaConnection cov ↔ g.IsMetricCompatible cov ∧ cov.IsTorsionFree :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem IsMetricCompatible.smul {g : ComplexMetric I M} {cov : ComplexConnection I M}
    (h : g.IsMetricCompatible cov) (c : ℂ) (hc : c ≠ 0) :
    (g.smul c hc).IsMetricCompatible cov := by
  intro x Y Z hY hZ v
  have hfun : (fun y ↦ (g.smul c hc).complexify y (Y y) (Z y)) =
      fun y ↦ c * g.complexify y (Y y) (Z y) :=
    funext fun y ↦ g.complexify_smul c hc y (Y y) (Z y)
  rw [hfun, complexMvfderiv_const_smul (g.mdiffAt_complexify_apply hY hZ)]
  simp only [LinearMap.smul_apply, smul_eq_mul, complexify_smul, h hY hZ v]
  ring

theorem IsLeviCivitaConnection.smul {g : ComplexMetric I M} {cov : ComplexConnection I M}
    (h : g.IsLeviCivitaConnection cov) (c : ℂ) (hc : c ≠ 0) :
    (g.smul c hc).IsLeviCivitaConnection cov :=
  ⟨h.isMetricCompatible.smul c hc, h.isTorsionFree⟩

/-- The complex Koszul expression for a complex metric `g`. -/
def complexKoszul (g : ComplexMetric I M) (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    ℂ :=
  complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x (X x) +
    complexMvfderiv I (fun y ↦ g.complexify y (Z y) (X y)) x (Y x) -
    complexMvfderiv I (fun y ↦ g.complexify y (X y) (Y y)) x (Z x) +
    g.complexify x (TauCeti.complexMlieBracket I X Y x) (Z x) -
    g.complexify x (TauCeti.complexMlieBracket I Y Z x) (X x) +
    g.complexify x (TauCeti.complexMlieBracket I Z X x) (Y x)

theorem complexKoszul_def (g : ComplexMetric I M)
    (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    g.complexKoszul X Y Z x =
      complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x (X x) +
        complexMvfderiv I (fun y ↦ g.complexify y (Z y) (X y)) x (Y x) -
        complexMvfderiv I (fun y ↦ g.complexify y (X y) (Y y)) x (Z x) +
        g.complexify x (TauCeti.complexMlieBracket I X Y x) (Z x) -
        g.complexify x (TauCeti.complexMlieBracket I Y Z x) (X x) +
        g.complexify x (TauCeti.complexMlieBracket I Z X x) (Y x) := by
  rfl

theorem complexKoszul_sub_swap_first_two (g : ComplexMetric I M)
    (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    g.complexKoszul X Y Z x - g.complexKoszul Y X Z x =
      2 * g.complexify x (TauCeti.complexMlieBracket I X Y x) (Z x) := by
  have hs (U V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
      (fun y ↦ g.complexify y (U y) (V y)) = fun y ↦ g.complexify y (V y) (U y) :=
    funext fun y ↦ g.complexify_comm y (U y) (V y)
  simp only [complexKoszul]
  rw [hs Z Y, hs Y X, hs X Z, TauCeti.complexMlieBracket_swap_apply (Z := Y) (W := X),
    TauCeti.complexMlieBracket_swap_apply (Z := Y) (W := Z),
    TauCeti.complexMlieBracket_swap_apply (Z := X) (W := Z)]
  simp only [map_neg, LinearMap.neg_apply]; ring

theorem complexKoszul_add_swap_last_two (g : ComplexMetric I M)
    (X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    g.complexKoszul Z X Y x + g.complexKoszul Z Y X x =
      2 * complexMvfderiv I (fun y ↦ g.complexify y (X y) (Y y)) x (Z x) := by
  have hs (U V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
      (fun y ↦ g.complexify y (U y) (V y)) = fun y ↦ g.complexify y (V y) (U y) :=
    funext fun y ↦ g.complexify_comm y (U y) (V y)
  simp only [complexKoszul]
  rw [hs Y X, hs Y Z, hs X Z, TauCeti.complexMlieBracket_swap_apply (Z := Y) (W := X),
    TauCeti.complexMlieBracket_swap_apply (Z := X) (W := Z),
    TauCeti.complexMlieBracket_swap_apply (Z := Z) (W := Y)]
  simp only [map_neg, LinearMap.neg_apply]; ring

section KoszulCharacterize

theorem IsLeviCivitaConnection.two_apply_eq_complexKoszul {g : ComplexMetric I M}
    {cov : ComplexConnection I M} (h : g.IsLeviCivitaConnection cov) {x : M}
    {X Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    2 * g.complexify x (cov Y x (X x)) (Z x) = g.complexKoszul X Y Z x := by
  have hm1 := h.isMetricCompatible hY hZ (X x)
  have hm2 := h.isMetricCompatible hZ hX (Y x)
  have hm3 := h.isMetricCompatible hX hY (Z x)
  have ht := (ComplexConnection.isTorsionFree_iff cov).mp h.isTorsionFree
  have hXY := congrArg (fun v ↦ g.complexify x v (Z x)) (ht hX hY)
  have hYZ := congrArg (fun v ↦ g.complexify x v (X x)) (ht hY hZ)
  have hZX := congrArg (fun v ↦ g.complexify x v (Y x)) (ht hZ hX)
  simp only [map_sub, LinearMap.sub_apply] at hXY hYZ hZX
  simp only [complexKoszul, hm1, hm2, hm3, ← hXY, ← hYZ, ← hZX]
  rw [g.complexify_comm x (Y x) (cov Z x (X x)), g.complexify_comm x (Z x) (cov X x (Y x)),
    g.complexify_comm x (X x) (cov Y x (Z x))]
  ring

theorem isLeviCivitaConnection_iff {g : ComplexMetric I M} {cov : ComplexConnection I M} :
    g.IsLeviCivitaConnection cov ↔
      ∀ ⦃x : M⦄ ⦃X Y Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y⦄,
        IsMDiffAtComplexVectorField I X x → IsMDiffAtComplexVectorField I Y x →
        IsMDiffAtComplexVectorField I Z x →
        2 * g.complexify x (cov Y x (X x)) (Z x) = g.complexKoszul X Y Z x := by
  refine ⟨fun h _ _ _ _ hX hY hZ ↦ h.two_apply_eq_complexKoszul hX hY hZ, fun h ↦ ⟨?_, ?_⟩⟩
  · refine (isMetricCompatible_iff g cov).mpr fun x X Y Z hX hY hZ ↦ ?_
    have h1 := h hX hY hZ; have h2 := h hX hZ hY
    have hsum := g.complexKoszul_add_swap_last_two (X := Y) (Y := Z) (Z := X) (x := x)
    rw [g.complexify_comm x (Y x) (cov Z x (X x))]
    have h2' : 2 * complexMvfderiv I (fun y ↦ g.complexify y (Y y) (Z y)) x (X x) =
        2 * (g.complexify x (cov Y x (X x)) (Z x) + g.complexify x (cov Z x (X x)) (Y x)) := by
      linear_combination -hsum - h1 - h2
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2'
  · refine (ComplexConnection.isTorsionFree_iff cov).mpr fun x X Y hX hY ↦ ?_
    rw [← sub_eq_zero]; refine (g.complexify_nondegenerate x).1 _ fun v ↦ ?_
    obtain ⟨Z, hZ, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq v
    have h1 := h hX hY hZ; have h2 := h hY hX hZ
    have hsub := g.complexKoszul_sub_swap_first_two (X := X) (Y := Y) (Z := Z) (x := x)
    have h2' : 2 * g.complexify x (cov Y x (X x) - cov X x (Y x) -
        TauCeti.complexMlieBracket I X Y x) (Z x) = 0 := by
      simp only [map_sub, LinearMap.sub_apply]; linear_combination h1 - h2 + hsub
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero

theorem IsLeviCivitaConnection.uniqueness {g : ComplexMetric I M}
    {cov cov' : ComplexConnection I M} (h : g.IsLeviCivitaConnection cov)
    (h' : g.IsLeviCivitaConnection cov') {x : M} {Y : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hY : IsMDiffAtComplexVectorField I Y x) (v : ℂ ⊗[ℝ] TangentSpace I x) :
    cov Y x v = cov' Y x v := by
  rw [← sub_eq_zero]; refine (g.complexify_nondegenerate x).1 _ fun w ↦ ?_
  obtain ⟨X, hX, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq v
  obtain ⟨Z, hZ, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq w
  have hk := h.two_apply_eq_complexKoszul hX hY hZ
  have hk' := h'.two_apply_eq_complexKoszul hX hY hZ
  simp only [map_sub, LinearMap.sub_apply]
  exact (mul_eq_zero.mp (by linear_combination hk - hk')).resolve_left two_ne_zero

end KoszulCharacterize

section KoszulAlgebra

variable [IsManifold I 2 M] [CompleteSpace E] {g : ComplexMetric I M}
  {X X' Y Y' Z Z' : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} {f : M → ℂ}

theorem complexKoszul_add_first (hX : IsMDiffAtComplexVectorField I X x)
    (hX' : IsMDiffAtComplexVectorField I X' x)
    (hY : IsMDiffAtComplexVectorField I Y x) (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.complexKoszul (X + X') Y Z x = g.complexKoszul X Y Z x + g.complexKoszul X' Y Z x := by
  simp only [complexKoszul, Pi.add_apply, map_add, LinearMap.add_apply,
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hZ hX) (g.mdiffAt_complexify_apply hZ hX'),
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hX hY) (g.mdiffAt_complexify_apply hX' hY),
    TauCeti.complexMlieBracket_add_left hX.re hX.im hX'.re hX'.im,
    TauCeti.complexMlieBracket_add_right hX.re hX.im hX'.re hX'.im]; ring

theorem complexKoszul_add_third (hX : IsMDiffAtComplexVectorField I X x)
    (hY : IsMDiffAtComplexVectorField I Y x) (hZ : IsMDiffAtComplexVectorField I Z x)
    (hZ' : IsMDiffAtComplexVectorField I Z' x) :
    g.complexKoszul X Y (Z + Z') x = g.complexKoszul X Y Z x + g.complexKoszul X Y Z' x := by
  simp only [complexKoszul, Pi.add_apply, map_add, LinearMap.add_apply,
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hY hZ) (g.mdiffAt_complexify_apply hY hZ'),
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hZ hX) (g.mdiffAt_complexify_apply hZ' hX),
    TauCeti.complexMlieBracket_add_right hZ.re hZ.im hZ'.re hZ'.im,
    TauCeti.complexMlieBracket_add_left hZ.re hZ.im hZ'.re hZ'.im]; ring

theorem complexKoszul_add_second (hX : IsMDiffAtComplexVectorField I X x)
    (hY : IsMDiffAtComplexVectorField I Y x) (hY' : IsMDiffAtComplexVectorField I Y' x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.complexKoszul X (Y + Y') Z x = g.complexKoszul X Y Z x + g.complexKoszul X Y' Z x := by
  simp only [complexKoszul, Pi.add_apply, map_add, LinearMap.add_apply,
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hY hZ) (g.mdiffAt_complexify_apply hY' hZ),
    complexMvfderiv_fun_add (g.mdiffAt_complexify_apply hX hY) (g.mdiffAt_complexify_apply hX hY'),
    TauCeti.complexMlieBracket_add_right hY.re hY.im hY'.re hY'.im,
    TauCeti.complexMlieBracket_add_left hY.re hY.im hY'.re hY'.im]; ring

theorem complexKoszul_smul_first (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.complexKoszul (f • X) Y Z x = f x * g.complexKoszul X Y Z x := by
  simp only [complexKoszul, Pi.smul_apply', map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hZ hX),
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hX hY),
    complexMlieBracket_smul_left hf hX, complexMlieBracket_smul_right hf hX,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, g.complexify_comm x (Z x) (X x)]
  ring

theorem complexKoszul_smul_third (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.complexKoszul X Y (f • Z) x = f x * g.complexKoszul X Y Z x := by
  simp only [complexKoszul, Pi.smul_apply', map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hY hZ),
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hZ hX),
    complexMlieBracket_smul_right hf hZ, complexMlieBracket_smul_left hf hZ,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, g.complexify_comm x (Z x) (Y x)]
  ring

theorem complexKoszul_smul_second (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.complexKoszul X (f • Y) Z x =
      f x * g.complexKoszul X Y Z x +
        2 * complexMvfderiv I f x (X x) * g.complexify x (Y x) (Z x) := by
  simp only [complexKoszul, Pi.smul_apply', map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hY hZ),
    complexMvfderiv_mul hf (g.mdiffAt_complexify_apply hX hY),
    complexMlieBracket_smul_right hf hY, complexMlieBracket_smul_left hf hY,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, g.complexify_comm x (Y x) (X x)]
  ring

end KoszulAlgebra

section Existence

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private def koszulRealBilinAt (g : ComplexMetric I M)
    {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} (hY : IsMDiffAtComplexVectorField I Y x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℂ :=
  let Φ (X₀ Z₀ : Π y : M, TangentSpace I y) : ℂ :=
    g.complexKoszul (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X₀ y) Y (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Z₀ y) x
  have hc (f : M → ℝ) (hf : MDiffAt f x) : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (f y : ℂ)) x :=
    (Complex.ofRealCLM.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp x hf
  have hs (f : M → ℝ) (U : Π y : M, TangentSpace I y) :
      (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] (f • U) y) = (fun y ↦ (f y : ℂ)) • (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] U y) :=
    funext fun y ↦ by simp [Complex.real_smul, smul_tmul']
  have ha (U V : Π y : M, TangentSpace I y) :
      (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] (U + V) y) =
        (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] U y) + (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] V y) :=
    funext fun y ↦ by simp [tmul_add]
  TensorialAt.mkHom₂ Φ x
    (fun Z₀ hZ₀ ↦ ⟨fun hf hX₀ ↦ by
      dsimp only [Φ]
      rw [hs, g.complexKoszul_smul_first (hc _ hf) (.one_tmul hX₀) hY (.one_tmul hZ₀)]; rfl,
      fun hX₀ hX₀' ↦ by
      dsimp only [Φ]
      rw [ha, g.complexKoszul_add_first (.one_tmul hX₀) (.one_tmul hX₀') hY (.one_tmul hZ₀)]⟩)
    (fun X₀ hX₀ ↦ ⟨fun hf hZ₀ ↦ by
      dsimp only [Φ]
      rw [hs, g.complexKoszul_smul_third (hc _ hf) (.one_tmul hX₀) hY (.one_tmul hZ₀)]; rfl,
      fun hZ₀ hZ₀' ↦ by
      dsimp only [Φ]
      rw [ha, g.complexKoszul_add_third (.one_tmul hX₀) hY (.one_tmul hZ₀) (.one_tmul hZ₀')]⟩)

private theorem koszulRealBilinAt_apply (g : ComplexMetric I M)
    {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} (hY : IsMDiffAtComplexVectorField I Y x)
    {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    g.koszulRealBilinAt hY (U x) (V x) =
      g.complexKoszul (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] U y) Y (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] V y) x :=
  TensorialAt.mkHom₂_apply _ _ hU hV

private def koszulBilinAt (g : ComplexMetric I M) {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    {x : M} (hY : IsMDiffAtComplexVectorField I Y x) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  LinearMap.BilinMap.liftBaseChange ℂ (g.koszulRealBilinAt hY).toLinearMap₁₂

private theorem koszulBilinAt_apply (g : ComplexMetric I M)
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    g.koszulBilinAt hY (X x) (Z x) = g.complexKoszul X Y Z x := by
  have hpart (W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y) :
      W = (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart (TangentSpace I y) (W y)) +
        (fun _ : M ↦ Complex.I) •
          (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart (TangentSpace I y) (W y)) :=
    funext fun y ↦ by
      change W y = (1 : ℂ) ⊗ₜ[ℝ] _ + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] _)
      rw [smul_tmul', smul_eq_mul, mul_one]
      exact (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I y) (W y)).symm
  have hbase (U V : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
      g.koszulBilinAt hY ((1 : ℂ) ⊗ₜ[ℝ] U x) ((1 : ℂ) ⊗ₜ[ℝ] V x) =
        g.complexKoszul (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] U y) Y (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] V y) x := by
    rw [koszulBilinAt, LinearMap.BilinMap.liftBaseChange_tmul, one_mul, one_smul]
    exact g.koszulRealBilinAt_apply hY hU hV
  conv_lhs => rw [hpart X, hpart Z]
  conv_rhs => rw [hpart X, hpart Z]
  have hX1 := IsMDiffAtComplexVectorField.one_tmul hX.re
  have hX2 := IsMDiffAtComplexVectorField.one_tmul hX.im
  have hZ1 := IsMDiffAtComplexVectorField.one_tmul hZ.re
  have hZ2 := IsMDiffAtComplexVectorField.one_tmul hZ.im
  have hXI := hX2.smul (f := fun _ : M ↦ Complex.I) mdifferentiableAt_const
  have hZI := hZ2.smul (f := fun _ : M ↦ Complex.I) mdifferentiableAt_const
  rw [g.complexKoszul_add_first hX1 hXI hY (hZ1.add hZI),
    g.complexKoszul_smul_first mdifferentiableAt_const hX2 hY (hZ1.add hZI),
    g.complexKoszul_add_third hX1 hY hZ1 hZI, g.complexKoszul_add_third hX2 hY hZ1 hZI,
    g.complexKoszul_smul_third mdifferentiableAt_const hX1 hY hZ2,
    g.complexKoszul_smul_third mdifferentiableAt_const hX2 hY hZ2]
  simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hbase _ _ hX.re hZ.re, hbase _ _ hX.re hZ.im,
    hbase _ _ hX.im hZ.re, hbase _ _ hX.im hZ.im]
  ring

private def leviCivitaAt (g : ComplexMetric I M) (Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x)
    (x : M) : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I x) := by
  classical
  exact if hY : IsMDiffAtComplexVectorField I Y x then
    (2 : ℂ)⁻¹ • (g.sharp x).toLinearMap.comp (g.koszulBilinAt hY)
  else 0

private theorem two_apply_leviCivitaAt (g : ComplexMetric I M)
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    2 * g.complexify x (g.leviCivitaAt Y x (X x)) (Z x) = g.complexKoszul X Y Z x := by
  classical
  dsimp only [leviCivitaAt]
  split_ifs
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul,
    smul_eq_mul, g.apply_sharp_apply, g.koszulBilinAt_apply hX hY hZ]
  ring

/-- The Levi-Civita connection of a complex metric `g`. -/
def leviCivitaConnection (g : ComplexMetric I M) : ComplexConnection I M where
  cov := g.leviCivitaAt
  add_on {Y Y' x} hY hY' := by
    refine LinearMap.ext fun u ↦ ?_; rw [← sub_eq_zero]
    refine (g.complexify_nondegenerate x).1 _ fun w ↦ ?_
    obtain ⟨X, hX, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq u
    obtain ⟨Z, hZ, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq w
    have hs := g.two_apply_leviCivitaAt hX (hY.add hY') hZ
    have h1 := g.two_apply_leviCivitaAt hX hY hZ; have h2 := g.two_apply_leviCivitaAt hX hY' hZ
    rw [g.complexKoszul_add_second hX hY hY' hZ] at hs
    simp only [LinearMap.add_apply, map_sub, map_add, LinearMap.sub_apply]
    exact (mul_eq_zero.mp (by linear_combination hs - h1 - h2)).resolve_left two_ne_zero
  leibniz_on {f Y x} hf hY := by
    refine LinearMap.ext fun u ↦ ?_; rw [← sub_eq_zero]
    refine (g.complexify_nondegenerate x).1 _ fun w ↦ ?_
    obtain ⟨X, hX, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq u
    obtain ⟨Z, hZ, rfl⟩ := IsMDiffAtComplexVectorField.exists_eq w
    have hs := g.two_apply_leviCivitaAt hX (hY.smul hf) hZ
    have h1 := g.two_apply_leviCivitaAt hX hY hZ
    rw [g.complexKoszul_smul_second hf hX hY hZ] at hs
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
    exact (mul_eq_zero.mp (by linear_combination hs - f x * h1)).resolve_left two_ne_zero

theorem two_apply_leviCivitaConnection_eq_complexKoszul (g : ComplexMetric I M)
    {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hX : IsMDiffAtComplexVectorField I X x) (hY : IsMDiffAtComplexVectorField I Y x)
    (hZ : IsMDiffAtComplexVectorField I Z x) :
    2 * g.complexify x (g.leviCivitaConnection Y x (X x)) (Z x) = g.complexKoszul X Y Z x :=
  g.two_apply_leviCivitaAt hX hY hZ

theorem isLeviCivitaConnection_leviCivitaConnection (g : ComplexMetric I M) :
    g.IsLeviCivitaConnection g.leviCivitaConnection :=
  isLeviCivitaConnection_iff.mpr fun _ _ _ _ hX hY hZ ↦
    g.two_apply_leviCivitaConnection_eq_complexKoszul hX hY hZ

theorem leviCivitaConnection_smul (g : ComplexMetric I M) (c : ℂ) (hc : c ≠ 0)
    {Y : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M} (hY : IsMDiffAtComplexVectorField I Y x)
    (v : ℂ ⊗[ℝ] TangentSpace I x) :
    (g.smul c hc).leviCivitaConnection Y x v = g.leviCivitaConnection Y x v :=
  ((g.isLeviCivitaConnection_leviCivitaConnection.smul c hc).uniqueness
    (g.smul c hc).isLeviCivitaConnection_leviCivitaConnection hY v).symm

private def IsContMDiffOnComplexVectorField (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x)
    (s : Set M) : Prop :=
  CMDiff[s] ∞ (T% fun y ↦ TauCeti.realPart (TangentSpace I y) (Z y)) ∧
    CMDiff[s] ∞ (T% fun y ↦ TauCeti.imaginaryPart (TangentSpace I y) (Z y))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_apply (g : ComplexMetric I M) {s : Set M}
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff[s] ∞ (T% X)) (hY : CMDiff[s] ∞ (T% Y)) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g y (X y) (Y y)) s := fun x hx ↦
  (contMDiffWithinAt_totalSpace_iff.mp ((g.contMDiff.contMDiffOn.clm_bundle_apply₂ hX hY) x hx)).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_complexify_apply (g : ComplexMetric I M) {s : Set M}
    {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : IsContMDiffOnComplexVectorField Z s) (hW : IsContMDiffOnComplexVectorField W s) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ g.complexify y (Z y) (W y)) s := by
  have heq : (fun y ↦ g.complexify y (Z y) (W y)) = fun y ↦
      (g y (TauCeti.realPart _ (Z y)) (TauCeti.realPart _ (W y)) -
        g y (TauCeti.imaginaryPart _ (Z y)) (TauCeti.imaginaryPart _ (W y))) +
      Complex.I * (g y (TauCeti.realPart _ (Z y)) (TauCeti.imaginaryPart _ (W y)) +
        g y (TauCeti.imaginaryPart _ (Z y)) (TauCeti.realPart _ (W y))) :=
    funext fun y ↦ g.complexify_apply_real_imag y (Z y) (W y)
  rw [heq]
  exact ((g.contMDiffOn_apply hZ.1 hW.1).sub (g.contMDiffOn_apply hZ.2 hW.2)).add
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp_contMDiffOn
      ((g.contMDiffOn_apply hZ.1 hW.2).add (g.contMDiffOn_apply hZ.2 hW.1)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffOn_complexMvfderiv_apply {s : Set M} (hs : IsOpen s) {f : M → ℂ}
    {Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f s) (hZ : IsContMDiffOnComplexVectorField Z s) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ complexMvfderiv I f y (Z y)) s := by
  have heq : (fun y ↦ complexMvfderiv I f y (Z y)) = fun y ↦
      mvfderiv I f y (TauCeti.realPart (TangentSpace I y) (Z y)) +
        Complex.I * mvfderiv I f y (TauCeti.imaginaryPart (TangentSpace I y) (Z y)) :=
    funext fun y ↦ complexMvfderiv_apply_real_imag f y (Z y)
  rw [heq]
  exact (hf.contMDiffOn_mvfderiv_apply hs hZ.1 (by simp)).add
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp_contMDiffOn
      (hf.contMDiffOn_mvfderiv_apply hs hZ.2 (by simp)))

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_complexMlieBracket [CompleteSpace E] {s : Set M} (hs : IsOpen s)
    {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hZ : IsContMDiffOnComplexVectorField Z s) (hW : IsContMDiffOnComplexVectorField W s) :
    IsContMDiffOnComplexVectorField (TauCeti.complexMlieBracket I Z W) s := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr {U V : Π x : M, TangentSpace I x} (hU : CMDiff[s] ∞ (T% U))
      (hV : CMDiff[s] ∞ (T% V)) : CMDiff[s] ∞ (T% (mlieBracket I U V)) :=
    (ContMDiffOn.mlieBracketWithin_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
      hU hV hs.uniqueMDiffOn (by simp)).congr fun y hy ↦ by rw [mlieBracketWithin_of_isOpen hs hy]
  exact ⟨by simpa only [Pi.sub_apply, TauCeti.realPart_complexMlieBracket] using
      (hbr hZ.1 hW.1).sub_section (hbr hZ.2 hW.2),
    by simpa only [Pi.add_apply, TauCeti.imaginaryPart_complexMlieBracket] using
      (hbr hZ.1 hW.2).add_section (hbr hZ.2 hW.1)⟩

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_complexKoszul [CompleteSpace E] (g : ComplexMetric I M)
    {s : Set M} (hs : IsOpen s) {X Y Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x}
    (hX : IsContMDiffOnComplexVectorField X s) (hY : IsContMDiffOnComplexVectorField Y s)
    (hZ : IsContMDiffOnComplexVectorField Z s) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g.complexKoszul X Y Z) s := by
  have hd {A B C} (hA : IsContMDiffOnComplexVectorField A s)
      (hB : IsContMDiffOnComplexVectorField B s) (hC : IsContMDiffOnComplexVectorField C s) :=
    contMDiffOn_complexMvfderiv_apply hs (g.contMDiffOn_complexify_apply hA hB) hC
  have hb {A B C} (hA : IsContMDiffOnComplexVectorField A s)
      (hB : IsContMDiffOnComplexVectorField B s) (hC : IsContMDiffOnComplexVectorField C s) :=
    g.contMDiffOn_complexify_apply (contMDiffOn_complexMlieBracket hs hA hB) hC
  exact (((((hd hY hZ hX).add (hd hZ hX hY)).sub (hd hX hY hZ)).add (hb hX hY hZ)).sub
    (hb hY hZ hX)).add (hb hZ hX hY)

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffAt_complexMul {f₁ f₂ : M → ℂ} {x : M}
    (hf₁ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f₂ x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ f₁ y * f₂ y) x :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hf₁).clm_apply hf₂

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiffAt_matrix_det {n : ℕ} {A : M → Matrix (Fin n) (Fin n) ℂ} {x : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ A y i j) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (A y).det) x := by
  have hprod (σ : Equiv.Perm (Fin n)) (t : Finset (Fin n)) :
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ ∏ i ∈ t, A y (σ i) i) x := by
    induction t using Finset.induction_on with
    | empty => simpa using contMDiffAt_const
    | @insert i t hi ih =>
        simp_rw [Finset.prod_insert hi]; exact contMDiffAt_complexMul (hA (σ i) i) ih
  have hsum (u : Finset (Equiv.Perm (Fin n))) :
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞
        (fun y ↦ ∑ σ ∈ u, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A y (σ i) i) x := by
    induction u using Finset.induction_on with
    | empty => simpa using contMDiffAt_const
    | @insert σ u hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        exact (contMDiffAt_complexMul contMDiffAt_const (hprod σ Finset.univ)).add ih
  simpa [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] using hsum Finset.univ

instance instContMDiffComplexConnection_leviCivitaConnection (g : ComplexMetric I M) :
    ContMDiffComplexConnection I M g.leviCivitaConnection where
  contMDiff_apply {Y X} hY hX := by
    let n := Module.finrank ℝ E; let b := Module.finBasis ℝ E
    have hx_pt : ∀ x₀ : M,
        ContMDiffAt I I.tangent ∞ (T% fun y ↦
          TauCeti.realPart _ (g.leviCivitaConnection Y y (X y))) x₀ ∧
        ContMDiffAt I I.tangent ∞ (T% fun y ↦
          TauCeti.imaginaryPart _ (g.leviCivitaConnection Y y (X y))) x₀ := by
      intro x₀; let e := trivializationAt E (TangentSpace I) x₀
      have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      let s := e.baseSet; let F : Fin n → Π y : M, TangentSpace I y := fun i y ↦ e.localFrame b i y
      have hF (i : Fin n) : CMDiff[s] ∞ (T% (F i)) := e.contMDiffOn_localFrame_baseSet ∞ b i
      have hFC (i : Fin n) : IsContMDiffOnComplexVectorField (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] F i y) s :=
        ⟨by simpa using hF i, by simpa using ContMDiffComplexVectorField.zero.re.contMDiffOn⟩
      have hFd {y : M} (hy : y ∈ s) (i : Fin n) : MDiffAt (T% (F i)) y :=
        ((hF i).mdifferentiableOn (by simp)).mdifferentiableAt (e.open_baseSet.mem_nhds hy)
      let G (y : M) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ g y (F i y) (F j y)
      let rhs (y : M) (i : Fin n) : ℂ :=
        (2 : ℂ)⁻¹ * g.complexKoszul X Y (fun z ↦ (1 : ℂ) ⊗ₜ[ℝ] F i z) y
      have hG_cm (i j : Fin n) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ G y i j) x₀ :=
        (g.contMDiffOn_apply (hF i) (hF j)).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
      have hrhs_cm (i : Fin n) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ rhs y i) x₀ :=
        contMDiffAt_complexMul contMDiffAt_const ((g.contMDiffOn_complexKoszul e.open_baseSet
          ⟨hX.re.contMDiffOn, hX.im.contMDiffOn⟩ ⟨hY.re.contMDiffOn, hY.im.contMDiffOn⟩
          (hFC i)).contMDiffAt (e.open_baseSet.mem_nhds hx₀))
      have hbasis_span {y : M} (hy : y ∈ s) (u : ℂ ⊗[ℝ] TangentSpace I y) :
          ∃ c : Fin n → ℂ, u = ∑ j, c j ⊗ₜ[ℝ] F j y := by
        let byy := e.basisAt b hy
        refine ⟨fun j ↦ (byy.repr (TauCeti.realPart _ u) j : ℂ) +
            Complex.I * (byy.repr (TauCeti.imaginaryPart _ u) j : ℂ), ?_⟩
        have hFby (j : Fin n) : byy j = F j y := (e.localFrame_apply_of_mem_baseSet b hy).symm
        conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I y) u,
          ← byy.sum_repr (TauCeti.realPart _ u), ← byy.sum_repr (TauCeti.imaginaryPart _ u)]
        simp_rw [tmul_sum, hFby, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [Complex.real_smul, smul_tmul', mul_comm Complex.I, add_tmul]
      have hG_det {y : M} (hy : y ∈ s) : (G y).det ≠ 0 := by
        intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        let z := ∑ j, v j ⊗ₜ[ℝ] F j y
        have hz0 : z = 0 := (g.complexify_nondegenerate y).2 z fun u ↦ by
          obtain ⟨c, rfl⟩ := hbasis_span hy u
          have hi (i : Fin n) : g.complexify y (1 ⊗ₜ[ℝ] F i y) z = 0 := by
            simpa [z, Matrix.mulVec, dotProduct, G, mul_comm] using congrFun hv0 i
          simp only [map_sum, LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [← mul_one (c i), ← smul_eq_mul, ← smul_tmul', map_smul, LinearMap.smul_apply,
            hi i, smul_zero]
        let byy := e.basisAt b hy
        have hFby (j : Fin n) : F j y = byy j := e.localFrame_apply_of_mem_baseSet b hy
        exact hv_ne (funext fun j ↦ Complex.ext
          (Fintype.linearIndependent_iff.mp byy.linearIndependent _ (by
            simpa [z, hFby] using congrArg (TauCeti.realPart (TangentSpace I y)) hz0) j)
          (Fintype.linearIndependent_iff.mp byy.linearIndependent _ (by
            simpa [z, hFby] using congrArg (TauCeti.imaginaryPart (TangentSpace I y)) hz0) j))
      let w (y : M) : Fin n → ℂ := (G y).det⁻¹ • (G y).cramer (rhs y)
      have hw_cm (j : Fin n) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ w y j) x₀ :=
        have hup : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ ((G y).updateCol j (rhs y)).det) x₀ :=
          contMDiffAt_matrix_det fun i k ↦ by
            simp_rw [Matrix.updateCol_apply]
            split_ifs with hk
            · exact hrhs_cm i
            · exact hG_cm i k
        have hinv := (contDiffAt_id.inv (hG_det hx₀)).contMDiffAt.comp x₀
          (contMDiffAt_matrix_det hG_cm)
        by simpa [w, Matrix.cramer_apply, smul_eq_mul] using contMDiffAt_complexMul hinv hup
      have hU_eq {y : M} (hy : y ∈ s) :
          g.leviCivitaConnection Y y (X y) = ∑ j, w y j ⊗ₜ[ℝ] F j y := by
        obtain ⟨c, hc⟩ := hbasis_span hy (g.leviCivitaConnection Y y (X y))
        have hGc : Matrix.mulVec (G y) c = rhs y := funext fun i ↦ by
          have h2 := g.two_apply_leviCivitaConnection_eq_complexKoszul
            (hX.isMDiffAt y) (hY.isMDiffAt y) (.one_tmul (hFd hy i))
          have hpair : g.complexify y (g.leviCivitaConnection Y y (X y)) (1 ⊗ₜ[ℝ] F i y) =
              rhs y i := by dsimp only [rhs]; linear_combination h2 / 2
          rw [hc] at hpair; simpa [Matrix.mulVec, dotProduct, G, g.apply_comm, mul_comm] using hpair
        have hGw : Matrix.mulVec (G y) (w y) = rhs y := by
          dsimp only [w]
          rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ (hG_det hy),
            one_smul]
        have hcw : c = w y := by
          rw [← sub_eq_zero]; by_contra hne
          exact hG_det hy (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c - w y, hne, by
            rw [Matrix.mulVec_sub, hGc, hGw, sub_self]⟩)
        rw [hc, hcw]
      have hsum_cm (a : Fin n → M → ℝ) (ha : ∀ j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (a j) x₀) :
          ContMDiffAt I I.tangent ∞ (T% fun y ↦ ∑ j, a j y • F j y) x₀ := by
        have hind (t : Finset (Fin n)) :
            ContMDiffAt I I.tangent ∞ (T% fun y ↦ ∑ j ∈ t, a j y • F j y) x₀ := by
          induction t using Finset.induction_on with
          | empty => simpa using (contMDiff_tangentBundle_mk_zero contMDiff_id x₀)
          | @insert j t hjt ih =>
              simp only [Finset.sum_insert hjt]
              exact ((ha j).smul_section ((hF j).contMDiffAt
                (e.open_baseSet.mem_nhds hx₀))).add_section ih
        exact hind Finset.univ
      refine ⟨(hsum_cm (fun j y ↦ (w y j).re) fun j ↦
          (Complex.reCLM.contMDiff.contMDiffAt.comp x₀ (hw_cm j))).congr_of_eventuallyEq
          (eventually_of_mem (e.open_baseSet.mem_nhds hx₀) fun y hy ↦
            congrArg (TotalSpace.mk' E y) (by simp [hU_eq hy])),
        (hsum_cm (fun j y ↦ (w y j).im) fun j ↦
          (Complex.imCLM.contMDiff.contMDiffAt.comp x₀ (hw_cm j))).congr_of_eventuallyEq
          (eventually_of_mem (e.open_baseSet.mem_nhds hx₀) fun y hy ↦
            congrArg (TotalSpace.mk' E y) (by simp [hU_eq hy]))⟩
    exact ⟨fun x₀ ↦ (hx_pt x₀).1, fun x₀ ↦ (hx_pt x₀).2⟩

theorem leviCivitaConnection_ofNondegenerateMetric_one_tmul
    (g₀ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y₀ : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y₀) x) (v : TangentSpace I x) :
    (ofNondegenerateMetric g₀).leviCivitaConnection (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y₀ y) x
        ((1 : ℂ) ⊗ₜ[ℝ] v) = (1 : ℂ) ⊗ₜ[ℝ] (g₀.leviCivitaConnection Y₀ x v) := by
  let g := ofNondegenerateMetric g₀; rw [← sub_eq_zero]
  refine (g.complexify_nondegenerate x).1 _ fun w ↦ ?_
  suffices h : ∀ z : TangentSpace I x,
      g.complexify x (g.leviCivitaConnection (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y₀ y) x ((1 : ℂ) ⊗ₜ[ℝ] v) -
        (1 : ℂ) ⊗ₜ[ℝ] (g₀.leviCivitaConnection Y₀ x v)) ((1 : ℂ) ⊗ₜ[ℝ] z) = 0 by
    have hi (u : TangentSpace I x) : Complex.I ⊗ₜ[ℝ] u = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] u) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I x) w, hi,
      map_add, map_smul, smul_eq_mul, h, h, mul_zero, add_zero]
  intro z; let X₀ := extend E v; let Z₀ := extend E z
  have hX₀ : MDiffAt (T% X₀) x := mdifferentiableAt_extend I E v
  have hZ₀ : MDiffAt (T% Z₀) x := mdifferentiableAt_extend I E z
  have hc := g.two_apply_leviCivitaConnection_eq_complexKoszul
    (.one_tmul hX₀) (.one_tmul hY) (.one_tmul hZ₀)
  have hr := g₀.two_apply_leviCivitaConnection_eq_koszul hX₀ hY hZ₀
  have hder (U V W : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) :
      complexMvfderiv I (fun y ↦ (g₀ y (U y) (V y) : ℂ)) x ((1 : ℂ) ⊗ₜ[ℝ] W x) =
        ((mvfderiv I (fun y ↦ g₀ y (U y) (V y)) x (W x) : ℝ) : ℂ) := by
    rw [complexMvfderiv_one_tmul]
    exact Complex.ofRealCLM.mvfderiv_comp_apply (g₀.mdifferentiableAt_apply hU hV) (W x)
  have hkos : g.complexKoszul (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X₀ y) (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y₀ y)
      (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Z₀ y) x = (g₀.koszul X₀ Y₀ Z₀ x : ℂ) := by
    simp only [complexKoszul, g₀.koszul_apply, complexify_tmul, one_mul, g,
      ofNondegenerateMetric_apply, hder _ _ _ hY hZ₀, hder _ _ _ hZ₀ hX₀, hder _ _ _ hX₀ hY,
      TauCeti.complexMlieBracket_one_tmul, mlieBracket_swap_apply (V := Z₀) (W := X₀),
      map_neg, _root_.neg_apply, Complex.ofReal_add, Complex.ofReal_sub]; ring
  simp only [map_sub, LinearMap.sub_apply, complexify_tmul, one_mul, g, ofNondegenerateMetric_apply]
  have hhr : (2 : ℂ) * (g₀ x (g₀.leviCivitaConnection Y₀ x v) z : ℂ) =
      (g₀.koszul X₀ Y₀ Z₀ x : ℂ) := by
    simpa [X₀, Z₀] using congrArg Complex.ofRealCLM hr
  have hhc : (2 : ℂ) * ((ofNondegenerateMetric g₀).complexify x
      ((ofNondegenerateMetric g₀).leviCivitaConnection (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y₀ y) x
        ((1 : ℂ) ⊗ₜ[ℝ] v)) ((1 : ℂ) ⊗ₜ[ℝ] z)) = (g₀.koszul X₀ Y₀ Z₀ x : ℂ) := by
    simpa [X₀, Z₀, hkos, g] using hc
  have h2 : (2 : ℂ) * ((ofNondegenerateMetric g₀).complexify x
      ((ofNondegenerateMetric g₀).leviCivitaConnection (fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y₀ y) x
        ((1 : ℂ) ⊗ₜ[ℝ] v)) ((1 : ℂ) ⊗ₜ[ℝ] z) -
      (g₀ x (g₀.leviCivitaConnection Y₀ x v) z : ℂ)) = 0 := by linear_combination hhc - hhr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem const_leviCivitaConnection_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℂ) (hsymm : ∀ u v, B u v = B v u)
    (hnd : (LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂).Nondegenerate)
    (w : ℂ ⊗[ℝ] V) (x : V) (v : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) x) :
    (const B hsymm hnd).leviCivitaConnection
      (fun y : V ↦ (w : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) y)) x v = 0 := by
  let g := const B hsymm hnd
  let C (a : ℂ ⊗[ℝ] V) : Π y : V, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, V) y := fun _ ↦ a
  have hC (a : ℂ ⊗[ℝ] V) : ContMDiffComplexVectorField 𝓘(ℝ, V) (C a) :=
    ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.realPart V a)),
     (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
        (contDiff_const (c := TauCeti.imaginaryPart V a))⟩
  have hbr (a b : ℂ ⊗[ℝ] V) (y : V) :
      TauCeti.complexMlieBracket 𝓘(ℝ, V) (C a) (C b) y = 0 := by
    apply TauCeti.complexification_ext
    · rw [TauCeti.realPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.realPart V b) y -
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), sub_self]
    · rw [TauCeti.imaginaryPart_complexMlieBracket, map_zero]
      change mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.realPart V a)
          (fun _ ↦ TauCeti.imaginaryPart V b) y +
        mlieBracket 𝓘(ℝ, V) (fun _ ↦ TauCeti.imaginaryPart V a)
          (fun _ ↦ TauCeti.realPart V b) y = 0
      rw [mlieBracket_const_model_space (𝕜 := ℝ) (F := V),
        mlieBracket_const_model_space (𝕜 := ℝ) (F := V), add_zero]
  have hder (a b c : ℂ ⊗[ℝ] V) :
      complexMvfderiv 𝓘(ℝ, V) (fun y ↦ g.complexify y (C a y) (C b y)) x (C c x) = 0 := by
    have hconst : (fun y : V ↦ g.complexify y (C a y) (C b y)) =
        fun _ ↦ LinearMap.BilinMap.liftBaseChange ℂ B.toLinearMap₁₂ a b := by
      funext y
      rw [ComplexMetric.complexify_def]
      let g_y : (TangentSpace 𝓘(ℝ, V) y) →ₗ[ℝ] (TangentSpace 𝓘(ℝ, V) y) →ₗ[ℝ] ℂ :=
        (g y).toLinearMap₁₂
      have hgy : g_y = B.toLinearMap₁₂ := by
        ext u v
        change g y u v = B u v
        exact ComplexMetric.const_apply B hsymm hnd y u v
      change LinearMap.BilinMap.liftBaseChange ℂ g_y a b = _
      rw [hgy]
      rfl
    rw [hconst, complexMvfderiv_const, LinearMap.zero_apply]
  refine (g.complexify_nondegenerate x).1 _ fun z ↦ ?_
  let vV : ℂ ⊗[ℝ] V := v
  let zV : ℂ ⊗[ℝ] V := z
  have h2 := g.two_apply_leviCivitaConnection_eq_complexKoszul
    ((hC vV).isMDiffAt x) ((hC w).isMDiffAt x) ((hC zV).isMDiffAt x)
  have hkos : g.complexKoszul (C vV) (C w) (C zV) x = 0 := by
    rw [complexKoszul_def, hder w zV vV, hder zV vV w, hder vV w zV,
      hbr vV w, hbr w zV, hbr zV vV]
    simp only [map_zero, LinearMap.zero_apply, add_zero, sub_zero]
  rw [hkos] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end Existence

end ComplexMetric

end ComplexConnection

end Manifold
