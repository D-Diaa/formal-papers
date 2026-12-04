/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FrobeniusSystem.ParametricODE
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Frobenius Integrability and Global Analytic Extension

This module establishes the local and global real-analytic integrability theory for overdetermined
first-order PDE systems $\partial_{s_i} X(s) = V_i(s, X(s))$ ($1 \le i \le n$) on open subsets of
$\mathbb{R}^n \times E$ with values in a finite-dimensional real normed vector space $E$. All
results are proved constructively under standard Lean axioms.

## Main declarations

* `PDE.frobeniusDerivCLM`, `PDE.IsFrobeniusSystemSolOn`, and
  `PDE.IsFrobeniusSystemRaySolOn`: classical, real-analytic, and ray-differentiable
  solutions of overdetermined first-order systems on open sets and arbitrary subsets.
* `PDE.frobeniusCommutator`, `PDE.IsFrobeniusCompatibleAt`, and
  `PDE.IsFrobeniusCompatibleOn`: the Frobenius commutator integrability condition
  $\partial_{s_j} V_i + (D_x V_i)(V_j) = \partial_{s_i} V_j + (D_x V_j)(V_i)$ together with its
  bilinear operator-valued characterization.
* `PDE.eqOn_frobenius_raySolOn_of_starConvex` and
  `PDE.eqOn_frobenius_of_connected`: ray uniqueness on star-shaped domains and
  connected-domain uniqueness.
* `PDE.exists_analyticAt_frobenius_flow` and
  `PDE.frobenius_local_integrability_iff`: jointly real-analytic local solution flows and
  exact local equivalence between Frobenius compatibility and local real-analytic solvability.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Interval

namespace PDE

/-! ### 1. Overdetermined Systems, Solutions, and Frobenius Compatibility -/

section Definitions

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear map `h ↦ ∑ i, h i • V i (s, x)` assembling the partial-derivative
right-hand sides of an overdetermined first-order system `∂_{s_i} X = V_i(s, X)`. -/
noncomputable def frobeniusDerivCLM
    (V : Fin n → (Fin n → ℝ) × E → E) (s : Fin n → ℝ) (x : E) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (V i (s, x))

@[simp, grind =]
theorem frobeniusDerivCLM_apply (V : Fin n → (Fin n → ℝ) × E → E)
    (s : Fin n → ℝ) (x : E) (h : Fin n → ℝ) :
    frobeniusDerivCLM V s x h = ∑ i : Fin n, h i • V i (s, x) := by
  simp [frobeniusDerivCLM]

theorem frobeniusDerivCLM_single (V : Fin n → (Fin n → ℝ) × E → E)
    (s : Fin n → ℝ) (x : E) (j : Fin n) :
    frobeniusDerivCLM V s x (Pi.single j 1) = V j (s, x) := by
  simp [frobeniusDerivCLM_apply, Pi.single_apply]

theorem frobeniusDerivCLM_eq_iff {V : Fin n → (Fin n → ℝ) × E → E} {s : Fin n → ℝ} {x : E}
    {L : (Fin n → ℝ) →L[ℝ] E} :
    L = frobeniusDerivCLM V s x ↔ ∀ i : Fin n, L (Pi.single i 1) = V i (s, x) := by
  refine ⟨fun hL i ↦ hL ▸ frobeniusDerivCLM_single V s x i, fun hL ↦ ?_⟩
  ext h
  have hsum : h = ∑ i : Fin n, h i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hsum]
  simp [map_sum, map_smul, hL]

theorem frobeniusDerivCLM_analyticAt {V : Fin n → (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E}
    (hV : ∀ i : Fin n, AnalyticAt ℝ (V i) p) :
    AnalyticAt ℝ (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2) p := by
  change AnalyticAt ℝ
    (fun q : (Fin n → ℝ) × E ↦ ∑ i : Fin n,
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (V i q)) p
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
    (ContinuousLinearMap.proj i)).analyticAt _).comp (hV i)

/-- Classical solution of the overdetermined first-order PDE system `∂_{s_i} X = V_i(s, X)` on
`U ⊆ (Fin n → ℝ)` taking values in `Ω`. -/
def IsFrobeniusSystemSolOn (Ω : Set ((Fin n → ℝ) × E))
    (V : Fin n → (Fin n → ℝ) × E → E) (X : (Fin n → ℝ) → E) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ s ∈ U, (s, X s) ∈ Ω ∧ HasFDerivAt X (frobeniusDerivCLM V s (X s)) s

theorem isFrobeniusSystemSolOn_def {Ω : Set ((Fin n → ℝ) × E)}
    {V : Fin n → (Fin n → ℝ) × E → E} {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} :
    IsFrobeniusSystemSolOn Ω V X U ↔
      ∀ s ∈ U, (s, X s) ∈ Ω ∧ HasFDerivAt X (frobeniusDerivCLM V s (X s)) s := Iff.rfl

theorem isFrobeniusSystemSolOn_iff_differentiableAt_single {Ω : Set ((Fin n → ℝ) × E)}
    {V : Fin n → (Fin n → ℝ) × E → E} {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} :
    IsFrobeniusSystemSolOn Ω V X U ↔
      ∀ s ∈ U, (s, X s) ∈ Ω ∧ DifferentiableAt ℝ X s ∧
        ∀ i : Fin n, fderiv ℝ X s (Pi.single i 1) = V i (s, X s) := by
  refine ⟨fun h s hs ↦ ⟨(h s hs).1, (h s hs).2.differentiableAt, fun i ↦ ?_⟩,
    fun h s hs ↦ ⟨(h s hs).1, ?_⟩⟩
  · rw [(h s hs).2.fderiv, frobeniusDerivCLM_single]
  · rw [← frobeniusDerivCLM_eq_iff.mpr (h s hs).2.2]; exact (h s hs).2.1.hasFDerivAt

theorem isFrobeniusSystemSolOn_iff_differentiableAt_sum {Ω : Set ((Fin n → ℝ) × E)}
    {V : Fin n → (Fin n → ℝ) × E → E} {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} :
    IsFrobeniusSystemSolOn Ω V X U ↔
      ∀ s ∈ U, (s, X s) ∈ Ω ∧ DifferentiableAt ℝ X s ∧
        ∀ h : Fin n → ℝ, fderiv ℝ X s h = ∑ i : Fin n, h i • V i (s, X s) := by
  refine ⟨fun h s hs ↦ ⟨(h s hs).1, (h s hs).2.differentiableAt, fun v ↦ ?_⟩,
    fun h s hs ↦ ⟨(h s hs).1, ?_⟩⟩
  · rw [(h s hs).2.fderiv, frobeniusDerivCLM_apply]
  · have hL : fderiv ℝ X s = frobeniusDerivCLM V s (X s) := by
      ext v; rw [(h s hs).2.2 v, frobeniusDerivCLM_apply]
    rw [← hL]; exact (h s hs).2.1.hasFDerivAt

namespace IsFrobeniusSystemSolOn

theorem mono {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U₁ U₂ : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U₂) (hU : U₁ ⊆ U₂) :
    IsFrobeniusSystemSolOn Ω V X U₁ := fun s hs ↦ hX s (hU hs)

theorem mem_domain {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) {s : Fin n → ℝ} (hs : s ∈ U) : (s, X s) ∈ Ω :=
  (hX s hs).1

theorem hasFDerivAt {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) {s : Fin n → ℝ} (hs : s ∈ U) :
    HasFDerivAt X (frobeniusDerivCLM V s (X s)) s := (hX s hs).2

theorem differentiableAt {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) {s : Fin n → ℝ} (hs : s ∈ U) :
    DifferentiableAt ℝ X s := (hX.hasFDerivAt hs).differentiableAt

theorem continuousOn {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) : ContinuousOn X U :=
  fun _ hs ↦ (hX.differentiableAt hs).continuousAt.continuousWithinAt

theorem fderiv_single {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) {s : Fin n → ℝ} (hs : s ∈ U) (i : Fin n) :
    fderiv ℝ X s (Pi.single i 1) = V i (s, X s) := by
  rw [(hX.hasFDerivAt hs).fderiv, frobeniusDerivCLM_single]

theorem congr {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X Y : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hX : IsFrobeniusSystemSolOn Ω V X U) (hXY : Set.EqOn Y X U) :
    IsFrobeniusSystemSolOn Ω V Y U := fun s hs ↦ by
  have hev : Y =ᶠ[𝓝 s] X := Filter.eventuallyEq_of_mem (hU.mem_nhds hs) hXY
  rw [hXY hs]
  exact ⟨hX.mem_domain hs, (hX.hasFDerivAt hs).congr_of_eventuallyEq hev⟩

end IsFrobeniusSystemSolOn

/-- Ray-differentiable solution of `∂_{s_i} X = V_i(s, X)` on an arbitrary subset
`S ⊆ (Fin n → ℝ)`. -/
def IsFrobeniusSystemRaySolOn (Ω : Set ((Fin n → ℝ) × E))
    (V : Fin n → (Fin n → ℝ) × E → E) (X : (Fin n → ℝ) → E) (S : Set (Fin n → ℝ)) : Prop :=
  ContinuousOn X S ∧ (∀ s ∈ S, (s, X s) ∈ Ω) ∧
  (∀ ⦃a b : Fin n → ℝ⦄, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ S) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ : ℝ ↦ X ((1 - τ) • a + τ • b))
        (∑ i : Fin n, (b i - a i) • V i ((1 - t) • a + t • b, X ((1 - t) • a + t • b)))
        (Set.Icc (0 : ℝ) 1) t)

theorem isFrobeniusSystemRaySolOn_def {Ω : Set ((Fin n → ℝ) × E)}
    {V : Fin n → (Fin n → ℝ) × E → E} {X : (Fin n → ℝ) → E} {S : Set (Fin n → ℝ)} :
    IsFrobeniusSystemRaySolOn Ω V X S ↔
      ContinuousOn X S ∧ (∀ s ∈ S, (s, X s) ∈ Ω) ∧
      (∀ ⦃a b : Fin n → ℝ⦄, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ S) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun τ : ℝ ↦ X ((1 - τ) • a + τ • b))
            (∑ i : Fin n, (b i - a i) • V i ((1 - t) • a + t • b, X ((1 - t) • a + t • b)))
            (Set.Icc (0 : ℝ) 1) t) := Iff.rfl

namespace IsFrobeniusSystemRaySolOn

theorem mono {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {S₁ S₂ : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemRaySolOn Ω V X S₂) (hS : S₁ ⊆ S₂) :
    IsFrobeniusSystemRaySolOn Ω V X S₁ :=
  ⟨hX.1.mono hS, fun s hs ↦ hX.2.1 s (hS hs), fun _ _ hseg ↦ hX.2.2 fun t ht ↦ hS (hseg t ht)⟩

theorem continuousOn {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {S : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemRaySolOn Ω V X S) : ContinuousOn X S := hX.1

theorem mem_domain {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {S : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemRaySolOn Ω V X S) {s : Fin n → ℝ} (hs : s ∈ S) : (s, X s) ∈ Ω :=
  hX.2.1 s hs

theorem hasDerivWithinAt {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {S : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemRaySolOn Ω V X S) {a b : Fin n → ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ : ℝ ↦ X ((1 - τ) • a + τ • b))
      (∑ i : Fin n, (b i - a i) • V i ((1 - t) • a + t • b, X ((1 - t) • a + t • b)))
      (Set.Icc (0 : ℝ) 1) t := hX.2.2 hseg t ht

end IsFrobeniusSystemRaySolOn

theorem isFrobeniusSystemRaySolOn_of_hasFDerivWithinAt
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {S : Set (Fin n → ℝ)}
    (hmem : ∀ s ∈ S, (s, X s) ∈ Ω)
    (hfd : ∀ s ∈ S, HasFDerivWithinAt X (frobeniusDerivCLM V s (X s)) S s) :
    IsFrobeniusSystemRaySolOn Ω V X S := by
  refine ⟨fun s hs ↦ (hfd s hs).continuousWithinAt, hmem, fun a b hseg t ht ↦ ?_⟩
  let γ : ℝ → (Fin n → ℝ) := fun τ ↦ (1 - τ) • a + τ • b
  have hγ_deriv : HasDerivAt γ (b - a) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • a) ((-1 : ℝ) • a) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • b) ((1 : ℝ) • b) t :=
      (hasDerivAt_id t).smul_const b
    simpa [γ, sub_eq_add_neg, add_comm] using h1.fun_add h2
  have hcomp := (hfd (γ t) (hseg t ht)).comp_hasDerivWithinAt t hγ_deriv.hasDerivWithinAt hseg
  simpa only [Function.comp_def, frobeniusDerivCLM_apply, Pi.sub_apply] using hcomp

theorem IsFrobeniusSystemSolOn.raySolOn_of_subset
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {X : (Fin n → ℝ) → E} {U S : Set (Fin n → ℝ)}
    (hX : IsFrobeniusSystemSolOn Ω V X U) (hSU : S ⊆ U) :
    IsFrobeniusSystemRaySolOn Ω V X S :=
  isFrobeniusSystemRaySolOn_of_hasFDerivWithinAt
    (fun _ hs ↦ hX.mem_domain (hSU hs))
    (fun _ hs ↦ (hX.hasFDerivAt (hSU hs)).hasFDerivWithinAt)

/-- The `(i, j)` Frobenius commutator discrepancy
`(∂_{s_j} V_i + (D_x V_i)(V_j)) - (∂_{s_i} V_j + (D_x V_j)(V_i))` at `(s, x)`. -/
noncomputable def frobeniusCommutator (V : Fin n → (Fin n → ℝ) × E → E)
    (i j : Fin n) (p : (Fin n → ℝ) × E) : E :=
  (fderiv ℝ (fun s ↦ V i (s, p.2)) p.1 (Pi.single j 1) +
    fderiv ℝ (fun x ↦ V i (p.1, x)) p.2 (V j p)) -
  (fderiv ℝ (fun s ↦ V j (s, p.2)) p.1 (Pi.single i 1) +
    fderiv ℝ (fun x ↦ V j (p.1, x)) p.2 (V i p))

theorem frobeniusCommutator_def (V : Fin n → (Fin n → ℝ) × E → E)
    (i j : Fin n) (p : (Fin n → ℝ) × E) :
    frobeniusCommutator V i j p =
      (fderiv ℝ (fun s ↦ V i (s, p.2)) p.1 (Pi.single j 1) +
        fderiv ℝ (fun x ↦ V i (p.1, x)) p.2 (V j p)) -
      (fderiv ℝ (fun s ↦ V j (s, p.2)) p.1 (Pi.single i 1) +
        fderiv ℝ (fun x ↦ V j (p.1, x)) p.2 (V i p)) := rfl

/-- Frobenius commutator compatibility at `p = (s, x)`: for all `i, j`,
`∂_{s_j} V_i(s, x) + (D_x V_i(s, x))(V_j(s, x)) = ∂_{s_i} V_j(s, x) + (D_x V_j(s, x))(V_i(s, x))`.
-/
def IsFrobeniusCompatibleAt (V : Fin n → (Fin n → ℝ) × E → E) (p : (Fin n → ℝ) × E) : Prop :=
  ∀ i j : Fin n,
    fderiv ℝ (fun s ↦ V i (s, p.2)) p.1 (Pi.single j 1) +
      fderiv ℝ (fun x ↦ V i (p.1, x)) p.2 (V j p) =
    fderiv ℝ (fun s ↦ V j (s, p.2)) p.1 (Pi.single i 1) +
      fderiv ℝ (fun x ↦ V j (p.1, x)) p.2 (V i p)

theorem isFrobeniusCompatibleAt_def {V : Fin n → (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E} :
    IsFrobeniusCompatibleAt V p ↔
      ∀ i j : Fin n,
        fderiv ℝ (fun s ↦ V i (s, p.2)) p.1 (Pi.single j 1) +
          fderiv ℝ (fun x ↦ V i (p.1, x)) p.2 (V j p) =
        fderiv ℝ (fun s ↦ V j (s, p.2)) p.1 (Pi.single i 1) +
          fderiv ℝ (fun x ↦ V j (p.1, x)) p.2 (V i p) := Iff.rfl

theorem isFrobeniusCompatibleAt_iff_commutator_eq_zero
    {V : Fin n → (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E} :
    IsFrobeniusCompatibleAt V p ↔ ∀ i j : Fin n, frobeniusCommutator V i j p = 0 := by
  simp [IsFrobeniusCompatibleAt, frobeniusCommutator, sub_eq_zero]

private lemma fderiv_apply_prod_eq {W : (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E}
    (hW : DifferentiableAt ℝ W p) (h : Fin n → ℝ) (y : E) :
    fderiv ℝ W p (h, y) =
      fderiv ℝ (fun s ↦ W (s, p.2)) p.1 h + fderiv ℝ (fun x ↦ W (p.1, x)) p.2 y := by
  have h1 : HasFDerivAt (fun s ↦ W (s, p.2))
      (fderiv ℝ W p ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) E) p.1 :=
    hW.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  have h2 : HasFDerivAt (fun x ↦ W (p.1, x))
      (fderiv ℝ W p ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) E) p.2 :=
    hW.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [h1.fderiv, h2.fderiv]
  change fderiv ℝ W p (h, y) = fderiv ℝ W p (h, 0) + fderiv ℝ W p (0, y)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem isFrobeniusCompatibleAt_iff_fderiv_eq
    {V : Fin n → (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E}
    (hV : ∀ i : Fin n, DifferentiableAt ℝ (V i) p) :
    IsFrobeniusCompatibleAt V p ↔
      ∀ i j : Fin n,
        fderiv ℝ (V i) p (Pi.single j 1, V j p) = fderiv ℝ (V j) p (Pi.single i 1, V i p) := by
  refine forall₂_congr fun i j ↦ ?_
  rw [fderiv_apply_prod_eq (hV i), fderiv_apply_prod_eq (hV j)]

theorem isFrobeniusCompatibleAt_iff_frobeniusDerivCLM
    {V : Fin n → (Fin n → ℝ) × E → E} {p : (Fin n → ℝ) × E}
    (hV : ∀ i : Fin n, DifferentiableAt ℝ (V i) p) :
    IsFrobeniusCompatibleAt V p ↔
      ∀ h k : Fin n → ℝ,
        fderiv ℝ (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2) p
          (h, frobeniusDerivCLM V p.1 p.2 h) k =
        fderiv ℝ (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2) p
          (k, frobeniusDerivCLM V p.1 p.2 k) h := by
  have hderiv_eval : ∀ (u : (Fin n → ℝ) × E) (k : Fin n → ℝ),
      fderiv ℝ (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2) p u k =
        ∑ i : Fin n, k i • fderiv ℝ (V i) p u := by
    intro u k
    have hfd_fun : HasFDerivAt
        (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2)
        (∑ i : Fin n,
          (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E (ContinuousLinearMap.proj i)).comp
            (fderiv ℝ (V i) p)) p := by
      have hterm : ∀ i : Fin n, HasFDerivAt
          (fun q : (Fin n → ℝ) × E ↦ (ContinuousLinearMap.proj i).smulRight (V i q))
          ((ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E (ContinuousLinearMap.proj i)).comp
            (fderiv ℝ (V i) p)) p := fun i ↦
        (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
          (ContinuousLinearMap.proj i)).hasFDerivAt.comp p (hV i).hasFDerivAt
      simpa [frobeniusDerivCLM] using
        HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
    rw [hfd_fun.fderiv]
    simp
  rw [isFrobeniusCompatibleAt_iff_fderiv_eq hV]
  refine ⟨fun hcomp h k ↦ ?_, fun hbilin i j ↦ ?_⟩
  · rw [hderiv_eval _ k, hderiv_eval _ h]
    have hpair : ∀ (v : Fin n → ℝ) (i : Fin n),
        fderiv ℝ (V i) p (v, frobeniusDerivCLM V p.1 p.2 v) =
          ∑ j : Fin n, v j • fderiv ℝ (V i) p (Pi.single j 1, V j p) := by
      intro v i
      have harg : (v, frobeniusDerivCLM V p.1 p.2 v) =
          ∑ j : Fin n, v j • (Pi.single j (1 : ℝ), V j p) := by
        rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
        refine ⟨?_, by simp [frobeniusDerivCLM_apply]⟩
        ext m; simp [Pi.single_apply]
      rw [harg, map_sum]; simp_rw [map_smul]
    simp_rw [hpair h, hpair k, Finset.smul_sum, smul_comm (k _) (h _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hcomp i j]
  · have h0 := hbilin (Pi.single j 1) (Pi.single i 1)
    rw [hderiv_eval _ (Pi.single i 1), hderiv_eval _ (Pi.single j 1)] at h0
    simpa [Pi.single_apply, frobeniusDerivCLM_single] using h0

/-- Frobenius commutator compatibility on an open subset `Ω ⊆ (Fin n → ℝ) × E`. -/
def IsFrobeniusCompatibleOn (V : Fin n → (Fin n → ℝ) × E → E)
    (Ω : Set ((Fin n → ℝ) × E)) : Prop :=
  ∀ p ∈ Ω, IsFrobeniusCompatibleAt V p

theorem isFrobeniusCompatibleOn_def {V : Fin n → (Fin n → ℝ) × E → E}
    {Ω : Set ((Fin n → ℝ) × E)} :
    IsFrobeniusCompatibleOn V Ω ↔ ∀ p ∈ Ω, IsFrobeniusCompatibleAt V p := Iff.rfl

namespace IsFrobeniusCompatibleOn

theorem mono {V : Fin n → (Fin n → ℝ) × E → E} {Ω₁ Ω₂ : Set ((Fin n → ℝ) × E)}
    (hV : IsFrobeniusCompatibleOn V Ω₂) (hΩ : Ω₁ ⊆ Ω₂) : IsFrobeniusCompatibleOn V Ω₁ :=
  fun p hp ↦ hV p (hΩ hp)

theorem mem {V : Fin n → (Fin n → ℝ) × E → E} {Ω : Set ((Fin n → ℝ) × E)}
    (hV : IsFrobeniusCompatibleOn V Ω) {p : (Fin n → ℝ) × E} (hp : p ∈ Ω) :
    IsFrobeniusCompatibleAt V p := hV p hp

end IsFrobeniusCompatibleOn

end Definitions

/-! ### 2. Interval, Ray, and Connected-Domain Uniqueness -/

section Uniqueness

private lemma Icc_mem_nhdsWithin_Ici {a b t : ℝ} (ha : a ≤ t) (htb : t < b) :
    Set.Icc a b ∈ 𝓝[Set.Ici t] t :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds htb))
    fun _ hs ↦ ⟨ha.trans hs.1, hs.2.le⟩

private lemma eqOn_Icc_right_of_hasDerivWithinAt_locallyLip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {G : ℝ × E → E} {y₁ y₂ : ℝ → E} {a b : ℝ}
    (_hab : a ≤ b)
    (hG : ∀ p ∈ U, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball p.1 r, LipschitzOnWith K (fun y ↦ G (t, y)) (Metric.ball p.2 r))
    (hy₁_cont : ContinuousOn y₁ (Set.Icc a b))
    (hy₂_cont : ContinuousOn y₂ (Set.Icc a b))
    (hy₁U : ∀ t ∈ Set.Icc a b, (t, y₁ t) ∈ U) (h0 : y₁ a = y₂ a)
    (hd₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₁ (G (t, y₁ t)) (Set.Icc a b) t)
    (hd₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₂ (G (t, y₂ t)) (Set.Icc a b) t) :
    Set.EqOn y₁ y₂ (Set.Icc a b) := by
  intro t ht
  by_contra hne
  let S : Set ℝ := {τ ∈ Set.Icc a b | y₁ τ ≠ y₂ τ}
  have hS : S.Nonempty := ⟨t, ht, hne⟩
  have hbdd : BddBelow S := ⟨a, fun τ hτ ↦ hτ.1.1⟩
  set t₀ := sInf S
  have ht₀_ge : a ≤ t₀ := le_csInf hS fun τ hτ ↦ hτ.1.1
  have ht₀_le : t₀ ≤ b := (csInf_le hbdd ⟨ht, hne⟩).trans ht.2
  have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨ht₀_ge, ht₀_le⟩
  have heq : y₁ t₀ = y₂ t₀ := by
    by_contra hne₀
    have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀_ge fun h ↦ hne₀ (h ▸ h0)
    have hev : ∀ᶠ τ in 𝓝[Set.Icc a b] t₀, y₁ τ ≠ y₂ τ := by
      filter_upwards [((hy₁_cont t₀ ht₀_mem).sub (hy₂_cont t₀ ht₀_mem)).preimage_mem_nhdsWithin
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne₀))] with τ hτ
      exact sub_ne_zero.mp hτ
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let t' := max a (t₀ - δ / 2)
    have ht'_lt : t' < t₀ := max_lt ht₀_gt (by linarith)
    have ht'_mem : t' ∈ Set.Icc a b := ⟨le_max_left _ _, ht'_lt.le.trans ht₀_le⟩
    have ht'_dist : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_left a (t₀ - δ / 2), le_max_right a (t₀ - δ / 2)]
    exact not_lt_of_ge (csInf_le hbdd ⟨ht'_mem, hδ_ball ht'_dist ht'_mem⟩) ht'_lt
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_le fun hb_eq ↦ hne (by
    have hbt : t = b := le_antisymm ht.2 (hb_eq ▸ csInf_le hbdd ⟨ht, hne⟩)
    rw [hbt, ← hb_eq]; exact heq)
  obtain ⟨r, hr, K, hLip⟩ := hG (t₀, y₁ t₀) (hy₁U t₀ ht₀_mem)
  have ev₁ : ∀ᶠ τ in 𝓝[Set.Icc t₀ b] t₀, dist τ t₀ < r :=
    continuous_id.continuousWithinAt.preimage_mem_nhdsWithin (Metric.ball_mem_nhds t₀ hr)
  have ev₂ : ∀ᶠ τ in 𝓝[Set.Icc t₀ b] t₀, y₁ τ ∈ Metric.ball (y₁ t₀) r :=
    ((hy₁_cont.mono (Set.Icc_subset_Icc_left ht₀_ge)) t₀
      ⟨le_rfl, ht₀_lt.le⟩).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (y₁ t₀) hr)
  have ev₃ : ∀ᶠ τ in 𝓝[Set.Icc t₀ b] t₀, y₂ τ ∈ Metric.ball (y₁ t₀) r := by
    have h := ((hy₂_cont.mono (Set.Icc_subset_Icc_left ht₀_ge)) t₀
      ⟨le_rfl, ht₀_lt.le⟩).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (y₂ t₀) hr)
    rwa [← heq] at h
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (ev₁.and (ev₂.and ev₃)))
  let b' := min b (t₀ + δ / 2)
  have hb' : t₀ < b' := lt_min ht₀_lt (by linarith)
  have hsub : ∀ τ ∈ Set.Icc t₀ b', τ ∈ Set.Icc a b :=
    fun τ hτ ↦ ⟨ht₀_ge.trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hball_of_mem : ∀ τ ∈ Set.Icc t₀ b',
      τ ∈ Metric.ball t₀ r ∧ y₁ τ ∈ Metric.ball (y₁ t₀) r ∧ y₂ τ ∈ Metric.ball (y₁ t₀) r := by
    intro τ hτ
    refine hδ_ball ?_ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith [hτ.2, min_le_right b (t₀ + δ / 2)]
  have hagree : ∀ τ ∈ Set.Icc t₀ b', y₁ τ = y₂ τ := by
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0)
      (fun τ hτ ↦ hLip τ (hball_of_mem τ (Set.Ico_subset_Icc_self hτ)).1)
      (hy₁_cont.mono hsub)
      (fun τ hτ ↦ (hd₁ τ (hsub τ (Set.Ico_subset_Icc_self hτ))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici (ht₀_ge.trans hτ.1) (hτ.2.trans_le (min_le_left _ _))))
      (fun τ hτ ↦ (hball_of_mem τ (Set.Ico_subset_Icc_self hτ)).2.1)
      (hy₂_cont.mono hsub)
      (fun τ hτ ↦ (hd₂ τ (hsub τ (Set.Ico_subset_Icc_self hτ))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici (ht₀_ge.trans hτ.1) (hτ.2.trans_le (min_le_left _ _))))
      (fun τ hτ ↦ (hball_of_mem τ (Set.Ico_subset_Icc_self hτ)).2.2)
      (by simp [heq])
    intro τ hτ
    have hle := hdist τ hτ
    rwa [zero_mul, dist_le_zero] at hle
  obtain ⟨τ, hτS, hτb⟩ := (csInf_lt_iff hbdd hS).mp hb'
  exact hτS.2 (hagree τ ⟨csInf_le hbdd hτS, hτb.le⟩)

/-- **Locally Lipschitz uniqueness on compact intervals.** Two curves continuous on `[a, b]`
agreeing at `t₀ ∈ [a, b]` and satisfying `y'(t) = G(t, y(t))` within `[a, b]` agree on `[a, b]`
whenever `G` is locally Lipschitz in its second argument along the graph of `y₁`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_locallyLip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {G : ℝ × E → E} {y₁ y₂ : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hG : ∀ p ∈ U, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball p.1 r, LipschitzOnWith K (fun y ↦ G (t, y)) (Metric.ball p.2 r))
    (hy₁_cont : ContinuousOn y₁ (Set.Icc a b)) (hy₂_cont : ContinuousOn y₂ (Set.Icc a b))
    (hy₁U : ∀ t ∈ Set.Icc a b, (t, y₁ t) ∈ U) (h0 : y₁ t₀ = y₂ t₀)
    (hd₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₁ (G (t, y₁ t)) (Set.Icc a b) t)
    (hd₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₂ (G (t, y₂ t)) (Set.Icc a b) t) :
    Set.EqOn y₁ y₂ (Set.Icc a b) := by
  have hright : Set.EqOn y₁ y₂ (Set.Icc t₀ b) :=
    eqOn_Icc_right_of_hasDerivWithinAt_locallyLip ht₀.2 hG
      (hy₁_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (hy₂_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hy₁U t ⟨ht₀.1.trans ht.1, ht.2⟩) h0
      (fun t ht ↦ (hd₁ t ⟨ht₀.1.trans ht.1, ht.2⟩).mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ (hd₂ t ⟨ht₀.1.trans ht.1, ht.2⟩).mono (Set.Icc_subset_Icc_left ht₀.1))
  let U_rev : Set (ℝ × E) := {p | (-p.1, p.2) ∈ U}
  let G_rev : ℝ × E → E := fun p ↦ -G (-p.1, p.2)
  have hG_rev : ∀ p ∈ U_rev, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball p.1 r, LipschitzOnWith K (fun y ↦ G_rev (t, y)) (Metric.ball p.2 r) := by
    intro p hp
    obtain ⟨r, hr, K, hLip⟩ := hG (-p.1, p.2) hp
    refine ⟨r, hr, K, fun t ht ↦ ?_⟩
    have hnt : -t ∈ Metric.ball (-p.1) r := by
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      rwa [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
    intro x hx y hy
    dsimp only [G_rev]
    simpa [edist_neg_neg] using hLip (-t) hnt hx hy
  have hmap_ab : Set.MapsTo Neg.neg (Set.Icc (-t₀) (-a)) (Set.Icc a b) :=
    fun _ ht ↦ ⟨le_neg.mp ht.2, (neg_le.mp ht.1).trans ht₀.2⟩
  have hleft_rev : Set.EqOn (fun t ↦ y₁ (-t)) (fun t ↦ y₂ (-t)) (Set.Icc (-t₀) (-a)) := by
    refine eqOn_Icc_right_of_hasDerivWithinAt_locallyLip (neg_le_neg ht₀.1) hG_rev
      (hy₁_cont.comp continuousOn_neg hmap_ab) (hy₂_cont.comp continuousOn_neg hmap_ab)
      (fun t ht ↦ by simpa [U_rev] using hy₁U (-t) (hmap_ab ht)) (by simp [h0])
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · simpa [G_rev, Function.comp_def, neg_smul, one_smul] using
        (hd₁ (-t) (hmap_ab ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmap_ab
    · simpa [G_rev, Function.comp_def, neg_smul, one_smul] using
        (hd₂ (-t) (hmap_ab ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmap_ab
  intro t ht
  rcases le_or_gt t₀ t with htt | htt
  · exact hright ⟨htt, ht.2⟩
  · simpa using hleft_rev ⟨neg_le_neg htt.le, neg_le_neg ht.1⟩

/-- Real-analytic specialization of `eqOn_Icc_of_hasDerivWithinAt_locallyLip`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {G : ℝ × E → E} {y₁ y₂ : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hU : IsOpen U) (hG : AnalyticOnNhd ℝ G U)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc a b)) (hy₂_cont : ContinuousOn y₂ (Set.Icc a b))
    (hy₁U : ∀ t ∈ Set.Icc a b, (t, y₁ t) ∈ U) (h0 : y₁ t₀ = y₂ t₀)
    (hd₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₁ (G (t, y₁ t)) (Set.Icc a b) t)
    (hd₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₂ (G (t, y₂ t)) (Set.Icc a b) t) :
    Set.EqOn y₁ y₂ (Set.Icc a b) :=
  eqOn_Icc_of_hasDerivWithinAt_locallyLip ht₀
    (exists_ball_lipschitzOnWith_snd_of_analyticOnNhd hU hG)
    hy₁_cont hy₂_cont hy₁U h0 hd₁ hd₂

/-- **Ray uniqueness for Frobenius systems on star-convex sets.** Two ray-differentiable
solutions on a set `S` star-convex with respect to `s₀ ∈ S` that agree at `s₀` agree on `S`. -/
theorem eqOn_frobenius_raySolOn_of_starConvex
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {S : Set (Fin n → ℝ)} {X₁ X₂ : (Fin n → ℝ) → E} {s₀ : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hS : StarConvex ℝ s₀ S) (_hs₀ : s₀ ∈ S)
    (hX₁ : IsFrobeniusSystemRaySolOn Ω V X₁ S) (hX₂ : IsFrobeniusSystemRaySolOn Ω V X₂ S)
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ S := by
  intro s hs
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • s₀ + t • s ∈ S := fun t ht ↦ by
    simpa [smul_eq_mul] using hS hs (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let U : Set (ℝ × E) := {p | ((1 - p.1) • s₀ + p.1 • s, p.2) ∈ Ω}
  let G : ℝ × E → E := fun p ↦ ∑ i : Fin n, (s i - s₀ i) • V i ((1 - p.1) • s₀ + p.1 • s, p.2)
  have hU : IsOpen U := hΩ.preimage (Continuous.prodMk
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_const)) continuous_snd)
  have hG : AnalyticOnNhd ℝ G U := fun p hp ↦ by
    dsimp only [G]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    have h1 : AnalyticAt ℝ (fun q : ℝ × E ↦ q.1) p := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun q : ℝ × E ↦ q.2) p := analyticAt_snd
    have hmap : AnalyticAt ℝ (fun q : ℝ × E ↦ ((1 - q.1) • s₀ + q.1 • s, q.2)) p :=
      (((analyticAt_const.sub h1).smul analyticAt_const).add (h1.smul analyticAt_const)).prod h2
    exact analyticAt_const.smul ((hV i _ hp).comp_of_eq hmap rfl)
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • s₀ + t • s
  have hγ_cont : Continuous γ := by fun_prop
  have heq := eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd (a := 0) (b := 1) (t₀ := 0)
    ⟨le_rfl, zero_le_one⟩ hU hG
    (hX₁.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hseg t ht)
    (hX₂.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hseg t ht)
    (fun t ht ↦ hX₁.mem_domain (hseg t ht)) (by simp [γ, h0])
    (fun t ht ↦ hX₁.hasDerivWithinAt hseg ht) (fun t ht ↦ hX₂.hasDerivWithinAt hseg ht)
  simpa [γ] using heq ⟨zero_le_one, le_rfl⟩

/-- **Connected-domain uniqueness.** Any two classical solutions of a real-analytic Frobenius
system on a connected open set `U` that agree at one point `s₀ ∈ U` agree everywhere on `U`. -/
theorem eqOn_frobenius_of_connected
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {U : Set (Fin n → ℝ)} {X₁ X₂ : (Fin n → ℝ) → E} {s₀ : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hs₀ : s₀ ∈ U)
    (hX₁ : IsFrobeniusSystemSolOn Ω V X₁ U) (hX₂ : IsFrobeniusSystemSolOn Ω V X₂ U)
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ U := by
  let S : Set (Fin n → ℝ) := {s ∈ U | X₁ s = X₂ s}
  let T : Set (Fin n → ℝ) := {s ∈ U | X₁ s ≠ X₂ s}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro s₁ hs₁
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU_open s₁ hs₁.1
    refine ⟨Metric.ball s₁ r, fun s hs ↦ ⟨hrU hs, ?_⟩, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    exact eqOn_frobenius_raySolOn_of_starConvex hΩ hV
      ((convex_ball s₁ r).starConvex (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr)
      (hX₁.raySolOn_of_subset hrU) (hX₂.raySolOn_of_subset hrU) hs₁.2 hs
  have hT_open : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    have hcont : ContinuousAt (fun τ ↦ X₁ τ - X₂ τ) s :=
      (hX₁.differentiableAt hs.1).continuousAt.sub (hX₂.differentiableAt hs.1).continuousAt
    obtain ⟨V', hV'_sub, hV'_open, hsV'⟩ := _root_.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hs.2)))
    exact ⟨U ∩ V', fun τ hτ ↦ ⟨hτ.1, sub_ne_zero.mp (hV'_sub hτ.2)⟩,
      hU_open.inter hV'_open, hs.1, hsV'⟩
  have hsub_union : U ⊆ S ∪ T := fun s hs ↦ by
    by_cases h : X₁ s = X₂ s
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  have hdisj : U ∩ (S ∩ T) = ∅ := by
    ext s; simp only [S, T, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 _ h2; exact h2 h1.2
  rcases isPreconnected_iff_subset_of_disjoint.mp hU_conn.isPreconnected
      S T hS_open hT_open hsub_union hdisj with hUS | hUT
  · exact fun s hs ↦ (hUS hs).2
  · exact False.elim ((hUT hs₀).2 h0)

end Uniqueness

/-! ### 3. Local Real-Analytic Integrability and Joint Flow Family -/

section LocalIntegrability

/-- Finite-dimensional normed space lifting of `PDE.exists_analyticAt_parametric_ode`. -/
theorem exists_analyticAt_parametric_ode_of_finiteDimensional
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : P × ℝ × E → E} {g : P → E} {p₀ : P} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f (p₀, t₀, g p₀)) (hg : AnalyticAt ℝ g p₀) :
    ∃ δ > 0, ∃ r > 0, ∃ Y : ℝ × P → E,
      AnalyticOnNhd ℝ Y (Metric.ball t₀ δ ×ˢ Metric.ball p₀ r) ∧
      (∀ p ∈ Metric.ball p₀ r, Y (t₀, p) = g p) ∧
      (∀ t ∈ Metric.ball t₀ δ, ∀ p ∈ Metric.ball p₀ r,
        HasDerivAt (fun τ ↦ Y (τ, p)) (f (p, t, Y (t, p))) t) := by
  let d := Module.finrank ℝ P
  let m := Module.finrank ℝ E
  let eP : P ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let eE : E ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let f₀ : (Fin d → ℝ) × ℝ × (Fin m → ℝ) → (Fin m → ℝ) :=
    fun q ↦ eE (f (eP.symm q.1, q.2.1, eE.symm q.2.2))
  let g₀ : (Fin d → ℝ) → (Fin m → ℝ) := fun p ↦ eE (g (eP.symm p))
  have hf₀ : AnalyticAt ℝ f₀ (eP p₀, t₀, g₀ (eP p₀)) := by
    have hmap : AnalyticAt ℝ
        (fun q : (Fin d → ℝ) × ℝ × (Fin m → ℝ) ↦ (eP.symm q.1, q.2.1, eE.symm q.2.2))
        (eP p₀, t₀, g₀ (eP p₀)) :=
      ((eP.symm.analyticAt _).comp analyticAt_fst).prod ((analyticAt_fst.comp analyticAt_snd).prod
        ((eE.symm.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)))
    exact (eE.analyticAt _).comp_of_eq (hf.comp_of_eq hmap (by simp [g₀])) rfl
  have hg₀ : AnalyticAt ℝ g₀ (eP p₀) :=
    (eE.analyticAt _).comp_of_eq (hg.comp_of_eq (eP.symm.analyticAt _) (by simp)) rfl
  obtain ⟨δ, hδ, r₀, hr₀, Y₀, hY₀_an, hY₀_init, hY₀_ode⟩ :=
    exists_analyticAt_parametric_ode hf₀ hg₀
  let r : ℝ := r₀ / (‖(eP : P →L[ℝ] Fin d → ℝ)‖ + 1)
  have hr : 0 < r := div_pos hr₀ (by positivity)
  have heP_ball : ∀ {p : P}, p ∈ Metric.ball p₀ r → eP p ∈ Metric.ball (eP p₀) r₀ := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    have hle := (eP : P →L[ℝ] Fin d → ℝ).le_opNorm (p - p₀)
    have hlt : ‖p - p₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hr_bound : ‖(eP : P →L[ℝ] Fin d → ℝ)‖ * r < r₀ := by
      dsimp only [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (eP : P →L[ℝ] Fin d → ℝ)]
    exact (hle.trans (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _))).trans_lt hr_bound
  refine ⟨δ, hδ, r, hr, fun q ↦ eE.symm (Y₀ (q.1, eP q.2)), ?_, ?_, ?_⟩
  · rintro ⟨t, p⟩ ⟨ht, hp⟩
    have hmap : AnalyticAt ℝ (fun q : ℝ × P ↦ (q.1, eP q.2)) (t, p) :=
      analyticAt_fst.prod ((eP.analyticAt _).comp_of_eq analyticAt_snd rfl)
    exact (eE.symm.analyticAt _).comp_of_eq
      ((hY₀_an (t, eP p) ⟨ht, heP_ball hp⟩).comp_of_eq hmap rfl) rfl
  · intro p hp; simp [hY₀_init (eP p) (heP_ball hp), g₀]
  · intro t ht p hp
    have hd := (eE.symm : (Fin m → ℝ) →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t
      (hY₀_ode t ht (eP p) (heP_ball hp))
    simpa [f₀, Function.comp_def] using hd

private lemma hasDerivAt_fst_of_analyticAt_prod
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : ℝ × W → E} {t : ℝ} {w : W} (hφ : AnalyticAt ℝ φ (t, w)) :
    HasDerivAt (fun τ ↦ φ (τ, w)) (fderiv ℝ φ (t, w) (1, 0)) t :=
  hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))

private lemma hasFDerivAt_snd_of_analyticAt_prod
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : ℝ × W → E} {t : ℝ} {w : W} (hφ : AnalyticAt ℝ φ (t, w)) :
    HasFDerivAt (fun v : W ↦ φ (t, v))
      ((fderiv ℝ φ (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ W)) w :=
  hφ.differentiableAt.hasFDerivAt.comp w ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))

/-- **Jointly real-analytic local Frobenius flow family.** If `V` is jointly real-analytic and
Frobenius compatible on an open set `Ω`, then near every `(sStar, xStar) ∈ Ω` there exist radii
`r, ρ > 0` and a jointly real-analytic family `Φ(s, p_s, p_x)` such that `s ↦ Φ(s, p_s, p_x)`
solves the Frobenius system on `Metric.ball p_s ρ` with `Φ(p_s, p_s, p_x) = p_x`. -/
theorem exists_analyticAt_frobenius_flow
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hcomp : IsFrobeniusCompatibleOn V Ω) {sStar : Fin n → ℝ} {xStar : E}
    (hpStar : (sStar, xStar) ∈ Ω) :
    ∃ r > 0, ∃ ρ > 0, ∃ Φ : (Fin n → ℝ) × (Fin n → ℝ) × E → E,
      AnalyticOnNhd ℝ Φ
        (Metric.ball sStar (r + 2 * ρ) ×ˢ Metric.ball sStar r ×ˢ Metric.ball xStar r) ∧
      ∀ p_s ∈ Metric.ball sStar r, ∀ p_x ∈ Metric.ball xStar r,
        (p_s, p_x) ∈ Ω ∧
        AnalyticOnNhd ℝ (fun s ↦ Φ (s, p_s, p_x)) (Metric.ball p_s ρ) ∧
        IsFrobeniusSystemSolOn Ω V (fun s ↦ Φ (s, p_s, p_x)) (Metric.ball p_s ρ) ∧
        Φ (p_s, p_s, p_x) = p_x := by
  have hE_comp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := (Fin n → ℝ) × (Fin n → ℝ) × E
  let p₀ : P := (0, sStar, xStar)
  let fhat : P × ℝ × E → E :=
    fun q ↦ ∑ i : Fin n, q.1.1 i • V i (q.1.2.1 + q.2.1 • q.1.1, q.2.2)
  let ghat : P → E := fun p ↦ p.2.2
  have hfhat : AnalyticAt ℝ fhat (p₀, 0, ghat p₀) := by
    dsimp only [fhat]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    let Lz : (P × ℝ × E) →L[ℝ] (Fin n → ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × E)).comp
        (ContinuousLinearMap.fst ℝ P (ℝ × E))
    let Lps : (P × ℝ × E) →L[ℝ] (Fin n → ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) E).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × E)).comp
          (ContinuousLinearMap.fst ℝ P (ℝ × E)))
    let Lt : (P × ℝ × E) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ P (ℝ × E))
    let Ly : (P × ℝ × E) →L[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ P (ℝ × E))
    have hcoord : AnalyticAt ℝ (fun q : P × ℝ × E ↦ q.1.1 i) (p₀, 0, ghat p₀) :=
      ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp Lz).analyticAt _
    have hmap : AnalyticAt ℝ
        (fun q : P × ℝ × E ↦ (q.1.2.1 + q.2.1 • q.1.1, q.2.2)) (p₀, 0, ghat p₀) :=
      ((Lps.analyticAt _).add ((Lt.analyticAt _).smul (Lz.analyticAt _))).prod (Ly.analyticAt _)
    exact hcoord.smul ((hV i _ (by simpa [p₀, ghat] using hpStar)).comp_of_eq hmap
      (by simp [p₀, ghat]))
  obtain ⟨δ₀, hδ₀, r₀, hr₀, Yhat, hYhat_an, hYhat_init, hYhat_ode⟩ :=
    exists_analyticAt_parametric_ode_of_finiteDimensional hfhat (analyticAt_snd.comp analyticAt_snd)
  have hcont_flow : ContinuousAt (fun q : ℝ × P ↦ (q.2.2.1 + q.1 • q.2.1, Yhat q)) (0, p₀) :=
    ((continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).add
      (continuousAt_fst.smul (continuousAt_fst.comp continuousAt_snd))).prodMk
      ((hYhat_an (0, p₀) ⟨Metric.mem_ball_self hδ₀, Metric.mem_ball_self hr₀⟩).continuousAt)
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.mp (hcont_flow.preimage_mem_nhds
    (hΩ.mem_nhds (by simpa [p₀, hYhat_init p₀ (Metric.mem_ball_self hr₀), ghat] using hpStar)))
  obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hpStar)
  let δ₁ : ℝ := min δ₀ ε₁
  let r₁ : ℝ := min r₀ (min ε₁ ε₂)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hε₁
  have hr₁ : 0 < r₁ := lt_min hr₀ (lt_min hε₁ hε₂)
  have hYhat_an₁ : AnalyticOnNhd ℝ Yhat (Metric.ball 0 δ₁ ×ˢ Metric.ball p₀ r₁) :=
    hYhat_an.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _)))
  have hmem_p₀ : ∀ {a : ℝ} {z p_s : Fin n → ℝ} {p_x : E},
      z ∈ Metric.ball 0 a → p_s ∈ Metric.ball sStar a → p_x ∈ Metric.ball xStar a →
      (z, p_s, p_x) ∈ Metric.ball p₀ a := fun hz hps hpx ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [p₀] using hz, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hps, hpx⟩
  have hYhat_in_Ω : ∀ {t : ℝ} {z p_s : Fin n → ℝ} {p_x : E},
      t ∈ Metric.ball 0 δ₁ → z ∈ Metric.ball 0 r₁ →
      p_s ∈ Metric.ball sStar r₁ → p_x ∈ Metric.ball xStar r₁ →
      (p_s + t • z, Yhat (t, z, p_s, p_x)) ∈ Ω := fun {t z p_s p_x} ht hz hps hpx ↦ by
    have hball : (t, (z, p_s, p_x)) ∈ Metric.ball ((0 : ℝ), p₀) ε₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.ball_subset_ball (min_le_right _ _) ht, hmem_p₀
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hps)
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hpx)⟩
    exact hε₁_sub hball
  let τ₀ : ℝ := δ₁ / 2
  have hτ₀ : 0 < τ₀ := half_pos hδ₁
  have hτ₀_ball : τ₀ ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hτ₀.le]; exact half_lt_self hδ₁
  let ρ : ℝ := τ₀ * r₁ / 8
  let r : ℝ := min ρ (r₁ / 2)
  have hρ : 0 < ρ := by positivity
  have hr : 0 < r := lt_min hρ (half_pos hr₁)
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) × E → E :=
    fun q ↦ Yhat (τ₀, τ₀⁻¹ • (q.1 - q.2.1), q.2.1, q.2.2)
  have harg_mem : ∀ {s p_s : Fin n → ℝ} {p_x : E},
      s ∈ Metric.ball sStar (r + 2 * ρ) → p_s ∈ Metric.ball sStar r → p_x ∈ Metric.ball xStar r →
      (τ₀, (τ₀⁻¹ • (s - p_s), p_s, p_x)) ∈ Metric.ball (0 : ℝ) δ₁ ×ˢ Metric.ball p₀ r₁ := by
    intro s p_s p_x hs hps hpx
    refine ⟨hτ₀_ball, hmem_p₀ ?_
      (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₁.le)) hps)
      (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₁.le)) hpx)⟩
    have hnorm_sub : ‖s - p_s‖ < 2 * r + 2 * ρ := by
      have hps' : ‖sStar - p_s‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hps
      calc ‖s - p_s‖ = ‖(s - sStar) + (sStar - p_s)‖ := by abel_nf
        _ ≤ ‖s - sStar‖ + ‖sStar - p_s‖ := norm_add_le _ _
        _ < (r + 2 * ρ) + r := add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hs) hps'
        _ = 2 * r + 2 * ρ := by ring
    have hscale : ‖τ₀⁻¹ • (s - p_s)‖ < r₁ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ₀.le)]
      calc τ₀⁻¹ * ‖s - p_s‖ < τ₀⁻¹ * (2 * r + 2 * ρ) :=
            mul_lt_mul_of_pos_left hnorm_sub (inv_pos.mpr hτ₀)
        _ ≤ τ₀⁻¹ * (4 * ρ) := by gcongr; linarith [min_le_left ρ (r₁ / 2)]
        _ = r₁ / 2 := by dsimp only [ρ]; field_simp [hτ₀.ne']; norm_num
    simpa [dist_zero_right] using hscale.trans (half_lt_self hr₁)
  let L_Φ : ((Fin n → ℝ) × (Fin n → ℝ) × E) →L[ℝ] (ℝ × P) :=
    (0 : ((Fin n → ℝ) × (Fin n → ℝ) × E) →L[ℝ] ℝ).prod
      (((τ₀⁻¹ • (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × E) -
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) E).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × E))))).prod
        (((ContinuousLinearMap.fst ℝ (Fin n → ℝ) E).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × E))).prod
          ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) E).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × E)))))
  refine ⟨r, hr, ρ, hρ, Φ, ?_, ?_⟩
  · rintro ⟨s, p_s, p_x⟩ ⟨hs, hps, hpx⟩
    have haff : AnalyticAt ℝ (fun q : (Fin n → ℝ) × (Fin n → ℝ) × E ↦
        (τ₀, (0 : P)) + L_Φ q) (s, p_s, p_x) :=
      analyticAt_const.add (L_Φ.analyticAt _)
    have heq : (fun q : (Fin n → ℝ) × (Fin n → ℝ) × E ↦
        (τ₀, τ₀⁻¹ • (q.1 - q.2.1), q.2.1, q.2.2)) = fun q ↦ (τ₀, (0 : P)) + L_Φ q := by
      funext q
      change (τ₀, τ₀⁻¹ • (q.1 - q.2.1), q.2.1, q.2.2) =
        (τ₀ + 0, (0 : Fin n → ℝ) + τ₀⁻¹ • (q.1 - q.2.1), (0 : Fin n → ℝ) + q.2.1, (0 : E) + q.2.2)
      simp
    have hmap : AnalyticAt ℝ (fun q : (Fin n → ℝ) × (Fin n → ℝ) × E ↦
        (τ₀, τ₀⁻¹ • (q.1 - q.2.1), q.2.1, q.2.2)) (s, p_s, p_x) := by rwa [heq]
    exact (hYhat_an₁ _ (harg_mem hs hps hpx)).comp_of_eq hmap rfl
  · intro p_s hps p_x hpx
    have hps_r₁ : p_s ∈ Metric.ball sStar r₁ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₁.le)) hps
    have hpx_r₁ : p_x ∈ Metric.ball xStar r₁ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₁.le)) hpx
    have hps_r₀ : p_s ∈ Metric.ball sStar r₀ := Metric.ball_subset_ball (min_le_left _ _) hps_r₁
    have hpx_r₀ : p_x ∈ Metric.ball xStar r₀ := Metric.ball_subset_ball (min_le_left _ _) hpx_r₁
    have hp_Ω : (p_s, p_x) ∈ Ω := by
      refine hε₂_sub ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hps_r₁,
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hpx_r₁⟩
    have hball_sub : ∀ s ∈ Metric.ball p_s (2 * ρ), s ∈ Metric.ball sStar (r + 2 * ρ) := by
      intro s hs; rw [Metric.mem_ball, dist_eq_norm] at hs hps ⊢
      calc ‖s - sStar‖ = ‖(s - p_s) + (p_s - sStar)‖ := by abel_nf
        _ ≤ ‖s - p_s‖ + ‖p_s - sStar‖ := norm_add_le _ _
        _ < 2 * ρ + r := add_lt_add hs hps
        _ = r + 2 * ρ := add_comm _ _
    let X : (Fin n → ℝ) → E := fun s ↦ Φ (s, p_s, p_x)
    have hX_an : AnalyticOnNhd ℝ X (Metric.ball p_s ρ) := fun s hs ↦ by
      have hid : AnalyticAt ℝ (fun σ : Fin n → ℝ ↦ σ) s := analyticAt_id
      have hdiff : AnalyticAt ℝ (fun σ : Fin n → ℝ ↦ σ - p_s) s :=
        hid.fun_sub analyticAt_const
      have hmap : AnalyticAt ℝ (fun σ : Fin n → ℝ ↦ (τ₀, τ₀⁻¹ • (σ - p_s), p_s, p_x)) s :=
        analyticAt_const.prod ((analyticAt_const.fun_smul hdiff).prod
          (analyticAt_const.prod analyticAt_const))
      exact (hYhat_an₁ _ (harg_mem (hball_sub s (Metric.ball_subset_ball (by linarith) hs))
        hps hpx)).comp_of_eq hmap rfl
    have hX_init : X p_s = p_x := by
      let u : ℝ → E := fun t ↦ Yhat (t, 0, p_s, p_x)
      have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) τ₀, HasDerivAt u 0 t := fun t ht ↦ by
        have ht₀ : t ∈ Metric.ball (0 : ℝ) δ₀ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
          exact ht.2.trans_lt ((half_lt_self hδ₁).trans_le (min_le_left _ _))
        simpa [u, fhat] using hYhat_ode t ht₀ (0, p_s, p_x)
          (hmem_p₀ (Metric.mem_ball_self hr₀) hps_r₀ hpx_r₀)
      have hu_const : u τ₀ = u 0 := by
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hτ₀.le] at ht
            exact hu_deriv t ht)
          intervalIntegrable_const
        simp only [intervalIntegral.integral_zero] at hint
        exact sub_eq_zero.mp hint.symm
      have hu0 : u 0 = p_x := by
        simpa [u, ghat] using hYhat_init (0, p_s, p_x)
          (hmem_p₀ (Metric.mem_ball_self hr₀) hps_r₀ hpx_r₀)
      simpa [X, Φ, u, hu0] using hu_const
    have hscaling : ∀ {t : ℝ} {z : Fin n → ℝ},
        t ∈ Set.Icc (-τ₀) τ₀ → z ∈ Metric.ball (0 : Fin n → ℝ) (r₁ / 4) →
        Yhat (t, z, p_s, p_x) = X (p_s + t • z) := by
      intro t z ht hz
      let lam : ℝ := t / τ₀
      have hlam_abs : |lam| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ₀, div_le_one hτ₀]; exact abs_le.mpr ht
      have hlamz_mem : lam • z ∈ Metric.ball (0 : Fin n → ℝ) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have hz_lt : ‖z‖ < r₁ / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        calc |lam| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hlam_abs (norm_nonneg _)
          _ < r₁ := by linarith
      have hz_mem : z ∈ Metric.ball (0 : Fin n → ℝ) r₁ := Metric.ball_subset_ball (by linarith) hz
      let U_ode : Set (ℝ × E) :=
        {q | q.1 ∈ Metric.ball (0 : ℝ) δ₁ ∧ (p_s + q.1 • (lam • z), q.2) ∈ Ω}
      let G_ode : ℝ × E → E :=
        fun q ↦ ∑ i : Fin n, (lam * z i) • V i (p_s + q.1 • (lam • z), q.2)
      have hU_ode : IsOpen U_ode := (isOpen_ball.preimage continuous_fst).inter
        (hΩ.preimage (Continuous.prodMk
          (continuous_const.add (continuous_fst.smul continuous_const)) continuous_snd))
      have hG_ode : AnalyticOnNhd ℝ G_ode U_ode := fun q hq ↦ by
        dsimp only [G_ode]
        refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
        have h1 : AnalyticAt ℝ (fun w : ℝ × E ↦ w.1) q := analyticAt_fst
        have h2 : AnalyticAt ℝ (fun w : ℝ × E ↦ w.2) q := analyticAt_snd
        have hmap : AnalyticAt ℝ (fun w : ℝ × E ↦ (p_s + w.1 • (lam • z), w.2)) q :=
          (analyticAt_const.add (h1.smul analyticAt_const)).prod h2
        exact analyticAt_const.smul ((hV i _ hq.2).comp_of_eq hmap rfl)
      let y₁ : ℝ → E := fun σ ↦ Yhat (lam * σ, z, p_s, p_x)
      let y₂ : ℝ → E := fun σ ↦ Yhat (σ, lam • z, p_s, p_x)
      have hσ_ball : ∀ σ ∈ Set.Icc (-τ₀) τ₀, σ ∈ Metric.ball (0 : ℝ) δ₁ := fun σ hσ ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr hσ).trans_lt (by dsimp only [τ₀]; exact half_lt_self hδ₁)
      have hlamσ_ball : ∀ σ ∈ Set.Icc (-τ₀) τ₀, lam * σ ∈ Metric.ball (0 : ℝ) δ₁ := fun σ hσ ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
        have hlt : 1 * τ₀ < δ₁ := by dsimp only [τ₀]; rw [one_mul]; exact half_lt_self hδ₁
        exact (mul_le_mul hlam_abs (abs_le.mpr hσ) (abs_nonneg _) zero_le_one).trans_lt hlt
      have hz_p := hmem_p₀ (Metric.ball_subset_ball (min_le_left _ _) hz_mem) hps_r₀ hpx_r₀
      have hlamz_p := hmem_p₀ (Metric.ball_subset_ball (min_le_left _ _) hlamz_mem) hps_r₀ hpx_r₀
      have hy₁_cont : ContinuousOn y₁ (Set.Icc (-τ₀) τ₀) := fun σ hσ ↦ by
        have hca := (hYhat_an₁ (lam * σ, z, p_s, p_x)
          ⟨hlamσ_ball σ hσ, hmem_p₀ hz_mem hps_r₁ hpx_r₁⟩).continuousAt
        exact (hca.comp_of_eq ((continuous_const.mul continuous_id).continuousAt.prodMk
          continuousAt_const) rfl).continuousWithinAt
      have hy₂_cont : ContinuousOn y₂ (Set.Icc (-τ₀) τ₀) := fun σ hσ ↦ by
        have hca := (hYhat_an₁ (σ, lam • z, p_s, p_x)
          ⟨hσ_ball σ hσ, hmem_p₀ hlamz_mem hps_r₁ hpx_r₁⟩).continuousAt
        exact (hca.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
      have hy₁U : ∀ σ ∈ Set.Icc (-τ₀) τ₀, (σ, y₁ σ) ∈ U_ode := fun σ hσ ↦ ⟨hσ_ball σ hσ, by
        rw [show σ • (lam • z) = (lam * σ) • z by rw [smul_smul]; ring_nf]
        exact hYhat_in_Ω (hlamσ_ball σ hσ) hz_mem hps_r₁ hpx_r₁⟩
      have hy₀ : y₁ 0 = y₂ 0 := by simp [y₁, y₂, hYhat_init _ hz_p, hYhat_init _ hlamz_p, ghat]
      have hd₁ : ∀ σ ∈ Set.Icc (-τ₀) τ₀,
          HasDerivWithinAt y₁ (G_ode (σ, y₁ σ)) (Set.Icc (-τ₀) τ₀) σ := fun σ hσ ↦ by
        have hd0 := hYhat_ode (lam * σ)
          (Metric.ball_subset_ball (min_le_left _ _) (hlamσ_ball σ hσ)) (z, p_s, p_x) hz_p
        have hd_lam : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam σ := by
          simpa using (hasDerivAt_id σ).const_mul lam
        have hd := hd0.scomp σ hd_lam
        have hsmul : lam • fhat ((z, p_s, p_x), lam * σ, Yhat (lam * σ, z, p_s, p_x)) =
            G_ode (σ, y₁ σ) := by
          simp only [fhat, G_ode, y₁, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm lam σ]
        exact (hd.congr_deriv hsmul).hasDerivWithinAt
      have hd₂ : ∀ σ ∈ Set.Icc (-τ₀) τ₀,
          HasDerivWithinAt y₂ (G_ode (σ, y₂ σ)) (Set.Icc (-τ₀) τ₀) σ := fun σ hσ ↦ by
        have hd0 := hYhat_ode σ
          (Metric.ball_subset_ball (min_le_left _ _) (hσ_ball σ hσ)) (lam • z, p_s, p_x) hlamz_p
        have hsmul : fhat ((lam • z, p_s, p_x), σ, Yhat (σ, lam • z, p_s, p_x)) =
            G_ode (σ, y₂ σ) := by
          simp [fhat, G_ode, y₂, smul_eq_mul]
        exact (hd0.congr_deriv hsmul).hasDerivWithinAt
      have heq_y := eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd (a := -τ₀) (b := τ₀) (t₀ := 0)
        ⟨neg_nonpos.mpr hτ₀.le, hτ₀.le⟩ hU_ode hG_ode hy₁_cont hy₂_cont hy₁U hy₀ hd₁ hd₂
      have hlam_t : lam * τ₀ = t := div_mul_cancel₀ t hτ₀.ne'
      have htau_inv : (τ₀⁻¹ * t) • z = lam • z := by
        dsimp only [lam]; rw [div_eq_inv_mul, mul_comm]
      have h1 := heq_y ⟨by linarith, le_rfl⟩
      simp only [y₁, y₂, hlam_t] at h1
      simpa [X, Φ, add_sub_cancel_left, smul_smul, htau_inv] using h1
    refine ⟨hp_Ω, hX_an, ?_, hX_init⟩
    intro s hs
    let z := (τ₀ / 2)⁻¹ • (s - p_s)
    have hz : z ∈ Metric.ball (0 : Fin n → ℝ) (r₁ / 4) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hτ₀).le)]
      have hs_lt : ‖s - p_s‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      calc (τ₀ / 2)⁻¹ * ‖s - p_s‖ < (τ₀ / 2)⁻¹ * ρ :=
            mul_lt_mul_of_pos_left hs_lt (inv_pos.mpr (half_pos hτ₀))
        _ = r₁ / 4 := by dsimp only [ρ]; field_simp [hτ₀.ne']; norm_num
    have hz_r₁ : z ∈ Metric.ball (0 : Fin n → ℝ) r₁ := Metric.ball_subset_ball (by linarith) hz
    have hs_eq : p_s + (τ₀ / 2) • z = s := by
      dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ (half_pos hτ₀).ne', one_smul, add_sub_cancel]
    have hhalf_Icc : τ₀ / 2 ∈ Set.Icc (-τ₀) τ₀ := ⟨by linarith, by linarith⟩
    have hhalf_ball : τ₀ / 2 ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hτ₀).le]
      dsimp only [τ₀]; linarith
    have hs_mem : (s, X s) ∈ Ω := by
      rw [← hs_eq, ← hscaling hhalf_Icc hz]; exact hYhat_in_Ω hhalf_ball hz_r₁ hps_r₁ hpx_r₁
    refine ⟨hs_mem, ?_⟩
    have hX_diff : DifferentiableAt ℝ X s := (hX_an s hs).differentiableAt
    rw [← frobeniusDerivCLM_eq_iff.mpr ?_]; · exact hX_diff.hasFDerivAt
    intro j
    let φ : ℝ × (Fin n → ℝ) → E := fun q ↦ Yhat (q.1, q.2, p_s, p_x)
    have hφ_an : AnalyticOnNhd ℝ φ (Metric.ball 0 δ₁ ×ˢ Metric.ball 0 r₁) := by
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      have h1 : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) ↦ q.1) (t, w) := analyticAt_fst
      have h2 : AnalyticAt ℝ (fun q : ℝ × (Fin n → ℝ) ↦ q.2) (t, w) := analyticAt_snd
      exact (hYhat_an₁ _ ⟨ht, hmem_p₀ hw hps_r₁ hpx_r₁⟩).comp_of_eq
        (h1.prod (h2.prod (analyticAt_const.prod analyticAt_const))) rfl
    let Δ : ℝ → E := fun t ↦
      fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1) - t • V j (p_s + t • z, φ (t, z))
    have hΔ0 : Δ 0 = 0 := by
      have h0_const : (fun w : Fin n → ℝ ↦ φ (0, w)) =ᶠ[𝓝 z] fun _ ↦ p_x := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_r₁] with w hw
        simpa [φ, ghat] using hYhat_init (w, p_s, p_x)
          (hmem_p₀ (Metric.ball_subset_ball (min_le_left _ _) hw) hps_r₀ hpx_r₀)
      dsimp only [Δ]; rw [h0_const.fderiv_eq]; simp
    let A : ℝ → E →L[ℝ] E := fun t ↦
      ∑ i : Fin n, z i • fderiv ℝ (fun y ↦ V i (p_s + t • z, y)) (φ (t, z))
    have ht_mem : ∀ t ∈ Set.Icc (0 : ℝ) (τ₀ / 2), t ∈ Metric.ball (0 : ℝ) δ₁ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      dsimp only [τ₀] at ht; linarith [ht.2]
    have hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) (τ₀ / 2)) := fun t ht ↦ by
      refine ContinuousAt.continuousWithinAt ?_
      change ContinuousAt (fun τ ↦ ∑ i : Fin n,
        z i • fderiv ℝ (fun y ↦ V i (p_s + τ • z, y)) (φ (τ, z))) t
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hΩ_pt : (p_s + t • z, φ (t, z)) ∈ Ω := hYhat_in_Ω (ht_mem t ht) hz_r₁ hps_r₁ hpx_r₁
      have hφ_t_cont : ContinuousAt (fun τ ↦ φ (τ, z)) t :=
        (hφ_an (t, z) ⟨ht_mem t ht, hz_r₁⟩).continuousAt.comp_of_eq
          (continuousAt_id.prodMk continuousAt_const) rfl
      have hφ_cont : ContinuousAt (fun τ ↦ (p_s + τ • z, φ (τ, z))) t :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.prodMk hφ_t_cont
      have hfV_cont : ContinuousAt (fun τ ↦ fderiv ℝ (V i) (p_s + τ • z, φ (τ, z))) t :=
        (hV i _ hΩ_pt).fderiv.continuousAt.comp_of_eq hφ_cont rfl
      have hinr_cont : ContinuousAt (fun τ ↦ (fderiv ℝ (V i) (p_s + τ • z, φ (τ, z))).comp
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E)) t :=
        ((ContinuousLinearMap.compL ℝ E ((Fin n → ℝ) × E) E).flip
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E)).continuous.continuousAt.comp hfV_cont
      have hcongr : (fun τ ↦ fderiv ℝ (fun y ↦ V i (p_s + τ • z, y)) (φ (τ, z))) =ᶠ[𝓝 t]
          fun τ ↦ (fderiv ℝ (V i) (p_s + τ • z, φ (τ, z))).comp
            (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E) := by
        filter_upwards [hφ_cont.preimage_mem_nhds (hΩ.mem_nhds hΩ_pt)] with τ hτ
        have hid : HasFDerivAt (fun x : E ↦ (p_s + τ • z, x))
            (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E) (φ (τ, z)) :=
          (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
        have hc : HasFDerivAt (fun y ↦ V i (p_s + τ • z, y))
            ((fderiv ℝ (V i) (p_s + τ • z, φ (τ, z))).comp
              (ContinuousLinearMap.inr ℝ (Fin n → ℝ) E)) (φ (τ, z)) :=
          (hV i _ hτ).differentiableAt.hasFDerivAt.comp (φ (τ, z)) hid
        exact hc.fderiv
      have h_inr : ContinuousAt (fun τ ↦ fderiv ℝ (fun y ↦ V i (p_s + τ • z, y)) (φ (τ, z))) t :=
        hinr_cont.congr_of_eventuallyEq hcongr
      exact h_inr.const_smul (z i)
    obtain ⟨K, hK_bound⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (τ₀ / 2))).exists_bound_of_continuousOn hA_cont
    have hΔ_ode : ∀ t ∈ Set.Icc (0 : ℝ) (τ₀ / 2), HasDerivAt Δ (A t (Δ t)) t := by
      intro t ht
      have ht_b : t ∈ Metric.ball (0 : ℝ) δ₁ := ht_mem t ht
      have hΩ_pt : (p_s + t • z, φ (t, z)) ∈ Ω := hYhat_in_Ω ht_b hz_r₁ hps_r₁ hpx_r₁
      have hsymm := (((hφ_an (t, z) ⟨ht_b, hz_r₁⟩).contDiffAt (n := 2)).isSymmSndFDerivAt
        (by norm_num)).eq (1, (0 : Fin n → ℝ)) (0, Pi.single j 1)
      have hderiv_lhs : HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ φ (τ, w)) z (Pi.single j 1))
          (fderiv ℝ (fderiv ℝ φ) (t, z) (1, 0) (0, Pi.single j 1)) t := by
        have hfd2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (t, z)) (t, z) :=
          ((hφ_an (t, z) ⟨ht_b, hz_r₁⟩).fderiv.differentiableAt).hasFDerivAt
        have hline : HasDerivAt (fun τ : ℝ ↦ (τ, z)) (1, (0 : Fin n → ℝ)) t :=
          HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z)
        have hcomp := ((ContinuousLinearMap.apply ℝ E
          ((0 : ℝ), Pi.single j (1 : ℝ))).hasFDerivAt.comp (t, z) hfd2).comp_hasDerivAt t hline
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds ht_b] with τ hτ
        rw [(hasFDerivAt_snd_of_analyticAt_prod (hφ_an (τ, z) ⟨hτ, hz_r₁⟩)).fderiv]; rfl
      have hdt_eq : ∀ w ∈ Metric.ball (0 : Fin n → ℝ) r₁,
          fderiv ℝ φ (t, w) (1, 0) = ∑ i : Fin n, w i • V i (p_s + t • w, φ (t, w)) := fun w hw ↦
        (hasDerivAt_fst_of_analyticAt_prod (hφ_an (t, w) ⟨ht_b, hw⟩)).unique
          (hYhat_ode t (Metric.ball_subset_ball (min_le_left _ _) ht_b) (w, p_s, p_x)
            (hmem_p₀ (Metric.ball_subset_ball (min_le_left _ _) hw) hps_r₀ hpx_r₀))
      let γ : ℝ → Fin n → ℝ := fun σ ↦ z + σ • Pi.single j (1 : ℝ)
      have hγ_deriv : HasDerivAt γ (Pi.single j (1 : ℝ)) 0 := by
        simpa [γ] using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) z)
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ)))
      have hderiv_rhs1 : HasDerivAt (fun σ ↦ fderiv ℝ φ (t, γ σ) (1, 0))
          (fderiv ℝ (fderiv ℝ φ) (t, z) (0, Pi.single j 1) (1, 0)) 0 := by
        have hfd2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (t, z)) (t, γ 0) := by
          simpa [γ] using ((hφ_an (t, z) ⟨ht_b, hz_r₁⟩).fderiv.differentiableAt).hasFDerivAt
        have hline : HasDerivAt (fun σ : ℝ ↦ (t, γ σ)) ((0 : ℝ), Pi.single j (1 : ℝ)) 0 :=
          HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t) hγ_deriv
        simpa [γ, Function.comp_def] using ((ContinuousLinearMap.apply ℝ E
          ((1 : ℝ), (0 : Fin n → ℝ))).hasFDerivAt.comp (t, γ 0) hfd2).comp_hasDerivAt 0 hline
      have hderiv_φ_line : HasDerivAt (fun σ ↦ φ (t, γ σ))
          (fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1)) 0 := by
        have hfd_w : HasFDerivAt (fun v ↦ φ (t, v))
            ((fderiv ℝ φ (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) (γ 0) := by
          simpa [γ] using hasFDerivAt_snd_of_analyticAt_prod (hφ_an (t, z) ⟨ht_b, hz_r₁⟩)
        have hc := hfd_w.comp_hasDerivAt 0 hγ_deriv
        have hfeq : (fderiv ℝ φ (t, z)) (0, Pi.single j (1 : ℝ)) =
            fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j (1 : ℝ)) := by
          rw [(hasFDerivAt_snd_of_analyticAt_prod (hφ_an (t, z) ⟨ht_b, hz_r₁⟩)).fderiv]; rfl
        simpa [γ, Function.comp_def, hfeq] using hc
      have hderiv_rhs2 : HasDerivAt
          (fun σ ↦ ∑ i : Fin n, γ σ i • V i (p_s + t • γ σ, φ (t, γ σ)))
          (∑ i : Fin n, ((Pi.single j (1 : ℝ) : Fin n → ℝ) i • V i (p_s + t • z, φ (t, z)) +
            z i • fderiv ℝ (V i) (p_s + t • z, φ (t, z))
              (t • Pi.single j (1 : ℝ), fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1)))) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hcoord :=
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
        have harg_fst : HasDerivAt (fun σ ↦ p_s + t • γ σ) (t • Pi.single j (1 : ℝ)) 0 := by
          simpa using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) p_s) (hγ_deriv.const_smul t)
        have harg : HasDerivAt (fun σ ↦ (p_s + t • γ σ, φ (t, γ σ)))
            (t • Pi.single j (1 : ℝ), fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1)) 0 :=
          HasDerivAt.prodMk harg_fst hderiv_φ_line
        have hVi_f : HasFDerivAt (V i) (fderiv ℝ (V i) (p_s + t • z, φ (t, z)))
            (p_s + t • γ 0, φ (t, γ 0)) := by
          simpa [γ] using (hV i _ hΩ_pt).differentiableAt.hasFDerivAt
        have hVi : HasDerivAt (fun σ ↦ V i (p_s + t • γ σ, φ (t, γ σ)))
            (fderiv ℝ (V i) (p_s + t • z, φ (t, z))
              (t • Pi.single j (1 : ℝ), fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1))) 0 :=
          hVi_f.comp_hasDerivAt 0 harg
        simpa [γ, Function.comp_def, add_comm] using hcoord.fun_smul hVi
      have hschwarz := (hderiv_rhs1.congr_of_eventuallyEq (by
        filter_upwards [hγ_deriv.continuousAt.preimage_mem_nhds
          (by simpa [γ] using Metric.isOpen_ball.mem_nhds hz_r₁)] with σ hσ
        exact (hdt_eq (γ σ) hσ).symm)).unique hderiv_rhs2
      rw [hsymm, hschwarz] at hderiv_lhs
      have hφ_t_deriv := hYhat_ode t (Metric.ball_subset_ball (min_le_left _ _) ht_b)
        (z, p_s, p_x) (hmem_p₀ (Metric.ball_subset_ball (min_le_left _ _) hz_r₁) hps_r₀ hpx_r₀)
      have harg_t_fst : HasDerivAt (fun τ ↦ p_s + τ • z) z t := by
        simpa using HasDerivAt.fun_add (hasDerivAt_const t p_s)
          (by simpa using (hasDerivAt_id t).smul_const z)
      have harg_t : HasDerivAt (fun τ ↦ (p_s + τ • z, φ (τ, z)))
          (z, ∑ i : Fin n, z i • V i (p_s + t • z, φ (t, z))) t :=
        HasDerivAt.prodMk harg_t_fst hφ_t_deriv
      have hVj_deriv : HasDerivAt (fun τ ↦ V j (p_s + τ • z, φ (τ, z)))
          (fderiv ℝ (V j) (p_s + t • z, φ (t, z))
            (z, ∑ i : Fin n, z i • V i (p_s + t • z, φ (t, z)))) t :=
        (hV j _ hΩ_pt).differentiableAt.hasFDerivAt.comp_hasDerivAt t harg_t
      refine (hderiv_lhs.fun_sub ((hasDerivAt_id t).fun_smul hVj_deriv)).congr_deriv ?_
      have hcomp_pt := hcomp _ hΩ_pt
      have hsum_single : (∑ i : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) i •
          V i (p_s + t • z, φ (t, z))) = V j (p_s + t • z, φ (t, z)) := by
        simp [Pi.single_apply]
      have hdecomp_i : ∀ i : Fin n,
          fderiv ℝ (V i) (p_s + t • z, φ (t, z))
            (t • Pi.single j 1, fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1)) =
            t • fderiv ℝ (fun σ ↦ V i (σ, φ (t, z))) (p_s + t • z) (Pi.single j 1) +
            t • fderiv ℝ (fun y ↦ V i (p_s + t • z, y)) (φ (t, z)) (V j (p_s + t • z, φ (t, z))) +
            fderiv ℝ (fun y ↦ V i (p_s + t • z, y)) (φ (t, z)) (Δ t) := fun i ↦ by
        rw [fderiv_apply_prod_eq (hV i _ hΩ_pt).differentiableAt,
          show fderiv ℝ (fun w ↦ φ (t, w)) z (Pi.single j 1) =
            Δ t + t • V j (p_s + t • z, φ (t, z)) by simp [Δ],
          map_add, map_smul, map_smul]; abel
      have hdecomp_j :
          fderiv ℝ (V j) (p_s + t • z, φ (t, z))
            (z, ∑ i : Fin n, z i • V i (p_s + t • z, φ (t, z))) =
            ∑ i : Fin n, z i •
              (fderiv ℝ (fun σ ↦ V j (σ, φ (t, z))) (p_s + t • z) (Pi.single i 1) +
               fderiv ℝ (fun y ↦ V j (p_s + t • z, y)) (φ (t, z))
                 (V i (p_s + t • z, φ (t, z)))) := by
        rw [fderiv_apply_prod_eq (hV j _ hΩ_pt).differentiableAt]
        have hz_sum : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by ext m; simp [Pi.single_apply]
        dsimp only
        have h1 : fderiv ℝ (fun σ ↦ V j (σ, φ (t, z))) (p_s + t • z) z =
            ∑ i : Fin n, z i • fderiv ℝ (fun σ ↦ V j (σ, φ (t, z))) (p_s + t • z)
              (Pi.single i 1) := by
          let L := fderiv ℝ (fun σ ↦ V j (σ, φ (t, z))) (p_s + t • z)
          change L z = ∑ i : Fin n, z i • L (Pi.single i 1)
          conv_lhs => rw [hz_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_smul L (z i) (Pi.single i 1)
        have h2 : fderiv ℝ (fun y ↦ V j (p_s + t • z, y)) (φ (t, z))
            (∑ i : Fin n, z i • V i (p_s + t • z, φ (t, z))) =
            ∑ i : Fin n, z i • fderiv ℝ (fun y ↦ V j (p_s + t • z, y)) (φ (t, z))
              (V i (p_s + t • z, φ (t, z))) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_add _ _ _).symm
      simp only [Finset.sum_add_distrib, hsum_single, hdecomp_i, hdecomp_j, id_eq, one_smul,
        A, sum_apply, smul_apply, smul_add]
      have hcomm_sum :
          (∑ i : Fin n, z i • t • fderiv ℝ (fun σ ↦ V i (σ, φ (t, z)))
              (p_s + t • z) (Pi.single j 1)) +
            (∑ i : Fin n, z i • t • fderiv ℝ (fun y ↦ V i (p_s + t • z, y))
              (φ (t, z)) (V j (p_s + t • z, φ (t, z)))) =
            t • (∑ i : Fin n, z i • fderiv ℝ (fun σ ↦ V j (σ, φ (t, z)))
              (p_s + t • z) (Pi.single i 1)) +
            t • (∑ i : Fin n, z i • fderiv ℝ (fun y ↦ V j (p_s + t • z, y))
              (φ (t, z)) (V i (p_s + t • z, φ (t, z)))) := by
        rw [← Finset.sum_add_distrib, ← smul_add, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_add, ← smul_add, ← smul_add, smul_comm (z i) t, hcomp_pt i j]
      rw [hcomm_sum]; abel
    have hΔ_zero := eq_zero_of_hasDerivAt_linear_Icc (by positivity) (le_max_right K 0)
      (fun t ht ↦ (hΔ_ode t ht).continuousAt.continuousWithinAt) hΔ0
      (fun t ht ↦ (hK_bound t ht).trans (le_max_left K 0)) hΔ_ode (τ₀ / 2) ⟨by positivity, le_rfl⟩
    have hφ_scale : (fun w ↦ φ (τ₀ / 2, w)) =ᶠ[𝓝 z] fun w ↦ X (p_s + (τ₀ / 2) • w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hscaling hhalf_Icc hw
    have hX_chain : HasFDerivAt (fun w ↦ X (p_s + (τ₀ / 2) • w)) ((τ₀ / 2) • fderiv ℝ X s) z := by
      have hX' : DifferentiableAt ℝ X (p_s + (τ₀ / 2) • z) := hs_eq.symm ▸ hX_diff
      have haff : HasFDerivAt (fun w : Fin n → ℝ ↦ p_s + (τ₀ / 2) • w)
          ((τ₀ / 2) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z :=
        (((τ₀ / 2) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasFDerivAt (x := z)).const_add p_s
      have hcomp_fd := hX'.hasFDerivAt.comp z haff
      rw [hs_eq] at hcomp_fd
      have hL : fderiv ℝ X s ∘L ((τ₀ / 2) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) =
          (τ₀ / 2) • fderiv ℝ X s := by ext w; simp
      rwa [hL] at hcomp_fd
    dsimp only [Δ] at hΔ_zero
    rw [hφ_scale.fderiv_eq, hX_chain.fderiv, show φ (τ₀ / 2, z) = X s by
      dsimp only [φ]; rw [hscaling hhalf_Icc hz, hs_eq], hs_eq, smul_apply, sub_eq_zero] at hΔ_zero
    exact smul_right_inj (half_pos hτ₀).ne' |>.mp hΔ_zero

/-- **Local real-analytic existence (sufficiency direction of Frobenius integrability).** -/
theorem exists_analyticAt_frobenius_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hcomp : IsFrobeniusCompatibleOn V Ω) {s₀ : Fin n → ℝ} {x₀ : E} (hp₀ : (s₀, x₀) ∈ Ω) :
    ∃ δ > 0, ∃ X : (Fin n → ℝ) → E,
      AnalyticOnNhd ℝ X (Metric.ball s₀ δ) ∧
      IsFrobeniusSystemSolOn Ω V X (Metric.ball s₀ δ) ∧ X s₀ = x₀ := by
  obtain ⟨r, hr, ρ, hρ, Φ, _, hflow⟩ := exists_analyticAt_frobenius_flow hΩ hV hcomp hp₀
  obtain ⟨_, hX_an, hX_sol, hX_init⟩ :=
    hflow s₀ (Metric.mem_ball_self hr) x₀ (Metric.mem_ball_self hr)
  exact ⟨ρ, hρ, fun s ↦ Φ (s, s₀, x₀), hX_an, hX_sol, hX_init⟩

/-- **Necessity of Frobenius compatibility.** If through every `(s₀, x₀) ∈ Ω` there exists a
local classical solution on an open ball around `s₀`, then `V` is Frobenius compatible on `Ω`. -/
theorem isFrobeniusCompatibleOn_of_exists_local_sol
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    (_hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hex : ∀ s₀ x₀, (s₀, x₀) ∈ Ω →
      ∃ δ > 0, ∃ X : (Fin n → ℝ) → E,
        IsFrobeniusSystemSolOn Ω V X (Metric.ball s₀ δ) ∧ X s₀ = x₀) :
    IsFrobeniusCompatibleOn V Ω := by
  have hE_comp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rintro ⟨s₀, x₀⟩ hp₀
  obtain ⟨δ, hδ, X, hX_sol, hXs₀⟩ := hex s₀ x₀ hp₀
  have hCLM_cont : ContinuousOn (fun s ↦ frobeniusDerivCLM V s (X s)) (Metric.ball s₀ δ) :=
    fun s hs ↦ ((frobeniusDerivCLM_analyticAt fun i ↦
      hV i _ (hX_sol.mem_domain hs)).continuousAt.comp_of_eq
      (continuousAt_id.prodMk (hX_sol.differentiableAt hs).continuousAt) rfl).continuousWithinAt
  have hX_cd1 : ContDiffOn ℝ 1 X (Metric.ball s₀ δ) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun s hs ↦ (hX_sol.differentiableAt hs).differentiableWithinAt,
      fun h ↦ False.elim (by simp at h), ?_⟩
    exact (contDiffOn_zero.mpr hCLM_cont).congr fun s hs ↦ (hX_sol.hasFDerivAt hs).fderiv
  have hCLM_cd1 : ContDiffOn ℝ 1 (fun s ↦ frobeniusDerivCLM V s (X s)) (Metric.ball s₀ δ) := by
    intro s hs
    have hmap : ContDiffAt ℝ 1 (fun σ ↦ (σ, X σ)) s :=
      contDiffAt_id.prodMk ((hX_cd1 s hs).contDiffAt (Metric.isOpen_ball.mem_nhds hs))
    have hclm : ContDiffAt ℝ 1 (fun q : (Fin n → ℝ) × E ↦ frobeniusDerivCLM V q.1 q.2)
        (s, X s) :=
      (frobeniusDerivCLM_analyticAt fun i ↦ hV i _ (hX_sol.mem_domain hs)).contDiffAt
    exact (hclm.comp s hmap).contDiffWithinAt
  have hfderiv_eq : (fderiv ℝ X) =ᶠ[𝓝 s₀] (fun s ↦ frobeniusDerivCLM V s (X s)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs; exact (hX_sol.hasFDerivAt hs).fderiv
  have hX_cd2 : ContDiffAt ℝ 2 X s₀ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ X, ⟨Metric.ball s₀ δ, Metric.ball_mem_nhds s₀ hδ,
      fun s hs ↦ (hX_sol.differentiableAt hs).hasFDerivAt⟩, ?_⟩
    exact ((hCLM_cd1 s₀ (Metric.mem_ball_self hδ)).contDiffAt
      (Metric.ball_mem_nhds s₀ hδ)).congr_of_eventuallyEq hfderiv_eq
  have hsymm := (hX_cd2.isSymmSndFDerivAt (by simp)).eq
  intro i j
  have hev : ∀ k, (fun s ↦ fderiv ℝ X s (Pi.single k 1)) =ᶠ[𝓝 s₀] (fun s ↦ V k (s, X s)) :=
    fun k ↦ by
      filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs; exact hX_sol.fderiv_single hs k
  have hfd_apply : ∀ k : Fin n,
      fderiv ℝ (fun s ↦ fderiv ℝ X s (Pi.single k 1)) s₀ =
        (ContinuousLinearMap.apply ℝ E (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ X) s₀) := by
    intro k
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ X) s₀ :=
      (hX_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)).hasFDerivAt.comp s₀
      hfd2.hasFDerivAt).fderiv
  have hchain : ∀ k m : Fin n,
      fderiv ℝ (fun s ↦ V k (s, X s)) s₀ (Pi.single m 1) =
        fderiv ℝ (fun s ↦ V k (s, x₀)) s₀ (Pi.single m 1) +
          fderiv ℝ (fun x ↦ V k (s₀, x)) x₀ (V m (s₀, x₀)) := fun k m ↦ by
    have hVk := (hV k _ hp₀).differentiableAt
    have hVk' : DifferentiableAt ℝ (V k) (s₀, X s₀) := by rwa [hXs₀]
    have hc : HasFDerivAt (fun s ↦ V k (s, X s))
        (fderiv ℝ (V k) (s₀, X s₀) ∘L
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (frobeniusDerivCLM V s₀ (X s₀)))) s₀ :=
      hVk'.hasFDerivAt.comp s₀
        ((hasFDerivAt_id s₀).prodMk (hX_sol.hasFDerivAt (Metric.mem_ball_self hδ)))
    rw [hc.fderiv]
    simp only [hXs₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, frobeniusDerivCLM_single]
    exact fderiv_apply_prod_eq hVk (Pi.single m 1) (V m (s₀, x₀))
  have hLHS : fderiv ℝ (fderiv ℝ X) s₀ (Pi.single j 1) (Pi.single i 1) =
      fderiv ℝ (fun s ↦ V i (s, x₀)) s₀ (Pi.single j 1) +
        fderiv ℝ (fun x ↦ V i (s₀, x)) x₀ (V j (s₀, x₀)) := by
    rw [← hchain i j, ← (hev i).fderiv_eq, hfd_apply i]; rfl
  have hRHS : fderiv ℝ (fderiv ℝ X) s₀ (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fun s ↦ V j (s, x₀)) s₀ (Pi.single i 1) +
        fderiv ℝ (fun x ↦ V j (s₀, x)) x₀ (V i (s₀, x₀)) := by
    rw [← hchain j i, ← (hev j).fderiv_eq, hfd_apply j]; rfl
  rw [← hLHS, ← hRHS, hsymm (Pi.single j 1) (Pi.single i 1)]

/-- **Local real-analytic Frobenius integrability equivalence.** A jointly real-analytic system `V`
on an open set `Ω` is Frobenius compatible on `Ω` if and only if through every `(s₀, x₀) ∈ Ω`
there exists a local real-analytic solution on some open ball around `s₀`. -/
theorem frobenius_local_integrability_iff
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω) :
    IsFrobeniusCompatibleOn V Ω ↔
      ∀ s₀ x₀, (s₀, x₀) ∈ Ω →
        ∃ δ > 0, ∃ X : (Fin n → ℝ) → E,
          AnalyticOnNhd ℝ X (Metric.ball s₀ δ) ∧
          IsFrobeniusSystemSolOn Ω V X (Metric.ball s₀ δ) ∧ X s₀ = x₀ := by
  refine ⟨fun hcomp s₀ x₀ hp₀ ↦ exists_analyticAt_frobenius_local hΩ hV hcomp hp₀, fun hex ↦ ?_⟩
  refine isFrobeniusCompatibleOn_of_exists_local_sol hΩ hV fun s₀ x₀ hp₀ ↦ ?_
  obtain ⟨δ, hδ, X, _, hsol, hinit⟩ := hex s₀ x₀ hp₀
  exact ⟨δ, hδ, X, hsol, hinit⟩

end LocalIntegrability

end PDE
