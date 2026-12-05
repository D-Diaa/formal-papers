/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicGreen
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.Topology.Algebra.Module.Trace

import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Arbitrary-Order Polyharmonic Sobolev Operators, Energies, and Green Identities on `W^{m,2}_0(Ω)`

Develops the Layer 3 variational Sobolev infrastructure for higher-order polyharmonic Dirichlet
forms on `TauCeti.Wkp0 volume Omega 2 m` over an arbitrary open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` without boundedness or boundary-regularity assumptions:

1. **Iterated-gradient contractions**: continuous linear trace and Riesz contractions
   `oddPolyContraction` and `evenPolyContraction` on `TauCeti.IteratedGradient E`, together with
   classical `C^k` and `C^∞` agreement (`oddPolyContraction_iteratedGradientChain_of_contDiffOn`,
   `evenPolyContraction_iteratedGradientChain_of_contDiffOn`).
2. **Alternating Hilbert target and leading operator**: parity-indexed target space `PolyTarget`,
   unified contraction `polyContraction`, continuous leading operator `polyharmonicLeadingOpL`,
   Dirichlet energy `polyharmonicEnergy`, squared `L²` norm `polyharmonicL2NormSq`, and Rayleigh
   quotient `polyharmonicRayleighQuotient` on `W^{m,2}_0(Ω)`.
3. **Test-function integration by parts, Cauchy–Schwarz, and zero-extension invariance**:
   compactly supported iterated Laplacians `iteratedLaplacianTestFunction`, exact evaluation,
   Green's identity (`polyharmonicEnergy_ofTestFunctionₗ_eq_iteratedLaplacian`), Cauchy–Schwarz
   (`polyharmonicRayleighQuotient_ofTestFunctionₗ_sq_le`), zero-extension preservation along
   `Ω₁ ≤ Ω₂`, and infinite-dimensionality (`not_finiteDimensional_wkp0`).
4. **First-order bridge and sharp higher-order slab Poincaré inequality**: canonical linear
   equivalence `wkp0OneEquiv` to `W^{1,2}_0(Ω)` matching `dirichletEnergy` and `dirichletL2NormSq`,
   and `slab_poincare_polyharmonicEnergy` proving `(π / (b - a))^{2m} ‖u‖²_{L²} ≤ E_m(u)`.

## Main declarations

* `TauCeti.PDE.oddPolyContraction`, `TauCeti.PDE.evenPolyContraction`,
  `TauCeti.PDE.oddPolyContraction_iteratedGradientChain_of_contDiffOn`,
  `TauCeti.PDE.evenPolyContraction_iteratedGradientChain_of_contDiffOn`,
  `TauCeti.PDE.oddPolyContraction_iteratedGradientChain`,
  `TauCeti.PDE.evenPolyContraction_iteratedGradientChain`
* `TauCeti.PDE.polyTargetSpace`, `TauCeti.PDE.polyParity`, `TauCeti.PDE.PolyTarget`,
  `TauCeti.PDE.polyContraction`, `TauCeti.PDE.polyharmonicLeadingOpL`,
  `TauCeti.PDE.polyharmonicEnergy`, `TauCeti.PDE.polyharmonicL2NormSq`,
  `TauCeti.PDE.polyharmonicRayleighQuotient`, `TauCeti.PDE.continuous_polyharmonicEnergy`,
  `TauCeti.PDE.continuous_polyharmonicL2NormSq`, `TauCeti.PDE.polyharmonicL2NormSq_pos_iff`,
  `TauCeti.PDE.wkp0_ofTestFunctionₗ_injective`
* `TauCeti.PDE.iteratedLaplacianTestFunction`, `TauCeti.PDE.polyharmonicL2NormSq_ofTestFunctionₗ`,
  `TauCeti.PDE.polyharmonicEnergy_ofTestFunctionₗ`,
  `TauCeti.PDE.polyharmonicEnergy_ofTestFunctionₗ_eq_iteratedLaplacian`,
  `TauCeti.PDE.polyharmonicEnergy_ofTestFunctionₗ_sq_le`,
  `TauCeti.PDE.polyharmonicRayleighQuotient_ofTestFunctionₗ_sq_le`,
  `TauCeti.PDE.polyharmonicL2NormSq_extendByZeroₗᵢ`,
  `TauCeti.PDE.polyharmonicEnergy_extendByZeroₗᵢ`,
  `TauCeti.PDE.polyharmonicRayleighQuotient_extendByZeroₗᵢ`
* `TauCeti.PDE.exists_linearIndependent_testFunction`, `TauCeti.PDE.not_finiteDimensional_wkp0`,
  `TauCeti.PDE.nontrivial_wkp0`, `TauCeti.PDE.wkp0OneEquiv`,
  `TauCeti.PDE.polyharmonicL2NormSq_one_eq_dirichletL2NormSq`,
  `TauCeti.PDE.polyharmonicEnergy_one_eq_dirichletEnergy`,
  `TauCeti.PDE.polyharmonicRayleighQuotient_one_eq_dirichletRayleighQuotient`,
  `TauCeti.PDE.slab_poincare_polyharmonicEnergy`,
  `TauCeti.PDE.nontrivial_wkp0_intervalDomain_zero_one`,
  `TauCeti.PDE.not_finiteDimensional_wkp0_intervalDomain_zero_one`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Contractions of `IteratedGradient` and Classical Agreement -/

section IteratedGradientContractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def traceStep {j : ℕ} (L : IteratedGradient E j →L[ℝ] E) :
    IteratedGradient E (j + 1) →L[ℝ] ℝ :=
  (TauCeti.traceCLM ℝ E).comp (ContinuousLinearMap.compL ℝ E (IteratedGradient E j) E L)

private def rieszStep {j : ℕ} (M : IteratedGradient E j →L[ℝ] ℝ) :
    IteratedGradient E (j + 1) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E (IteratedGradient E j) ℝ M)

/-- Continuous linear contraction mapping the `(2q+1)`-st derivative field
`IteratedGradient E (2 * q)` to `E`, corresponding classically to `∇ (Δ^q f)`. -/
def oddPolyContraction : (q : ℕ) → IteratedGradient E (2 * q) →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | q + 1 => rieszStep (traceStep (oddPolyContraction q))

/-- Continuous linear contraction mapping the `(2q+2)`-nd derivative field
`IteratedGradient E (2 * q + 1)` to `ℝ`, corresponding classically to `Δ^{q+1} f`. -/
def evenPolyContraction (q : ℕ) : IteratedGradient E (2 * q + 1) →L[ℝ] ℝ :=
  traceStep (oddPolyContraction q)

theorem oddPolyContraction_def_zero :
    oddPolyContraction (E := E) 0 = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =] theorem oddPolyContraction_zero_apply (v : IteratedGradient E 0) :
    oddPolyContraction (E := E) 0 v = v := by rfl

theorem evenPolyContraction_def (q : ℕ) :
    evenPolyContraction (E := E) q = (TauCeti.traceCLM ℝ E).comp
      (ContinuousLinearMap.compL ℝ E (IteratedGradient E (2 * q)) E (oddPolyContraction q)) := by
  rfl

@[grind =] theorem evenPolyContraction_apply (q : ℕ) (T : IteratedGradient E (2 * q + 1)) :
    evenPolyContraction q T =
      LinearMap.trace ℝ E (((oddPolyContraction q).comp T : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  rw [evenPolyContraction_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    TauCeti.traceCLM_apply]

theorem oddPolyContraction_succ (q : ℕ) :
    oddPolyContraction (E := E) (q + 1) =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.compL ℝ E (IteratedGradient E (2 * q + 1)) ℝ
          (evenPolyContraction q)) := by rfl

@[simp, grind =] theorem oddPolyContraction_succ_apply (q : ℕ)
    (T : IteratedGradient E (2 * (q + 1))) :
    oddPolyContraction (q + 1) T =
      (InnerProductSpace.toDual ℝ E).symm ((evenPolyContraction q).comp T) := by rfl

private lemma withTop_nat_le {a b : ℕ} (h : a ≤ b) :
    ((a : ℕ) : WithTop ℕ∞) ≤ ((b : ℕ) : WithTop ℕ∞) := by exact_mod_cast h

private lemma withTop_nat_le_infty (a : ℕ) : ((a : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.2 le_top

private lemma contDiffAt_one_iteratedGradientChain {f : E → ℝ} {x : E} {j n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) f x) (hj : j + 2 ≤ n) :
    DifferentiableAt ℝ (iteratedGradientChain f j) x := by
  have hle : (1 : ℕ∞ω) + (j : ℕ∞ω) + 1 ≤ ((n : ℕ) : ℕ∞ω) := by
    have hcast : ((j + 2 : ℕ) : ℕ∞ω) = (1 : ℕ∞ω) + (j : ℕ∞ω) + 1 := by push_cast; ring
    exact hcast ▸ (by exact_mod_cast hj)
  exact (contDiffAt_iteratedGradientChain hf j hle).differentiableAt one_ne_zero

private lemma evenPolyContraction_eq_of_odd_nhds {f : E → ℝ} {x : E} (q : ℕ)
    (hodd_nhds : (oddPolyContraction q ∘ iteratedGradientChain f (2 * q)) =ᶠ[𝓝 x]
      ∇ (iteratedLaplacian q f))
    (hdiff : DifferentiableAt ℝ (iteratedGradientChain f (2 * q)) x) :
    evenPolyContraction q (iteratedGradientChain f (2 * q + 1) x) =
      iteratedLaplacian (q + 1) f x := by
  have hcomp : (oddPolyContraction q).comp (fderiv ℝ (iteratedGradientChain f (2 * q)) x) =
      fderiv ℝ (∇ (iteratedLaplacian q f)) x := by
    rw [← ((oddPolyContraction q).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv,
      hodd_nhds.fderiv_eq]
  rw [evenPolyContraction_apply, iteratedGradientChain_succ, hcomp,
    ← iteratedGradientChain_zero (iteratedLaplacian q f), ← iteratedGradientChain_succ,
    ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one, ← iteratedLaplacian_succ]

/-- **Classical agreement for `oddPolyContraction` on open sets**: if `f` is `C^{2q+1}` on an open
set `U ⊆ E`, then `oddPolyContraction q (iteratedGradientChain f (2 * q) x) = ∇ (Δ^q f) x` for
every `x ∈ U`. -/
theorem oddPolyContraction_iteratedGradientChain_of_contDiffOn {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (q : ℕ) (hf : ContDiffOn ℝ (2 * q + 1 : ℕ) f U) {x : E} (hx : x ∈ U) :
    oddPolyContraction q (iteratedGradientChain f (2 * q) x) = ∇ (iteratedLaplacian q f) x := by
  induction q generalizing x with
  | zero => rw [iteratedGradientChain_zero, iteratedLaplacian_zero]; rfl
  | succ q ih =>
    have heven_nhds :
        (evenPolyContraction q ∘ iteratedGradientChain f (2 * q + 1)) =ᶠ[𝓝 x]
          iteratedLaplacian (q + 1) f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      refine evenPolyContraction_eq_of_odd_nhds q ?_
        (contDiffAt_one_iteratedGradientChain (hf.contDiffAt (hU.mem_nhds hy)) (by omega))
      filter_upwards [hU.mem_nhds hy] with z hz
      exact ih (hf.of_le (withTop_nat_le (by omega))) hz
    have hdiff_x : DifferentiableAt ℝ (iteratedGradientChain f (2 * q + 1)) x :=
      contDiffAt_one_iteratedGradientChain (hf.contDiffAt (hU.mem_nhds hx)) (by omega)
    have hcomp_x :
        (evenPolyContraction q).comp (fderiv ℝ (iteratedGradientChain f (2 * q + 1)) x) =
          fderiv ℝ (iteratedLaplacian (q + 1) f) x := by
      rw [← ((evenPolyContraction q).hasFDerivAt.comp x hdiff_x.hasFDerivAt).fderiv,
        heven_nhds.fderiv_eq]
    rw [oddPolyContraction_succ_apply]
    change (toDual ℝ E).symm
      ((evenPolyContraction q).comp (iteratedGradientChain f ((2 * q + 1) + 1) x)) = _
    rw [congrFun (iteratedGradientChain_succ f (2 * q + 1)) x, hcomp_x, gradient]

/-- **Classical agreement for `evenPolyContraction` on open sets**: if `f` is `C^{2q+2}` on an open
set `U ⊆ E`, then `evenPolyContraction q (iteratedGradientChain f (2 * q + 1) x) = Δ^{q+1} f x` for
every `x ∈ U`. -/
theorem evenPolyContraction_iteratedGradientChain_of_contDiffOn {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (q : ℕ) (hf : ContDiffOn ℝ (2 * q + 2 : ℕ) f U) {x : E} (hx : x ∈ U) :
    evenPolyContraction q (iteratedGradientChain f (2 * q + 1) x) =
      iteratedLaplacian (q + 1) f x := by
  refine evenPolyContraction_eq_of_odd_nhds q ?_
    (contDiffAt_one_iteratedGradientChain (hf.contDiffAt (hU.mem_nhds hx)) (by omega))
  filter_upwards [hU.mem_nhds hx] with z hz
  exact oddPolyContraction_iteratedGradientChain_of_contDiffOn hU q
    (hf.of_le (withTop_nat_le (by omega))) hz

/-- **Classical agreement for `oddPolyContraction`** on `C^∞` functions. -/
theorem oddPolyContraction_iteratedGradientChain {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℕ)
    (x : E) :
    oddPolyContraction q (iteratedGradientChain f (2 * q) x) = ∇ (iteratedLaplacian q f) x :=
  oddPolyContraction_iteratedGradientChain_of_contDiffOn isOpen_univ q
    (hf.contDiffOn.of_le (withTop_nat_le_infty _)) (mem_univ x)

/-- **Classical agreement for `evenPolyContraction`** on `C^∞` functions. -/
theorem evenPolyContraction_iteratedGradientChain {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℕ)
    (x : E) :
    evenPolyContraction q (iteratedGradientChain f (2 * q + 1) x) =
      iteratedLaplacian (q + 1) f x :=
  evenPolyContraction_iteratedGradientChain_of_contDiffOn isOpen_univ q
    (hf.contDiffOn.of_le (withTop_nat_le_infty _)) (mem_univ x)

end IteratedGradientContractions

/-! ### 2. Alternating Target Space `PolyTarget` and Leading Operator on `W^{m,2}_0(Ω)` -/

section LeadingOperator

/-- Parity-switched Hilbert target space: `ℝ` for `false` (even orders) and `E` for `true`
(odd orders). -/
@[reducible, expose] def polyTargetSpace (E : Type) : Bool → Type
  | false => ℝ
  | true => E

theorem polyTargetSpace_false (E : Type) : polyTargetSpace E false = ℝ := rfl

theorem polyTargetSpace_true (E : Type) : polyTargetSpace E true = E := rfl

/-- Boolean parity of a differential order `m : ℕ` (`false` for even `m`, `true` for odd `m`). -/
@[reducible, expose] def polyParity : ℕ → Bool
  | 0 => false
  | m + 1 => !polyParity m

theorem polyParity_zero : polyParity 0 = false := rfl

theorem polyParity_succ (m : ℕ) : polyParity (m + 1) = !polyParity m := rfl

private lemma polyParity_two_mul (q : ℕ) : polyParity (2 * q) = false := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, polyParity_succ, polyParity_succ, ih]; rfl

private lemma polyParity_two_mul_add_one (q : ℕ) : polyParity (2 * q + 1) = true := by
  rw [polyParity_succ, polyParity_two_mul q]; rfl

/-- Alternating Hilbert target space for the order-`m` polyharmonic leading operator on `E`:
`ℝ` for even `m` (`u`, `Δu`, `Δ²u`, ...) and `E` for odd `m` (`∇u`, `∇Δu`, ...). -/
abbrev PolyTarget (E : Type) (m : ℕ) : Type :=
  polyTargetSpace E (polyParity m)

instance instNormedAddCommGroupPolyTargetSpace (E : Type) [NormedAddCommGroup E] :
    (b : Bool) → NormedAddCommGroup (polyTargetSpace E b)
  | false => inferInstanceAs (NormedAddCommGroup ℝ)
  | true => inferInstanceAs (NormedAddCommGroup E)

instance instInnerProductSpacePolyTargetSpace (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : (b : Bool) → InnerProductSpace ℝ (polyTargetSpace E b)
  | false => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | true => inferInstanceAs (InnerProductSpace ℝ E)

instance (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Bool) : FiniteDimensional ℝ (polyTargetSpace E b) := by
  cases b <;> infer_instance

instance (E : Type) [NormedAddCommGroup E] [CompleteSpace E]
    (b : Bool) : CompleteSpace (polyTargetSpace E b) := by
  cases b <;> infer_instance

private def polyEquivOfEq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b₁ b₂ : Bool} (h : b₁ = b₂) : polyTargetSpace E b₁ ≃ₗᵢ[ℝ] polyTargetSpace E b₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (polyTargetSpace E b₁)

private def polyStep {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (b : Bool) → {j : ℕ} → (IteratedGradient E j →L[ℝ] polyTargetSpace E b) →
      (IteratedGradient E (j + 1) →L[ℝ] polyTargetSpace E (!b))
  | false, _, M => rieszStep M
  | true, _, L => traceStep L

/-- Unified continuous linear contraction `IteratedGradient E k →L[ℝ] PolyTarget E (k + 1)`
agreeing with `oddPolyContraction` at even `k` and `evenPolyContraction` at odd `k`. -/
def polyContraction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (k : ℕ) → IteratedGradient E k →L[ℝ] PolyTarget E (k + 1)
  | 0 => ContinuousLinearMap.id ℝ E
  | k + 1 => polyStep (polyParity (k + 1)) (polyContraction k)

theorem polyContraction_def_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : polyContraction (E := E) 0 = ContinuousLinearMap.id ℝ E := by rfl

@[grind =]
theorem polyContraction_zero_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : IteratedGradient E 0) : polyContraction (E := E) 0 v = v := by rfl

private lemma polyEquivOfEq_polyStep_false {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {j : ℕ} {b : Bool} (hb : b = true)
    (L : IteratedGradient E j →L[ℝ] polyTargetSpace E b) :
    ((polyEquivOfEq (E := E) (show (!b) = false by simp [hb])).toContinuousLinearEquiv
        : polyTargetSpace E (!b) →L[ℝ] ℝ).comp (polyStep b L) =
      traceStep
        (((polyEquivOfEq (E := E) hb).toContinuousLinearEquiv
          : polyTargetSpace E b →L[ℝ] E).comp L) := by
  subst hb; rfl

private lemma polyEquivOfEq_polyStep_true {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {j : ℕ} {b : Bool} (hb : b = false)
    (L : IteratedGradient E j →L[ℝ] polyTargetSpace E b) :
    ((polyEquivOfEq (E := E) (show (!b) = true by simp [hb])).toContinuousLinearEquiv
        : polyTargetSpace E (!b) →L[ℝ] E).comp (polyStep b L) =
      rieszStep
        (((polyEquivOfEq (E := E) hb).toContinuousLinearEquiv
          : polyTargetSpace E b →L[ℝ] ℝ).comp L) := by
  subst hb; rfl

private theorem polyTargetEquiv_polyContraction {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (q : ℕ) :
    ((polyEquivOfEq (E := E) (polyParity_two_mul_add_one q)).toContinuousLinearEquiv
        : PolyTarget E (2 * q + 1) →L[ℝ] E).comp (polyContraction (E := E) (2 * q)) =
      oddPolyContraction q ∧
    ((polyEquivOfEq (E := E) (polyParity_two_mul (q + 1))).toContinuousLinearEquiv
        : PolyTarget E (2 * q + 2) →L[ℝ] ℝ).comp (polyContraction (E := E) (2 * q + 1)) =
      evenPolyContraction q := by
  induction q with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
    have hb : polyParity (2 * q + 2) = false := polyParity_two_mul (q + 1)
    have hstep := polyEquivOfEq_polyStep_true hb (polyContraction (E := E) (2 * q + 1))
    rw [ih.2] at hstep
    have hodd :
        ((polyEquivOfEq (E := E) (polyParity_two_mul_add_one (q + 1))).toContinuousLinearEquiv
            : PolyTarget E (2 * (q + 1) + 1) →L[ℝ] E).comp
            (polyContraction (E := E) (2 * (q + 1))) =
          oddPolyContraction (q + 1) := hstep
    refine ⟨hodd, ?_⟩
    have hb2 : polyParity (2 * (q + 1) + 1) = true := polyParity_two_mul_add_one (q + 1)
    have hstep2 := polyEquivOfEq_polyStep_false hb2 (polyContraction (E := E) (2 * (q + 1)))
    rw [hodd] at hstep2
    exact hstep2

/-- Norm agreement of `polyContraction` at even index `2 * q` with `oddPolyContraction q`. -/
theorem norm_polyContraction_two_mul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (G : IteratedGradient E (2 * q)) :
    ‖polyContraction (E := E) (2 * q) G‖ = ‖oddPolyContraction q G‖ := by
  rw [← (polyEquivOfEq (E := E) (polyParity_two_mul_add_one q)).norm_map
    (polyContraction (2 * q) G)]
  exact congrArg (‖·‖) (DFunLike.congr_fun (polyTargetEquiv_polyContraction (E := E) q).1 G)

/-- Norm agreement of `polyContraction` at odd index `2 * q + 1` with `evenPolyContraction q`. -/
theorem norm_polyContraction_two_mul_add_one {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (q : ℕ) (G : IteratedGradient E (2 * q + 1)) :
    ‖polyContraction (E := E) (2 * q + 1) G‖ = ‖evenPolyContraction q G‖ := by
  rw [← (polyEquivOfEq (E := E) (polyParity_two_mul (q + 1))).norm_map
    (polyContraction (2 * q + 1) G)]
  exact congrArg (‖·‖) (DFunLike.congr_fun (polyTargetEquiv_polyContraction (E := E) q).2 G)

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- Arbitrary-order leading polyharmonic operator `∇^m` on `W^{m,2}_0(Ω)`, landing in
`L²(Ω; PolyTarget (EuclideanSpace ℝ (Fin d)) m)`. At `m = 0` this is the `L²` value map; for
`m = k + 1` it applies `polyContraction k` pointwise to `Wkp.iteratedGradientL k`. -/
def polyharmonicLeadingOpL :
    (m : ℕ) → Wkp0 volume Omega 2 m →L[ℝ]
      Lp (PolyTarget (EuclideanSpace ℝ (Fin d)) m) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Omega : Set _))
  | 0 => (Wkp.valueL 0).comp (wkp0Submodule volume Omega 2 0).toSubmodule.subtypeL
  | k + 1 =>
      ((polyContraction (E := EuclideanSpace ℝ (Fin d)) k).compLpL 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Omega : Set _))).comp
        ((Wkp.iteratedGradientL k).comp
          (wkp0Submodule volume Omega 2 (k + 1)).toSubmodule.subtypeL)

theorem polyharmonicLeadingOpL_def_zero :
    polyharmonicLeadingOpL (Omega := Omega) 0 =
      (Wkp.valueL 0).comp (wkp0Submodule volume Omega 2 0).toSubmodule.subtypeL := by rfl

theorem polyharmonicLeadingOpL_def_succ (k : ℕ) :
    polyharmonicLeadingOpL (Omega := Omega) (k + 1) =
      ((polyContraction (E := EuclideanSpace ℝ (Fin d)) k).compLpL 2
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Omega : Set _))).comp
        ((Wkp.iteratedGradientL k).comp
          (wkp0Submodule volume Omega 2 (k + 1)).toSubmodule.subtypeL) := by rfl

@[grind =] theorem polyharmonicLeadingOpL_zero_apply (u : Wkp0 volume Omega 2 0) :
    polyharmonicLeadingOpL 0 u = Wkp.value 0 (u : Wkp volume Omega 2 0) := by
  rw [polyharmonicLeadingOpL_def_zero, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Wkp.valueL_apply]

/-- Order-`m` polyharmonic Dirichlet energy `‖∇^m u‖²_{L²(Ω)}` on `W^{m,2}_0(Ω)`. -/
def polyharmonicEnergy (m : ℕ) (u : Wkp0 volume Omega 2 m) : ℝ :=
  ‖polyharmonicLeadingOpL m u‖ ^ 2

/-- Squared `L²(Ω)` norm `‖u‖²_{L²(Ω)}` on `W^{m,2}_0(Ω)`. -/
def polyharmonicL2NormSq (m : ℕ) (u : Wkp0 volume Omega 2 m) : ℝ :=
  ‖Wkp.value m (u : Wkp volume Omega 2 m)‖ ^ 2

/-- Order-`m` polyharmonic Rayleigh quotient `‖∇^m u‖²_{L²(Ω)} / ‖u‖²_{L²(Ω)}` on `W^{m,2}_0(Ω)`. -/
def polyharmonicRayleighQuotient (m : ℕ) (u : Wkp0 volume Omega 2 m) : ℝ :=
  polyharmonicEnergy m u / polyharmonicL2NormSq m u

theorem polyharmonicEnergy_def (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    polyharmonicEnergy m u = ‖polyharmonicLeadingOpL m u‖ ^ 2 := by rfl

theorem polyharmonicL2NormSq_def (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    polyharmonicL2NormSq m u = ‖Wkp.value m (u : Wkp volume Omega 2 m)‖ ^ 2 := by rfl

theorem polyharmonicRayleighQuotient_def (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    polyharmonicRayleighQuotient m u = polyharmonicEnergy m u / polyharmonicL2NormSq m u := by rfl

/-- Continuity of `polyharmonicEnergy m` on `W^{m,2}_0(Ω)`. -/
@[continuity, fun_prop]
theorem continuous_polyharmonicEnergy (m : ℕ) :
    Continuous (polyharmonicEnergy (Omega := Omega) m) :=
  (polyharmonicLeadingOpL m).continuous.norm.pow 2

/-- Continuity of `polyharmonicL2NormSq m` on `W^{m,2}_0(Ω)`. -/
@[continuity, fun_prop]
theorem continuous_polyharmonicL2NormSq (m : ℕ) :
    Continuous (polyharmonicL2NormSq (Omega := Omega) m) := by
  change Continuous fun v : Wkp0 volume Omega 2 m ↦ ‖Wkp.value m (v : Wkp volume Omega 2 m)‖ ^ 2
  simp_rw [← Wkp.valueL_apply]
  exact (((Wkp.valueL m).continuous.comp continuous_subtype_val).norm.pow 2)

@[simp, grind =] theorem polyharmonicEnergy_smul (m : ℕ) (c : ℝ) (u : Wkp0 volume Omega 2 m) :
    polyharmonicEnergy m (c • u) = c ^ 2 * polyharmonicEnergy m u := by
  rw [polyharmonicEnergy_def, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← polyharmonicEnergy_def]

@[simp, grind =] theorem polyharmonicL2NormSq_smul (m : ℕ) (c : ℝ) (u : Wkp0 volume Omega 2 m) :
    polyharmonicL2NormSq m (c • u) = c ^ 2 * polyharmonicL2NormSq m u := by
  rw [polyharmonicL2NormSq_def, SetLike.val_smul, Wkp.value_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← polyharmonicL2NormSq_def]

@[simp, grind =] theorem polyharmonicEnergy_zero_right (m : ℕ) :
    polyharmonicEnergy m (0 : Wkp0 volume Omega 2 m) = 0 := by
  simpa using polyharmonicEnergy_smul m 0 (0 : Wkp0 volume Omega 2 m)

@[simp, grind =] theorem polyharmonicL2NormSq_zero_right (m : ℕ) :
    polyharmonicL2NormSq m (0 : Wkp0 volume Omega 2 m) = 0 := by
  simpa using polyharmonicL2NormSq_smul m 0 (0 : Wkp0 volume Omega 2 m)

@[simp, grind =] theorem polyharmonicRayleighQuotient_zero_right (m : ℕ) :
    polyharmonicRayleighQuotient m (0 : Wkp0 volume Omega 2 m) = 0 := by
  simp [polyharmonicRayleighQuotient_def]

@[simp, grind =] theorem polyharmonicEnergy_zero_left (u : Wkp0 volume Omega 2 0) :
    polyharmonicEnergy 0 u = polyharmonicL2NormSq 0 u := by
  rw [polyharmonicEnergy_def, polyharmonicLeadingOpL_zero_apply, ← polyharmonicL2NormSq_def]

theorem polyharmonicRayleighQuotient_smul (m : ℕ) {c : ℝ} (hc : c ≠ 0)
    (u : Wkp0 volume Omega 2 m) :
    polyharmonicRayleighQuotient m (c • u) = polyharmonicRayleighQuotient m u := by
  rw [polyharmonicRayleighQuotient_def, polyharmonicEnergy_smul, polyharmonicL2NormSq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), ← polyharmonicRayleighQuotient_def]

theorem polyharmonicEnergy_nonneg (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    0 ≤ polyharmonicEnergy m u := sq_nonneg _

theorem polyharmonicL2NormSq_nonneg (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    0 ≤ polyharmonicL2NormSq m u := sq_nonneg _

theorem polyharmonicRayleighQuotient_nonneg (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    0 ≤ polyharmonicRayleighQuotient m u :=
  div_nonneg (polyharmonicEnergy_nonneg m u) (polyharmonicL2NormSq_nonneg m u)

/-- The squared `L²(Ω)` norm of `u ∈ W^{m,2}_0(Ω)` is strictly positive if and only if `u ≠ 0`. -/
theorem polyharmonicL2NormSq_pos_iff (m : ℕ) {u : Wkp0 volume Omega 2 m} :
    0 < polyharmonicL2NormSq m u ↔ u ≠ 0 := by
  rw [polyharmonicL2NormSq_def, sq_pos_iff, norm_ne_zero_iff]
  refine ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h (Subtype.ext (Wkp.ext m ?_))⟩ <;>
    rw [h0, Submodule.coe_zero, ← Wkp.valueL_apply m 0, map_zero]

/-- The test-function inclusion `Wkp0.ofTestFunctionₗ` into `W^{m,2}_0(Ω)` is injective. -/
theorem wkp0_ofTestFunctionₗ_injective (m : ℕ) :
    Function.Injective (Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) m) :=
  fun _ _ h ↦ Wkp.ofTestFunctionₗ_injective (mu := volume) (Omega := Omega) (p := 2) m
    (by simpa only [Wkp0.coe_ofTestFunctionₗ] using congrArg Subtype.val h)

end LeadingOperator

/-! ### 3. Test-Function Evaluation, Integration by Parts, and Pointwise Cauchy–Schwarz -/

section TestFunctions

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private lemma tsupport_iteratedLaplacian_subset (r : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (iteratedLaplacian r f) ⊆ tsupport f := by
  intro x hx; by_contra hnot
  exact (notMem_tsupport_iff_eventuallyEq.2
    ((iteratedLaplacian_congr_nhds r (notMem_tsupport_iff_eventuallyEq.1 hnot)).trans
      (by simp))) hx

/-- The `r`-fold iterated Laplacian `Δ^r φ` of a test function `φ ∈ 𝓓(Ω, ℝ)`, bundled in
`𝓓(Ω, ℝ)`. -/
def iteratedLaplacianTestFunction (r : ℕ) (φ : 𝓓(Omega, ℝ)) : 𝓓(Omega, ℝ) :=
  ⟨iteratedLaplacian r (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    φ.contDiff.iteratedLaplacian (WithTop.coe_le_coe.2 le_top),
    φ.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_iteratedLaplacian_subset r _)),
    (tsupport_iteratedLaplacian_subset r _).trans φ.tsupport_subset⟩

theorem iteratedLaplacianTestFunction_def (r : ℕ) (φ : 𝓓(Omega, ℝ)) :
    (iteratedLaplacianTestFunction r φ : EuclideanSpace ℝ (Fin d) → ℝ) =
      iteratedLaplacian r (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by rfl

@[simp, grind =]
theorem iteratedLaplacianTestFunction_apply (r : ℕ) (φ : 𝓓(Omega, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedLaplacianTestFunction r φ x =
      iteratedLaplacian r (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by rfl

private lemma polyharmonicGradSq_eq_zero_of_notMem_tsupport (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport f) :
    polyharmonicGradSq m f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : iteratedLaplacian q f =ᶠ[𝓝 x] 0 :=
      (iteratedLaplacian_congr_nhds q hzero).trans (by simp)
    simp [hq.self_of_nhds]
  · have hq : iteratedLaplacian q f =ᶠ[𝓝 x] 0 :=
      (iteratedLaplacian_congr_nhds q hzero).trans (by simp)
    simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hq).fderiv]

private lemma norm_Lp_sq_eq_integral_norm_sq {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure (EuclideanSpace ℝ (Fin d))} (g : Lp F 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq (g x))

/-- On an embedded test function `φ ∈ 𝓓(Ω, ℝ)`, `polyharmonicL2NormSq` evaluates to
`∫ x, (φ x)²`. -/
theorem polyharmonicL2NormSq_ofTestFunctionₗ (m : ℕ) (φ : 𝓓(Omega, ℝ)) :
    polyharmonicL2NormSq m (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m φ) =
      ∫ x, (φ x) ^ 2 := by
  rw [polyharmonicL2NormSq_def, Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ,
    norm_Lp_sq_eq_integral_norm_sq]
  have hae : (∫ x in (Omega : Set _), ‖testFunctionLp (mu := volume) 2 φ x‖ ^ 2) =
      ∫ x in (Omega : Set _), (φ x) ^ 2 :=
    integral_congr_ae <| (testFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [φ.zero_on_compl hx]]

/-- On an embedded test function `φ ∈ 𝓓(Ω, ℝ)`, `polyharmonicEnergy m` evaluates to
`∫ x, polyharmonicGradSq m φ x`. -/
theorem polyharmonicEnergy_ofTestFunctionₗ (m : ℕ) (φ : 𝓓(Omega, ℝ)) :
    polyharmonicEnergy m (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m φ) =
      ∫ x, polyharmonicGradSq m (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  cases m with
  | zero =>
    rw [polyharmonicEnergy_zero_left, polyharmonicL2NormSq_ofTestFunctionₗ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simpa using (polyharmonicGradSq_two_mul 0 (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).symm)
  | succ k =>
    let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Omega
    let L := polyContraction (E := EuclideanSpace ℝ (Fin d)) k
    have hcomp :
        polyharmonicLeadingOpL (k + 1) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ) =
          (L.compLpL 2 μΩ) (iteratedGradientTestFunctionLp (mu := volume) 2 k φ) := by
      rw [polyharmonicLeadingOpL_def_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Wkp0.coe_ofTestFunctionₗ,
        Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_ofTestFunctionₗ]
    rw [polyharmonicEnergy_def, hcomp, norm_Lp_sq_eq_integral_norm_sq]
    have hae : (∫ x in (Omega : Set _),
        ‖(L.compLpL 2 μΩ) (iteratedGradientTestFunctionLp (mu := volume) 2 k φ) x‖ ^ 2) =
        ∫ x in (Omega : Set _), polyharmonicGradSq (k + 1) (φ : _ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [L.coeFn_compLpL (p := 2) (μ := μΩ)
          (iteratedGradientTestFunctionLp (mu := volume) 2 k φ),
        iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 k φ] with x hx₁ hx₂
      beta_reduce; rw [hx₁, hx₂, iteratedGradientTestFunction_def]
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · dsimp only [L]
        rw [norm_polyContraction_two_mul, oddPolyContraction_iteratedGradientChain φ.contDiff q x,
          polyharmonicGradSq_two_mul_add_one]
      · dsimp only [L]
        rw [norm_polyContraction_two_mul_add_one,
          evenPolyContraction_iteratedGradientChain φ.contDiff q x, Real.norm_eq_abs, sq_abs,
          show 2 * q + 1 + 1 = 2 * (q + 1) by omega, polyharmonicGradSq_two_mul]
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      polyharmonicGradSq_eq_zero_of_notMem_tsupport (k + 1)
        (fun hts ↦ hx (φ.tsupport_subset hts))]

private theorem integral_iteratedLaplacian_mul_comm (q : ℕ) (φ ψ : 𝓓(Omega, ℝ)) :
    ∫ x, iteratedLaplacian q (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ψ x =
      ∫ x, φ x * iteratedLaplacian q (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  induction q generalizing ψ with
  | zero => rfl
  | succ q ih =>
    have hgreen : ∫ x, Δ (iteratedLaplacianTestFunction q φ : _ → ℝ) x * ψ x =
        ∫ x, iteratedLaplacianTestFunction q φ x * Δ (ψ : _ → ℝ) x := by
      simpa only [smul_eq_mul] using
        (ψ.contDiff.contDiffOn.of_le
          (withTop_nat_le_infty 2)).integral_laplacian_smul_eq_integral_smul_laplacian
          (μ := volume) (iteratedLaplacianTestFunction q φ)
    have h1 : (fun x ↦ iteratedLaplacian (q + 1) (φ : _ → ℝ) x * ψ x) =
        fun x ↦ Δ (iteratedLaplacianTestFunction q φ : _ → ℝ) x * ψ x :=
      funext fun x ↦ by rw [iteratedLaplacian_succ, iteratedLaplacianTestFunction_def]
    have h2 : (∫ x, iteratedLaplacianTestFunction q φ x * Δ (ψ : _ → ℝ) x) =
        ∫ x, iteratedLaplacian q (φ : _ → ℝ) x * iteratedLaplacianTestFunction 1 ψ x :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    have h3 : (∫ x, φ x * iteratedLaplacian q (iteratedLaplacianTestFunction 1 ψ : _ → ℝ) x) =
        ∫ x, φ x * iteratedLaplacian (q + 1) (ψ : _ → ℝ) x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [iteratedLaplacianTestFunction_def, iteratedLaplacian_one, ← iteratedLaplacian_succ'])
    rw [h1, hgreen, h2, ih (iteratedLaplacianTestFunction 1 ψ), h3]

/-- **Green / integration-by-parts identity on test functions**:
`polyharmonicEnergy l (ofTestFunctionₗ l φ) = (-1)^l ∫ φ · Δ^l φ`. -/
theorem polyharmonicEnergy_ofTestFunctionₗ_eq_iteratedLaplacian (l : ℕ) (φ : 𝓓(Omega, ℝ)) :
    polyharmonicEnergy l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) =
      (-1 : ℝ) ^ l * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
        iteratedLaplacian l (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [polyharmonicEnergy_ofTestFunctionₗ]
  rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
  · rw [show (-1 : ℝ) ^ (2 * q) = 1 by rw [pow_mul]; norm_num, one_mul]
    have hsq : (∫ x, polyharmonicGradSq (2 * q) (φ : _ → ℝ) x) =
        ∫ x, iteratedLaplacian q (φ : _ → ℝ) x * iteratedLaplacianTestFunction q φ x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [polyharmonicGradSq_two_mul, sq, iteratedLaplacianTestFunction_apply])
    rw [hsq, integral_iteratedLaplacian_mul_comm q φ (iteratedLaplacianTestFunction q φ)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [iteratedLaplacianTestFunction_def, ← iteratedLaplacian_add, two_mul])
  · rw [show (-1 : ℝ) ^ (2 * q + 1) = -1 by rw [pow_add, pow_mul]; norm_num, neg_one_mul]
    let ψ : 𝓓(Omega, ℝ) := iteratedLaplacianTestFunction q φ
    have hibp : ∫ x, Δ (ψ : _ → ℝ) x * ψ x = -∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
      simpa only [smul_eq_mul] using
        (hasWeakFDerivOn_testFunction (μ := volume) ψ).integral_laplacian_smul_eq_neg_integral_inner
          ψ
    have hnorm : (∫ x, polyharmonicGradSq (2 * q + 1) (φ : _ → ℝ) x) =
        ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (ψ : _ → ℝ) x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [ψ]
        rw [polyharmonicGradSq_two_mul_add_one, ← real_inner_self_eq_norm_sq,
          iteratedLaplacianTestFunction_def])
    have hmul : ∫ x, Δ (ψ : _ → ℝ) x * ψ x =
        ∫ x, iteratedLaplacian q (φ : _ → ℝ) x * iteratedLaplacianTestFunction (q + 1) φ x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [ψ]
        rw [mul_comm, iteratedLaplacianTestFunction_apply, iteratedLaplacianTestFunction_apply,
          iteratedLaplacian_succ, iteratedLaplacianTestFunction_def])
    have hneg : ∫ x, ⟪∇ (ψ : _ → ℝ) x, ∇ (ψ : _ → ℝ) x⟫_ℝ = -∫ x, Δ (ψ : _ → ℝ) x * ψ x := by
      linarith
    rw [hnorm, hneg, hmul,
      integral_iteratedLaplacian_mul_comm q φ (iteratedLaplacianTestFunction (q + 1) φ)]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [iteratedLaplacianTestFunction_def, ← iteratedLaplacian_add,
        show q + (q + 1) = 2 * q + 1 by omega])

private theorem integral_mul_sq_le_testFunction (φ ψ : 𝓓(Omega, ℝ)) :
    (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ψ x) ^ 2 ≤
      (∫ x, (φ x) ^ 2) * ∫ x, (ψ x) ^ 2 := by
  have hφ := φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
    φ.hasCompactSupport
  have hψ := ψ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
    ψ.hasCompactSupport
  let u := hφ.toLp (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  let v := hψ.toLp (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hinner : ⟪u, v⟫_ℝ = ∫ x, (φ : _ → ℝ) x * ψ x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx₁ hx₂
    dsimp only [u, v]; rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu : ‖u‖ ^ 2 = ∫ x, (φ x) ^ 2 := (norm_Lp_sq_eq_integral_norm_sq u).trans <|
    integral_congr_ae <| hφ.coeFn_toLp.mono fun x hx ↦ by
      dsimp only [u]; rw [hx, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = ∫ x, (ψ x) ^ 2 := (norm_Lp_sq_eq_integral_norm_sq v).trans <|
    integral_congr_ae <| hψ.coeFn_toLp.mono fun x hx ↦ by
      dsimp only [v]; rw [hx, Real.norm_eq_abs, sq_abs]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs, mul_pow, hinner, hu, hv] at hsq; exact hsq

/-- **Division-free Cauchy–Schwarz inequality for polyharmonic energy on test functions**:
`(E_l(φ))² ≤ ‖φ‖²_{L²} · E_{2l}(φ)`. -/
theorem polyharmonicEnergy_ofTestFunctionₗ_sq_le (l : ℕ) (φ : 𝓓(Omega, ℝ)) :
    (polyharmonicEnergy l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ)) ^ 2 ≤
      polyharmonicL2NormSq l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) *
        polyharmonicEnergy (2 * l) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (2 * l) φ) := by
  rw [polyharmonicEnergy_ofTestFunctionₗ_eq_iteratedLaplacian, mul_pow,
    show ((-1 : ℝ) ^ l) ^ 2 = 1 by rw [← pow_mul, mul_comm]; simp, one_mul,
    polyharmonicL2NormSq_ofTestFunctionₗ, polyharmonicEnergy_ofTestFunctionₗ]
  have hrhs : (∫ x, polyharmonicGradSq (2 * l) (φ : _ → ℝ) x) =
      ∫ x, (iteratedLaplacianTestFunction l φ x) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [polyharmonicGradSq_two_mul, iteratedLaplacianTestFunction_apply])
  rw [hrhs]; exact integral_mul_sq_le_testFunction φ (iteratedLaplacianTestFunction l φ)

/-- **Pointwise Cauchy–Schwarz inequality for polyharmonic Rayleigh quotients on test functions**:
`(R_l(φ))² ≤ R_{2l}(φ)` for every `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem polyharmonicRayleighQuotient_ofTestFunctionₗ_sq_le (l : ℕ) (φ : 𝓓(Omega, ℝ)) :
    (polyharmonicRayleighQuotient l
        (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ)) ^ 2 ≤
      polyharmonicRayleighQuotient (2 * l)
        (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (2 * l) φ) := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hu : Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) l φ ≠ 0 :=
      fun h0 ↦ hφ (wkp0_ofTestFunctionₗ_injective l (h0.trans (map_zero _).symm))
    have hL2_pos := (polyharmonicL2NormSq_pos_iff l).2 hu
    have hL2_eq :
        polyharmonicL2NormSq (2 * l) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (2 * l) φ) =
          polyharmonicL2NormSq l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) := by
      rw [polyharmonicL2NormSq_ofTestFunctionₗ, polyharmonicL2NormSq_ofTestFunctionₗ]
    rw [polyharmonicRayleighQuotient_def, polyharmonicRayleighQuotient_def, hL2_eq, div_pow,
      div_le_div_iff₀ (pow_pos hL2_pos 2) hL2_pos]
    have hmul := mul_le_mul_of_nonneg_right (polyharmonicEnergy_ofTestFunctionₗ_sq_le l φ)
      hL2_pos.le
    linarith [
      show polyharmonicL2NormSq l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) *
            polyharmonicEnergy (2 * l) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (2 * l) φ) *
            polyharmonicL2NormSq l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) =
          polyharmonicEnergy (2 * l) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (2 * l) φ) *
            polyharmonicL2NormSq l (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) l φ) ^ 2 by ring]

private lemma coe_monoCLM_eq {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂) (φ : 𝓓(Omega₁, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓(Omega₂, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) = φ := by
  rw [TestFunction.monoCLM_apply]; simp [hsub]

/-- Zero-extension along `Ω₁ ≤ Ω₂` preserves `polyharmonicL2NormSq`. -/
theorem polyharmonicL2NormSq_extendByZeroₗᵢ {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂) (m : ℕ) (u : Wkp0 volume Omega₁ 2 m) :
    polyharmonicL2NormSq m (Wkp0.extendByZeroₗᵢ hsub m u) = polyharmonicL2NormSq m u := by
  refine (Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := Omega₁) (p := 2) m).induction_on
    u (isClosed_eq ((continuous_polyharmonicL2NormSq m).comp
      (Wkp0.extendByZeroₗᵢ hsub m).continuous) (continuous_polyharmonicL2NormSq m)) fun φ ↦ ?_
  rw [Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, polyharmonicL2NormSq_ofTestFunctionₗ,
    polyharmonicL2NormSq_ofTestFunctionₗ]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [congrFun (coe_monoCLM_eq hsub φ) x])

/-- Zero-extension along `Ω₁ ≤ Ω₂` preserves `polyharmonicEnergy`. -/
theorem polyharmonicEnergy_extendByZeroₗᵢ {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂) (m : ℕ) (u : Wkp0 volume Omega₁ 2 m) :
    polyharmonicEnergy m (Wkp0.extendByZeroₗᵢ hsub m u) = polyharmonicEnergy m u := by
  refine (Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := Omega₁) (p := 2) m).induction_on
    u (isClosed_eq ((continuous_polyharmonicEnergy m).comp
      (Wkp0.extendByZeroₗᵢ hsub m).continuous) (continuous_polyharmonicEnergy m)) fun φ ↦ ?_
  rw [Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, polyharmonicEnergy_ofTestFunctionₗ,
    polyharmonicEnergy_ofTestFunctionₗ, coe_monoCLM_eq hsub φ]

/-- Zero-extension along `Ω₁ ≤ Ω₂` preserves `polyharmonicRayleighQuotient`. -/
theorem polyharmonicRayleighQuotient_extendByZeroₗᵢ
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂) (m : ℕ) (u : Wkp0 volume Omega₁ 2 m) :
    polyharmonicRayleighQuotient m (Wkp0.extendByZeroₗᵢ hsub m u) =
      polyharmonicRayleighQuotient m u := by
  rw [polyharmonicRayleighQuotient_def, polyharmonicEnergy_extendByZeroₗᵢ,
    polyharmonicL2NormSq_extendByZeroₗᵢ, ← polyharmonicRayleighQuotient_def]

end TestFunctions

/-! ### 4. Infinite-Dimensionality of `W^{m,2}_0(Ω)` and Sharp Higher-Order Slab Poincaré -/

section GeometryAndPoincare

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private lemma coe_finsetSum_testFunction {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → 𝓓(Omega, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ s, c j • φ j) x = ∑ j ∈ s, c j * φ j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change c a * φ a x + (∑ j ∈ s, c j • φ j) x = _; rw [ih]

/-- Any nonempty open set `Ω ⊆ ℝ^d` (`d ≥ 1`) supports arbitrarily many linearly independent smooth
compactly supported test functions in `𝓓(Ω, ℝ)`. -/
theorem exists_linearIndependent_testFunction (hd : 1 ≤ d)
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    ∃ φ : Fin n → 𝓓(Omega, ℝ), LinearIndependent ℝ φ := by
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let r : ℝ := ε / (4 * ((n : ℝ) + 1))
  have hr : 0 < r := by positivity
  let center : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ x₀ + ((j : ℝ) * (2 * r)) • e₀
  have hsub (j : Fin n) : closedBall (center j) (r / 2) ⊆ (Omega : Set _) := fun y hy ↦ by
    apply hball; rw [mem_ball]
    have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have hdist0 : dist (center j) x₀ = (j : ℝ) * (2 * r) := by
      simp [center, dist_eq_norm, norm_smul, he₀, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := (dist_triangle y (center j) x₀).trans (add_le_add (mem_closedBall.1 hy) hdist0.le)
    have h2 : (2 * (n : ℝ) + 1) * r < ε := by
      dsimp only [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  let bump (j : Fin n) : ContDiffBump (center j) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : Fin n → 𝓓(Omega, ℝ) := fun j ↦
    ⟨bump j, (bump j).contDiff, (bump j).hasCompactSupport,
      (bump j).tsupport_eq.subset.trans (hsub j)⟩
  refine ⟨φ, Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_⟩
  have heval : (∑ j : Fin n, c j • φ j) (center k) = 0 := by rw [hc]; rfl
  rw [coe_finsetSum_testFunction] at heval
  have hsingle : ∑ j : Fin n, c j * φ j (center k) = c k := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · change c k * bump k (center k) = c k
      rw [(bump k).one_of_mem_closedBall (mem_closedBall_self (by positivity)), mul_one]
    · have hnot : center k ∉ closedBall (center j) (r / 2) := fun hmem ↦ by
        rw [mem_closedBall, dist_eq_norm] at hmem
        have hdiff : center k - center j = (((k : ℝ) - (j : ℝ)) * (2 * r)) • e₀ := by
          dsimp only [center]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
        have hge1 : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
          exact_mod_cast
            (Int.one_le_abs (sub_ne_zero.2 fun h ↦ hjk (Fin.ext (Int.natCast_inj.1 h)).symm) :
              (1 : ℤ) ≤ |(k.1 : ℤ) - (j.1 : ℤ)|)
        rw [hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at hmem
        nlinarith
      change c j * bump j (center k) = 0
      rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hnot ((bump j).tsupport_eq.subset hts),
        mul_zero]
  linarith

/-- **`W^{m,2}_0(Ω)` is infinite-dimensional** for every order `m : ℕ` on any nonempty open set
`Ω ⊆ ℝ^d` with `d ≥ 1`. -/
theorem not_finiteDimensional_wkp0 (hd : 1 ≤ d)
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (m : ℕ) :
    ¬ FiniteDimensional ℝ (Wkp0 volume Omega 2 m) := fun _ ↦ by
  obtain ⟨φ, hli⟩ := exists_linearIndependent_testFunction hd hOmega
    (Module.finrank ℝ (Wkp0 volume Omega 2 m) + 1)
  have hle := (hli.map' (Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) m)
    (LinearMap.ker_eq_bot.2 (wkp0_ofTestFunctionₗ_injective m))).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle; omega

/-- Every nonempty open set `Ω ⊆ ℝ^d` (`d ≥ 1`) makes `W^{m,2}_0(Ω)` nontrivial at every order. -/
theorem nontrivial_wkp0 (hd : 1 ≤ d)
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (m : ℕ) :
    Nontrivial (Wkp0 volume Omega 2 m) := by
  obtain ⟨φ, hli⟩ := exists_linearIndependent_testFunction hd hOmega 1
  have hli' := hli.map' (Wkp0.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) m)
    (LinearMap.ker_eq_bot.2 (wkp0_ofTestFunctionₗ_injective m))
  exact ⟨⟨Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m (φ 0), 0, hli'.ne_zero 0⟩⟩

/-- Canonical linear equivalence `W^{1,2}_0(Ω) ≃ₗ[ℝ] W^{1,2}_0(Ω)` bridging `TauCeti.Wkp0` at
order `1` with `TauCeti.W1p0`. -/
@[expose] def wkp0OneEquiv (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Wkp0 volume Omega 2 1 ≃ₗ[ℝ] W1p0 volume Omega 2 where
  toFun u := ⟨u.1,
    (SetLike.ext_iff.1 (wkp0Submodule_one (mu := volume) (Omega := Omega) (p := 2)) u.1).1 u.2⟩
  invFun u := ⟨u.1,
    (SetLike.ext_iff.1 (wkp0Submodule_one (mu := volume) (Omega := Omega) (p := 2)) u.1).2 u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem coe_wkp0OneEquiv (u : Wkp0 volume Omega 2 1) :
    ((wkp0OneEquiv Omega u : W1p0 volume Omega 2) : W1p volume Omega 2) =
      (u : Wkp volume Omega 2 1) := rfl

theorem coe_wkp0OneEquiv_symm (u : W1p0 volume Omega 2) :
    (((wkp0OneEquiv Omega).symm u : Wkp0 volume Omega 2 1) : Wkp volume Omega 2 1) =
      (u : W1p volume Omega 2) := rfl

/-- Squared `L²(Ω)` norm agreement at order `1` between `polyharmonicL2NormSq 1` and
`dirichletL2NormSq`. -/
theorem polyharmonicL2NormSq_one_eq_dirichletL2NormSq (u : Wkp0 volume Omega 2 1) :
    polyharmonicL2NormSq 1 u = dirichletL2NormSq (wkp0OneEquiv Omega u) := by
  rw [polyharmonicL2NormSq_def, dirichletL2NormSq_def, coe_wkp0OneEquiv, Wkp.value_one u.1]

/-- First-order energy agreement between `polyharmonicEnergy 1` and `dirichletEnergy`. -/
theorem polyharmonicEnergy_one_eq_dirichletEnergy (u : Wkp0 volume Omega 2 1) :
    polyharmonicEnergy 1 u = dirichletEnergy (wkp0OneEquiv Omega u) := by
  refine (Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 1).induction_on
    u (isClosed_eq (continuous_polyharmonicEnergy 1) ?_) fun φ ↦ ?_
  · change Continuous fun v ↦ dirichletEnergy (wkp0OneEquiv Omega v)
    have hfn : (fun v : Wkp0 volume Omega 2 1 ↦ dirichletEnergy (wkp0OneEquiv Omega v)) =
        fun v ↦ ‖(Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := 2) 0) v.1‖ ^ 2 := by
      ext v; rw [dirichletEnergy_def, coe_wkp0OneEquiv, Wkp.iteratedGradientL_apply 0 v.1,
        Wkp.iteratedGradient_zero v.1]
    rw [hfn]; exact (((Wkp.iteratedGradientL 0).continuous.comp continuous_subtype_val).norm.pow 2)
  · rw [polyharmonicEnergy_ofTestFunctionₗ, dirichletEnergy_eq_setIntegral]
    have hval : (wkp0OneEquiv Omega (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ) :
        W1p volume Omega 2) = W1p.ofTestFunctionₗ volume Omega 2 φ :=
      (Wkp0.coe_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 1 φ).trans
        (DFunLike.congr_fun (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Omega) (p := 2)) φ)
    rw [hval, W1p.gradient_ofTestFunctionₗ]
    have hae : (∫ x in (Omega : Set _), ‖gradientTestFunctionLp (mu := volume) 2 φ x‖ ^ 2) =
        ∫ x in (Omega : Set _), polyharmonicGradSq 1 (φ : _ → ℝ) x :=
      integral_congr_ae <| (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx ↦ by
        dsimp only; rw [hx, polyharmonicGradSq_two_mul_add_one 0, iteratedLaplacian_zero]
    rw [hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      polyharmonicGradSq_eq_zero_of_notMem_tsupport 1 (fun hts ↦ hx (φ.tsupport_subset hts))]

/-- Rayleigh quotient agreement at order `1` between `polyharmonicRayleighQuotient 1` and
`dirichletRayleighQuotient`. -/
theorem polyharmonicRayleighQuotient_one_eq_dirichletRayleighQuotient
    (u : Wkp0 volume Omega 2 1) :
    polyharmonicRayleighQuotient 1 u = dirichletRayleighQuotient (wkp0OneEquiv Omega u) :=
  (polyharmonicRayleighQuotient_def 1 u).trans
    ((congrArg₂ (· / ·) (polyharmonicEnergy_one_eq_dirichletEnergy u)
      (polyharmonicL2NormSq_one_eq_dirichletL2NormSq u)).trans
      (dirichletRayleighQuotient_def (wkp0OneEquiv Omega u)).symm)

/-- **Sharp higher-order slab Poincaré inequality on `W^{m,2}_0(Ω)`**: if `Ω` lies inside the slab
`{x | a < x i < b}` (`a < b`), then `((π / (b - a))²)^m ‖u‖²_{L²} ≤ ‖∇^m u‖²_{L²}` for every
`m : ℕ` and `u ∈ W^{m,2}_0(Ω)`. -/
theorem slab_poincare_polyharmonicEnergy {i : Fin d} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), x i ∈ Set.Ioo a b)
    (m : ℕ) (u : Wkp0 volume Omega 2 m) :
    ((Real.pi / (b - a)) ^ 2) ^ m * polyharmonicL2NormSq m u ≤ polyharmonicEnergy m u := by
  let c : ℝ := (Real.pi / (b - a)) ^ 2
  have hc_nn : 0 ≤ c := sq_nonneg _
  have hstep1 (ψ : 𝓓(Omega, ℝ)) :
      c * (∫ x, (ψ x) ^ 2) ≤
        polyharmonicEnergy 1 (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) := by
    rw [← polyharmonicL2NormSq_ofTestFunctionₗ 1 ψ,
      polyharmonicL2NormSq_one_eq_dirichletL2NormSq, polyharmonicEnergy_one_eq_dirichletEnergy]
    exact sharp_slab_poincare_w1p0_energy hab hslab _
  have hstep2 (ψ : 𝓓(Omega, ℝ)) :
      c ^ 2 * (∫ x, (ψ x) ^ 2) ≤ ∫ x, (Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    by_cases h0 : ∫ x, (ψ x) ^ 2 = 0
    · rw [h0, mul_zero]; exact integral_nonneg fun _ ↦ sq_nonneg _
    · have hpos : 0 < ∫ x, (ψ x) ^ 2 :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
      have hcs := polyharmonicEnergy_ofTestFunctionₗ_sq_le 1 ψ
      rw [polyharmonicL2NormSq_ofTestFunctionₗ 1 ψ,
        polyharmonicEnergy_ofTestFunctionₗ (2 * 1) ψ] at hcs
      have he2 : (∫ x, polyharmonicGradSq (2 * 1) (ψ : _ → ℝ) x) =
          ∫ x, (Δ (ψ : _ → ℝ) x) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simpa using polyharmonicGradSq_two_mul 1 (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x)
      rw [he2] at hcs
      have hcomb := (pow_le_pow_left₀ (mul_nonneg hc_nn hpos.le) (hstep1 ψ) 2).trans hcs
      rw [mul_pow, sq (∫ x, (ψ x) ^ 2), ← mul_assoc] at hcomb
      exact le_of_mul_le_mul_right (by linarith) hpos
  have htest : ∀ (n : ℕ) (ψ : 𝓓(Omega, ℝ)),
      c ^ n * polyharmonicL2NormSq n (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) n ψ) ≤
        polyharmonicEnergy n (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) n ψ) := by
    intro n; induction n using Nat.twoStepInduction with
    | zero => intro ψ; simp
    | one => intro ψ; rw [pow_one, polyharmonicL2NormSq_ofTestFunctionₗ]; exact hstep1 ψ
    | more n ih _ =>
      intro ψ
      have hshift :
          polyharmonicEnergy (n + 2) (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) (n + 2) ψ) =
            polyharmonicEnergy n (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) n
              (iteratedLaplacianTestFunction 1 ψ)) := by
        rw [polyharmonicEnergy_ofTestFunctionₗ, polyharmonicEnergy_ofTestFunctionₗ]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce; rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
        · rw [show 2 * q + 2 = 2 * (q + 1) by omega, polyharmonicGradSq_two_mul,
            polyharmonicGradSq_two_mul, iteratedLaplacianTestFunction_def, iteratedLaplacian_one,
            iteratedLaplacian_succ']
        · rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
            polyharmonicGradSq_two_mul_add_one, polyharmonicGradSq_two_mul_add_one,
            iteratedLaplacianTestFunction_def, iteratedLaplacian_one,
            iteratedLaplacian_succ' q (ψ : _ → ℝ)]
      have hih := ih (iteratedLaplacianTestFunction 1 ψ)
      rw [polyharmonicL2NormSq_ofTestFunctionₗ, ← hshift] at hih
      have hl2 : (∫ x, (iteratedLaplacianTestFunction 1 ψ x) ^ 2) =
          ∫ x, (Δ (ψ : _ → ℝ) x) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
      rw [hl2] at hih; rw [polyharmonicL2NormSq_ofTestFunctionₗ, pow_add]
      have hmul : c ^ n * c ^ 2 * ∫ x, (ψ x) ^ 2 ≤ c ^ n * ∫ x, (Δ (ψ : _ → ℝ) x) ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hstep2 ψ) (pow_nonneg hc_nn n)
      exact hmul.trans hih
  exact (Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) m).induction_on
    u (isClosed_le (continuous_const.mul (continuous_polyharmonicL2NormSq m))
      (continuous_polyharmonicEnergy m)) (htest m)

/-- Non-vacuity witness: `W^{m,2}_0((0, 1))` is nontrivial at every Sobolev order `m : ℕ`. -/
theorem nontrivial_wkp0_intervalDomain_zero_one (m : ℕ) :
    Nontrivial (Wkp0 volume (intervalDomain 0 1) 2 m) :=
  nontrivial_wkp0 le_rfl (nonempty_intervalDomain_iff.2 zero_lt_one) m

/-- Non-vacuity witness: `W^{m,2}_0((0, 1))` is infinite-dimensional at every Sobolev order. -/
theorem not_finiteDimensional_wkp0_intervalDomain_zero_one (m : ℕ) :
    ¬ FiniteDimensional ℝ (Wkp0 volume (intervalDomain 0 1) 2 m) :=
  not_finiteDimensional_wkp0 le_rfl (nonempty_intervalDomain_iff.2 zero_lt_one) m

end GeometryAndPoincare
end TauCeti.PDE
