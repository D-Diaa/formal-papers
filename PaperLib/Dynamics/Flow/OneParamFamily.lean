module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorField.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# One-Parameter Families of Vector Fields and Classical 3D Systems

This module develops basic constructions for one-parameter families of vector fields on smooth
manifolds and real normed spaces, together with two classical three-dimensional autonomous vector
fields on `Fin 3 → ℝ`.

Given a smooth manifold `M`, a parameter manifold `P`, and a family of vector fields
`F : P → (x : M) → TangentSpace I_M x`, the laminar lift `Dynamics.laminarVectorField F` is the
vector field on `M × P` whose `M`-component at `(x, λ)` is `F λ x` and whose `P`-component
vanishes. Adding a state perturbation `V` and a parameter drift `drift` produces the perturbed
product vector field `Dynamics.driftPerturbedVectorField F V drift`.

On real normed spaces, integral curves of the laminar lift remain on constant parameter slices,
and along a drift-perturbed trajectory any differentiable energy functional conserved by the
unperturbed family changes at the rate given by pairing its Fréchet derivative with the state
perturbation `V`.

The module also records the classical Rössler and Michelson vector fields on `Fin 3 → ℝ`,
including their smoothness, equilibria, trace of the Fréchet derivative, and vanishing divergence
of the Michelson field. All results are proved under standard Lean axioms.

## Main definitions

* `Dynamics.laminarVectorField`: horizontal lift `p ↦ (F p.2 p.1, 0)` of a one-parameter family
  of vector fields to `M × P`.
* `Dynamics.driftPerturbedVectorField`: perturbed product vector field
  `p ↦ (F p.2 p.1 + V p, drift p)` on `M × P`.
* `Dynamics.oneParamFixedSet`: equilibrium locus `{p : M × P | F p.2 p.1 = 0}`.
* `Dynamics.rosslerField`: classical three-dimensional Rössler vector field on `Fin 3 → ℝ`.
* `Dynamics.michelsonField`: classical three-dimensional Michelson vector field on `Fin 3 → ℝ`.

## Main results

* `Dynamics.contMDiff_laminarVectorField`, `Dynamics.contMDiff_driftPerturbedVectorField`:
  manifold `C^n` regularity of laminar and drift-perturbed vector fields.
* `Dynamics.contDiff_laminarVectorField`, `Dynamics.contDiff_driftPerturbedVectorField`:
  normed-space `C^n` regularity of laminar and drift-perturbed vector fields.
* `Dynamics.param_const_of_isIntegralCurve_laminar`: integral curves of a laminar vector field
  preserve the parameter coordinate.
* `Dynamics.hasDerivAt_energy_along_drift`: energy-transition derivative identity along a
  drift-perturbed trajectory.
* `Dynamics.rosslerField_trace_fderiv`, `Dynamics.michelsonField_eq_zero_iff`,
  `Dynamics.michelsonField_divergence_zero`: analytic properties of the Rössler and Michelson
  fields.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace Dynamics

/-! ### One-parameter vector field families on smooth manifolds -/

section FixedSet

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {P : Type*}

/-- The equilibrium locus of a one-parameter family of vector fields `F` in `M × P`. -/
def oneParamFixedSet (F : P → (x : M) → TangentSpace I_M x) : Set (M × P) :=
  {p | F p.2 p.1 = 0}

/-- Definitional equality for `Dynamics.oneParamFixedSet`. -/
theorem oneParamFixedSet_def (F : P → (x : M) → TangentSpace I_M x) :
    oneParamFixedSet F = {p | F p.2 p.1 = 0} :=
  (rfl)

/-- Membership characterization for `Dynamics.oneParamFixedSet`. -/
@[simp]
theorem mem_oneParamFixedSet_iff (F : P → (x : M) → TangentSpace I_M x) (p : M × P) :
    p ∈ oneParamFixedSet F ↔ F p.2 p.1 = 0 :=
  Iff.rfl

end FixedSet

section ManifoldFamily

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P]

/-- The laminar (horizontal) lift of a one-parameter family of vector fields
`F : P → (x : M) → TangentSpace I_M x` to the product manifold `M × P`, sending `p` to
`(F p.2 p.1, 0)`. -/
def laminarVectorField (F : P → (x : M) → TangentSpace I_M x) :
    (p : M × P) → TangentSpace (I_M.prod I_P) p :=
  fun p ↦ (F p.2 p.1, (0 : TangentSpace I_P p.2))

/-- Definitional equality for `Dynamics.laminarVectorField`. -/
theorem laminarVectorField_def (F : P → (x : M) → TangentSpace I_M x) :
    laminarVectorField (I_P := I_P) F =
      fun p ↦ (F p.2 p.1, (0 : TangentSpace I_P p.2)) :=
  (rfl)

/-- First component of `Dynamics.laminarVectorField`. -/
@[simp]
theorem laminarVectorField_fst (F : P → (x : M) → TangentSpace I_M x) (p : M × P) :
    (laminarVectorField (I_P := I_P) F p).1 = F p.2 p.1 :=
  (rfl)

/-- Second component of `Dynamics.laminarVectorField`. -/
@[simp]
theorem laminarVectorField_snd (F : P → (x : M) → TangentSpace I_M x) (p : M × P) :
    (laminarVectorField (I_P := I_P) F p).2 = (0 : TangentSpace I_P p.2) :=
  (rfl)

/-- A laminar vector field vanishes at `p` if and only if the slice field `F p.2` vanishes
at `p.1`. -/
@[simp]
theorem laminarVectorField_eq_zero_iff (F : P → (x : M) → TangentSpace I_M x) (p : M × P) :
    laminarVectorField (I_P := I_P) F p = 0 ↔ F p.2 p.1 = 0 := by
  change (F p.2 p.1, (0 : TangentSpace I_P p.2)) = (0, 0) ↔ F p.2 p.1 = 0
  simp

/-- A point belongs to `Dynamics.oneParamFixedSet F` if and only if the laminar lift vanishes
at that point. -/
theorem mem_oneParamFixedSet_iff_laminar_eq_zero (F : P → (x : M) → TangentSpace I_M x)
    (p : M × P) :
    p ∈ oneParamFixedSet F ↔ laminarVectorField (I_P := I_P) F p = 0 :=
  (laminarVectorField_eq_zero_iff (I_P := I_P) F p).symm

/-- The drift-perturbed vector field on `M × P` associated to a one-parameter family `F`,
a state-direction perturbation `V`, and a parameter-direction drift `drift`. -/
def driftPerturbedVectorField (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2) :
    (p : M × P) → TangentSpace (I_M.prod I_P) p :=
  fun p ↦ (F p.2 p.1 + V p, drift p)

/-- Definitional equality for `Dynamics.driftPerturbedVectorField`. -/
theorem driftPerturbedVectorField_def (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2) :
    driftPerturbedVectorField F V drift = fun p ↦ (F p.2 p.1 + V p, drift p) :=
  (rfl)

/-- First component of `Dynamics.driftPerturbedVectorField`. -/
@[simp]
theorem driftPerturbedVectorField_fst (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2) (p : M × P) :
    (driftPerturbedVectorField F V drift p).1 = F p.2 p.1 + V p :=
  (rfl)

/-- Second component of `Dynamics.driftPerturbedVectorField`. -/
@[simp]
theorem driftPerturbedVectorField_snd (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2) (p : M × P) :
    (driftPerturbedVectorField F V drift p).2 = drift p :=
  (rfl)

/-- Setting both the state perturbation and parameter drift to zero recovers
`Dynamics.laminarVectorField`. -/
@[simp]
theorem driftPerturbedVectorField_zero (F : P → (x : M) → TangentSpace I_M x) :
    driftPerturbedVectorField F 0 (0 : (p : M × P) → TangentSpace I_P p.2) =
      laminarVectorField F := by
  funext p
  change (F p.2 p.1 + 0, (0 : TangentSpace I_P p.2)) = (F p.2 p.1, 0)
  simp

/-- At any point where both `V` and `drift` vanish, `Dynamics.driftPerturbedVectorField` agrees
with `Dynamics.laminarVectorField`. -/
theorem driftPerturbedVectorField_eq_laminar_of_eq_zero
    (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2)
    {p : M × P} (hV : V p = 0) (hd : drift p = 0) :
    driftPerturbedVectorField F V drift p = laminarVectorField F p := by
  change (F p.2 p.1 + V p, drift p) = (F p.2 p.1, 0)
  simp [hV, hd]

/-- Characterization of the zeros of `Dynamics.driftPerturbedVectorField`. -/
theorem driftPerturbedVectorField_eq_zero_iff
    (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2) (p : M × P) :
    driftPerturbedVectorField F V drift p = 0 ↔ F p.2 p.1 + V p = 0 ∧ drift p = 0 := by
  change (F p.2 p.1 + V p, drift p) = (0, 0) ↔ F p.2 p.1 + V p = 0 ∧ drift p = 0
  exact Prod.mk_eq_zero

/-- Outside the union of the supports of `V` and `drift`, `Dynamics.driftPerturbedVectorField`
agrees with `Dynamics.laminarVectorField`. -/
theorem driftPerturbedVectorField_eq_laminar_of_notMem_support
    (F : P → (x : M) → TangentSpace I_M x)
    (V : (p : M × P) → TangentSpace I_M p.1)
    (drift : (p : M × P) → TangentSpace I_P p.2)
    {p : M × P} (hp : p ∉ Function.support V ∪ Function.support drift) :
    driftPerturbedVectorField F V drift p = laminarVectorField F p := by
  simp only [Set.mem_union, not_or] at hp
  exact driftPerturbedVectorField_eq_laminar_of_eq_zero F V drift
    (Function.notMem_support.mp hp.1) (Function.notMem_support.mp hp.2)

section ManifoldRegularity

variable [IsManifold I_M 1 M] [IsManifold I_P 1 P]

/-- The laminar lift of a `C^n` one-parameter family of vector fields is a `C^n` vector field
on `M × P`. -/
theorem contMDiff_laminarVectorField {n : ℕ∞ω}
    {F : P → (x : M) → TangentSpace I_M x}
    (hF : ContMDiff (I_M.prod I_P) I_M.tangent n
      (fun p : M × P ↦ (⟨p.1, F p.2 p.1⟩ : TangentBundle I_M M))) :
    ContMDiff (I_M.prod I_P) (I_M.prod I_P).tangent n
      (T% (laminarVectorField (I_P := I_P) F)) := by
  have hzero : ContMDiff (I_M.prod I_P) I_P.tangent n
      (fun p : M × P ↦ (⟨p.2, (0 : TangentSpace I_P p.2)⟩ : TangentBundle I_P P)) := by
    have h0 : ContMDiff I_P I_P.tangent n
        (fun y : P ↦ (⟨y, (0 : TangentSpace I_P y)⟩ : TangentBundle I_P P)) :=
      contMDiff_zeroSection ℝ (TangentSpace I_P)
    exact h0.comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm
      (I := I_M) (M := M) (I' := I_P) (M' := P)).comp (hF.prodMk hzero)

/-- A drift-perturbed vector field on `M × P` is `C^n` whenever the base family `F`, the state
perturbation `V`, and the parameter drift `drift` are `C^n` as maps into the factor tangent
bundles. -/
theorem contMDiff_driftPerturbedVectorField {n : ℕ∞ω}
    {F : P → (x : M) → TangentSpace I_M x}
    {V : (p : M × P) → TangentSpace I_M p.1}
    {drift : (p : M × P) → TangentSpace I_P p.2}
    (hF : ContMDiff (I_M.prod I_P) I_M.tangent n
      (fun p : M × P ↦ (⟨p.1, F p.2 p.1⟩ : TangentBundle I_M M)))
    (hV : ContMDiff (I_M.prod I_P) I_M.tangent n
      (fun p : M × P ↦ (⟨p.1, V p⟩ : TangentBundle I_M M)))
    (hdrift : ContMDiff (I_M.prod I_P) I_P.tangent n
      (fun p : M × P ↦ (⟨p.2, drift p⟩ : TangentBundle I_P P))) :
    ContMDiff (I_M.prod I_P) (I_M.prod I_P).tangent n
      (T% (driftPerturbedVectorField F V drift)) := by
  have hsum : ContMDiff (I_M.prod I_P) I_M.tangent n
      (fun p : M × P ↦ (⟨p.1, F p.2 p.1 + V p⟩ : TangentBundle I_M M)) :=
    hF.add_sectionAlong hV
  exact (contMDiff_equivTangentBundleProd_symm
      (I := I_M) (M := M) (I' := I_P) (M' := P)).comp (hsum.prodMk hdrift)

end ManifoldRegularity

end ManifoldFamily

/-! ### Normed-space regularity, integral curves, and energy transitions -/

section NormedFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- On real normed spaces, the laminar lift of a jointly `C^n` family is `C^n`. -/
theorem contDiff_laminarVectorField {n : WithTop ℕ∞}
    {F : Λ → E → E} (hF : ContDiff ℝ n (fun p : E × Λ ↦ F p.2 p.1)) :
    ContDiff ℝ n (laminarVectorField (I_M := 𝓘(ℝ, E)) (I_P := 𝓘(ℝ, Λ)) F) :=
  show ContDiff ℝ n (fun p : E × Λ ↦ (F p.2 p.1, (0 : Λ))) from
    hF.prodMk contDiff_const

/-- On real normed spaces, a drift-perturbed vector field is `C^n` whenever `F`, `V`, and
`drift` are `C^n`. -/
theorem contDiff_driftPerturbedVectorField {n : WithTop ℕ∞}
    {F : Λ → E → E} {V : E × Λ → E} {drift : E × Λ → Λ}
    (hF : ContDiff ℝ n (fun p : E × Λ ↦ F p.2 p.1))
    (hV : ContDiff ℝ n V) (hdrift : ContDiff ℝ n drift) :
    ContDiff ℝ n
      (driftPerturbedVectorField (I_M := 𝓘(ℝ, E)) (I_P := 𝓘(ℝ, Λ)) F V drift) :=
  show ContDiff ℝ n (fun p : E × Λ ↦ (F p.2 p.1 + V p, drift p)) from
    (hF.add hV).prodMk hdrift

/-- Any integral curve of the laminar vector field `(x, λ) ↦ (F λ x, 0)` on `E × Λ` remains on
a single constant parameter slice. -/
theorem param_const_of_isIntegralCurve_laminar
    {F : Λ → E → E} {γ : ℝ → E × Λ}
    (hγ : ∀ t, HasDerivAt γ (F (γ t).2 (γ t).1, (0 : Λ)) t) :
    ∀ t, (γ t).2 = (γ 0).2 := by
  have h2 : ∀ t, HasDerivAt (fun r ↦ (γ r).2) (0 : Λ) t :=
    fun t ↦ (hγ t).snd
  have hdiff : Differentiable ℝ (fun r ↦ (γ r).2) :=
    fun t ↦ (h2 t).differentiableAt
  have hderiv : ∀ t, deriv (fun r ↦ (γ r).2) t = 0 :=
    fun t ↦ (h2 t).deriv
  intro t
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

end NormedFamily

section EnergyTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Type*}

/-- Energy-transition derivative identity: if an energy functional `E_fn` has Fréchet derivative
`dE` at `s t` annihilating the unperturbed vector field `F (τ t) (s t)`, then along a perturbed
trajectory with velocity `F (τ t) (s t) + V (s t, τ t)` the instantaneous rate of change of
`E_fn ∘ s` equals `dE (V (s t, τ t))`. -/
theorem hasDerivAt_energy_along_drift
    {F : Λ → E → E} {V : E × Λ → E} {E_fn : E → ℝ} {dE : E →L[ℝ] ℝ}
    {s : ℝ → E} {τ : ℝ → Λ} {t : ℝ}
    (hE : HasFDerivAt E_fn dE (s t))
    (hcons : dE (F (τ t) (s t)) = 0)
    (hs : HasDerivAt s (F (τ t) (s t) + V (s t, τ t)) t) :
    HasDerivAt (fun r ↦ E_fn (s r)) (dE (V (s t, τ t))) t := by
  have h := hE.comp_hasDerivAt t hs
  rw [map_add, hcons, zero_add] at h
  exact h

/-- Derivative value form of `Dynamics.hasDerivAt_energy_along_drift`. -/
theorem deriv_energy_along_drift
    {F : Λ → E → E} {V : E × Λ → E} {E_fn : E → ℝ} {dE : E →L[ℝ] ℝ}
    {s : ℝ → E} {τ : ℝ → Λ} {t : ℝ}
    (hE : HasFDerivAt E_fn dE (s t))
    (hcons : dE (F (τ t) (s t)) = 0)
    (hs : HasDerivAt s (F (τ t) (s t) + V (s t, τ t)) t) :
    deriv (fun r ↦ E_fn (s r)) t = dE (V (s t, τ t)) :=
  (hasDerivAt_energy_along_drift hE hcons hs).deriv

end EnergyTransition

/-! ### Classical 3D Rössler and Michelson vector fields -/

section Classical3DFields

/-- Classical three-dimensional Rössler vector field on `Fin 3 → ℝ`:
`u ↦ ![-u 1 - u 2, u 0 + a * u 1, b + u 2 * (u 0 - c)]`. -/
def rosslerField (a b c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-u 1 - u 2, u 0 + a * u 1, b + u 2 * (u 0 - c)]

/-- Definitional equality for `Dynamics.rosslerField`. -/
theorem rosslerField_def (a b c : ℝ) (u : Fin 3 → ℝ) :
    rosslerField a b c u = ![-u 1 - u 2, u 0 + a * u 1, b + u 2 * (u 0 - c)] :=
  (rfl)

/-- Coordinate `0` of `Dynamics.rosslerField`. -/
@[simp, grind =]
theorem rosslerField_apply_zero (a b c : ℝ) (u : Fin 3 → ℝ) :
    rosslerField a b c u 0 = -u 1 - u 2 :=
  (rfl)

/-- Coordinate `1` of `Dynamics.rosslerField`. -/
@[simp, grind =]
theorem rosslerField_apply_one (a b c : ℝ) (u : Fin 3 → ℝ) :
    rosslerField a b c u 1 = u 0 + a * u 1 :=
  (rfl)

/-- Coordinate `2` of `Dynamics.rosslerField`. -/
@[simp, grind =]
theorem rosslerField_apply_two (a b c : ℝ) (u : Fin 3 → ℝ) :
    rosslerField a b c u 2 = b + u 2 * (u 0 - c) :=
  (rfl)

/-- The Rössler vector field is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_rosslerField (a b c : ℝ) : ContDiff ℝ ⊤ (rosslerField a b c) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).neg.sub
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1))
  · exact contDiff_const.add
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).mul
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).sub contDiff_const))

/-- The trace of the Fréchet derivative of `Dynamics.rosslerField a b c` at `u` equals
`a + u 0 - c`. -/
theorem rosslerField_trace_fderiv (a b c : ℝ) (u : Fin 3 → ℝ) :
    ∑ i : Fin 3, fderiv ℝ (rosslerField a b c) u (Pi.single i 1) i = a + u 0 - c := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerField a b c y 0) (-p 1 - p 2) u :=
    (hasFDerivAt_apply (1 : Fin 3) u).neg.sub (hasFDerivAt_apply (2 : Fin 3) u)
  have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerField a b c y 1) (p 0 + a • p 1) u :=
    (hasFDerivAt_apply (0 : Fin 3) u).add ((hasFDerivAt_apply (1 : Fin 3) u).const_mul a)
  have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ rosslerField a b c y 2)
      (u 2 • p 0 + (u 0 - c) • p 2) u := by
    have hmul := (hasFDerivAt_apply (2 : Fin 3) u).mul
      ((hasFDerivAt_apply (0 : Fin 3) u).sub (hasFDerivAt_const (𝕜 := ℝ) c u))
    simpa [sub_zero, add_comm] using hmul.const_add b
  have hf : HasFDerivAt (rosslerField a b c)
      (ContinuousLinearMap.pi ![-p 1 - p 2, p 0 + a • p 1, u 2 • p 0 + (u 0 - c) • p 2]) u := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  rw [Fin.sum_univ_three, hf.fderiv]
  simp [p]
  ring

/-- Classical three-dimensional Michelson vector field on `Fin 3 → ℝ`:
`u ↦ ![u 1, u 2, c ^ 2 - u 1 - u 0 ^ 2 / 2]`. -/
def michelsonField (c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 2, c ^ 2 - u 1 - u 0 ^ 2 / 2]

/-- Definitional equality for `Dynamics.michelsonField`. -/
theorem michelsonField_def (c : ℝ) (u : Fin 3 → ℝ) :
    michelsonField c u = ![u 1, u 2, c ^ 2 - u 1 - u 0 ^ 2 / 2] :=
  (rfl)

/-- Coordinate `0` of `Dynamics.michelsonField`. -/
@[simp, grind =]
theorem michelsonField_apply_zero (c : ℝ) (u : Fin 3 → ℝ) :
    michelsonField c u 0 = u 1 :=
  (rfl)

/-- Coordinate `1` of `Dynamics.michelsonField`. -/
@[simp, grind =]
theorem michelsonField_apply_one (c : ℝ) (u : Fin 3 → ℝ) :
    michelsonField c u 1 = u 2 :=
  (rfl)

/-- Coordinate `2` of `Dynamics.michelsonField`. -/
@[simp, grind =]
theorem michelsonField_apply_two (c : ℝ) (u : Fin 3 → ℝ) :
    michelsonField c u 2 = c ^ 2 - u 1 - u 0 ^ 2 / 2 :=
  (rfl)

/-- The Michelson vector field is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_michelsonField (c : ℝ) : ContDiff ℝ ⊤ (michelsonField c) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
  · exact (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)).sub
      (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 2).div_const 2)

/-- Characterization of the equilibria of `Dynamics.michelsonField`. -/
theorem michelsonField_eq_zero_iff (c : ℝ) (u : Fin 3 → ℝ) :
    michelsonField c u = 0 ↔ u 1 = 0 ∧ u 2 = 0 ∧ u 0 ^ 2 = 2 * c ^ 2 := by
  constructor
  · intro h
    have h0 : u 1 = 0 := by simpa using congrFun h 0
    have h1 : u 2 = 0 := by simpa using congrFun h 1
    have h2 : c ^ 2 - u 1 - u 0 ^ 2 / 2 = 0 := by simpa using congrFun h 2
    refine ⟨h0, h1, ?_⟩
    linarith
  · rintro ⟨h1, h2, h0⟩
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · change c ^ 2 - u 1 - u 0 ^ 2 / 2 = 0
      linarith

/-- The Michelson vector field is divergence-free: the sum of its three diagonal coordinate
partial derivatives vanishes identically. -/
theorem michelsonField_divergence_zero (c : ℝ) (u : Fin 3 → ℝ) :
    deriv (fun s : ℝ ↦ michelsonField c (Function.update u 0 s) 0) (u 0) +
      deriv (fun s : ℝ ↦ michelsonField c (Function.update u 1 s) 1) (u 1) +
      deriv (fun s : ℝ ↦ michelsonField c (Function.update u 2 s) 2) (u 2) = 0 := by
  have h0 : (fun s : ℝ ↦ michelsonField c (Function.update u 0 s) 0) = fun _ ↦ u 1 := by
    funext s
    simp [michelsonField_apply_zero]
  have h1 : (fun s : ℝ ↦ michelsonField c (Function.update u 1 s) 1) = fun _ ↦ u 2 := by
    funext s
    simp [michelsonField_apply_one]
  have h2 : (fun s : ℝ ↦ michelsonField c (Function.update u 2 s) 2) =
      fun _ ↦ c ^ 2 - u 1 - u 0 ^ 2 / 2 := by
    funext s
    simp [michelsonField_apply_two]
  rw [h0, h1, h2, deriv_const, deriv_const, deriv_const]
  ring

end Classical3DFields

/-! ### Compiled positive and negative witnesses -/

section Witnesses

/-- Positive witness: `driftPerturbedVectorField` agrees with `laminarVectorField` at `(0, 0)`
where both the state perturbation and parameter drift vanish. -/
theorem driftPerturbedVectorField_eq_laminar_witness :
    driftPerturbedVectorField (I_M := 𝓘(ℝ, ℝ)) (I_P := 𝓘(ℝ, ℝ))
      (fun (μ : ℝ) (x : ℝ) ↦ x + μ) (fun _ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.2) (0, 0) =
      laminarVectorField (I_M := 𝓘(ℝ, ℝ)) (I_P := 𝓘(ℝ, ℝ))
        (fun (μ : ℝ) (x : ℝ) ↦ x + μ) (0, 0) :=
  driftPerturbedVectorField_eq_laminar_of_eq_zero _ _ _ rfl rfl

/-- Negative witness: `driftPerturbedVectorField` differs from `laminarVectorField` at `(0, 1)`
where the parameter drift is nonzero. -/
theorem driftPerturbedVectorField_ne_laminar_witness :
    driftPerturbedVectorField (I_M := 𝓘(ℝ, ℝ)) (I_P := 𝓘(ℝ, ℝ))
      (fun (μ : ℝ) (x : ℝ) ↦ x + μ) (fun _ ↦ (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.2) (0, 1) ≠
      laminarVectorField (I_M := 𝓘(ℝ, ℝ)) (I_P := 𝓘(ℝ, ℝ))
        (fun (μ : ℝ) (x : ℝ) ↦ x + μ) (0, 1) := by
  intro h
  have hsnd : (1 : ℝ) = 0 := congrArg Prod.snd h
  exact one_ne_zero hsnd

/-- Positive witness: `(√2, 0, 0)` is an equilibrium of `michelsonField 1`. -/
theorem michelsonField_one_eq_zero_witness :
    michelsonField 1 ![Real.sqrt 2, 0, 0] = 0 := by
  rw [michelsonField_eq_zero_iff]
  refine ⟨rfl, rfl, ?_⟩
  change Real.sqrt 2 ^ 2 = 2 * 1 ^ 2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Negative witness: `(0, 0, 0)` is not an equilibrium of `michelsonField 1`. -/
theorem michelsonField_one_ne_zero_witness :
    michelsonField 1 ![0, 0, 0] ≠ 0 := by
  intro h
  rw [michelsonField_eq_zero_iff] at h
  have h0 : (0 : ℝ) ^ 2 = 2 * 1 ^ 2 := h.2.2
  norm_num at h0

/-- Positive witness: `(0, 0, 0)` is an equilibrium of `rosslerField a 0 c`. -/
theorem rosslerField_zero_eq_zero_witness (a c : ℝ) :
    rosslerField a 0 c ![0, 0, 0] = 0 := by
  ext i
  fin_cases i <;> simp

/-- Negative witness: `(0, 0, 0)` is not an equilibrium of `rosslerField a 1 c`. -/
theorem rosslerField_one_ne_zero_witness (a c : ℝ) :
    rosslerField a 1 c ![0, 0, 0] ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  change (1 : ℝ) + 0 * (0 - c) = 0 at h2
  norm_num at h2

end Witnesses

end Dynamics

end
