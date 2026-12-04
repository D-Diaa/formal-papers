module

public import PaperLib.Analysis.OperatorSemigroup.SunDual
public import PaperLib.Analysis.Semigroups.ComplexDual
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.Analysis.Normed.Lp.Reflexive
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.Dual.Spectrum
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.VectorMeasure.Integral

/-!
# Complex Dual Semigroups, Adjoint Resolvents, and Reflexive Complex Duality

For a complex-linear strongly continuous semigroup `S` (`hS : S.IsComplexLinear`) on a complex
normed or Banach space `X`, the continuous `ℂ`-linear Banach transposes
`S.complexAdjointOp hS t := ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)` act on
the complex dual `StrongDual ℂ X`. Unlike the Hilbert-space sesquilinear adjoint, the Banach
transpose is `ℂ`-linear and preserves spectra without complex conjugation.

This module develops the complex dual operator family, the unbounded complex dual generator
`S.complexDualGenerator hS` (`A* : StrongDual ℂ X →ₗ.[ℂ] StrongDual ℂ X`), full resolvent and
spectral equality between `A*` and `A = S.complexGenerator hS`, compatibility with the
upstream complex Phillips–Davies reflexive dual semigroup `S.complexDualSemigroup hS hrefl`
(from `PaperLib.Analysis.Semigroups.ComplexDual`), vector-measure integral intertwining on
`StrongDual ℂ X`, and a concrete infinite-dimensional witness on `ℓ²(ℕ; ℂ)`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexRealOperator`: real-time `ℂ`-linear
  semigroup operator `S_ℂ(t) : X →L[ℂ] X`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexAdjointOp`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexAdjointRealOp`: `ℂ`-linear Banach
  transposes on `StrongDual ℂ X`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualDomain`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualGenerator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexSunDualSubmodule`: complex dual domain
  `D(A*)`, closed unbounded complex dual generator `A*`, and complex sun-dual submodule.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isResolventAt_complexDualGenerator_precomp`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_resolventSet_complexDualGenerator_iff`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualGenerator_resolvent_eq_precomp`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualGenerator_spectrum_eq`: exact complex
  resolvent duality `R(z, A*) = R(z, A)*` and spectral equality `σ(A*) = σ(A)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.dense_complexDualDomain_of_reflexive`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexSunDualSubmodule_eq_top_of_reflexive`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualSemigroup_complexLinearOperator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualSemigroup_realOperator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_complexDualSemigroup_realOperator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexDualSemigroup_complexGenerator_eq`:
  Phillips–Davies reflexive complex dual semigroup compatibility and generator identification.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.apply_vectorMeasure_setIntegral_realOperator`:
  Banach-transpose intertwining of vector-measure semigroup integrals over `[0, ∞)`.
* `TauCeti.Semigroups.exists_complexDualSemigroup_witness_lp_two`: concrete infinite-dimensional
  witness on `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

public section
noncomputable section

open scoped Topology NNReal ENNReal ComplexInnerProductSpace
open Filter MeasureTheory

namespace TauCeti.Semigroups

/-! ### 1. Complex-linear real-time operators, Banach transposes, and complex dual generator -/

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace StronglyContinuousSemigroup

/-- Real-time `ℂ`-linear semigroup operator `S_ℂ(t) : X →L[ℂ] X` at `t : ℝ`, bundled from
`S.complexLinearOperator hS t.toNNReal`. -/
def complexRealOperator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ) :
    X →L[ℂ] X :=
  S.complexLinearOperator hS t.toNNReal

/-- Definitional characterization of `S.complexRealOperator hS t`. -/
theorem complexRealOperator_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) : S.complexRealOperator hS t = S.complexLinearOperator hS t.toNNReal := by
  rw [complexRealOperator]

/-- Pointwise agreement of `S.complexRealOperator hS t` with `S.realOperator t`. -/
@[simp, grind =]
theorem complexRealOperator_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) (x : X) : S.complexRealOperator hS t x = S.realOperator t x := by
  rw [complexRealOperator_def, S.complexLinearOperator_apply, S.realOperator_def]

/-- Restricting `S.complexRealOperator hS t` to real scalars recovers `S.realOperator t`. -/
@[simp]
theorem complexRealOperator_restrictScalars (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) :
    (S.complexRealOperator hS t).restrictScalars ℝ = S.realOperator t :=
  ContinuousLinearMap.ext fun x ↦ S.complexRealOperator_apply hS t x

/-- At a nonnegative time `t : ℝ≥0`, `S.complexRealOperator hS t` agrees with
`S.complexLinearOperator hS t`. -/
@[simp]
theorem complexRealOperator_coe (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) : S.complexRealOperator hS t = S.complexLinearOperator hS t := by
  rw [complexRealOperator_def, Real.toNNReal_coe]

/-- Operator-norm equality `‖S.complexRealOperator hS t‖ = ‖S.realOperator t‖`. -/
@[simp]
theorem norm_complexRealOperator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) : ‖S.complexRealOperator hS t‖ = ‖S.realOperator t‖ := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ), S.complexRealOperator_restrictScalars]

/-- Continuous `ℂ`-linear Banach transpose `S(t)*` on `StrongDual ℂ X` at `t : ℝ≥0`. -/
def complexAdjointOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ≥0) :
    StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)

/-- Definitional characterization of `S.complexAdjointOp hS t` as precomposition. -/
theorem complexAdjointOp_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) :
    S.complexAdjointOp hS t = ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t) := by
  rw [complexAdjointOp]

/-- Action of `S.complexAdjointOp hS t` on `φ : StrongDual ℂ X`. -/
theorem complexAdjointOp_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) (φ : StrongDual ℂ X) :
    S.complexAdjointOp hS t φ = φ.comp (S.complexLinearOperator hS t) := by
  rw [complexAdjointOp_def]; rfl

/-- Pointwise evaluation `(S.complexAdjointOp hS t φ) x = φ (S t x)`. -/
@[simp, grind =]
theorem complexAdjointOp_apply_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) (φ : StrongDual ℂ X) (x : X) :
    S.complexAdjointOp hS t φ x = φ (S t x) := by
  rw [complexAdjointOp_apply, ContinuousLinearMap.comp_apply, S.complexLinearOperator_apply]

/-- Real-time continuous `ℂ`-linear Banach transpose `S_ℂ(t)*` on `StrongDual ℂ X` at `t : ℝ`. -/
def complexAdjointRealOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ) :
    StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  ContinuousLinearMap.precomp ℂ (S.complexRealOperator hS t)

/-- Definitional characterization of `S.complexAdjointRealOp hS t` as precomposition. -/
theorem complexAdjointRealOp_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) :
    S.complexAdjointRealOp hS t = ContinuousLinearMap.precomp ℂ (S.complexRealOperator hS t) := by
  rw [complexAdjointRealOp]

/-- Action of `S.complexAdjointRealOp hS t` on `φ : StrongDual ℂ X`. -/
theorem complexAdjointRealOp_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) (φ : StrongDual ℂ X) :
    S.complexAdjointRealOp hS t φ = φ.comp (S.complexRealOperator hS t) := by
  rw [complexAdjointRealOp_def]; rfl

/-- Pointwise evaluation `(S.complexAdjointRealOp hS t φ) x = φ (S.realOperator t x)`. -/
@[simp, grind =]
theorem complexAdjointRealOp_apply_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) (φ : StrongDual ℂ X) (x : X) :
    S.complexAdjointRealOp hS t φ x = φ (S.realOperator t x) := by
  rw [complexAdjointRealOp_apply, ContinuousLinearMap.comp_apply, S.complexRealOperator_apply]

/-- At `t : ℝ≥0`, `S.complexAdjointRealOp hS t` equals `S.complexAdjointOp hS t`. -/
@[simp]
theorem complexAdjointRealOp_coe (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) : S.complexAdjointRealOp hS t = S.complexAdjointOp hS t := by
  rw [complexAdjointRealOp_def, S.complexRealOperator_coe, complexAdjointOp_def]

/-- Expresses `S.complexAdjointRealOp hS t` via `S.complexAdjointOp hS t.toNNReal`. -/
theorem complexAdjointRealOp_eq_toNNReal (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) :
    S.complexAdjointRealOp hS t = S.complexAdjointOp hS t.toNNReal := by
  rw [complexAdjointRealOp_def, S.complexRealOperator_def, complexAdjointOp_def]

/-- At `t = 0`, `S.complexAdjointOp hS 0` is the identity on `StrongDual ℂ X`. -/
@[simp]
theorem complexAdjointOp_zero (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.complexAdjointOp hS 0 = ContinuousLinearMap.id ℂ (StrongDual ℂ X) := by
  rw [complexAdjointOp_def, S.complexLinearOperator_zero, ContinuousLinearMap.precomp_id]

/-- Semigroup law `S(s + t)* = S(s)* ∘L S(t)*` for the complex Banach transpose family. -/
@[simp]
theorem complexAdjointOp_add (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (s t : ℝ≥0) :
    S.complexAdjointOp hS (s + t) =
      (S.complexAdjointOp hS s).comp (S.complexAdjointOp hS t) := by
  rw [add_comm s t, complexAdjointOp_def, S.complexLinearOperator_add,
    ContinuousLinearMap.precomp_comp, ← complexAdjointOp_def, ← complexAdjointOp_def]

/-- Commutativity of `S.complexAdjointOp hS` at any two nonnegative times `s` and `t`. -/
theorem complexAdjointOp_comm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (s t : ℝ≥0) :
    (S.complexAdjointOp hS s).comp (S.complexAdjointOp hS t) =
      (S.complexAdjointOp hS t).comp (S.complexAdjointOp hS s) := by
  rw [← S.complexAdjointOp_add hS, add_comm, S.complexAdjointOp_add hS]

/-- Hahn–Banach operator-norm isometry `‖S.complexAdjointOp hS t‖ = ‖S t‖`. -/
@[simp]
theorem norm_complexAdjointOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) : ‖S.complexAdjointOp hS t‖ = ‖S t‖ := by
  rw [complexAdjointOp_def, ContinuousLinearMap.norm_precomp,
    ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ), S.complexLinearOperator_restrictScalars]

/-- Hahn–Banach operator-norm isometry `‖S.complexAdjointRealOp hS t‖ = ‖S.realOperator t‖`. -/
@[simp]
theorem norm_complexAdjointRealOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ) : ‖S.complexAdjointRealOp hS t‖ = ‖S.realOperator t‖ := by
  rw [complexAdjointRealOp_def, ContinuousLinearMap.norm_precomp, S.norm_complexRealOperator]

/-- Domain submodule `D(A*) ≤ StrongDual ℂ X` of the complex dual generator, consisting of
functionals `φ` for which `x ↦ φ (A x)` extends from `(S.complexGenerator hS).domain` to a
continuous `ℂ`-linear functional on `X`. -/
def complexDualDomain (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    Submodule ℂ (StrongDual ℂ X) where
  carrier := {φ : StrongDual ℂ X | ∃ ψ : StrongDual ℂ X,
    ∀ x : (S.complexGenerator hS).domain, φ (S.complexGenerator hS x) = ψ x}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro φ₁ φ₂ ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩
    refine ⟨ψ₁ + ψ₂, fun x ↦ ?_⟩
    rw [add_apply, add_apply, h₁ x, h₂ x]
  smul_mem' := by
    rintro c φ ⟨ψ, hψ⟩
    refine ⟨c • ψ, fun x ↦ ?_⟩
    rw [smul_apply, smul_apply, hψ x]

/-- Carrier set of `S.complexDualDomain hS`. -/
theorem complexDualDomain_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (S.complexDualDomain hS : Set (StrongDual ℂ X)) = {φ | ∃ ψ : StrongDual ℂ X,
      ∀ x : (S.complexGenerator hS).domain, φ (S.complexGenerator hS x) = ψ x} := by
  rw [complexDualDomain]; rfl

/-- Membership characterization of `S.complexDualDomain hS`. -/
@[grind =]
theorem mem_complexDualDomain_iff (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (φ : StrongDual ℂ X) :
    φ ∈ S.complexDualDomain hS ↔ ∃ ψ : StrongDual ℂ X,
      ∀ x : (S.complexGenerator hS).domain, φ (S.complexGenerator hS x) = ψ x := Iff.rfl

/-- Complex sun-dual submodule `X^⊙_ℂ(S) ≤ StrongDual ℂ X` of functionals whose complex adjoint
orbit `t ↦ S.complexAdjointOp hS t φ` is norm-continuous at `0 : ℝ≥0`. -/
def complexSunDualSubmodule (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    Submodule ℂ (StrongDual ℂ X) where
  carrier := {φ : StrongDual ℂ X | ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ) 0}
  zero_mem' := Set.mem_ofPred.mpr <|
    (show (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t 0) = fun _ ↦ 0 by ext; simp) ▸ continuousAt_const
  add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by
    have h₁' : ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ₁) 0 := h₁
    have h₂' : ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ₂) 0 := h₂
    have heq : (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t (φ₁ + φ₂)) =
        fun t ↦ S.complexAdjointOp hS t φ₁ + S.complexAdjointOp hS t φ₂ := by ext; simp
    exact Set.mem_ofPred.mpr (heq ▸ h₁'.add h₂')
  smul_mem' := fun c {φ} hφ ↦ by
    have hφ' : ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ) 0 := hφ
    have heq : (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t (c • φ)) =
        fun t ↦ c • S.complexAdjointOp hS t φ := by ext; simp
    exact Set.mem_ofPred.mpr (heq ▸ hφ'.const_smul c)

/-- Carrier set of `S.complexSunDualSubmodule hS`. -/
theorem complexSunDualSubmodule_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (S.complexSunDualSubmodule hS : Set (StrongDual ℂ X)) =
      {φ | ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ) 0} := by
  rw [complexSunDualSubmodule]; rfl

/-- Membership characterization of `S.complexSunDualSubmodule hS`. -/
@[simp, grind =]
theorem mem_complexSunDualSubmodule_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (φ : StrongDual ℂ X) :
    φ ∈ S.complexSunDualSubmodule hS ↔
      ContinuousAt (fun t : ℝ≥0 ↦ S.complexAdjointOp hS t φ) 0 := Iff.rfl

section DualGenerator

variable [CompleteSpace X]

private theorem complexStrongDual_ext_of_eqOn_domain (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {ψ₁ ψ₂ : StrongDual ℂ X}
    (h : ∀ x : (S.complexGenerator hS).domain, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  ContinuousLinearMap.ext_on (R₁ := ℂ) (s := ((S.complexGenerator hS).domain : Set X))
    (by rw [Submodule.span_eq, S.complexGenerator_domain]; exact S.dense_complexDomain hS)
    fun x hx ↦ h ⟨x, hx⟩

/-- Unbounded **complex dual generator** `A* : StrongDual ℂ X →ₗ.[ℂ] StrongDual ℂ X` on a complex
Banach space `X`, with domain `S.complexDualDomain hS` and pairing `(A* φ) x = φ (A x)` on
`D(A)`. -/
def complexDualGenerator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    StrongDual ℂ X →ₗ.[ℂ] StrongDual ℂ X where
  domain := S.complexDualDomain hS
  toFun :=
    { toFun := fun φ ↦ ((S.mem_complexDualDomain_iff hS φ.1).mp φ.2).choose
      map_add' := fun φ₁ φ₂ ↦ S.complexStrongDual_ext_of_eqOn_domain hS fun x ↦ by
        rw [add_apply,
          ← ((S.mem_complexDualDomain_iff hS (φ₁ + φ₂).1).mp (φ₁ + φ₂).2).choose_spec x,
          ← ((S.mem_complexDualDomain_iff hS φ₁.1).mp φ₁.2).choose_spec x,
          ← ((S.mem_complexDualDomain_iff hS φ₂.1).mp φ₂.2).choose_spec x,
          Submodule.coe_add, add_apply]
      map_smul' := fun c φ ↦ S.complexStrongDual_ext_of_eqOn_domain hS fun x ↦ by
        rw [RingHom.id_apply, smul_apply,
          ← ((S.mem_complexDualDomain_iff hS (c • φ).1).mp (c • φ).2).choose_spec x,
          ← ((S.mem_complexDualDomain_iff hS φ.1).mp φ.2).choose_spec x,
          Submodule.coe_smul, smul_apply] }

/-- Domain of `S.complexDualGenerator hS`. -/
@[simp]
theorem complexDualGenerator_domain (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (S.complexDualGenerator hS).domain = S.complexDualDomain hS := by rw [complexDualGenerator]

/-- Defining pairing identity `(A* φ) x = φ (A x)` for `φ : (S.complexDualGenerator hS).domain` and
`x : (S.complexGenerator hS).domain`. -/
@[simp, grind =]
theorem complexDualGenerator_apply_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (φ : (S.complexDualGenerator hS).domain)
    (x : (S.complexGenerator hS).domain) :
    S.complexDualGenerator hS φ (x : X) =
      (φ : StrongDual ℂ X) (S.complexGenerator hS x) :=
  (((S.mem_complexDualDomain_iff hS φ.1).mp
    ((S.complexDualGenerator_domain hS) ▸ φ.2)).choose_spec x).symm

/-- Uniqueness eliminator for `S.complexDualGenerator hS`. -/
theorem complexDualGenerator_eq_of_forall_domain (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {φ : StrongDual ℂ X} (hφ : φ ∈ S.complexDualDomain hS)
    {ψ : StrongDual ℂ X}
    (h : ∀ x : (S.complexGenerator hS).domain, φ (S.complexGenerator hS x) = ψ x) :
    S.complexDualGenerator hS ⟨φ, (S.complexDualGenerator_domain hS).symm ▸ hφ⟩ = ψ :=
  S.complexStrongDual_ext_of_eqOn_domain hS fun x ↦
    (S.complexDualGenerator_apply_apply hS _ x).trans (h x)

/-- The complex dual generator `S.complexDualGenerator hS` is a closed unbounded operator. -/
theorem isClosed_complexDualGenerator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) : (S.complexDualGenerator hS).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : ((S.complexDualGenerator hS).graph : Set (StrongDual ℂ X × StrongDual ℂ X)) =
      ⋂ x : (S.complexGenerator hS).domain, {p | p.1 (S.complexGenerator hS x) = p.2 x} := by
    ext p; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_iInter]
    refine ⟨fun ⟨φ, hφ, hAφ⟩ x ↦ by simp [← hφ, ← hAφ], fun h ↦ ?_⟩
    have hp₁ : p.1 ∈ S.complexDualDomain hS := (S.mem_complexDualDomain_iff hS p.1).mpr ⟨p.2, h⟩
    exact ⟨⟨p.1, (S.complexDualGenerator_domain hS).symm ▸ hp₁⟩, rfl,
      S.complexDualGenerator_eq_of_forall_domain hS hp₁ h⟩
  rw [hgraph]
  exact isClosed_iInter fun x ↦ isClosed_eq
    ((NormedSpace.inclusionInDoubleDual ℂ X (S.complexGenerator hS x)).continuous.comp
      continuous_fst)
    ((NormedSpace.inclusionInDoubleDual ℂ X (x : X)).continuous.comp continuous_snd)

end DualGenerator
end StronglyContinuousSemigroup
end Defs

/-! ### 2. Complex resolvent duality and exact spectral equality `σ(A*) = σ(A)` -/

section ResolventAndSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem complexLinearPMap_eq_of_isResolventAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : E →ₗ.[ℂ] E} {z : ℂ} {R : E →L[ℂ] E}
    (hA : LinearPMap.IsResolventAt A z R) (hB : LinearPMap.IsResolventAt B z R) : A = B := by
  have hdom : A.domain = B.domain := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : R (z • x - A ⟨x, hx⟩) = x := hA.apply_smul_sub ⟨x, hx⟩
      exact h1 ▸ hB.mem_domain _
    · have h1 : R (z • x - B ⟨x, hx⟩) = x := hB.apply_smul_sub ⟨x, hx⟩
      exact h1 ▸ hA.mem_domain _
  refine LinearPMap.ext hdom fun x hxA hxB ↦ ?_
  set y : E := z • x - A ⟨x, hxA⟩
  have hRy : R y = x := hA.apply_smul_sub ⟨x, hxA⟩
  have hBx : B ⟨R y, hB.mem_domain y⟩ = B ⟨x, hxB⟩ := congrArg B (Subtype.ext hRy)
  have heq : z • x - B ⟨x, hxB⟩ = z • x - A ⟨x, hxA⟩ := by
    calc z • x - B ⟨x, hxB⟩ = z • R y - B ⟨x, hxB⟩ := by rw [hRy]
      _ = z • R y - B ⟨R y, hB.mem_domain y⟩ := by rw [hBx]
      _ = z • x - A ⟨x, hxA⟩ := hB.smul_sub_apply y
  exact (sub_right_injective heq).symm

namespace StronglyContinuousSemigroup

/-- **Forward complex resolvent duality**: for every `z ∈ ρ(A)`, the Banach transpose `R(z, A)*`
inverts `z • id - A*`. -/
theorem isResolventAt_complexDualGenerator_precomp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) :
    LinearPMap.IsResolventAt (S.complexDualGenerator hS) z
      (ContinuousLinearMap.precomp ℂ ((S.complexGenerator hS).resolvent z)) := by
  set A := S.complexGenerator hS
  set R : X →L[ℂ] X := A.resolvent z
  have hcomm_apply (φ : StrongDual ℂ X) (x : A.domain) :
      ContinuousLinearMap.precomp ℂ R φ (A x) =
        (z • ContinuousLinearMap.precomp ℂ R φ - φ) x := by
    have hRx : R (A x) = z • R x - x :=
      (LinearPMap.resolvent_apply_comm hz x).trans (LinearPMap.apply_resolvent hz (x : X))
    change φ (R (A x)) = (z • ContinuousLinearMap.precomp ℂ R φ - φ) x
    rw [hRx]; simp [ContinuousLinearMap.precomp_apply]
  have hmem (φ : StrongDual ℂ X) : ContinuousLinearMap.precomp ℂ R φ ∈ S.complexDualDomain hS :=
    (S.mem_complexDualDomain_iff hS _).mpr ⟨z • ContinuousLinearMap.precomp ℂ R φ - φ,
      hcomm_apply φ⟩
  refine ⟨fun φ ↦ (S.complexDualGenerator_domain hS).symm ▸ hmem φ, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [S.complexDualGenerator_eq_of_forall_domain hS (hmem φ) (hcomm_apply φ)]; abel
  · ext y
    calc ContinuousLinearMap.precomp ℂ R (z • (φ : StrongDual ℂ X) - S.complexDualGenerator hS φ) y
        = z * (φ : StrongDual ℂ X) (R y) - S.complexDualGenerator hS φ (R y) := by
            simp [ContinuousLinearMap.precomp_apply]
      _ = (φ : StrongDual ℂ X) (z • R y - A ⟨R y, LinearPMap.resolvent_mem_domain hz y⟩) := by
            rw [S.complexDualGenerator_apply_apply hS φ ⟨R y, LinearPMap.resolvent_mem_domain hz y⟩,
              map_sub, map_smul, smul_eq_mul]
      _ = (φ : StrongDual ℂ X) y := by rw [LinearPMap.smul_sub_apply_resolvent hz y]

/-- **Exact complex resolvent-set equality**: `z ∈ ρ(A*) ↔ z ∈ ρ(A)`. -/
theorem mem_resolventSet_complexDualGenerator_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ} :
    z ∈ (S.complexDualGenerator hS).resolventSet ↔ z ∈ (S.complexGenerator hS).resolventSet := by
  refine ⟨fun hz_dual ↦ ?_, fun hz ↦
    (S.isResolventAt_complexDualGenerator_precomp hS hz).mem_resolventSet⟩
  set A := S.complexGenerator hS
  set Astar := S.complexDualGenerator hS
  set Q : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := Astar.resolvent z
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hz₀_re : ω < z₀.re := by simp [z₀]
  have hz₀ : z₀ ∈ A.resolventSet := S.mem_resolventSet_complexGenerator hS hb hz₀_re
  set R₀ : X →L[ℂ] X := A.resolvent z₀
  have hQ₀ : Astar.resolvent z₀ = ContinuousLinearMap.precomp ℂ R₀ :=
    LinearPMap.resolvent_eq_of_isResolventAt (S.isResolventAt_complexDualGenerator_precomp hS hz₀)
  have hz₀_dual : z₀ ∈ Astar.resolventSet :=
    (S.isResolventAt_complexDualGenerator_precomp hS hz₀).mem_resolventSet
  set U : X →L[ℂ] X := ContinuousLinearMap.id ℂ X + (z - z₀) • R₀
  have hU_precomp : ContinuousLinearMap.precomp ℂ U =
      ContinuousLinearMap.id ℂ (StrongDual ℂ X) + (z - z₀) • Astar.resolvent z₀ := by
    ext φ x; simp [U, hQ₀, ContinuousLinearMap.precomp_apply]
  have hdiff_apply (φ : StrongDual ℂ X) :
      Q φ - Astar.resolvent z₀ φ = (z₀ - z) • Q (Astar.resolvent z₀ φ) := by
    have h1' : z • Q φ - Astar ⟨Q φ, LinearPMap.resolvent_mem_domain hz_dual φ⟩ = φ :=
      LinearPMap.smul_sub_apply_resolvent hz_dual φ
    have h2' : Astar.resolvent z₀
        (z₀ • Q φ - Astar ⟨Q φ, LinearPMap.resolvent_mem_domain hz_dual φ⟩) = Q φ :=
      LinearPMap.resolvent_smul_sub_apply hz₀_dual
        ⟨Q φ, LinearPMap.resolvent_mem_domain hz_dual φ⟩
    have hsplit : z₀ • Q φ - Astar ⟨Q φ, LinearPMap.resolvent_mem_domain hz_dual φ⟩ =
        (z₀ - z) • Q φ + (z • Q φ - Astar ⟨Q φ, LinearPMap.resolvent_mem_domain hz_dual φ⟩) := by
      ext x; simp [sub_smul]
    rw [hsplit, h1', (Astar.resolvent z₀).map_add, (Astar.resolvent z₀).map_smul] at h2'
    have hcomm : Astar.resolvent z₀ (Q φ) = Q (Astar.resolvent z₀ φ) :=
      (congrArg (fun T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X ↦ T φ)
        (LinearPMap.resolvent_comm hz_dual hz₀_dual)).symm
    rw [hcomm] at h2'
    exact sub_eq_iff_eq_add.mpr h2'.symm
  have hcomm_apply (φ : StrongDual ℂ X) :
      Astar.resolvent z₀ (Q φ) = Q (Astar.resolvent z₀ φ) :=
    (congrArg (fun T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X ↦ T φ)
        (LinearPMap.resolvent_comm hz_dual hz₀_dual)).symm
  set V : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
    ContinuousLinearMap.id ℂ (StrongDual ℂ X) + (z₀ - z) • Q
  have hUV_apply (φ : StrongDual ℂ X) : ContinuousLinearMap.precomp ℂ U (V φ) = φ := by
    rw [hU_precomp]
    have hv : V φ = φ + (z₀ - z) • Q φ := by
      dsimp only [V]; rw [add_apply, ContinuousLinearMap.id_apply, smul_apply]
    calc (ContinuousLinearMap.id ℂ (StrongDual ℂ X) + (z - z₀) • Astar.resolvent z₀) (V φ)
        = V φ + (z - z₀) • Astar.resolvent z₀ (V φ) := by
          rw [add_apply, ContinuousLinearMap.id_apply, smul_apply]
      _ = φ + (z₀ - z) • Q φ +
            (z - z₀) • (Astar.resolvent z₀ φ + (z₀ - z) • Astar.resolvent z₀ (Q φ)) := by
          rw [hv, (Astar.resolvent z₀).map_add, (Astar.resolvent z₀).map_smul]
      _ = φ + (z₀ - z) • Q φ + ((z - z₀) • Astar.resolvent z₀ φ +
            (z - z₀) • (Q φ - Astar.resolvent z₀ φ)) := by
          rw [hcomm_apply φ, ← hdiff_apply φ, smul_add]
      _ = φ := by ext x; simp; ring
  have hVU_apply (φ : StrongDual ℂ X) : V (ContinuousLinearMap.precomp ℂ U φ) = φ := by
    have hu : ContinuousLinearMap.precomp ℂ U φ = φ + (z - z₀) • Astar.resolvent z₀ φ := by
      rw [hU_precomp, add_apply, ContinuousLinearMap.id_apply, smul_apply]
    calc V (ContinuousLinearMap.precomp ℂ U φ)
        = ContinuousLinearMap.precomp ℂ U φ + (z₀ - z) • Q (ContinuousLinearMap.precomp ℂ U φ) := by
          dsimp only [V]; rw [add_apply, ContinuousLinearMap.id_apply, smul_apply]
      _ = φ + (z - z₀) • Astar.resolvent z₀ φ +
            (z₀ - z) • (Q φ + (z - z₀) • Q (Astar.resolvent z₀ φ)) := by
          rw [hu, Q.map_add, Q.map_smul]
      _ = φ + (z - z₀) • Astar.resolvent z₀ φ + ((z₀ - z) • Q φ +
            (z - z₀) • (Q φ - Astar.resolvent z₀ φ)) := by
          rw [smul_add, smul_comm (z₀ - z) (z - z₀), ← hdiff_apply φ]
      _ = φ := by ext x; simp; ring
  have hbij_pre : Function.Bijective (ContinuousLinearMap.precomp ℂ U) :=
    ⟨Function.HasLeftInverse.injective ⟨V, hVU_apply⟩,
      Function.HasRightInverse.surjective ⟨V, hUV_apply⟩⟩
  have hbij_U : Function.Bijective U := (ContinuousLinearMap.bijective_precomp_iff U).mp hbij_pre
  let eU : X ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective U
    (LinearMap.ker_eq_bot.mpr hbij_U.1) (LinearMap.range_eq_top.mpr hbij_U.2)
  set R : X →L[ℂ] X := R₀.comp eU.symm.toContinuousLinearMap
  have hR_mem (y : X) : R y ∈ A.domain := LinearPMap.resolvent_mem_domain hz₀ (eU.symm y)
  refine LinearPMap.mem_resolventSet_iff.mpr ⟨R, hR_mem, fun y ↦ ?_, fun x ↦ ?_⟩
  · set w := eU.symm y
    have hw_eq : w + (z - z₀) • R₀ w = y := eU.apply_symm_apply y
    have hA_R0 : z₀ • R₀ w - A ⟨R₀ w, LinearPMap.resolvent_mem_domain hz₀ w⟩ = w :=
      LinearPMap.smul_sub_apply_resolvent hz₀ w
    have hRw : R y = R₀ w := rfl
    have hsub : (⟨R y, hR_mem y⟩ : A.domain) = ⟨R₀ w, LinearPMap.resolvent_mem_domain hz₀ w⟩ :=
      Subtype.ext hRw
    calc z • R y - A ⟨R y, hR_mem y⟩
        = (z - z₀) • R₀ w + (z₀ • R₀ w - A ⟨R₀ w, LinearPMap.resolvent_mem_domain hz₀ w⟩) := by
            rw [hsub, hRw, sub_smul]; abel
      _ = (z - z₀) • R₀ w + w := by rw [hA_R0]
      _ = y := by rw [add_comm, hw_eq]
  · have hx0 : R₀ (z₀ • (x : X) - A x) = (x : X) := LinearPMap.resolvent_smul_sub_apply hz₀ x
    have heU_eq : eU (z₀ • (x : X) - A x) = z • (x : X) - A x := by
      change U (z₀ • (x : X) - A x) = z • (x : X) - A x
      dsimp only [U]
      rw [add_apply, ContinuousLinearMap.id_apply, smul_apply, hx0, sub_smul]; abel
    calc R (z • (x : X) - A x) = R₀ (eU.symm (eU (z₀ • (x : X) - A x))) := by
            dsimp only [R]; rw [heU_eq]; rfl
      _ = (x : X) := by rw [eU.symm_apply_apply, hx0]

/-- **Exact complex resolvent duality**: for every `z ∈ ρ(A)`, `R(z, A*) = R(z, A)*`. -/
theorem complexDualGenerator_resolvent_eq_precomp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) :
    (S.complexDualGenerator hS).resolvent z =
      ContinuousLinearMap.precomp ℂ ((S.complexGenerator hS).resolvent z) :=
  LinearPMap.resolvent_eq_of_isResolventAt (S.isResolventAt_complexDualGenerator_precomp hS hz)

/-- **Exact complex spectral equality**: `(S.complexDualGenerator hS).spectrum =
(S.complexGenerator hS).spectrum` (without conjugation for the Banach transpose). -/
@[simp]
theorem complexDualGenerator_spectrum_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    (S.complexDualGenerator hS).spectrum = (S.complexGenerator hS).spectrum := by
  ext z
  rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff,
    S.mem_resolventSet_complexDualGenerator_iff hS]

end StronglyContinuousSemigroup
end ResolventAndSpectrum

/-! ### 3. Complex sun-dual closure, Phillips–Davies reflexive dual semigroup, and averages -/

section ReflexiveDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace StronglyContinuousSemigroup

/-- Norm-closedness of `S.complexSunDualSubmodule hS` on a complex Banach space `X`. -/
theorem isClosed_complexSunDualSubmodule (S : StronglyContinuousSemigroup X) [CompleteSpace X]
    (hS : S.IsComplexLinear) :
    IsClosed (S.complexSunDualSubmodule hS : Set (StrongDual ℂ X)) := by
  rw [← closure_subset_iff_isClosed]; intro φ hφ
  rw [SetLike.mem_coe, mem_complexSunDualSubmodule_iff, Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M, _, hM⟩ := S.exists_norm_realOperator_le_on_unitInterval
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 le_rfl zero_le_one)
  have hK_pos : 0 < M + 2 := by linarith
  obtain ⟨ψ, hψ_mem, hφψ⟩ :=
    Metric.mem_closure_iff.mp hφ (ε / (2 * (M + 2))) (div_pos hε (mul_pos zero_lt_two hK_pos))
  rw [dist_eq_norm] at hφψ
  obtain ⟨η, hη_pos, hψ_cont⟩ := Metric.continuousAt_iff.mp
    ((S.mem_complexSunDualSubmodule_iff hS ψ).mp hψ_mem) (ε / 2) (half_pos hε)
  refine ⟨min 1 η, lt_min zero_lt_one hη_pos, fun {t} ht ↦ ?_⟩
  have ht_1 : (t : ℝ) ≤ 1 := by
    have h1 := ht.trans_le (min_le_left _ _)
    simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using h1.le
  have ht_ψ : ‖S.complexAdjointOp hS t ψ - ψ‖ < ε / 2 := by
    have h0 : S.complexAdjointOp hS 0 ψ = ψ := by simp
    simpa [h0, dist_eq_norm] using hψ_cont (ht.trans_le (min_le_right _ _))
  have hnorm_t : ‖S.complexAdjointOp hS t‖ ≤ M := by
    rw [S.norm_complexAdjointOp hS, ← S.realOperator_coe]
    exact hM (t : ℝ) t.coe_nonneg ht_1
  have hsplit : S.complexAdjointOp hS t φ - φ =
      S.complexAdjointOp hS t (φ - ψ) + (S.complexAdjointOp hS t ψ - ψ) + (ψ - φ) := by
    rw [map_sub]; abel
  have h0 : S.complexAdjointOp hS 0 φ = φ := by simp
  rw [h0, dist_eq_norm, hsplit]
  have hS_sub : ‖S.complexAdjointOp hS t (φ - ψ)‖ ≤ M * ‖φ - ψ‖ :=
    ((S.complexAdjointOp hS t).le_opNorm (φ - ψ)).trans
      (mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg _))
  calc ‖S.complexAdjointOp hS t (φ - ψ) + (S.complexAdjointOp hS t ψ - ψ) + (ψ - φ)‖
      ≤ ‖S.complexAdjointOp hS t (φ - ψ)‖ + ‖S.complexAdjointOp hS t ψ - ψ‖ + ‖φ - ψ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_rev ψ φ).le)
    _ ≤ (M + 2) * ‖φ - ψ‖ + ‖S.complexAdjointOp hS t ψ - ψ‖ := by linarith [norm_nonneg (φ - ψ)]
    _ < (M + 2) * (ε / (2 * (M + 2))) + ε / 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hφψ hK_pos) ht_ψ
    _ = ε := by have hK_ne : M + 2 ≠ 0 := hK_pos.ne'; field_simp [hK_ne]; ring

/-- **Lipschitz complex dual-orbit bound on `D(A*)`** on a complex Banach space `X`. -/
theorem norm_complexAdjointRealOp_sub_self_le [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (φ : (S.complexDualGenerator hS).domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.complexAdjointRealOp hS t (φ : StrongDual ℂ X) - (φ : StrongDual ℂ X)‖ ≤
      M * t * max 1 (Real.exp (ω * t)) * ‖S.complexDualGenerator hS φ‖ := by
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hmax_nn : 0 ≤ max 1 (Real.exp (ω * t)) := zero_le_one.trans (le_max_left _ _)
  set K : ℝ := M * max 1 (Real.exp (ω * t)) * ‖S.complexDualGenerator hS φ‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hclosed : IsClosed {z : X |
      ‖(S.complexAdjointRealOp hS t (φ : StrongDual ℂ X) - (φ : StrongDual ℂ X)) z‖ ≤
        (M * t * max 1 (Real.exp (ω * t)) * ‖S.complexDualGenerator hS φ‖) * ‖z‖} :=
    isClosed_le ((S.complexAdjointRealOp hS t (φ : StrongDual ℂ X) -
      (φ : StrongDual ℂ X)).continuous.norm) (continuous_const.mul continuous_norm)
  refine hclosed.closure_subset_iff.mpr (fun z hz ↦ ?_) ((S.dense_complexDomain hS) x)
  have hzR : z ∈ S.domain := (S.mem_complexDomain_iff hS z).mp hz
  let g : ℝ → ℂ := fun s ↦ (φ : StrongDual ℂ X) (S.realOperator s z)
  let g' : ℝ → ℂ := fun s ↦ S.complexDualGenerator hS φ (S.realOperator s z)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (φ : StrongDual ℂ X).continuous.comp_continuousOn
      ((S.realOperator_continuousOn_Ici z).mono Set.Icc_subset_Ici_self)
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := fun s hs ↦ by
    have hs_domR : S.realOperator s z ∈ S.domain := S.realOperator_mem_domain hzR
    have hs_domC : S.realOperator s z ∈ (S.complexGenerator hS).domain := by
      rwa [S.complexGenerator_domain, S.mem_complexDomain_iff]
    have hd := ((φ : StrongDual ℂ X).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((S.realOperator_hasDerivWithinAt hs.1.le hs_domR).mono Set.Ioi_subset_Ici_self)
    have hval : g' s = (φ : StrongDual ℂ X)
        (S.generator ⟨S.realOperator s z, S.generator_domain.symm ▸ hs_domR⟩) := by
      dsimp only [g']
      rw [S.complexDualGenerator_apply_apply hS φ ⟨S.realOperator s z, hs_domC⟩,
        S.complexGenerator_apply]
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_restrictScalars', g, hval] using hd
  have hg'_int : IntervalIntegrable g' volume 0 t :=
    ((S.complexDualGenerator hS φ).continuous.comp
      (S.continuous_realOperator_apply z)).intervalIntegrable 0 t
  have hftc : ∫ s in (0 : ℝ)..t, g' s =
      (S.complexAdjointRealOp hS t (φ : StrongDual ℂ X) - (φ : StrongDual ℂ X)) z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv hg'_int]
    simp [g]
  rw [Set.mem_ofPred_eq, ← hftc]
  have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖g' s‖ ≤ K * ‖z‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le ht] at hs
    have hexp_le : Real.exp (ω * s) ≤ max 1 (Real.exp (ω * t)) := by
      rcases le_or_gt ω 0 with hω | hω
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hs.1.le)).trans
          (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hω.le)).trans (le_max_right _ _)
    have hSz : ‖S.realOperator s z‖ ≤ M * max 1 (Real.exp (ω * t)) * ‖z‖ :=
      ((S.realOperator s).le_opNorm z).trans <| mul_le_mul_of_nonneg_right
        ((hb.bound s hs.1.le).trans (mul_le_mul_of_nonneg_left hexp_le hM_nn)) (norm_nonneg z)
    calc ‖S.complexDualGenerator hS φ (S.realOperator s z)‖
        ≤ ‖S.complexDualGenerator hS φ‖ * (M * max 1 (Real.exp (ω * t)) * ‖z‖) :=
          ((S.complexDualGenerator hS φ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hSz (norm_nonneg _))
      _ = K * ‖z‖ := by dsimp [K]; ring
  simpa [sub_zero, abs_of_nonneg ht, K, mul_assoc, mul_left_comm, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound_s

/-- Every functional in `S.complexDualDomain hS` lies in `S.complexSunDualSubmodule hS`. -/
theorem complexDualDomain_le_complexSunDualSubmodule [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.complexDualDomain hS ≤ S.complexSunDualSubmodule hS := by
  intro φ hφ; obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let φ' : (S.complexDualGenerator hS).domain := ⟨φ, (S.complexDualGenerator_domain hS).symm ▸ hφ⟩
  rw [S.mem_complexSunDualSubmodule_iff hS, ContinuousAt,
    show S.complexAdjointOp hS 0 φ = φ by simp, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ S.complexAdjointRealOp_coe hS t ▸
      S.norm_complexAdjointRealOp_sub_self_le hS hb φ' t.coe_nonneg) ?_
  have hcont : Continuous fun t : ℝ≥0 ↦
      M * (t : ℝ) * max 1 (Real.exp (ω * (t : ℝ))) * ‖S.complexDualGenerator hS φ'‖ := by fun_prop
  simpa using hcont.tendsto 0

/-- **Phillips–Davies reflexive complex dual-domain density**: when
`NormedSpace.inclusionInDoubleDual ℂ X` is surjective, `S.complexDualDomain hS` is norm-dense in
`StrongDual ℂ X`. -/
theorem dense_complexDualDomain_of_reflexive (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Dense (S.complexDualDomain hS : Set (StrongDual ℂ X)) := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro φ₀ _; by_contra hnotMem
  obtain ⟨Ψ, hΨ_vanish, hΨ_one⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one
    (S.complexDualDomain hS).isClosed_topologicalClosure hnotMem
  obtain ⟨x, rfl⟩ := hrefl Ψ
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hz₀_re : ω < z₀.re := by simp [z₀]
  have hz₀ : z₀ ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb hz₀_re
  have hRx_zero : (S.complexGenerator hS).resolvent z₀ x = 0 := by
    rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ)]; intro φ
    have hRφ_mem : ContinuousLinearMap.precomp ℂ ((S.complexGenerator hS).resolvent z₀) φ ∈
        (S.complexDualDomain hS).topologicalClosure := Submodule.le_topologicalClosure _ <|
      (S.complexDualGenerator_domain hS) ▸
        (S.isResolventAt_complexDualGenerator_precomp hS hz₀).mem_domain φ
    simpa [NormedSpace.dual_def, ContinuousLinearMap.precomp_apply] using hΨ_vanish _ hRφ_mem
  have hx_zero : x = 0 := by
    have hright := LinearPMap.smul_sub_apply_resolvent hz₀ x
    have hdom0 : (⟨(S.complexGenerator hS).resolvent z₀ x,
        LinearPMap.resolvent_mem_domain hz₀ x⟩ : (S.complexGenerator hS).domain) = 0 :=
      Subtype.ext hRx_zero
    rw [hdom0, hRx_zero, smul_zero, LinearPMap.map_zero, sub_zero] at hright; exact hright.symm
  rw [hx_zero, NormedSpace.dual_def, φ₀.map_zero] at hΨ_one; exact zero_ne_one hΨ_one

/-- On a complex reflexive normed space `X`, `S.complexSunDualSubmodule hS = ⊤`. -/
theorem complexSunDualSubmodule_eq_top_of_reflexive (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    S.complexSunDualSubmodule hS = ⊤ := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  refine top_unique ?_
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp
    (S.dense_complexDualDomain_of_reflexive hS hrefl)]
  exact (S.complexDualDomain hS).topologicalClosure_minimal
    (S.complexDualDomain_le_complexSunDualSubmodule hS) (S.isClosed_complexSunDualSubmodule hS)

/-- Bundled `ℂ`-linear operator of `S.complexDualSemigroup hS hrefl` at `t : ℝ≥0`. -/
theorem complexDualSemigroup_complexLinearOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ≥0) :
    (S.complexDualSemigroup hS hrefl).complexLinearOperator
        (S.isComplexLinear_complexDualSemigroup hS hrefl) t =
      S.complexAdjointOp hS t := by
  rw [S.complexLinearOperator_complexDualSemigroup hS hrefl t, S.complexAdjointOp_def]

/-- Real-time operator of `S.complexDualSemigroup hS hrefl` at `t : ℝ`. -/
@[simp]
theorem complexDualSemigroup_realOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ) :
    (S.complexDualSemigroup hS hrefl).realOperator t =
      (S.complexAdjointRealOp hS t).restrictScalars ℝ := by
  rw [realOperator_def, S.complexDualSemigroup_apply_eq_precomp hS hrefl t.toNNReal,
    S.complexAdjointRealOp_eq_toNNReal, S.complexAdjointOp_def]

/-- Operator-norm equality for `(S.complexDualSemigroup hS hrefl).realOperator t`. -/
theorem norm_complexDualSemigroup_realOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ) :
    ‖(S.complexDualSemigroup hS hrefl).realOperator t‖ = ‖S.realOperator t‖ := by
  rw [realOperator_def, S.norm_complexDualSemigroup hS hrefl t.toNNReal, ← S.realOperator_def]

/-- **Complex generator of the reflexive complex dual semigroup**: on a complex Banach space `X`
that is reflexive over `ℂ`, `((S.complexDualSemigroup hS hrefl).complexGenerator ...) =
S.complexDualGenerator hS`. -/
theorem complexDualSemigroup_complexGenerator_eq [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (S.complexDualSemigroup hS hrefl).complexGenerator
        (S.isComplexLinear_complexDualSemigroup hS hrefl) =
      S.complexDualGenerator hS := by
  set Sstar := S.complexDualSemigroup hS hrefl
  set hSstar := S.isComplexLinear_complexDualSemigroup hS hrefl
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set z₀ : ℂ := ((ω + 1 : ℝ) : ℂ)
  have hz₀_re : ω < z₀.re := by simp [z₀]
  have hb_star : Sstar.HasGrowthBound ω M := hb.complexDualSemigroup hS hrefl
  have hz₀_S : z₀ ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb hz₀_re
  have hz₀_Sstar : z₀ ∈ (Sstar.complexGenerator hSstar).resolventSet :=
    Sstar.mem_resolventSet_complexGenerator hSstar hb_star hz₀_re
  have hres_eq : (Sstar.complexGenerator hSstar).resolvent z₀ =
      ContinuousLinearMap.precomp ℂ ((S.complexGenerator hS).resolvent z₀) := by
    ext φ x
    have hint_star : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(z₀ * (t : ℂ))) • Sstar.realOperator t φ) (Set.Ioi 0) :=
      (Sstar.integrableOn_resolvent_integrand hb_star (ω + 1) (lt_add_one ω) φ).congr
        (ae_of_all _ fun t ↦ by
          simp only [z₀, ← Complex.coe_smul, Complex.ofReal_exp, Complex.ofReal_neg,
            Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one])
    have hint_S : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(z₀ * (t : ℂ))) • S.realOperator t x) (Set.Ioi 0) :=
      (S.integrableOn_resolvent_integrand hb (ω + 1) (lt_add_one ω) x).congr
        (ae_of_all _ fun t ↦ by
          simp only [z₀, ← Complex.coe_smul, Complex.ofReal_exp, Complex.ofReal_neg,
            Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one])
    have hcomm₁ := ((NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ).integral_comp_comm
      hint_star.integrable
    have hcomm₂ := (φ.restrictScalars ℝ).integral_comp_comm hint_S.integrable
    change (NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ
        ((Sstar.complexGenerator hSstar).resolvent z₀ φ) =
      (φ.restrictScalars ℝ) ((S.complexGenerator hS).resolvent z₀ x)
    rw [Sstar.resolvent_complexGenerator_apply hSstar hb_star hz₀_re φ, ← hcomm₁,
      S.resolvent_complexGenerator_apply hS hb hz₀_re x, ← hcomm₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    change ((Complex.exp (-(z₀ * (t : ℂ))) • Sstar.realOperator t φ) x) =
      φ (Complex.exp (-(z₀ * (t : ℂ))) • S.realOperator t x)
    rw [smul_apply, S.complexDualSemigroup_realOperator_apply, φ.map_smul, smul_eq_mul]
  have h₁ := LinearPMap.isResolventAt_resolvent hz₀_Sstar
  rw [hres_eq] at h₁
  exact complexLinearPMap_eq_of_isResolventAt h₁
    (S.isResolventAt_complexDualGenerator_precomp hS hz₀_S)

/-- **Banach-transpose intertwining for vector-measure semigroup integrals**: for any complex Borel
measure `ν : ComplexMeasure ℝ` and `x : X`, `φ : StrongDual ℂ X`, whenever `t ↦ S.realOperator t x`
and `t ↦ (S.complexAdjointRealOp hS t φ)` are `|ν|`-integrable on `[0, ∞)`, applying `φ` to the
vector-measure orbit integral equals evaluating the dual vector-measure orbit integral at `x`. -/
theorem apply_vectorMeasure_setIntegral_realOperator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {ν : ComplexMeasure ℝ} (φ : StrongDual ℂ X) (x : X)
    (hx : ν.IntegrableOn (fun t : ℝ ↦ S.realOperator t x) (Set.Ici 0))
    (hφ : ν.IntegrableOn (fun t : ℝ ↦ (S.complexAdjointRealOp hS t).restrictScalars ℝ φ)
      (Set.Ici 0)) :
    φ (∫ᵛ t in Set.Ici (0 : ℝ), S.realOperator t x
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν]) =
      (∫ᵛ t in Set.Ici (0 : ℝ), (S.complexAdjointRealOp hS t).restrictScalars ℝ φ
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ :
          ℂ →L[ℝ] StrongDual ℂ X →L[ℝ] StrongDual ℂ X).flip; ν]) x := by
  have hlhs := MeasureTheory.VectorMeasure.map_integral_comp_eq_integral_mapRangeL
    (ν.restrict (Set.Ici 0)) hx (ContinuousLinearMap.id ℝ X) (ContinuousLinearMap.id ℝ ℂ)
    (φ.restrictScalars ℝ)
    (B := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip)
    (B' := (ContinuousLinearMap.mul ℝ ℂ).comp (φ.restrictScalars ℝ))
    (fun y c ↦ by
      change φ (c • y) = (φ y) * c
      rw [φ.map_smul, smul_eq_mul, mul_comm])
  have hrhs := MeasureTheory.VectorMeasure.map_integral_comp_eq_integral_mapRangeL
    (ν.restrict (Set.Ici 0)) hφ (ContinuousLinearMap.id ℝ (StrongDual ℂ X))
    (ContinuousLinearMap.id ℝ ℂ)
    ((NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ)
    (B := (ContinuousLinearMap.lsmul ℝ ℂ :
      ℂ →L[ℝ] StrongDual ℂ X →L[ℝ] StrongDual ℂ X).flip)
    (B' := (ContinuousLinearMap.mul ℝ ℂ).comp
      ((NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ))
    (fun ψ c ↦ by
      change (c • ψ) x = (ψ x) * c
      rw [smul_apply, smul_eq_mul, mul_comm])
  have hid_map : MeasureTheory.VectorMeasure.mapRangeL (ContinuousLinearMap.id ℝ ℂ)
      (ν.restrict (Set.Ici 0)) = ν.restrict (Set.Ici 0) := by
    ext s; simp
  simp only [ContinuousLinearMap.id_apply, hid_map] at hlhs hrhs
  change (φ.restrictScalars ℝ) _ =
    ((NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ) _
  rw [hlhs, hrhs, ← MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp hx,
    ← MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp hφ]
  refine MeasureTheory.VectorMeasure.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [NormedSpace.dual_def]

end StronglyContinuousSemigroup
end ReflexiveDual

/-! ### 4. Infinite-dimensional sequence-space witness on `ℓ²(ℕ; ℂ)` -/

section Witness

private theorem memℓp_two_complex_harmonic :
    Memℓp (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsum := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one,
    show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow, one_pow]; push_cast; rfl

private lemma norm_exp_neg_mul_complex_le (t : ℝ≥0) (n : ℕ) :
    ‖Complex.exp (-((t : ℂ) * ((n : ℂ) + 1))) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_exp]
  have hre : (-((t : ℂ) * ((n : ℂ) + 1))).re = -((t : ℝ) * ((n : ℝ) + 1)) := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg t.coe_nonneg (by positivity))

private def complexLpHeatOp (t : ℝ≥0) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun n : ℕ ↦ Complex.exp (-((t : ℂ) * ((n : ℂ) + 1))) • ContinuousLinearMap.id ℂ ℂ)
    zero_le_one (norm_exp_neg_mul_complex_le t)

private lemma complexLpHeatOp_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    complexLpHeatOp t x n = Complex.exp (-((t : ℂ) * ((n : ℂ) + 1))) * x n := by
  simp [complexLpHeatOp]

/-- Diagonal heat-type contraction semigroup `S(t) x_n = e^{-t(n + 1)} x_n` on `ℓ²(ℕ; ℂ)`. -/
def complexLpTwoHeatSemigroup : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun t := (complexLpHeatOp t).restrictScalars ℝ
  map_zero' := by ext x n; simp [complexLpHeatOp_apply]
  map_add' s t := by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      complexLpHeatOp_apply, NNReal.coe_add, Complex.ofReal_add]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  continuousAt_zero' x := by
    let D : Set (lp (fun _ : ℕ ↦ ℂ) 2) :=
      {y | ∃ (s : Finset ℕ) (a : ℕ → ℂ), y = ∑ i ∈ s, lp.single 2 i (a i)}
    have hD : Dense D := fun y ↦ mem_closure_of_tendsto
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y)
      (Eventually.of_forall fun s ↦ ⟨s, y, rfl⟩)
    have hzero : (complexLpHeatOp 0).restrictScalars ℝ = ContinuousLinearMap.id ℝ _ := by
      ext y i; simp [complexLpHeatOp_apply]
    rw [ContinuousAt, hzero]
    refine ContinuousLinearMap.tendsto_apply_of_dense (C := (1 : ℝ)) hD
      (Eventually.of_forall fun t ↦ ?_) ?_ x
    · rw [ContinuousLinearMap.norm_restrictScalars]
      exact lp.norm_mapCLM_le 2 _ zero_le_one (norm_exp_neg_mul_complex_le t)
    · rintro y ⟨s, a, rfl⟩
      simp_rw [map_sum, ContinuousLinearMap.id_apply]
      refine tendsto_finsetSum s fun i _ ↦ ?_
      have hsingle : ∀ t : ℝ≥0, ((complexLpHeatOp t).restrictScalars ℝ) (lp.single 2 i (a i)) =
          (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 i)
            (Complex.exp (-(((t : ℝ) : ℂ) * ((i : ℂ) + 1))) * a i) := fun t ↦ by
        ext j
        rw [ContinuousLinearMap.coe_restrictScalars', complexLpHeatOp_apply]
        dsimp only [lp.singleContinuousLinearMap_apply, lp.single_apply]
        by_cases h : j = i
        · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
      simp_rw [hsingle]
      have hcont : Continuous fun t : ℝ≥0 ↦
          (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 i)
            (Complex.exp (-(((t : ℝ) : ℂ) * ((i : ℂ) + 1))) * a i) := by fun_prop
      simpa using hcont.tendsto 0

/-- Complex linearity of `complexLpTwoHeatSemigroup`. -/
theorem isComplexLinear_complexLpTwoHeatSemigroup :
    complexLpTwoHeatSemigroup.IsComplexLinear :=
  complexLpTwoHeatSemigroup.isComplexLinear_iff.mpr fun t c x ↦ (complexLpHeatOp t).map_smul c x

/-- Concrete infinite-dimensional non-vacuity witness on `ℓ²(ℕ; ℂ)`: `complexLpTwoHeatSemigroup`
satisfies the complex reflexive dual semigroup theorem (`complexSunDualSubmodule = ⊤`,
generator equality, and `σ(A*) = σ(A)`), while its complex dual domain is a proper dense submodule
(`⊥ < complexDualDomain < complexSunDualSubmodule = ⊤`). -/
theorem exists_complexDualSemigroup_witness_lp_two :
    let S := complexLpTwoHeatSemigroup
    let hS := isComplexLinear_complexLpTwoHeatSemigroup
    have hrefl : Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
      lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (ι := ℕ)
        (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
    S.complexSunDualSubmodule hS = ⊤ ∧
      Dense (S.complexDualDomain hS : Set (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      (S.complexDualSemigroup hS hrefl).complexGenerator
          (S.isComplexLinear_complexDualSemigroup hS hrefl) =
        S.complexDualGenerator hS ∧
      (S.complexDualGenerator hS).spectrum = (S.complexGenerator hS).spectrum ∧
      S.complexDualDomain hS < S.complexSunDualSubmodule hS := by
  intro S hS hrefl
  have hsun : S.complexSunDualSubmodule hS = ⊤ :=
    S.complexSunDualSubmodule_eq_top_of_reflexive hS hrefl
  have hdense := S.dense_complexDualDomain_of_reflexive hS hrefl
  have hgen := S.complexDualSemigroup_complexGenerator_eq hS hrefl
  have hspec := S.complexDualGenerator_spectrum_eq hS
  refine ⟨hsun, hdense, hgen, hspec, lt_of_le_of_ne
    (S.complexDualDomain_le_complexSunDualSubmodule hS) fun heq ↦ ?_⟩
  let w_harm : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1), memℓp_two_complex_harmonic⟩
  let φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) w_harm
  have hφ_mem : φ ∈ S.complexDualDomain hS := by rw [heq, hsun]; exact Submodule.mem_top
  obtain ⟨ψ, hψ⟩ := (S.mem_complexDualDomain_iff hS φ).mp hφ_mem
  have hψ_single (n : ℕ) : ψ (lp.single 2 n (1 : ℂ)) = -1 := by
    let e_n : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
    have horb : ∀ t : ℝ, 0 ≤ t →
        S.realOperator t e_n = Complex.exp (-((t : ℂ) * ((n : ℂ) + 1))) • e_n := fun t ht ↦ by
      ext j
      rw [S.realOperator_def]
      change complexLpHeatOp t.toNNReal e_n j = _
      rw [complexLpHeatOp_apply, Real.coe_toNNReal t ht, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = n <;> simp [e_n, lp.single_apply, hj]
    have hderiv : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t e_n)
        ((-((n : ℂ) + 1)) • e_n) (Set.Ici 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * ((n : ℂ) + 1))))
          (-((n : ℂ) + 1)) 0 := by
        have hd := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-((n : ℂ) + 1))).cexp
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t : ℝ ↦ ?_)).congr_deriv ?_
        · dsimp only [id]; congr 1; ring
        · simp
      exact (h1.smul_const e_n).hasDerivWithinAt.congr (fun t ht ↦ horb t ht) (horb 0 le_rfl)
    obtain ⟨he_domR, he_gen⟩ := (S.realOperator_hasDerivWithinAt_zero_iff e_n _).mp hderiv
    have he_domC : e_n ∈ (S.complexGenerator hS).domain := by
      rwa [S.complexGenerator_domain, S.mem_complexDomain_iff]
    have hval := hψ ⟨e_n, he_domC⟩
    have hgen_eq : S.complexGenerator hS ⟨e_n, he_domC⟩ = (-((n : ℂ) + 1)) • e_n :=
      (S.complexGenerator_apply hS ⟨e_n, he_domC⟩).trans he_gen
    rw [hgen_eq, map_smul, smul_eq_mul] at hval
    have hw_n : w_harm n = (1 : ℂ) / ((n : ℂ) + 1) := rfl
    have hφ_en : φ e_n = (1 : ℂ) / ((n : ℂ) + 1) := by
      dsimp only [φ, e_n]
      rw [InnerProductSpace.toDual_apply_apply, lp.inner_single_right, RCLike.inner_apply,
        one_mul, hw_n, map_div₀, map_one, map_add, Complex.conj_natCast, map_one]
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hφ_en] at hval
    exact hval.symm.trans (by field_simp [hne])
  let N : ℕ := Nat.floor (‖ψ‖ ^ 2) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ n ∈ Finset.range N, lp.single 2 n (-1 : ℂ)
  have hψu : ψ u = (N : ℂ) := by
    rw [map_sum, Finset.sum_congr rfl fun n _ ↦ by
      rw [lp.single_neg, map_neg, hψ_single n, neg_neg]]; simp
  have hu_sq : ‖u‖ ^ 2 = (N : ℝ) := by
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2)
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fun _ ↦ (-1 : ℂ)) (Finset.range N)
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at h; simpa [u, Real.rpow_two] using h
  have hle : (N : ℝ) ≤ ‖ψ‖ * ‖u‖ :=
    (show (N : ℝ) = ‖ψ u‖ by rw [hψu, Complex.norm_natCast]).trans_le (ψ.le_opNorm u)
  have hsq : (N : ℝ) ^ 2 ≤ ‖ψ‖ ^ 2 * (N : ℝ) :=
    (pow_le_pow_left₀ hN_pos.le hle 2).trans_eq (by rw [mul_pow, hu_sq])
  exact not_lt_of_ge (by nlinarith : (N : ℝ) ≤ ‖ψ‖ ^ 2)
    (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _)

end Witness

end TauCeti.Semigroups
end
