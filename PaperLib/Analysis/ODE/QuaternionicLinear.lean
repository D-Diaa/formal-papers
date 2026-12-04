module

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Monoid

/-!
# Quaternionic Linear Differential Equations, Fundamental Matrices, and Variation of Constants

This module develops the foundational theory of finite-dimensional linear ordinary differential
equations over the non-commutative division ring of real quaternions `ℍ[ℝ]`, both on arbitrary
order-connected real intervals `J ⊆ ℝ` and globally on `ℝ`:

1. **Solution predicates and column/unit characterization**: `ODE.IsQuatHomogSolOn`,
   `ODE.IsQuatNonhomogSolOn`, `ODE.IsQuatSolMatrixOn`, `ODE.IsQuatFundMatrixOn`, and
   `ODE.IsQuatNormalFundMatrixOn`, together with the columnwise ODE equivalence
   (`ODE.isQuatSolMatrixOn_iff_cols`), the right `ℍ[ℝ]ᵐᵒᵖ`-linear independence characterization of
   invertibility for quaternionic matrices (`ODE.linearIndependent_col_iff_isUnit_quaternion` via
   `FiniteDimensional ℝ (n → ℍ[ℝ])` and `ℍ[ℝ]ᵐᵒᵖ`-linearity of `Matrix.mulVec`), and the closure
   of homogeneous solutions as a right `ℍ[ℝ]ᵐᵒᵖ`-submodule (`ODE.quatHomogSolSubmoduleOn`).
2. **Propagator identification, order-connected dichotomy, and matrix-inverse calculus**:
   identification of matrix solutions with `TauCeti.linearPropagator`
   (`ODE.isQuatSolMatrixOn_eq_linearPropagator_mul`), uniform invertibility dichotomies on arbitrary
   order-connected intervals (`ODE.isUnit_iff_of_isQuatSolMatrixOn`,
   `ODE.isQuatFundMatrixOn_iff_exists_isUnit`, `ODE.isQuatFundMatrixOn_iff_func_linearIndependent`),
   existence and uniqueness of normal fundamental matrices on `[a, b]` and `Set.univ`
   (`ODE.exists_isQuatNormalFundMatrixOn_Icc`, `ODE.exists_isQuatNormalFundMatrixOn_univ`,
   `ODE.eqOn_of_isQuatNormalFundMatrixOn`), and the continuity and differential equation for
   `Ring.inverse ∘ Φ` (`ODE.continuousOn_ringInverse_of_isQuatFundMatrixOn`,
   `ODE.hasDerivWithinAt_ringInverse_of_isQuatFundMatrixOn`).
3. **Homogeneous representation, variation of constants, and initial value problems**:
   general and normal homogeneous representation
   (`ODE.eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn`, `ODE.eq_mulVec_of_isQuatHomogSolOn`,
   `ODE.isQuatHomogSolOn_iff_eq_mulVec`, `ODE.existsUnique_mulVec_of_isQuatHomogSolOn`), affine
   superposition (`ODE.isQuatNonhomogSolOn_iff_eq_mulVec_add`,
   `ODE.existsUnique_mulVec_add_of_isQuatNonhomogSolOn`), variation of constants
   (`ODE.isQuatNonhomogSolOn_variationOfConstants`,
   `ODE.isQuatNonhomogSolOn_iff_variationOfConstants`,
   `ODE.existsUnique_variationOfConstants_of_isQuatNonhomogSolOn`), and initial value problems
   (`ODE.isQuatNonhomogSolOn_ivp_iff`, `ODE.existsUnique_isQuatNonhomogSolOn_ivp_Icc`,
   `ODE.existsUnique_isQuatNonhomogSol_ivp_univ`).

## Main declarations

* `ODE.IsQuatHomogSolOn`, `ODE.IsQuatNonhomogSolOn`, `ODE.IsQuatSolMatrixOn`,
  `ODE.IsQuatFundMatrixOn`, `ODE.IsQuatNormalFundMatrixOn`, `ODE.quatHomogSolSubmoduleOn`.
* `ODE.isQuatSolMatrixOn_iff_cols`, `ODE.linearIndependent_col_iff_isUnit_quaternion`,
  `ODE.isQuatFundMatrixOn_iff_isUnit`.
* `ODE.isQuatSolMatrixOn_eq_linearPropagator_mul`,
  `ODE.eq_linearPropagator_mulVec_of_isQuatHomogSolOn`,
  `ODE.isQuatNormalFundMatrixOn_linearPropagator_extendIcc`,
  `ODE.isQuatNormalFundMatrixOn_linearPropagator_univ`.
* `ODE.isUnit_iff_of_isQuatSolMatrixOn`, `ODE.isQuatFundMatrixOn_iff_isUnit_at`,
  `ODE.isQuatFundMatrixOn_iff_exists_isUnit`, `ODE.eq_zero_of_isQuatHomogSolOn_of_eq_zero`,
  `ODE.isQuatFundMatrixOn_iff_func_linearIndependent`,
  `ODE.exists_isQuatNormalFundMatrixOn_Icc`, `ODE.exists_isQuatNormalFundMatrixOn_univ`,
  `ODE.eqOn_of_isQuatNormalFundMatrixOn`, `ODE.continuousOn_ringInverse_of_isQuatFundMatrixOn`,
  `ODE.hasDerivWithinAt_ringInverse_of_isQuatFundMatrixOn`.
* `ODE.eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn`, `ODE.eq_mulVec_of_isQuatHomogSolOn`,
  `ODE.isQuatHomogSolOn_iff_eq_mulVec`, `ODE.existsUnique_mulVec_of_isQuatHomogSolOn`,
  `ODE.isQuatNonhomogSolOn_iff_eq_mulVec_add`, `ODE.existsUnique_mulVec_add_of_isQuatNonhomogSolOn`,
  `ODE.isQuatNonhomogSolOn_variationOfConstants`,
  `ODE.isQuatNonhomogSolOn_iff_variationOfConstants`,
  `ODE.existsUnique_variationOfConstants_of_isQuatNonhomogSolOn`, `ODE.isQuatNonhomogSolOn_ivp_iff`,
  `ODE.existsUnique_isQuatNonhomogSolOn_ivp_Icc`, `ODE.existsUnique_isQuatNonhomogSol_ivp_univ`.
-/

public section

namespace ODE

open Set intervalIntegral
open scoped Quaternion Matrix Matrix.Norms.Operator Topology

/-! ### 1. Quaternionic Linear ODE Solution Concepts -/

section SolutionDefs

variable {n : Type*} [Fintype n]

/-- A vector curve `x : ℝ → n → ℍ[ℝ]` solves the homogeneous quaternionic linear differential
equation `x'(t) = A(t) x(t)` on `J ⊆ ℝ` if `HasDerivWithinAt x (A t *ᵥ x t) J t` holds at every
`t ∈ J`. -/
def IsQuatHomogSolOn (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) (x : ℝ → n → ℍ[ℝ]) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t) J t

/-- Unfolded formula for `ODE.IsQuatHomogSolOn`. -/
theorem isQuatHomogSolOn_def (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) (x : ℝ → n → ℍ[ℝ]) :
    IsQuatHomogSolOn A J x = (∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t) J t) := by rfl

/-- Characterization of `ODE.IsQuatHomogSolOn` by pointwise `HasDerivWithinAt`. -/
@[grind =]
theorem isQuatHomogSolOn_iff {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]} :
    IsQuatHomogSolOn A J x ↔ ∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t) J t := by rfl

/-- Every curve vacuously solves the homogeneous quaternionic linear ODE on `∅`. -/
@[simp]
theorem isQuatHomogSolOn_empty (A : ℝ → Matrix n n ℍ[ℝ]) (x : ℝ → n → ℍ[ℝ]) :
    IsQuatHomogSolOn A ∅ x := fun _ h ↦ False.elim h

/-- Subset monotonicity for `ODE.IsQuatHomogSolOn`. -/
theorem IsQuatHomogSolOn.mono {A : ℝ → Matrix n n ℍ[ℝ]} {S T : Set ℝ} {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A T x) (hST : S ⊆ T) : IsQuatHomogSolOn A S x :=
  fun t ht ↦ (hx t (hST ht)).mono hST

/-- Congruence of `ODE.IsQuatHomogSolOn` under pointwise equality on `J`. -/
theorem IsQuatHomogSolOn.congr {A B : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x y : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (hAB : Set.EqOn A B J) (hxy : Set.EqOn x y J) :
    IsQuatHomogSolOn B J y := by
  intro t ht
  refine ((hx t ht).congr hxy.symm (hxy ht).symm).congr_deriv ?_
  rw [hAB ht, hxy ht]

/-- Every homogeneous quaternionic ODE solution on `J` is continuous on `J`. -/
theorem IsQuatHomogSolOn.continuousOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatHomogSolOn A J x) : ContinuousOn x J :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- A vector curve `x : ℝ → n → ℍ[ℝ]` solves the nonhomogeneous quaternionic linear differential
equation `x'(t) = A(t) x(t) + f(t)` on `J ⊆ ℝ` if `HasDerivWithinAt x (A t *ᵥ x t + f t) J t`
holds at every `t ∈ J`. -/
def IsQuatNonhomogSolOn (A : ℝ → Matrix n n ℍ[ℝ]) (f : ℝ → n → ℍ[ℝ]) (J : Set ℝ)
    (x : ℝ → n → ℍ[ℝ]) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t + f t) J t

/-- Unfolded formula for `ODE.IsQuatNonhomogSolOn`. -/
theorem isQuatNonhomogSolOn_def (A : ℝ → Matrix n n ℍ[ℝ]) (f : ℝ → n → ℍ[ℝ]) (J : Set ℝ)
    (x : ℝ → n → ℍ[ℝ]) :
    IsQuatNonhomogSolOn A f J x = (∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t + f t) J t) := by rfl

/-- Characterization of `ODE.IsQuatNonhomogSolOn` by pointwise `HasDerivWithinAt`. -/
@[grind =]
theorem isQuatNonhomogSolOn_iff {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ}
    {x : ℝ → n → ℍ[ℝ]} :
    IsQuatNonhomogSolOn A f J x ↔ ∀ t ∈ J, HasDerivWithinAt x (A t *ᵥ x t + f t) J t := by rfl

/-- Every curve vacuously solves the nonhomogeneous quaternionic linear ODE on `∅`. -/
@[simp]
theorem isQuatNonhomogSolOn_empty (A : ℝ → Matrix n n ℍ[ℝ]) (f : ℝ → n → ℍ[ℝ])
    (x : ℝ → n → ℍ[ℝ]) : IsQuatNonhomogSolOn A f ∅ x := fun _ h ↦ False.elim h

/-- With zero forcing `f = 0`, `ODE.IsQuatNonhomogSolOn` reduces to `ODE.IsQuatHomogSolOn`. -/
@[simp]
theorem isQuatNonhomogSolOn_zero_right (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ)
    (x : ℝ → n → ℍ[ℝ]) : IsQuatNonhomogSolOn A 0 J x ↔ IsQuatHomogSolOn A J x := by
  simp only [isQuatNonhomogSolOn_iff, isQuatHomogSolOn_iff, Pi.zero_apply, add_zero]

/-- Viewing a homogeneous solution as a nonhomogeneous solution with `f = 0`. -/
theorem IsQuatHomogSolOn.isQuatNonhomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatHomogSolOn A J x) : IsQuatNonhomogSolOn A 0 J x :=
  (isQuatNonhomogSolOn_zero_right A J x).2 hx

/-- Subset monotonicity for `ODE.IsQuatNonhomogSolOn`. -/
theorem IsQuatNonhomogSolOn.mono {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]} {S T : Set ℝ}
    {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f T x) (hST : S ⊆ T) :
    IsQuatNonhomogSolOn A f S x :=
  fun t ht ↦ (hx t (hST ht)).mono hST

/-- Congruence of `ODE.IsQuatNonhomogSolOn` under pointwise equality on `J`. -/
theorem IsQuatNonhomogSolOn.congr {A B : ℝ → Matrix n n ℍ[ℝ]} {f g : ℝ → n → ℍ[ℝ]} {J : Set ℝ}
    {x y : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f J x) (hAB : Set.EqOn A B J)
    (hfg : Set.EqOn f g J) (hxy : Set.EqOn x y J) : IsQuatNonhomogSolOn B g J y := by
  intro t ht
  refine ((hx t ht).congr hxy.symm (hxy ht).symm).congr_deriv ?_
  rw [hAB ht, hfg ht, hxy ht]

/-- Every nonhomogeneous quaternionic ODE solution on `J` is continuous on `J`. -/
theorem IsQuatNonhomogSolOn.continuousOn {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f J x) : ContinuousOn x J :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- A matrix curve `Φ : ℝ → Matrix n n ℍ[ℝ]` is a **solution matrix** of `Φ' = A * Φ` on `J ⊆ ℝ`
if `HasDerivWithinAt Φ (A t * Φ t) J t` holds at every `t ∈ J`. -/
def IsQuatSolMatrixOn (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) (Φ : ℝ → Matrix n n ℍ[ℝ]) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt Φ (A t * Φ t) J t

/-- Unfolded formula for `ODE.IsQuatSolMatrixOn`. -/
theorem isQuatSolMatrixOn_def (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ)
    (Φ : ℝ → Matrix n n ℍ[ℝ]) :
    IsQuatSolMatrixOn A J Φ = (∀ t ∈ J, HasDerivWithinAt Φ (A t * Φ t) J t) := by rfl

/-- Characterization of `ODE.IsQuatSolMatrixOn` by pointwise `HasDerivWithinAt`. -/
@[grind =]
theorem isQuatSolMatrixOn_iff {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatSolMatrixOn A J Φ ↔ ∀ t ∈ J, HasDerivWithinAt Φ (A t * Φ t) J t := by rfl

/-- Every matrix curve vacuously satisfies `ODE.IsQuatSolMatrixOn` on `∅`. -/
@[simp]
theorem isQuatSolMatrixOn_empty (A : ℝ → Matrix n n ℍ[ℝ]) (Φ : ℝ → Matrix n n ℍ[ℝ]) :
    IsQuatSolMatrixOn A ∅ Φ := fun _ h ↦ False.elim h

/-- Subset monotonicity for `ODE.IsQuatSolMatrixOn`. -/
theorem IsQuatSolMatrixOn.mono {A : ℝ → Matrix n n ℍ[ℝ]} {S T : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A T Φ) (hST : S ⊆ T) :
    IsQuatSolMatrixOn A S Φ :=
  fun t ht ↦ (hΦ t (hST ht)).mono hST

/-- Congruence of `ODE.IsQuatSolMatrixOn` under pointwise equality on `J`. -/
theorem IsQuatSolMatrixOn.congr {A B : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ Ψ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A J Φ) (hAB : Set.EqOn A B J)
    (hΦΨ : Set.EqOn Φ Ψ J) : IsQuatSolMatrixOn B J Ψ := by
  intro t ht
  refine ((hΦ t ht).congr hΦΨ.symm (hΦΨ ht).symm).congr_deriv ?_
  rw [hAB ht, hΦΨ ht]

/-- Every quaternionic solution matrix on `J` is continuous on `J`. -/
theorem IsQuatSolMatrixOn.continuousOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A J Φ) : ContinuousOn Φ J :=
  fun t ht ↦ (hΦ t ht).continuousWithinAt

/-- A matrix curve `Φ : ℝ → Matrix n n ℍ[ℝ]` is a **fundamental matrix** of `x' = A x` on `J` if
it is a solution matrix on `J` and its columns `(Φ t).col` are right `ℍ[ℝ]ᵐᵒᵖ`-linearly
independent at every `t ∈ J`. -/
def IsQuatFundMatrixOn (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) (Φ : ℝ → Matrix n n ℍ[ℝ]) : Prop :=
  IsQuatSolMatrixOn A J Φ ∧ ∀ t ∈ J, LinearIndependent ℍ[ℝ]ᵐᵒᵖ (Φ t).col

/-- Unfolded conjunction defining `ODE.IsQuatFundMatrixOn`. -/
theorem isQuatFundMatrixOn_def (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ)
    (Φ : ℝ → Matrix n n ℍ[ℝ]) :
    IsQuatFundMatrixOn A J Φ =
      (IsQuatSolMatrixOn A J Φ ∧ ∀ t ∈ J, LinearIndependent ℍ[ℝ]ᵐᵒᵖ (Φ t).col) := by rfl

/-- Characterization of `ODE.IsQuatFundMatrixOn`. -/
@[grind =]
theorem isQuatFundMatrixOn_iff {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatFundMatrixOn A J Φ ↔
      IsQuatSolMatrixOn A J Φ ∧ ∀ t ∈ J, LinearIndependent ℍ[ℝ]ᵐᵒᵖ (Φ t).col := by rfl

/-- Every matrix curve vacuously satisfies `ODE.IsQuatFundMatrixOn` on `∅`. -/
@[simp]
theorem isQuatFundMatrixOn_empty (A : ℝ → Matrix n n ℍ[ℝ]) (Φ : ℝ → Matrix n n ℍ[ℝ]) :
    IsQuatFundMatrixOn A ∅ Φ := ⟨isQuatSolMatrixOn_empty A Φ, fun _ h ↦ False.elim h⟩

/-- Projection from `ODE.IsQuatFundMatrixOn` to `ODE.IsQuatSolMatrixOn`. -/
theorem IsQuatFundMatrixOn.isQuatSolMatrixOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) : IsQuatSolMatrixOn A J Φ :=
  hΦ.1

/-- Column linear independence projection from `ODE.IsQuatFundMatrixOn`. -/
theorem IsQuatFundMatrixOn.linearIndependent_col {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {t : ℝ} (ht : t ∈ J) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ (Φ t).col :=
  hΦ.2 t ht

/-- Subset monotonicity for `ODE.IsQuatFundMatrixOn`. -/
theorem IsQuatFundMatrixOn.mono {A : ℝ → Matrix n n ℍ[ℝ]} {S T : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A T Φ) (hST : S ⊆ T) :
    IsQuatFundMatrixOn A S Φ :=
  ⟨hΦ.1.mono hST, fun t ht ↦ hΦ.2 t (hST ht)⟩

/-- Every quaternionic fundamental matrix on `J` is continuous on `J`. -/
theorem IsQuatFundMatrixOn.continuousOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) : ContinuousOn Φ J :=
  hΦ.1.continuousOn

/-- A matrix curve `Φ : ℝ → Matrix n n ℍ[ℝ]` is a **normal fundamental matrix** at basepoint
`t₀ ∈ J` if it is a fundamental matrix on `J` with `Φ t₀ = 1`. -/
def IsQuatNormalFundMatrixOn [DecidableEq n] (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) (t₀ : ℝ)
    (Φ : ℝ → Matrix n n ℍ[ℝ]) : Prop :=
  IsQuatFundMatrixOn A J Φ ∧ t₀ ∈ J ∧ Φ t₀ = 1

/-- Unfolded conjunction defining `ODE.IsQuatNormalFundMatrixOn`. -/
theorem isQuatNormalFundMatrixOn_def [DecidableEq n] (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ)
    (t₀ : ℝ) (Φ : ℝ → Matrix n n ℍ[ℝ]) :
    IsQuatNormalFundMatrixOn A J t₀ Φ =
      (IsQuatFundMatrixOn A J Φ ∧ t₀ ∈ J ∧ Φ t₀ = 1) := by rfl

/-- Characterization of `ODE.IsQuatNormalFundMatrixOn`. -/
@[grind =]
theorem isQuatNormalFundMatrixOn_iff [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatNormalFundMatrixOn A J t₀ Φ ↔ IsQuatFundMatrixOn A J Φ ∧ t₀ ∈ J ∧ Φ t₀ = 1 := by rfl

/-- No matrix curve is a normal fundamental matrix on `∅`. -/
@[simp]
theorem isQuatNormalFundMatrixOn_empty [DecidableEq n] (A : ℝ → Matrix n n ℍ[ℝ]) (t₀ : ℝ)
    (Φ : ℝ → Matrix n n ℍ[ℝ]) : ¬ IsQuatNormalFundMatrixOn A ∅ t₀ Φ :=
  fun h ↦ h.2.1

/-- Projection from `ODE.IsQuatNormalFundMatrixOn` to `ODE.IsQuatFundMatrixOn`. -/
theorem IsQuatNormalFundMatrixOn.isQuatFundMatrixOn [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {J : Set ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatNormalFundMatrixOn A J t₀ Φ) :
    IsQuatFundMatrixOn A J Φ := hΦ.1

/-- Projection from `ODE.IsQuatNormalFundMatrixOn` to `ODE.IsQuatSolMatrixOn`. -/
theorem IsQuatNormalFundMatrixOn.isQuatSolMatrixOn [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {J : Set ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatNormalFundMatrixOn A J t₀ Φ) :
    IsQuatSolMatrixOn A J Φ := hΦ.1.1

/-- Basepoint membership from `ODE.IsQuatNormalFundMatrixOn`. -/
theorem IsQuatNormalFundMatrixOn.mem [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatNormalFundMatrixOn A J t₀ Φ) : t₀ ∈ J :=
  hΦ.2.1

/-- Identity normalization `Φ t₀ = 1` from `ODE.IsQuatNormalFundMatrixOn`. -/
theorem IsQuatNormalFundMatrixOn.apply_self [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]}
    {J : Set ℝ} {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatNormalFundMatrixOn A J t₀ Φ) :
    Φ t₀ = 1 :=
  hΦ.2.2

/-- Subset monotonicity for `ODE.IsQuatNormalFundMatrixOn` when the basepoint remains in `S`. -/
theorem IsQuatNormalFundMatrixOn.mono [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {S T : Set ℝ}
    {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatNormalFundMatrixOn A T t₀ Φ) (hST : S ⊆ T)
    (ht₀ : t₀ ∈ S) : IsQuatNormalFundMatrixOn A S t₀ Φ :=
  ⟨hΦ.1.mono hST, ht₀, hΦ.2.2⟩

end SolutionDefs

/-! ### 2. Column Equivalence, Quaternionic Invertibility, and Algebraic Closure -/

section AlgebraAndClosure

variable {n : Type*} [Fintype n]

private def evalMatrixCLM (i j : n) : Matrix n n ℍ[ℝ] →L[ℝ] ℍ[ℝ] where
  toLinearMap :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_apply_apply i j

omit [Fintype n] in
private theorem evalMatrixCLM_apply (i j : n) (M : Matrix n n ℍ[ℝ]) :
    evalMatrixCLM i j M = M i j := rfl

private theorem eq_sum_smul_single [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℍ[ℝ]) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

omit [Fintype n] in
private theorem hasDerivWithinAt_matrix_iff [Finite n]
    {X : ℝ → Matrix n n ℍ[ℝ]} {X' : Matrix n n ℍ[ℝ]} {J : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' J t ↔
      ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) J t := by
  have : Fintype n := Fintype.ofFinite n
  classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℍ[ℝ]))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℍ[ℝ])) J t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℍ[ℝ]))
  rwa [show (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℍ[ℝ])) = X from
    funext fun s ↦ (eq_sum_smul_single (X s)).symm, ← eq_sum_smul_single X'] at hd

private theorem mul_col_eq_mulVec (A B : Matrix n n ℍ[ℝ]) (j : n) :
    (A * B).col j = A *ᵥ B.col j := by
  funext i
  simp [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Columnwise ODE characterization.** A matrix curve `Φ : ℝ → Matrix n n ℍ[ℝ]` solves
`Φ' = A * Φ` on `J` if and only if each column `t ↦ (Φ t).col j` solves `x' = A *ᵥ x` on `J`. -/
theorem isQuatSolMatrixOn_iff_cols {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatSolMatrixOn A J Φ ↔ ∀ j : n, IsQuatHomogSolOn A J (fun t ↦ (Φ t).col j) := by
  simp only [isQuatSolMatrixOn_iff, hasDerivWithinAt_matrix_iff, isQuatHomogSolOn_iff,
    hasDerivWithinAt_pi]
  constructor
  · intro hΦ j t ht i
    have hi := hΦ t ht i j
    simpa only [Matrix.col_apply, ← congrFun (mul_col_eq_mulVec (A t) (Φ t) j) i] using hi
  · intro hcols t ht i j
    have hi := hcols j t ht i
    simpa only [Matrix.col_apply, ← congrFun (mul_col_eq_mulVec (A t) (Φ t) j) i] using hi

/-- Columnwise characterization of `ODE.IsQuatFundMatrixOn`. -/
theorem isQuatFundMatrixOn_iff_cols {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatFundMatrixOn A J Φ ↔
      (∀ j : n, IsQuatHomogSolOn A J (fun t ↦ (Φ t).col j)) ∧
        ∀ t ∈ J, LinearIndependent ℍ[ℝ]ᵐᵒᵖ (Φ t).col := by
  rw [isQuatFundMatrixOn_iff, isQuatSolMatrixOn_iff_cols]

private def mulVecOpLin (M : Matrix n n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]) :=
  Matrix.mulVecBilin ℍ[ℝ] ℍ[ℝ]ᵐᵒᵖ M

private theorem fintypeLinearCombination_col_eq_mulVec (M : Matrix n n ℍ[ℝ])
    (g : n → ℍ[ℝ]ᵐᵒᵖ) :
    Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ M.col g = M *ᵥ fun j ↦ MulOpposite.unop (g j) := by
  funext i
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
    Matrix.mulVec, dotProduct]
  rfl

/-- Right `ℍ[ℝ]ᵐᵒᵖ`-linear independence of the columns of `M : Matrix n n ℍ[ℝ]` is equivalent to
the triviality of the right-action kernel `{v | M *ᵥ v = 0}`. -/
theorem linearIndependent_col_iff_forall_mulVec_eq_zero_quaternion (M : Matrix n n ℍ[ℝ]) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ M.col ↔ ∀ v : n → ℍ[ℝ], M *ᵥ v = 0 → v = 0 := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  constructor
  · intro hinj v hv
    let g : n → ℍ[ℝ]ᵐᵒᵖ := fun j ↦ MulOpposite.op (v j)
    have h0 : Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ M.col g =
        Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ M.col 0 := by
      rw [fintypeLinearCombination_col_eq_mulVec, fintypeLinearCombination_col_eq_mulVec]
      simp only [Pi.zero_apply, MulOpposite.unop_zero, g, MulOpposite.unop_op]
      change M *ᵥ v = M *ᵥ 0
      rw [hv, Matrix.mulVec_zero]
    have hg := congrFun (hinj h0)
    funext j
    simpa [g] using congrArg MulOpposite.unop (hg j)
  · intro hzero g₁ g₂ hcomb
    have hdiff : Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ M.col (g₁ - g₂) = 0 := by
      rw [map_sub, hcomb, sub_self]
    rw [fintypeLinearCombination_col_eq_mulVec] at hdiff
    have hv := hzero _ hdiff
    funext j
    have hj := congrFun hv j
    simp only [Pi.sub_apply, MulOpposite.unop_sub, Pi.zero_apply, sub_eq_zero] at hj
    exact MulOpposite.unop_injective hj

/-- Right `ℍ[ℝ]ᵐᵒᵖ`-linear independence of the columns of `M : Matrix n n ℍ[ℝ]` is equivalent to
injectivity of `M.mulVec`. -/
theorem linearIndependent_col_iff_injective_mulVec_quaternion (M : Matrix n n ℍ[ℝ]) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ M.col ↔ Function.Injective M.mulVec := by
  rw [linearIndependent_col_iff_forall_mulVec_eq_zero_quaternion]
  constructor
  · intro h v₁ v₂ heq
    have h0 : M *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    exact sub_eq_zero.mp (h _ h0)
  · intro hinj v hv
    exact hinj (hv.trans (Matrix.mulVec_zero M).symm)

/-- **Quaternionic square-matrix invertibility criterion.** A square quaternionic matrix
`M : Matrix n n ℍ[ℝ]` has right `ℍ[ℝ]ᵐᵒᵖ`-linearly independent columns if and only if `M` is a
unit in `Matrix n n ℍ[ℝ]`. -/
theorem linearIndependent_col_iff_isUnit_quaternion [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ M.col ↔ IsUnit M := by
  rw [linearIndependent_col_iff_injective_mulVec_quaternion]
  constructor
  · intro hinj
    let L : (n → ℍ[ℝ]) →ₗ[ℝ] (n → ℍ[ℝ]) := (mulVecOpLin M).restrictScalars ℝ
    have hL_inj : Function.Injective L := hinj
    have hL_surj : Function.Surjective M.mulVec :=
      LinearMap.injective_iff_surjective.mp hL_inj
    obtain ⟨N, hMN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hL_surj
    have hNM : N * M = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      let e : n → ℍ[ℝ] := Pi.single j 1
      have he : M *ᵥ ((N * M) *ᵥ e) = M *ᵥ e := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMN, Matrix.one_mul]
      have hvec : (N * M) *ᵥ e = e := hinj he
      have hcoord := congrFun hvec i
      simpa [e, Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hcoord
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  · rintro ⟨u, rfl⟩ v₁ v₂ h
    have h1 := congrArg (fun w ↦ (↑u⁻¹ : Matrix n n ℍ[ℝ]) *ᵥ w) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h1

/-- Injectivity of `M.mulVec` for `M : Matrix n n ℍ[ℝ]` is equivalent to `IsUnit M`. -/
theorem mulVec_injective_iff_isUnit_quaternion [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    Function.Injective M.mulVec ↔ IsUnit M :=
  (linearIndependent_col_iff_injective_mulVec_quaternion M).symm.trans
    (linearIndependent_col_iff_isUnit_quaternion M)

/-- Triviality of the right-action kernel `{v | M *ᵥ v = 0}` is equivalent to `IsUnit M`. -/
theorem forall_mulVec_eq_zero_iff_isUnit_quaternion [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    (∀ v : n → ℍ[ℝ], M *ᵥ v = 0 → v = 0) ↔ IsUnit M :=
  (linearIndependent_col_iff_forall_mulVec_eq_zero_quaternion M).symm.trans
    (linearIndependent_col_iff_isUnit_quaternion M)

/-- **Unit characterization of quaternionic fundamental matrices.** `Φ` is a fundamental matrix on
`J` if and only if it is a solution matrix on `J` taking invertible values at every `t ∈ J`. -/
theorem isQuatFundMatrixOn_iff_isUnit [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatFundMatrixOn A J Φ ↔ IsQuatSolMatrixOn A J Φ ∧ ∀ t ∈ J, IsUnit (Φ t) := by
  simp only [isQuatFundMatrixOn_iff, linearIndependent_col_iff_isUnit_quaternion]

/-- Pointwise invertibility extracted from `ODE.IsQuatFundMatrixOn`. -/
theorem IsQuatFundMatrixOn.isUnit [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {t : ℝ} (ht : t ∈ J) :
    IsUnit (Φ t) :=
  (isQuatFundMatrixOn_iff_isUnit.1 hΦ).2 t ht

section Closure

/-- The zero curve solves every homogeneous quaternionic linear ODE. -/
@[simp]
theorem isQuatHomogSolOn_zero (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) :
    IsQuatHomogSolOn A J 0 := fun t _ ↦ by
  rw [hasDerivWithinAt_pi]
  intro i
  exact (hasDerivWithinAt_const t J (0 : ℍ[ℝ])).congr_deriv (by
    simp only [Pi.zero_apply, Matrix.mulVec_zero])

/-- Zero solution constructor for `ODE.IsQuatHomogSolOn`. -/
theorem IsQuatHomogSolOn.zero (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) :
    IsQuatHomogSolOn A J 0 := isQuatHomogSolOn_zero A J

/-- Sum of two homogeneous quaternionic ODE solutions on `J`. -/
theorem IsQuatHomogSolOn.add {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x y : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (hy : IsQuatHomogSolOn A J y) : IsQuatHomogSolOn A J (x + y) :=
  fun t ht ↦ by
    simpa only [Pi.add_apply, Matrix.mulVec_add] using (hx t ht).add (hy t ht)

/-- Negation of a homogeneous quaternionic ODE solution on `J`. -/
theorem IsQuatHomogSolOn.neg {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) : IsQuatHomogSolOn A J (-x) := fun t ht ↦ by
  simpa only [Pi.neg_apply, Matrix.mulVec_neg] using (hx t ht).neg

/-- Difference of two homogeneous quaternionic ODE solutions on `J`. -/
theorem IsQuatHomogSolOn.sub {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x y : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (hy : IsQuatHomogSolOn A J y) : IsQuatHomogSolOn A J (x - y) :=
  fun t ht ↦ by
    simpa only [Pi.sub_apply, Matrix.mulVec_sub] using (hx t ht).sub (hy t ht)

/-- Real scalar multiple of a homogeneous quaternionic ODE solution on `J`. -/
theorem IsQuatHomogSolOn.smul {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (c : ℝ) : IsQuatHomogSolOn A J (c • x) := fun t ht ↦ by
  simpa only [Pi.smul_apply, Matrix.mulVec_smul] using (hx t ht).const_smul c

/-- Right quaternionic scalar multiplication preserves homogeneous solutions: if `x` solves
`x' = A x` on `J`, then `t ↦ MulOpposite.op q • x t` also solves `x' = A x` on `J`. -/
theorem IsQuatHomogSolOn.smul_op {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (q : ℍ[ℝ]) :
    IsQuatHomogSolOn A J (MulOpposite.op q • x) := fun t ht ↦ by
  rw [hasDerivWithinAt_pi]
  intro i
  have hi := ((hasDerivWithinAt_pi.1 (hx t ht)) i).mul_const q
  refine hi.congr_deriv ?_
  have hmul : (A t *ᵥ (MulOpposite.op q • x) t) i = (A t *ᵥ x t) i * q := by
    change (A t *ᵥ (MulOpposite.op q • x t)) i = ((MulOpposite.op q • (A t *ᵥ x t)) i)
    rw [Matrix.mulVec_smul]
  exact hmul.symm

/-- Pointwise right quaternionic multiplication `t i ↦ x t i * q` preserves homogeneous
solutions. -/
theorem IsQuatHomogSolOn.mul_const {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ} {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) (q : ℍ[ℝ]) :
    IsQuatHomogSolOn A J (fun t i ↦ x t i * q) :=
  hx.smul_op q

/-- Right-multiplying a solution matrix `Φ` by a constant vector `q : n → ℍ[ℝ]` yields a
homogeneous solution `t ↦ Φ t *ᵥ q`. -/
theorem IsQuatHomogSolOn.mulVec_const {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A J Φ) (q : n → ℍ[ℝ]) :
    IsQuatHomogSolOn A J (fun t ↦ Φ t *ᵥ q) := fun t ht ↦ by
  rw [hasDerivWithinAt_pi]
  intro i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ k, Φ s i k * q k)
      (∑ k, (A t * Φ t) i k * q k) J t :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      ((evalMatrixCLM i k).hasFDerivAt.comp_hasDerivWithinAt t (hΦ t ht)).mul_const (q k)
  refine hsum.congr_deriv ?_
  simpa only [Matrix.mulVec, dotProduct] using
    (congrFun (Matrix.mulVec_mulVec q (A t) (Φ t)) i).symm

/-- Right-multiplying a solution matrix `Φ` by a constant matrix `C` yields a solution matrix. -/
theorem IsQuatSolMatrixOn.mul_const {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A J Φ) (C : Matrix n n ℍ[ℝ]) :
    IsQuatSolMatrixOn A J (fun t ↦ Φ t * C) := fun t ht ↦ by
  classical
  rw [hasDerivWithinAt_matrix_iff]
  intro i j
  have hsum : HasDerivWithinAt (fun s ↦ ∑ k, Φ s i k * C k j)
      (∑ k, (A t * Φ t) i k * C k j) J t :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      ((evalMatrixCLM i k).hasFDerivAt.comp_hasDerivWithinAt t (hΦ t ht)).mul_const (C k j)
  refine hsum.congr_deriv ?_
  simpa only [Matrix.mul_apply] using (Matrix.mul_assoc (A t) (Φ t) C ▸ rfl :
    ((A t * Φ t) * C) i j = (A t * (Φ t * C)) i j)

/-- Right-multiplying a fundamental matrix `Φ` by a unit matrix `C` yields a fundamental matrix. -/
theorem IsQuatFundMatrixOn.mul_isUnit [DecidableEq n] {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {C : Matrix n n ℍ[ℝ]}
    (hC : IsUnit C) : IsQuatFundMatrixOn A J (fun t ↦ Φ t * C) :=
  isQuatFundMatrixOn_iff_isUnit.2 ⟨hΦ.1.mul_const C, fun _ ht ↦ (hΦ.isUnit ht).mul hC⟩

/-- Adding a homogeneous solution to a nonhomogeneous solution yields a nonhomogeneous solution. -/
theorem IsQuatNonhomogSolOn.add_homog {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ}
    {x y : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f J x) (hy : IsQuatHomogSolOn A J y) :
    IsQuatNonhomogSolOn A f J (x + y) := fun t ht ↦ by
  refine ((hx t ht).add (hy t ht)).congr_deriv ?_
  rw [Pi.add_apply, Matrix.mulVec_add]
  abel

/-- Subtracting two nonhomogeneous solutions with the same forcing `f` yields a homogeneous
solution. -/
theorem IsQuatNonhomogSolOn.sub_nonhomog {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ}
    {x y : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f J x)
    (hy : IsQuatNonhomogSolOn A f J y) : IsQuatHomogSolOn A J (x - y) := fun t ht ↦ by
  refine ((hx t ht).sub (hy t ht)).congr_deriv ?_
  rw [Pi.sub_apply, Matrix.mulVec_sub]
  abel

/-- The right `ℍ[ℝ]ᵐᵒᵖ`-submodule of all curves `ℝ → n → ℍ[ℝ]` solving `x' = A x` on `J`. -/
def quatHomogSolSubmoduleOn (A : ℝ → Matrix n n ℍ[ℝ]) (J : Set ℝ) :
    Submodule ℍ[ℝ]ᵐᵒᵖ (ℝ → n → ℍ[ℝ]) where
  carrier := {x | IsQuatHomogSolOn A J x}
  add_mem' hx hy := hx.add hy
  zero_mem' := isQuatHomogSolOn_zero A J
  smul_mem' c _ hx := hx.smul_op (MulOpposite.unop c)

/-- Membership in `ODE.quatHomogSolSubmoduleOn`. -/
@[simp]
theorem mem_quatHomogSolSubmoduleOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {x : ℝ → n → ℍ[ℝ]} :
    x ∈ quatHomogSolSubmoduleOn A J ↔ IsQuatHomogSolOn A J x := by rfl

end Closure

end AlgebraAndClosure

/-! ### 3. Calculus Helpers and Scoped Propagator Correspondence -/

section PrivateHelpers

private noncomputable def mulVecBCLM (n : Type*) [Fintype n] :
    Matrix n n ℍ[ℝ] →L[ℝ] (n → ℍ[ℝ]) →L[ℝ] (n → ℍ[ℝ]) :=
  LinearMap.mkContinuous₂ (Matrix.mulVecBilin ℝ ℝ) 1 fun M v ↦ by
    simpa only [one_mul, Matrix.mulVecBilin_apply] using Matrix.linfty_opNorm_mulVec M v

private theorem hasDerivWithinAt_mulVec {n : Type*} [Fintype n] {Φ : ℝ → Matrix n n ℍ[ℝ]}
    {Φ' : Matrix n n ℍ[ℝ]} {y : ℝ → n → ℍ[ℝ]} {y' : n → ℍ[ℝ]} {J : Set ℝ} {t : ℝ}
    (hΦ : HasDerivWithinAt Φ Φ' J t) (hy : HasDerivWithinAt y y' J t) :
    HasDerivWithinAt (fun s ↦ Φ s *ᵥ y s) (Φ t *ᵥ y' + Φ' *ᵥ y t) J t :=
  (mulVecBCLM n).hasDerivWithinAt_of_bilinear hΦ hy

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J : Set ℝ} (hJ : J.OrdConnected) {g : ℝ → E} (hg : ContinuousOn g J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, g s) (g t) J t := by
  by_cases hlt : ∃ a ∈ J, a < t
  · by_cases hgt : ∃ b ∈ J, t < b
    · obtain ⟨a, haJ, hat⟩ := hlt
      obtain ⟨b, hbJ, htb⟩ := hgt
      let a' := min a t₀
      let b' := max b t₀
      have ha'b' : a' ≤ b' :=
        le_trans (min_le_left _ _) (le_trans (hat.trans htb).le (le_max_left _ _))
      have ha'J : a' ∈ J := min_rec' (· ∈ J) haJ ht₀
      have hb'J : b' ∈ J := max_rec' (· ∈ J) hbJ ht₀
      have hsub : Icc a' b' ⊆ J := hJ.out ha'J hb'J
      let g_ext := TauCeti.extendIcc a' b' ha'b' g
      have hg_ext : Continuous g_ext :=
        TauCeti.continuous_extendIcc_of_continuousOn ha'b' (hg.mono hsub)
      have ht₀_mem : t₀ ∈ Icc a' b' := ⟨min_le_right _ _, le_max_right _ _⟩
      have ht_mem : t ∈ Icc a' b' :=
        ⟨le_trans (min_le_left _ _) hat.le, le_trans htb.le (le_max_left _ _)⟩
      have hd_ext : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, g_ext s) (g t) t := by
        have h := (hg_ext.integral_hasStrictDerivAt t₀ t).hasDerivAt
        rwa [show g_ext t = g t from TauCeti.extendIcc_of_mem ha'b' g ht_mem] at h
      have hev : (fun τ ↦ ∫ s in t₀..τ, g s) =ᶠ[𝓝 t] fun τ ↦ ∫ s in t₀..τ, g_ext s := by
        filter_upwards [Ioo_mem_nhds hat htb] with τ hτ
        have hτ_mem : τ ∈ Icc a' b' :=
          ⟨le_trans (min_le_left _ _) hτ.1.le, le_trans hτ.2.le (le_max_left _ _)⟩
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (TauCeti.extendIcc_of_mem ha'b' g (uIcc_subset_Icc ht₀_mem hτ_mem hs)).symm
      exact (hd_ext.congr_of_eventuallyEq hev).hasDerivWithinAt
    · obtain ⟨a, haJ, hat⟩ := hlt
      have hJle : ∀ x ∈ J, x ≤ t := fun x hx ↦ not_lt.mp fun hxt ↦ hgt ⟨x, hx, hxt⟩
      let a' := min a t₀
      have ha't : a' ≤ t := le_trans (min_le_left _ _) hat.le
      have ha'J : a' ∈ J := min_rec' (· ∈ J) haJ ht₀
      have hsub : Icc a' t ⊆ J := hJ.out ha'J ht
      let g_ext := TauCeti.extendIcc a' t ha't g
      have hg_ext : Continuous g_ext :=
        TauCeti.continuous_extendIcc_of_continuousOn ha't (hg.mono hsub)
      have ht₀_mem : t₀ ∈ Icc a' t := ⟨min_le_right _ _, hJle t₀ ht₀⟩
      have hd_ext : HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, g_ext s) (g t) J t := by
        have h := (hg_ext.integral_hasStrictDerivAt t₀ t).hasDerivAt.hasDerivWithinAt (s := J)
        rwa [show g_ext t = g t from TauCeti.extendIcc_of_mem ha't g ⟨ha't, le_rfl⟩] at h
      have hev : (fun τ ↦ ∫ s in t₀..τ, g s) =ᶠ[𝓝[J] t] fun τ ↦ ∫ s in t₀..τ, g_ext s := by
        refine eventually_nhdsWithin_iff.mpr ?_
        filter_upwards [Ioi_mem_nhds hat] with τ hτ hτJ
        have hτ_mem : τ ∈ Icc a' t := ⟨le_trans (min_le_left _ _) hτ.le, hJle τ hτJ⟩
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (TauCeti.extendIcc_of_mem ha't g (uIcc_subset_Icc ht₀_mem hτ_mem hs)).symm
      exact hd_ext.congr_of_eventuallyEq hev (by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (TauCeti.extendIcc_of_mem ha't g (uIcc_subset_Icc ht₀_mem ⟨ha't, le_rfl⟩ hs)).symm)
  · by_cases hgt : ∃ b ∈ J, t < b
    · obtain ⟨b, hbJ, htb⟩ := hgt
      have hJge : ∀ x ∈ J, t ≤ x := fun x hx ↦ not_lt.mp fun htx ↦ hlt ⟨x, hx, htx⟩
      let b' := max b t₀
      have htb' : t ≤ b' := le_trans htb.le (le_max_left _ _)
      have hb'J : b' ∈ J := max_rec' (· ∈ J) hbJ ht₀
      have hsub : Icc t b' ⊆ J := hJ.out ht hb'J
      let g_ext := TauCeti.extendIcc t b' htb' g
      have hg_ext : Continuous g_ext :=
        TauCeti.continuous_extendIcc_of_continuousOn htb' (hg.mono hsub)
      have ht₀_mem : t₀ ∈ Icc t b' := ⟨hJge t₀ ht₀, le_max_right _ _⟩
      have hd_ext : HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, g_ext s) (g t) J t := by
        have h := (hg_ext.integral_hasStrictDerivAt t₀ t).hasDerivAt.hasDerivWithinAt (s := J)
        rwa [show g_ext t = g t from TauCeti.extendIcc_of_mem htb' g ⟨le_rfl, htb'⟩] at h
      have hev : (fun τ ↦ ∫ s in t₀..τ, g s) =ᶠ[𝓝[J] t] fun τ ↦ ∫ s in t₀..τ, g_ext s := by
        refine eventually_nhdsWithin_iff.mpr ?_
        filter_upwards [Iio_mem_nhds htb] with τ hτ hτJ
        have hτ_mem : τ ∈ Icc t b' := ⟨hJge τ hτJ, le_trans hτ.le (le_max_left _ _)⟩
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (TauCeti.extendIcc_of_mem htb' g (uIcc_subset_Icc ht₀_mem hτ_mem hs)).symm
      exact hd_ext.congr_of_eventuallyEq hev (by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        exact (TauCeti.extendIcc_of_mem htb' g (uIcc_subset_Icc ht₀_mem ⟨le_rfl, htb'⟩ hs)).symm)
    · have hJsub : J ⊆ {t} := fun x hx ↦
        le_antisymm (not_lt.mp fun hxt ↦ hgt ⟨x, hx, hxt⟩) (not_lt.mp fun htx ↦ hlt ⟨x, hx, htx⟩)
      exact HasFDerivWithinAt.of_subsingleton (Set.subsingleton_singleton.anti hJsub)

end PrivateHelpers

section Propagator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Propagator representation of matrix solutions on order-connected intervals.** If `A` is
continuous on an order-connected interval `J ⊆ ℝ` and `Φ` solves `Φ' = A * Φ` on `J`, then for any
`t₀, t ∈ J`, `Φ t = linearPropagator (extendIcc (min t₀ t) (max t₀ t) _ A) t t₀ * Φ t₀`. -/
theorem isQuatSolMatrixOn_eq_linearPropagator_mul {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatSolMatrixOn A J Φ) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    Φ t =
      TauCeti.linearPropagator (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max A) t t₀ *
        Φ t₀ := by
  let a := min t₀ t
  let b := max t₀ t
  have hab : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ J := hJ.uIcc_subset ht₀ ht
  let A_ext := TauCeti.extendIcc a b hab A
  have hA_ext : Continuous A_ext :=
    TauCeti.continuous_extendIcc_of_continuousOn hab (hA.mono hsub)
  let Z : ℝ → Matrix n n ℍ[ℝ] := fun s ↦ TauCeti.linearPropagator A_ext t₀ s * Φ s
  have hZ : ∀ s ∈ Icc a b, HasDerivWithinAt Z 0 (Icc a b) s := by
    intro s hs
    have hP : HasDerivWithinAt (fun τ ↦ TauCeti.linearPropagator A_ext t₀ τ)
        (-(TauCeti.linearPropagator A_ext t₀ s * A s)) (Icc a b) s := by
      have hp := (TauCeti.hasDerivAt_linearPropagator_right hA_ext t₀ s).hasDerivWithinAt
        (s := Icc a b)
      rwa [show A_ext s = A s from TauCeti.extendIcc_of_mem hab A hs] at hp
    have hΦs : HasDerivWithinAt Φ (A s * Φ s) (Icc a b) s := (hΦ s (hsub hs)).mono hsub
    refine (hP.mul hΦs).congr_deriv ?_
    noncomm_ring
  have hdiff : ‖Z t - Z t₀‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hZ (fun _ _ ↦ norm_zero.le)
      Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
  have ht₀_eq : Z t₀ = Φ t₀ := by
    simp only [Z, TauCeti.linearPropagator_self hA_ext t₀, Matrix.one_mul]
  rw [ht₀_eq] at hdiff
  calc
    Φ t = (TauCeti.linearPropagator A_ext t t₀ * TauCeti.linearPropagator A_ext t₀ t) * Φ t := by
      rw [TauCeti.linearPropagator_mul_swap hA_ext t t₀, Matrix.one_mul]
    _ = TauCeti.linearPropagator A_ext t t₀ * Z t := by
      simp only [Z, Matrix.mul_assoc]
    _ = TauCeti.linearPropagator A_ext t t₀ * Φ t₀ := by rw [hdiff]

/-- **Propagator representation of homogeneous vector solutions.** If `A` is continuous on an
order-connected interval `J ⊆ ℝ` and `x` solves `x' = A *ᵥ x` on `J`, then for any `t₀, t ∈ J`,
`x t = linearPropagator (extendIcc (min t₀ t) (max t₀ t) _ A) t t₀ *ᵥ x t₀`. -/
theorem eq_linearPropagator_mulVec_of_isQuatHomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    x t =
      TauCeti.linearPropagator (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max A) t t₀ *ᵥ
        x t₀ := by
  let a := min t₀ t
  let b := max t₀ t
  have hab : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ J := hJ.uIcc_subset ht₀ ht
  let A_ext := TauCeti.extendIcc a b hab A
  have hA_ext : Continuous A_ext :=
    TauCeti.continuous_extendIcc_of_continuousOn hab (hA.mono hsub)
  let z : ℝ → n → ℍ[ℝ] := fun s ↦ TauCeti.linearPropagator A_ext t₀ s *ᵥ x s
  have hz : ∀ s ∈ Icc a b, HasDerivWithinAt z 0 (Icc a b) s := by
    intro s hs
    have hP : HasDerivWithinAt (fun τ ↦ TauCeti.linearPropagator A_ext t₀ τ)
        (-(TauCeti.linearPropagator A_ext t₀ s * A s)) (Icc a b) s := by
      have hp := (TauCeti.hasDerivAt_linearPropagator_right hA_ext t₀ s).hasDerivWithinAt
        (s := Icc a b)
      rwa [show A_ext s = A s from TauCeti.extendIcc_of_mem hab A hs] at hp
    have hxs : HasDerivWithinAt x (A s *ᵥ x s) (Icc a b) s := (hx s (hsub hs)).mono hsub
    refine (hasDerivWithinAt_mulVec hP hxs).congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, add_neg_cancel]
  have hdiff : ‖z t - z t₀‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hz (fun _ _ ↦ norm_zero.le)
      Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
  have ht₀_eq : z t₀ = x t₀ := by
    simp only [z, TauCeti.linearPropagator_self hA_ext t₀, Matrix.one_mulVec]
  rw [ht₀_eq] at hdiff
  calc
    x t = (TauCeti.linearPropagator A_ext t t₀ * TauCeti.linearPropagator A_ext t₀ t) *ᵥ x t := by
      rw [TauCeti.linearPropagator_mul_swap hA_ext t t₀, Matrix.one_mulVec]
    _ = TauCeti.linearPropagator A_ext t t₀ *ᵥ z t := by
      simp only [z, Matrix.mulVec_mulVec]
    _ = TauCeti.linearPropagator A_ext t t₀ *ᵥ x t₀ := by rw [hdiff]

/-- Explicit normal fundamental matrix on a compact interval `[a, b]` via `TauCeti.linearPropagator`
of the clamped extension `TauCeti.extendIcc a b hab A`. -/
theorem isQuatNormalFundMatrixOn_linearPropagator_extendIcc {A : ℝ → Matrix n n ℍ[ℝ]}
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    IsQuatNormalFundMatrixOn A (Icc a b) t₀
      (fun t ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab A) t t₀) := by
  let A_ext := TauCeti.extendIcc a b hab A
  have hA_ext : Continuous A_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hA
  refine ⟨isQuatFundMatrixOn_iff_isUnit.2 ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩, ht₀, ?_⟩
  · have hd := (TauCeti.hasDerivAt_linearPropagator_left hA_ext t t₀).hasDerivWithinAt
      (s := Icc a b)
    rwa [show A_ext t = A t from TauCeti.extendIcc_of_mem hab A ht] at hd
  · exact TauCeti.isUnit_linearPropagator hA_ext t t₀
  · exact TauCeti.linearPropagator_self hA_ext t₀

/-- Explicit global normal fundamental matrix on `Set.univ` via `TauCeti.linearPropagator`. -/
theorem isQuatNormalFundMatrixOn_linearPropagator_univ {A : ℝ → Matrix n n ℍ[ℝ]}
    (hA : Continuous A) (t₀ : ℝ) :
    IsQuatNormalFundMatrixOn A Set.univ t₀ (fun t ↦ TauCeti.linearPropagator A t t₀) := by
  refine ⟨isQuatFundMatrixOn_iff_isUnit.2 ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩, Set.mem_univ t₀, ?_⟩
  · exact (TauCeti.hasDerivAt_linearPropagator_left hA t t₀).hasDerivWithinAt
  · exact TauCeti.isUnit_linearPropagator hA t t₀
  · exact TauCeti.linearPropagator_self hA t₀

end Propagator

/-! ### 4. Order-Connected Dichotomy, Inverse Derivative, and Existence -/

section DichotomyAndInverse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertibility dichotomy for quaternionic solution matrices.** On an order-connected interval
`J ⊆ ℝ` where `A` is continuous, a solution matrix `Φ` is invertible at `t ∈ J` if and only if
it is invertible at `t₀ ∈ J`. -/
theorem isUnit_iff_of_isQuatSolMatrixOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatSolMatrixOn A J Φ) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    IsUnit (Φ t) ↔ IsUnit (Φ t₀) := by
  rw [isQuatSolMatrixOn_eq_linearPropagator_mul hJ hA hΦ ht₀ ht]
  have hA_ext : Continuous (TauCeti.extendIcc (min t₀ t) (max t₀ t) min_le_max A) :=
    TauCeti.continuous_extendIcc_of_continuousOn min_le_max (hA.mono (hJ.uIcc_subset ht₀ ht))
  exact (TauCeti.isUnit_linearPropagator hA_ext t t₀).mul_left_iff

/-- A solution matrix `Φ` on a continuous order-connected interval `J` with basepoint `t₀ ∈ J` is a
fundamental matrix on `J` if and only if `Φ t₀` is invertible. -/
theorem isQuatFundMatrixOn_iff_isUnit_at {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatFundMatrixOn A J Φ ↔ IsQuatSolMatrixOn A J Φ ∧ IsUnit (Φ t₀) := by
  rw [isQuatFundMatrixOn_iff_isUnit]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 t₀ ht₀⟩, fun ⟨h1, h0⟩ ↦ ⟨h1, fun t ht ↦ ?_⟩⟩
  exact (isUnit_iff_of_isQuatSolMatrixOn hJ hA h1 ht₀ ht).2 h0

/-- **Existential invertibility dichotomy on nonempty order-connected intervals.** A solution
matrix `Φ` on a nonempty order-connected interval `J` where `A` is continuous is a fundamental
matrix on `J` if and only if `Φ t₀` is invertible at some `t₀ ∈ J`. -/
theorem isQuatFundMatrixOn_iff_exists_isUnit {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) (hA : ContinuousOn A J)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} :
    IsQuatFundMatrixOn A J Φ ↔ IsQuatSolMatrixOn A J Φ ∧ ∃ t₀ ∈ J, IsUnit (Φ t₀) := by
  rw [isQuatFundMatrixOn_iff_isUnit]
  refine ⟨fun ⟨h1, h2⟩ ↦ let ⟨t₀, ht₀⟩ := hJne; ⟨h1, t₀, ht₀, h2 t₀ ht₀⟩,
    fun ⟨h1, t₀, ht₀, h0⟩ ↦ ⟨h1, fun t ht ↦ ?_⟩⟩
  exact (isUnit_iff_of_isQuatSolMatrixOn hJ hA h1 ht₀ ht).2 h0

omit [DecidableEq n] in
/-- Uniqueness for the homogeneous Cauchy problem on `J.OrdConnected`: if `x` solves `x' = A *ᵥ x`
on `J` with continuous `A` and `x t₀ = 0` at some `t₀ ∈ J`, then `x` vanishes identically on `J`. -/
theorem eq_zero_of_isQuatHomogSolOn_of_eq_zero {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {x : ℝ → n → ℍ[ℝ]}
    (hx : IsQuatHomogSolOn A J x) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hx₀ : x t₀ = 0) {t : ℝ} (ht : t ∈ J) :
    x t = 0 := by
  classical
  rw [eq_linearPropagator_mulVec_of_isQuatHomogSolOn hJ hA hx ht₀ ht, hx₀, Matrix.mulVec_zero]

omit [DecidableEq n] in
/-- **Function-space column independence criterion.** For a solution matrix `Φ` on a nonempty
order-connected interval `J` where `A` is continuous, `Φ` is a fundamental matrix on `J` if and only
if its columns are right `ℍ[ℝ]ᵐᵒᵖ`-linearly independent as vector-valued functions `J → n → ℍ[ℝ]`.
-/
theorem isQuatFundMatrixOn_iff_func_linearIndependent {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) (hA : ContinuousOn A J)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatSolMatrixOn A J Φ) :
    IsQuatFundMatrixOn A J Φ ↔ LinearIndependent ℍ[ℝ]ᵐᵒᵖ (fun j (t : J) ↦ (Φ t.1).col j) := by
  classical
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  constructor
  · intro hfund g₁ g₂ hcomb
    obtain ⟨t₀, ht₀⟩ := hJne
    have hpt : Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ (Φ t₀).col g₁ =
        Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ (Φ t₀).col g₂ := by
      have ht := congrFun hcomb ⟨t₀, ht₀⟩
      simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply] using ht
    exact (linearIndependent_iff_injective_fintypeLinearCombination.mp
      (hfund.linearIndependent_col ht₀)) hpt
  · intro hinj
    obtain ⟨t₀, ht₀⟩ := hJne
    refine (isQuatFundMatrixOn_iff_isUnit_at hJ hA ht₀).2 ⟨hΦ, ?_⟩
    rw [← forall_mulVec_eq_zero_iff_isUnit_quaternion]
    intro q hq₀
    let x : ℝ → n → ℍ[ℝ] := fun t ↦ Φ t *ᵥ q
    have hx : IsQuatHomogSolOn A J x := IsQuatHomogSolOn.mulVec_const hΦ q
    have hx_zero : ∀ t ∈ J, x t = 0 :=
      fun t ht ↦ eq_zero_of_isQuatHomogSolOn_of_eq_zero hJ hA hx ht₀ hq₀ ht
    let g : n → ℍ[ℝ]ᵐᵒᵖ := fun j ↦ MulOpposite.op (q j)
    have hcomb : Fintype.linearCombination ℍ[ℝ]ᵐᵒᵖ (fun j (t : J) ↦ (Φ t.1).col j) g = 0 := by
      refine funext fun ⟨t, ht⟩ ↦ funext fun i ↦ ?_
      have hti : (Φ t *ᵥ q) i = 0 := congrFun (hx_zero t ht) i
      simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        Matrix.col_apply, op_smul_eq_mul, MulOpposite.unop_op, g, Pi.zero_apply] using
        (by simpa only [Matrix.mulVec, dotProduct] using hti)
    have hg0 : g = 0 := hinj (hcomb.trans (map_zero _).symm)
    funext j
    simpa [g] using congrArg MulOpposite.unop (congrFun hg0 j)

/-- Existence of a normal fundamental matrix on any compact interval `[a, b]` (`a ≤ b`,
`t₀ ∈ Icc a b`) when `A` is continuous on `[a, b]`. -/
theorem exists_isQuatNormalFundMatrixOn_Icc {A : ℝ → Matrix n n ℍ[ℝ]} {a b t₀ : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    ∃ Φ : ℝ → Matrix n n ℍ[ℝ], IsQuatNormalFundMatrixOn A (Icc a b) t₀ Φ :=
  ⟨_, isQuatNormalFundMatrixOn_linearPropagator_extendIcc hab ht₀ hA⟩

/-- Global existence of a normal fundamental matrix on `Set.univ` at any basepoint `t₀ : ℝ` when
`A` is continuous on `ℝ`. -/
theorem exists_isQuatNormalFundMatrixOn_univ {A : ℝ → Matrix n n ℍ[ℝ]} (hA : Continuous A)
    (t₀ : ℝ) : ∃ Φ : ℝ → Matrix n n ℍ[ℝ], IsQuatNormalFundMatrixOn A Set.univ t₀ Φ :=
  ⟨_, isQuatNormalFundMatrixOn_linearPropagator_univ hA t₀⟩

/-- Uniqueness of normal fundamental matrices on an order-connected interval `J` with continuous
coefficient `A`. -/
theorem eqOn_of_isQuatNormalFundMatrixOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {t₀ : ℝ} {Φ₁ Φ₂ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ₁ : IsQuatNormalFundMatrixOn A J t₀ Φ₁) (hΦ₂ : IsQuatNormalFundMatrixOn A J t₀ Φ₂) :
    Set.EqOn Φ₁ Φ₂ J := by
  intro t ht
  rw [isQuatSolMatrixOn_eq_linearPropagator_mul hJ hA hΦ₁.isQuatSolMatrixOn hΦ₁.mem ht,
    isQuatSolMatrixOn_eq_linearPropagator_mul hJ hA hΦ₂.isQuatSolMatrixOn hΦ₂.mem ht,
    hΦ₁.apply_self, hΦ₂.apply_self]

/-- Continuity of `t ↦ Ring.inverse (Φ t)` on `J` for any quaternionic fundamental matrix `Φ`. -/
theorem continuousOn_ringInverse_of_isQuatFundMatrixOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) :
    ContinuousOn (fun t ↦ Ring.inverse (Φ t)) J := by
  intro t ht
  obtain ⟨u, hu⟩ := hΦ.isUnit ht
  have hinv : ContinuousAt Ring.inverse (Φ t) :=
    hu ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  exact hinv.comp_continuousWithinAt (hΦ.continuousOn t ht)

/-- **Differential equation for the inverse fundamental matrix.** For any quaternionic fundamental
matrix `Φ` solving `Φ' = A * Φ` on `J`, `s ↦ Ring.inverse (Φ s)` satisfies
`HasDerivWithinAt (fun s ↦ Ring.inverse (Φ s)) (-(Ring.inverse (Φ t) * A t)) J t` at every
`t ∈ J`. -/
theorem hasDerivWithinAt_ringInverse_of_isQuatFundMatrixOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ Ring.inverse (Φ s)) (-(Ring.inverse (Φ t) * A t)) J t := by
  obtain ⟨u, hu⟩ := hΦ.isUnit ht
  have hcomp :=
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivWithinAt_of_eq t (hΦ.1 t ht) hu
  refine hcomp.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← Ring.inverse_unit u, hu,
    Matrix.mul_assoc, Ring.mul_inverse_cancel (Φ t) (hΦ.isUnit ht), Matrix.mul_one]

end DichotomyAndInverse

/-! ### 5. Representation, Variation of Constants, and Initial Value Problems -/

section RepresentationAndIVP

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **General homogeneous representation via fundamental matrix.** If `Φ` is a fundamental matrix on
an order-connected interval `J ⊆ ℝ`, then every homogeneous solution `x` on `J` satisfies
`x t = Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x t₀)` for all `t₀, t ∈ J`. -/
theorem eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ)
    {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatHomogSolOn A J x) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    x t = Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x t₀) := by
  let z : ℝ → n → ℍ[ℝ] := fun s ↦ Ring.inverse (Φ s) *ᵥ x s
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J := hJ.uIcc_subset ht₀ ht
  have hz : ∀ s ∈ Icc (min t₀ t) (max t₀ t),
      HasDerivWithinAt z 0 (Icc (min t₀ t) (max t₀ t)) s := by
    intro s hs
    have hinv := (hasDerivWithinAt_ringInverse_of_isQuatFundMatrixOn hΦ (hsub hs)).mono hsub
    have hxs := (hx s (hsub hs)).mono hsub
    refine (hasDerivWithinAt_mulVec hinv hxs).congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, add_neg_cancel]
  have hdiff : ‖z t - z t₀‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Icc (min t₀ t) (max t₀ t)).norm_image_sub_le_of_norm_hasDerivWithin_le hz
      (fun _ _ ↦ norm_zero.le) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
  calc
    x t = (Φ t * Ring.inverse (Φ t)) *ᵥ x t := by
      rw [Ring.mul_inverse_cancel (Φ t) (hΦ.isUnit ht), Matrix.one_mulVec]
    _ = Φ t *ᵥ z t := by simp only [z, Matrix.mulVec_mulVec]
    _ = Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x t₀) := by rw [hdiff]

/-- **Normal homogeneous representation.** If `Φ` is a normal fundamental matrix at `t₀ ∈ J` on an
order-connected interval `J ⊆ ℝ`, then every homogeneous solution `x` on `J` satisfies
`x t = Φ t *ᵥ x t₀` for all `t ∈ J`. -/
theorem eq_mulVec_of_isQuatHomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) {t₀ : ℝ} {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatNormalFundMatrixOn A J t₀ Φ) {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatHomogSolOn A J x)
    {t : ℝ} (ht : t ∈ J) :
    x t = Φ t *ᵥ x t₀ := by
  have h := eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn hJ hΦ.isQuatFundMatrixOn hx hΦ.mem ht
  simpa only [hΦ.apply_self, Ring.inverse_one, Matrix.one_mulVec] using h

omit [DecidableEq n] in
/-- **Homogeneous general solution equivalence.** On an order-connected interval `J ⊆ ℝ` with a
fundamental matrix `Φ`, `x` solves `x' = A *ᵥ x` on `J` if and only if there exists a constant
vector `c : n → ℍ[ℝ]` such that `x t = Φ t *ᵥ c` for all `t ∈ J`. -/
theorem isQuatHomogSolOn_iff_eq_mulVec {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ)
    {x : ℝ → n → ℍ[ℝ]} :
    IsQuatHomogSolOn A J x ↔ ∃ c : n → ℍ[ℝ], ∀ t ∈ J, x t = Φ t *ᵥ c := by
  classical
  constructor
  · intro hx
    rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, fun _ h ↦ False.elim h⟩
    · exact ⟨Ring.inverse (Φ t₀) *ᵥ x t₀,
        fun t ht ↦ eq_mulVec_ringInverse_mulVec_of_isQuatHomogSolOn hJ hΦ hx ht₀ ht⟩
  · rintro ⟨c, hc⟩
    exact (IsQuatHomogSolOn.mulVec_const hΦ.1 c).congr (fun _ _ ↦ rfl) fun t ht ↦ (hc t ht).symm

omit [DecidableEq n] in
/-- **Unique coordinate representation of homogeneous solutions.** On a nonempty order-connected
interval `J ⊆ ℝ` with fundamental matrix `Φ`, every homogeneous solution `x` on `J` equals
`t ↦ Φ t *ᵥ c` on `J` for a unique constant vector `c : n → ℍ[ℝ]`. -/
theorem existsUnique_mulVec_of_isQuatHomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A J Φ) {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatHomogSolOn A J x) :
    ∃! c : n → ℍ[ℝ], ∀ t ∈ J, x t = Φ t *ᵥ c := by
  classical
  obtain ⟨c, hc⟩ := (isQuatHomogSolOn_iff_eq_mulVec hJ hΦ).1 hx
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hJne
  have heq : Φ t₀ *ᵥ c' = Φ t₀ *ᵥ c := (hc' t₀ ht₀).symm.trans (hc t₀ ht₀)
  exact (mulVec_injective_iff_isUnit_quaternion (Φ t₀)).2 (hΦ.isUnit ht₀) heq

omit [DecidableEq n] in
/-- **Affine superposition equivalence.** Given a particular solution `xₚ` of `x' = A *ᵥ x + f` on
an order-connected interval `J ⊆ ℝ` and a fundamental matrix `Φ`, `x` solves `x' = A *ᵥ x + f` on
`J` if and only if `∀ t ∈ J, x t = Φ t *ᵥ c + xₚ t` for some constant `c : n → ℍ[ℝ]`. -/
theorem isQuatNonhomogSolOn_iff_eq_mulVec_add {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {J : Set ℝ} (hJ : J.OrdConnected) {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ)
    {xₚ x : ℝ → n → ℍ[ℝ]} (hxₚ : IsQuatNonhomogSolOn A f J xₚ) :
    IsQuatNonhomogSolOn A f J x ↔ ∃ c : n → ℍ[ℝ], ∀ t ∈ J, x t = Φ t *ᵥ c + xₚ t := by
  have hsub : IsQuatNonhomogSolOn A f J x ↔ IsQuatHomogSolOn A J (x - xₚ) := by
    refine ⟨fun hx ↦ hx.sub_nonhomog hxₚ, fun h ↦ ?_⟩
    exact (hxₚ.add_homog h).congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; abel
  rw [hsub, isQuatHomogSolOn_iff_eq_mulVec hJ hΦ]
  refine exists_congr fun c ↦ forall₂_congr fun t _ ↦ ?_
  rw [Pi.sub_apply, sub_eq_iff_eq_add]

omit [DecidableEq n] in
/-- **Unique affine coordinate representation of nonhomogeneous solutions.** -/
theorem existsUnique_mulVec_add_of_isQuatNonhomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ} (hJ : J.OrdConnected) (hJne : J.Nonempty)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {xₚ x : ℝ → n → ℍ[ℝ]}
    (hxₚ : IsQuatNonhomogSolOn A f J xₚ) (hx : IsQuatNonhomogSolOn A f J x) :
    ∃! c : n → ℍ[ℝ], ∀ t ∈ J, x t = Φ t *ᵥ c + xₚ t := by
  classical
  obtain ⟨c, hc⟩ := (isQuatNonhomogSolOn_iff_eq_mulVec_add hJ hΦ hxₚ).1 hx
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hJne
  have heq : Φ t₀ *ᵥ c' = Φ t₀ *ᵥ c := by
    have h1 := (hc' t₀ ht₀).symm.trans (hc t₀ ht₀)
    exact add_right_cancel h1
  exact (mulVec_injective_iff_isUnit_quaternion (Φ t₀)).2 (hΦ.isUnit ht₀) heq

/-- **Variation of constants particular solution.** On an order-connected interval `J ⊆ ℝ`, if `f`
is continuous on `J`, `Φ` is a fundamental matrix on `J`, and `t₀ ∈ J`, then
`t ↦ Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s` solves `x' = A *ᵥ x + f` on `J`. -/
theorem isQuatNonhomogSolOn_variationOfConstants {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {J : Set ℝ} (hJ : J.OrdConnected) (hf : ContinuousOn f J) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A J Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    IsQuatNonhomogSolOn A f J (fun t ↦ Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s) := by
  let g : ℝ → n → ℍ[ℝ] := fun s ↦ Ring.inverse (Φ s) *ᵥ f s
  have hg : ContinuousOn g J := by
    rw [continuousOn_pi]
    intro i
    have hterm : ∀ j : n, ContinuousOn (fun s ↦ Ring.inverse (Φ s) i j * f s j) J := fun j ↦
      ((continuous_apply_apply i j).continuousOn.comp
        (continuousOn_ringInverse_of_isQuatFundMatrixOn hΦ) (Set.mapsTo_univ _ _)).mul
        ((continuous_apply j).continuousOn.comp hf (Set.mapsTo_univ _ _))
    have hsum : ∀ s : Finset n,
        ContinuousOn (fun t ↦ ∑ j ∈ s, Ring.inverse (Φ t) i j * f t j) J := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
    exact hsum Finset.univ
  intro t ht
  have hint : HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, g s) (g t) J t :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn hJ hg ht₀ ht
  rw [hasDerivWithinAt_pi]
  intro i
  have hsum :
      HasDerivWithinAt (fun τ ↦ ∑ j, Φ τ i j * (∫ s in t₀..τ, g s) j)
        (∑ j, ((A t * Φ t) i j * (∫ s in t₀..t, g s) j + Φ t i j * g t j)) J t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      ((evalMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t (hΦ.1 t ht)).fun_mul
        ((hasDerivWithinAt_pi.1 hint) j)
  refine hsum.congr_deriv ?_
  have hcancel : Φ t *ᵥ g t = f t := by
    simp only [g, Matrix.mulVec_mulVec, Ring.mul_inverse_cancel (Φ t) (hΦ.isUnit ht),
      Matrix.one_mulVec]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j, Φ t i j * g t j) = f t i := by
    simpa only [Matrix.mulVec, dotProduct] using congrFun hcancel i
  have h2 : (∑ j, (A t * Φ t) i j * (∫ s in t₀..t, g s) j) =
      (A t *ᵥ (Φ t *ᵥ ∫ s in t₀..t, g s)) i := by
    simpa only [Matrix.mulVec, dotProduct] using
      (congrFun (Matrix.mulVec_mulVec (∫ s in t₀..t, g s) (A t) (Φ t)) i).symm
  rw [h2, h1, Pi.add_apply]

/-- **Variation of constants general solution characterization.** On an order-connected interval
`J ⊆ ℝ` with continuous forcing `f`, fundamental matrix `Φ`, and basepoint `t₀ ∈ J`, `x` solves
`x' = A *ᵥ x + f` on `J` if and only if there exists `c : n → ℍ[ℝ]` such that
`x t = Φ t *ᵥ c + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s` for all `t ∈ J`. -/
theorem isQuatNonhomogSolOn_iff_variationOfConstants {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {J : Set ℝ} (hJ : J.OrdConnected) (hf : ContinuousOn f J) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A J Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {x : ℝ → n → ℍ[ℝ]} :
    IsQuatNonhomogSolOn A f J x ↔
      ∃ c : n → ℍ[ℝ],
        ∀ t ∈ J, x t = Φ t *ᵥ c + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s :=
  isQuatNonhomogSolOn_iff_eq_mulVec_add hJ hΦ
    (isQuatNonhomogSolOn_variationOfConstants hJ hf hΦ ht₀)

/-- **Unique variation-of-constants coordinate.** Under the hypotheses of variation of constants,
every nonhomogeneous solution `x` on `J` determines a unique constant `c : n → ℍ[ℝ]`. -/
theorem existsUnique_variationOfConstants_of_isQuatNonhomogSolOn {A : ℝ → Matrix n n ℍ[ℝ]}
    {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ} (hJ : J.OrdConnected) (hf : ContinuousOn f J)
    {Φ : ℝ → Matrix n n ℍ[ℝ]} (hΦ : IsQuatFundMatrixOn A J Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {x : ℝ → n → ℍ[ℝ]} (hx : IsQuatNonhomogSolOn A f J x) :
    ∃! c : n → ℍ[ℝ],
      ∀ t ∈ J, x t = Φ t *ᵥ c + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s :=
  existsUnique_mulVec_add_of_isQuatNonhomogSolOn hJ ⟨t₀, ht₀⟩ hΦ
    (isQuatNonhomogSolOn_variationOfConstants hJ hf hΦ ht₀) hx

/-- **Initial value problem representation.** On an order-connected interval `J ⊆ ℝ` with
continuous forcing `f`, fundamental matrix `Φ`, and `t₀ ∈ J`, `x` solves `x' = A *ᵥ x + f` on `J`
with `x t₀ = x₀` if and only if for all `t ∈ J`,
`x t = Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x₀) + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s`.
-/
theorem isQuatNonhomogSolOn_ivp_iff {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : ContinuousOn f J) {Φ : ℝ → Matrix n n ℍ[ℝ]}
    (hΦ : IsQuatFundMatrixOn A J Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {x₀ : n → ℍ[ℝ]}
    {x : ℝ → n → ℍ[ℝ]} :
    (IsQuatNonhomogSolOn A f J x ∧ x t₀ = x₀) ↔
      ∀ t ∈ J,
        x t = Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x₀) +
          Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s := by
  constructor
  · rintro ⟨hx, hx₀⟩
    obtain ⟨c, hc⟩ := (isQuatNonhomogSolOn_iff_variationOfConstants hJ hf hΦ ht₀).1 hx
    have hc₀ : x₀ = Φ t₀ *ᵥ c := by
      simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero, hx₀] using
        hc t₀ ht₀
    have hc_eq : c = Ring.inverse (Φ t₀) *ᵥ x₀ := by
      rw [hc₀, Matrix.mulVec_mulVec, Ring.inverse_mul_cancel (Φ t₀) (hΦ.isUnit ht₀),
        Matrix.one_mulVec]
    intro t ht
    simpa only [hc_eq] using hc t ht
  · intro hformula
    refine ⟨(isQuatNonhomogSolOn_iff_variationOfConstants hJ hf hΦ ht₀).2
      ⟨Ring.inverse (Φ t₀) *ᵥ x₀, hformula⟩, ?_⟩
    simpa only [intervalIntegral.integral_same, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_mulVec, Ring.mul_inverse_cancel (Φ t₀) (hΦ.isUnit ht₀),
      Matrix.one_mulVec] using hformula t₀ ht₀

omit [DecidableEq n] in
/-- Existence and on-interval uniqueness for the quaternionic nonhomogeneous IVP on `[a, b]`. -/
theorem existsUnique_isQuatNonhomogSolOn_ivp_Icc {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (x₀ : n → ℍ[ℝ]) :
    ∃ x : ℝ → n → ℍ[ℝ],
      IsQuatNonhomogSolOn A f (Icc a b) x ∧ x t₀ = x₀ ∧
        ∀ y : ℝ → n → ℍ[ℝ], IsQuatNonhomogSolOn A f (Icc a b) y → y t₀ = x₀ →
          Set.EqOn y x (Icc a b) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isQuatNormalFundMatrixOn_Icc hab ht₀ hA
  let x : ℝ → n → ℍ[ℝ] :=
    fun t ↦ Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x₀) + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s
  have hx : IsQuatNonhomogSolOn A f (Icc a b) x ∧ x t₀ = x₀ :=
    (isQuatNonhomogSolOn_ivp_iff ordConnected_Icc hf hΦ.isQuatFundMatrixOn ht₀).2 fun _ _ ↦ rfl
  refine ⟨x, hx.1, hx.2, fun y hy hy₀ t ht ↦ ?_⟩
  exact (isQuatNonhomogSolOn_ivp_iff ordConnected_Icc hf hΦ.isQuatFundMatrixOn ht₀).1
    ⟨hy, hy₀⟩ t ht

omit [DecidableEq n] in
/-- Global existence and uniqueness for the quaternionic nonhomogeneous IVP on `ℝ`. -/
theorem existsUnique_isQuatNonhomogSol_ivp_univ {A : ℝ → Matrix n n ℍ[ℝ]} {f : ℝ → n → ℍ[ℝ]}
    (hA : Continuous A) (hf : Continuous f) (t₀ : ℝ) (x₀ : n → ℍ[ℝ]) :
    ∃! x : ℝ → n → ℍ[ℝ], IsQuatNonhomogSolOn A f Set.univ x ∧ x t₀ = x₀ := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isQuatNormalFundMatrixOn_univ hA t₀
  let x : ℝ → n → ℍ[ℝ] :=
    fun t ↦ Φ t *ᵥ (Ring.inverse (Φ t₀) *ᵥ x₀) + Φ t *ᵥ ∫ s in t₀..t, Ring.inverse (Φ s) *ᵥ f s
  refine ⟨x, (isQuatNonhomogSolOn_ivp_iff ordConnected_univ hf.continuousOn hΦ.isQuatFundMatrixOn
    (Set.mem_univ t₀)).2 fun _ _ ↦ rfl, fun y hy ↦ funext fun t ↦ ?_⟩
  exact (isQuatNonhomogSolOn_ivp_iff ordConnected_univ hf.continuousOn hΦ.isQuatFundMatrixOn
    (Set.mem_univ t₀)).1 hy t (Set.mem_univ t)

end RepresentationAndIVP

end ODE

end

