/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# One-Sided Complete Behaviors, Polynomial Annihilators, and Structure Indices

This module develops the behavioral theory of discrete-time linear time-invariant (LTI) systems
over the one-sided time axis `ℕ` and their intrinsic complexity invariants `c = (m, l, n)`:

1. **One-sided shifts, finite-horizon restrictions, complete behaviors, and annihilators**:
   `natShift`, `natShiftLM`, `continuous_natShift`, `restrictTraj`, `restrictTrajLM`,
   `continuous_restrictTraj`, unbundled behavioral predicates (`IsLinearBehavior`,
   `IsTimeInvariantNat`, `IsCompleteBehavior`), the bundled class `LTIBehavior q` (`\mathcal{L}^q`),
   restricted behaviors `LTIBehavior.restricted`, the projective-limit completeness characterization
   `LTIBehavior.mem_iff_forall_restrictTraj_mem`, polynomial difference operators `polyDiffOp`, and
   Noetherian finite generation of `LTIBehavior.annihilatorSubmodule`.
2. **Intrinsic structure indices and restricted behavior dimension**:
   completeness lag `LTIBehavior.IsLagComplete`, unconditional existence
   `LTIBehavior.exists_isLagComplete`, minimal lag `LTIBehavior.lag`, zero-padded free-step
   subspaces `LTIBehavior.freeStep`, prefix rank-nullity step `LTIBehavior.finrank_restricted_succ`,
   antitonicity and stabilization at `B.lag`, complexity invariants (`LTIBehavior.inputDim`,
   `LTIBehavior.order`, `LTIBehavior.complexity`), and the restricted dimension formula
   `LTIBehavior.finrank_restricted_eq` (`dim B|_L = m * L + n` for `L ≥ B.lag`).

## Main declarations

* `PaperLib.BehavioralControl.natShift`, `PaperLib.BehavioralControl.restrictTraj`,
  `PaperLib.BehavioralControl.LTIBehavior`, `PaperLib.BehavioralControl.LTIBehavior.restricted`,
  `PaperLib.BehavioralControl.LTIBehavior.mem_iff_forall_restrictTraj_mem`
* `PaperLib.BehavioralControl.polyDiffOp`,
  `PaperLib.BehavioralControl.LTIBehavior.annihilatorSubmodule`,
  `PaperLib.BehavioralControl.LTIBehavior.exists_finset_annihilator`
* `PaperLib.BehavioralControl.LTIBehavior.IsLagComplete`,
  `PaperLib.BehavioralControl.LTIBehavior.exists_isLagComplete`,
  `PaperLib.BehavioralControl.LTIBehavior.lag`, `PaperLib.BehavioralControl.LTIBehavior.freeStep`,
  `PaperLib.BehavioralControl.LTIBehavior.inputDim`, `PaperLib.BehavioralControl.LTIBehavior.order`,
  `PaperLib.BehavioralControl.LTIBehavior.complexity`,
  `PaperLib.BehavioralControl.LTIBehavior.finrank_restricted_eq`,
  `PaperLib.BehavioralControl.LTIBehavior.finrank_restricted_le`
-/

public section

namespace PaperLib.BehavioralControl

/-! ### One-sided shifts, finite-horizon restrictions, and complete LTI behaviors -/

section OneSidedShift

/-- Shift a one-sided sequence `w : ℕ → α` forward by `t : ℕ`: `(natShift t w) t' = w (t + t')`. -/
@[expose] def natShift {α : Type*} (t : ℕ) (w : ℕ → α) : ℕ → α := fun t' ↦ w (t + t')

/-- Definitional equation for `PaperLib.BehavioralControl.natShift`. -/
theorem natShift_def {α : Type*} (t : ℕ) (w : ℕ → α) : natShift t w = fun t' ↦ w (t + t') := rfl

@[simp, grind =]
theorem natShift_apply {α : Type*} (t : ℕ) (w : ℕ → α) (t' : ℕ) :
    natShift t w t' = w (t + t') := rfl

@[simp]
theorem natShift_zero {α : Type*} (w : ℕ → α) : natShift 0 w = w := by
  ext t'; simp

/-- Shifting a one-sided sequence by `t` and then by `s` equals shifting by `s + t`. -/
theorem natShift_add {α : Type*} (s t : ℕ) (w : ℕ → α) :
    natShift s (natShift t w) = natShift (s + t) w := by
  ext t'; simp [Nat.add_left_comm, Nat.add_assoc]

@[simp]
theorem natShift_smul {R α : Type*} [SMul R α] (t : ℕ) (r : R) (w : ℕ → α) :
    natShift t (r • w) = r • natShift t w := rfl

/-- The `t`-step one-sided shift as an `R`-linear endomorphism of `ℕ → α`. -/
def natShiftLM (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (t : ℕ) :
    (ℕ → α) →ₗ[R] (ℕ → α) where
  toFun := natShift t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `PaperLib.BehavioralControl.natShiftLM`. -/
theorem natShiftLM_def (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (t : ℕ)
    (w : ℕ → α) : natShiftLM R α t w = natShift t w := by rfl

@[simp, grind =]
theorem natShiftLM_apply (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (t : ℕ)
    (w : ℕ → α) : natShiftLM R α t w = natShift t w := by rfl

/-- Continuity of `natShift t` in the product topology on `ℕ → α`. -/
theorem continuous_natShift {α : Type*} [TopologicalSpace α] (t : ℕ) :
    Continuous (natShift (α := α) t) :=
  continuous_pi fun t' ↦ continuous_apply (t + t')

/-- Restrict a one-sided sequence `w : ℕ → α` to its initial `T`-step window `Fin T → α`. -/
@[expose] def restrictTraj {α : Type*} (T : ℕ) (w : ℕ → α) : Fin T → α := fun i ↦ w i.1

/-- Definitional equation for `PaperLib.BehavioralControl.restrictTraj`. -/
theorem restrictTraj_def {α : Type*} (T : ℕ) (w : ℕ → α) :
    restrictTraj T w = fun i ↦ w i.1 := rfl

@[simp, grind =]
theorem restrictTraj_apply {α : Type*} (T : ℕ) (w : ℕ → α) (i : Fin T) :
    restrictTraj T w i = w i.1 := rfl

/-- Initial `T`-step window restriction as an `R`-linear map `(ℕ → α) →ₗ[R] (Fin T → α)`. -/
def restrictTrajLM (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (T : ℕ) :
    (ℕ → α) →ₗ[R] (Fin T → α) where
  toFun := restrictTraj T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `PaperLib.BehavioralControl.restrictTrajLM`. -/
theorem restrictTrajLM_def (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (T : ℕ)
    (w : ℕ → α) : restrictTrajLM R α T w = restrictTraj T w := by rfl

@[simp, grind =]
theorem restrictTrajLM_apply (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (T : ℕ)
    (w : ℕ → α) : restrictTrajLM R α T w = restrictTraj T w := by rfl

/-- Continuity of `restrictTraj T` from the product topology on `ℕ → α` to `Fin T → α`. -/
theorem continuous_restrictTraj {α : Type*} [TopologicalSpace α] (T : ℕ) :
    Continuous (restrictTraj (α := α) T) :=
  continuous_pi fun i ↦ continuous_apply i.1

end OneSidedShift

section LTIBehaviors

/-- A trajectory set `B ⊆ (ℕ → (Fin q → ℝ))` is linear if it is the carrier of an `ℝ`-submodule. -/
@[expose] def IsLinearBehavior {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) : Prop :=
  ∃ S : Submodule ℝ (ℕ → (Fin q → ℝ)), (S : Set (ℕ → (Fin q → ℝ))) = B

/-- Definitional equation for `PaperLib.BehavioralControl.IsLinearBehavior`. -/
theorem isLinearBehavior_def {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsLinearBehavior B = ∃ S : Submodule ℝ (ℕ → (Fin q → ℝ)), (S : Set (ℕ → (Fin q → ℝ))) = B :=
  rfl

@[grind =]
theorem isLinearBehavior_iff {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsLinearBehavior B ↔ ∃ S : Submodule ℝ (ℕ → (Fin q → ℝ)), (S : Set (ℕ → (Fin q → ℝ))) = B :=
  Iff.rfl

/-- A trajectory set `B ⊆ (ℕ → (Fin q → ℝ))` is time-invariant on `ℕ` if it is closed under all
forward shifts `natShift t`. -/
@[expose] def IsTimeInvariantNat {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) : Prop :=
  ∀ t : ℕ, ∀ w ∈ B, natShift t w ∈ B

/-- Definitional equation for `PaperLib.BehavioralControl.IsTimeInvariantNat`. -/
theorem isTimeInvariantNat_def {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsTimeInvariantNat B = ∀ t : ℕ, ∀ w ∈ B, natShift t w ∈ B := rfl

@[grind =]
theorem isTimeInvariantNat_iff {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsTimeInvariantNat B ↔ ∀ t : ℕ, ∀ w ∈ B, natShift t w ∈ B := Iff.rfl

/-- A trajectory set `B ⊆ (ℕ → (Fin q → ℝ))` is complete if it is closed in the product topology of
pointwise convergence on `ℕ → (Fin q → ℝ)`. -/
@[expose] def IsCompleteBehavior {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) : Prop :=
  IsClosed B

/-- Definitional equation for `PaperLib.BehavioralControl.IsCompleteBehavior`. -/
theorem isCompleteBehavior_def {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsCompleteBehavior B = IsClosed B := rfl

@[simp, grind =]
theorem isCompleteBehavior_iff {q : ℕ} (B : Set (ℕ → (Fin q → ℝ))) :
    IsCompleteBehavior B ↔ IsClosed B := Iff.rfl

/-- Bundled linear, time-invariant, complete discrete-time behavior (`\mathcal{L}^q`) on `q`
manifest real variables over the one-sided time axis `ℕ`. -/
@[ext]
structure LTIBehavior (q : ℕ) where
  /-- Underlying `ℝ`-linear subspace of trajectories `ℕ → (Fin q → ℝ)`. -/
  toSubmodule : Submodule ℝ (ℕ → (Fin q → ℝ))
  /-- Closure under all forward shifts `natShift t`. -/
  natShift_mem' : ∀ t : ℕ, ∀ w ∈ toSubmodule, natShift t w ∈ toSubmodule
  /-- Topological completeness: closedness in the product topology of pointwise convergence. -/
  isClosed' : IsClosed (toSubmodule : Set (ℕ → (Fin q → ℝ)))

/-- Trajectory membership `SetLike` instance on `LTIBehavior q`. -/
instance instSetLikeLTIBehavior (q : ℕ) : SetLike (LTIBehavior q) (ℕ → (Fin q → ℝ)) where
  coe B := (B.toSubmodule : Set (ℕ → (Fin q → ℝ)))
  coe_injective _ _ h := LTIBehavior.ext (SetLike.coe_injective h)

namespace LTIBehavior

variable {q : ℕ}

@[simp, grind =]
theorem mem_toSubmodule {B : LTIBehavior q} {w : ℕ → (Fin q → ℝ)} :
    w ∈ B.toSubmodule ↔ w ∈ B := Iff.rfl

@[simp]
theorem coe_toSubmodule (B : LTIBehavior q) :
    (B.toSubmodule : Set (ℕ → (Fin q → ℝ))) = (B : Set (ℕ → (Fin q → ℝ))) := rfl

@[simp]
theorem zero_mem (B : LTIBehavior q) : (0 : ℕ → (Fin q → ℝ)) ∈ B :=
  B.toSubmodule.zero_mem

/-- Addition closure of `LTIBehavior`. -/
theorem add_mem {B : LTIBehavior q} {w₁ w₂ : ℕ → (Fin q → ℝ)} (h₁ : w₁ ∈ B) (h₂ : w₂ ∈ B) :
    w₁ + w₂ ∈ B :=
  B.toSubmodule.add_mem h₁ h₂

/-- Negation closure of `LTIBehavior`. -/
theorem neg_mem {B : LTIBehavior q} {w : ℕ → (Fin q → ℝ)} (hw : w ∈ B) : -w ∈ B :=
  B.toSubmodule.neg_mem hw

/-- Subtraction closure of `LTIBehavior`. -/
theorem sub_mem {B : LTIBehavior q} {w₁ w₂ : ℕ → (Fin q → ℝ)} (h₁ : w₁ ∈ B) (h₂ : w₂ ∈ B) :
    w₁ - w₂ ∈ B :=
  B.toSubmodule.sub_mem h₁ h₂

/-- Scalar multiplication closure of `LTIBehavior`. -/
theorem smul_mem {B : LTIBehavior q} (c : ℝ) {w : ℕ → (Fin q → ℝ)} (hw : w ∈ B) :
    c • w ∈ B :=
  B.toSubmodule.smul_mem c hw

/-- Forward shift invariance of `LTIBehavior`. -/
theorem natShift_mem {B : LTIBehavior q} (t : ℕ) {w : ℕ → (Fin q → ℝ)} (hw : w ∈ B) :
    natShift t w ∈ B :=
  B.natShift_mem' t w hw

/-- Closedness of `LTIBehavior` in the product topology on `ℕ → (Fin q → ℝ)`. -/
theorem isClosed (B : LTIBehavior q) : IsClosed (B : Set (ℕ → (Fin q → ℝ))) :=
  B.isClosed'

/-- Every `B : LTIBehavior q` satisfies `IsLinearBehavior`, `IsTimeInvariantNat`, and
`IsCompleteBehavior`. -/
theorem isLinear_and_timeInvariant_and_complete (B : LTIBehavior q) :
    IsLinearBehavior (B : Set (ℕ → (Fin q → ℝ))) ∧
      IsTimeInvariantNat (B : Set (ℕ → (Fin q → ℝ))) ∧
      IsCompleteBehavior (B : Set (ℕ → (Fin q → ℝ))) :=
  ⟨⟨B.toSubmodule, rfl⟩, fun t _ hw ↦ B.natShift_mem t hw, B.isClosed⟩

/-- The `T`-step restricted behavior `B|_T ⊆ (Fin T → (Fin q → ℝ))`. -/
def restricted (B : LTIBehavior q) (T : ℕ) : Submodule ℝ (Fin T → (Fin q → ℝ)) :=
  B.toSubmodule.map (restrictTrajLM ℝ (Fin q → ℝ) T)

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.restricted`. -/
theorem restricted_def (B : LTIBehavior q) (T : ℕ) :
    B.restricted T = B.toSubmodule.map (restrictTrajLM ℝ (Fin q → ℝ) T) := by rfl

@[grind =]
theorem mem_restricted_iff {B : LTIBehavior q} {T : ℕ} {w : Fin T → (Fin q → ℝ)} :
    w ∈ B.restricted T ↔ ∃ v ∈ B, restrictTraj T v = w := by
  simp [restricted]

/-- Projective-limit characterization of completeness: a trajectory `w : ℕ → (Fin q → ℝ)` belongs
to `B : LTIBehavior q` if and only if every finite-horizon prefix `restrictTraj L w` belongs to
`B.restricted L`. -/
theorem mem_iff_forall_restrictTraj_mem {B : LTIBehavior q} {w : ℕ → (Fin q → ℝ)} :
    w ∈ B ↔ ∀ L : ℕ, restrictTraj L w ∈ B.restricted L := by
  refine ⟨fun hw L ↦ mem_restricted_iff.mpr ⟨w, hw, rfl⟩, fun h ↦ ?_⟩
  have hex : ∀ L : ℕ, ∃ v ∈ B, restrictTraj L v = restrictTraj L w := fun L ↦ by
    simpa only [mem_restricted_iff] using h L
  choose v hv_mem hv_eq using hex
  have htend : Filter.Tendsto v Filter.atTop (nhds w) := by
    rw [tendsto_pi_nhds]
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (t + 1)] with L hL
    have ht : t < L := by omega
    exact (congrFun (hv_eq L) ⟨t, ht⟩).symm
  exact B.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hv_mem)

end LTIBehavior

end LTIBehaviors

/-! ### Polynomial difference operators and Noetherian behavioral annihilators -/

section Annihilators

/-- Polynomial row-vector difference operator `(p(σ) w) t = ∑ j, ∑ k ∈ (p j).support, coeff * w`
acting on one-sided trajectories `w : ℕ → (Fin q → ℝ)`. -/
noncomputable def polyDiffOp {q : ℕ} (p : Fin q → Polynomial ℝ) (w : ℕ → (Fin q → ℝ)) (t : ℕ) :
    ℝ :=
  ∑ j : Fin q, (p j).sum fun k c ↦ c * w (t + k) j

/-- Definitional equation for `PaperLib.BehavioralControl.polyDiffOp`. -/
theorem polyDiffOp_def {q : ℕ} (p : Fin q → Polynomial ℝ) (w : ℕ → (Fin q → ℝ)) (t : ℕ) :
    polyDiffOp p w t = ∑ j : Fin q, (p j).sum fun k c ↦ c * w (t + k) j := by rfl

@[simp]
theorem polyDiffOp_zero_left {q : ℕ} (w : ℕ → (Fin q → ℝ)) (t : ℕ) :
    polyDiffOp (0 : Fin q → Polynomial ℝ) w t = 0 := by
  simp [polyDiffOp]

/-- Additivity of `polyDiffOp` in the polynomial row vector `p`. -/
theorem polyDiffOp_add_left {q : ℕ} (p₁ p₂ : Fin q → Polynomial ℝ) (w : ℕ → (Fin q → ℝ))
    (t : ℕ) : polyDiffOp (p₁ + p₂) w t = polyDiffOp p₁ w t + polyDiffOp p₂ w t := by
  simp only [polyDiffOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Polynomial.sum_add_index (p₁ j) (p₂ j) _ (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _)

private lemma polyDiffOp_real_smul {q : ℕ} (a : ℝ) (p : Fin q → Polynomial ℝ)
    (w : ℕ → (Fin q → ℝ)) (t : ℕ) :
    polyDiffOp (a • p) w t = a * polyDiffOp p w t := by
  simp only [polyDiffOp, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.sum_smul_index (p j) a (fun k c ↦ c * w (t + k) j) (fun k ↦ zero_mul _)]
  simp only [Polynomial.sum_def, Finset.mul_sum, mul_assoc]

/-- Multiplying a polynomial row by `Polynomial.X` shifts `polyDiffOp` forward by one step. -/
theorem polyDiffOp_X_smul {q : ℕ} (p : Fin q → Polynomial ℝ) (w : ℕ → (Fin q → ℝ)) (t : ℕ) :
    polyDiffOp ((Polynomial.X : Polynomial ℝ) • p) w t = polyDiffOp p w (t + 1) := by
  simp only [polyDiffOp, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  induction p j using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _),
      Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _), hf, hg]
  | monomial n a =>
    have hX : (Polynomial.X : Polynomial ℝ) * Polynomial.monomial n a =
        Polynomial.monomial (n + 1) a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ',
        ← mul_assoc, mul_comm (Polynomial.X : Polynomial ℝ) (Polynomial.C a), mul_assoc]
    rw [hX, Polynomial.sum_monomial_index a (fun k c ↦ c * w (t + k) j) (zero_mul _),
      Polynomial.sum_monomial_index a (fun k c ↦ c * w (t + 1 + k) j) (zero_mul _),
      show t + (n + 1) = t + 1 + n by omega]

/-- If `polyDiffOp p w` vanishes at all times, then `polyDiffOp (f • p) w` vanishes at all times
for every scalar polynomial `f : Polynomial ℝ`. -/
theorem polyDiffOp_smul_eq_zero {q : ℕ} {w : ℕ → (Fin q → ℝ)} (f : Polynomial ℝ)
    {p : Fin q → Polynomial ℝ} (hp : ∀ t : ℕ, polyDiffOp p w t = 0) (t : ℕ) :
    polyDiffOp (f • p) w t = 0 := by
  induction f using Polynomial.induction_on' generalizing t with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [add_smul, polyDiffOp_add_left, hf₁ t, hf₂ t, add_zero]
  | monomial n a =>
    induction n generalizing t with
    | zero =>
      have h0 : Polynomial.monomial 0 a • p = a • p := by
        ext j k; simp [Polynomial.monomial_zero_left]
      rw [h0, polyDiffOp_real_smul, hp t, mul_zero]
    | succ n ihn =>
      have hsucc : Polynomial.monomial (n + 1) a • p =
          (Polynomial.X : Polynomial ℝ) • (Polynomial.monomial n a • p) := by
        refine funext fun j ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
        ring
      rw [hsucc, polyDiffOp_X_smul, ihn (t + 1)]

/-- The polynomial annihilator module `B^\perp ⊆ (Fin q → Polynomial ℝ)` of `B : LTIBehavior q`,
consisting of all polynomial rows `p` whose difference operator annihilates every `v ∈ B`. -/
noncomputable def LTIBehavior.annihilatorSubmodule {q : ℕ} (B : LTIBehavior q) :
    Submodule (Polynomial ℝ) (Fin q → Polynomial ℝ) where
  carrier := { p | ∀ v ∈ B, ∀ t : ℕ, polyDiffOp p v t = 0 }
  zero_mem' v _ t := polyDiffOp_zero_left v t
  add_mem' {p₁ p₂} h₁ h₂ v hv t := by rw [polyDiffOp_add_left, h₁ v hv t, h₂ v hv t, add_zero]
  smul_mem' f {_} hp v hv t := polyDiffOp_smul_eq_zero f (hp v hv) t

/-- Definitional characterization of membership in `LTIBehavior.annihilatorSubmodule`. -/
theorem LTIBehavior.annihilatorSubmodule_def {q : ℕ} (B : LTIBehavior q) :
    (B.annihilatorSubmodule : Set (Fin q → Polynomial ℝ)) =
      { p | ∀ v ∈ B, ∀ t : ℕ, polyDiffOp p v t = 0 } := by rfl

@[grind =]
theorem LTIBehavior.mem_annihilatorSubmodule_iff {q : ℕ} {B : LTIBehavior q}
    {p : Fin q → Polynomial ℝ} :
    p ∈ B.annihilatorSubmodule ↔ ∀ v ∈ B, ∀ t : ℕ, polyDiffOp p v t = 0 := Iff.rfl

/-- By Hilbert's basis theorem over `ℝ[X]`, `B.annihilatorSubmodule` is finitely generated. -/
theorem LTIBehavior.fg_annihilatorSubmodule {q : ℕ} (B : LTIBehavior q) :
    B.annihilatorSubmodule.FG :=
  IsNoetherian.noetherian B.annihilatorSubmodule

private lemma polyDiffOp_dualFunctional {q L : ℕ} (ξ : Module.Dual ℝ (Fin L → (Fin q → ℝ)))
    (u : ℕ → (Fin q → ℝ)) (t : ℕ) :
    polyDiffOp (fun j ↦ ∑ k : Fin L, Polynomial.monomial k.1 (ξ (Pi.single k (Pi.single j 1))))
        u t = ξ (restrictTraj L (natShift t u)) := by
  have hrow (j : Fin q) :
      (∑ k : Fin L, Polynomial.monomial k.1 (ξ (Pi.single k (Pi.single j 1)))).sum
          (fun m c ↦ c * u (t + m) j) =
        ∑ k : Fin L, ξ (Pi.single k (Pi.single j 1)) * u (t + k.1) j := by
    classical
    have hsum : ∀ s : Finset (Fin L),
        (∑ k ∈ s, Polynomial.monomial k.1 (ξ (Pi.single k (Pi.single j 1)))).sum
            (fun m c ↦ c * u (t + m) j) =
          ∑ k ∈ s, ξ (Pi.single k (Pi.single j 1)) * u (t + k.1) j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _),
          Polynomial.sum_monomial_index (ξ (Pi.single a (Pi.single j 1)))
            (fun m c ↦ c * u (t + m) j) (zero_mul _), ih]
    exact hsum Finset.univ
  simp only [polyDiffOp, hrow]
  have hdecomp : restrictTraj L (natShift t u) =
      ∑ k : Fin L, ∑ j : Fin q, u (t + k.1) j • Pi.single k (Pi.single j (1 : ℝ)) := by
    ext k j
    simp only [restrictTraj_apply, natShift_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hr)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ j))
    · intro r _ hr
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [Pi.single_eq_of_ne (Ne.symm hr)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ k))
  rw [hdecomp, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Duality characterization of `B : LTIBehavior q`: a trajectory `w` belongs to `B` if and only if
it is annihilated by every `p ∈ B.annihilatorSubmodule`. -/
theorem LTIBehavior.mem_iff_forall_annihilatorSubmodule {q : ℕ} {B : LTIBehavior q}
    {w : ℕ → (Fin q → ℝ)} :
    w ∈ B ↔ ∀ p ∈ B.annihilatorSubmodule, ∀ t : ℕ, polyDiffOp p w t = 0 := by
  refine ⟨fun hw p hp t ↦ B.mem_annihilatorSubmodule_iff.mp hp w hw t, fun hann ↦ ?_⟩
  rw [B.mem_iff_forall_restrictTraj_mem]
  intro L
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (B.restricted L) (restrictTraj L w)]
  intro ξ hξ
  let pξ : Fin q → Polynomial ℝ :=
    fun j ↦ ∑ k : Fin L, Polynomial.monomial k.1 (ξ (Pi.single k (Pi.single j 1)))
  have hpξ : pξ ∈ B.annihilatorSubmodule := by
    rw [B.mem_annihilatorSubmodule_iff]
    intro v hv t
    rw [polyDiffOp_dualFunctional]
    exact (Submodule.mem_dualAnnihilator ξ).mp hξ _
      (B.mem_restricted_iff.mpr ⟨natShift t v, B.natShift_mem t hv, rfl⟩)
  have h0 := hann pξ hpξ 0
  rwa [polyDiffOp_dualFunctional, natShift_zero] at h0

/-- Every `B : LTIBehavior q` admits a finite polynomial kernel representation `S ⊆ B^\perp`. -/
theorem LTIBehavior.exists_finset_annihilator {q : ℕ} (B : LTIBehavior q) :
    ∃ S : Finset (Fin q → Polynomial ℝ),
      (↑S : Set (Fin q → Polynomial ℝ)) ⊆ B.annihilatorSubmodule ∧
      ∀ w : ℕ → (Fin q → ℝ), w ∈ B ↔ ∀ p ∈ S, ∀ t : ℕ, polyDiffOp p w t = 0 := by
  obtain ⟨S, hS⟩ := B.fg_annihilatorSubmodule
  have hsub : (↑S : Set (Fin q → Polynomial ℝ)) ⊆ B.annihilatorSubmodule := by
    rw [← hS]; exact Submodule.subset_span
  refine ⟨S, hsub, fun w ↦ ⟨fun hw p hp t ↦
    B.mem_annihilatorSubmodule_iff.mp (hsub hp) w hw t, fun hSw ↦ ?_⟩⟩
  rw [B.mem_iff_forall_annihilatorSubmodule]
  let annW : Submodule (Polynomial ℝ) (Fin q → Polynomial ℝ) :=
    { carrier := { p | ∀ t : ℕ, polyDiffOp p w t = 0 }
      zero_mem' := fun t ↦ polyDiffOp_zero_left w t
      add_mem' := fun {p₁ p₂} h₁ h₂ t ↦ by rw [polyDiffOp_add_left, h₁ t, h₂ t, add_zero]
      smul_mem' := fun f {_} hp t ↦ polyDiffOp_smul_eq_zero f hp t }
  have hle : B.annihilatorSubmodule ≤ annW := by
    rw [← hS, Submodule.span_le]
    exact fun p hp ↦ hSw p hp
  exact fun p hp ↦ hle hp

end Annihilators

/-! ### Lag completeness, free-step subspaces, complexity indices, and restricted dimension -/

section StructureIndices

namespace LTIBehavior

variable {q : ℕ}

/-- An integer `l : ℕ` is a completeness lag for `B : LTIBehavior q` if membership in `B` is tested
by `(l + 1)`-step windows along all shifts `natShift t w`. -/
@[expose] def IsLagComplete (B : LTIBehavior q) (l : ℕ) : Prop :=
  ∀ w : ℕ → (Fin q → ℝ),
    (∀ t : ℕ, restrictTraj (l + 1) (natShift t w) ∈ B.restricted (l + 1)) → w ∈ B

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.IsLagComplete`. -/
theorem isLagComplete_def (B : LTIBehavior q) (l : ℕ) :
    B.IsLagComplete l =
      (∀ w : ℕ → (Fin q → ℝ),
        (∀ t : ℕ, restrictTraj (l + 1) (natShift t w) ∈ B.restricted (l + 1)) → w ∈ B) := rfl

@[grind =]
theorem isLagComplete_iff {B : LTIBehavior q} {l : ℕ} :
    B.IsLagComplete l ↔
      ∀ w : ℕ → (Fin q → ℝ),
        (∀ t : ℕ, restrictTraj (l + 1) (natShift t w) ∈ B.restricted (l + 1)) → w ∈ B := Iff.rfl

/-- Upward monotonicity of `IsLagComplete`: if `l` is a completeness lag and `l ≤ l'`, then `l'` is
also a completeness lag. -/
theorem IsLagComplete.mono {B : LTIBehavior q} {l l' : ℕ} (hl : B.IsLagComplete l)
    (hle : l ≤ l') : B.IsLagComplete l' := by
  intro w hw
  refine hl w fun t ↦ ?_
  obtain ⟨v, hv, hveq⟩ := mem_restricted_iff.mp (hw t)
  refine mem_restricted_iff.mpr ⟨v, hv, ?_⟩
  ext i j
  exact congrFun (congrFun hveq ⟨i.1, by omega⟩) j

/-- Every complete linear time-invariant behavior `B : LTIBehavior q` admits a finite completeness
lag `l : ℕ`. -/
theorem exists_isLagComplete (B : LTIBehavior q) : ∃ l : ℕ, B.IsLagComplete l := by
  obtain ⟨S, hS_sub, hS_iff⟩ := B.exists_finset_annihilator
  let l : ℕ := S.sup fun p ↦ Finset.univ.sup fun j : Fin q ↦ (p j).natDegree
  refine ⟨l, fun w hw ↦ (hS_iff w).mpr fun p hp t ↦ ?_⟩
  obtain ⟨v, hv, hveq⟩ := mem_restricted_iff.mp (hw t)
  have hdeg : ∀ j : Fin q, ∀ k ∈ (p j).support, k < l + 1 := by
    intro j k hk
    have hk_le : k ≤ (p j).natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    have hj_le : (p j).natDegree ≤ Finset.univ.sup fun r : Fin q ↦ (p r).natDegree :=
      Finset.le_sup (f := fun r : Fin q ↦ (p r).natDegree) (Finset.mem_univ j)
    have hp_le : (Finset.univ.sup fun r : Fin q ↦ (p r).natDegree) ≤ l :=
      Finset.le_sup (f := fun q_poly : Fin q → Polynomial ℝ ↦
        Finset.univ.sup fun r : Fin q ↦ (q_poly r).natDegree) hp
    omega
  have heval : polyDiffOp p w t = polyDiffOp p v 0 := by
    simp only [polyDiffOp, Polynomial.sum_def, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < l + 1 := hdeg j k hk
    have hval := congrFun (congrFun hveq ⟨k, hklt⟩) j
    simp only [restrictTraj_apply, natShift_apply] at hval
    rw [hval]
  rw [heval]
  exact B.mem_annihilatorSubmodule_iff.mp (hS_sub hp) v hv 0

/-- The minimal completeness lag `\ell(B)` of `B : LTIBehavior q`. -/
noncomputable def lag (B : LTIBehavior q) : ℕ :=
  @Nat.find _ (Classical.decPred _) B.exists_isLagComplete

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.lag`. -/
theorem lag_def (B : LTIBehavior q) :
    B.lag = @Nat.find _ (Classical.decPred _) B.exists_isLagComplete := by rfl

/-- `B.lag` is a completeness lag for `B`. -/
theorem isLagComplete_lag (B : LTIBehavior q) : B.IsLagComplete B.lag :=
  @Nat.find_spec _ (Classical.decPred _) B.exists_isLagComplete

/-- Minimality of `B.lag`: `B.lag ≤ l` whenever `B.IsLagComplete l`. -/
theorem lag_le_of_isLagComplete {B : LTIBehavior q} {l : ℕ} (hl : B.IsLagComplete l) :
    B.lag ≤ l :=
  @Nat.find_min' _ (Classical.decPred _) B.exists_isLagComplete l hl

/-- Every `l ≥ B.lag` is a completeness lag for `B`. -/
theorem isLagComplete_of_lag_le {B : LTIBehavior q} {l : ℕ} (hl : B.lag ≤ l) :
    B.IsLagComplete l :=
  B.isLagComplete_lag.mono hl

/-- Exact characterization of completeness lags in terms of `B.lag`. -/
theorem isLagComplete_iff_lag_le {B : LTIBehavior q} {l : ℕ} :
    B.IsLagComplete l ↔ B.lag ≤ l :=
  ⟨lag_le_of_isLagComplete, isLagComplete_of_lag_le⟩

end LTIBehavior

/-- Zero-padded `(k + 1)`-step trajectory equal to `0` on `0 .. k - 1` and `x` at step `k`. -/
@[expose] def zeroPadSnoc {α : Type*} [Zero α] (k : ℕ) (x : α) : Fin (k + 1) → α :=
  Fin.snoc 0 x

/-- Definitional equation for `PaperLib.BehavioralControl.zeroPadSnoc`. -/
theorem zeroPadSnoc_def {α : Type*} [Zero α] (k : ℕ) (x : α) :
    zeroPadSnoc k x = Fin.snoc 0 x := rfl

@[simp, grind =]
theorem zeroPadSnoc_castSucc {α : Type*} [Zero α] (k : ℕ) (x : α) (i : Fin k) :
    zeroPadSnoc k x i.castSucc = 0 := by
  simp [zeroPadSnoc]

@[simp, grind =]
theorem zeroPadSnoc_last {α : Type*} [Zero α] (k : ℕ) (x : α) :
    zeroPadSnoc k x (Fin.last k) = x := by
  simp [zeroPadSnoc]

/-- `zeroPadSnoc k` as an `ℝ`-linear embedding `(Fin q → ℝ) →ₗ[ℝ] (Fin (k + 1) → (Fin q → ℝ))`. -/
def zeroPadSnocLM (k q : ℕ) : (Fin q → ℝ) →ₗ[ℝ] (Fin (k + 1) → (Fin q → ℝ)) where
  toFun := zeroPadSnoc k
  map_add' x y := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp, grind =]
theorem zeroPadSnocLM_apply (k q : ℕ) (x : Fin q → ℝ) :
    zeroPadSnocLM k q x = zeroPadSnoc k x := by rfl

namespace LTIBehavior

variable {q : ℕ}

/-- The `k`-th free-step subspace `\mathcal{F}_k(B) = { x ∈ ℝ^q | zeroPadSnoc k x ∈ B|_{k+1} }`. -/
def freeStep (B : LTIBehavior q) (k : ℕ) : Submodule ℝ (Fin q → ℝ) :=
  (B.restricted (k + 1)).comap (zeroPadSnocLM k q)

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.freeStep`. -/
theorem freeStep_def (B : LTIBehavior q) (k : ℕ) :
    B.freeStep k = (B.restricted (k + 1)).comap (zeroPadSnocLM k q) := by rfl

@[simp, grind =]
theorem mem_freeStep_iff {B : LTIBehavior q} {k : ℕ} {x : Fin q → ℝ} :
    x ∈ B.freeStep k ↔ zeroPadSnoc k x ∈ B.restricted (k + 1) := Iff.rfl

@[simp]
theorem finrank_restricted_zero (B : LTIBehavior q) :
    Module.finrank ℝ (B.restricted 0) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- Exact rank-nullity step for restricted behaviors:
`dim B|_{k+1} = dim B|_k + dim (B.freeStep k)`. -/
theorem finrank_restricted_succ (B : LTIBehavior q) (k : ℕ) :
    Module.finrank ℝ (B.restricted (k + 1)) =
      Module.finrank ℝ (B.restricted k) + Module.finrank ℝ (B.freeStep k) := by
  let f : B.restricted (k + 1) →ₗ[ℝ] B.restricted k :=
    { toFun := fun w ↦ ⟨Fin.init w.1, by
        obtain ⟨v, hv, hveq⟩ := mem_restricted_iff.mp w.2
        refine mem_restricted_iff.mpr ⟨v, hv, ?_⟩
        ext i j
        simpa [Fin.init] using congrFun (congrFun hveq i.castSucc) j⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext i; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i; rfl) }
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := mem_restricted_iff.mp hu
    exact ⟨⟨restrictTraj (k + 1) v, mem_restricted_iff.mpr ⟨v, hv, rfl⟩⟩,
      Subtype.ext (by ext i; rfl)⟩
  let eKer : B.freeStep k ≃ₗ[ℝ] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨⟨zeroPadSnoc k x.1, mem_freeStep_iff.mp x.2⟩, by
        rw [LinearMap.mem_ker]; refine Subtype.ext ?_; ext i; simp [f, Fin.init]⟩
      invFun := fun w ↦ ⟨w.1.1 (Fin.last k), by
        rw [mem_freeStep_iff]
        have hinit : Fin.init w.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp w.2)
        have hsnoc : zeroPadSnoc k (w.1.1 (Fin.last k)) = w.1.1 := by
          rw [zeroPadSnoc_def, ← hinit, Fin.snoc_init_self]
        rw [hsnoc]; exact w.1.2⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add (zeroPadSnocLM k q) x.1 y.1))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (map_smul (zeroPadSnocLM k q) c x.1))
      left_inv := fun x ↦ Subtype.ext (zeroPadSnoc_last k x.1)
      right_inv := fun w ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        change zeroPadSnoc k (w.1.1 (Fin.last k)) = w.1.1
        have hinit : Fin.init w.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp w.2)
        rw [zeroPadSnoc_def, ← hinit, Fin.snoc_init_self] }
  have hrng : Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ (B.restricted k) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  have hker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (B.freeStep k) :=
    eKer.symm.finrank_eq
  linarith [LinearMap.finrank_range_add_finrank_ker f]

/-- Telescoping sum formula for the dimension of `B.restricted L`. -/
theorem finrank_restricted_eq_sum (B : LTIBehavior q) (L : ℕ) :
    Module.finrank ℝ (B.restricted L) =
      ∑ k ∈ Finset.range L, Module.finrank ℝ (B.freeStep k) := by
  induction L with
  | zero => simp
  | succ L ih => rw [finrank_restricted_succ, ih, Finset.sum_range_succ]

/-- One-step antitonicity of `freeStep`: `B.freeStep (k + 1) ≤ B.freeStep k`. -/
theorem freeStep_succ_le (B : LTIBehavior q) (k : ℕ) :
    B.freeStep (k + 1) ≤ B.freeStep k := by
  intro x hx
  obtain ⟨v, hv, hveq⟩ := mem_restricted_iff.mp (mem_freeStep_iff.mp hx)
  rw [mem_freeStep_iff, mem_restricted_iff]
  refine ⟨natShift 1 v, B.natShift_mem 1 hv, ?_⟩
  ext i j
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · have hlast := congrFun (congrFun hveq (Fin.last (k + 1))) j
    rw [restrictTraj_apply, zeroPadSnoc_last] at hlast
    rw [restrictTraj_apply, natShift_apply, zeroPadSnoc_last, Fin.val_last, Nat.add_comm 1 k]
    exact hlast
  · have hcast := congrFun (congrFun hveq (⟨1 + r.1, by omega⟩ : Fin (k + 1)).castSucc) j
    rw [restrictTraj_apply, zeroPadSnoc_castSucc] at hcast
    simpa [restrictTraj_apply, natShift_apply, zeroPadSnoc_castSucc] using hcast

/-- Antitonicity of `B.freeStep` across all `k₁ ≤ k₂`. -/
theorem freeStep_anti (B : LTIBehavior q) : Antitone B.freeStep :=
  antitone_nat_of_succ_le B.freeStep_succ_le

private lemma freeStep_le_succ_of_lag_le {B : LTIBehavior q} {k : ℕ} (hk : B.lag ≤ k) :
    B.freeStep k ≤ B.freeStep (k + 1) := by
  intro x hx
  obtain ⟨v, hv, hveq⟩ := mem_restricted_iff.mp (mem_freeStep_iff.mp hx)
  have hv_zero : ∀ s < k, v s = 0 := fun s hs ↦ by
    have hcast := congrFun hveq (⟨s, hs⟩ : Fin k).castSucc
    rwa [restrictTraj_apply, Fin.val_castSucc, zeroPadSnoc_castSucc] at hcast
  have hv_k : v k = x := by
    have hlast := congrFun hveq (Fin.last k)
    rwa [restrictTraj_apply, Fin.val_last, zeroPadSnoc_last] at hlast
  let v' : ℕ → (Fin q → ℝ) := fun t ↦ if t = 0 then 0 else v (t - 1)
  have hv'_mem : v' ∈ B := by
    refine B.isLagComplete_of_lag_le hk v' fun t ↦ ?_
    cases t with
    | zero =>
      have h0 : restrictTraj (k + 1) (natShift 0 v') = 0 := by
        ext i j
        simp only [restrictTraj_apply, natShift_zero, Pi.zero_apply, v']
        split_ifs with hi
        · rfl
        · rw [hv_zero (i.1 - 1) (by omega), Pi.zero_apply]
      rw [h0]; exact (B.restricted (k + 1)).zero_mem
    | succ s =>
      have hshift : natShift (s + 1) v' = natShift s v := by
        ext r j
        simp [natShift_apply, v', show s + 1 + r - 1 = s + r by omega]
      rw [hshift]
      exact mem_restricted_iff.mpr ⟨natShift s v, B.natShift_mem s hv, rfl⟩
  rw [mem_freeStep_iff, mem_restricted_iff]
  refine ⟨v', hv'_mem, ?_⟩
  ext i j
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp [v', hv_k]
  · simp only [restrictTraj_apply, Fin.val_castSucc, zeroPadSnoc_castSucc, Pi.zero_apply, v']
    split_ifs with hr
    · rfl
    · rw [hv_zero (r.1 - 1) (by omega), Pi.zero_apply]

/-- Stabilization of `B.freeStep`: for every `k ≥ B.lag`, `B.freeStep k = B.freeStep B.lag`. -/
theorem freeStep_eq_of_lag_le {B : LTIBehavior q} {k : ℕ} (hk : B.lag ≤ k) :
    B.freeStep k = B.freeStep B.lag := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact (le_antisymm (B.freeStep_succ_le m) (freeStep_le_succ_of_lag_le hm)).trans ih

/-- Intrinsic input cardinality `m(B) = dim_ℝ \mathcal{F}_{\ell(B)}(B)`. -/
noncomputable def inputDim (B : LTIBehavior q) : ℕ :=
  Module.finrank ℝ (B.freeStep B.lag)

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.inputDim`. -/
theorem inputDim_def (B : LTIBehavior q) :
    B.inputDim = Module.finrank ℝ (B.freeStep B.lag) := by rfl

/-- Intrinsic McMillan order `n(B) = ∑_{k < \ell(B)} (dim_ℝ \mathcal{F}_k(B) - m(B))`. -/
noncomputable def order (B : LTIBehavior q) : ℕ :=
  ∑ k ∈ Finset.range B.lag, (Module.finrank ℝ (B.freeStep k) - B.inputDim)

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.order`. -/
theorem order_def (B : LTIBehavior q) :
    B.order = ∑ k ∈ Finset.range B.lag, (Module.finrank ℝ (B.freeStep k) - B.inputDim) := by rfl

/-- Intrinsic behavioral complexity triple `c(B) = (m(B), \ell(B), n(B))`. -/
@[expose] noncomputable def complexity (B : LTIBehavior q) : ℕ × ℕ × ℕ :=
  (B.inputDim, B.lag, B.order)

/-- Definitional equation for `PaperLib.BehavioralControl.LTIBehavior.complexity`. -/
theorem complexity_def (B : LTIBehavior q) :
    B.complexity = (B.inputDim, B.lag, B.order) := rfl

/-- `B.inputDim` is bounded above by the ambient variable count `q`. -/
theorem inputDim_le (B : LTIBehavior q) : B.inputDim ≤ q := by
  rw [inputDim_def]
  simpa using (B.freeStep B.lag).finrank_le

/-- For every step `k : ℕ`, `B.inputDim ≤ dim_ℝ (B.freeStep k)`. -/
theorem inputDim_le_finrank_freeStep (B : LTIBehavior q) (k : ℕ) :
    B.inputDim ≤ Module.finrank ℝ (B.freeStep k) := by
  by_cases hk : k ≤ B.lag
  · exact Submodule.finrank_mono (B.freeStep_anti hk)
  · rw [B.freeStep_eq_of_lag_le (by omega), inputDim_def]

/-- Exact restricted behavior dimension formula (Willems 1986; Dörfler–Coulson–Markovsky 2023):
for every horizon `L ≥ B.lag`, `dim_ℝ (B.restricted L) = B.inputDim * L + B.order`. -/
theorem finrank_restricted_eq {B : LTIBehavior q} {L : ℕ} (hL : B.lag ≤ L) :
    Module.finrank ℝ (B.restricted L) = B.inputDim * L + B.order := by
  have hsum_eq : Module.finrank ℝ (B.restricted L) =
      (∑ k ∈ Finset.range B.lag, Module.finrank ℝ (B.freeStep k)) +
        ∑ x ∈ Finset.range (L - B.lag), Module.finrank ℝ (B.freeStep (B.lag + x)) := by
    rw [B.finrank_restricted_eq_sum]
    conv_lhs => rw [show L = B.lag + (L - B.lag) by omega]
    exact Finset.sum_range_add _ B.lag (L - B.lag)
  have hhead : ∑ k ∈ Finset.range B.lag, Module.finrank ℝ (B.freeStep k) =
      B.order + B.inputDim * B.lag := by
    have hsplit : ∀ k ∈ Finset.range B.lag,
        Module.finrank ℝ (B.freeStep k) =
          (Module.finrank ℝ (B.freeStep k) - B.inputDim) + B.inputDim := fun k _ ↦ by
      have hle := B.inputDim_le_finrank_freeStep k
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← order_def, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_comm]
  have htail : ∑ x ∈ Finset.range (L - B.lag), Module.finrank ℝ (B.freeStep (B.lag + x)) =
      B.inputDim * (L - B.lag) := by
    have heq : ∀ x ∈ Finset.range (L - B.lag),
        Module.finrank ℝ (B.freeStep (B.lag + x)) = B.inputDim := fun x _ ↦ by
      rw [B.freeStep_eq_of_lag_le (Nat.le_add_right _ _), inputDim_def]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hmul : B.inputDim * B.lag + B.inputDim * (L - B.lag) = B.inputDim * L := by
    rw [← mul_add, show B.lag + (L - B.lag) = L by omega]
  linarith

/-- Strict-lag specialization of `finrank_restricted_eq`: for `B.lag < L`,
`dim_ℝ (B.restricted L) = B.inputDim * L + B.order`. -/
theorem finrank_restricted_of_lag_lt {B : LTIBehavior q} {L : ℕ} (hL : B.lag < L) :
    Module.finrank ℝ (B.restricted L) = B.inputDim * L + B.order :=
  B.finrank_restricted_eq hL.le

/-- Universal upper bound on restricted behavior dimension: for every horizon `L : ℕ`,
`dim_ℝ (B.restricted L) ≤ B.inputDim * L + B.order`. -/
theorem finrank_restricted_le (B : LTIBehavior q) (L : ℕ) :
    Module.finrank ℝ (B.restricted L) ≤ B.inputDim * L + B.order := by
  by_cases hL : B.lag ≤ L
  · exact (B.finrank_restricted_eq hL).le
  · rw [B.finrank_restricted_eq_sum]
    have hsplit : B.order =
        (∑ k ∈ Finset.range L, (Module.finrank ℝ (B.freeStep k) - B.inputDim)) +
          ∑ x ∈ Finset.range (B.lag - L),
            (Module.finrank ℝ (B.freeStep (L + x)) - B.inputDim) := by
      rw [order_def]
      conv_lhs => rw [show B.lag = L + (B.lag - L) by omega]
      exact Finset.sum_range_add _ L (B.lag - L)
    have hhead : ∑ k ∈ Finset.range L, Module.finrank ℝ (B.freeStep k) =
        (∑ k ∈ Finset.range L, (Module.finrank ℝ (B.freeStep k) - B.inputDim)) +
          B.inputDim * L := by
      have hterm : ∀ k ∈ Finset.range L,
          Module.finrank ℝ (B.freeStep k) =
            (Module.finrank ℝ (B.freeStep k) - B.inputDim) + B.inputDim := fun k _ ↦ by
        have hle := B.inputDim_le_finrank_freeStep k
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_comm]
    omega

end LTIBehavior

end StructureIndices

end PaperLib.BehavioralControl
