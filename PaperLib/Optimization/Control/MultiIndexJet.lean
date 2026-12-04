/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multi-Index Jet Spaces, Prolongations, and Total Time Derivatives

This module develops finite multi-index jet coordinate spaces, continuous linear restriction,
slice, splitting, and index-shift equivalences, polynomial jet realization, jet prolongations of
smooth curves, the total time-derivative operator on multi-index jet spaces, and the top-order
partial-derivative shift identity.

## Main declarations

* `Dynamics.multiIndexWeight`: multi-index weight `#A = ∑ j, A j` and update identities.
* `Dynamics.JetIdx`, `Dynamics.JetSpace`: finite multi-index jet index structure and real coordinate
  space `y_{[A, B]}`, with canonical `Fintype` and `DecidableEq` instances and exact cardinalities.
* `Dynamics.jetRestrict`, `Dynamics.jetSliceCLM`, `Dynamics.jetSplitCLE`, `Dynamics.jetShiftCLE`,
  `Dynamics.jetShiftCLM`: continuous linear restriction, slice, splitting, and index-shift maps,
  together with their action on coordinate basis vectors `Pi.single`.
* `Dynamics.jetSlice`, `Dynamics.jetProlong`, `Dynamics.jetPolyCurve`, `Dynamics.jetTotalDeriv`:
  curve prolongations, Taylor polynomial jet realization, and total time derivative along prolonged
  curves, with trajectory chain rules, coordinate Jacobian sum decomposition, and top-order
  partial-derivative shift theorem.
-/

@[expose] public section

namespace Dynamics

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Multi-Index Weight -/

section MultiIndexWeight

/-- Total weight `#A = ∑ j, A j` of a multi-index `A : Fin m → ℕ`. -/
def multiIndexWeight {m : ℕ} (A : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, A j

lemma multiIndexWeight_def {m : ℕ} (A : Fin m → ℕ) :
    multiIndexWeight A = ∑ j : Fin m, A j := rfl

@[simp, grind =] theorem multiIndexWeight_zero (m : ℕ) :
    multiIndexWeight (0 : Fin m → ℕ) = 0 := by
  simp [multiIndexWeight_def]

@[simp, grind =] theorem multiIndexWeight_add {m : ℕ} (A B : Fin m → ℕ) :
    multiIndexWeight (A + B) = multiIndexWeight A + multiIndexWeight B := by
  simp [multiIndexWeight_def, Finset.sum_add_distrib]

/-- Pointwise subtraction of multi-indices subtracts weights when `B ≤ A`. -/
theorem multiIndexWeight_sub {m : ℕ} {A B : Fin m → ℕ} (h : B ≤ A) :
    multiIndexWeight (A - B) = multiIndexWeight A - multiIndexWeight B := by
  have hadd : A - B + B = A := by
    ext j
    exact Nat.sub_add_cancel (h j)
  have hw := congr_arg multiIndexWeight hadd
  rw [multiIndexWeight_add] at hw
  omega

@[simp] theorem multiIndexWeight_const (m c : ℕ) :
    multiIndexWeight (fun _ : Fin m ↦ c) = m * c := by
  simp [multiIndexWeight_def]

/-- Monotonicity of `multiIndexWeight` under componentwise order. -/
theorem multiIndexWeight_mono {m : ℕ} {A B : Fin m → ℕ} (h : A ≤ B) :
    multiIndexWeight A ≤ multiIndexWeight B :=
  Finset.sum_le_sum fun j _ ↦ h j

@[simp, grind =] theorem multiIndexWeight_eq_zero_iff {m : ℕ} {A : Fin m → ℕ} :
    multiIndexWeight A = 0 ↔ A = 0 := by
  rw [multiIndexWeight_def, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- Updating entry `j₀` of a multi-index `A` to `v` adjusts `multiIndexWeight` by adding `v` and
subtracting `A j₀`. -/
theorem multiIndexWeight_update {m : ℕ} (A : Fin m → ℕ) (j₀ : Fin m) (v : ℕ) :
    multiIndexWeight (Function.update A j₀ v) + A j₀ = multiIndexWeight A + v := by
  rw [multiIndexWeight_def, multiIndexWeight_def]
  have hmem : j₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j₀
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ A hmem]
  simp only [Function.update_self]
  have herase :
      ∑ x ∈ Finset.univ.erase j₀, Function.update A j₀ v x =
        ∑ x ∈ Finset.univ.erase j₀, A x :=
    Finset.sum_congr rfl fun x hx ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hx) v A
  rw [herase]
  omega

/-- Updating a single component of the constant multi-index `(2, …, 2)` on `Fin m` to `4` yields
total weight `2 * (m + 1)`. -/
@[simp] theorem multiIndexWeight_update_const_two_four {m : ℕ} (j₀ : Fin m) :
    multiIndexWeight (Function.update (fun _ : Fin m ↦ 2) j₀ 4) = 2 * (m + 1) := by
  have h := multiIndexWeight_update (fun _ : Fin m ↦ 2) j₀ 4
  rw [multiIndexWeight_const] at h
  omega

end MultiIndexWeight

/-! ### 2. Finite Multi-Index Jet Index and Coordinate Space -/

section JetSpace

/-- Finite index structure of multi-index jet coordinates `y_{[A, B]}`, consisting of a component
`comp : Fin m` and derivative order `order : ℕ` satisfying `A comp ≤ order` and
`(order : ℤ) ≤ B comp`. Allowing `B : Fin m → ℤ` seamlessly models possibly-empty intervals such as
`[0, κ - 1]` when some `κ j = 0` or `[0, R - 2]` when `R j < 2`. -/
@[ext]
structure JetIdx {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) where
  /-- Output channel component index `j ∈ {0, …, m - 1}`. -/
  comp : Fin m
  /-- Time-derivative order `α ∈ ℕ`. -/
  order : ℕ
  /-- Lower derivative-order bound `A comp ≤ order`. -/
  lower_le : A comp ≤ order
  /-- Upper integer derivative-order bound `(order : ℤ) ≤ B comp`. -/
  order_le : (order : ℤ) ≤ B comp

/-- Decidable equality on `JetIdx A B`. -/
instance instDecidableEqJetIdx {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) :
    DecidableEq (JetIdx A B) := fun p q ↦
  decidable_of_iff (p.comp = q.comp ∧ p.order = q.order)
    ⟨fun ⟨hc, ho⟩ ↦ JetIdx.ext hc ho, fun h ↦ ⟨congrArg JetIdx.comp h, congrArg JetIdx.order h⟩⟩

/-- Equivalence identifying `JetIdx A B` with the finite dependent sum of integer intervals
`Σ j : Fin m, Finset.Ico (A j) (max (B j + 1) 0).natAbs`. -/
def jetIdxEquivSigmaIco {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) :
    JetIdx A B ≃ Σ j : Fin m, Finset.Ico (A j) (max (B j + 1) 0).natAbs where
  toFun p := ⟨p.comp, ⟨p.order, Finset.mem_Ico.mpr ⟨p.lower_le, by have := p.order_le; omega⟩⟩⟩
  invFun q :=
    ⟨q.1, q.2.1, (Finset.mem_Ico.mp q.2.2).1, by have := (Finset.mem_Ico.mp q.2.2).2; omega⟩
  left_inv _ := by ext <;> rfl
  right_inv q := by rcases q with ⟨_, ⟨_, _⟩⟩; rfl

/-- Canonical `Fintype` instance on `JetIdx A B`. -/
instance instFintypeJetIdx {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) :
    Fintype (JetIdx A B) :=
  Fintype.ofEquiv _ (jetIdxEquivSigmaIco A B).symm

/-- Real finite-dimensional multi-index jet coordinate space `y_{[A, B]} = JetIdx A B → ℝ`. -/
abbrev JetSpace {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) : Type :=
  JetIdx A B → ℝ

/-- `JetIdx A B` is empty whenever `B j < (A j : ℤ)` for every component `j`. -/
theorem isEmpty_jetIdx_of_lt {m : ℕ} {A : Fin m → ℕ} {B : Fin m → ℤ}
    (h : ∀ j, B j < (A j : ℤ)) :
    IsEmpty (JetIdx A B) :=
  ⟨fun p ↦ by
    have hj := h p.comp
    have hl := p.lower_le
    have hu := p.order_le
    omega⟩

/-- When `B j < (A j : ℤ)` for every component `j`, `JetSpace A B` is a subsingleton. -/
theorem subsingleton_jetSpace_of_lt {m : ℕ} {A : Fin m → ℕ} {B : Fin m → ℤ}
    (h : ∀ j, B j < (A j : ℤ)) :
    Subsingleton (JetSpace A B) := by
  have hempty : IsEmpty (JetIdx A B) := isEmpty_jetIdx_of_lt h
  infer_instance

/-- The cardinality of `JetIdx 0 (κ - 1)` equals the multi-index weight `#κ`. -/
@[simp] theorem card_jetIdx_zero_sub_one {m : ℕ} (κ : Fin m → ℕ) :
    Fintype.card (JetIdx 0 (fun j ↦ (κ j : ℤ) - 1)) = multiIndexWeight κ := by
  rw [Fintype.card_congr (jetIdxEquivSigmaIco 0 (fun j ↦ (κ j : ℤ) - 1)), Fintype.card_sigma,
    multiIndexWeight_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_coe]
  have hmax : (max ((κ j : ℤ) - 1 + 1) 0).natAbs = κ j := by omega
  rw [hmax, Nat.card_Ico, Pi.zero_apply, Nat.sub_zero]

/-- The cardinality of `JetIdx 0 R` for `R : Fin m → ℕ` equals `#R + m`. -/
@[simp] theorem card_jetIdx_zero_nat {m : ℕ} (R : Fin m → ℕ) :
    Fintype.card (JetIdx 0 (fun j ↦ (R j : ℤ))) = multiIndexWeight R + m := by
  have h := card_jetIdx_zero_sub_one (fun j ↦ R j + 1)
  have heq : (fun j ↦ ((R j + 1 : ℕ) : ℤ) - 1) = (fun j ↦ (R j : ℤ)) := by
    ext j; push_cast; ring
  rw [heq] at h
  rw [h, multiIndexWeight_def, multiIndexWeight_def, Finset.sum_add_distrib]
  simp

/-- The cardinality of `JetIdx 0 (fun _ ↦ k)` on `Fin m` equals `m * (k + 1)`. -/
theorem card_jetIdx_zero_const (m k : ℕ) :
    Fintype.card (JetIdx (m := m) 0 (fun _ ↦ (k : ℤ))) = m * (k + 1) := by
  rw [card_jetIdx_zero_nat (fun _ : Fin m ↦ k), multiIndexWeight_const]
  ring

end JetSpace

/-! ### 3. Continuous Linear Restriction, Slice, Splitting, and Shift Equivalences -/

section LinearJetMaps

/-- Continuous linear restriction from `JetSpace A₁ B₁` to `JetSpace A₂ B₂` when `[A₂, B₂]` is
contained componentwise in `[A₁, B₁]`. -/
def jetRestrict {m : ℕ} {A₁ A₂ : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ}
    (hA : A₁ ≤ A₂) (hB : B₂ ≤ B₁) :
    JetSpace A₁ B₁ →L[ℝ] JetSpace A₂ B₂ where
  toLinearMap :=
    { toFun := fun Y p ↦
        Y ⟨p.comp, p.order, le_trans (hA p.comp) p.lower_le, le_trans p.order_le (hB p.comp)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_pi fun p ↦
    continuous_apply
      (⟨p.comp, p.order, le_trans (hA p.comp) p.lower_le, le_trans p.order_le (hB p.comp)⟩ :
        JetIdx A₁ B₁)

lemma jetRestrict_def {m : ℕ} {A₁ A₂ : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ}
    (hA : A₁ ≤ A₂) (hB : B₂ ≤ B₁) (Y : JetSpace A₁ B₁) :
    jetRestrict hA hB Y = fun p ↦
      Y ⟨p.comp, p.order, le_trans (hA p.comp) p.lower_le, le_trans p.order_le (hB p.comp)⟩ := rfl

@[simp, grind =] theorem jetRestrict_apply {m : ℕ} {A₁ A₂ : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ}
    (hA : A₁ ≤ A₂) (hB : B₂ ≤ B₁) (Y : JetSpace A₁ B₁) (p : JetIdx A₂ B₂) :
    jetRestrict hA hB Y p =
      Y ⟨p.comp, p.order, le_trans (hA p.comp) p.lower_le, le_trans p.order_le (hB p.comp)⟩ := rfl

@[simp] theorem jetRestrict_refl {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ) :
    jetRestrict (le_refl A) (le_refl B) = ContinuousLinearMap.id ℝ (JetSpace A B) := by
  ext Y p
  simp

theorem jetRestrict_comp {m : ℕ} {A₁ A₂ A₃ : Fin m → ℕ} {B₁ B₂ B₃ : Fin m → ℤ}
    (hA₁₂ : A₁ ≤ A₂) (hA₂₃ : A₂ ≤ A₃) (hB₂₃ : B₃ ≤ B₂) (hB₁₂ : B₂ ≤ B₁) :
    (jetRestrict hA₂₃ hB₂₃).comp (jetRestrict hA₁₂ hB₁₂) =
      jetRestrict (le_trans hA₁₂ hA₂₃) (le_trans hB₂₃ hB₁₂) := by
  ext Y p
  simp

/-- Restricting a coordinate basis vector `Pi.single ⟨j, α, ...⟩ 1` along `jetRestrict le_rfl hB`
preserves it when `(α : ℤ) ≤ B₂ j`. -/
theorem jetRestrict_single_of_le {m : ℕ} {B₁ B₂ : Fin m → ℤ} (hB : B₂ ≤ B₁)
    (j : Fin m) (α : ℕ) (hα₁ : (α : ℤ) ≤ B₁ j) (hα₂ : (α : ℤ) ≤ B₂ j) :
    jetRestrict (A₁ := 0) (A₂ := 0) le_rfl hB
        (Pi.single (⟨j, α, Nat.zero_le _, hα₁⟩ : JetIdx 0 B₁) (1 : ℝ)) =
      Pi.single (⟨j, α, Nat.zero_le _, hα₂⟩ : JetIdx 0 B₂) (1 : ℝ) := by
  ext q
  rw [jetRestrict_apply]
  let p₂ : JetIdx 0 B₂ := ⟨j, α, Nat.zero_le _, hα₂⟩
  by_cases hq : q = p₂
  · subst hq; simp [p₂]
  · have hne : (⟨q.comp, q.order, Nat.zero_le _, le_trans q.order_le (hB q.comp)⟩ :
        JetIdx 0 B₁) ≠ ⟨j, α, Nat.zero_le _, hα₁⟩ := fun h ↦
      hq (JetIdx.ext (congrArg (fun x : JetIdx 0 B₁ ↦ x.comp) h)
        (congrArg (fun x : JetIdx 0 B₁ ↦ x.order) h))
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hq]

/-- Restricting a coordinate basis vector `Pi.single ⟨j, α, ...⟩ 1` along `jetRestrict le_rfl hB`
annihilates it when `B₂ j < (α : ℤ)`. -/
theorem jetRestrict_single_of_gt {m : ℕ} {B₁ B₂ : Fin m → ℤ} (hB : B₂ ≤ B₁)
    (j : Fin m) (α : ℕ) (hα₁ : (α : ℤ) ≤ B₁ j) (hgt : B₂ j < (α : ℤ)) :
    jetRestrict (A₁ := 0) (A₂ := 0) le_rfl hB
        (Pi.single (⟨j, α, Nat.zero_le _, hα₁⟩ : JetIdx 0 B₁) (1 : ℝ)) = 0 := by
  ext q
  rw [jetRestrict_apply]
  have hne : (⟨q.comp, q.order, Nat.zero_le _, le_trans q.order_le (hB q.comp)⟩ :
      JetIdx 0 B₁) ≠ ⟨j, α, Nat.zero_le _, hα₁⟩ := by
    intro h
    have hj : q.comp = j := congrArg (fun x : JetIdx 0 B₁ ↦ x.comp) h
    have hα : q.order = α := congrArg (fun x : JetIdx 0 B₁ ↦ x.order) h
    have hb := q.order_le
    rw [hj, hα] at hb
    omega
  exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne (1 : ℝ)

/-- Continuous linear extraction of the multi-index slice `y_{[C]} : Fin m → ℝ` from
`JetSpace A₀ B₀` when `A₀ ≤ C` and `(C j : ℤ) ≤ B₀ j` for all `j`. -/
def jetSliceCLM {m : ℕ} {A₀ : Fin m → ℕ} {B₀ : Fin m → ℤ} (C : Fin m → ℕ)
    (hAC : A₀ ≤ C) (hCB : ∀ j, (C j : ℤ) ≤ B₀ j) :
    JetSpace A₀ B₀ →L[ℝ] (Fin m → ℝ) where
  toLinearMap :=
    { toFun := fun Y j ↦ Y ⟨j, C j, hAC j, hCB j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_pi fun j ↦ continuous_apply (⟨j, C j, hAC j, hCB j⟩ : JetIdx A₀ B₀)

lemma jetSliceCLM_def {m : ℕ} {A₀ : Fin m → ℕ} {B₀ : Fin m → ℤ} (C : Fin m → ℕ)
    (hAC : A₀ ≤ C) (hCB : ∀ j, (C j : ℤ) ≤ B₀ j) (Y : JetSpace A₀ B₀) :
    jetSliceCLM C hAC hCB Y = fun j ↦ Y ⟨j, C j, hAC j, hCB j⟩ := rfl

@[simp, grind =] theorem jetSliceCLM_apply {m : ℕ} {A₀ : Fin m → ℕ} {B₀ : Fin m → ℤ}
    (C : Fin m → ℕ) (hAC : A₀ ≤ C) (hCB : ∀ j, (C j : ℤ) ≤ B₀ j)
    (Y : JetSpace A₀ B₀) (j : Fin m) :
    jetSliceCLM C hAC hCB Y j = Y ⟨j, C j, hAC j, hCB j⟩ := rfl

lemma zero_le_multiIndex {m : ℕ} (κ : Fin m → ℕ) : (0 : Fin m → ℕ) ≤ κ :=
  fun j ↦ Nat.zero_le (κ j)

lemma lt_kappa_sub_one_bound {m : ℕ} {κ : Fin m → ℕ} {j : Fin m} {α : ℕ}
    (hlt : α < κ j) : (α : ℤ) ≤ (fun i ↦ (κ i : ℤ) - 1) j := by
  dsimp only
  omega

/-- Continuous linear equivalence splitting `JetSpace 0 B` at a cutoff multi-index `κ : Fin m → ℕ`
satisfying `∀ j, (κ j : ℤ) - 1 ≤ B j` into the lower jet `JetSpace 0 (κ - 1)` and the upper jet
`JetSpace κ B`. -/
def jetSplitCLE {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) :
    JetSpace 0 B ≃L[ℝ] (JetSpace 0 (fun j ↦ (κ j : ℤ) - 1) × JetSpace κ B) where
  toLinearEquiv :=
    { toFun := fun Y ↦
        (jetRestrict le_rfl hκB Y, jetRestrict (zero_le_multiIndex κ) le_rfl Y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun YZ p ↦
        if hlt : p.order < κ p.comp then
          YZ.1 ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩
        else
          YZ.2 ⟨p.comp, p.order, Nat.le_of_not_lt hlt, p.order_le⟩
      left_inv := fun Y ↦ by
        ext p
        dsimp only
        split_ifs with hlt <;> rfl
      right_inv := fun ⟨Y₁, Y₂⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext p
          have hlt : p.order < κ p.comp := by have := p.order_le; omega
          simp [hlt]
        · ext p
          have hnlt : ¬ p.order < κ p.comp := not_lt.mpr p.lower_le
          simp [hnlt] }
  continuous_toFun :=
    ((jetRestrict le_rfl hκB).continuous).prodMk
      ((jetRestrict (zero_le_multiIndex κ) le_rfl).continuous)
  continuous_invFun := by
    refine continuous_pi fun p ↦ ?_
    by_cases hlt : p.order < κ p.comp
    · have heq : (fun YZ : JetSpace 0 (fun j ↦ (κ j : ℤ) - 1) × JetSpace κ B ↦
          if h : p.order < κ p.comp then
            YZ.1 ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound h⟩
          else
            YZ.2 ⟨p.comp, p.order, Nat.le_of_not_lt h, p.order_le⟩) =
          fun YZ ↦ YZ.1 ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩ := by
        ext YZ; simp [hlt]
      rw [heq]
      exact (continuous_apply _).comp continuous_fst
    · have heq : (fun YZ : JetSpace 0 (fun j ↦ (κ j : ℤ) - 1) × JetSpace κ B ↦
          if h : p.order < κ p.comp then
            YZ.1 ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound h⟩
          else
            YZ.2 ⟨p.comp, p.order, Nat.le_of_not_lt h, p.order_le⟩) =
          fun YZ ↦ YZ.2 ⟨p.comp, p.order, Nat.le_of_not_lt hlt, p.order_le⟩ := by
        ext YZ; simp [hlt]
      rw [heq]
      exact (continuous_apply _).comp continuous_snd

@[simp, grind =] theorem jetSplitCLE_apply_fst {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) (Y : JetSpace 0 B) :
    (jetSplitCLE κ B hκB Y).1 = jetRestrict le_rfl hκB Y := rfl

@[simp, grind =] theorem jetSplitCLE_apply_snd {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) (Y : JetSpace 0 B) :
    (jetSplitCLE κ B hκB Y).2 = jetRestrict (zero_le_multiIndex κ) le_rfl Y := rfl

theorem jetSplitCLE_apply {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) (Y : JetSpace 0 B) :
    jetSplitCLE κ B hκB Y =
      (jetRestrict le_rfl hκB Y, jetRestrict (zero_le_multiIndex κ) le_rfl Y) := rfl

@[simp] theorem jetSplitCLE_symm_apply_of_lt {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j)
    (Y₁ : JetSpace 0 (fun j ↦ (κ j : ℤ) - 1)) (Y₂ : JetSpace κ B)
    (p : JetIdx 0 B) (hlt : p.order < κ p.comp) :
    (jetSplitCLE κ B hκB).symm (Y₁, Y₂) p =
      Y₁ ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩ := by
  change (if h : p.order < κ p.comp then
    Y₁ ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound h⟩
  else
    Y₂ ⟨p.comp, p.order, Nat.le_of_not_lt h, p.order_le⟩) = _
  simp [hlt]

@[simp] theorem jetSplitCLE_symm_apply_of_le {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j)
    (Y₁ : JetSpace 0 (fun j ↦ (κ j : ℤ) - 1)) (Y₂ : JetSpace κ B)
    (p : JetIdx 0 B) (hle : κ p.comp ≤ p.order) :
    (jetSplitCLE κ B hκB).symm (Y₁, Y₂) p = Y₂ ⟨p.comp, p.order, hle, p.order_le⟩ := by
  have hnlt : ¬ p.order < κ p.comp := not_lt.mpr hle
  change (if h : p.order < κ p.comp then
    Y₁ ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound h⟩
  else
    Y₂ ⟨p.comp, p.order, Nat.le_of_not_lt h, p.order_le⟩) = _
  simp [hnlt]

lemma add_kappa_bound {m : ℕ} {κ : Fin m → ℕ} {B : Fin m → ℤ}
    (q : JetIdx 0 (fun j ↦ B j - (κ j : ℤ))) :
    ((κ q.comp + q.order : ℕ) : ℤ) ≤ B q.comp := by
  have hq : (q.order : ℤ) ≤ B q.comp - (κ q.comp : ℤ) := q.order_le
  omega

lemma sub_kappa_bound {m : ℕ} {κ : Fin m → ℕ} {B : Fin m → ℤ}
    (p : JetIdx κ B) :
    ((p.order - κ p.comp : ℕ) : ℤ) ≤ (fun j ↦ B j - (κ j : ℤ)) p.comp := by
  have hp1 : κ p.comp ≤ p.order := p.lower_le
  have hp2 : (p.order : ℤ) ≤ B p.comp := p.order_le
  dsimp only
  omega

/-- Continuous linear index-shift equivalence identifying `JetSpace κ B` (`y_{[κ, B]}`) with
`JetSpace 0 (B - κ)` (`w_{[0, B - κ]}`) via `α ↦ α - κ j` and `γ ↦ κ j + γ`. -/
def jetShiftCLE {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ) :
    JetSpace κ B ≃L[ℝ] JetSpace 0 (fun j ↦ B j - (κ j : ℤ)) where
  toLinearEquiv :=
    { toFun := fun Y q ↦
        Y ⟨q.comp, κ q.comp + q.order, Nat.le_add_right _ _, add_kappa_bound q⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun W p ↦
        W ⟨p.comp, p.order - κ p.comp, Nat.zero_le _, sub_kappa_bound p⟩
      left_inv := fun Y ↦ by
        ext p
        dsimp only
        congr 1
        exact JetIdx.ext rfl (Nat.add_sub_of_le p.lower_le)
      right_inv := fun W ↦ by
        ext q
        dsimp only
        congr 1
        exact JetIdx.ext rfl (Nat.add_sub_cancel_left (κ q.comp) q.order) }
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

@[simp, grind =] theorem jetShiftCLE_apply {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (Y : JetSpace κ B) (q : JetIdx 0 (fun j ↦ B j - (κ j : ℤ))) :
    jetShiftCLE κ B Y q =
      Y ⟨q.comp, κ q.comp + q.order, Nat.le_add_right _ _, add_kappa_bound q⟩ := rfl

@[simp, grind =] theorem jetShiftCLE_symm_apply {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (W : JetSpace 0 (fun j ↦ B j - (κ j : ℤ))) (p : JetIdx κ B) :
    (jetShiftCLE κ B).symm W p =
      W ⟨p.comp, p.order - κ p.comp, Nat.zero_le _, sub_kappa_bound p⟩ := rfl

lemma succ_jet_bound {m : ℕ} {B : Fin m → ℤ} (p : JetIdx 0 B) :
    ((p.order + 1 : ℕ) : ℤ) ≤ (B + 1) p.comp := by
  have hp : (p.order : ℤ) ≤ B p.comp := p.order_le
  simp only [Pi.add_apply, Pi.one_apply]
  omega

/-- Upward derivative-order shift `JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B` sending `Y` to
`(j, α) ↦ Y(j, α + 1)`. -/
def jetShiftCLM {m : ℕ} (B : Fin m → ℤ) :
    JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B where
  toLinearMap :=
    { toFun := fun Y p ↦ Y ⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_pi fun _ ↦ continuous_apply _

lemma jetShiftCLM_def {m : ℕ} (B : Fin m → ℤ) (Y : JetSpace 0 (B + 1)) :
    jetShiftCLM B Y = fun p ↦
      Y ⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩ := rfl

@[simp, grind =] theorem jetShiftCLM_apply {m : ℕ} (B : Fin m → ℤ)
    (Y : JetSpace 0 (B + 1)) (p : JetIdx 0 B) :
    jetShiftCLM B Y p =
      Y ⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩ := rfl

/-- `jetShiftCLM B` maps the shifted coordinate basis vector `e_{(j, α + 1)}` to `e_{(j, α)}`. -/
theorem jetShiftCLM_single_succ {m : ℕ} {B : Fin m → ℤ} (p : JetIdx 0 B) :
    jetShiftCLM B (Pi.single (⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩ :
        JetIdx 0 (B + 1)) (1 : ℝ)) = Pi.single p (1 : ℝ) := by
  ext q
  rw [jetShiftCLM_apply]
  by_cases hqp : q = p
  · subst hqp; simp
  · have hne : (⟨q.comp, q.order + 1, Nat.zero_le _, succ_jet_bound q⟩ : JetIdx 0 (B + 1)) ≠
        ⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩ := fun heq ↦
      hqp (JetIdx.ext (congrArg (fun x : JetIdx 0 (B + 1) ↦ x.comp) heq)
        (Nat.add_right_cancel (congrArg (fun x : JetIdx 0 (B + 1) ↦ x.order) heq)))
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hqp]

end LinearJetMaps

/-! ### 4. Jet Prolongations of Curves, Polynomial Realization, and Total Time Derivative -/

section JetProlongation

/-- Multi-index derivative slice `y_{[A]}(t) = (y^1_{[a^1]}(t), …, y^m_{[a^m]}(t))` of a curve
`y : ℝ → Fin m → ℝ` at time `t`. -/
noncomputable def jetSlice {m : ℕ} (y : ℝ → Fin m → ℝ) (A : Fin m → ℕ) (t : ℝ) : Fin m → ℝ :=
  fun j ↦ iteratedDeriv (A j) (fun s ↦ y s j) t

lemma jetSlice_def {m : ℕ} (y : ℝ → Fin m → ℝ) (A : Fin m → ℕ) (t : ℝ) :
    jetSlice y A t = fun j ↦ iteratedDeriv (A j) (fun s ↦ y s j) t := rfl

@[simp, grind =] theorem jetSlice_apply {m : ℕ} (y : ℝ → Fin m → ℝ) (A : Fin m → ℕ)
    (t : ℝ) (j : Fin m) :
    jetSlice y A t j = iteratedDeriv (A j) (fun s ↦ y s j) t := rfl

@[simp] theorem jetSlice_zero {m : ℕ} (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetSlice y 0 t = y t := by
  ext j
  simp [jetSlice_apply]

/-- Multi-index jet prolongation `y_{[A, B]}(t) ∈ JetSpace A B` of a curve `y : ℝ → Fin m → ℝ` at
time `t`. -/
noncomputable def jetProlong {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ)
    (y : ℝ → Fin m → ℝ) (t : ℝ) : JetSpace A B :=
  fun p ↦ iteratedDeriv p.order (fun s ↦ y s p.comp) t

lemma jetProlong_def {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ)
    (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetProlong A B y t = fun p ↦ iteratedDeriv p.order (fun s ↦ y s p.comp) t := rfl

@[simp, grind =] theorem jetProlong_apply {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ)
    (y : ℝ → Fin m → ℝ) (t : ℝ) (p : JetIdx A B) :
    jetProlong A B y t p = iteratedDeriv p.order (fun s ↦ y s p.comp) t := rfl

@[simp] theorem jetRestrict_jetProlong {m : ℕ} {A₁ A₂ : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ}
    (hA : A₁ ≤ A₂) (hB : B₂ ≤ B₁) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetRestrict hA hB (jetProlong A₁ B₁ y t) = jetProlong A₂ B₂ y t := by
  ext p
  simp

@[simp] theorem jetSliceCLM_jetProlong {m : ℕ} {A₀ : Fin m → ℕ} {B₀ : Fin m → ℤ}
    (C : Fin m → ℕ) (hAC : A₀ ≤ C) (hCB : ∀ j, (C j : ℤ) ≤ B₀ j)
    (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetSliceCLM C hAC hCB (jetProlong A₀ B₀ y t) = jetSlice y C t := by
  ext j
  simp

@[simp] theorem jetSplitCLE_jetProlong {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetSplitCLE κ B hκB (jetProlong 0 B y t) =
      (jetProlong 0 (fun j ↦ (κ j : ℤ) - 1) y t, jetProlong κ B y t) := by
  refine Prod.ext ?_ ?_ <;> simp

/-- Addition law for `iteratedDeriv`: the `(a + b)`-th derivative equals the `b`-th derivative of
the `a`-th derivative. -/
theorem iteratedDeriv_add_apply (a b : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv (a + b) f t = iteratedDeriv b (iteratedDeriv a f) t := by
  rw [add_comm, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

@[simp] theorem jetShiftCLE_jetProlong {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetShiftCLE κ B (jetProlong κ B y t) =
      jetProlong 0 (fun j ↦ B j - (κ j : ℤ)) (jetSlice y κ) t := by
  ext q
  simp only [jetShiftCLE_apply, jetProlong_apply, jetSlice_apply]
  exact iteratedDeriv_add_apply (κ q.comp) q.order (fun s ↦ y s q.comp) t

/-- Applying `jetShiftCLE` to the upper half of `jetSplitCLE` along `jetProlong 0 B y t` recovers
the prolongation of the new input curve `w = jetSlice y κ`. -/
theorem jetShiftCLE_snd_jetSplitCLE_jetProlong {m : ℕ} (κ : Fin m → ℕ) (B : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B j) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetShiftCLE κ B ((jetSplitCLE κ B hκB (jetProlong 0 B y t)).2) =
      jetProlong 0 (fun j ↦ B j - (κ j : ℤ)) (jetSlice y κ) t := by
  rw [jetSplitCLE_apply_snd, jetRestrict_jetProlong, jetShiftCLE_jetProlong]

@[simp] theorem jetShiftCLM_jetProlong {m : ℕ} (B : Fin m → ℤ) (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetShiftCLM B (jetProlong 0 (B + 1) y t) =
      fun p ↦ iteratedDeriv (p.order + 1) (fun s ↦ y s p.comp) t := by
  ext p
  simp

/-- Taylor polynomial curve `t ↦ (∑_{α=0}^{R j} (Y(j, α) / α!) t^α)_j` realizing a finite jet
`Y : JetSpace 0 (fun j ↦ (R j : ℤ))` at `t = 0`. -/
noncomputable def jetPolyCurve {m : ℕ} (R : Fin m → ℕ)
    (Y : JetSpace 0 (fun j ↦ (R j : ℤ))) (t : ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ α : Fin (R j + 1),
    (Y ⟨j, α.1, Nat.zero_le _, by omega⟩ / (α.1.factorial : ℝ)) * t ^ α.1

lemma jetPolyCurve_def {m : ℕ} (R : Fin m → ℕ) (Y : JetSpace 0 (fun j ↦ (R j : ℤ))) (t : ℝ) :
    jetPolyCurve R Y t = fun j ↦ ∑ α : Fin (R j + 1),
      (Y ⟨j, α.1, Nat.zero_le _, by omega⟩ / (α.1.factorial : ℝ)) * t ^ α.1 := rfl

@[simp, grind =] theorem jetPolyCurve_apply {m : ℕ} (R : Fin m → ℕ)
    (Y : JetSpace 0 (fun j ↦ (R j : ℤ))) (t : ℝ) (j : Fin m) :
    jetPolyCurve R Y t j = ∑ α : Fin (R j + 1),
      (Y ⟨j, α.1, Nat.zero_le _, by omega⟩ / (α.1.factorial : ℝ)) * t ^ α.1 := rfl

/-- Smoothness (`C^∞`) of the Taylor polynomial curve `jetPolyCurve R Y`. -/
theorem contDiff_jetPolyCurve {m : ℕ} (R : Fin m → ℕ)
    (Y : JetSpace 0 (fun j ↦ (R j : ℤ))) :
    ContDiff ℝ ∞ (jetPolyCurve R Y) := by
  rw [contDiff_pi]
  intro j
  exact ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_id.pow α.1)

private lemma iteratedDeriv_const_mul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ c * f s) t = c * iteratedDeriv k f t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s ↦ c * f s) =
        fun s ↦ c * iteratedDeriv k f s from funext ih,
      deriv_const_mul_field, iteratedDeriv_succ]

private lemma iteratedDeriv_sum_smooth {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (t : ℝ) :
    iteratedDeriv k (fun x ↦ ∑ i ∈ s, f i x) t = ∑ i ∈ s, iteratedDeriv k (f i) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv k (fun x ↦ ∑ i ∈ s, f i x) =
        fun x ↦ ∑ i ∈ s, iteratedDeriv k (f i) x from funext ih,
      deriv_fun_sum fun i hi ↦ ((hf i hi).of_le (by simp)).differentiable_iteratedDeriv' k t]
    exact Finset.sum_congr rfl fun i _ ↦ (congrFun (iteratedDeriv_succ (f := f i) (n := k)) t).symm

private lemma iteratedDeriv_pow_zero (k a : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ a) 0 = if k = a then (a.factorial : ℝ) else 0 := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ b => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases a with
    | zero =>
      have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
      simp [hd]
    | succ b =>
      have hd : deriv (fun t : ℝ ↦ t ^ (b + 1)) = fun t ↦ ((b + 1 : ℕ) : ℝ) * t ^ b :=
        funext fun t ↦ by simp
      rw [hd, iteratedDeriv_const_mul k ((b + 1 : ℕ) : ℝ) (fun t : ℝ ↦ t ^ b) 0, ih b]
      by_cases hkb : k = b
      · subst hkb; simp [Nat.factorial_succ]
      · simp [hkb]

/-- **Polynomial Jet Realization**: at `t = 0`, the `[0, R]`-jet prolongation of `jetPolyCurve R Y`
recovers the prescribed finite jet `Y`. -/
@[simp] theorem jetProlong_jetPolyCurve_zero {m : ℕ} (R : Fin m → ℕ)
    (Y : JetSpace 0 (fun j ↦ (R j : ℤ))) :
    jetProlong 0 (fun j ↦ (R j : ℤ)) (jetPolyCurve R Y) 0 = Y := by
  ext p
  rw [jetProlong_apply]
  have hfn : (fun s ↦ jetPolyCurve R Y s p.comp) = fun s ↦ ∑ α : Fin (R p.comp + 1),
      (Y ⟨p.comp, α.1, Nat.zero_le _, by omega⟩ / (α.1.factorial : ℝ)) * s ^ α.1 :=
    funext fun s ↦ jetPolyCurve_apply R Y s p.comp
  rw [hfn, iteratedDeriv_sum_smooth Finset.univ p.order _
    (fun α _ ↦ contDiff_const.mul (contDiff_id.pow α.1))]
  have hord : p.order < R p.comp + 1 := by have := p.order_le; omega
  let α₀ : Fin (R p.comp + 1) := ⟨p.order, hord⟩
  rw [Finset.sum_eq_single α₀]
  · rw [iteratedDeriv_const_mul p.order _ (fun s : ℝ ↦ s ^ α₀.1) 0, iteratedDeriv_pow_zero]
    simp only [α₀, ↓reduceIte]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.order))]
  · intro α _ hne
    have hne' : p.order ≠ α.1 := fun h ↦ hne (Fin.ext h.symm)
    rw [iteratedDeriv_const_mul p.order _ (fun s : ℝ ↦ s ^ α.1) 0, iteratedDeriv_pow_zero]
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Canonical inequality `B ≤ B + 1` on `Fin m → ℤ` used in jet restrictions from `[0, B + 1]` to
`[0, B]`. -/
lemma le_add_one_jetBound {m : ℕ} (B : Fin m → ℤ) : B ≤ B + 1 := fun j ↦ by
  simp only [Pi.add_apply, Pi.one_apply]
  omega

/-- Total time-derivative operator `D_t F : JetSpace 0 (B + 1) → (ι → ℝ)` of a jet-space map
`F : JetSpace 0 B → (ι → ℝ)`, defined componentwise by evaluating `fderiv ℝ (fun Z ↦ F Z i)` at the
restricted jet `Y|_{[0, B]}` in the direction `jetShiftCLM B Y`. -/
noncomputable def jetTotalDeriv {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + 1)) : ι → ℝ :=
  fun i ↦ fderiv ℝ (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y) (jetShiftCLM B Y)

lemma jetTotalDeriv_def {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + 1)) :
    jetTotalDeriv F Y = fun i ↦
      fderiv ℝ (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y)
        (jetShiftCLM B Y) := rfl

@[simp, grind =] theorem jetTotalDeriv_apply {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + 1)) (i : ι) :
    jetTotalDeriv F Y i =
      fderiv ℝ (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y)
        (jetShiftCLM B Y) := rfl

/-- Identification of `jetTotalDeriv F Y` with the vector-valued Fréchet derivative `fderiv ℝ F` on
`(ι → ℝ)` when `ι` is finite and `F` is differentiable at `Y|_{[0, B]}`. -/
theorem jetTotalDeriv_eq_fderiv {m : ℕ} {ι : Type*} [Finite ι] {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)}
    (hF : DifferentiableAt ℝ F (jetRestrict le_rfl (le_add_one_jetBound B) Y)) :
    jetTotalDeriv F Y =
      fderiv ℝ F (jetRestrict le_rfl (le_add_one_jetBound B) Y) (jetShiftCLM B Y) := by
  cases nonempty_fintype ι
  ext i
  have hpi : ∀ k : ι, DifferentiableAt ℝ (fun Z ↦ F Z k)
      (jetRestrict le_rfl (le_add_one_jetBound B) Y) :=
    fun k ↦ (differentiableAt_pi.mp hF) k
  rw [jetTotalDeriv_apply, fderiv_pi hpi, ContinuousLinearMap.pi_apply]

/-- Coordinate sum formula for the total time derivative:
`(D_t F)(Y)_i = ∑_{(j, β) ∈ JetIdx 0 B} (∂F_i / ∂y^j_{[β]})(Y|_{[0, B]}) · Y(j, β + 1)`.
Holds unconditionally for every `i : ι` by linearity of `fderiv ℝ (fun Z ↦ F Z i)`. -/
theorem jetTotalDeriv_eq_sum_coordJacobian {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + 1)) (i : ι) :
    jetTotalDeriv F Y i =
      ∑ p : JetIdx 0 B,
        AdjointSensitivity.coordJacobian F (jetRestrict le_rfl (le_add_one_jetBound B) Y) i p *
          Y ⟨p.comp, p.order + 1, Nat.zero_le _, succ_jet_bound p⟩ := by
  rw [jetTotalDeriv_apply, AdjointSensitivity.fderiv_eq_dotProduct_coordGrad, dotProduct]
  rfl

/-- Smoothness preservation of `jetTotalDeriv`: if `F` is `C^∞` on an open set `Ω ⊆ JetSpace 0 B`
and `ι` is finite, then `jetTotalDeriv F` is `C^∞` on
`(jetRestrict le_rfl (le_add_one_jetBound B)) ⁻¹' Ω`. -/
theorem contDiffOn_jetTotalDeriv {m : ℕ} {ι : Type*} [Fintype ι] {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Ω : Set (JetSpace 0 B)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (jetTotalDeriv F)
      (jetRestrict le_rfl (le_add_one_jetBound B) ⁻¹' Ω) := by
  rw [contDiffOn_pi]
  intro i
  let R : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetRestrict le_rfl (le_add_one_jetBound B)
  let S : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetShiftCLM B
  have hFi : ContDiffOn ℝ ∞ (fun Z ↦ F Z i) Ω := (contDiffOn_pi.mp hF) i
  have hFi' : ContDiffOn ℝ ∞ (fderiv ℝ (fun Z ↦ F Z i)) Ω := hFi.fderiv_of_isOpen hΩ (by simp)
  exact (hFi'.comp R.contDiff.contDiffOn fun _ hY ↦ hY).clm_apply S.contDiff.contDiffOn

/-- If `F` is `C^{n + 1}` at `Y|_{[0, B]}` (`[Fintype ι]`), then `jetTotalDeriv F` is `C^n` at
`Y`. -/
theorem contDiffAt_jetTotalDeriv {m : ℕ} {ι : Type*} [Fintype ι] {B : Fin m → ℤ} {n : ℕ∞ω}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)}
    (hF : ContDiffAt ℝ (n + 1) F (jetRestrict le_rfl (le_add_one_jetBound B) Y)) :
    ContDiffAt ℝ n (jetTotalDeriv F) Y := by
  rw [contDiffAt_pi]
  intro i
  let R : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetRestrict le_rfl (le_add_one_jetBound B)
  let S : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetShiftCLM B
  have hFi : ContDiffAt ℝ (n + 1) (fun Z ↦ F Z i) (R Y) := (contDiffAt_pi.mp hF) i
  exact ((hFi.fderiv_right le_rfl).comp Y R.contDiff.contDiffAt).clm_apply S.contDiff.contDiffAt

/-- Time derivative of a smooth curve prolongation: `d/dt (jetProlong 0 B y t) = jetShiftCLM B
(jetProlong 0 (B + 1) y t)`. -/
theorem hasDerivAt_jetProlong {m : ℕ} (B : Fin m → ℤ) {y : ℝ → Fin m → ℝ}
    (hy : ContDiff ℝ ∞ y) (t : ℝ) :
    HasDerivAt (jetProlong 0 B y) (jetShiftCLM B (jetProlong 0 (B + 1) y t)) t := by
  rw [hasDerivAt_pi]
  intro p
  have hyj : ContDiff ℝ ∞ (fun s ↦ y s p.comp) := (contDiff_pi.mp hy) p.comp
  have hdiff : DifferentiableAt ℝ (iteratedDeriv p.order (fun s ↦ y s p.comp)) t :=
    ((hyj.of_le (by simp)).differentiable_iteratedDeriv' p.order) t
  simpa [jetProlong_apply, jetShiftCLM_apply, ← iteratedDeriv_succ] using hdiff.hasDerivAt

/-- **Jet Trajectory Chain Rule**: along any smooth curve `y : ℝ → Fin m → ℝ`, if `F` is
differentiable at `jetProlong 0 B y t` (`[Finite ι]`), then `s ↦ F (jetProlong 0 B y s)` has time
derivative `jetTotalDeriv F (jetProlong 0 (B + 1) y t)` at `t`. -/
theorem hasDerivAt_comp_jetProlong {m : ℕ} {ι : Type*} [Finite ι] {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {y : ℝ → Fin m → ℝ} {t : ℝ}
    (hy : ContDiff ℝ ∞ y) (hF : DifferentiableAt ℝ F (jetProlong 0 B y t)) :
    HasDerivAt (fun s ↦ F (jetProlong 0 B y s))
      (jetTotalDeriv F (jetProlong 0 (B + 1) y t)) t := by
  cases nonempty_fintype ι
  rw [hasDerivAt_pi]
  intro i
  have hFi : DifferentiableAt ℝ (fun Z ↦ F Z i) (jetProlong 0 B y t) :=
    (differentiableAt_pi.mp hF) i
  have hFi' : HasFDerivAt (fun Z ↦ F Z i)
      (fderiv ℝ (fun Z ↦ F Z i)
        (jetRestrict le_rfl (le_add_one_jetBound B) (jetProlong 0 (B + 1) y t)))
      (jetProlong 0 B y t) := by
    rw [jetRestrict_jetProlong]
    exact hFi.hasFDerivAt
  exact hFi'.comp_hasDerivAt t (hasDerivAt_jetProlong B hy t)

/-- Functional form of the jet trajectory chain rule via `deriv`. -/
theorem deriv_comp_jetProlong {m : ℕ} {ι : Type*} [Finite ι] {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {y : ℝ → Fin m → ℝ} {t : ℝ}
    (hy : ContDiff ℝ ∞ y) (hF : DifferentiableAt ℝ F (jetProlong 0 B y t)) :
    deriv (fun s ↦ F (jetProlong 0 B y s)) t =
      jetTotalDeriv F (jetProlong 0 (B + 1) y t) := by
  cases nonempty_fintype ι
  exact (hasDerivAt_comp_jetProlong hy hF).deriv

end JetProlongation

/-! ### 5. Top-Order Partial-Derivative Shift Theorem -/

section TopPartialShift

/-- Exact partial derivative of `jetTotalDeriv F` at `Y` with respect to a jet coordinate
`q : JetIdx 0 (B + 1)` when the `i`-th component of `F` is `C^2` at `Y|_{[0, B]}`:
the `q`-th partial of `(D_t F)_i` equals the second Fréchet derivative of `F_i` paired with the
restricted basis vector `(e_q)|_{[0, B]}` and `jetShiftCLM B Y`, plus the first Fréchet derivative
of `F_i` evaluated on `jetShiftCLM B (e_q)`. -/
theorem coordJacobian_jetTotalDeriv_apply {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)} {i : ι}
    (hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    (q : JetIdx 0 (B + 1)) :
    AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i q =
      fderiv ℝ (fderiv ℝ (fun Z ↦ F Z i))
          (jetRestrict le_rfl (le_add_one_jetBound B) Y)
          (jetRestrict le_rfl (le_add_one_jetBound B) (Pi.single q 1))
          (jetShiftCLM B Y) +
        fderiv ℝ (fun Z ↦ F Z i)
          (jetRestrict le_rfl (le_add_one_jetBound B) Y)
          (jetShiftCLM B (Pi.single q 1)) := by
  let R : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetRestrict le_rfl (le_add_one_jetBound B)
  let S : JetSpace 0 (B + 1) →L[ℝ] JetSpace 0 B := jetShiftCLM B
  have hFi'_diff : DifferentiableAt ℝ (fderiv ℝ (fun Z ↦ F Z i)) (R Y) :=
    (hFi.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun Y' ↦ fderiv ℝ (fun Z ↦ F Z i) (R Y'))
      ((fderiv ℝ (fderiv ℝ (fun Z ↦ F Z i)) (R Y)).comp R) Y :=
    hFi'_diff.hasFDerivAt.comp Y R.hasFDerivAt
  have hprod : HasFDerivAt (fun Y' ↦ jetTotalDeriv F Y' i)
      ((fderiv ℝ (fun Z ↦ F Z i) (R Y)).comp S +
        ((fderiv ℝ (fderiv ℝ (fun Z ↦ F Z i)) (R Y)).comp R).flip (S Y)) Y :=
    hc.clm_apply S.hasFDerivAt
  rw [AdjointSensitivity.coordJacobian_apply, hprod.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- **Partial-Derivative Shift Theorem under Higher-Order Vanishing**:
Let `F : JetSpace 0 B → (ι → ℝ)` have `i`-th component `C^2` at `Y₀ = jetRestrict _ _ Y`. If for a
given component `j : Fin m` and order `α : ℕ` with `(α : ℤ) ≤ B j`, all strictly higher partial
derivatives `∂F_i / ∂y^j_{[β]}` (`α < β`, `(β : ℤ) ≤ B j`) vanish on a neighborhood of `Y₀`, then
the `(α + 1)`-st partial derivative of `jetTotalDeriv F` equals the `α`-th partial derivative of
`F`:
`∂(D_t F)_i / ∂y^j_{[α + 1]}(Y) = ∂F_i / ∂y^j_{[α]}(Y₀)`. -/
theorem coordJacobian_jetTotalDeriv_succ_of_vanish_above
    {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)} {i : ι}
    (hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    (j : Fin m) (α : ℕ) (hα : (α : ℤ) ≤ B j)
    (hvanish : ∀ (β : ℕ) (hβ : (β : ℤ) ≤ B j), α < β →
      ∀ᶠ Z in 𝓝 (jetRestrict le_rfl (le_add_one_jetBound B) Y),
        AdjointSensitivity.coordJacobian F Z i ⟨j, β, Nat.zero_le _, hβ⟩ = 0) :
    AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i
        ⟨j, α + 1, Nat.zero_le _, succ_jet_bound ⟨j, α, Nat.zero_le _, hα⟩⟩ =
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (le_add_one_jetBound B) Y) i ⟨j, α, Nat.zero_le _, hα⟩ := by
  let Y₀ : JetSpace 0 B := jetRestrict le_rfl (le_add_one_jetBound B) Y
  let pα : JetIdx 0 B := ⟨j, α, Nat.zero_le _, hα⟩
  let qα1 : JetIdx 0 (B + 1) := ⟨j, α + 1, Nat.zero_le _, succ_jet_bound pα⟩
  rw [coordJacobian_jetTotalDeriv_apply hFi qα1, jetShiftCLM_single_succ pα,
    ← AdjointSensitivity.coordJacobian_apply]
  suffices hzero :
      fderiv ℝ (fderiv ℝ (fun Z ↦ F Z i)) Y₀
        (jetRestrict le_rfl (le_add_one_jetBound B) (Pi.single qα1 1))
        (jetShiftCLM B Y) = 0 by
    rw [hzero, zero_add]
  by_cases hle : ((α + 1 : ℕ) : ℤ) ≤ B j
  · rw [jetRestrict_single_of_le (le_add_one_jetBound B) j (α + 1) (succ_jet_bound pα) hle]
    let pα1 : JetIdx 0 B := ⟨j, α + 1, Nat.zero_le _, hle⟩
    have hsymm : IsSymmSndFDerivAt ℝ (fun Z ↦ F Z i) Y₀ :=
      hFi.isSymmSndFDerivAt (by simp)
    rw [hsymm.eq (Pi.single pα1 1) (jetShiftCLM B Y)]
    have hev : (fun Z ↦ fderiv ℝ (fun Z' ↦ F Z' i) Z (Pi.single pα1 1)) =ᶠ[𝓝 Y₀] 0 :=
      hvanish (α + 1) hle (Nat.lt_succ_self α)
    have hFi'_diff : DifferentiableAt ℝ (fderiv ℝ (fun Z ↦ F Z i)) Y₀ :=
      (hFi.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    let evCLM : (JetSpace 0 B →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single pα1 (1 : ℝ))
    have heval : HasFDerivAt (fun Z ↦ evCLM (fderiv ℝ (fun Z' ↦ F Z' i) Z))
        (evCLM.comp (fderiv ℝ (fderiv ℝ (fun Z' ↦ F Z' i)) Y₀)) Y₀ :=
      evCLM.hasFDerivAt.comp Y₀ hFi'_diff.hasFDerivAt
    have hf0 : fderiv ℝ (fun Z ↦ evCLM (fderiv ℝ (fun Z' ↦ F Z' i) Z)) Y₀ = 0 := by
      change fderiv ℝ (fun Z ↦ fderiv ℝ (fun Z' ↦ F Z' i) Z (Pi.single pα1 1)) Y₀ = 0
      rw [hev.fderiv_eq]; simp
    have happ := DFunLike.congr_fun (heval.fderiv.symm.trans hf0) (jetShiftCLM B Y)
    simpa [evCLM] using happ
  · rw [jetRestrict_single_of_gt (le_add_one_jetBound B) j (α + 1) (succ_jet_bound pα)
      (not_le.mp hle)]
    simp

/-- **Top-Order Partial-Derivative Shift Theorem**:
When `(α : ℤ) = B j` is the top derivative order of component `j` in `JetSpace 0 B` and `Z ↦ F Z i`
is `C^2` at `Y|_{[0, B]}`, the `(α + 1)`-st partial derivative of `jetTotalDeriv F` coincides with
the `α`-th partial derivative of `F`:
`∂(D_t F)_i / ∂y^j_{[α + 1]}(Y) = ∂F_i / ∂y^j_{[α]}(Y|_{[0, B]})`. -/
theorem coordJacobian_jetTotalDeriv_top
    {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)} {i : ι}
    (hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    (j : Fin m) (α : ℕ) (hα : (α : ℤ) = B j) :
    AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i
        ⟨j, α + 1, Nat.zero_le _, succ_jet_bound ⟨j, α, Nat.zero_le _, hα.le⟩⟩ =
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (le_add_one_jetBound B) Y) i ⟨j, α, Nat.zero_le _, hα.le⟩ := by
  refine coordJacobian_jetTotalDeriv_succ_of_vanish_above hFi j α hα.le ?_
  intro β hβ hlt
  omega

/-- Descent corollary under higher-order vanishing: if all partial derivatives of `F_i` of order
`β > α` in component `j` vanish near `Y|_{[0, B]}` and `∂(D_t F)_i / ∂y^j_{[α + 1]}(Y) = 0`, then
`∂F_i / ∂y^j_{[α]}(Y|_{[0, B]}) = 0`. -/
theorem coordJacobian_eq_zero_of_jetTotalDeriv_succ_eq_zero
    {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)} {i : ι}
    (hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    {j : Fin m} {α : ℕ} (hα : (α : ℤ) ≤ B j)
    (hvanish : ∀ (β : ℕ) (hβ : (β : ℤ) ≤ B j), α < β →
      ∀ᶠ Z in 𝓝 (jetRestrict le_rfl (le_add_one_jetBound B) Y),
        AdjointSensitivity.coordJacobian F Z i ⟨j, β, Nat.zero_le _, hβ⟩ = 0)
    (hD : AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i
        ⟨j, α + 1, Nat.zero_le _, succ_jet_bound ⟨j, α, Nat.zero_le _, hα⟩⟩ = 0) :
    AdjointSensitivity.coordJacobian F
      (jetRestrict le_rfl (le_add_one_jetBound B) Y) i ⟨j, α, Nat.zero_le _, hα⟩ = 0 := by
  rw [← coordJacobian_jetTotalDeriv_succ_of_vanish_above hFi j α hα hvanish]
  exact hD

/-- Top-order descent corollary: when `(α : ℤ) = B j`, vanishing of
`∂(D_t F)_i / ∂y^j_{[α + 1]}(Y)` implies `∂F_i / ∂y^j_{[α]}(Y|_{[0, B]}) = 0`. -/
theorem coordJacobian_eq_zero_of_jetTotalDeriv_top_eq_zero
    {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + 1)} {i : ι}
    (hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    {j : Fin m} {α : ℕ} (hα : (α : ℤ) = B j)
    (hD : AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i
        ⟨j, α + 1, Nat.zero_le _, succ_jet_bound ⟨j, α, Nat.zero_le _, hα.le⟩⟩ = 0) :
    AdjointSensitivity.coordJacobian F
      (jetRestrict le_rfl (le_add_one_jetBound B) Y) i ⟨j, α, Nat.zero_le _, hα.le⟩ = 0 := by
  rw [← coordJacobian_jetTotalDeriv_top hFi j α hα]
  exact hD

/-- Open-domain specialization of `coordJacobian_jetTotalDeriv_succ_of_vanish_above` for a smooth
map `ContDiffOn ℝ ∞ F Ω` on an open set `Ω ⊆ JetSpace 0 B` (`[Fintype ι]`). -/
theorem coordJacobian_jetTotalDeriv_succ_of_contDiffOn
    {m : ℕ} {ι : Type*} [Fintype ι] {B : Fin m → ℤ}
    {F : JetSpace 0 B → (ι → ℝ)} {Ω : Set (JetSpace 0 B)} {Y : JetSpace 0 (B + 1)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hY : jetRestrict le_rfl (le_add_one_jetBound B) Y ∈ Ω)
    (i : ι) (j : Fin m) (α : ℕ) (hα : (α : ℤ) ≤ B j)
    (hvanish : ∀ (β : ℕ) (hβ : (β : ℤ) ≤ B j), α < β →
      ∀ Z ∈ Ω, AdjointSensitivity.coordJacobian F Z i ⟨j, β, Nat.zero_le _, hβ⟩ = 0) :
    AdjointSensitivity.coordJacobian (jetTotalDeriv F) Y i
        ⟨j, α + 1, Nat.zero_le _, succ_jet_bound ⟨j, α, Nat.zero_le _, hα⟩⟩ =
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (le_add_one_jetBound B) Y) i ⟨j, α, Nat.zero_le _, hα⟩ := by
  have hFi : ContDiffAt ℝ 2 (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_one_jetBound B) Y) :=
    (((contDiffOn_pi.mp hF) i).contDiffAt (hΩ.mem_nhds hY)).of_le (by simp)
  refine coordJacobian_jetTotalDeriv_succ_of_vanish_above hFi j α hα ?_
  intro β hβ hlt
  exact Filter.Eventually.mono (hΩ.mem_nhds hY) (hvanish β hβ hlt)

end TopPartialShift

/-! ### 6. Concrete Polynomial Jet Benchmark on `m = 2` -/

section BenchmarkFin2

/-- Concrete nonlinear polynomial jet map `F : JetSpace (m := 2) 0 1 → (Fin 1 → ℝ)` given by
`F(Y)_0 = Y(0, 0) * Y(0, 1) + (Y(1, 1))^2`, modeling coupled zeroth- and first-order time
derivatives across two flat-output channels. -/
def polyJetMapFin2 (Y : JetSpace (m := 2) 0 (fun _ ↦ (1 : ℤ))) : Fin 1 → ℝ :=
  fun _ ↦
    Y ⟨0, 0, Nat.zero_le _, by decide⟩ * Y ⟨0, 1, Nat.zero_le _, le_rfl⟩ +
      Y ⟨1, 1, Nat.zero_le _, le_rfl⟩ * Y ⟨1, 1, Nat.zero_le _, le_rfl⟩

private lemma contDiff_polyJetMapFin2 :
    ContDiff ℝ ∞ (fun Z : JetSpace (m := 2) 0 (fun _ ↦ (1 : ℤ)) ↦ polyJetMapFin2 Z 0) := by
  let B : Fin 2 → ℤ := fun _ ↦ 1
  let pr (p : JetIdx 0 B) : JetSpace 0 B →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p
  have h00 := (pr ⟨0, 0, Nat.zero_le _, by decide⟩).contDiff (𝕜 := ℝ) (n := ∞)
  have h01 := (pr ⟨0, 1, Nat.zero_le _, le_rfl⟩).contDiff (𝕜 := ℝ) (n := ∞)
  have h11 := (pr ⟨1, 1, Nat.zero_le _, le_rfl⟩).contDiff (𝕜 := ℝ) (n := ∞)
  exact (h00.mul h01).add (h11.mul h11)

/-- Non-vacuity and concrete evaluation benchmark on `m = 2`: for `polyJetMapFin2`, both top-order
partial derivatives `∂(D_t F)_0 / ∂y^0_{[2]}` and `∂(D_t F)_0 / ∂y^1_{[2]}` match the first-order
partials `Y(0, 0)` and `2 * Y(1, 1)`. -/
theorem coordJacobian_jetTotalDeriv_polyJetMapFin2
    (Y : JetSpace (m := 2) 0 ((fun _ : Fin 2 ↦ (1 : ℤ)) + 1)) :
    AdjointSensitivity.coordJacobian (jetTotalDeriv polyJetMapFin2) Y 0
        ⟨0, 2, Nat.zero_le _, succ_jet_bound ⟨0, 1, Nat.zero_le _, le_rfl⟩⟩ =
      Y ⟨0, 0, Nat.zero_le _, by simp⟩ ∧
    AdjointSensitivity.coordJacobian (jetTotalDeriv polyJetMapFin2) Y 0
        ⟨1, 2, Nat.zero_le _, succ_jet_bound ⟨1, 1, Nat.zero_le _, le_rfl⟩⟩ =
      2 * Y ⟨1, 1, Nat.zero_le _, by simp⟩ := by
  let B : Fin 2 → ℤ := fun _ ↦ 1
  let Y₀ : JetSpace 0 B := jetRestrict le_rfl (le_add_one_jetBound B) Y
  have hFi2 : ContDiffAt ℝ 2 (fun Z ↦ polyJetMapFin2 Z 0) Y₀ :=
    contDiff_polyJetMapFin2.contDiffAt.of_le (by simp)
  have htop0 := coordJacobian_jetTotalDeriv_top (B := B) hFi2 0 1 rfl
  have htop1 := coordJacobian_jetTotalDeriv_top (B := B) hFi2 1 1 rfl
  let p00 : JetIdx 0 B := ⟨0, 0, Nat.zero_le _, by decide⟩
  let p01 : JetIdx 0 B := ⟨0, 1, Nat.zero_le _, le_rfl⟩
  let p11 : JetIdx 0 B := ⟨1, 1, Nat.zero_le _, le_rfl⟩
  let pr00 : JetSpace 0 B →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p00
  let pr01 : JetSpace 0 B →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p01
  let pr11 : JetSpace 0 B →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p11
  have hd00 : HasFDerivAt (fun Z : JetSpace 0 B ↦ Z p00) pr00 Y₀ := pr00.hasFDerivAt
  have hd01 : HasFDerivAt (fun Z : JetSpace 0 B ↦ Z p01) pr01 Y₀ := pr01.hasFDerivAt
  have hd11 : HasFDerivAt (fun Z : JetSpace 0 B ↦ Z p11) pr11 Y₀ := pr11.hasFDerivAt
  have hmul1 : HasFDerivAt (fun Z : JetSpace 0 B ↦ Z p00 * Z p01)
      (Y₀ p00 • pr01 + Y₀ p01 • pr00) Y₀ := hd00.mul hd01
  have hmul2 : HasFDerivAt (fun Z : JetSpace 0 B ↦ Z p11 * Z p11)
      (Y₀ p11 • pr11 + Y₀ p11 • pr11) Y₀ := hd11.mul hd11
  have hfderiv : HasFDerivAt (fun Z : JetSpace 0 B ↦ polyJetMapFin2 Z 0)
      ((Y₀ p00 • pr01 + Y₀ p01 • pr00) + (Y₀ p11 • pr11 + Y₀ p11 • pr11)) Y₀ :=
    hmul1.add hmul2
  have hne01 : p00 ≠ p01 := by decide
  have hne11 : p11 ≠ p01 := by decide
  have hne01' : p01 ≠ p11 := by decide
  have hne00' : p00 ≠ p11 := by decide
  refine ⟨?_, ?_⟩
  · rw [htop0, AdjointSensitivity.coordJacobian_apply]
    change fderiv ℝ (fun Z : JetSpace 0 B ↦ polyJetMapFin2 Z 0) Y₀ (Pi.single p01 1) = _
    rw [hfderiv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pr00, pr01, pr11,
      Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne11, Y₀, p00,
      jetRestrict_apply]
    ring
  · rw [htop1, AdjointSensitivity.coordJacobian_apply]
    change fderiv ℝ (fun Z : JetSpace 0 B ↦ polyJetMapFin2 Z 0) Y₀ (Pi.single p11 1) = _
    rw [hfderiv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pr00, pr01, pr11,
      Pi.single_eq_same, Pi.single_eq_of_ne hne01', Pi.single_eq_of_ne hne00', Y₀, p11,
      jetRestrict_apply]
    ring

end BenchmarkFin2

end Dynamics
