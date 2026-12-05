/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.NoFreeLunch.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Hypercube Hitting Times, Closure, and Budgeted Hit Counts

Exact hitting-time and normalized-efficiency scaling on binary hypercubes, pointwise binary
arithmetic closure, Hamming-weight classification of permutation-closed binary classes, budgeted
hypergeometric hit counts, and concrete separation witnesses.

## Main declarations

- `Optimization.firstHitStep`, `Optimization.extendedHitStep`, `Optimization.normalizedEfficiency`,
  `Optimization.sum_firstHitStep_binary_eq`, `Optimization.sum_extendedHitStep_binary_eq`,
  `Optimization.mean_normalizedEfficiency_binary_eq`: binary hypercube hitting-time and efficiency
  scaling.
- `Optimization.isCUP_disjointBinarySums`, `Optimization.isCUP_properBinaryDiffs`: pointwise binary
  arithmetic closure of permutation-closed classes.
- `Optimization.hammingWeight`, `Optimization.weightSlice`, `Optimization.weightSymmetricClass`,
  `Optimization.isCUP_binary_iff_hammingWeight_invariant`, `Optimization.card_weightSlice_eq`,
  `Optimization.budgetHitCount`, `Optimization.budgetHitCount_eq_of_isCUP`,
  `Optimization.budgetHitCount_weightSlice_one`, `Optimization.budgetHitCount_weightSlice_zero`,
  `Optimization.budgetHitCount_balanced_eq`, `Optimization.budgetHitCount_singleton_weight_one`,
  `Optimization.budgetHitCount_weightSymmetricClass_one`: Hamming-weight classification and
  hypergeometric budgeted hit counts.
- `Optimization.exists_fin_two_isCUP_nfl_witness`,
  `Optimization.exists_not_isCUP_violation_witness`,
  `Optimization.exists_noninvariant_weight_violation_witness`,
  `Optimization.exists_fin_three_isCUP_nfl_witness`,
  `Optimization.exists_fin_three_not_isCUP_violation_witness`: concrete `Fin 2` and `Fin 3`
  witnesses.
-/

@[expose] public section

namespace Optimization

section HittingTimeAndBinaryHypercube

/-- First 1-indexed query step at which `y : Fin n → Y` hits `target`, else `n`. -/
def firstHitStep {n : ℕ} {Y : Type*} [DecidableEq Y] (y : Fin n → Y) (target : Y) : ℕ :=
  match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with | some t => t.1 + 1 | none => n

/-- Unfolding of `Optimization.firstHitStep`. -/
theorem firstHitStep_def {n : ℕ} {Y : Type*} [DecidableEq Y] (y : Fin n → Y) (target : Y) :
    firstHitStep y target =
      match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
      | some t => t.1 + 1 | none => n := rfl

/-- Evaluational equation for `firstHitStep`. -/
@[simp, grind =] theorem firstHitStep_apply {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin n → Y) (target : Y) :
    firstHitStep y target =
      match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
      | some t => t.1 + 1 | none => n := rfl

/-- Extended hitting step counting `n + 1` when `target` never appears in `y : Fin n → Y`. -/
def extendedHitStep {n : ℕ} {Y : Type*} [DecidableEq Y] (y : Fin n → Y) (target : Y) : ℕ :=
  match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
  | some t => t.1 + 1 | none => n + 1

/-- Unfolding of `Optimization.extendedHitStep`. -/
theorem extendedHitStep_def {n : ℕ} {Y : Type*} [DecidableEq Y] (y : Fin n → Y) (target : Y) :
    extendedHitStep y target =
      match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
      | some t => t.1 + 1 | none => n + 1 := rfl

/-- Evaluational equation for `extendedHitStep`. -/
@[simp, grind =] theorem extendedHitStep_apply {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin n → Y) (target : Y) :
    extendedHitStep y target =
      match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
      | some t => t.1 + 1 | none => n + 1 := rfl

/-- Normalized search efficiency `((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1)`. -/
noncomputable def normalizedEfficiency (n s : ℕ) : ℝ := ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1)

/-- Unfolding of `Optimization.normalizedEfficiency`. -/
theorem normalizedEfficiency_def (n s : ℕ) :
    normalizedEfficiency n s = ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) := rfl

/-- Evaluational equation for `normalizedEfficiency`. -/
@[simp, grind =] theorem normalizedEfficiency_apply (n s : ℕ) :
    normalizedEfficiency n s = ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) := rfl

private def hitStepAux (base : ℕ) {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin n → Y) (target : Y) : ℕ :=
  match Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
  | some t => t.1 + 1 | none => n + base

private theorem find?_succ_of_ne {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin (n + 1) → Y) {target : Y} (h0 : y 0 ≠ target) :
    Fin.find? (fun t : Fin (n + 1) ↦ decide (y t = target)) =
      (Fin.find? (fun k : Fin n ↦ decide (y k.succ = target))).map Fin.succ := by
  rcases h : Fin.find? (fun k : Fin n ↦ decide (y k.succ = target)) with _ | k
  · rw [Option.map_none, Fin.find?_eq_none_iff]
    intro t; cases t using Fin.cases with
    | zero => simp [h0]
    | succ k => simpa using Fin.find?_eq_none_iff.mp h k
  · rw [Option.map_some, ← Option.mem_def, Fin.mem_find?_iff]
    have hk := Fin.mem_find?_iff.mp (Option.mem_def.mpr h)
    refine ⟨hk.1, fun j hj ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp [h0]
    | succ j' => exact hk.2 j' (Fin.succ_lt_succ_iff.mp hj)

private theorem sum_hitStepAux_fin_binary (base n : ℕ) :
    ∑ y : Fin n → Fin 2, hitStepAux base y 0 = 2 ^ (n + 1) + base - 2 := by
  induction n with
  | zero => simp [hitStepAux]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)
      rw [← Fintype.sum_equiv e _ (fun y ↦ hitStepAux base y 0) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fin.sum_univ_two]
      have hpt0 : ∀ z : Fin n → Fin 2, hitStepAux base (e (0, z)) 0 = 1 := fun z ↦ by
        have hfind : Fin.find? (fun t : Fin (n + 1) ↦ decide (e (0, z) t = 0)) = some 0 :=
          Option.mem_def.mp ((Fin.mem_find?_iff (i := 0)).mpr
            ⟨rfl, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)⟩)
        rw [hitStepAux, hfind]; rfl
      have h0 : ∑ z : Fin n → Fin 2, hitStepAux base (e (0, z)) 0 = 2 ^ n := by simp [hpt0]
      have hpt1 : ∀ z : Fin n → Fin 2,
          hitStepAux base (e (1, z)) 0 = hitStepAux base z 0 + 1 := fun z ↦ by
        rw [hitStepAux, find?_succ_of_ne _ (by simp [e])]
        cases hfind : Fin.find? (fun k : Fin n ↦ decide (z k = 0)) with
        | none => simp [hitStepAux, e, hfind]; omega | some t => simp [hitStepAux, e, hfind]
      have h1 : ∑ z : Fin n → Fin 2, hitStepAux base (e (1, z)) 0 =
          (∑ z : Fin n → Fin 2, hitStepAux base z 0) + 2 ^ n := by
        simp [hpt1, Finset.sum_add_distrib]
      have hle : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
      rw [h0, h1, ih]; omega

/-- Exact binary hypercube hitting-time sum: for EVERY non-repeating sampling policy `s` on
`X → Fin 2`, the sum of `firstHitStep (obsValueSeq s f) 0` equals `2 ^ (card X + 1) - 2`. -/
theorem sum_firstHitStep_binary_eq {X : Type*} [Fintype X] [DecidableEq X]
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    ∑ f : X → Fin 2, firstHitStep (obsValueSeq s f) 0 = 2 ^ (Fintype.card X + 1) - 2 := by
  rw [Fintype.sum_equiv hs.obsValueSeqEquiv _ (fun y ↦ firstHitStep y 0) (fun f ↦ by simp)]
  simpa [firstHitStep_def, hitStepAux] using sum_hitStepAux_fin_binary 0 (Fintype.card X)

/-- Extended binary hypercube hitting-time sum (counting `n + 1` on the all-ones function):
equals `2 ^ (card X + 1) - 1` for every non-repeating policy `s`. -/
theorem sum_extendedHitStep_binary_eq {X : Type*} [Fintype X] [DecidableEq X]
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    ∑ f : X → Fin 2, extendedHitStep (obsValueSeq s f) 0 = 2 ^ (Fintype.card X + 1) - 1 := by
  rw [Fintype.sum_equiv hs.obsValueSeqEquiv _ (fun y ↦ extendedHitStep y 0) (fun f ↦ by simp)]
  have hle : 2 ≤ 2 ^ (Fintype.card X + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  simpa [extendedHitStep_def, hitStepAux, show 2 ^ (Fintype.card X + 1) + 1 - 2 =
    2 ^ (Fintype.card X + 1) - 1 by omega] using sum_hitStepAux_fin_binary 1 (Fintype.card X)

/-- Exact average normalized efficiency over `X → Fin 2` for `1 < card X`. -/
theorem mean_normalizedEfficiency_binary_eq {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 1 < Fintype.card X) (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    (∑ f : X → Fin 2, normalizedEfficiency (Fintype.card X) (firstHitStep (obsValueSeq s f) 0)) /
      (Fintype.card (X → Fin 2) : ℝ) =
      ((Fintype.card X : ℝ) * 2 ^ Fintype.card X - (2 ^ (Fintype.card X + 1) - 2)) /
        (2 ^ Fintype.card X * ((Fintype.card X : ℝ) - 1)) := by
  simp only [normalizedEfficiency_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show (∑ f : X → Fin 2, ((Fintype.card X : ℝ) - (firstHitStep (obsValueSeq s f) 0 : ℝ)) /
      ((Fintype.card X : ℝ) - 1)) = (∑ f : X → Fin 2, ((Fintype.card X : ℝ) -
        (firstHitStep (obsValueSeq s f) 0 : ℝ))) / ((Fintype.card X : ℝ) - 1) by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul],
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  have hle : 2 ≤ 2 ^ (Fintype.card X + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hsum : (∑ f : X → Fin 2, (firstHitStep (obsValueSeq s f) 0 : ℝ)) =
      (2 : ℝ) ^ (Fintype.card X + 1) - 2 := by exact_mod_cast sum_firstHitStep_binary_eq s hs
  have hne1 : (Fintype.card X : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcard.ne')
  have hne2 : (2 : ℝ) ^ Fintype.card X ≠ 0 := by positivity
  rw [hsum]; field_simp; push_cast; ring

/-- Pointwise disjoint binary sums preserve `IsCUP` on `X → Fin 2`. -/
theorem isCUP_disjointBinarySums {X : Type*} {F : Set (X → Fin 2)} (hF : IsCUP F) :
    IsCUP {h : X → Fin 2 | ∃ f ∈ F, ∃ g ∈ F,
      (∀ x, (f x).1 + (g x).1 ≤ 1) ∧ ∀ x, (h x).1 = (f x).1 + (g x).1} := by
  rintro h ⟨f, hf, g, hg, hle, hh⟩ π
  exact ⟨domainPermAct π f, hF f hf π, domainPermAct π g, hF g hg π,
    fun x ↦ hle (π x), fun x ↦ hh (π x)⟩

/-- Pointwise proper binary differences preserve `IsCUP` on `X → Fin 2`. -/
theorem isCUP_properBinaryDiffs {X : Type*} {F : Set (X → Fin 2)} (hF : IsCUP F) :
    IsCUP {h : X → Fin 2 | ∃ f ∈ F, ∃ g ∈ F,
      f ≠ g ∧ (∀ x, (g x).1 ≤ (f x).1) ∧ ∀ x, (h x).1 = (f x).1 - (g x).1} := by
  rintro h ⟨f, hf, g, hg, hne, hle, hh⟩ π
  refine ⟨domainPermAct π f, hF f hf π, domainPermAct π g, hF g hg π, fun heq ↦ hne ?_,
    fun x ↦ hle (π x), fun x ↦ hh (π x)⟩
  funext x; simpa [domainPermAct_apply] using congrFun heq (π⁻¹ x)

/-- Hamming weight of `f : X → Fin 2`, defined as `|{x : X | f x = 1}|`. -/
def hammingWeight {X : Type*} [Fintype X] (f : X → Fin 2) : ℕ :=
  (Finset.univ.filter fun x ↦ f x = 1).card

/-- Unfolding of `Optimization.hammingWeight`. -/
theorem hammingWeight_def {X : Type*} [Fintype X] (f : X → Fin 2) :
    hammingWeight f = (Finset.univ.filter fun x ↦ f x = 1).card := rfl

/-- Evaluational equation for `hammingWeight`. -/
@[simp, grind =] theorem hammingWeight_apply {X : Type*} [Fintype X] (f : X → Fin 2) :
    hammingWeight f = (Finset.univ.filter fun x ↦ f x = 1).card := rfl

/-- Hamming weight is invariant under domain permutations `domainPermAct π`. -/
theorem hammingWeight_permAct {X : Type*} [Fintype X] (π : Equiv.Perm X) (f : X → Fin 2) :
    hammingWeight (domainPermAct π f) = hammingWeight f := by
  rw [hammingWeight_def, hammingWeight_def]
  refine Finset.card_bij (fun x _ ↦ π x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun y hy ↦ ⟨π⁻¹ y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, π.apply_symm_apply y⟩)

/-- Constant-Hamming-weight slice `{f : X → Fin 2 | hammingWeight f = w}`. -/
def weightSlice (X : Type*) [Fintype X] (w : ℕ) : Set (X → Fin 2) := {f | hammingWeight f = w}

/-- Unfolding of `Optimization.weightSlice`. -/
theorem weightSlice_def (X : Type*) [Fintype X] (w : ℕ) :
    weightSlice X w = {f | hammingWeight f = w} := rfl

/-- Membership characterization for `weightSlice`. -/
@[simp, grind =] theorem mem_weightSlice_iff {X : Type*} [Fintype X] (w : ℕ) (f : X → Fin 2) :
    f ∈ weightSlice X w ↔ hammingWeight f = w := Iff.rfl

/-- Decidability instance for membership in `weightSlice X w`. -/
instance instDecidableMemWeightSlice {X : Type*} [Fintype X] (w : ℕ) :
    DecidablePred (· ∈ weightSlice X w) := fun f ↦ inferInstanceAs (Decidable (hammingWeight f = w))

/-- Every constant-Hamming-weight slice `weightSlice X w` is `IsCUP`. -/
theorem isCUP_weightSlice (X : Type*) [Fintype X] (w : ℕ) : IsCUP (weightSlice X w) :=
  fun f hf π ↦ by rw [mem_weightSlice_iff, hammingWeight_permAct]; exact hf

/-- Hamming-weight-symmetric function class `{f : X → Fin 2 | P (hammingWeight f)}`. -/
def weightSymmetricClass (X : Type*) [Fintype X] (P : ℕ → Prop) : Set (X → Fin 2) :=
  {f | P (hammingWeight f)}

/-- Unfolding of `Optimization.weightSymmetricClass`. -/
theorem weightSymmetricClass_def (X : Type*) [Fintype X] (P : ℕ → Prop) :
    weightSymmetricClass X P = {f | P (hammingWeight f)} := rfl

/-- Membership characterization for `weightSymmetricClass`. -/
@[simp, grind =] theorem mem_weightSymmetricClass_iff {X : Type*} [Fintype X] (P : ℕ → Prop)
    (f : X → Fin 2) : f ∈ weightSymmetricClass X P ↔ P (hammingWeight f) := Iff.rfl

/-- Decidability instance for membership in `weightSymmetricClass X P`. -/
instance instDecidableMemWeightSymmetricClass {X : Type*} [Fintype X]
    (P : ℕ → Prop) [DecidablePred P] : DecidablePred (· ∈ weightSymmetricClass X P) :=
  fun f ↦ inferInstanceAs (Decidable (P (hammingWeight f)))

/-- Every Hamming-weight-symmetric function class `weightSymmetricClass X P` is `IsCUP`. -/
theorem isCUP_weightSymmetricClass (X : Type*) [Fintype X] (P : ℕ → Prop) :
    IsCUP (weightSymmetricClass X P) := fun f hf π ↦ by
  rw [mem_weightSymmetricClass_iff, hammingWeight_permAct]; exact hf

/-- Binary Igel–Toussaint characterization: `IsCUP F` iff membership depends only on
`hammingWeight`. -/
theorem isCUP_binary_iff_hammingWeight_invariant {X : Type*} [Fintype X] (F : Set (X → Fin 2)) :
    IsCUP F ↔ ∀ f g : X → Fin 2, hammingWeight f = hammingWeight g → (f ∈ F ↔ g ∈ F) := by
  classical
  refine ⟨fun hF f g hfg ↦ ?_,
    fun hinv f hf π ↦ (hinv f (domainPermAct π f) (hammingWeight_permAct π f).symm).mp hf⟩
  let S₁ := Finset.univ.filter fun x ↦ g x = 1
  let T₁ := Finset.univ.filter fun x ↦ f x = 1
  let e₁ := Finset.equivOfCardEq (show S₁.card = T₁.card from hfg.symm)
  let e₀ := Finset.equivOfCardEq (show (Finset.univ \ S₁).card = (Finset.univ \ T₁).card by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), show S₁.card = T₁.card from hfg.symm])
  let π : Equiv.Perm X :=
    { toFun := fun x ↦ if hx : x ∈ S₁ then (e₁ ⟨x, hx⟩).1
        else (e₀ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ T₁ then (e₁.symm ⟨y, hy⟩).1
        else (e₀.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S₁
        · simp [dite_eq_left hx, (e₁ ⟨x, hx⟩).2]
        · simp [hx, (Finset.mem_sdiff.mp
            (e₀ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ T₁
        · simp [dite_eq_left hy, (e₁.symm ⟨y, hy⟩).2]
        · simp [hy, (Finset.mem_sdiff.mp
            (e₀.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2] }
  have h01 : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  have hact : domainPermAct π f = g := by
    ext x; by_cases hx : x ∈ S₁
    · rw [domainPermAct_apply, (Finset.mem_filter.mp (by simp [π, dite_eq_left hx] : π x ∈ T₁)).2,
        (Finset.mem_filter.mp hx).2]
    · rw [domainPermAct_apply, (h01 (f (π x))).resolve_right (fun h1 ↦ (Finset.mem_sdiff.mp
        (by simp [π, hx] : π x ∈ Finset.univ \ T₁)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (π x), h1⟩)),
        (h01 (g x)).resolve_right (fun h1 ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩))]
  exact ⟨fun hf ↦ hact ▸ hF f hf π,
    fun hg ↦ (show domainPermAct π⁻¹ g = f by rw [← hact]; ext x; simp) ▸ hF g hg π⁻¹⟩

private theorem card_filter_eq_val_powersetCard {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (b : Fin 2) (k : ℕ) :
    (Finset.univ.filter fun f : X → Fin 2 ↦
      (Finset.univ.filter fun x ↦ f x = b).card = k ∧ ∀ x, f x = b → x ∈ A).card =
      Nat.choose A.card k := by
  rw [← Finset.card_powersetCard k A]
  let other : Fin 2 := if b = 1 then 0 else 1
  have hne_bo : b ≠ other := by fin_cases b <;> decide
  have hcases : ∀ v : Fin 2, v = b ∨ v = other := by
    intro v; fin_cases b <;> fin_cases v <;> simp [other]
  refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun x ↦ f x = b)
    (fun f hf ↦ Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ (Finset.mem_filter.mp hf).2.2 x (Finset.mem_filter.mp hx).2,
       (Finset.mem_filter.mp hf).2.1⟩)
    (fun f₁ _ f₂ _ h ↦ by
      ext x; by_cases hb1 : f₁ x = b
      · have hmem : x ∈ Finset.univ.filter fun z ↦ f₂ z = b :=
          h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb1⟩
        rw [hb1, (Finset.mem_filter.mp hmem).2]
      · have hx : x ∉ Finset.univ.filter (fun z ↦ f₂ z = b) := fun hm ↦ by
          have hm' := hm; rw [← h] at hm'; exact hb1 (Finset.mem_filter.mp hm').2
        have hb2 : f₂ x ≠ b := fun h2 ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩)
        rw [(hcases (f₁ x)).resolve_left hb1, (hcases (f₂ x)).resolve_left hb2])
    (fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun x ↦ if x ∈ S then b else other, ?_, by
        ext x; by_cases hx : x ∈ S <;> simp [hx, hne_bo.symm]⟩
      have hfilt : (Finset.univ.filter fun x : X ↦ (if x ∈ S then b else other) = b) = S := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, hne_bo.symm]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨by rw [hfilt, hS.2], fun x hx ↦ ?_⟩⟩
      by_cases hxS : x ∈ S
      · exact hS.1 hxS
      · simp [hxS, hne_bo.symm] at hx)

private theorem card_filter_zero_eq {X : Type*} [Fintype X] (f : X → Fin 2) :
    (Finset.univ.filter fun x ↦ f x = 0).card = Fintype.card X - hammingWeight f := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    (fun x ↦ f x = 1)
  have h01 : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  have hnot : (Finset.univ.filter fun x ↦ ¬ f x = 1) = Finset.univ.filter fun x ↦ f x = 0 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h01 (f x) with h | h <;> simp [h]
  rw [Finset.card_univ, ← hammingWeight_def, hnot] at hpart; omega

/-- Cardinality of `weightSlice X w`: `Nat.choose (Fintype.card X) w`. -/
theorem card_weightSlice_eq (X : Type*) [Fintype X] [DecidableEq X] (w : ℕ) :
    (Finset.univ.filter (· ∈ weightSlice X w)).card = Nat.choose (Fintype.card X) w := by
  have hfilt : (Finset.univ.filter (· ∈ weightSlice X w)) =
      Finset.univ.filter fun f : X → Fin 2 ↦
        (Finset.univ.filter fun x ↦ f x = 1).card = w ∧ ∀ x, f x = 1 → x ∈ Finset.univ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weightSlice_iff,
      hammingWeight_def]
    exact ⟨fun h ↦ ⟨h, fun _ _ ↦ trivial⟩, fun h ↦ h.1⟩
  rw [hfilt]; exact card_filter_eq_val_powersetCard Finset.univ 1 w

/-- Number of functions `f ∈ F` hitting `target` within the first `m` queries. -/
def budgetHitCount {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y)
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (target : Y) : ℕ :=
  (Finset.univ.filter fun f ↦ f ∈ F ∧ ∃ i : Fin m, obsPrefix hm s f i = target).card

/-- Unfolding of `Optimization.budgetHitCount`. -/
theorem budgetHitCount_def {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y)
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (target : Y) :
    budgetHitCount hm s F target =
      (Finset.univ.filter fun f ↦ f ∈ F ∧ ∃ i : Fin m, obsPrefix hm s f i = target).card := rfl

/-- Evaluational equation for `budgetHitCount`. -/
@[simp, grind =] theorem budgetHitCount_apply {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y)
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (target : Y) :
    budgetHitCount hm s F target =
      (Finset.univ.filter fun f ↦ f ∈ F ∧ ∃ i : Fin m, obsPrefix hm s f i = target).card := rfl

/-- Budgeted `m`-step hit counts are invariant across non-repeating policies when `IsCUP F`. -/
theorem budgetHitCount_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {m : ℕ} (hm : m ≤ Fintype.card X)
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hF : IsCUP F)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (target : Y) : budgetHitCount hm s₁ F target = budgetHitCount hm s₂ F target := by
  rw [← Nat.cast_inj (R := ℝ)]
  have hcast : ∀ s : SamplingPolicy X Y, (budgetHitCount hm s F target : ℝ) =
      ∑ f ∈ Finset.univ.filter (· ∈ F),
        if ∃ i : Fin m, obsPrefix hm s f i = target then (1 : ℝ) else 0 := fun s ↦ by
    rw [budgetHitCount_def, Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs <;> simp_all
  rw [hcast s₁, hcast s₂]
  exact sum_obsPrefix_eq_of_isCUP F hF hm s₁ s₂ hs₁ hs₂
    (fun y ↦ if ∃ i : Fin m, y i = target then (1 : ℝ) else 0)

private theorem budgetHitCount_weightSlice_aux {X : Type*} [Fintype X] [DecidableEq X]
    {m w k : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X (Fin 2))
    (hs : IsNonRepeatingPolicy s) (b : Fin 2)
    (hcard_eq : ∀ f : X → Fin 2,
      hammingWeight f = w ↔ (Finset.univ.filter fun x ↦ f x = b).card = k) :
    budgetHitCount hm s (weightSlice X w) b =
      Nat.choose (Fintype.card X) w - Nat.choose (Fintype.card X - m) k := by
  have hneX : Nonempty X := ⟨s emptySearchData⟩
  let σ₀ : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  rw [budgetHitCount_eq_of_isCUP hm (weightSlice X w) (isCUP_weightSlice X w)
    s (permPolicy σ₀) hs (isNonRepeatingPolicy_permPolicy σ₀) b, budgetHitCount_def]
  let Q : Finset X := Finset.univ.image fun i : Fin m ↦ σ₀ (Fin.castLE hm i)
  have hcomp : (Finset.univ \ Q).card = Fintype.card X - m := by
    simp [Q, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castLE_injective hm (σ₀.injective h))]
  have hmiss : (Finset.univ.filter fun f : X → Fin 2 ↦
      f ∈ weightSlice X w ∧ ¬ ∃ i : Fin m, obsPrefix hm (permPolicy σ₀) f i = b).card =
      Nat.choose (Fintype.card X - m) k := by
    rw [← hcomp, ← card_filter_eq_val_powersetCard (Finset.univ \ Q) b k]; congr 1
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weightSlice_iff, hcard_eq,
      obsPrefix_apply, obsValueSeq_permPolicy, Function.comp_apply, not_exists, Finset.mem_sdiff]
    exact ⟨fun ⟨hkf, hno⟩ ↦ ⟨hkf, fun x hx hmem ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; hno i (hi ▸ hx)⟩,
      fun ⟨hkf, hsub⟩ ↦ ⟨hkf, fun i hi ↦ hsub _ hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (· ∈ weightSlice X w))
    (fun f : X → Fin 2 ↦ ∃ i : Fin m, obsPrefix hm (permPolicy σ₀) f i = b)
  simp only [Finset.filter_filter] at hpart; have htot := card_weightSlice_eq X w; omega

/-- Exact budgeted `m`-step hypergeometric hit count for target `1` on `weightSlice X w`. -/
theorem budgetHitCount_weightSlice_one {X : Type*} [Fintype X] [DecidableEq X]
    {m w : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X (Fin 2))
    (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSlice X w) 1 =
      Nat.choose (Fintype.card X) w - Nat.choose (Fintype.card X - m) w :=
  budgetHitCount_weightSlice_aux hm s hs 1 (fun _ ↦ Iff.rfl)

/-- Exact budgeted `m`-step hypergeometric hit count for target `0` on `weightSlice X w`. -/
theorem budgetHitCount_weightSlice_zero {X : Type*} [Fintype X] [DecidableEq X]
    {m w : ℕ} (hm : m ≤ Fintype.card X) (hw : w ≤ Fintype.card X)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSlice X w) 0 =
      Nat.choose (Fintype.card X) w - Nat.choose (Fintype.card X - m) (Fintype.card X - w) :=
  budgetHitCount_weightSlice_aux hm s hs 0 fun f ↦ by
    have hcard0 := card_filter_zero_eq f
    have hle : hammingWeight f ≤ Fintype.card X := by
      rw [hammingWeight_def]; exact Finset.card_le_univ _
    omega

/-- For `m ≤ w ≤ card X`, `m`-step hit count for `0` on `weightSlice X w`. -/
theorem budgetHitCount_weightSlice_zero_of_le {X : Type*} [Fintype X] [DecidableEq X]
    {m w : ℕ} (hmw : m ≤ w) (hw : w ≤ Fintype.card X)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount (le_trans hmw hw) s (weightSlice X w) 0 =
      Nat.choose (Fintype.card X) w - Nat.choose (Fintype.card X - m) (w - m) := by
  rw [budgetHitCount_weightSlice_zero (le_trans hmw hw) hw s hs,
    ← Nat.choose_symm (Nat.sub_le_sub_left hmw _),
    show Fintype.card X - m - (Fintype.card X - w) = w - m by omega]

/-- Balanced Hamming weight `n / 2` (`card X = 2 * k`): `m`-step hit count for target `0`. -/
theorem budgetHitCount_balanced_eq {X : Type*} [Fintype X] [DecidableEq X] {k m : ℕ}
    (hcard : Fintype.card X = 2 * k) (hm : m ≤ Fintype.card X)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSlice X (Fintype.card X / 2)) 0 =
      Nat.choose (2 * k) k - Nat.choose (2 * k - m) k := by
  rw [budgetHitCount_weightSlice_zero hm (Nat.div_le_self _ _) s hs,
    show Fintype.card X / 2 = k by omega, hcard, show 2 * k - k = k by omega]

/-- On balanced weight `k` (`card X = 2 * k`, `1 ≤ k`), 1 query hits `0` on half of the slice. -/
theorem budgetHitCount_balanced_one_query {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card X = 2 * k)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    2 * budgetHitCount (by omega : 1 ≤ Fintype.card X) s (weightSlice X k) 0 =
      Nat.choose (2 * k) k := by
  have hbal := budgetHitCount_balanced_eq hcard (by omega : 1 ≤ Fintype.card X) s hs
  rw [← show k = Fintype.card X / 2 by omega] at hbal; rw [hbal]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hpascal : Nat.choose (2 * (m + 1)) (m + 1) =
      Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ, add_comm]
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), show 2 * m + 1 - m = m + 1 by omega]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hpascal, hsymm, Nat.add_sub_cancel_left, two_mul]

/-- On balanced weight `k` (`card X = 2 * k`), `k + 1` queries hit `0` on 100% of the slice. -/
theorem budgetHitCount_balanced_half_plus_one {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card X = 2 * k)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount (by omega : k + 1 ≤ Fintype.card X) s (weightSlice X k) 0 =
      Nat.choose (2 * k) k := by
  have hbal := budgetHitCount_balanced_eq hcard (by omega : k + 1 ≤ Fintype.card X) s hs
  rw [← show k = Fintype.card X / 2 by omega] at hbal
  rw [hbal, Nat.choose_eq_zero_of_lt (show 2 * k - (k + 1) < k by omega), Nat.sub_zero]

/-- Singleton-support slice (`w = 1`): `m` queries hit target `1` on exactly `m` functions. -/
theorem budgetHitCount_singleton_weight_one {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSlice X 1) 1 = m := by
  rw [budgetHitCount_weightSlice_one hm s hs, Nat.choose_one_right, Nat.choose_one_right]; omega

/-- Once `card X - w < m`, target `1` is hit on all functions in `weightSlice X w`. -/
theorem budgetHitCount_weightSlice_one_of_gt {X : Type*} [Fintype X] [DecidableEq X]
    {m w : ℕ} (hm : m ≤ Fintype.card X) (hgt : Fintype.card X - w < m)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSlice X w) 1 = Nat.choose (Fintype.card X) w := by
  rw [budgetHitCount_weightSlice_one hm s hs,
    Nat.choose_eq_zero_of_lt (show Fintype.card X - m < w by omega), Nat.sub_zero]

/-- Exact budgeted `m`-step hit count for target `1` over `weightSymmetricClass X P`. -/
theorem budgetHitCount_weightSymmetricClass_one {X : Type*} [Fintype X] [DecidableEq X]
    (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : m ≤ Fintype.card X)
    (s : SamplingPolicy X (Fin 2)) (hs : IsNonRepeatingPolicy s) :
    budgetHitCount hm s (weightSymmetricClass X P) 1 =
      ∑ w ∈ (Finset.range (Fintype.card X + 1)).filter P,
        (Nat.choose (Fintype.card X) w - Nat.choose (Fintype.card X - m) w) := by
  have hpart : (Finset.univ.filter fun f : X → Fin 2 ↦
      f ∈ weightSymmetricClass X P ∧ ∃ i : Fin m, obsPrefix hm s f i = 1) =
      ((Finset.range (Fintype.card X + 1)).filter P).biUnion
        (fun w ↦ Finset.univ.filter fun f : X → Fin 2 ↦
          f ∈ weightSlice X w ∧ ∃ i : Fin m, obsPrefix hm s f i = 1) := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weightSymmetricClass_iff,
      Finset.mem_biUnion, Finset.mem_range, mem_weightSlice_iff]
    exact ⟨fun ⟨hP, hex⟩ ↦ ⟨hammingWeight f,
      ⟨Nat.lt_succ_of_le (by rw [hammingWeight_def]; exact Finset.card_le_univ _), hP⟩, rfl, hex⟩,
      fun ⟨w, ⟨_, hP⟩, hw, hex⟩ ↦ by rw [hw]; exact ⟨hP, hex⟩⟩
  rw [budgetHitCount_def, hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun w _ ↦
      by rw [← budgetHitCount_def, budgetHitCount_weightSlice_one hm s hs]
  · intro w₁ _ w₂ _ hne S hS₁ hS₂ f hf
    exact False.elim (hne (by
      simpa [mem_weightSlice_iff] using
        (Finset.mem_filter.mp (hS₁ hf)).2.1.symm.trans (Finset.mem_filter.mp (hS₂ hf)).2.1))

private def finSwapEquiv {n : ℕ} (i j : Fin n) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).trans (Equiv.swap i j)

private theorem firstHitStep_step {m n : ℕ} (hm : m = n + 1) {Y : Type*} [DecidableEq Y]
    (y : Fin m → Y) (target : Y) :
    firstHitStep y target = if y ⟨0, hm ▸ Nat.zero_lt_succ n⟩ = target then 1
      else firstHitStep (fun k : Fin n ↦ y ⟨k.1 + 1, hm ▸ Nat.succ_lt_succ k.2⟩) target + 1 := by
  subst hm; change firstHitStep y target =
    if y 0 = target then 1 else firstHitStep (fun k : Fin n ↦ y k.succ) target + 1
  by_cases h0 : y 0 = target
  · rw [firstHitStep_apply, Option.mem_def.mp ((Fin.mem_find?_iff (i := 0)).mpr
      ⟨decide_eq_true h0, fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)⟩)]; simp [h0]
  · rw [ite_eq_right h0, firstHitStep_apply, firstHitStep_apply, find?_succ_of_ne y h0]
    cases Fin.find? (fun k : Fin n ↦ decide (y k.succ = target)) <;> simp

private theorem firstHitStep_of_zero {m : ℕ} (hm : m = 0) {Y : Type*} [DecidableEq Y]
    (y : Fin m → Y) (target : Y) : firstHitStep y target = 0 := by
  subst hm; simp [firstHitStep_apply]

private theorem sum_fin2_fun (g : (Fin 2 → Fin 2) → ℕ) :
    ∑ f : Fin 2 → Fin 2, g f = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  rw [← Fintype.sum_equiv (piFinTwoEquiv (fun _ ↦ Fin 2)).symm _ g (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [piFinTwoEquiv, Equiv.coe_fn_symm_mk, show ∀ a b : Fin 2,
    Fin.cons a (Fin.cons b finZeroElim) = ![a, b] from fun a b ↦ by
    ext i; fin_cases i <;> rfl]; ring

private theorem sum_fin3_fun (g : (Fin 3 → Fin 2) → ℕ) :
    ∑ f : Fin 3 → Fin 2, g f =
      g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 1, 0] + g ![0, 1, 1] +
      g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 1, 0] + g ![1, 1, 1] := by
  let e := Fin.consEquiv (fun _ : Fin 3 ↦ Fin 2)
  rw [← Fintype.sum_equiv e _ g (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_two,
    sum_fin2_fun, sum_fin2_fun]
  simp only [show ∀ a b c : Fin 2, e (a, ![b, c]) = ![a, b, c] from fun a b c ↦ by
    ext i; fin_cases i <;> rfl]; ring

private theorem hammingWeight_fin2 (f : Fin 2 → Fin 2) :
    hammingWeight f = (if f 0 = 1 then 1 else 0) + (if f 1 = 1 then 1 else 0) := by
  rw [hammingWeight_def, Finset.card_filter, Fin.sum_univ_two]

private theorem monotone_fin3_iff (f : Fin 3 → Fin 2) : Monotone f ↔ f 0 ≤ f 1 ∧ f 1 ≤ f 2 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide)⟩, fun ⟨h01, h12⟩ a b hab ↦ ?_⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact le_rfl | exact h01 | exact h12 | exact le_trans h01 h12
    | exact False.elim ((by decide : ¬ (_ ≤ _)) hab)

private theorem fin2_filter_hit_eq (P : (Fin 2 → Fin 2) → Prop) [DecidablePred P]
    (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    ∑ f ∈ Finset.univ.filter P, firstHitStep (obsValueSeq (permPolicy σ) f) 0 =
      let h : (Fin 2 → Fin 2) → ℕ := fun v ↦ if P v then firstHitStep (v ∘ σ) 0 else 0
      h ![0, 0] + h ![0, 1] + h ![1, 0] + h ![1, 1] := by
  rw [Finset.sum_filter, sum_fin2_fun]; simp only [obsValueSeq_permPolicy]

private theorem fin3_filter_hit_eq (P : (Fin 3 → Fin 2) → Prop) [DecidablePred P]
    (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    ∑ f ∈ Finset.univ.filter P, firstHitStep (obsValueSeq (permPolicy σ) f) 0 =
      let h : (Fin 3 → Fin 2) → ℕ := fun v ↦ if P v then firstHitStep (v ∘ σ) 0 else 0
      h ![0, 0, 0] + h ![0, 0, 1] + h ![0, 1, 0] + h ![0, 1, 1] +
      h ![1, 0, 0] + h ![1, 0, 1] + h ![1, 1, 0] + h ![1, 1, 1] := by
  rw [Finset.sum_filter, sum_fin3_fun]; simp only [obsValueSeq_permPolicy]

private theorem fin2_zero0_hit_lt :
    ∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 ↦ f 0 = 0),
      firstHitStep (obsValueSeq (permPolicy (finCongr (Fintype.card_fin 2))) f) 0 <
    ∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 ↦ f 0 = 0),
      firstHitStep (obsValueSeq (permPolicy (finSwapEquiv (0 : Fin 2) 1)) f) 0 := by
  rw [fin2_filter_hit_eq, fin2_filter_hit_eq]; simp only [firstHitStep_step (Fintype.card_fin 2),
    firstHitStep_step rfl, firstHitStep_of_zero rfl]; decide

/-- Concrete `Fin 2` positive No Free Lunch witness on `weightSlice (Fin 2) 1`. -/
theorem exists_fin_two_isCUP_nfl_witness :
    ∃ F : Set (Fin 2 → Fin 2), ∃ _ : DecidablePred (· ∈ F),
      IsCUP F ∧ (Finset.univ.filter (· ∈ F)).card = 2 ∧
      (∀ s : SamplingPolicy (Fin 2) (Fin 2), IsNonRepeatingPolicy s →
        ∑ f ∈ Finset.univ.filter (· ∈ F), firstHitStep (obsValueSeq s f) 0 = 3) ∧
      ∃ s₁ s₂ : SamplingPolicy (Fin 2) (Fin 2),
        IsNonRepeatingPolicy s₁ ∧ IsNonRepeatingPolicy s₂ ∧
        obsValueSeq s₁ ![0, 1] ≠ obsValueSeq s₂ ![0, 1] := by
  refine ⟨weightSlice (Fin 2) 1, inferInstance, isCUP_weightSlice (Fin 2) 1,
    by rw [card_weightSlice_eq, Fintype.card_fin]; norm_num, fun s hs ↦ ?_,
    permPolicy (finCongr (Fintype.card_fin 2)), permPolicy (finSwapEquiv (0 : Fin 2) 1),
    isNonRepeatingPolicy_permPolicy _, isNonRepeatingPolicy_permPolicy _, fun heq ↦ ?_⟩
  · have hsum := sum_obsPhi_eq_of_isCUP (weightSlice (Fin 2) 1) (isCUP_weightSlice (Fin 2) 1)
      s (permPolicy (finCongr (Fintype.card_fin 2))) hs (isNonRepeatingPolicy_permPolicy _)
      (fun y ↦ (firstHitStep y 0 : ℝ))
    have hnat : ∑ f ∈ Finset.univ.filter (· ∈ weightSlice (Fin 2) 1),
        firstHitStep (obsValueSeq (permPolicy (finCongr (Fintype.card_fin 2))) f) 0 = 3 := by
      rw [fin2_filter_hit_eq]; simp only [mem_weightSlice_iff, hammingWeight_fin2,
        firstHitStep_step (Fintype.card_fin 2), firstHitStep_step rfl, firstHitStep_of_zero rfl]
      decide
    rw [← Nat.cast_sum, ← Nat.cast_sum, hnat] at hsum; exact_mod_cast hsum
  · rw [obsValueSeq_permPolicy, obsValueSeq_permPolicy] at heq
    exact absurd (congrFun heq ⟨0, by decide⟩) (by decide)

/-- Concrete `Fin 2` non-c.u.p. separation witness on `{f : Fin 2 → Fin 2 | f 0 = 0}`. -/
theorem exists_not_isCUP_violation_witness :
    ∃ F : Set (Fin 2 → Fin 2), ∃ _ : DecidablePred (· ∈ F), ¬ IsCUP F ∧
      ∃ s₁ s₂ : SamplingPolicy (Fin 2) (Fin 2),
        IsNonRepeatingPolicy s₁ ∧ IsNonRepeatingPolicy s₂ ∧
        ∑ f ∈ Finset.univ.filter (· ∈ F), (firstHitStep (obsValueSeq s₁ f) 0 : ℝ) <
          ∑ f ∈ Finset.univ.filter (· ∈ F), (firstHitStep (obsValueSeq s₂ f) 0 : ℝ) := by
  refine ⟨{f | f 0 = 0}, inferInstance, fun hF ↦ ?_, permPolicy (finCongr (Fintype.card_fin 2)),
    permPolicy (finSwapEquiv (0 : Fin 2) 1),
    isNonRepeatingPolicy_permPolicy _, isNonRepeatingPolicy_permPolicy _, ?_⟩
  · have hmem :
        domainPermAct (Equiv.swap (0 : Fin 2) 1) ![0, 1] ∈ ({f : Fin 2 → Fin 2 | f 0 = 0}) :=
      hF ![0, 1] (by decide) (Equiv.swap 0 1)
    exact absurd hmem (by decide)
  · simp only [← Nat.cast_sum, Set.mem_ofPred_eq]; exact Nat.cast_lt.mpr fin2_zero0_hit_lt

/-- Concrete `Fin 2` non-invariant weight separation witness on `Set.univ`. -/
theorem exists_noninvariant_weight_violation_witness :
    ∃ w : (Fin 2 → Fin 2) → ℝ, ∃ s₁ s₂ : SamplingPolicy (Fin 2) (Fin 2),
      IsNonRepeatingPolicy s₁ ∧ IsNonRepeatingPolicy s₂ ∧
      ∑ f : Fin 2 → Fin 2, w f * (firstHitStep (obsValueSeq s₁ f) 0 : ℝ) <
        ∑ f : Fin 2 → Fin 2, w f * (firstHitStep (obsValueSeq s₂ f) 0 : ℝ) := by
  refine ⟨fun f ↦ if f 0 = 0 then 1 else 0, permPolicy (finCongr (Fintype.card_fin 2)),
    permPolicy (finSwapEquiv (0 : Fin 2) 1),
    isNonRepeatingPolicy_permPolicy _, isNonRepeatingPolicy_permPolicy _, ?_⟩
  have hsum : ∀ s : SamplingPolicy (Fin 2) (Fin 2),
      (∑ f : Fin 2 → Fin 2, (if f 0 = 0 then (1 : ℝ) else 0) *
        (firstHitStep (obsValueSeq s f) 0 : ℝ)) =
      ((∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin 2 ↦ f 0 = 0),
        firstHitStep (obsValueSeq s f) 0 : ℕ) : ℝ) := fun s ↦ by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Nat.cast_sum]
  rw [hsum, hsum]; exact Nat.cast_lt.mpr fin2_zero0_hit_lt

/-- Concrete `Fin 3` positive No Free Lunch witness on `Fin 3 → Fin 2`. -/
theorem exists_fin_three_isCUP_nfl_witness :
    ∀ s : SamplingPolicy (Fin 3) (Fin 2), IsNonRepeatingPolicy s →
      (∑ f : Fin 3 → Fin 2, firstHitStep (obsValueSeq s f) 0 = 14) ∧
      ((∑ f : Fin 3 → Fin 2, normalizedEfficiency 3 (firstHitStep (obsValueSeq s f) 0)) /
        (Fintype.card (Fin 3 → Fin 2) : ℝ) = 5 / 8) ∧
      (budgetHitCount (by decide : 2 ≤ Fintype.card (Fin 3)) s (weightSlice (Fin 3) 1) 1 = 2) := by
  intro s hs
  refine ⟨by rw [sum_firstHitStep_binary_eq s hs, Fintype.card_fin]; norm_num, ?_,
    budgetHitCount_singleton_weight_one (by decide : 2 ≤ Fintype.card (Fin 3)) s hs⟩
  have hmean := mean_normalizedEfficiency_binary_eq (by decide : 1 < Fintype.card (Fin 3)) s hs
  simp only [normalizedEfficiency_apply, Fintype.card_fun, Fintype.card_fin] at hmean ⊢
  rw [hmean]; norm_num

/-- Concrete `Fin 3` non-c.u.p. separation witness on `{f : Fin 3 → Fin 2 | Monotone f}`. -/
theorem exists_fin_three_not_isCUP_violation_witness :
    ∃ F : Set (Fin 3 → Fin 2), ∃ _ : DecidablePred (· ∈ F), ¬ IsCUP F ∧
      ∃ s₁ s₂ : SamplingPolicy (Fin 3) (Fin 2),
        IsNonRepeatingPolicy s₁ ∧ IsNonRepeatingPolicy s₂ ∧
        ∑ f ∈ Finset.univ.filter (· ∈ F), (firstHitStep (obsValueSeq s₁ f) 0 : ℝ) <
          ∑ f ∈ Finset.univ.filter (· ∈ F), (firstHitStep (obsValueSeq s₂ f) 0 : ℝ) := by
  refine ⟨{f | Monotone f}, inferInstance, fun hF ↦ ?_, permPolicy (finCongr (Fintype.card_fin 3)),
    permPolicy (finSwapEquiv (0 : Fin 3) 2),
    isNonRepeatingPolicy_permPolicy _, isNonRepeatingPolicy_permPolicy _, ?_⟩
  · have hmem :
        domainPermAct (Equiv.swap (0 : Fin 3) 2) ![0, 0, 1] ∈ ({f : Fin 3 → Fin 2 | Monotone f}) :=
      hF ![0, 0, 1] (by decide) (Equiv.swap 0 2)
    exact absurd (hmem (by decide : (0 : Fin 3) ≤ 1)) (by decide)
  · rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_lt, fin3_filter_hit_eq, fin3_filter_hit_eq]
    simp only [Set.mem_ofPred_eq, monotone_fin3_iff,
      firstHitStep_step (Fintype.card_fin 3), firstHitStep_step rfl, firstHitStep_of_zero rfl]
    decide

end HittingTimeAndBinaryHypercube

end Optimization
