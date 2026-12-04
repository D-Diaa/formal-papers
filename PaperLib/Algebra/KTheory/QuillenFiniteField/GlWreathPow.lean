/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.Resolution
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCyclic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomDiag
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Wreath Products, Koszul Permutation Signs, and `ℓ`-Fold Tensor-Power Complexes

This module constructs the algebraic basis-complex foundation for cyclic permutation wreath
products `CyclicWreath G ℓ = (ZMod ℓ → G) ⋊ CyclicGrp ℓ`:

1. **Cyclic Wreath Group & Koszul Inversion Signs**:
   Defines `CyclicWreath G ℓ`, the base/top/diagonal homomorphisms (`wreathBaseHom`,
   `wreathTopHom`, `wreathDiagHom`), inversion-parity Koszul signs `koszulSign`, multiplicativity
   `koszulSign_mul`, degree-decrement commutation `koszulSign_dec`, and the constant-degree cyclic
   shift sign `koszulSign_cyclicGen_const_zmod`.
2. **Free-Basis Chain Complexes & `ℓ`-Fold Tensor Powers**:
   Defines `BasisComplex`, `BasisHom`, `BasisContraction`, `PowCell`, multilinear `powTensor`,
   single-coordinate replacement `powReplace`, the `ℓ`-fold tensor-power differential
   `BasisComplex.pow`, and the Koszul-signed permutation action `BasisComplex.powShiftLin`
   commuting with `powDiff` (`BasisComplex.powShiftLin_comm`).

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Cyclic Wreath Group and Koszul Permutation Signs -/

section WreathGroupAndKoszul

/-- Cyclic permutation wreath product `G ≀ C_ℓ = (ZMod ℓ → G) ⋊ CyclicGrp ℓ`. -/
abbrev CyclicWreath (G : Type) [Group G] (ℓ : ℕ) : Type :=
  TauCeti.PermutationWreathProduct G (CyclicGrp ℓ) (ZMod ℓ)

/-- Base inclusion `(ZMod ℓ → G) ↪ CyclicWreath G ℓ`. -/
@[expose] def wreathBaseHom (G : Type) [Group G] (ℓ : ℕ) :
    (ZMod ℓ → G) →* CyclicWreath G ℓ :=
  SemidirectProduct.inl

@[simp]
theorem wreathBaseHom_apply (G : Type) [Group G] (ℓ : ℕ) (f : ZMod ℓ → G) :
    wreathBaseHom G ℓ f = SemidirectProduct.inl f := rfl

/-- Quotient projection `CyclicWreath G ℓ ↠ CyclicGrp ℓ`. -/
@[expose] def wreathTopHom (G : Type) [Group G] (ℓ : ℕ) : CyclicWreath G ℓ →* CyclicGrp ℓ :=
  SemidirectProduct.rightHom

@[simp]
theorem wreathTopHom_apply (G : Type) [Group G] (ℓ : ℕ) (w : CyclicWreath G ℓ) :
    wreathTopHom G ℓ w = w.right := rfl

/-- Diagonal subgroup embedding `G × C_ℓ ↪ G ≀ C_ℓ`, `(a, q) ↦ (const a, q)`. -/
@[expose] def wreathDiagHom (G : Type) [Group G] (ℓ : ℕ) :
    G × CyclicGrp ℓ →* CyclicWreath G ℓ where
  toFun p := ⟨fun _ ↦ p.1, p.2⟩
  map_one' := SemidirectProduct.ext (funext fun _ ↦ rfl) rfl
  map_mul' a b := SemidirectProduct.ext (funext fun _ ↦ by simp) rfl

@[simp]
theorem wreathDiagHom_left (G : Type) [Group G] (ℓ : ℕ) (a : G) (q : CyclicGrp ℓ) (i : ZMod ℓ) :
    (wreathDiagHom G ℓ (a, q)).left i = a := rfl
@[simp]
theorem wreathDiagHom_right (G : Type) [Group G] (ℓ : ℕ) (a : G) (q : CyclicGrp ℓ) :
    (wreathDiagHom G ℓ (a, q)).right = q := rfl
theorem wreathDiagHom_apply (G : Type) [Group G] (ℓ : ℕ) (p : G × CyclicGrp ℓ) :
    wreathDiagHom G ℓ p = ⟨fun _ ↦ p.1, p.2⟩ := rfl
theorem wreathDiagHom_injective (G : Type) [Group G] (ℓ : ℕ) :
    Function.Injective (wreathDiagHom G ℓ) := by
  intro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ h
  exact Prod.ext (congrArg (fun w : CyclicWreath G ℓ ↦ w.left 0) h)
    (congrArg (fun w : CyclicWreath G ℓ ↦ w.right) h)

/-- Inversion-degree sum `∑_{i < j, σ j < σ i} d i * d j` for a permutation `σ` of `ZMod ℓ`. -/
@[expose] def koszulInvCount {ℓ : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) : ℕ :=
  ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, if i.val < j.val ∧ (σ j).val < (σ i).val then d i * d j else 0
theorem koszulInvCount_eq {ℓ : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) :
    koszulInvCount σ d = ∑ i : ZMod ℓ, ∑ j : ZMod ℓ,
      if i.val < j.val ∧ (σ j).val < (σ i).val then d i * d j else 0 := rfl
/-- Koszul permutation sign `(-1) ^ koszulInvCount σ d ∈ ℤ`. -/
@[expose] def koszulSign {ℓ : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) : ℤ :=
  (-1 : ℤ) ^ koszulInvCount σ d
theorem koszulSign_eq {ℓ : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) :
    koszulSign σ d = (-1 : ℤ) ^ koszulInvCount σ d := rfl
/-- Prefix degree sum `∑_{j.val < i.val} d j` in `ZMod ℓ`. -/
@[expose] def prefixDegSum {ℓ : ℕ} [NeZero ℓ] (d : ZMod ℓ → ℕ) (i : ZMod ℓ) : ℕ :=
  ∑ j : ZMod ℓ, if j.val < i.val then d j else 0
theorem prefixDegSum_eq {ℓ : ℕ} [NeZero ℓ] (d : ZMod ℓ → ℕ) (i : ZMod ℓ) :
    prefixDegSum d i = ∑ j : ZMod ℓ, if j.val < i.val then d j else 0 := rfl

@[simp]
theorem koszulInvCount_one {ℓ : ℕ} [NeZero ℓ] (d : ZMod ℓ → ℕ) :
    koszulInvCount (1 : Equiv.Perm (ZMod ℓ)) d = 0 := by
  unfold koszulInvCount
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right_iff.mpr fun ⟨_h1, h2⟩ ↦ by simp only [Equiv.Perm.coe_one, id_eq] at h2; omega

@[simp]
theorem koszulSign_one {ℓ : ℕ} [NeZero ℓ] (d : ZMod ℓ → ℕ) :
    koszulSign (1 : Equiv.Perm (ZMod ℓ)) d = 1 := by
  simp [koszulSign]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := by
      rcases ha with ⟨k, rfl⟩
      exact ⟨b / 2, by omega⟩
    rw [ha.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd b := by
      rcases ha with ⟨k, rfl⟩
      exact ⟨b / 2, by omega⟩
    rw [ha.neg_one_pow, hb.neg_one_pow]

private lemma koszulInvCount_mul_mod_two {ℓ : ℕ} [NeZero ℓ]
    (τ σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) :
    koszulInvCount (τ * σ) d % 2 =
      (koszulInvCount τ (d ∘ σ.symm) + koszulInvCount σ d) % 2 := by
  have hτ : koszulInvCount τ (d ∘ σ.symm) =
      ∑ i : ZMod ℓ, ∑ j : ZMod ℓ,
        if i.val < j.val ∧
            ((σ i).val < (σ j).val ∧ (τ (σ j)).val < (τ (σ i)).val ∨
             (σ j).val < (σ i).val ∧ (τ (σ i)).val < (τ (σ j)).val)
        then d i * d j else 0 := by
    unfold koszulInvCount
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have h1 : ∀ p : ZMod ℓ × ZMod ℓ,
        (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val
          then d (σ.symm p.1) * d (σ.symm p.2) else 0) =
          (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.1).val < (σ.symm p.2).val
            then d (σ.symm p.1) * d (σ.symm p.2) else 0) +
          (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.2).val < (σ.symm p.1).val
            then d (σ.symm p.1) * d (σ.symm p.2) else 0) := fun ⟨a, b⟩ ↦ by
      dsimp only
      by_cases hab : a.val < b.val ∧ (τ b).val < (τ a).val
      · have hne : σ.symm a ≠ σ.symm b := fun h ↦ by
          have := σ.symm.injective h; subst this; omega
        have hvalne : (σ.symm a).val ≠ (σ.symm b).val := fun h ↦ hne (ZMod.val_injective ℓ h)
        rcases lt_or_gt_of_ne hvalne with hlt | hgt
        · simp only [hab.1, hab.2, hlt, Nat.not_lt.mpr (le_of_lt hlt), and_self, and_false,
            ↓reduceIte, add_zero]
        · simp only [hab.1, hab.2, hgt, Nat.not_lt.mpr (le_of_lt hgt), and_self, and_false,
            ↓reduceIte, zero_add]
      · simp only [hab, ↓reduceIte]
        have hna : ¬ (a.val < b.val ∧ (τ b).val < (τ a).val ∧ (σ.symm a).val < (σ.symm b).val) :=
          fun h ↦ hab ⟨h.1, h.2.1⟩
        have hnb : ¬ (a.val < b.val ∧ (τ b).val < (τ a).val ∧ (σ.symm b).val < (σ.symm a).val) :=
          fun h ↦ hab ⟨h.1, h.2.1⟩
        simp only [hna, hnb, ↓reduceIte, add_zero]
    have hsum1 : ∑ p : ZMod ℓ × ZMod ℓ,
        (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val
          then d (σ.symm p.1) * d (σ.symm p.2) else 0) =
        ∑ p : ZMod ℓ × ZMod ℓ,
          ((if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.1).val < (σ.symm p.2).val
            then d (σ.symm p.1) * d (σ.symm p.2) else 0) +
          (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.2).val < (σ.symm p.1).val
            then d (σ.symm p.1) * d (σ.symm p.2) else 0)) :=
      Finset.sum_congr rfl fun p _ ↦ h1 p
    change (∑ p : ZMod ℓ × ZMod ℓ,
        if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val
          then d (σ.symm p.1) * d (σ.symm p.2) else 0) = _
    rw [hsum1, Finset.sum_add_distrib]
    have hA : ∑ p : ZMod ℓ × ZMod ℓ,
        (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.1).val < (σ.symm p.2).val
          then d (σ.symm p.1) * d (σ.symm p.2) else 0) =
        ∑ p : ZMod ℓ × ZMod ℓ,
          (if p.1.val < p.2.val ∧ (σ p.1).val < (σ p.2).val ∧ (τ (σ p.2)).val < (τ (σ p.1)).val
            then d p.1 * d p.2 else 0) := by
      refine Fintype.sum_equiv (Equiv.prodCongr σ.symm σ.symm) _ _ fun ⟨a, b⟩ ↦ ?_
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply]
      congr 1; exact propext (by tauto)
    have hB : ∑ p : ZMod ℓ × ZMod ℓ,
        (if p.1.val < p.2.val ∧ (τ p.2).val < (τ p.1).val ∧ (σ.symm p.2).val < (σ.symm p.1).val
          then d (σ.symm p.1) * d (σ.symm p.2) else 0) =
        ∑ p : ZMod ℓ × ZMod ℓ,
          (if p.1.val < p.2.val ∧ (σ p.2).val < (σ p.1).val ∧ (τ (σ p.1)).val < (τ (σ p.2)).val
            then d p.1 * d p.2 else 0) := by
      refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr σ.symm σ.symm)) _ _
        fun ⟨a, b⟩ ↦ ?_
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.apply_symm_apply]
      rw [mul_comm (d (σ.symm a)) (d (σ.symm b))]
      congr 1; exact propext (by tauto)
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    dsimp only
    by_cases hij : i.val < j.val
    · by_cases hσ : (σ i).val < (σ j).val
      · have hσ' : ¬ (σ j).val < (σ i).val := Nat.not_lt.mpr (le_of_lt hσ)
        simp [hij, hσ, hσ']
      · by_cases hσ2 : (σ j).val < (σ i).val
        · simp [hij, hσ, hσ2]
        · simp [hij, hσ, hσ2]
    · simp [hij]
  rw [hτ]
  unfold koszulInvCount
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Finset.sum_add_distrib]
  have hmod : ∀ (f g : ZMod ℓ × ZMod ℓ → ℕ),
      (∀ p, f p % 2 = g p % 2) → (∑ p, f p) % 2 = (∑ p, g p) % 2 := fun f g h ↦ by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun p _ ↦ h p, ← Finset.sum_nat_mod]
  refine hmod _ _ fun ⟨i, j⟩ ↦ ?_
  dsimp only
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hij : i.val < j.val
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    have hσne : (σ i).val ≠ (σ j).val := fun h ↦ hne (σ.injective (ZMod.val_injective ℓ h))
    have hτne : (τ (σ i)).val ≠ (τ (σ j)).val := fun h ↦
      hne (σ.injective (τ.injective (ZMod.val_injective ℓ h)))
    rcases lt_or_gt_of_ne hσne with hσ | hσ <;> rcases lt_or_gt_of_ne hτne with hτ' | hτ'
    · simp [hij, hσ, hτ', Nat.not_lt.mpr (le_of_lt hσ), Nat.not_lt.mpr (le_of_lt hτ')]
    · simp [hij, hσ, hτ', Nat.not_lt.mpr (le_of_lt hσ), Nat.not_lt.mpr (le_of_lt hτ')]
    · simp [hij, hσ, hτ', Nat.not_lt.mpr (le_of_lt hσ), Nat.not_lt.mpr (le_of_lt hτ')]
      omega
    · simp [hij, hσ, hτ', Nat.not_lt.mpr (le_of_lt hσ), Nat.not_lt.mpr (le_of_lt hτ')]
  · simp [hij]

theorem koszulSign_mul {ℓ : ℕ} [NeZero ℓ] (τ σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ) :
    koszulSign (τ * σ) d = koszulSign τ (d ∘ σ.symm) * koszulSign σ d := by
  unfold koszulSign
  rw [← pow_add]
  exact neg_one_pow_eq_of_mod_two (koszulInvCount_mul_mod_two τ σ d)

theorem koszulSign_dec {ℓ : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ)) (d : ZMod ℓ → ℕ)
    (i : ZMod ℓ) (hi : 0 < d i) :
    (-1 : ℤ) ^ prefixDegSum d i * koszulSign σ (Function.update d i (d i - 1)) =
      (-1 : ℤ) ^ prefixDegSum (d ∘ σ.symm) (σ i) * koszulSign σ d := by
  unfold koszulSign
  rw [← pow_add, ← pow_add]
  refine neg_one_pow_eq_of_mod_two ?_
  set d' := Function.update d i (d i - 1)
  have hdiff : koszulInvCount σ d = koszulInvCount σ d' +
      ∑ j : ZMod ℓ, if (j.val < i.val ∧ (σ i).val < (σ j).val) ∨
          (i.val < j.val ∧ (σ j).val < (σ i).val) then d j else 0 := by
    unfold koszulInvCount
    have hsplit : ∀ a b : ZMod ℓ,
        (if a.val < b.val ∧ (σ b).val < (σ a).val then d a * d b else 0) =
          (if a.val < b.val ∧ (σ b).val < (σ a).val then d' a * d' b else 0) +
          (if a.val < b.val ∧ (σ b).val < (σ a).val ∧ (a = i ∨ b = i)
            then (if a = i then d b else d a) else 0) := fun a b ↦ by
      by_cases hab : a.val < b.val ∧ (σ b).val < (σ a).val
      · have hne : a ≠ b := fun h ↦ by subst h; omega
        by_cases ha : a = i
        · subst ha
          have hb : b ≠ a := hne.symm
          simp only [hab, true_and, true_or, ↓reduceIte, d', Function.update_self,
            Function.update_of_ne hb]
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (d b) hi)]
        · by_cases hb : b = i
          · subst hb
            simp only [hab, true_and, or_true, ha, ↓reduceIte, d', Function.update_self,
              Function.update_of_ne ha]
            rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right (d a) hi)]
          · simp [hab.1, hab.2, ha, hb, d']
      · have hna : ¬ (a.val < b.val ∧ (σ b).val < (σ a).val ∧ (a = i ∨ b = i)) :=
          fun h ↦ hab ⟨h.1, h.2.1⟩
        simp only [hab, hna, ↓reduceIte, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Fintype.sum_prod_type']
    have hpart : ∀ p : ZMod ℓ × ZMod ℓ,
        (if p.1.val < p.2.val ∧ (σ p.2).val < (σ p.1).val ∧ (p.1 = i ∨ p.2 = i)
          then (if p.1 = i then d p.2 else d p.1) else 0) =
        (if p.1 = i ∧ i.val < p.2.val ∧ (σ p.2).val < (σ i).val then d p.2 else 0) +
        (if p.2 = i ∧ p.1.val < i.val ∧ (σ i).val < (σ p.1).val then d p.1 else 0) :=
      fun ⟨a, b⟩ ↦ by
      dsimp only
      by_cases ha : a = i <;> by_cases hb : b = i
      · subst ha; subst hb; simp
      · subst ha; simp only [hb, or_false, false_and, ↓reduceIte, add_zero, true_and, and_true]
      · subst hb; simp only [ha, false_or, false_and, ↓reduceIte, zero_add, true_and, and_true]
      · simp [ha, hb]
    simp_rw [hpart, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have h1 : ∑ x : ZMod ℓ, ∑ y : ZMod ℓ,
        (if x = i ∧ i.val < y.val ∧ (σ y).val < (σ i).val then d y else 0) =
        ∑ j : ZMod ℓ, if i.val < j.val ∧ (σ j).val < (σ i).val then d j else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ x : ZMod ℓ, ∑ y : ZMod ℓ,
        (if y = i ∧ x.val < i.val ∧ (σ i).val < (σ x).val then d x else 0) =
        ∑ j : ZMod ℓ, if j.val < i.val ∧ (σ i).val < (σ j).val then d j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt1 : j.val < i.val
    · have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (le_of_lt hlt1)
      simp [hlt1, hnot]
    · by_cases hlt2 : i.val < j.val
      · simp [hlt1, hlt2]
      · simp [hlt1, hlt2]
  have hpre : prefixDegSum (d ∘ σ.symm) (σ i) =
      ∑ j : ZMod ℓ, if (σ j).val < (σ i).val then d j else 0 := by
    unfold prefixDegSum
    refine Fintype.sum_equiv σ.symm _ _ fun a ↦ ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hdiff, hpre]
  have hsum_mod : (∑ j : ZMod ℓ, if j.val < i.val then d j else 0) % 2 =
      (∑ j : ZMod ℓ, ((if (σ j).val < (σ i).val then d j else 0) +
        (if (j.val < i.val ∧ (σ i).val < (σ j).val) ∨
          (i.val < j.val ∧ (σ j).val < (σ i).val) then d j else 0))) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · have hval : j.val ≠ i.val := fun h ↦ hji (ZMod.val_injective ℓ h)
      have hσval : (σ j).val ≠ (σ i).val := fun h ↦ hji (σ.injective (ZMod.val_injective ℓ h))
      rcases lt_or_gt_of_ne hval with h1 | h1 <;> rcases lt_or_gt_of_ne hσval with h2 | h2
      · simp [h1, h2, Nat.not_lt.mpr (le_of_lt h1), Nat.not_lt.mpr (le_of_lt h2)]
      · simp [h1, h2, Nat.not_lt.mpr (le_of_lt h1), Nat.not_lt.mpr (le_of_lt h2)]
      · simp [h1, h2, Nat.not_lt.mpr (le_of_lt h1), Nat.not_lt.mpr (le_of_lt h2)]
        omega
      · simp [h1, h2, Nat.not_lt.mpr (le_of_lt h1), Nat.not_lt.mpr (le_of_lt h2)]
  change ((∑ j : ZMod ℓ, if j.val < i.val then d j else 0) + koszulInvCount σ d') % 2 = _
  rw [Nat.add_mod, hsum_mod, Finset.sum_add_distrib, ← Nat.add_mod]
  congr 1
  omega

/-- Permutation of `ZMod ℓ` given by left translation `x ↦ q.toAdd + x`. -/
@[expose] def cyclicShiftPerm {ℓ : ℕ} (q : CyclicGrp ℓ) : Equiv.Perm (ZMod ℓ) :=
  Equiv.addLeft (Multiplicative.toAdd q)
@[simp] theorem cyclicShiftPerm_apply {ℓ : ℕ} (q : CyclicGrp ℓ) (x : ZMod ℓ) :
    cyclicShiftPerm q x = Multiplicative.toAdd q + x := rfl
@[simp] theorem cyclicShiftPerm_one {ℓ : ℕ} : cyclicShiftPerm (1 : CyclicGrp ℓ) = 1 := by
  ext x; simp [cyclicShiftPerm]
@[simp] theorem cyclicShiftPerm_mul {ℓ : ℕ} (q₁ q₂ : CyclicGrp ℓ) :
    cyclicShiftPerm (q₁ * q₂) = cyclicShiftPerm q₁ * cyclicShiftPerm q₂ := by
  ext x; change Multiplicative.toAdd (q₁ * q₂) + x = _; rw [toAdd_mul, add_assoc]; rfl

theorem koszulSign_cyclicGen_const {ℓ : ℕ} [NeZero ℓ] (m : ℕ) :
    koszulSign (cyclicShiftPerm (cyclicGrpGen ℓ)) (fun _ ↦ m) = (-1 : ℤ) ^ ((ℓ - 1) * (m * m)) := by
  unfold koszulSign koszulInvCount
  have hcnt : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ,
      (if i.val < j.val ∧
          ((cyclicShiftPerm (cyclicGrpGen ℓ) j).val < (cyclicShiftPerm (cyclicGrpGen ℓ) i).val)
        then m * m else 0) = (ℓ - 1) * (m * m) := by
    have hℓ : 0 < ℓ := NeZero.pos ℓ
    have hstep : ∀ x : ZMod ℓ,
        (cyclicShiftPerm (cyclicGrpGen ℓ) x).val =
          if x.val + 1 = ℓ then 0 else x.val + 1 := fun x ↦ by
      change (1 + x).val = _
      rw [add_comm, ZMod.val_add]
      have hx : x.val < ℓ := ZMod.val_lt x
      by_cases h1 : ℓ = 1
      · subst h1; have hx0 : x.val = 0 := by omega
        simp [hx0, Nat.mod_one]
      · have h1val : (1 : ZMod ℓ).val = 1 := ZMod.val_one'' (by omega)
        rw [h1val]
        split_ifs with heq
        · rw [heq, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
    have hcond : ∀ i j : ZMod ℓ,
        (i.val < j.val ∧
          (cyclicShiftPerm (cyclicGrpGen ℓ) j).val < (cyclicShiftPerm (cyclicGrpGen ℓ) i).val) ↔
        (i.val < ℓ - 1 ∧ j.val = ℓ - 1) := fun i j ↦ by
      rw [hstep i, hstep j]
      have _hi : i.val < ℓ := ZMod.val_lt i
      have hj : j.val < ℓ := ZMod.val_lt j
      split_ifs <;> omega
    simp_rw [hcond]
    have hsum1 : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ,
        (if i.val < ℓ - 1 ∧ j.val = ℓ - 1 then m * m else 0) =
        ∑ i : ZMod ℓ, if i.val < ℓ - 1 then m * m else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < ℓ - 1
      · simp only [hi, true_and]
        let top : ZMod ℓ := ((ℓ - 1 : ℕ) : ZMod ℓ)
        have htop : top.val = ℓ - 1 := by
          dsimp only [top]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [Finset.sum_eq_single top]
        · simp [htop]
        · intro j _ hne
          have hj : j.val ≠ ℓ - 1 := fun h ↦ hne (ZMod.val_injective ℓ (h.trans htop.symm))
          simp [hj]
        · intro h; exact absurd (Finset.mem_univ top) h
      · simp [hi]
    rw [hsum1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun i : ZMod ℓ ↦ i.val < ℓ - 1).card = ℓ - 1 := by
      have hbi : Finset.card (Finset.univ.filter fun i : ZMod ℓ ↦ i.val < ℓ - 1) =
          Finset.card (Finset.univ.filter fun x : Fin ℓ ↦ x.val < ℓ - 1) := by
        refine Finset.card_bij (fun i _ ↦ (⟨i.val, ZMod.val_lt i⟩ : Fin ℓ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro a _ b _ h
          exact ZMod.val_injective ℓ (congrArg Fin.val h)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨(x.val : ZMod ℓ), ?_, Fin.ext (ZMod.val_natCast_of_lt x.isLt)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt x.isLt]
          exact hx
      rw [hbi]
      have hfin : (Finset.univ.filter fun x : Fin ℓ ↦ x.val < ℓ - 1) =
          Finset.univ.erase ⟨ℓ - 1, by omega⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        have hx : x.val < ℓ := x.isLt
        omega
      rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact hcard
  rw [hcnt]

theorem koszulSign_cyclicGen_const_zmod {ℓ : ℕ} [Fact ℓ.Prime] (m : ℕ) :
    (koszulSign (cyclicShiftPerm (cyclicGrpGen ℓ)) (fun _ ↦ m) : ZMod ℓ) = 1 := by
  rw [koszulSign_cyclicGen_const]
  push_cast
  rcases (Fact.out : ℓ.Prime).eq_two_or_odd with rfl | hodd
  · have hneg : (-1 : ZMod 2) = 1 := rfl
    rw [hneg, one_pow]
  · have hev : Even ((ℓ - 1) * (m * m)) :=
      (Nat.Prime.even_sub_one Fact.out (by omega)).mul_right _
    exact hev.neg_one_pow

end WreathGroupAndKoszul

/-! ### 2. Free-Basis Chain Complexes and `ℓ`-Fold Tensor Powers -/

section BasisComplexes

/-- A nonnegatively graded chain complex over `k` with explicit degreewise bases `B n`. -/
structure BasisComplex (k : Type) [CommRing k] where
  /-- Basis type in homological degree `n`. -/
  B : ℕ → Type
  /-- Boundary map on degree-`(n + 1)` basis elements. -/
  diff : ∀ n, B (n + 1) → (B n →₀ k)
  /-- Differential squares to zero: `∂_n (∂_{n+1} x) = 0`. -/
  diff_diff : ∀ n (x : B (n + 2)), (diff (n + 1) x).sum (fun y c ↦ c • diff n y) = 0

variable {k : Type} [CommRing k]

theorem finsupp_sum_eval {ι α M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → α →₀ M)
    (y : α) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y :=
  map_sum (Finsupp.applyAddHom y) f s

theorem linearCombination_single_one {α : Type*} (z : α →₀ k) :
    Finsupp.linearCombination k (fun x : α ↦ Finsupp.single x (1 : k)) z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c => rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Linear extension of `C.diff n` to `B (n + 1) →₀ k →ₗ[k] B n →₀ k`. -/
@[expose] def BasisComplex.diffLin (C : BasisComplex k) (n : ℕ) :
    (C.B (n + 1) →₀ k) →ₗ[k] (C.B n →₀ k) := Finsupp.linearCombination k (C.diff n)
theorem BasisComplex.diffLin_eq (C : BasisComplex k) (n : ℕ) :
    C.diffLin n = Finsupp.linearCombination k (C.diff n) := rfl
@[simp] theorem BasisComplex.diffLin_single (C : BasisComplex k) (n : ℕ) (x : C.B (n + 1)) (c : k) :
    C.diffLin n (Finsupp.single x c) = c • C.diff n x := Finsupp.linearCombination_single k c x
@[simp] theorem BasisComplex.diffLin_diff (C : BasisComplex k) (n : ℕ) (x : C.B (n + 2)) :
    C.diffLin n (C.diff (n + 1) x) = 0 := by
  simpa [BasisComplex.diffLin, Finsupp.linearCombination_apply] using C.diff_diff n x
@[simp] theorem BasisComplex.diffLin_comp (C : BasisComplex k) (n : ℕ) (z : C.B (n + 2) →₀ k) :
    C.diffLin n (C.diffLin (n + 1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp | add u v hu hv => simp [hu, hv] | single x c => simp
/-- Chain map between `BasisComplex` objects. -/
structure BasisHom (C D : BasisComplex k) where
  /-- Image of each degree-`n` basis element. -/
  map : ∀ n, C.B n → (D.B n →₀ k)
  /-- Commutation with differentials. -/
  comm : ∀ n (x : C.B (n + 1)),
    D.diffLin n (map (n + 1) x) = (Finsupp.linearCombination k (map n)) (C.diff n x)
/-- Linear extension of `f : BasisHom C D` in degree `n`. -/
@[expose] def BasisHom.toLin {C D : BasisComplex k} (f : BasisHom C D) (n : ℕ) :
    (C.B n →₀ k) →ₗ[k] (D.B n →₀ k) := Finsupp.linearCombination k (f.map n)
theorem BasisHom.toLin_eq {C D : BasisComplex k} (f : BasisHom C D) (n : ℕ) :
    f.toLin n = Finsupp.linearCombination k (f.map n) := rfl
@[simp] theorem BasisHom.toLin_single {C D : BasisComplex k} (f : BasisHom C D) (n : ℕ)
    (x : C.B n) (c : k) : f.toLin n (Finsupp.single x c) = c • f.map n x :=
  Finsupp.linearCombination_single k c x
theorem BasisHom.diffLin_toLin {C D : BasisComplex k} (f : BasisHom C D) (n : ℕ)
    (z : C.B (n + 1) →₀ k) : D.diffLin n (f.toLin (n + 1) z) = f.toLin n (C.diffLin n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp | add u v hu hv => simp [hu, hv] | single x c => simp [f.comm n x, BasisHom.toLin]
/-- Identity `BasisHom`. -/
@[expose] def BasisHom.id (C : BasisComplex k) : BasisHom C C where
  map _ x := Finsupp.single x 1
  comm n x := by rw [BasisComplex.diffLin_single, one_smul, linearCombination_single_one]
/-- Composition of `BasisHom`s. -/
@[expose] def BasisHom.comp {C D E : BasisComplex k} (g : BasisHom D E) (f : BasisHom C D) :
    BasisHom C E where
  map n x := g.toLin n (f.map n x)
  comm n x := by
    rw [g.diffLin_toLin, f.comm]; change g.toLin n ((f.toLin n) (C.diff n x)) = _
    induction C.diff n x using Finsupp.induction_linear with
    | zero => simp | add u v hu hv => simp [hu, hv] | single y c => simp [BasisHom.toLin]
/-- Augmented contracting homotopy on a `BasisComplex k`. -/
structure BasisContraction (C : BasisComplex k) where
  /-- Augmentation `ε : C_0 → k`. -/
  aug : C.B 0 → k
  /-- Basepoint `η : C_0`. -/
  unit : C.B 0
  /-- `ε(η) = 1`. -/
  aug_unit : aug unit = 1
  /-- `ε ∘ ∂_0 = 0`. -/
  aug_diff : ∀ x : C.B 1, (C.diff 0 x).sum (fun y c ↦ c * aug y) = 0
  /-- Contracting homotopy `s_n : C_n → C_{n+1}`. -/
  homotopy : ∀ n, C.B n → (C.B (n + 1) →₀ k)
  /-- `∂_0(s_0 x) = x - ε(x) η`. -/
  contract_zero : ∀ x : C.B 0,
    C.diffLin 0 (homotopy 0 x) = Finsupp.single x 1 - Finsupp.single unit (aug x)
  /-- `∂_{n+1}(s_{n+1} x) + s_n(∂_n x) = x`. -/
  contract_succ : ∀ n (x : C.B (n + 1)),
    C.diffLin (n + 1) (homotopy (n + 1) x) +
      (Finsupp.linearCombination k (homotopy n)) (C.diff n x) = Finsupp.single x 1
/-- Linear extension of `s.aug`. -/
@[expose] def BasisContraction.augLin {C : BasisComplex k} (s : BasisContraction C) :
    (C.B 0 →₀ k) →ₗ[k] k := Finsupp.linearCombination k s.aug
theorem BasisContraction.augLin_eq {C : BasisComplex k} (s : BasisContraction C) :
    s.augLin = Finsupp.linearCombination k s.aug := rfl
@[simp] theorem BasisContraction.augLin_single {C : BasisComplex k} (s : BasisContraction C)
    (x : C.B 0) (c : k) : s.augLin (Finsupp.single x c) = c * s.aug x := by
  simp [BasisContraction.augLin]
@[simp] theorem BasisContraction.augLin_diffLin {C : BasisComplex k} (s : BasisContraction C)
    (z : C.B 1 →₀ k) : s.augLin (C.diffLin 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [BasisComplex.diffLin_single, map_smul, smul_eq_mul]
    have h0 : s.augLin (C.diff 0 x) = 0 := by
      simpa [BasisContraction.augLin, Finsupp.linearCombination_apply] using s.aug_diff x
    rw [h0, mul_zero]
/-- Linear extension of `s.homotopy n`. -/
@[expose] def BasisContraction.homLin {C : BasisComplex k} (s : BasisContraction C) (n : ℕ) :
    (C.B n →₀ k) →ₗ[k] (C.B (n + 1) →₀ k) := Finsupp.linearCombination k (s.homotopy n)
theorem BasisContraction.homLin_eq {C : BasisComplex k} (s : BasisContraction C) (n : ℕ) :
    s.homLin n = Finsupp.linearCombination k (s.homotopy n) := rfl
@[simp] theorem BasisContraction.homLin_single {C : BasisComplex k} (s : BasisContraction C)
    (n : ℕ) (x : C.B n) (c : k) : s.homLin n (Finsupp.single x c) = c • s.homotopy n x :=
  Finsupp.linearCombination_single k c x
theorem BasisContraction.diffLin_homLin_zero {C : BasisComplex k} (s : BasisContraction C)
    (z : C.B 0 →₀ k) :
    C.diffLin 0 (s.homLin 0 z) = z - Finsupp.single s.unit (s.augLin z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp | add u v hu hv => simp only [map_add, hu, hv, Finsupp.single_add]; abel
  | single x c =>
    rw [s.homLin_single, map_smul, s.contract_zero, smul_sub, Finsupp.smul_single,
      Finsupp.smul_single, s.augLin_single, smul_eq_mul, mul_one, smul_eq_mul]
theorem BasisContraction.diffLin_homLin_succ {C : BasisComplex k} (s : BasisContraction C) (n : ℕ)
    (z : C.B (n + 1) →₀ k) :
    C.diffLin (n + 1) (s.homLin (n + 1) z) + s.homLin n (C.diffLin n z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add]
    have : C.diffLin (n + 1) (s.homLin (n + 1) u) + C.diffLin (n + 1) (s.homLin (n + 1) v) +
        (s.homLin n (C.diffLin n u) + s.homLin n (C.diffLin n v)) =
        (C.diffLin (n + 1) (s.homLin (n + 1) u) + s.homLin n (C.diffLin n u)) +
        (C.diffLin (n + 1) (s.homLin (n + 1) v) + s.homLin n (C.diffLin n v)) := by abel
    rw [this, hu, hv]
  | single x c =>
    rw [s.homLin_single, C.diffLin_single, map_smul, map_smul, ← smul_add]
    change c • (C.diffLin (n + 1) (s.homotopy (n + 1) x) +
      Finsupp.linearCombination k (s.homotopy n) (C.diff n x)) = _
    rw [s.contract_succ, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- Basis cell for the `ℓ`-fold tensor power of a graded family `B : ℕ → Type` in total degree
`n`: a non-dependent function `ZMod ℓ → Σ d, B d` whose degrees sum to `n`. -/
@[ext] structure PowCell (B : ℕ → Type) (ℓ n : ℕ) [NeZero ℓ] where
  /-- Coordinate degrees and basis elements. -/
  val : ZMod ℓ → Σ d : ℕ, B d
  /-- Sum of coordinate degrees equals `n`. -/
  sum_deg : ∑ i : ZMod ℓ, (val i).1 = n
/-- Degree profile `ZMod ℓ → ℕ` of a `PowCell`. -/
abbrev PowCell.deg {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (x : PowCell B ℓ n) : ZMod ℓ → ℕ :=
  fun i ↦ (x.val i).1
@[simp] theorem PowCell.deg_apply {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (x : PowCell B ℓ n)
    (i : ZMod ℓ) : x.deg i = (x.val i).1 := rfl
/-- Update coordinate `i` of a `PowCell`. -/
@[expose] def PowCell.update {B : ℕ → Type} {ℓ n n' : ℕ} [NeZero ℓ] (x : PowCell B ℓ n)
    (i : ZMod ℓ) (v : Σ d : ℕ, B d)
    (h : ∑ j : ZMod ℓ, (Function.update x.val i v j).1 = n') : PowCell B ℓ n' :=
  ⟨Function.update x.val i v, h⟩
@[simp] theorem PowCell.update_val {B : ℕ → Type} {ℓ n n' : ℕ} [NeZero ℓ] (x : PowCell B ℓ n)
    (i : ZMod ℓ) (v : Σ d : ℕ, B d) (h : ∑ j : ZMod ℓ, (Function.update x.val i v j).1 = n') :
    (x.update i v h).val = Function.update x.val i v := rfl
/-- Permute coordinates of a `PowCell` by `σ : Equiv.Perm (ZMod ℓ)`:
`(x.shift σ)_i = x_{σ⁻¹ i}`. -/
@[expose] def PowCell.shift {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ))
    (x : PowCell B ℓ n) : PowCell B ℓ n where
  val i := x.val (σ⁻¹ i)
  sum_deg := (Equiv.sum_comp σ⁻¹ fun i ↦ (x.val i).1).trans x.sum_deg
@[simp] theorem PowCell.shift_val {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (σ : Equiv.Perm (ZMod ℓ))
    (x : PowCell B ℓ n) (i : ZMod ℓ) : (x.shift σ).val i = x.val (σ⁻¹ i) := rfl
@[simp] theorem PowCell.shift_one {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (x : PowCell B ℓ n) :
    x.shift 1 = x := PowCell.ext (funext fun _ ↦ rfl)
theorem PowCell.shift_mul {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (τ σ : Equiv.Perm (ZMod ℓ))
    (x : PowCell B ℓ n) : x.shift (τ * σ) = (x.shift σ).shift τ :=
  PowCell.ext (funext fun i ↦ by simp [PowCell.shift])
/-- Multilinear `ℓ`-fold tensor of degree-`deg i` chains `u i : B (deg i) →₀ k`. -/
@[expose] def powTensor {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) : PowCell B ℓ n →₀ k :=
  ∑ f ∈ Fintype.piFinset (fun i : ZMod ℓ ↦ (u i).support),
    Finsupp.single ⟨fun i ↦ ⟨deg i, f i⟩, hsum⟩ (∏ i : ZMod ℓ, u i (f i))
theorem powTensor_eq {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ] (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) :
    powTensor deg hsum u = ∑ f ∈ Fintype.piFinset (fun i : ZMod ℓ ↦ (u i).support),
      Finsupp.single ⟨fun i ↦ ⟨deg i, f i⟩, hsum⟩ (∏ i : ZMod ℓ, u i (f i)) := rfl

theorem powTensor_apply {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (y : PowCell B ℓ n) :
    powTensor deg hsum u y =
      if hy : ∀ i : ZMod ℓ, (y.val i).1 = deg i then
        ∏ i : ZMod ℓ, u i ((hy i) ▸ (y.val i).2)
      else 0 := by
  classical
  unfold powTensor
  rw [finsupp_sum_eval]
  by_cases hy : ∀ i : ZMod ℓ, (y.val i).1 = deg i
  · rw [dite_eq_left hy]
    let f₀ : ∀ i : ZMod ℓ, B (deg i) := fun i ↦ (hy i) ▸ (y.val i).2
    have hy_eq : (⟨fun i ↦ ⟨deg i, f₀ i⟩, hsum⟩ : PowCell B ℓ n) = y := by
      apply PowCell.ext; funext i
      exact Sigma.ext (hy i).symm (eqRec_heq _ _)
    by_cases hmem : f₀ ∈ Fintype.piFinset (fun i : ZMod ℓ ↦ (u i).support)
    · rw [Finset.sum_eq_single f₀]
      · rw [hy_eq, Finsupp.single_eq_same]
      · intro f _ hne
        rw [Finsupp.single_eq_of_ne]
        intro heq
        apply hne
        funext i
        have h1 : (⟨deg i, f₀ i⟩ : Σ d, B d) = ⟨deg i, f i⟩ :=
          congrArg (fun z : PowCell B ℓ n ↦ z.val i) (hy_eq.trans heq)
        exact (eq_of_heq (Sigma.mk.inj_iff.mp h1).2).symm
      · intro h; exact absurd hmem h
    · rw [Fintype.mem_piFinset] at hmem
      push Not at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      rw [Finsupp.notMem_support_iff] at hi₀
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      rw [Finsupp.single_eq_of_ne]
      intro heq
      have hf_eq : f = f₀ := by
        funext i
        have h1 : (⟨deg i, f₀ i⟩ : Σ d, B d) = ⟨deg i, f i⟩ :=
          congrArg (fun z : PowCell B ℓ n ↦ z.val i) (hy_eq.trans heq)
        exact (eq_of_heq (Sigma.mk.inj_iff.mp h1).2).symm
      subst hf_eq
      exact absurd ((Fintype.mem_piFinset.mp hf) i₀) (Finsupp.notMem_support_iff.mpr hi₀)
  · rw [dite_eq_right hy]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [Finsupp.single_eq_of_ne]
    intro heq
    apply hy
    intro i
    exact congrArg (fun z : PowCell B ℓ n ↦ (z.val i).1) heq

theorem powTensor_single {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (b : ∀ i : ZMod ℓ, B (deg i)) (c : ZMod ℓ → k) :
    powTensor deg hsum (fun i ↦ Finsupp.single (b i) (c i)) =
      Finsupp.single ⟨fun i ↦ ⟨deg i, b i⟩, hsum⟩ (∏ i : ZMod ℓ, c i) := by
  classical
  ext y
  rw [powTensor_apply]
  by_cases heq : (⟨fun i ↦ ⟨deg i, b i⟩, hsum⟩ : PowCell B ℓ n) = y
  · subst heq
    rw [dite_eq_left (fun _ ↦ rfl), Finsupp.single_eq_same]
    exact Finset.prod_congr rfl fun i _ ↦ Finsupp.single_eq_same
  · rw [Finsupp.single_eq_of_ne (Ne.symm heq)]
    split_ifs with hy
    · have hne : ∃ i, b i ≠ (hy i) ▸ (y.val i).2 := by
        by_contra hall
        push Not at hall
        apply heq
        apply PowCell.ext; funext i
        exact Sigma.ext (hy i).symm ((heq_of_eq (hall i)).trans (eqRec_heq _ _))
      obtain ⟨i₀, hi₀⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Finsupp.single_eq_of_ne (Ne.symm hi₀))
    · rfl

theorem powTensor_update_zero {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (i₀ : ZMod ℓ) (h0 : u i₀ = 0) :
    powTensor deg hsum u = 0 := by
  ext y
  rw [powTensor_apply, Finsupp.zero_apply]
  split_ifs with hy
  · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h0])
  · rfl

theorem powTensor_update_add {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (i₀ : ZMod ℓ) (v₁ v₂ : B (deg i₀) →₀ k) :
    powTensor deg hsum (Function.update u i₀ (v₁ + v₂)) =
      powTensor deg hsum (Function.update u i₀ v₁) +
        powTensor deg hsum (Function.update u i₀ v₂) := by
  classical
  ext y
  rw [Finsupp.add_apply, powTensor_apply, powTensor_apply, powTensor_apply]
  split_ifs with hy
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self, Finsupp.add_apply]
    have heq : ∀ w : B (deg i₀) →₀ k,
        ∏ i ∈ Finset.univ.erase i₀, (Function.update u i₀ w i) ((hy i) ▸ (y.val i).2) =
          ∏ i ∈ Finset.univ.erase i₀, u i ((hy i) ▸ (y.val i).2) := fun w ↦
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [heq (v₁ + v₂), heq v₁, heq v₂, add_mul]
  · simp

theorem powTensor_update_smul {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (deg : ZMod ℓ → ℕ) (hsum : ∑ i, deg i = n)
    (u : ∀ i : ZMod ℓ, B (deg i) →₀ k) (i₀ : ZMod ℓ) (c : k) (v : B (deg i₀) →₀ k) :
    powTensor deg hsum (Function.update u i₀ (c • v)) =
      c • powTensor deg hsum (Function.update u i₀ v) := by
  classical
  ext y
  rw [Finsupp.smul_apply, powTensor_apply, powTensor_apply, smul_eq_mul]
  split_ifs with hy
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self, Finsupp.smul_apply, smul_eq_mul]
    have heq : ∀ w : B (deg i₀) →₀ k,
        ∏ i ∈ Finset.univ.erase i₀, (Function.update u i₀ w i) ((hy i) ▸ (y.val i).2) =
          ∏ i ∈ Finset.univ.erase i₀, u i ((hy i) ▸ (y.val i).2) := fun w ↦
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [heq (c • v), heq v, mul_assoc]
  · simp

/-- Update coordinate `i₀` of `x : PowCell B ℓ n` by a chain `u : B m →₀ k`. -/
@[expose] def powReplace {B : ℕ → Type} {ℓ n m n' : ℕ} [NeZero ℓ]
    (x : PowCell B ℓ n) (i₀ : ZMod ℓ) (u : B m →₀ k)
    (hsum : ∑ i : ZMod ℓ, Function.update x.deg i₀ m i = n') : PowCell B ℓ n' →₀ k :=
  u.sum fun b c ↦
    Finsupp.single (x.update i₀ ⟨m, b⟩ (by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj, PowCell.deg])) c
theorem powReplace_eq {B : ℕ → Type} {ℓ n m n' : ℕ} [NeZero ℓ] (x : PowCell B ℓ n) (i₀ : ZMod ℓ)
    (u : B m →₀ k) (hsum : ∑ i : ZMod ℓ, Function.update x.deg i₀ m i = n') :
    powReplace x i₀ u hsum = u.sum fun b c ↦ Finsupp.single (x.update i₀ ⟨m, b⟩ (by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj, PowCell.deg])) c := rfl

private lemma cast_finsupp_apply {B : ℕ → Type} {a b : ℕ} (h : a = b) (u : B b →₀ k) (v : B a) :
    ((h.symm ▸ u : B a →₀ k)) v = u (h ▸ v) := by
  subst h; rfl

theorem powReplace_eq_powTensor {B : ℕ → Type} {ℓ n m n' : ℕ} [NeZero ℓ]
    (x : PowCell B ℓ n) (i₀ : ZMod ℓ) (u : B m →₀ k)
    (hsum : ∑ i : ZMod ℓ, Function.update x.deg i₀ m i = n') :
    powReplace x i₀ u hsum =
      powTensor (Function.update x.deg i₀ m) hsum (fun i ↦
        if hi : i = i₀ then
          ((by subst hi; simp : Function.update x.deg i₀ m i = m).symm ▸ u)
        else (by simp [hi] : Function.update x.deg i₀ m i = x.deg i).symm ▸
          Finsupp.single (x.val i).2 (1 : k)) := by
  classical
  ext y
  unfold powReplace
  rw [Finsupp.sum, finsupp_sum_eval, powTensor_apply]
  by_cases hy : ∀ i : ZMod ℓ, (y.val i).1 = Function.update x.deg i₀ m i
  · rw [dite_eq_left hy]
    by_cases hrest : ∀ i : ZMod ℓ, i ≠ i₀ → y.val i = x.val i
    · have hyi : (y.val i₀).1 = m := by simpa using hy i₀
      let b₀ : B m := hyi ▸ (y.val i₀).2
      have hupd_eq : x.update i₀ ⟨m, b₀⟩ (by
          refine Eq.trans ?_ hsum
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj, PowCell.deg]) = y := by
        apply PowCell.ext; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [PowCell.update, Function.update_self, b₀]
          exact Sigma.ext hyi.symm (eqRec_heq _ _)
        · simp only [PowCell.update, Function.update_of_ne hi, hrest i hi]
      have hLHS : ∑ b ∈ u.support,
            Finsupp.single (x.update i₀ ⟨m, b⟩ (by
              refine Eq.trans ?_ hsum
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj, PowCell.deg])) (u b) y = u b₀ := by
        rcases Classical.em (b₀ ∈ u.support) with hmem | hmem
        · rw [Finset.sum_eq_single b₀]
          · rw [hupd_eq, Finsupp.single_eq_same]
          · intro b _ hne
            rw [Finsupp.single_eq_of_ne]
            intro heq
            have h1 := congrArg (fun z : PowCell B ℓ n' ↦ z.val i₀) (hupd_eq.trans heq)
            simp only [PowCell.update, Function.update_self] at h1
            exact hne (eq_of_heq (Sigma.mk.inj_iff.mp h1).2).symm
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [Finsupp.single_eq_of_ne]
          intro heq
          have h1 := congrArg (fun z : PowCell B ℓ n' ↦ z.val i₀) (hupd_eq.trans heq)
          simp only [PowCell.update, Function.update_self] at h1
          have hbb : b₀ = b := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          exact hmem (hbb ▸ hb)
      rw [hLHS, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hprod1 : ∏ i ∈ Finset.univ.erase i₀,
          (if hi : i = i₀ then
              ((by subst hi; simp : Function.update x.deg i₀ m i = m).symm ▸ u)
            else (Function.update_of_ne hi m x.deg).symm ▸
              Finsupp.single (x.val i).2 (1 : k)) ((hy i) ▸ (y.val i).2) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp only [hne, ↓reduceDIte]
        rw [cast_finsupp_apply (Function.update_of_ne hne m x.deg)]
        have hval := hrest i hne
        have h2 : ((Function.update_of_ne hne m x.deg :
            Function.update x.deg i₀ m i = (x.val i).1) ▸
            ((hy i) ▸ (y.val i).2)) = (x.val i).2 :=
          eq_of_heq ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans
            (Sigma.mk.inj_iff.mp hval).2))
        rw [h2, Finsupp.single_eq_same]
      rw [hprod1, mul_one]; simp only [↓reduceDIte]
      rw [cast_finsupp_apply (by simp : Function.update x.deg i₀ m i₀ = m)]
      congr 1
      exact eq_of_heq ((eqRec_heq _ _).trans
        ((eqRec_heq _ _).symm.trans (eqRec_heq _ _).symm))
    · push Not at hrest
      obtain ⟨i₁, hi₁, hne⟩ := hrest
      have hLHS : ∑ b ∈ u.support,
            Finsupp.single (x.update (n' := n') i₀ ⟨m, b⟩ (by
              refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj, PowCell.deg])) (u b) y = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Finsupp.single_eq_of_ne]
        intro heq
        have h1 := congrArg (fun z : PowCell B ℓ n' ↦ z.val i₁) heq
        simp only [PowCell.update, Function.update_of_ne hi₁] at h1
        exact hne h1
      rw [hLHS]; symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
      simp only [hi₁, ↓reduceDIte]
      rw [cast_finsupp_apply (Function.update_of_ne hi₁ m x.deg)]
      refine Finsupp.single_eq_of_ne ?_
      intro heq
      apply hne
      have hd : (y.val i₁).1 = (x.val i₁).1 := (hy i₁).trans (by simp [hi₁, PowCell.deg])
      exact Sigma.ext hd ((eqRec_heq _ _).symm.trans ((eqRec_heq _ _).symm.trans
        (heq_of_eq heq)))
  · rw [dite_eq_right hy]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finsupp.single_eq_of_ne]
    intro heq
    apply hy
    intro i
    have h1 := congrArg (fun z : PowCell B ℓ n' ↦ (z.val i).1) heq
    by_cases hi : i = i₀
    · subst hi; simpa [PowCell.update] using h1
    · simpa [PowCell.update, hi, PowCell.deg] using h1

theorem sum_update_deg_sub_one {B : ℕ → Type} {ℓ n : ℕ} [NeZero ℓ]
    (x : PowCell B ℓ (n + 1)) (i : ZMod ℓ) (hi : 0 < (x.val i).1) :
    ∑ j : ZMod ℓ, Function.update x.deg i ((x.val i).1 - 1) j = n := by
  have h1 : ∑ j : ZMod ℓ, Function.update x.deg i ((x.val i).1 - 1) j + 1 =
      ∑ j : ZMod ℓ, x.deg j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have he : ∑ j ∈ Finset.univ.erase i, Function.update x.deg i ((x.val i).1 - 1) j =
        ∑ j ∈ Finset.univ.erase i, x.deg j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [he]
    change ((x.val i).1 - 1) + _ + 1 = (x.val i).1 + _
    omega
  have hx : ∑ j : ZMod ℓ, x.deg j = n + 1 := x.sum_deg
  omega

/-- Differential on the `ℓ`-fold tensor power of a `BasisComplex k`. -/
@[expose] def BasisComplex.powDiff (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell C.B ℓ (n + 1)) : PowCell C.B ℓ n →₀ k :=
  ∑ i : ZMod ℓ,
    if hi : 0 < (x.val i).1 then
      ((-1 : ℤ) ^ prefixDegSum x.deg i) •
        powReplace x i (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
          (sum_update_deg_sub_one x i hi)
    else 0
theorem BasisComplex.powDiff_eq (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell C.B ℓ (n + 1)) :
    C.powDiff ℓ n x = ∑ i : ZMod ℓ, if hi : 0 < (x.val i).1 then
      ((-1 : ℤ) ^ prefixDegSum x.deg i) •
        powReplace x i (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
          (sum_update_deg_sub_one x i hi) else 0 := rfl

theorem BasisComplex.powDiff_powDiff (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (x : PowCell C.B ℓ (n + 2)) :
    (C.powDiff ℓ (n + 1) x).sum (fun y c ↦ c • C.powDiff ℓ n y) = 0 := by
  classical
  let L : (PowCell C.B ℓ (n + 1) →₀ k) →ₗ[k] (PowCell C.B ℓ n →₀ k) :=
    Finsupp.linearCombination k (C.powDiff ℓ n)
  change L (C.powDiff ℓ (n + 1) x) = 0
  unfold BasisComplex.powDiff
  rw [map_sum]
  let term : ZMod ℓ → ZMod ℓ → (PowCell C.B ℓ n →₀ k) := fun i j ↦
    if hi : 0 < (x.val i).1 then
      ((-1 : ℤ) ^ prefixDegSum x.deg i) •
        (powReplace x i (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
          (sum_update_deg_sub_one x i hi)).sum fun y c ↦
          c • if hj : 0 < (y.val j).1 then
            ((-1 : ℤ) ^ prefixDegSum y.deg j) •
              powReplace y j (C.diff ((y.val j).1 - 1) ((Nat.sub_add_cancel hj).symm ▸ (y.val j).2))
                (sum_update_deg_sub_one y j hj)
          else 0
    else 0
  have hsum : ∑ i : ZMod ℓ, L (if hi : 0 < (x.val i).1 then
      ((-1 : ℤ) ^ prefixDegSum x.deg i) •
        powReplace x i (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
          (sum_update_deg_sub_one x i hi)
    else 0) = ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, term i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < (x.val i).1
    · simp only [hi, ↓reduceDIte, map_zsmul, term]
      rw [← Finset.smul_sum]
      congr 1
      dsimp only [L]
      rw [Finsupp.linearCombination_apply]
      unfold BasisComplex.powDiff
      simp_rw [Finset.smul_sum]
      rw [Finsupp.sum, Finset.sum_comm]
      rfl
    · simp [hi, term]
  rw [hsum]
  have hdiag : ∀ i : ZMod ℓ, term i i = 0 := fun i ↦ by
    dsimp only [term]
    by_cases hi : 0 < (x.val i).1
    · simp only [hi, ↓reduceDIte]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (x.val i).1 = m + 1 := ⟨(x.val i).1 - 1, by omega⟩
      cases m with
      | zero =>
        suffices h0 : (powReplace x i (C.diff ((x.val i).1 - 1)
            ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
            (sum_update_deg_sub_one x i hi)).sum (fun y c ↦
              c • if hj : 0 < (y.val i).1 then
                ((-1 : ℤ) ^ prefixDegSum y.deg i) •
                  powReplace y i (C.diff ((y.val i).1 - 1)
                    ((Nat.sub_add_cancel hj).symm ▸ (y.val i).2))
                    (sum_update_deg_sub_one y i hj)
              else 0) = 0 by rw [h0, smul_zero]
        unfold powReplace
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_smul])]
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Finsupp.sum_single_index (by simp)]
        rw [dite_eq_right (by simp [PowCell.update, hm]), smul_zero]
      | succ m =>
        suffices h0 : (powReplace x i (C.diff ((x.val i).1 - 1)
            ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
            (sum_update_deg_sub_one x i hi)).sum (fun y c ↦
              c • if hj : 0 < (y.val i).1 then
                ((-1 : ℤ) ^ prefixDegSum y.deg i) •
                  powReplace y i (C.diff ((y.val i).1 - 1)
                    ((Nat.sub_add_cancel hj).symm ▸ (y.val i).2))
                    (sum_update_deg_sub_one y i hj)
              else 0) = 0 by rw [h0, smul_zero]
        unfold powReplace
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_smul])]
        have hsum_m : ∑ j : ZMod ℓ, Function.update x.deg i m j = n := by
          have hx : ∑ j : ZMod ℓ, x.deg j = n + 2 := x.sum_deg
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx ⊢
          simp only [Function.update_self]
          have he : ∑ j ∈ Finset.univ.erase i, Function.update x.deg i m j =
              ∑ j ∈ Finset.univ.erase i, x.deg j :=
            Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [he]
          change m + _ = n
          have hx' : (x.val i).1 + _ = n + 2 := hx
          omega
        let updX : C.B ((x.val i).1 - 1) → PowCell C.B ℓ (n + 1) := fun b ↦
          x.update i ⟨(x.val i).1 - 1, b⟩ (by
            refine Eq.trans ?_ (sum_update_deg_sub_one x i hi)
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj, PowCell.deg])
        have h1 : (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
            (fun b c ↦ (Finsupp.single (updX b) c).sum fun y c' ↦
              c' • if hj : 0 < (y.val i).1 then
                ((-1 : ℤ) ^ prefixDegSum y.deg i) •
                  powReplace y i (C.diff ((y.val i).1 - 1)
                    ((Nat.sub_add_cancel hj).symm ▸ (y.val i).2))
                    (sum_update_deg_sub_one y i hj)
              else 0) =
            ((-1 : ℤ) ^ prefixDegSum x.deg i) •
              powReplace x i (C.diffLin m (C.diff (m + 1) (hm.symm ▸ (x.val i).2))) hsum_m := by
          have hpre : ∀ b, prefixDegSum (updX b).deg i = prefixDegSum x.deg i := fun b ↦ by
            unfold prefixDegSum
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i
            · subst hj; simp
            · simp [updX, PowCell.deg, PowCell.update, hj]
          have hdeg_upd : ∀ (b : C.B ((x.val i).1 - 1)), ((updX b).val i).1 = m + 1 := fun b ↦ by
            simp only [updX, PowCell.update, Function.update_self]; omega
          have hrep : ∀ (b : C.B ((x.val i).1 - 1)) (c : k),
              c • powReplace (updX b) i
                  (C.diff (((updX b).val i).1 - 1)
                    ((Nat.sub_add_cancel (by rw [hdeg_upd b]; omega :
                      0 < ((updX b).val i).1)).symm ▸ ((updX b).val i).2))
                  (sum_update_deg_sub_one (updX b) i
                    (by rw [hdeg_upd b]; omega)) =
                powReplace x i (c • C.diff m ((by omega : (x.val i).1 - 1 = m + 1) ▸ b))
                  hsum_m := fun b c ↦ by
            have hdeg_b : ((updX b).val i).1 = m + 1 := hdeg_upd b
            have hstep : ∀ (d : ℕ) (hd : d = m + 1) (v : C.B d) (hpos : 0 < d)
                (hsum_d : ∑ j : ZMod ℓ, Function.update (updX b).deg i (d - 1) j = n),
                c • powReplace (updX b) i (C.diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ v))
                    hsum_d =
                  powReplace x i (c • C.diff m (hd ▸ v)) hsum_m := by
              rintro _ rfl v _ hsum_d
              unfold powReplace
              rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
              refine Finsupp.sum_congr fun b' _ ↦ ?_
              rw [Finsupp.smul_single, smul_eq_mul]
              congr 1
              apply PowCell.ext; funext j
              by_cases hj : j = i
              · subst hj; simp [updX, PowCell.update]
              · simp [updX, PowCell.update, hj]
            have heq_v : hdeg_b ▸ ((updX b).val i).2 =
                ((by omega : (x.val i).1 - 1 = m + 1) ▸ b) := by
              refine eq_of_heq ((eqRec_heq _ _).trans ?_)
              have hu : (updX b).val i = ⟨(x.val i).1 - 1, b⟩ := by simp [updX, PowCell.update]
              exact (Sigma.mk.inj_iff.mp hu).2.trans (eqRec_heq _ _).symm
            rw [← heq_v]
            exact hstep ((updX b).val i).1 hdeg_b ((updX b).val i).2 (by rw [hdeg_b]; omega) _
          have hinner : ∀ (u : C.B (m + 1) →₀ k),
              powReplace x i (C.diffLin m u) hsum_m =
                u.sum fun b c ↦ powReplace x i (c • C.diff m b) hsum_m := fun u ↦ by
            induction u using Finsupp.induction_linear with
            | zero => simp [powReplace]
            | add u₁ u₂ hu₁ hu₂ =>
              rw [map_add, Finsupp.sum_add_index' (by simp [powReplace]) (fun b c₁ c₂ ↦ by
                unfold powReplace
                rw [add_smul, Finsupp.sum_add_index' (by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add])])]
              unfold powReplace at hu₁ hu₂ ⊢
              rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                hu₁, hu₂]
            | single b c =>
              rw [BasisComplex.diffLin_single, Finsupp.sum_single_index (by simp [powReplace])]
          rw [hinner, Finsupp.smul_sum]
          have hdiff_sum : ∀ (d : ℕ) (hd : d = m + 1 + 1) (v : C.B d) (hpos : 0 < d)
              (F₁ : C.B (d - 1) → k → PowCell C.B ℓ n →₀ k)
              (F₂ : C.B (m + 1) → k → PowCell C.B ℓ n →₀ k),
              (∀ b c, F₁ b c = F₂ ((by omega : d - 1 = m + 1) ▸ b) c) →
              (C.diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ v)).sum F₁ =
                (C.diff (m + 1) (hd ▸ v)).sum F₂ := by
            rintro _ rfl v _ F₁ F₂ hF
            refine Finsupp.sum_congr fun b _ ↦ hF b _
          refine hdiff_sum (x.val i).1 hm (x.val i).2 hi _ _ fun b c ↦ ?_
          rw [Finsupp.sum_single_index (by simp)]
          have hpos : 0 < ((updX b).val i).1 := by rw [hdeg_upd b]; omega
          rw [dite_eq_left hpos, hpre b, smul_comm c]
          congr 1
          exact hrep b c
        change ((C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum
          fun b c ↦ (Finsupp.single (updX b) c).sum fun y c' ↦
            c' • if hj : 0 < (y.val i).1 then
              ((-1 : ℤ) ^ prefixDegSum y.deg i) •
                powReplace y i (C.diff ((y.val i).1 - 1)
                  ((Nat.sub_add_cancel hj).symm ▸ (y.val i).2))
                  (sum_update_deg_sub_one y i hj)
            else 0) = 0
        rw [h1, C.diffLin_diff]
        simp [powReplace]
    · simp [hi]
  have hoff : ∀ i j : ZMod ℓ, i ≠ j → term i j + term j i = 0 := fun i j hij ↦ by
    dsimp only [term]
    by_cases hi : 0 < (x.val i).1 <;> by_cases hj : 0 < (x.val j).1
    · simp only [hi, hj, ↓reduceDIte]
      have h_expand : ∀ (a b : ZMod ℓ) (hab : a ≠ b) (ha : 0 < (x.val a).1)
          (hb : 0 < (x.val b).1),
          (powReplace x a (C.diff ((x.val a).1 - 1) ((Nat.sub_add_cancel ha).symm ▸ (x.val a).2))
            (sum_update_deg_sub_one x a ha)).sum (fun y c ↦
              c • if h' : 0 < (y.val b).1 then
                ((-1 : ℤ) ^ prefixDegSum y.deg b) •
                  powReplace y b (C.diff ((y.val b).1 - 1)
                    ((Nat.sub_add_cancel h').symm ▸ (y.val b).2))
                    (sum_update_deg_sub_one y b h')
              else 0) =
          ((-1 : ℤ) ^ (if a.val < b.val then prefixDegSum x.deg b - 1 else prefixDegSum x.deg b)) •
            (C.diff ((x.val a).1 - 1) ((Nat.sub_add_cancel ha).symm ▸ (x.val a).2)).sum fun va ca ↦
              (C.diff ((x.val b).1 - 1)
                ((Nat.sub_add_cancel hb).symm ▸ (x.val b).2)).sum fun vb cb ↦
                Finsupp.single ⟨Function.update (Function.update x.val a ⟨(x.val a).1 - 1, va⟩)
                  b ⟨(x.val b).1 - 1, vb⟩, by
                  have _hx : ∑ r : ZMod ℓ, (x.val r).1 = n + 2 := x.sum_deg
                  have hs1 := sum_update_deg_sub_one x a ha
                  have hb' : 0 < (Function.update x.val a ⟨(x.val a).1 - 1, va⟩ b).1 := by
                    simp [hab.symm, hb]
                  have hs2 := sum_update_deg_sub_one (x.update a ⟨(x.val a).1 - 1, va⟩ (by
                    refine Eq.trans ?_ hs1; refine Finset.sum_congr rfl fun r _ ↦ ?_
                    by_cases hr : r = a
                    · subst hr; simp
                    · simp [hr, PowCell.deg])) b hb'
                  refine Eq.trans ?_ hs2
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  by_cases hr : r = b
                  · subst hr; simp [PowCell.update, hab.symm]
                  · simp [PowCell.update, PowCell.deg, hr]⟩ (ca * cb) := fun a b hab ha hb ↦ by
        unfold powReplace
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_smul]),
          Finsupp.smul_sum]
        refine Finsupp.sum_congr fun va _ ↦ ?_
        rw [Finsupp.sum_single_index (by simp)]
        set x' : PowCell C.B ℓ (n + 1) := x.update a ⟨(x.val a).1 - 1, va⟩ (by
          refine Eq.trans ?_ (sum_update_deg_sub_one x a ha)
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r = a
          · subst hr; simp
          · simp [hr, PowCell.deg])
        rw [dite_eq_left (by simp [x', PowCell.update, hab.symm, hb])]
        have hpre : prefixDegSum x'.deg b =
            if a.val < b.val then prefixDegSum x.deg b - 1 else prefixDegSum x.deg b := by
          unfold prefixDegSum
          by_cases hlt : a.val < b.val
          · simp only [hlt, ↓reduceIte]
            have hsum1 : ∑ r : ZMod ℓ, (if r.val < b.val then x'.deg r else 0) + 1 =
                ∑ r : ZMod ℓ, if r.val < b.val then x.deg r else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have he : ∑ r ∈ Finset.univ.erase a, (if r.val < b.val then x'.deg r else 0) =
                  ∑ r ∈ Finset.univ.erase a, if r.val < b.val then x.deg r else 0 :=
                Finset.sum_congr rfl fun r hr ↦ by
                  simp [x', PowCell.deg, PowCell.update, Finset.ne_of_mem_erase hr]
              rw [he]
              simp only [hlt, ↓reduceIte, x', PowCell.deg, PowCell.update, Function.update_self]
              omega
            omega
          · simp only [hlt, ↓reduceIte]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hr : r = a
            · subst hr; simp [hlt]
            · simp [x', PowCell.deg, PowCell.update, hr]
        rw [hpre, smul_comm]
        congr 1
        have hval_b : x'.val b = x.val b := by simp [x', PowCell.update, hab.symm]
        have hsum_cast : ∀ (v : C.B ((x.val b).1 - 1) →₀ k)
            (hpf : ∀ vb : C.B ((x.val b).1 - 1),
              ∑ r : ZMod ℓ, (Function.update (Function.update x.val a ⟨(x.val a).1 - 1, va⟩)
                b ⟨(x.val b).1 - 1, vb⟩ r).1 = n),
            (v.sum fun vb cb ↦ Finsupp.single (⟨Function.update
              (Function.update x.val a ⟨(x.val a).1 - 1, va⟩) b ⟨(x.val b).1 - 1, vb⟩,
              hpf vb⟩ : PowCell C.B ℓ n)
              (C.diff ((x.val a).1 - 1) ((Nat.sub_add_cancel ha).symm ▸ (x.val a).2) va * cb)) =
            (C.diff ((x.val a).1 - 1) ((Nat.sub_add_cancel ha).symm ▸ (x.val a).2) va) •
              (v.sum fun vb cb ↦ Finsupp.single (⟨Function.update
                (Function.update x.val a ⟨(x.val a).1 - 1, va⟩) b ⟨(x.val b).1 - 1, vb⟩,
                hpf vb⟩ : PowCell C.B ℓ n) cb) := by
          intro v hpf
          rw [Finsupp.smul_sum]
          refine Finsupp.sum_congr fun vb _ ↦ ?_
          rw [Finsupp.smul_single, smul_eq_mul]
        rw [hsum_cast]
        congr 1
        have hb' : 0 < (x'.val b).1 := by simp [x', PowCell.update, hab.symm, hb]
        have hv_eq : ∀ (s₁ s₂ : (d : ℕ) × C.B d) (_hs : s₁ = s₂)
            (h₁ : 0 < s₁.1) (h₂ : 0 < s₂.1)
            (f₁ : C.B (s₁.1 - 1) → PowCell C.B ℓ n) (f₂ : C.B (s₂.1 - 1) → PowCell C.B ℓ n),
            (∀ v₁ v₂, HEq v₁ v₂ → f₁ v₁ = f₂ v₂) →
            (C.diff (s₁.1 - 1) ((Nat.sub_add_cancel h₁).symm ▸ s₁.2)).sum
              (fun v c ↦ Finsupp.single (f₁ v) c) =
            (C.diff (s₂.1 - 1) ((Nat.sub_add_cancel h₂).symm ▸ s₂.2)).sum
              (fun v c ↦ Finsupp.single (f₂ v) c) := by
          rintro _ _ rfl _ _ f₁ f₂ hf
          refine Finsupp.sum_congr fun v _ ↦ by rw [hf v v HEq.rfl]
        refine hv_eq (x'.val b) (x.val b) hval_b hb' hb _ _ fun v₁ v₂ hv ↦ ?_
        apply PowCell.ext; funext r
        by_cases hr : r = b
        · subst hr; simp only [PowCell.update, Function.update_self]
          exact Sigma.ext (congrArg (fun s : (d : ℕ) × C.B d ↦ s.1 - 1) hval_b) hv
        · simp [x', PowCell.update, hr]
      rw [h_expand i j hij hi hj, h_expand j i hij.symm hj hi, smul_smul, smul_smul,
        ← pow_add, ← pow_add]
      have hsum2 : ∀ (a b : ZMod ℓ) (_hab : a ≠ b) (_ha : 0 < (x.val a).1) (_hb : 0 < (x.val b).1)
          (va : C.B ((x.val a).1 - 1)) (vb : C.B ((x.val b).1 - 1)),
          ∑ r : ZMod ℓ, (Function.update (Function.update x.val a ⟨(x.val a).1 - 1, va⟩)
            b ⟨(x.val b).1 - 1, vb⟩ r).1 = n := fun a b hab ha hb va vb ↦ by
        have hx := x.sum_deg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at hx ⊢
        have he : ∑ r ∈ (Finset.univ.erase a).erase b,
            (Function.update (Function.update x.val a ⟨(x.val a).1 - 1, va⟩)
              b ⟨(x.val b).1 - 1, vb⟩ r).1 =
            ∑ r ∈ (Finset.univ.erase a).erase b, (x.val r).1 :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hrb : r ≠ b := Finset.ne_of_mem_erase hr
            have hra : r ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [hrb, hra]
        rw [he, Function.update_of_ne hab, Function.update_self, Function.update_self]
        change (x.val a).1 - 1 + ((x.val b).1 - 1 + _) = n
        omega
      have hcomm_sum :
          (C.diff ((x.val j).1 - 1) ((Nat.sub_add_cancel hj).symm ▸ (x.val j).2)).sum (fun vb cb ↦
            (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum fun va ca ↦
              Finsupp.single (⟨Function.update (Function.update x.val j ⟨(x.val j).1 - 1, vb⟩)
                i ⟨(x.val i).1 - 1, va⟩, hsum2 j i hij.symm hj hi vb va⟩ : PowCell C.B ℓ n)
                (cb * ca)) =
          (C.diff ((x.val i).1 - 1) ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2)).sum (fun va ca ↦
            (C.diff ((x.val j).1 - 1) ((Nat.sub_add_cancel hj).symm ▸ (x.val j).2)).sum fun vb cb ↦
              Finsupp.single (⟨Function.update (Function.update x.val i ⟨(x.val i).1 - 1, va⟩)
                j ⟨(x.val j).1 - 1, vb⟩, hsum2 i j hij hi hj va vb⟩ : PowCell C.B ℓ n)
                (ca * cb)) := by
        rw [Finsupp.sum_comm]
        refine Finsupp.sum_congr fun va _ ↦ Finsupp.sum_congr fun vb _ ↦ ?_
        rw [mul_comm]
        congr 1
        exact PowCell.ext (Function.update_comm hij.symm _ _ x.val)
      rw [hcomm_sum, ← add_smul]
      have hsign : (-1 : ℤ) ^ (prefixDegSum x.deg i +
          if i.val < j.val then prefixDegSum x.deg j - 1 else prefixDegSum x.deg j) +
        (-1 : ℤ) ^ (prefixDegSum x.deg j +
          if j.val < i.val then prefixDegSum x.deg i - 1 else prefixDegSum x.deg i) = 0 := by
        have hvalne : i.val ≠ j.val := fun h ↦ hij (ZMod.val_injective ℓ h)
        rcases lt_or_gt_of_ne hvalne with hlt | hgt
        · have hnot : ¬ j.val < i.val := Nat.not_lt.mpr (le_of_lt hlt)
          have hpos : 0 < prefixDegSum x.deg j := by
            unfold prefixDegSum
            exact lt_of_lt_of_le hi (by
              have := Finset.single_le_sum (f := fun r : ZMod ℓ ↦
                if r.val < j.val then x.deg r else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              simpa [hlt, PowCell.deg] using this)
          simp only [hlt, hnot, ↓reduceIte]
          have heq : prefixDegSum x.deg j + prefixDegSum x.deg i =
              (prefixDegSum x.deg i + (prefixDegSum x.deg j - 1)) + 1 := by omega
          rw [heq, pow_succ]; ring
        · have hnot : ¬ i.val < j.val := Nat.not_lt.mpr (le_of_lt hgt)
          have hpos : 0 < prefixDegSum x.deg i := by
            unfold prefixDegSum
            exact lt_of_lt_of_le hj (by
              have := Finset.single_le_sum (f := fun r : ZMod ℓ ↦
                if r.val < i.val then x.deg r else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              simpa [hgt, PowCell.deg] using this)
          simp only [hgt, hnot, ↓reduceIte]
          have heq : prefixDegSum x.deg i + prefixDegSum x.deg j =
              (prefixDegSum x.deg j + (prefixDegSum x.deg i - 1)) + 1 := by omega
          rw [heq, pow_succ]; ring
      rw [hsign, zero_smul]
    · simp only [hi, hj, ↓reduceDIte, add_zero]
      suffices h0 : (powReplace x i (C.diff ((x.val i).1 - 1)
          ((Nat.sub_add_cancel hi).symm ▸ (x.val i).2))
          (sum_update_deg_sub_one x i hi)).sum (fun y c ↦
            c • if hj' : 0 < (y.val j).1 then
              ((-1 : ℤ) ^ prefixDegSum y.deg j) •
                powReplace y j (C.diff ((y.val j).1 - 1)
                  ((Nat.sub_add_cancel hj').symm ▸ (y.val j).2))
                  (sum_update_deg_sub_one y j hj')
            else 0) = 0 by rw [h0, smul_zero]
      unfold powReplace
      rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_smul])]
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun va _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
      rw [dite_eq_right (by simp [PowCell.update, hij.symm, hj]), smul_zero]
    · simp only [hi, hj, ↓reduceDIte, zero_add]
      suffices h0 : (powReplace x j (C.diff ((x.val j).1 - 1)
          ((Nat.sub_add_cancel hj).symm ▸ (x.val j).2))
          (sum_update_deg_sub_one x j hj)).sum (fun y c ↦
            c • if hi' : 0 < (y.val i).1 then
              ((-1 : ℤ) ^ prefixDegSum y.deg i) •
                powReplace y i (C.diff ((y.val i).1 - 1)
                  ((Nat.sub_add_cancel hi').symm ▸ (y.val i).2))
                  (sum_update_deg_sub_one y i hi')
            else 0) = 0 by rw [h0, smul_zero]
      unfold powReplace
      rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_smul])]
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun vb _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
      rw [dite_eq_right (by simp [PowCell.update, hij, hi]), smul_zero]
    · simp [hi, hj]
  have hlt : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, term i j =
      ∑ i : ZMod ℓ, ∑ j : ZMod ℓ,
        (if i.val < j.val then term i j + term j i else 0) + ∑ i : ZMod ℓ, term i i := by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ i j : ZMod ℓ, term i j =
        (if i.val < j.val then term i j else 0) +
        (if j.val < i.val then term i j else 0) +
        (if i = j then term i j else 0) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (ZMod.val_injective ℓ h)
        rcases lt_or_gt_of_ne hne with h1 | h1
        · simp [hij, h1, Nat.not_lt.mpr (le_of_lt h1)]
        · simp [hij, h1, Nat.not_lt.mpr (le_of_lt h1)]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j; rw [hsplit i j]
    simp_rw [Finset.sum_add_distrib]
    have hswap : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, (if j.val < i.val then term i j else 0) =
        ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, (if i.val < j.val then term j i else 0) :=
      Finset.sum_comm
    have hdiag_sum : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, (if i = j then term i j else 0) =
        ∑ i : ZMod ℓ, term i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hswap, hdiag_sum]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hlt]
  have h1 : ∑ i : ZMod ℓ, ∑ j : ZMod ℓ, (if i.val < j.val then term i j + term j i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · exact hoff i j (fun heq ↦ by subst heq; omega)
      · rfl
  have h2 : ∑ i : ZMod ℓ, term i i = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
  rw [h1, h2, add_zero]

/-- The `ℓ`-fold tensor-power `BasisComplex` of `C`. -/
abbrev BasisComplex.pow (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] : BasisComplex k where
  B n := PowCell C.B ℓ n
  diff := C.powDiff ℓ
  diff_diff := C.powDiff_powDiff ℓ

/-- Koszul-signed permutation action `σ • x = koszulSign σ x.deg • [x.shift σ]` on `C.pow ℓ`. -/
@[expose] def BasisComplex.powShiftLin (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) :
    ((C.pow ℓ).B n →₀ k) →ₗ[k] ((C.pow ℓ).B n →₀ k) :=
  Finsupp.linearCombination k fun x : PowCell C.B ℓ n ↦
    koszulSign σ x.deg • Finsupp.single (x.shift σ) (1 : k)

@[simp]
theorem BasisComplex.powShiftLin_single (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) (x : PowCell C.B ℓ n) (c : k) :
    C.powShiftLin ℓ σ n (Finsupp.single x c) =
      c • (koszulSign σ x.deg • Finsupp.single (x.shift σ) (1 : k)) :=
  Finsupp.linearCombination_single k c x

theorem BasisComplex.powShiftLin_one (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (z : (C.pow ℓ).B n →₀ k) :
    C.powShiftLin ℓ 1 n z = z := by
  dsimp only [BasisComplex.pow] at z ⊢
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [powShiftLin_single, koszulSign_one, one_zsmul, PowCell.shift_one,
      Finsupp.smul_single, smul_eq_mul, mul_one]

theorem BasisComplex.powShiftLin_mul (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ]
    (τ σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) (z : (C.pow ℓ).B n →₀ k) :
    C.powShiftLin ℓ (τ * σ) n z = C.powShiftLin ℓ τ n (C.powShiftLin ℓ σ n z) := by
  dsimp only [BasisComplex.pow] at z ⊢
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x c =>
    rw [powShiftLin_single, powShiftLin_single, map_smul, map_zsmul, powShiftLin_single,
      PowCell.shift_mul, one_smul]
    have hdeg : (x.shift σ).deg = x.deg ∘ σ.symm := rfl
    rw [hdeg, koszulSign_mul, mul_comm (koszulSign τ _), mul_zsmul]

theorem BasisComplex.powShiftLin_comm (C : BasisComplex k) (ℓ : ℕ) [NeZero ℓ]
    (σ : Equiv.Perm (ZMod ℓ)) (n : ℕ) (z : (C.pow ℓ).B (n + 1) →₀ k) :
    (C.pow ℓ).diffLin n (C.powShiftLin ℓ σ (n + 1) z) =
      C.powShiftLin ℓ σ n ((C.pow ℓ).diffLin n z) := by
  have hz : ∀ w : PowCell C.B ℓ (n + 1) →₀ k,
      (C.pow ℓ).diffLin n (C.powShiftLin ℓ σ (n + 1) w) =
        C.powShiftLin ℓ σ n ((C.pow ℓ).diffLin n w) := fun w ↦ by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single x c =>
      rw [powShiftLin_single, map_smul, map_zsmul,
        show (C.pow ℓ).diffLin n (Finsupp.single (x.shift σ) (1 : k)) = C.powDiff ℓ n (x.shift σ)
          from by rw [BasisComplex.diffLin_single, one_smul],
        show (C.pow ℓ).diffLin n (Finsupp.single x c) = c • C.powDiff ℓ n x
          from by rw [BasisComplex.diffLin_single],
        map_smul]
      congr 1
      unfold BasisComplex.powDiff
      rw [Finset.smul_sum, map_sum]
      refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hval : ((x.shift σ).val (σ i)) = x.val i := by simp [PowCell.shift]
      have hdeg : (x.shift σ).deg = x.deg ∘ σ.symm := rfl
      by_cases hi : 0 < (x.val i).1
      · have hi' : 0 < ((x.shift σ).val (σ i)).1 := by simpa [hval] using hi
        simp only [hi, hi', ↓reduceDIte, map_zsmul]
        rw [smul_comm (koszulSign σ x.deg), ← mul_zsmul, hdeg,
          ← koszulSign_dec σ x.deg i hi, mul_zsmul]
        congr 1
        unfold powReplace
        rw [map_finsuppSum, Finsupp.smul_sum]
        have hv_eq : ∀ (s₁ s₂ : (d : ℕ) × C.B d) (_hs : s₁ = s₂)
            (h₁ : 0 < s₁.1) (h₂ : 0 < s₂.1)
            (F₁ : C.B (s₁.1 - 1) → k → PowCell C.B ℓ n →₀ k)
            (F₂ : C.B (s₂.1 - 1) → k → PowCell C.B ℓ n →₀ k),
            (∀ v₁ v₂ c, HEq v₁ v₂ → F₁ v₁ c = F₂ v₂ c) →
            (C.diff (s₁.1 - 1) ((Nat.sub_add_cancel h₁).symm ▸ s₁.2)).sum F₁ =
            (C.diff (s₂.1 - 1) ((Nat.sub_add_cancel h₂).symm ▸ s₂.2)).sum F₂ := by
          rintro _ _ rfl _ _ F₁ F₂ hF
          refine Finsupp.sum_congr fun v _ ↦ hF v v _ HEq.rfl
        refine hv_eq ((x.shift σ).val (σ i)) (x.val i) hval hi' hi _ _ fun b₁ b₂ c hb ↦ ?_
        rw [powShiftLin_single, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
        have hupd_deg : ∀ hpf : ∑ r : ZMod ℓ,
            (Function.update x.val i ⟨(x.val i).1 - 1, b₂⟩ r).1 = n,
            (x.update (n' := n) i ⟨(x.val i).1 - 1, b₂⟩ hpf).deg =
              Function.update x.deg i ((x.val i).1 - 1) := fun _ ↦ by
          funext r
          by_cases hr : r = i
          · subst hr; simp [PowCell.deg, PowCell.update]
          · simp [PowCell.deg, PowCell.update, hr]
        rw [hupd_deg]
        congr 1
        · apply PowCell.ext; funext r
          by_cases hr : r = σ i
          · subst hr
            have hinv : σ⁻¹ (σ i) = i := by simp
            simp only [PowCell.shift, PowCell.update, hinv, Function.update_self]
            exact Sigma.ext (congrArg (fun s : (d : ℕ) × C.B d ↦ s.1 - 1) hval) hb
          · have hr' : σ.symm r ≠ i := fun h ↦ hr (by rw [← h, Equiv.apply_symm_apply])
            simp [PowCell.shift, PowCell.update, hr, hr']
        · rw [zsmul_eq_mul, smul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
      · simp [hi]
  exact hz z


end BasisComplexes

end PaperLib.Algebra.KTheory.QuillenFiniteField
