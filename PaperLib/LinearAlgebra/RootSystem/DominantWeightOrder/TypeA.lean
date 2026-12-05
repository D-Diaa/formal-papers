/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.DominantWeightOrder.Covering
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# Covering Relations in Cartan Type `Aₙ`

This module classifies all positive roots and all covering relations `μ ⋖ λ` in the dominance
partial order on dominant integral weights `Λ⁺(P, b)` when the base `b` has Cartan type `Aₙ`:

1. **Positive roots as contiguous simple-root sums**: every positive root `β ∈ Φ⁺(b)` is uniquely
   a contiguous sum `typeASumRoot b e i j = ∑ r ∈ Finset.Icc i j, α_r` (`i ≤ j`).
2. **Coroot pairings and dominant subtraction**: explicit evaluation of
   `⟨typeASumRoot b e i j, α_k^∨⟩_ℤ` and characterization of when `λ - typeASumRoot b e i j`
   remains dominant integral.
3. **Type-`Aₙ` covering criterion**: for `μ, λ ∈ Λ⁺(P, b)`, `μ ⋖ λ` holds if and only if either
   `λ - μ = αᵢ` with `⟨λ, αᵢ^∨⟩_ℤ ≥ 2`, or `λ - μ = αᵢ + ⋯ + αⱼ` (`i < j`) with
   `⟨λ, αᵢ^∨⟩_ℤ = ⟨λ, αⱼ^∨⟩_ℤ = 1` and `⟨λ, αₖ^∨⟩_ℤ = 0` for all `i < k < j`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RootSystem.typeASumRoot`: contiguous simple-root sums `∑ r ∈ Finset.Icc i j, α_r`
  relative to an identification `e : b.support ≃ Fin n`.

## Main results

* `PaperLib.RootSystem.weightCorootInt_typeASumRoot_self`,
  `PaperLib.RootSystem.weightCorootInt_typeASumRoot_of_lt`: coroot pairings of contiguous
  simple-root sums in type `Aₙ`.
* `PaperLib.RootSystem.existsUnique_posRoot_eq_typeASumRoot`,
  `PaperLib.RootSystem.existsUnique_fin_pair_of_posRoot_typeA`: bijection between `Φ⁺(b)` and
  pairs `i ≤ j` in `Fin n`.
* `PaperLib.RootSystem.sub_typeASumRoot_isDominantIntegral_iff_self`,
  `PaperLib.RootSystem.sub_typeASumRoot_isDominantIntegral_iff_of_lt`: dominant-subtraction
  conditions in type `Aₙ`.
* `PaperLib.RootSystem.sub_posRoot_dominantCovers_iff_typeA`,
  `PaperLib.RootSystem.dominantCovers_iff_typeA`: complete classification of covering relations in
  type `Aₙ`.

## References

* John R. Stembridge, *The partial order of dominant weights*, Advances in Mathematics **136**
  (1998), 340–364.
* Nicolas Bourbaki, *Lie Groups and Lie Algebras: Chapters 4–6*, Springer, 2002,
  `doi:10.1007/978-3-540-89394-3`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer, 1972, `doi:10.1007/978-1-4612-6398-2`.

## Tags

root system, dominant weight, dominance order, covering relation, type A, Stembridge
-/

public section

open Module Submodule

namespace PaperLib.RootSystem

section TypeACovering

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

omit [IsDomain R] in
private lemma pairingIn_self_eq_two_typeA [P.IsCrystallographic] (i : ι) :
    P.pairingIn ℤ i i = 2 := by
  apply Int.cast_injective (α := R)
  calc ((P.pairingIn ℤ i i : ℤ) : R) = algebraMap ℤ R (P.pairingIn ℤ i i) := rfl
    _ = P.pairing i i := P.algebraMap_pairingIn ℤ i i
    _ = 2 := P.pairing_same i
    _ = ((2 : ℤ) : R) := (Int.cast_ofNat 2).symm

omit [IsDomain R] in
private lemma mem_posRoots_of_cone (b : P.Base) {δ : ι}
    (hcone : P.root δ ∈ TauCeti.posRootCone P b) : δ ∈ TauCeti.posRoots P b := by
  rcases TauCeti.mem_posRoots_or_mem_negRoots P b δ with hpos | hneg
  · exact hpos
  · exfalso
    have hneg_pos : P.reflectionPerm δ δ ∈ TauCeti.posRoots P b :=
      (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b δ).mpr hneg
    have hneg_cone : -P.root δ ∈ TauCeti.posRootCone P b := by
      have hroot : -P.root δ = P.root (P.reflectionPerm δ δ) := by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
      rw [hroot]
      exact TauCeti.root_mem_posRootCone_of_mem_posRoots P b hneg_pos
    exact P.ne_zero δ (eq_zero_of_mem_posRootCone_of_neg_mem b hcone hneg_cone)

/-- Contiguous sum `αᵢ + αᵢ₊₁ + ⋯ + αⱼ` of simple roots relative to an identification
`e : b.support ≃ Fin n`. -/
def typeASumRoot (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) (i j : Fin n) : M :=
  ∑ r ∈ Finset.Icc i j, P.root (e.symm r)

omit [CharZero R] [IsDomain R] in
/-- For `i = j`, `typeASumRoot b e i i` equals the simple root `P.root (e.symm i)`. -/
@[simp]
theorem typeASumRoot_self (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) (i : Fin n) :
    typeASumRoot b e i i = P.root (e.symm i) := by
  simp [typeASumRoot]

omit [CharZero R] [IsDomain R] in
/-- Every `typeASumRoot b e i j` belongs to the root lattice `P.rootSpan ℤ`. -/
theorem typeASumRoot_mem_rootSpan (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) (i j : Fin n) :
    typeASumRoot b e i j ∈ P.rootSpan ℤ :=
  Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span ⟨(e.symm r).1, rfl⟩

omit [CharZero R] [IsDomain R] in
/-- Every `typeASumRoot b e i j` belongs to the weight lattice `P.weightLattice`. -/
theorem typeASumRoot_mem_weightLattice [P.IsCrystallographic] (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n) (i j : Fin n) :
    typeASumRoot b e i j ∈ P.weightLattice :=
  P.rootSpan_le_weightLattice (typeASumRoot_mem_rootSpan b e i j)

omit [IsDomain R] in
/-- Every `typeASumRoot b e i j` belongs to the positive root cone `TauCeti.posRootCone P b`. -/
theorem typeASumRoot_mem_posRootCone (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n) (i j : Fin n) :
    typeASumRoot b e i j ∈ TauCeti.posRootCone P b := by
  refine AddSubmonoid.sum_mem _ fun r _ ↦ ?_
  exact TauCeti.root_mem_posRootCone_of_mem_posRoots P b
    (TauCeti.support_subset_posRoots P b (e.symm r).2)

omit [IsDomain R] in
/-- Simple-root coordinates of `typeASumRoot b e i j` in `simpleRootSpanBasis b`. -/
theorem repr_typeASumRoot (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) (i j : Fin n)
    (s : b.support) :
    (simpleRootSpanBasis b).repr
        ⟨typeASumRoot b e i j, typeASumRoot_mem_rootSpan b e i j⟩ s =
      if e s ∈ Finset.Icc i j then 1 else 0 := by
  classical
  apply simpleRootSpanBasis_repr_eq_of_eq_sum b
  change typeASumRoot b e i j =
    ∑ s : b.support, (if e s ∈ Finset.Icc i j then (1 : ℤ) else 0) • P.root s
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun r _ ↦ e.symm r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, e.apply_symm_apply, true_and]
    exact hr
  · intro r₁ _ r₂ _ h
    exact e.symm.injective h
  · intro s hs
    have hmem : e s ∈ Finset.Icc i j := (Finset.mem_filter.mp hs).2
    exact ⟨e s, hmem, e.symm_apply_apply s⟩
  · intro r _; rfl

omit [IsDomain R] in
/-- When `i ≤ j`, `typeASumRoot b e i j` is nonzero. -/
theorem typeASumRoot_ne_zero (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) {i j : Fin n}
    (hij : i ≤ j) : typeASumRoot b e i j ≠ 0 := by
  intro h0
  have hzero : (⟨typeASumRoot b e i j, typeASumRoot_mem_rootSpan b e i j⟩ : P.rootSpan ℤ) = 0 :=
    Subtype.ext h0
  have hrepr := repr_typeASumRoot b e i j (e.symm i)
  rw [hzero, map_zero, Finsupp.zero_apply, e.apply_symm_apply] at hrepr
  simp only [Finset.mem_Icc, le_refl, hij, and_self, ↓reduceIte] at hrepr
  omega

omit [IsDomain R] in
/-- Contiguous sums `typeASumRoot b e i j` with `i ≤ j` determine `(i, j)` uniquely. -/
theorem typeASumRoot_inj (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : typeASumRoot b e i₁ j₁ = typeASumRoot b e i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hsub : (⟨typeASumRoot b e i₁ j₁, typeASumRoot_mem_rootSpan b e i₁ j₁⟩ : P.rootSpan ℤ) =
      ⟨typeASumRoot b e i₂ j₂, typeASumRoot_mem_rootSpan b e i₂ j₂⟩ := Subtype.ext heq
  have hIcc : Finset.Icc i₁ j₁ = Finset.Icc i₂ j₂ := by
    ext r
    have hr := congrArg (fun x ↦ (simpleRootSpanBasis b).repr x (e.symm r)) hsub
    rw [repr_typeASumRoot, repr_typeASumRoot, e.apply_symm_apply] at hr
    by_cases h1r : r ∈ Finset.Icc i₁ j₁ <;> by_cases h2r : r ∈ Finset.Icc i₂ j₂
    · exact iff_of_true h1r h2r
    · simp [h1r, h2r] at hr
    · simp [h1r, h2r] at hr
    · exact iff_of_false h1r h2r
  have hi12 : i₁ ≤ i₂ := (Finset.mem_Icc.mp (hIcc ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₂⟩)).1
  have hi21 : i₂ ≤ i₁ := (Finset.mem_Icc.mp (hIcc.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, h₁⟩)).1
  have hj12 : j₁ ≤ j₂ := (Finset.mem_Icc.mp (hIcc ▸ Finset.mem_Icc.mpr ⟨h₁, le_rfl⟩)).2
  have hj21 : j₂ ≤ j₁ := (Finset.mem_Icc.mp (hIcc.symm ▸ Finset.mem_Icc.mpr ⟨h₂, le_rfl⟩)).2
  exact ⟨le_antisymm hi12 hi21, le_antisymm hj12 hj21⟩

omit [IsDomain R] in
private lemma weightCorootInt_simple_typeA [P.IsCrystallographic] (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n)
    (he : ∀ i j : b.support, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (r k : Fin n) :
    weightCorootInt P (e.symm k).1 ⟨P.root (e.symm r).1, P.root_mem_weightLattice _⟩ =
      CartanMatrix.A n r k := by
  rw [weightCorootInt_root]
  have hcm : P.pairingIn ℤ (e.symm r).1 (e.symm k).1 = b.cartanMatrix (e.symm r) (e.symm k) :=
    (RootPairing.Base.cartanMatrixIn_def ℤ b (e.symm r) (e.symm k)).symm
  rw [hcm, he, e.apply_symm_apply, e.apply_symm_apply]

omit [IsDomain R] in
/-- Coroot pairings of a simple root `typeASumRoot b e i i` in Cartan type `Aₙ`. -/
theorem weightCorootInt_typeASumRoot_self [P.IsCrystallographic] (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    (i k : Fin n) :
    weightCorootInt P (e.symm k).1
        ⟨typeASumRoot b e i i, typeASumRoot_mem_weightLattice b e i i⟩ =
      if k = i then 2 else if k.val + 1 = i.val ∨ i.val + 1 = k.val then -1 else 0 := by
  have hsub : (⟨typeASumRoot b e i i, typeASumRoot_mem_weightLattice b e i i⟩ : P.weightLattice) =
      ⟨P.root (e.symm i).1, P.root_mem_weightLattice _⟩ := Subtype.ext (typeASumRoot_self b e i)
  rw [hsub, weightCorootInt_simple_typeA b e he, CartanMatrix.A, Matrix.of_apply]
  by_cases hki : k = i
  · subst hki; simp
  · simp only [hki, Ne.symm hki, ↓reduceIte, or_comm]

omit [IsDomain R] in
/-- Coroot pairings of a non-simple contiguous root sum `typeASumRoot b e i j` (`i < j`) in
Cartan type `Aₙ`. -/
theorem weightCorootInt_typeASumRoot_of_lt [P.IsCrystallographic] (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {i j : Fin n} (hij : i < j) (k : Fin n) :
    weightCorootInt P (e.symm k).1
        ⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ =
      if k = i ∨ k = j then 1
      else if k.val + 1 = i.val ∨ j.val + 1 = k.val then -1
      else 0 := by
  have hsum : (⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ : P.weightLattice) =
      ∑ r ∈ Finset.Icc i j, ⟨P.root (e.symm r).1, P.root_mem_weightLattice _⟩ := by
    ext; simp [typeASumRoot]
  rw [hsum, map_sum]
  have hA : ∑ r ∈ Finset.Icc i j,
        weightCorootInt P (e.symm k).1 ⟨P.root (e.symm r).1, P.root_mem_weightLattice _⟩ =
      ∑ r ∈ Finset.Icc i j, CartanMatrix.A n r k :=
    Finset.sum_congr rfl fun r _ ↦ weightCorootInt_simple_typeA b e he r k
  rw [hA]
  by_cases hki : k = i
  · subst hki
    simp only [true_or, ↓reduceIte]
    let i₁ : Fin n := ⟨k.val + 1, by omega⟩
    have hi₁_val : i₁.val = k.val + 1 := rfl
    have hi_mem : k ∈ Finset.Icc k j := Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩
    have hi₁_mem : i₁ ∈ Finset.Icc k j := Finset.mem_Icc.mpr ⟨by change k.val ≤ k.val + 1; omega,
      by change k.val + 1 ≤ j.val; exact hij⟩
    have hne : k ≠ i₁ := by intro h; have := congrArg Fin.val h; omega
    have hi₁_er : i₁ ∈ (Finset.Icc k j).erase k := Finset.mem_erase.mpr ⟨hne.symm, hi₁_mem⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi₁_er]
    have hother : ∑ r ∈ ((Finset.Icc k j).erase k).erase i₁, CartanMatrix.A n r k = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ i₁ := (Finset.mem_erase.mp hr).1
      have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hr3 := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
      have hk_le_r : k.val ≤ r.val := hr3.1
      have hrv : r.val ≠ k.val + 1 := by
        rw [← hi₁_val]; exact fun h ↦ hr1 (Fin.ext h)
      have hkv : r.val ≠ k.val := fun h ↦ hr2 (Fin.ext h)
      have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by omega
      simp only [CartanMatrix.A, Matrix.of_apply, hr2, hnot, ↓reduceIte]
    rw [hother, add_zero]
    have h1 : CartanMatrix.A n k k = 2 := by simp [CartanMatrix.A]
    have h2 : CartanMatrix.A n i₁ k = -1 := by
      have hadj : i₁.val + 1 = k.val ∨ k.val + 1 = i₁.val := by omega
      simp only [CartanMatrix.A, Matrix.of_apply, hne.symm, hadj, ↓reduceIte]
    rw [h1, h2]
    ring
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, false_or, ↓reduceIte]
      let j₁ : Fin n := ⟨k.val - 1, by omega⟩
      have hj₁_val : j₁.val = k.val - 1 := rfl
      have hj_mem : k ∈ Finset.Icc i k := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
      have hj₁_mem : j₁ ∈ Finset.Icc i k :=
        Finset.mem_Icc.mpr ⟨by change i.val ≤ k.val - 1; omega, by change k.val - 1 ≤ k.val; omega⟩
      have hne : k ≠ j₁ := by intro h; have := congrArg Fin.val h; omega
      have hj₁_er : j₁ ∈ (Finset.Icc i k).erase k := Finset.mem_erase.mpr ⟨hne.symm, hj₁_mem⟩
      rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj₁_er]
      have hother : ∑ r ∈ ((Finset.Icc i k).erase k).erase j₁, CartanMatrix.A n r k = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr1 : r ≠ j₁ := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hr3 := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have hr_le_k : r.val ≤ k.val := hr3.2
        have hrv : r.val ≠ k.val - 1 := by
          rw [← hj₁_val]; exact fun h ↦ hr1 (Fin.ext h)
        have hkv : r.val ≠ k.val := fun h ↦ hr2 (Fin.ext h)
        have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by omega
        simp only [CartanMatrix.A, Matrix.of_apply, hr2, hnot, ↓reduceIte]
      rw [hother, add_zero]
      have h1 : CartanMatrix.A n k k = 2 := by simp [CartanMatrix.A]
      have h2 : CartanMatrix.A n j₁ k = -1 := by
        have hadj : j₁.val + 1 = k.val ∨ k.val + 1 = j₁.val := by omega
        simp only [CartanMatrix.A, Matrix.of_apply, hne.symm, hadj, ↓reduceIte]
      rw [h1, h2]
      ring
    · simp only [hki, hkj, or_self, ↓reduceIte]
      by_cases hadj_l : k.val + 1 = i.val
      · simp only [hadj_l, true_or, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · have hne : i ≠ k := fun h ↦ by omega
          have hadj : i.val + 1 = k.val ∨ k.val + 1 = i.val := Or.inr hadj_l
          simp only [CartanMatrix.A, Matrix.of_apply, hne, hadj, ↓reduceIte]
        · intro r hr hri
          have hrc := Finset.mem_Icc.mp hr
          have hi_le_r : i.val ≤ r.val := hrc.1
          have hrv : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
          have hrk : r ≠ k := fun h ↦ by subst h; omega
          have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by omega
          simp only [CartanMatrix.A, Matrix.of_apply, hrk, hnot, ↓reduceIte]
        · intro hni; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩) hni
      · by_cases hadj_r : j.val + 1 = k.val
        · simp only [hadj_l, hadj_r, false_or, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · have hne : j ≠ k := fun h ↦ by omega
            have hadj : j.val + 1 = k.val ∨ k.val + 1 = j.val := Or.inl hadj_r
            simp only [CartanMatrix.A, Matrix.of_apply, hne, hadj, ↓reduceIte]
          · intro r hr hrj
            have hrc := Finset.mem_Icc.mp hr
            have hr_le_j : r.val ≤ j.val := hrc.2
            have hrv : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
            have hrk : r ≠ k := fun h ↦ by subst h; omega
            have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by omega
            simp only [CartanMatrix.A, Matrix.of_apply, hrk, hnot, ↓reduceIte]
          · intro hnj; exact absurd (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩) hnj
        · simp only [hadj_l, hadj_r, or_self, ↓reduceIte]
          by_cases hmid : i < k ∧ k < j
          · let km : Fin n := ⟨k.val - 1, by omega⟩
            let kp : Fin n := ⟨k.val + 1, by omega⟩
            have hkm_val : km.val = k.val - 1 := rfl
            have hkp_val : kp.val = k.val + 1 := rfl
            have hk_mem : k ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hmid.1.le, hmid.2.le⟩
            have hkm_mem : km ∈ Finset.Icc i j :=
              Finset.mem_Icc.mpr ⟨by change i.val ≤ k.val - 1; omega,
                by change k.val - 1 ≤ j.val; omega⟩
            have hkp_mem : kp ∈ Finset.Icc i j :=
              Finset.mem_Icc.mpr ⟨by change i.val ≤ k.val + 1; omega,
                by change k.val + 1 ≤ j.val; exact hmid.2⟩
            have hk_pos : 1 ≤ k.val := by have : i.val < k.val := hmid.1; omega
            have hne1 : km ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
            have hne2 : kp ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
            have hne3 : kp ≠ km := fun h ↦ by have := congrArg Fin.val h; omega
            have hkm_er : km ∈ (Finset.Icc i j).erase k := Finset.mem_erase.mpr ⟨hne1, hkm_mem⟩
            have hkp_er : kp ∈ ((Finset.Icc i j).erase k).erase km :=
              Finset.mem_erase.mpr ⟨hne3, Finset.mem_erase.mpr ⟨hne2, hkp_mem⟩⟩
            rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hkm_er,
              ← Finset.add_sum_erase _ _ hkp_er]
            have hother : ∑ r ∈ (((Finset.Icc i j).erase k).erase km).erase kp,
                CartanMatrix.A n r k = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrp : r ≠ kp := (Finset.mem_erase.mp hr).1
              have hrm : r ≠ km := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              have hrk : r ≠ k :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
              have hrpv : r.val ≠ k.val + 1 := by
                rw [← hkp_val]; exact fun h ↦ hrp (Fin.ext h)
              have hrmv : r.val ≠ k.val - 1 := by
                rw [← hkm_val]; exact fun h ↦ hrm (Fin.ext h)
              have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by omega
              simp only [CartanMatrix.A, Matrix.of_apply, hrk, hnot, ↓reduceIte]
            rw [hother, add_zero]
            have h1 : CartanMatrix.A n k k = 2 := by simp [CartanMatrix.A]
            have h2 : CartanMatrix.A n km k = -1 := by
              have hadj : km.val + 1 = k.val ∨ k.val + 1 = km.val := by omega
              simp only [CartanMatrix.A, Matrix.of_apply, hne1, hadj, ↓reduceIte]
            have h3 : CartanMatrix.A n kp k = -1 := by
              have hadj : kp.val + 1 = k.val ∨ k.val + 1 = kp.val := by omega
              simp only [CartanMatrix.A, Matrix.of_apply, hne2, hadj, ↓reduceIte]
            rw [h1, h2, h3]
            ring
          · refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hrc := Finset.mem_Icc.mp hr
            have hi_le_r : i.val ≤ r.val := hrc.1
            have hr_le_j : r.val ≤ j.val := hrc.2
            have hlt_or : k.val + 1 < i.val ∨ j.val + 1 < k.val := by
              have hi_ne : i.val ≠ k.val := fun h ↦ hki (Fin.ext h.symm)
              have hj_ne : j.val ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
              omega
            have hrk : r ≠ k := fun h ↦ by subst h; rcases hlt_or with h | h <;> omega
            have hnot : ¬ (r.val + 1 = k.val ∨ k.val + 1 = r.val) := by
              rcases hlt_or with h | h <;> omega
            simp only [CartanMatrix.A, Matrix.of_apply, hrk, hnot, ↓reduceIte]

omit [CharZero R] [IsDomain R] in
private lemma typeASumRoot_cons_left (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)
    {a c k' : Fin n} (hac : a ≤ c) (hk' : k'.val + 1 = a.val) :
    k' ≤ c ∧ typeASumRoot b e a c + P.root (e.symm k').1 = typeASumRoot b e k' c := by
  have hkc : k' ≤ c := by change k'.val ≤ c.val; change a.val ≤ c.val at hac; omega
  have hIcc : Finset.Icc k' c = insert k' (Finset.Icc a c) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    change (k'.val ≤ r.val ∧ r.val ≤ c.val) ↔ r = k' ∨ (a.val ≤ r.val ∧ r.val ≤ c.val)
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hr : r = k'
      · exact Or.inl hr
      · have hrv : r.val ≠ k'.val := fun h ↦ hr (Fin.ext h)
        exact Or.inr ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hkc⟩
      · exact ⟨by omega, h2⟩
  have hk'_not : k' ∉ Finset.Icc a c := by
    rw [Finset.mem_Icc]
    intro ⟨h1, _⟩
    change a.val ≤ k'.val at h1
    omega
  refine ⟨hkc, ?_⟩
  simp only [typeASumRoot, hIcc, Finset.sum_insert hk'_not]
  abel

omit [CharZero R] [IsDomain R] in
private lemma typeASumRoot_cons_right (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)
    {a c k' : Fin n} (hac : a ≤ c) (hk' : c.val + 1 = k'.val) :
    a ≤ k' ∧ typeASumRoot b e a c + P.root (e.symm k').1 = typeASumRoot b e a k' := by
  have hak : a ≤ k' := by change a.val ≤ k'.val; change a.val ≤ c.val at hac; omega
  have hIcc : Finset.Icc a k' = insert k' (Finset.Icc a c) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    change (a.val ≤ r.val ∧ r.val ≤ k'.val) ↔ r = k' ∨ (a.val ≤ r.val ∧ r.val ≤ c.val)
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hr : r = k'
      · exact Or.inl hr
      · have hrv : r.val ≠ k'.val := fun h ↦ hr (Fin.ext h)
        exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hak, le_rfl⟩
      · exact ⟨h1, by omega⟩
  have hk'_not : k' ∉ Finset.Icc a c := by
    rw [Finset.mem_Icc]
    intro ⟨_, h2⟩
    change k'.val ≤ c.val at h2
    omega
  refine ⟨hak, ?_⟩
  simp only [typeASumRoot, hIcc, Finset.sum_insert hk'_not]
  abel

omit [IsDomain R] in
/-- In Cartan type `Aₙ`, every contiguous sum `typeASumRoot b e i j` (`i ≤ j`) is the root of a
unique positive root index `β ∈ Φ⁺(b)`. -/
theorem existsUnique_posRoot_eq_typeASumRoot [P.IsCrystallographic] (b : P.Base) {n : ℕ}
    (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {i j : Fin n} (hij : i ≤ j) :
    ∃! β : ι, β ∈ TauCeti.posRoots P b ∧ P.root β = typeASumRoot b e i j := by
  have hex : ∀ d : ℕ, ∀ j' : Fin n, i ≤ j' → j'.val - i.val = d →
      ∃ β ∈ TauCeti.posRoots P b, P.root β = typeASumRoot b e i j' := by
    intro d
    induction d with
    | zero =>
      intro j' hj' hd0
      have hij' : j' = i := Fin.ext (by omega)
      rw [hij']
      refine ⟨(e.symm i).1, TauCeti.support_subset_posRoots P b (e.symm i).2, ?_⟩
      exact (typeASumRoot_self b e i).symm
    | succ d ih =>
      intro j' hj' hdj
      have hij_lt : i < j' := by change i.val < j'.val; omega
      let j₀ : Fin n := ⟨j'.val - 1, by omega⟩
      have hij₀ : i ≤ j₀ := by change i.val ≤ j'.val - 1; omega
      have hdj₀ : j₀.val - i.val = d := by dsimp [j₀]; omega
      obtain ⟨β, hβ_pos, hβ_root⟩ := ih j₀ hij₀ hdj₀
      have hpair : P.pairingIn ℤ β (e.symm j').1 = -1 := by
        rw [← weightCorootInt_root]
        have hsub : (⟨P.root β, P.root_mem_weightLattice β⟩ : P.weightLattice) =
            ⟨typeASumRoot b e i j₀, typeASumRoot_mem_weightLattice b e i j₀⟩ := Subtype.ext hβ_root
        rw [hsub]
        rcases eq_or_lt_of_le hij₀ with hij₀_eq | hij₀_lt
        · rw [← hij₀_eq, weightCorootInt_typeASumRoot_self b e he i j']
          have hne : j' ≠ i := hij_lt.ne'
          have hadj : i.val + 1 = j'.val := by
            have hj₀_val : j₀.val = i.val := congrArg Fin.val hij₀_eq.symm
            dsimp [j₀] at hj₀_val
            omega
          simp only [hne, Or.inr hadj, ↓reduceIte]
        · rw [weightCorootInt_typeASumRoot_of_lt b e he hij₀_lt j']
          have hj_ne_i : j' ≠ i := hij_lt.ne'
          have hj_ne_j0 : j' ≠ j₀ := by
            intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
          have hadj : j₀.val + 1 = j'.val := by dsimp [j₀]; omega
          simp only [hj_ne_i, hj_ne_j0, or_self, Or.inr hadj, ↓reduceIte]
      let γ : ι := P.reflectionPerm (e.symm j').1 β
      have hγ_root : P.root γ = typeASumRoot b e i j' := by
        rw [P.root_reflectionPerm, P.reflection_apply, P.root_coroot'_eq_pairing,
          ← P.algebraMap_pairingIn ℤ, hpair, hβ_root]
        have hcons := (typeASumRoot_cons_right b e hij₀ (show j₀.val + 1 = j'.val by
          dsimp [j₀]; omega)).2
        simp only [eq_intCast, Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add]
        exact hcons
      have hγ_pos : γ ∈ TauCeti.posRoots P b :=
        mem_posRoots_of_cone b (hγ_root ▸ typeASumRoot_mem_posRootCone b e i j')
      exact ⟨γ, hγ_pos, hγ_root⟩
  obtain ⟨β, hβ_pos, hβ_root⟩ := hex (j.val - i.val) j hij rfl
  refine ⟨β, ⟨hβ_pos, hβ_root⟩, fun β' ⟨_, hβ'_root⟩ ↦ ?_⟩
  exact P.root.injective (hβ'_root.trans hβ_root.symm)

/-- In Cartan type `Aₙ`, every positive root `β ∈ Φ⁺(b)` equals `typeASumRoot b e p.fst p.snd`
for a unique pair `p : Fin n × Fin n` with `p.fst ≤ p.snd`. -/
theorem existsUnique_fin_pair_of_posRoot_typeA [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {β : ι} (hβ : β ∈ TauCeti.posRoots P b) :
    ∃! p : Fin n × Fin n, p.fst ≤ p.snd ∧ P.root β = typeASumRoot b e p.fst p.snd := by
  have := Fintype.ofFinite ι
  have hex : ∀ h : ℕ, ∀ α : ι, α ∈ TauCeti.posRoots P b → (b.height α).toNat = h →
      ∃ i j : Fin n, i ≤ j ∧ P.root α = typeASumRoot b e i j := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro α hα hα_ht
      have hα_isPos : b.IsPos α := (TauCeti.mem_posRoots P b α).mp hα
      have hα_ht_pos : 0 < b.height α := (b.isPos_iff).mp hα_isPos
      by_cases h1 : b.height α = 1
      · have hsup : α ∈ b.support := b.height_eq_one_iff.mp h1
        let i : Fin n := e ⟨α, hsup⟩
        refine ⟨i, i, le_rfl, ?_⟩
        rw [typeASumRoot_self]
        simp [i]
      · have hht2 : 2 ≤ b.height α := by omega
        obtain ⟨t, ht_sup, ht_pair⟩ := hα_isPos.exists_mem_support_pos_pairingIn
        have ht_pair_sym : 0 < P.pairingIn ℤ α t := by
          have h2a := P.flip.two_mul_corootForm_coroot_apply t (P.root α)
          have h2b := P.flip.two_mul_corootForm_coroot_apply α (P.root t)
          have hsym : P.RootForm (P.root t) (P.root α) = P.RootForm (P.root α) (P.root t) :=
            (P.posRootForm ℤ).symm.eq (P.root t) (P.root α)
          change 2 * P.RootForm (P.root t) (P.root α) =
            ((P.posRootForm ℤ).form (P.root t)) (P.root t) * P.coroot' t (P.root α) at h2a
          change 2 * P.RootForm (P.root α) (P.root t) =
            ((P.posRootForm ℤ).form (P.root α)) (P.root α) * P.coroot' α (P.root t) at h2b
          have hmul :
              (P.posRootForm ℤ).rootLength t * P.pairingIn ℤ α t =
                (P.posRootForm ℤ).rootLength α * P.pairingIn ℤ t α := by
            apply FaithfulSMul.algebraMap_injective ℤ R
            simp only [map_mul, RootPairing.RootPositiveForm.algebraMap_rootLength,
              P.algebraMap_pairingIn, ← P.root_coroot'_eq_pairing]
            rw [← h2a, ← h2b, hsym]
          have hlt_t := (P.posRootForm ℤ).rootLength_pos t
          have hlt_α := (P.posRootForm ℤ).rootLength_pos α
          nlinarith
        have hα_ne_t : α ≠ t := fun heq ↦ by
          rw [heq, b.height_eq_one_iff.mpr ht_sup] at h1
          exact h1 rfl
        have hα_ne_neg : α ≠ P.reflectionPerm t t := fun heq ↦ by
          have hneg : b.height α = -1 := by
            rw [heq, b.height_reflectionPerm, b.height_eq_one_iff.mpr ht_sup,
              pairingIn_self_eq_two_typeA]
            omega
          omega
        let α' : ι := P.reflectionPerm t α
        have hα'_isPos : b.IsPos α' :=
          (b.isPos_reflectionPerm_iff P ht_sup hα_ne_t hα_ne_neg).mpr hα_isPos
        have hα'_pos : α' ∈ TauCeti.posRoots P b := (TauCeti.mem_posRoots P b α').mpr hα'_isPos
        have hα'_ht : b.height α' = b.height α - P.pairingIn ℤ α t := by
          rw [b.height_reflectionPerm, b.height_eq_one_iff.mpr ht_sup, mul_one]
        have hα'_ht_pos : 0 < b.height α' := (b.isPos_iff).mp hα'_isPos
        have hlt : (b.height α').toNat < h := by omega
        obtain ⟨i, j, hij, hα'_eq⟩ := ih (b.height α').toNat hlt α' hα'_pos rfl
        have hpin : P.pairingIn ℤ α' t = -P.pairingIn ℤ α t := by
          have hcor : P.coroot' t (P.root α') = -P.coroot' t (P.root α) := by
            have hroot : P.root α' = P.reflection t (P.root α) := P.root_reflectionPerm t α
            rw [hroot, P.reflection_apply, map_sub, map_smul, P.root_coroot'_eq_pairing,
              P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul, mul_two]
            ring
          apply Int.cast_injective (α := R)
          have ha := P.algebraMap_pairingIn ℤ α' t
          have hb := P.algebraMap_pairingIn ℤ α t
          simp only [eq_intCast] at ha hb
          rw [ha, Int.cast_neg, hb, ← P.root_coroot'_eq_pairing, hcor, P.root_coroot'_eq_pairing]
        let kt : Fin n := e ⟨t, ht_sup⟩
        have htk_eq : (e.symm kt).1 = t := by simp [kt]
        have hpair_eq_w : P.pairingIn ℤ α' t = weightCorootInt P (e.symm kt).1
            ⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ := by
          have hsub : (⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ :
              P.weightLattice) = ⟨P.root α', P.root_mem_weightLattice α'⟩ :=
            Subtype.ext hα'_eq.symm
          rw [hsub, htk_eq, weightCorootInt_root]
        have hpair_kt : weightCorootInt P (e.symm kt).1
            ⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ < 0 := by
          omega
        have h_add_root : P.pairingIn ℤ α' t = -1 →
            P.root α = typeASumRoot b e i j + P.root (e.symm kt).1 := fun _ ↦ by
          have hαt1 : P.pairingIn ℤ α t = 1 := by omega
          have hroot : P.root α' = P.root α - P.root t := by
            rw [P.root_reflectionPerm, P.reflection_apply, P.root_coroot'_eq_pairing,
              ← P.algebraMap_pairingIn ℤ, hαt1]
            simp
          rw [← hα'_eq, htk_eq, hroot]
          abel
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · rw [weightCorootInt_typeASumRoot_self b e he i kt] at hpair_kt
          split_ifs at hpair_kt with h1 h2
          · omega
          · have hm1 : P.pairingIn ℤ α' t = -1 := by
              rw [hpair_eq_w, weightCorootInt_typeASumRoot_self b e he i kt]
              simp only [h1, h2, ↓reduceIte]
            rcases h2 with hk1 | hk2
            · obtain ⟨hle, hsum⟩ := typeASumRoot_cons_left b e le_rfl hk1
              exact ⟨kt, i, hle, (h_add_root hm1).trans hsum⟩
            · obtain ⟨hle, hsum⟩ := typeASumRoot_cons_right b e le_rfl hk2
              exact ⟨i, kt, hle, (h_add_root hm1).trans hsum⟩
          · omega
        · rw [weightCorootInt_typeASumRoot_of_lt b e he hij_lt kt] at hpair_kt
          split_ifs at hpair_kt with h1 h2
          · omega
          · have hm1 : P.pairingIn ℤ α' t = -1 := by
              rw [hpair_eq_w, weightCorootInt_typeASumRoot_of_lt b e he hij_lt kt]
              simp only [h1, h2, ↓reduceIte]
            rcases h2 with hk1 | hk2
            · obtain ⟨hle, hsum⟩ := typeASumRoot_cons_left b e hij_lt.le hk1
              exact ⟨kt, j, hle, (h_add_root hm1).trans hsum⟩
            · obtain ⟨hle, hsum⟩ := typeASumRoot_cons_right b e hij_lt.le hk2
              exact ⟨i, kt, hle, (h_add_root hm1).trans hsum⟩
          · omega
  obtain ⟨i, j, hij, hβ_eq⟩ := hex (b.height β).toNat β hβ rfl
  refine ⟨⟨i, j⟩, ⟨hij, hβ_eq⟩, ?_⟩
  rintro ⟨i', j'⟩ ⟨hij', hβ_eq'⟩
  obtain ⟨hi, hj⟩ := typeASumRoot_inj b e hij' hij (hβ_eq'.symm.trans hβ_eq)
  exact Prod.ext hi hj

omit [IsDomain R] in
/-- Dominant subtraction criterion for a simple root `αᵢ` in Cartan type `Aₙ`:
`λ - αᵢ ∈ Λ⁺(P, b)` if and only if `⟨λ, αᵢ^∨⟩_ℤ ≥ 2`. -/
theorem sub_typeASumRoot_isDominantIntegral_iff_self [P.IsCrystallographic] (b : P.Base)
    {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {lam : M} (hlam : b.IsDominantIntegral lam) (i : Fin n) :
    b.IsDominantIntegral (lam - P.root (e.symm i).1) ↔
      2 ≤ weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩ := by
  have hsub_w : lam - P.root (e.symm i).1 ∈ P.weightLattice :=
    Submodule.sub_mem _ hlam.mem_weightLattice (P.root_mem_weightLattice _)
  rw [isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hsub_w]
  have hpair_sub : ∀ k : Fin n,
      weightCorootInt P (e.symm k).1 ⟨lam - P.root (e.symm i).1, hsub_w⟩ =
        weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ -
          weightCorootInt P (e.symm k).1
            ⟨typeASumRoot b e i i, typeASumRoot_mem_weightLattice b e i i⟩ := fun k ↦ by
    have heq : (⟨lam - P.root (e.symm i).1, hsub_w⟩ : P.weightLattice) =
        ⟨lam, hlam.mem_weightLattice⟩ -
          ⟨typeASumRoot b e i i, typeASumRoot_mem_weightLattice b e i i⟩ := by
      ext; simp
    rw [heq, map_sub]
  constructor
  · intro hdom
    have hi := hdom (e.symm i).1 (e.symm i).2
    rw [hpair_sub, weightCorootInt_typeASumRoot_self b e he i i] at hi
    simp only [↓reduceIte] at hi
    omega
  · intro hge s hs
    let k : Fin n := e ⟨s, hs⟩
    have hsk : s = (e.symm k).1 := by simp [k]
    rw [hsk, hpair_sub, weightCorootInt_typeASumRoot_self b e he i k]
    have hlam_k : 0 ≤ weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ :=
      (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hlam.mem_weightLattice).mp
        hlam (e.symm k).1 (e.symm k).2
    split_ifs with h1 h2
    · subst h1; omega
    · omega
    · omega

omit [IsDomain R] in
/-- Dominant subtraction criterion for a non-simple positive root `αᵢ + ⋯ + αⱼ` (`i < j`) in
Cartan type `Aₙ`: `λ - (αᵢ + ⋯ + αⱼ) ∈ Λ⁺(P, b)` if and only if `⟨λ, αᵢ^∨⟩_ℤ ≥ 1` and
`⟨λ, αⱼ^∨⟩_ℤ ≥ 1`. -/
theorem sub_typeASumRoot_isDominantIntegral_iff_of_lt [P.IsCrystallographic] (b : P.Base)
    {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {lam : M} (hlam : b.IsDominantIntegral lam) {i j : Fin n} (hij : i < j) :
    b.IsDominantIntegral (lam - typeASumRoot b e i j) ↔
      1 ≤ weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩ ∧
        1 ≤ weightCorootInt P (e.symm j).1 ⟨lam, hlam.mem_weightLattice⟩ := by
  have hsub_w : lam - typeASumRoot b e i j ∈ P.weightLattice :=
    Submodule.sub_mem _ hlam.mem_weightLattice (typeASumRoot_mem_weightLattice b e i j)
  rw [isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hsub_w]
  have hpair_sub : ∀ k : Fin n,
      weightCorootInt P (e.symm k).1 ⟨lam - typeASumRoot b e i j, hsub_w⟩ =
        weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ -
          weightCorootInt P (e.symm k).1
            ⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ := fun k ↦ by
    have heq : (⟨lam - typeASumRoot b e i j, hsub_w⟩ : P.weightLattice) =
        ⟨lam, hlam.mem_weightLattice⟩ -
          ⟨typeASumRoot b e i j, typeASumRoot_mem_weightLattice b e i j⟩ := by
      ext; rfl
    rw [heq, map_sub]
  constructor
  · intro hdom
    have hi := hdom (e.symm i).1 (e.symm i).2
    have hj := hdom (e.symm j).1 (e.symm j).2
    rw [hpair_sub, weightCorootInt_typeASumRoot_of_lt b e he hij i] at hi
    rw [hpair_sub, weightCorootInt_typeASumRoot_of_lt b e he hij j] at hj
    simp only [true_or, or_true, ↓reduceIte] at hi hj
    omega
  · rintro ⟨hi_ge, hj_ge⟩ s hs
    let k : Fin n := e ⟨s, hs⟩
    have hsk : s = (e.symm k).1 := by simp [k]
    rw [hsk, hpair_sub, weightCorootInt_typeASumRoot_of_lt b e he hij k]
    have hlam_k : 0 ≤ weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ :=
      (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hlam.mem_weightLattice).mp
        hlam (e.symm k).1 (e.symm k).2
    split_ifs with h1 h2
    · rcases h1 with rfl | rfl <;> omega
    · omega
    · omega

/-- **Type-`Aₙ` dominant covering criterion**: for `λ ∈ Λ⁺(P, b)` and `β ∈ Φ⁺(b)` in Cartan type
`Aₙ`, the weight `λ - α_β` is dominant integral and covered by `λ` if and only if either
`α_β = αᵢ` with `⟨λ, αᵢ^∨⟩_ℤ ≥ 2`, or `α_β = αᵢ + ⋯ + αⱼ` (`i < j`) with
`⟨λ, αᵢ^∨⟩_ℤ = ⟨λ, αⱼ^∨⟩_ℤ = 1` and `⟨λ, αₖ^∨⟩_ℤ = 0` for all `i < k < j`. -/
theorem sub_posRoot_dominantCovers_iff_typeA [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {lam : M} (hlam : b.IsDominantIntegral lam) {β : ι} (hβ : β ∈ TauCeti.posRoots P b) :
    (b.IsDominantIntegral (lam - P.root β) ∧ DominantCovers b (lam - P.root β) lam) ↔
      (∃ i : Fin n, P.root β = P.root (e.symm i).1 ∧
        2 ≤ weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩) ∨
      (∃ i j : Fin n, i < j ∧ P.root β = typeASumRoot b e i j ∧
        weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩ = 1 ∧
        weightCorootInt P (e.symm j).1 ⟨lam, hlam.mem_weightLattice⟩ = 1 ∧
        ∀ k : Fin n, i < k → k < j →
          weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ = 0) := by
  obtain ⟨⟨i, j⟩, ⟨hij, hβ_eq⟩, _⟩ := existsUnique_fin_pair_of_posRoot_typeA b e he hβ
  dsimp only at hij hβ_eq
  have hβ_cone : P.root β ∈ TauCeti.posRootCone P b :=
    TauCeti.root_mem_posRootCone_of_mem_posRoots P b hβ
  have hlt : dominanceLT b (lam - P.root β) lam := by
    rw [dominanceLT_iff]
    refine ⟨?_, ?_⟩
    · rw [dominanceLE_iff]
      simpa [sub_sub_cancel] using hβ_cone
    · intro hEq
      have h0 : P.root β = 0 := by
        calc P.root β = lam - (lam - P.root β) := by abel
          _ = lam - lam := by rw [hEq]
          _ = 0 := sub_self lam
      exact P.ne_zero β h0
  rcases eq_or_lt_of_le hij with hij_eq | hij_lt
  · rw [← hij_eq, typeASumRoot_self] at hβ_eq
    rw [hβ_eq]
    constructor
    · rintro ⟨hsub_dom, hcov⟩
      left
      refine ⟨i, rfl, ?_⟩
      exact (sub_typeASumRoot_isDominantIntegral_iff_self b e he hlam i).mp hsub_dom
    · rintro (⟨i', hi', hge⟩ | ⟨i', j', hij', hsum', _⟩)
      · have hi_eq : i' = i := by
          have hsub : typeASumRoot b e i i = typeASumRoot b e i' i' := by
            simp only [typeASumRoot_self]; exact hi'
          exact (typeASumRoot_inj b e le_rfl le_rfl hsub).1.symm
        rw [hi_eq] at hge
        have hsub_dom : b.IsDominantIntegral (lam - P.root (e.symm i).1) :=
          (sub_typeASumRoot_isDominantIntegral_iff_self b e he hlam i).mpr hge
        refine ⟨hsub_dom, ?_⟩
        rw [dominantCovers_iff]
        refine ⟨hsub_dom, hlam, hβ_eq ▸ hlt, ?_⟩
        rintro ⟨γ, _, hμγ, hγlam⟩
        rw [dominanceLT_iff] at hμγ hγlam
        have h1 : lam - γ ∈ TauCeti.posRootCone P b := (dominanceLE_iff b).mp hγlam.1
        have h2 : γ - (lam - P.root (e.symm i).1) ∈ TauCeti.posRootCone P b :=
          (dominanceLE_iff b).mp hμγ.1
        have hspan1 : lam - γ ∈ P.rootSpan ℤ := by
          obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp h1
          rw [hf]
          exact Submodule.sum_mem _ fun s _ ↦
            AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨s, rfl⟩)
              (f s)
        have hspan2 : γ - (lam - P.root (e.symm i).1) ∈ P.rootSpan ℤ := by
          obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp h2
          rw [hf]
          exact Submodule.sum_mem _ fun s _ ↦
            AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨s, rfl⟩)
              (f s)
        have hsum_sp : (⟨lam - γ, hspan1⟩ : P.rootSpan ℤ) +
            ⟨γ - (lam - P.root (e.symm i).1), hspan2⟩ =
            ⟨typeASumRoot b e i i, typeASumRoot_mem_rootSpan b e i i⟩ := by
          ext; simp [typeASumRoot_self]
        have hc1 := (mem_posRootCone_iff_forall_nonneg_repr b (x := ⟨lam - γ, hspan1⟩)).mp h1
        have hc2 :=
          (mem_posRootCone_iff_forall_nonneg_repr b
            (x := ⟨γ - (lam - P.root (e.symm i).1), hspan2⟩)).mp h2
        have hcoord : ∀ s : b.support,
            (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ s = 0 ∨
            (s = e.symm i ∧ (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ s = 1) := by
          intro s
          have hadd := congrArg (fun x ↦ (simpleRootSpanBasis b).repr x s) hsum_sp
          rw [map_add, Finsupp.coe_add, Pi.add_apply, repr_typeASumRoot] at hadd
          have h1s := hc1 s
          have h2s := hc2 s
          by_cases hsi : s = e.symm i
          · subst hsi
            rw [e.apply_symm_apply] at hadd
            simp only [Finset.mem_Icc, le_refl, and_self, ↓reduceIte] at hadd
            have h01 : (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm i) = 0 ∨
                (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm i) = 1 := by omega
            rcases h01 with h0 | h1eq
            · exact Or.inl h0
            · exact Or.inr ⟨rfl, h1eq⟩
          · have hnot : e s ∉ Finset.Icc i i := by
              rw [Finset.mem_Icc]
              intro ⟨ha, hb⟩
              exact hsi (e.injective (by rw [e.apply_symm_apply]; exact le_antisymm hb ha))
            simp only [hnot, ↓reduceIte] at hadd
            exact Or.inl (by omega)
        rcases hcoord (e.symm i) with hzero | ⟨_, hone⟩
        · have hrepr0 : (⟨lam - γ, hspan1⟩ : P.rootSpan ℤ) = 0 := by
            apply (simpleRootSpanBasis b).repr.injective
            ext s
            simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
            rcases hcoord s with hs0 | ⟨rfl, _⟩
            · exact hs0
            · exact hzero
          have h0 : lam - γ = 0 := congrArg Subtype.val hrepr0
          exact hγlam.2 (sub_eq_zero.mp h0).symm
        · have hrepr1 : (⟨lam - γ, hspan1⟩ : P.rootSpan ℤ) =
              ⟨typeASumRoot b e i i, typeASumRoot_mem_rootSpan b e i i⟩ := by
            apply (simpleRootSpanBasis b).repr.injective
            ext s
            rw [repr_typeASumRoot]
            by_cases hsi : s = e.symm i
            · subst hsi
              rw [e.apply_symm_apply]
              simp only [Finset.mem_Icc, le_refl, and_self, ↓reduceIte]
              exact hone
            · have hnot : e s ∉ Finset.Icc i i := by
                rw [Finset.mem_Icc]
                intro ⟨ha, hb⟩
                exact hsi (e.injective (by rw [e.apply_symm_apply]; exact le_antisymm hb ha))
              simp only [hnot, ↓reduceIte]
              rcases hcoord s with hs0 | ⟨heq, _⟩
              · exact hs0
              · exact absurd heq hsi
          have hval : lam - γ = P.root (e.symm i).1 := by
            simpa [typeASumRoot_self] using congrArg Subtype.val hrepr1
          exact hμγ.2 (by rw [← hval]; abel)
      · exfalso
        have hsub : typeASumRoot b e i i = typeASumRoot b e i' j' := by
          rw [typeASumRoot_self]; exact hsum'
        obtain ⟨rfl, rfl⟩ := typeASumRoot_inj b e le_rfl hij'.le hsub
        exact hij'.false
  · rw [hβ_eq]
    constructor
    · rintro ⟨hsub_dom, hcov⟩
      right
      refine ⟨i, j, hij_lt, rfl, ?_, ?_, ?_⟩
      · have hge := (sub_typeASumRoot_isDominantIntegral_iff_of_lt b e he hlam hij_lt).mp hsub_dom
        by_contra hne
        have hge2 : 2 ≤ weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩ := by omega
        have hγ_dom : b.IsDominantIntegral (lam - P.root (e.symm i).1) :=
          (sub_typeASumRoot_isDominantIntegral_iff_self b e he hlam i).mpr hge2
        have hlt1 : dominanceLT b (lam - P.root (e.symm i).1) lam := by
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff]
            simpa [sub_sub_cancel] using TauCeti.root_mem_posRootCone_of_mem_posRoots P b
              (TauCeti.support_subset_posRoots P b (e.symm i).2)
          · intro heq
            have h0 : P.root (e.symm i).1 = 0 := by
              calc P.root (e.symm i).1 = lam - (lam - P.root (e.symm i).1) := by abel
                _ = lam - lam := by rw [heq]
                _ = 0 := sub_self lam
            exact P.ne_zero _ h0
        have hlt2 : dominanceLT b (lam - typeASumRoot b e i j) (lam - P.root (e.symm i).1) := by
          let i₁ : Fin n := ⟨i.val + 1, by omega⟩
          have hi₁_le : i₁ ≤ j := by change i.val + 1 ≤ j.val; exact hij_lt
          have hdiff : (lam - P.root (e.symm i).1) - (lam - typeASumRoot b e i j) =
              typeASumRoot b e i₁ j := by
            have hcons := (typeASumRoot_cons_left b e hi₁_le (show i.val + 1 = i₁.val by
              dsimp [i₁])).2
            rw [← hcons]
            abel
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff, hdiff]
            exact typeASumRoot_mem_posRootCone b e i₁ j
          · intro heq
            have h0 : typeASumRoot b e i₁ j = 0 := by rw [← hdiff, heq, sub_self]
            exact typeASumRoot_ne_zero b e hi₁_le h0
        exact ((dominantCovers_iff b).mp hcov).2.2.2
          ⟨lam - P.root (e.symm i).1, hγ_dom, hlt2, hlt1⟩
      · have hge := (sub_typeASumRoot_isDominantIntegral_iff_of_lt b e he hlam hij_lt).mp hsub_dom
        by_contra hne
        have hge2 : 2 ≤ weightCorootInt P (e.symm j).1 ⟨lam, hlam.mem_weightLattice⟩ := by omega
        have hγ_dom : b.IsDominantIntegral (lam - P.root (e.symm j).1) :=
          (sub_typeASumRoot_isDominantIntegral_iff_self b e he hlam j).mpr hge2
        have hlt1 : dominanceLT b (lam - P.root (e.symm j).1) lam := by
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff]
            simpa [sub_sub_cancel] using TauCeti.root_mem_posRootCone_of_mem_posRoots P b
              (TauCeti.support_subset_posRoots P b (e.symm j).2)
          · intro heq
            have h0 : P.root (e.symm j).1 = 0 := by
              calc P.root (e.symm j).1 = lam - (lam - P.root (e.symm j).1) := by abel
                _ = lam - lam := by rw [heq]
                _ = 0 := sub_self lam
            exact P.ne_zero _ h0
        have hlt2 : dominanceLT b (lam - typeASumRoot b e i j) (lam - P.root (e.symm j).1) := by
          let j₁ : Fin n := ⟨j.val - 1, by omega⟩
          have hij₁ : i ≤ j₁ := by change i.val ≤ j.val - 1; omega
          have hdiff : (lam - P.root (e.symm j).1) - (lam - typeASumRoot b e i j) =
              typeASumRoot b e i j₁ := by
            have hcons := (typeASumRoot_cons_right b e hij₁ (show j₁.val + 1 = j.val by
              dsimp [j₁]; omega)).2
            rw [← hcons]
            abel
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff, hdiff]
            exact typeASumRoot_mem_posRootCone b e i j₁
          · intro heq
            have h0 : typeASumRoot b e i j₁ = 0 := by rw [← hdiff, heq, sub_self]
            exact typeASumRoot_ne_zero b e hij₁ h0
        exact ((dominantCovers_iff b).mp hcov).2.2.2
          ⟨lam - P.root (e.symm j).1, hγ_dom, hlt2, hlt1⟩
      · intro k hik hkj
        have hlam_k : 0 ≤ weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ :=
          (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hlam.mem_weightLattice).mp
            hlam (e.symm k).1 (e.symm k).2
        by_contra hne
        have hk_ge : 1 ≤ weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ := by omega
        have hi_ge :=
          ((sub_typeASumRoot_isDominantIntegral_iff_of_lt b e he hlam hij_lt).mp hsub_dom).1
        have hγ_dom : b.IsDominantIntegral (lam - typeASumRoot b e i k) :=
          (sub_typeASumRoot_isDominantIntegral_iff_of_lt b e he hlam hik).mpr ⟨hi_ge, hk_ge⟩
        have hlt1 : dominanceLT b (lam - typeASumRoot b e i k) lam := by
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff]
            simpa [sub_sub_cancel] using typeASumRoot_mem_posRootCone b e i k
          · intro heq
            have h0 : typeASumRoot b e i k = 0 := by
              calc typeASumRoot b e i k = lam - (lam - typeASumRoot b e i k) := by abel
                _ = lam - lam := by rw [heq]
                _ = 0 := sub_self lam
            exact typeASumRoot_ne_zero b e hik.le h0
        have hlt2 : dominanceLT b (lam - typeASumRoot b e i j) (lam - typeASumRoot b e i k) := by
          let k₁ : Fin n := ⟨k.val + 1, by omega⟩
          have hk₁_le : k₁ ≤ j := by change k.val + 1 ≤ j.val; exact hkj
          have hIcc_split : Finset.Icc i j = Finset.Icc i k ∪ Finset.Icc k₁ j := by
            ext r
            simp only [Finset.mem_Icc, Finset.mem_union]
            change (i.val ≤ r.val ∧ r.val ≤ j.val) ↔
              (i.val ≤ r.val ∧ r.val ≤ k.val) ∨ (k.val + 1 ≤ r.val ∧ r.val ≤ j.val)
            omega
          have hdisj : Disjoint (Finset.Icc i k) (Finset.Icc k₁ j) := by
            rw [Finset.disjoint_left]
            intro r h1 h2
            rw [Finset.mem_Icc] at h1 h2
            have hr1 : r.val ≤ k.val := h1.2
            have hr2 : k.val + 1 ≤ r.val := h2.1
            omega
          have hsum_split : typeASumRoot b e i j =
              typeASumRoot b e i k + typeASumRoot b e k₁ j := by
            simp only [typeASumRoot, hIcc_split, Finset.sum_union hdisj]
          have hdiff : (lam - typeASumRoot b e i k) - (lam - typeASumRoot b e i j) =
              typeASumRoot b e k₁ j := by
            rw [hsum_split]
            abel
          rw [dominanceLT_iff]
          refine ⟨?_, ?_⟩
          · rw [dominanceLE_iff, hdiff]
            exact typeASumRoot_mem_posRootCone b e k₁ j
          · intro heq
            have h0 : typeASumRoot b e k₁ j = 0 := by rw [← hdiff, heq, sub_self]
            exact typeASumRoot_ne_zero b e hk₁_le h0
        exact ((dominantCovers_iff b).mp hcov).2.2.2
          ⟨lam - typeASumRoot b e i k, hγ_dom, hlt2, hlt1⟩
    · rintro (⟨i', hi', _⟩ | ⟨i', j', hij', hsum', hi1, hj1, hmid⟩)
      · exfalso
        have hsub : typeASumRoot b e i j = typeASumRoot b e i' i' := by
          rw [typeASumRoot_self]; exact hi'
        obtain ⟨rfl, rfl⟩ := typeASumRoot_inj b e hij_lt.le le_rfl hsub
        exact hij_lt.false
      · obtain ⟨rfl, rfl⟩ := typeASumRoot_inj b e hij_lt.le hij'.le hsum'
        have hμ_dom : b.IsDominantIntegral (lam - typeASumRoot b e i j) :=
          (sub_typeASumRoot_isDominantIntegral_iff_of_lt b e he hlam hij_lt).mpr
            ⟨by omega, by omega⟩
        refine ⟨hμ_dom, ?_⟩
        rw [dominantCovers_iff]
        refine ⟨hμ_dom, hlam, hβ_eq ▸ hlt, ?_⟩
        rintro ⟨γ, hγ_dom, hμγ, hγlam⟩
        rw [dominanceLT_iff] at hμγ hγlam
        have h1 : lam - γ ∈ TauCeti.posRootCone P b := (dominanceLE_iff b).mp hγlam.1
        have h2 : γ - (lam - typeASumRoot b e i j) ∈ TauCeti.posRootCone P b :=
          (dominanceLE_iff b).mp hμγ.1
        have hspan1 : lam - γ ∈ P.rootSpan ℤ := by
          obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp h1
          rw [hf]
          exact Submodule.sum_mem _ fun s _ ↦
            AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨s, rfl⟩)
              (f s)
        have hspan2 : γ - (lam - typeASumRoot b e i j) ∈ P.rootSpan ℤ := by
          obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp h2
          rw [hf]
          exact Submodule.sum_mem _ fun s _ ↦
            AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨s, rfl⟩)
              (f s)
        have hsum_sp : (⟨lam - γ, hspan1⟩ : P.rootSpan ℤ) +
            ⟨γ - (lam - typeASumRoot b e i j), hspan2⟩ =
            ⟨typeASumRoot b e i j, typeASumRoot_mem_rootSpan b e i j⟩ := by
          ext; simp
        have hc1 := (mem_posRootCone_iff_forall_nonneg_repr b (x := ⟨lam - γ, hspan1⟩)).mp h1
        have hc2 :=
          (mem_posRootCone_iff_forall_nonneg_repr b
            (x := ⟨γ - (lam - typeASumRoot b e i j), hspan2⟩)).mp h2
        have hc1_bounds : ∀ r : Fin n,
            (r ∉ Finset.Icc i j →
              (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 0) ∧
            (r ∈ Finset.Icc i j →
              (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 0 ∨
              (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 1) := by
          intro r
          have hadd := congrArg (fun x ↦ (simpleRootSpanBasis b).repr x (e.symm r)) hsum_sp
          rw [map_add, Finsupp.coe_add, Pi.add_apply, repr_typeASumRoot, e.apply_symm_apply] at hadd
          have h1r := hc1 (e.symm r)
          have h2r := hc2 (e.symm r)
          constructor
          · intro hnot
            simp only [hnot, ↓reduceIte] at hadd
            omega
          · intro hmem
            simp only [hmem, ↓reduceIte] at hadd
            omega
        let D : Finset (Fin n) := (Finset.Icc i j).filter fun r ↦
          (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 1
        have hD_sub : D ⊆ Finset.Icc i j := Finset.filter_subset _ _
        have hlam_γ_sum : lam - γ = ∑ s ∈ D, P.root (e.symm s).1 := by
          have hrepr := congrArg Subtype.val ((simpleRootSpanBasis b).sum_repr ⟨lam - γ, hspan1⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul, coe_simpleRootSpanBasis] at hrepr
          have hbij :
              ∑ s : b.support,
                  (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ s • P.root s.1 =
                ∑ r : Fin n, (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) •
                  P.root (e.symm r).1 := by
            refine Finset.sum_bij (fun s _ ↦ e s) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ e.injective h) (fun r _ ↦ ⟨e.symm r, Finset.mem_univ _,
                e.apply_symm_apply r⟩) (fun s _ ↦ by simp)
          rw [← hrepr, hbij]
          have hsplit : ∑ r : Fin n,
              (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) • P.root (e.symm r).1 =
              ∑ r ∈ D, P.root (e.symm r).1 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D)]
            have hpart1 : Finset.univ.filter (· ∈ D) = D := by
              ext r; simp
            have hzero : ∑ r ∈ Finset.univ.filter (· ∉ D),
                (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) •
                  P.root (e.symm r).1 = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hnot : r ∉ D := (Finset.mem_filter.mp hr).2
              have hr0 : (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 0 := by
                by_cases hmem : r ∈ Finset.Icc i j
                · have hne1 : (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) ≠ 1 :=
                    fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hmem, heq⟩)
                  rcases (hc1_bounds r).2 hmem with h0 | h1eq
                  · exact h0
                  · exact absurd h1eq hne1
                · exact (hc1_bounds r).1 hmem
              simp [hr0]
            have hones : ∑ r ∈ D,
                (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) •
                  P.root (e.symm r).1 = ∑ r ∈ D, P.root (e.symm r).1 := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have h1eq : (simpleRootSpanBasis b).repr ⟨lam - γ, hspan1⟩ (e.symm r) = 1 :=
                (Finset.mem_filter.mp hr).2
              rw [h1eq, one_smul]
            rw [hpart1, hones, hzero, add_zero]
          exact hsplit
        have hD_ne : D.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          rw [h0, Finset.sum_empty] at hlam_γ_sum
          exact hγlam.2 (sub_eq_zero.mp hlam_γ_sum).symm
        have hD_card_ge : ∀ r ∈ D,
            2 - weightCorootInt P (e.symm r).1 ⟨lam, hlam.mem_weightLattice⟩ ≤
              ((D.filter fun s ↦ s.val + 1 = r.val ∨ r.val + 1 = s.val).card : ℤ) := by
          intro r hr
          have hγ_nonneg : 0 ≤ weightCorootInt P (e.symm r).1 ⟨γ, hγ_dom.mem_weightLattice⟩ :=
            (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hγ_dom.mem_weightLattice).mp
              hγ_dom (e.symm r).1 (e.symm r).2
          have hsplit_w : (⟨γ, hγ_dom.mem_weightLattice⟩ : P.weightLattice) =
              ⟨lam, hlam.mem_weightLattice⟩ -
                ∑ s ∈ D, ⟨P.root (e.symm s).1, P.root_mem_weightLattice _⟩ := by
            ext
            simp only [Submodule.coe_sub, Submodule.coe_sum]
            rw [← hlam_γ_sum]
            abel
          have hsum_A : weightCorootInt P (e.symm r).1
              (∑ s ∈ D, ⟨P.root (e.symm s).1, P.root_mem_weightLattice _⟩) =
              ∑ s ∈ D, CartanMatrix.A n s r := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun s _ ↦ weightCorootInt_simple_typeA b e he s r
          have hA_D : ∑ s ∈ D, CartanMatrix.A n s r =
              2 - ((D.filter fun s ↦ s.val + 1 = r.val ∨ r.val + 1 = s.val).card : ℤ) := by
            rw [← Finset.add_sum_erase _ _ hr]
            have hrr : CartanMatrix.A n r r = 2 := by simp [CartanMatrix.A]
            let N_D := D.filter fun s ↦ s.val + 1 = r.val ∨ r.val + 1 = s.val
            have hN_sub : N_D ⊆ D.erase r := by
              intro s hs
              rcases Finset.mem_filter.mp hs with ⟨hsD, hadj⟩
              exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, hsD⟩
            have hsplit_er : ∑ s ∈ D.erase r, CartanMatrix.A n s r =
                ∑ s ∈ N_D, CartanMatrix.A n s r + ∑ s ∈ D.erase r \ N_D, CartanMatrix.A n s r := by
              rw [add_comm]
              exact (Finset.sum_sdiff hN_sub).symm
            have hN_sum : ∑ s ∈ N_D, CartanMatrix.A n s r = -(N_D.card : ℤ) := by
              have hc : ∀ s ∈ N_D, CartanMatrix.A n s r = -1 := fun s hs ↦ by
                rcases Finset.mem_filter.mp hs with ⟨_, hadj⟩
                have hne : s ≠ r := fun h ↦ by subst h; omega
                simp only [CartanMatrix.A, Matrix.of_apply, hne, hadj, ↓reduceIte]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              ring
            have hrest_zero : ∑ s ∈ D.erase r \ N_D, CartanMatrix.A n s r = 0 := by
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              have hser := (Finset.mem_sdiff.mp hs).1
              have hsnot := (Finset.mem_sdiff.mp hs).2
              have hsD := Finset.mem_of_mem_erase hser
              have hne : s ≠ r := (Finset.mem_erase.mp hser).1
              have hnot_adj : ¬ (s.val + 1 = r.val ∨ r.val + 1 = s.val) := fun h ↦
                hsnot (Finset.mem_filter.mpr ⟨hsD, h⟩)
              simp only [CartanMatrix.A, Matrix.of_apply, hne, hnot_adj, ↓reduceIte]
            rw [hrr, hsplit_er, hN_sum, hrest_zero]
            ring
          rw [hsplit_w, map_sub, hsum_A, hA_D] at hγ_nonneg
          omega
        let rmin := D.min' hD_ne
        have hrmin_mem : rmin ∈ D := Finset.min'_mem D hD_ne
        have hrmin_Icc := Finset.mem_Icc.mp (hD_sub hrmin_mem)
        have hcard_rmin : (D.filter fun s ↦ s.val + 1 = rmin.val ∨ rmin.val + 1 = s.val).card ≤
            1 := by
          have hsub1 : (D.filter fun s ↦ s.val + 1 = rmin.val ∨ rmin.val + 1 = s.val) ⊆
              if h : rmin.val + 1 < n then {⟨rmin.val + 1, h⟩} else ∅ := by
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hsD, h1 | h2⟩
            · have hmin_le : rmin ≤ s := Finset.min'_le D s hsD
              change rmin.val ≤ s.val at hmin_le
              omega
            · have hlt_n : rmin.val + 1 < n := by omega
              simp only [hlt_n, ↓reduceDIte, Finset.mem_singleton]
              exact Fin.ext h2.symm
          have hle_ite : (if h : rmin.val + 1 < n then ({⟨rmin.val + 1, h⟩} : Finset (Fin n)).card
              else (∅ : Finset (Fin n)).card) ≤ 1 := by
            split_ifs <;> simp
          exact (Finset.card_le_card hsub1).trans (by split_ifs at hle_ite ⊢ <;> simp)
        have hi_mem_D : i ∈ D := by
          have hbd := hD_card_ge rmin hrmin_mem
          have hne_j : rmin ≠ j := by
            intro heq
            have h0 : (D.filter fun s ↦ s.val + 1 = j.val ∨ j.val + 1 = s.val).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro s hs hbad
              have hsI := Finset.mem_Icc.mp (hD_sub hs)
              have hs_ge : rmin ≤ s := Finset.min'_le D s hs
              rw [heq] at hs_ge
              change j.val ≤ s.val at hs_ge
              change i.val ≤ s.val ∧ s.val ≤ j.val at hsI
              omega
            rw [heq, hj1] at hbd
            omega
          have hle_i : rmin ≤ i := by
            by_contra hgt
            have hik_lt : i < rmin := lt_of_not_ge hgt
            have hrk_lt : rmin < j := lt_of_le_of_ne hrmin_Icc.2 hne_j
            rw [hmid rmin hik_lt hrk_lt] at hbd
            omega
          have hi_eq : rmin = i := le_antisymm hle_i hrmin_Icc.1
          exact hi_eq ▸ hrmin_mem
        have hD_eq_Icc : D = Finset.Icc i j := by
          by_contra hne_D
          have hdiff_ne : (Finset.Icc i j \ D).Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
            exact hne_D (Finset.Subset.antisymm hD_sub h0)
          let r0 := (Finset.Icc i j \ D).min' hdiff_ne
          have hr0_sdiff : r0 ∈ Finset.Icc i j \ D := Finset.min'_mem _ hdiff_ne
          have hr0_Icc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr0_sdiff).1
          have hr0_not : r0 ∉ D := (Finset.mem_sdiff.mp hr0_sdiff).2
          have hr0_gt : i < r0 := lt_of_le_of_ne hr0_Icc.1 (fun heq ↦ hr0_not (heq ▸ hi_mem_D))
          let rm : Fin n := ⟨r0.val - 1, by omega⟩
          have hrm_Icc : rm ∈ Finset.Icc i j :=
            Finset.mem_Icc.mpr ⟨by change i.val ≤ r0.val - 1; omega,
              by change r0.val - 1 ≤ j.val; omega⟩
          have hrm_mem_D : rm ∈ D := by
            by_contra hnot
            have hle := Finset.min'_le _ rm (Finset.mem_sdiff.mpr ⟨hrm_Icc, hnot⟩)
            change r0.val ≤ r0.val - 1 at hle
            omega
          have hrm_lt_j : rm < j := by
            have : r0.val ≤ j.val := hr0_Icc.2
            change r0.val - 1 < j.val
            omega
          have hbd_rm := hD_card_ge rm hrm_mem_D
          have hsub_rm : (D.filter fun s ↦ s.val + 1 = rm.val ∨ rm.val + 1 = s.val) ⊆
              if h : 1 ≤ rm.val then {⟨rm.val - 1, by omega⟩} else ∅ := by
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hsD, h1 | h2⟩
            · have h1le : 1 ≤ rm.val := by omega
              simp only [h1le, ↓reduceDIte, Finset.mem_singleton]
              exact Fin.ext (by dsimp [rm] at *; omega)
            · exfalso
              have hrs : s = r0 := Fin.ext (by dsimp [rm] at h2; omega)
              exact hr0_not (hrs ▸ hsD)
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hrm_Icc).1 with hrm_eq | hi_lt_rm
          · have hr0_lt_1 :
                (D.filter fun s ↦ s.val + 1 = rm.val ∨ rm.val + 1 = s.val).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro s hs hbad
              have hsI := Finset.mem_Icc.mp (hD_sub hs)
              rw [← hrm_eq] at hbad
              rcases hbad with h1 | h2
              · have : i.val ≤ s.val := hsI.1; omega
              · have hival : i.val = r0.val - 1 := congrArg Fin.val hrm_eq
                have hri : i.val < r0.val := hr0_gt
                have hrs : s = r0 := Fin.ext (by omega)
                exact hr0_not (hrs ▸ hs)
            rw [← hrm_eq] at hbd_rm hr0_lt_1
            rw [hi1, hr0_lt_1] at hbd_rm
            omega
          · have hcard_le1 :
                (D.filter fun s ↦ s.val + 1 = rm.val ∨ rm.val + 1 = s.val).card ≤ 1 := by
              have hle_ite : (if h : 1 ≤ rm.val then
                  ({⟨rm.val - 1, by omega⟩} : Finset (Fin n)).card
                  else (∅ : Finset (Fin n)).card) ≤ 1 := by
                split_ifs <;> simp
              exact (Finset.card_le_card hsub_rm).trans (by split_ifs at hle_ite ⊢ <;> simp)
            rw [hmid rm hi_lt_rm hrm_lt_j] at hbd_rm
            omega
        rw [hD_eq_Icc] at hlam_γ_sum
        have hγ_eq : γ = lam - typeASumRoot b e i j := by
          dsimp [typeASumRoot]
          rw [← hlam_γ_sum]
          abel
        exact hμγ.2 hγ_eq.symm

/-- **Complete classification of covering relations in Cartan type `Aₙ`**: for any
`μ, λ ∈ Λ⁺(P, b)`, `μ ⋖ λ` holds if and only if either `λ - μ = αᵢ` with `⟨λ, αᵢ^∨⟩_ℤ ≥ 2`,
or `λ - μ = αᵢ + ⋯ + αⱼ` (`i < j`) with `⟨λ, αᵢ^∨⟩_ℤ = ⟨λ, αⱼ^∨⟩_ℤ = 1` and
`⟨λ, αₖ^∨⟩_ℤ = 0` for all `i < k < j`. -/
theorem dominantCovers_iff_typeA [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A n (e a) (e c))
    {μ lam : M} (hμ : b.IsDominantIntegral μ) (hlam : b.IsDominantIntegral lam) :
    DominantCovers b μ lam ↔
      (∃ i : Fin n, lam - μ = P.root (e.symm i).1 ∧
        2 ≤ weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩) ∨
      (∃ i j : Fin n, i < j ∧ lam - μ = typeASumRoot b e i j ∧
        weightCorootInt P (e.symm i).1 ⟨lam, hlam.mem_weightLattice⟩ = 1 ∧
        weightCorootInt P (e.symm j).1 ⟨lam, hlam.mem_weightLattice⟩ = 1 ∧
        ∀ k : Fin n, i < k → k < j →
          weightCorootInt P (e.symm k).1 ⟨lam, hlam.mem_weightLattice⟩ = 0) := by
  constructor
  · intro hcov
    obtain ⟨β, hβ_pos, hdiff⟩ := sub_eq_posRoot_of_dominantCovers b hcov
    have hμ_eq : μ = lam - P.root β := by rw [← hdiff]; abel
    rw [hμ_eq] at hμ hcov
    rw [hdiff]
    exact (sub_posRoot_dominantCovers_iff_typeA b e he hlam hβ_pos).mp ⟨hμ, hcov⟩
  · rintro (⟨i, hdiff, hge⟩ | ⟨i, j, hij, hdiff, hi1, hj1, hmid⟩)
    · have hμ_eq : μ = lam - P.root (e.symm i).1 := by rw [← hdiff]; abel
      rw [hμ_eq]
      exact ((sub_posRoot_dominantCovers_iff_typeA b e he hlam
        (TauCeti.support_subset_posRoots P b (e.symm i).2)).mpr
          (Or.inl ⟨i, rfl, hge⟩)).2
    · obtain ⟨β, ⟨hβ_pos, hβ_root⟩, _⟩ :=
        existsUnique_posRoot_eq_typeASumRoot b e he hij.le
      have hμ_eq : μ = lam - P.root β := by rw [hβ_root, ← hdiff]; abel
      rw [hμ_eq]
      exact ((sub_posRoot_dominantCovers_iff_typeA b e he hlam hβ_pos).mpr
        (Or.inr ⟨i, j, hij, hβ_root, hi1, hj1, hmid⟩)).2

end TypeACovering

/-! ### Non-vacuity Examples in Rational Type `A₃` -/

section Examples

/-- Non-vacuity and boundary example in rational type `A₃`: for `λ = α₀ + α₁ + α₂ = ϖ₀ + ϖ₂`
(which has simple coroot pairings `(1, 0, 1)`), the zero weight `0 = λ - (α₀ + α₁ + α₂)` is
dominant integral and is covered by `λ`, whereas `λ - α₀` is not dominant integral. -/
example :
    let ht : (TauCeti.DynkinType.A 3).Valid := by decide
    let P := (TauCeti.DynkinType.A 3).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 3).rationalBase ht
    let e := (TauCeti.DynkinType.A 3).simpleSupportEquiv ht
    let idx0 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨0, by decide⟩
    let idx1 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨1, by decide⟩
    let idx2 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨2, by decide⟩
    let lam : Fin (TauCeti.DynkinType.A 3).rank → ℚ :=
      (1 : ℤ) • P.root (e idx0).1 + (1 : ℤ) • P.root (e idx1).1 +
        (1 : ℤ) • P.root (e idx2).1
    let mu : Fin (TauCeti.DynkinType.A 3).rank → ℚ := 0
    b.IsDominantIntegral lam ∧ b.IsDominantIntegral mu ∧
      DominantCovers b mu lam ∧ ¬ b.IsDominantIntegral (lam - P.root (e idx0).1) := by
  intro ht P b e idx0 idx1 idx2 lam mu
  let e' : b.support ≃ Fin 3 :=
    e.symm.trans (finCongr (TauCeti.DynkinType.rank_A 3))
  have he' : ∀ a c : b.support, b.cartanMatrix a c = CartanMatrix.A 3 (e' a) (e' c) := fun a c ↦ by
    have h1 := TauCeti.DynkinType.cartanMatrix_rationalBase (TauCeti.DynkinType.A 3) ht
      (e.symm a) (e.symm c)
    rw [e.apply_symm_apply, e.apply_symm_apply, TauCeti.DynkinType.cartanMatrix_A] at h1
    rw [h1]
    rfl
  have hsymm_cast : ∀ i : Fin 3,
      e'.symm i = e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm i) := fun _ ↦ rfl
  have hpair_eq : ∀ i j : Fin 3,
      P.coroot' (e'.symm j).1 (P.root (e'.symm i).1) = (CartanMatrix.A 3 i j : ℚ) := fun i j ↦ by
    have h1 := P.algebraMap_pairingIn ℤ (e'.symm i).1 (e'.symm j).1
    have h2 : P.pairingIn ℤ (e'.symm i).1 (e'.symm j).1 = b.cartanMatrix (e'.symm i) (e'.symm j) :=
      (RootPairing.Base.cartanMatrixIn_def ℤ b (e'.symm i) (e'.symm j)).symm
    rw [P.root_coroot'_eq_pairing, ← h1, h2, he', e'.apply_symm_apply, e'.apply_symm_apply]
    simp
  have he_idx0 : e idx0 = e'.symm ⟨0, by decide⟩ := (hsymm_cast ⟨0, by decide⟩).symm
  have he_idx1 : e idx1 = e'.symm ⟨1, by decide⟩ := (hsymm_cast ⟨1, by decide⟩).symm
  have he_idx2 : e idx2 = e'.symm ⟨2, by decide⟩ := (hsymm_cast ⟨2, by decide⟩).symm
  have hlam_dom : b.IsDominantIntegral lam := by
    rw [RootPairing.Base.isDominantIntegral_iff b]
    intro k hk
    obtain ⟨j', hj⟩ := e.surjective ⟨k, hk⟩
    let j : Fin 3 := Fin.cast (TauCeti.DynkinType.rank_A 3) j'
    have hj' : Fin.cast (TauCeti.DynkinType.rank_A 3).symm j = j' := Fin.ext rfl
    have hkj : k = (e'.symm j).1 := by
      rw [hsymm_cast, hj', hj]
    rw [hkj]
    have hval : P.coroot' (e'.symm j).1 lam =
        1 * (CartanMatrix.A 3 ⟨0, by decide⟩ j : ℚ) +
        1 * (CartanMatrix.A 3 ⟨1, by decide⟩ j : ℚ) +
        1 * (CartanMatrix.A 3 ⟨2, by decide⟩ j : ℚ) := by
      dsimp only [lam]
      rw [he_idx0, he_idx1, he_idx2, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
        hpair_eq, hpair_eq, hpair_eq]
      norm_num
    rw [hval]
    clear_value j
    fin_cases j <;> norm_num [CartanMatrix.A]
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hmu_dom : b.IsDominantIntegral mu := by
    rw [RootPairing.Base.isDominantIntegral_iff b]
    intro k _
    exact ⟨0, by dsimp only [mu]; rw [map_zero, Nat.cast_zero]⟩
  have hlam_pair : ∀ j : Fin 3,
      weightCorootInt P (e'.symm j).1 ⟨lam, hlam_dom.mem_weightLattice⟩ =
        if j = ⟨0, by decide⟩ ∨ j = ⟨2, by decide⟩ then 1 else 0 := fun j ↦ by
    rw [weightCorootInt_eq_iff]
    have hval : P.coroot' (e'.symm j).1 lam =
        1 * (CartanMatrix.A 3 ⟨0, by decide⟩ j : ℚ) +
        1 * (CartanMatrix.A 3 ⟨1, by decide⟩ j : ℚ) +
        1 * (CartanMatrix.A 3 ⟨2, by decide⟩ j : ℚ) := by
      dsimp only [lam]
      rw [he_idx0, he_idx1, he_idx2, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
        hpair_eq, hpair_eq, hpair_eq]
      norm_num
    rw [hval]
    fin_cases j <;> norm_num [CartanMatrix.A]
  have hdiff : lam - mu = typeASumRoot b e' ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    have hIcc : Finset.Icc (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩ =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    dsimp only [typeASumRoot]
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [lam, mu]
    rw [he_idx0, he_idx1, he_idx2, sub_zero]
    simp only [one_smul]
    abel
  have hcov : DominantCovers b mu lam := by
    rw [dominantCovers_iff_typeA b e' he' hmu_dom hlam_dom]
    right
    refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, hdiff, ?_, ?_, ?_⟩
    · rw [hlam_pair]; decide
    · rw [hlam_pair]; decide
    · intro k hk0 hk2
      fin_cases k
      · exact absurd hk0 (by decide)
      · rw [hlam_pair]; decide
      · exact absurd hk2 (by decide)
  have hnot_dom : ¬ b.IsDominantIntegral (lam - P.root (e idx0).1) := by
    rw [he_idx0, sub_typeASumRoot_isDominantIntegral_iff_self b e' he' hlam_dom ⟨0, by decide⟩]
    rw [hlam_pair]
    decide
  exact ⟨hlam_dom, hmu_dom, hcov, hnot_dom⟩

end Examples

end PaperLib.RootSystem
