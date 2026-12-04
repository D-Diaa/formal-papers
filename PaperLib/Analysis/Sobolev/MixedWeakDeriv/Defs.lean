/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Axis-Parallel Boxes, Alternating Sums, and Weak Mixed First-Order Derivatives

This module establishes the core definitions and API for axis-parallel boxes, alternating box
sums, mixed coordinate partial derivatives on test functions, and distributional mixed weak
first-order derivatives `MixedWeakDeriv.HasWeakMixedDerivOn` on open subsets of `Fin s → ℝ`.

## Main declarations

* `MixedWeakDeriv.openBoxPi`, `MixedWeakDeriv.closedBoxPi`: open and closed axis-parallel boxes
  in `Fin s → ℝ`, together with membership, openness/compactness, null-boundary, and Lebesgue
  volume formulas.
* `MixedWeakDeriv.boxCorner`, `MixedWeakDeriv.alternatingSum`: corners of an axis-parallel box
  indexed by coordinate subsets `u : Finset (Fin s)` and the alternating box difference operator
  `Δ(f, [a, b]) = ∑ u, (-1) ^ u.card • f (boxCorner a b u)`, including dimension-zero,
  dimension-one, inductive splitting (`MixedWeakDeriv.alternatingSum_succ`), separable product
  (`MixedWeakDeriv.alternatingSum_prod`), linearity, and coordinate-independence vanishing.
* `MixedWeakDeriv.mixedPartialTestCLM`: the continuous linear operator on `𝓓(Ω, ℝ)` applying the
  commuting coordinate directional derivatives `∂_{e_j}` for `j ∈ S`, together with its
  `empty`, `singleton`, `insert`, disjoint `union`, support, and product test-function formulas.
* `MixedWeakDeriv.HasWeakMixedDerivOn`: distributional mixed first-order weak derivative predicate
  on `Ω : Opens (Fin s → ℝ)` for a subset `S : Finset (Fin s)`, with `hasWeakMixedDerivOn_iff`,
  accessors, empty and singleton characterizations, restriction, a.e. congruence and uniqueness,
  and `MixedWeakDeriv.HasWeakMixedDerivOn.insert` for inductive coordinate insertion.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped Distributions ContDiff

namespace MixedWeakDeriv

/-! ### Open and closed axis-parallel boxes in `Fin s → ℝ` -/

section Boxes

variable {s : ℕ} {a b x : Fin s → ℝ}

/-- The open axis-parallel box `∏ j, (a j, b j)` in `Fin s → ℝ`. -/
def openBoxPi (a b : Fin s → ℝ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j)

/-- Definitional unfolding lemma for `MixedWeakDeriv.openBoxPi`. -/
theorem openBoxPi_def (a b : Fin s → ℝ) :
    openBoxPi a b = Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j) :=
  rfl

@[simp, grind =]
theorem mem_openBoxPi : x ∈ openBoxPi a b ↔ ∀ j, x j ∈ Set.Ioo (a j) (b j) := by
  simp [openBoxPi]

/-- `MixedWeakDeriv.openBoxPi a b` is open in `Fin s → ℝ`. -/
theorem isOpen_openBoxPi (a b : Fin s → ℝ) : IsOpen (openBoxPi a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- `MixedWeakDeriv.openBoxPi a b` is Borel measurable in `Fin s → ℝ`. -/
theorem measurableSet_openBoxPi (a b : Fin s → ℝ) : MeasurableSet (openBoxPi a b) :=
  (isOpen_openBoxPi a b).measurableSet

/-- `MixedWeakDeriv.openBoxPi a b` is nonempty whenever `a j < b j` for every coordinate `j`. -/
theorem nonempty_openBoxPi (hab : ∀ j, a j < b j) : (openBoxPi a b).Nonempty :=
  ⟨fun j ↦ (a j + b j) / 2, mem_openBoxPi.2 fun j ↦ ⟨by linarith [hab j], by linarith [hab j]⟩⟩

/-- Lebesgue measure of an open axis-parallel box in `Fin s → ℝ`. -/
theorem volume_openBoxPi (a b : Fin s → ℝ) :
    volume (openBoxPi a b) = ∏ j, ENNReal.ofReal (b j - a j) :=
  Real.volume_pi_Ioo

/-- Real-valued Lebesgue volume of an open axis-parallel box when `a j ≤ b j` for all `j`. -/
theorem volume_real_openBoxPi (hab : ∀ j, a j ≤ b j) :
    volume.real (openBoxPi a b) = ∏ j, (b j - a j) := by
  rw [openBoxPi_def]
  simpa [measureReal_def] using Real.volume_pi_Ioo_toReal hab

/-- The closed axis-parallel box `∏ j, [a j, b j]` in `Fin s → ℝ`. -/
def closedBoxPi (a b : Fin s → ℝ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)

/-- Definitional unfolding lemma for `MixedWeakDeriv.closedBoxPi`. -/
theorem closedBoxPi_def (a b : Fin s → ℝ) :
    closedBoxPi a b = Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j) :=
  rfl

@[simp, grind =]
theorem mem_closedBoxPi : x ∈ closedBoxPi a b ↔ ∀ j, x j ∈ Set.Icc (a j) (b j) := by
  simp only [closedBoxPi, Set.mem_pi, Set.mem_univ, true_implies]

/-- `MixedWeakDeriv.closedBoxPi a b` coincides with the pointwise order interval `Set.Icc a b`. -/
theorem closedBoxPi_eq_Icc (a b : Fin s → ℝ) : closedBoxPi a b = Set.Icc a b :=
  pi_univ_Icc a b

/-- Every open axis-parallel box is contained in the corresponding closed box. -/
theorem openBoxPi_subset_closedBoxPi (a b : Fin s → ℝ) : openBoxPi a b ⊆ closedBoxPi a b :=
  fun _ hx ↦ mem_closedBoxPi.2 fun j ↦ Ioo_subset_Icc_self (mem_openBoxPi.1 hx j)

/-- `MixedWeakDeriv.closedBoxPi a b` is closed in `Fin s → ℝ`. -/
theorem isClosed_closedBoxPi (a b : Fin s → ℝ) : IsClosed (closedBoxPi a b) :=
  closedBoxPi_eq_Icc a b ▸ isClosed_Icc

/-- `MixedWeakDeriv.closedBoxPi a b` is compact in `Fin s → ℝ`. -/
theorem isCompact_closedBoxPi (a b : Fin s → ℝ) : IsCompact (closedBoxPi a b) :=
  closedBoxPi_eq_Icc a b ▸ isCompact_Icc

/-- `MixedWeakDeriv.closedBoxPi a b` is Borel measurable in `Fin s → ℝ`. -/
theorem measurableSet_closedBoxPi (a b : Fin s → ℝ) : MeasurableSet (closedBoxPi a b) :=
  (isClosed_closedBoxPi a b).measurableSet

/-- `MixedWeakDeriv.closedBoxPi a b` is nonempty whenever `a j ≤ b j` for every coordinate `j`. -/
theorem nonempty_closedBoxPi (hab : ∀ j, a j ≤ b j) : (closedBoxPi a b).Nonempty :=
  ⟨a, mem_closedBoxPi.2 fun j ↦ ⟨le_rfl, hab j⟩⟩

/-- An open axis-parallel box agrees almost everywhere with the corresponding closed box. -/
theorem openBoxPi_ae_eq_closedBoxPi (a b : Fin s → ℝ) :
    openBoxPi a b =ᵐ[volume] closedBoxPi a b := by
  rw [openBoxPi_def, closedBoxPi_eq_Icc]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

/-- Lebesgue measure of a closed axis-parallel box in `Fin s → ℝ`. -/
theorem volume_closedBoxPi (a b : Fin s → ℝ) :
    volume (closedBoxPi a b) = ∏ j, ENNReal.ofReal (b j - a j) := by
  rw [closedBoxPi_eq_Icc]
  exact Real.volume_Icc_pi

/-- Real-valued Lebesgue volume of a closed axis-parallel box when `a j ≤ b j` for all `j`. -/
theorem volume_real_closedBoxPi (hab : ∀ j, a j ≤ b j) :
    volume.real (closedBoxPi a b) = ∏ j, (b j - a j) := by
  simpa [measureReal_def, closedBoxPi_eq_Icc] using Real.volume_Icc_pi_toReal hab

end Boxes

/-! ### Corners and alternating box sums -/

section AlternatingSum

variable {s : ℕ}

/-- The corner `a^u : b^{-u}` of the box `[a, b]` choosing `a j` when `j ∈ u` and `b j` when
`j ∉ u`. -/
def boxCorner (a b : Fin s → ℝ) (u : Finset (Fin s)) : Fin s → ℝ :=
  fun j ↦ if j ∈ u then a j else b j

/-- Definitional unfolding lemma for `MixedWeakDeriv.boxCorner`. -/
theorem boxCorner_def (a b : Fin s → ℝ) (u : Finset (Fin s)) :
    boxCorner a b u = fun j ↦ if j ∈ u then a j else b j :=
  rfl

@[simp, grind =]
theorem boxCorner_apply (a b : Fin s → ℝ) (u : Finset (Fin s)) (j : Fin s) :
    boxCorner a b u j = if j ∈ u then a j else b j :=
  rfl

@[simp]
theorem boxCorner_empty (a b : Fin s → ℝ) : boxCorner a b ∅ = b := by
  ext j
  simp

@[simp]
theorem boxCorner_univ (a b : Fin s → ℝ) : boxCorner a b Finset.univ = a := by
  ext j
  simp

/-- Every corner of `[a, b]` lies in `MixedWeakDeriv.closedBoxPi a b` when `a j ≤ b j` for all
`j`. -/
theorem boxCorner_mem_closedBoxPi {a b : Fin s → ℝ} (hab : ∀ j, a j ≤ b j) (u : Finset (Fin s)) :
    boxCorner a b u ∈ closedBoxPi a b := by
  refine mem_closedBoxPi.2 fun j ↦ ?_
  by_cases hj : j ∈ u
  · simp [hj, hab j]
  · simp [hj, hab j]

private theorem boxCorner_map_succEmb (a b : Fin (s + 1) → ℝ) (u : Finset (Fin s)) :
    boxCorner a b (u.map (Fin.succEmb s)) =
      Fin.cons (b 0) (boxCorner (a ∘ Fin.succ) (b ∘ Fin.succ) u) := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp
  · simp

private theorem boxCorner_insert_zero_map_succEmb (a b : Fin (s + 1) → ℝ) (u : Finset (Fin s)) :
    boxCorner a b (insert 0 (u.map (Fin.succEmb s))) =
      Fin.cons (a 0) (boxCorner (a ∘ Fin.succ) (b ∘ Fin.succ) u) := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

/-- The alternating sum `Δ(f, [a, b]) = ∑ u ⊆ Fin s, (-1) ^ |u| • f (a^u : b^{-u})` of `f` over
the corners of `[a, b]`. -/
def alternatingSum {F : Type*} [AddCommGroup F] {s : ℕ}
    (f : (Fin s → ℝ) → F) (a b : Fin s → ℝ) : F :=
  ∑ u : Finset (Fin s), ((-1 : ℤ) ^ u.card) • f (boxCorner a b u)

/-- Definitional unfolding lemma for `MixedWeakDeriv.alternatingSum`. -/
theorem alternatingSum_def {F : Type*} [AddCommGroup F] {s : ℕ}
    (f : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    alternatingSum f a b = ∑ u : Finset (Fin s), ((-1 : ℤ) ^ u.card) • f (boxCorner a b u) :=
  rfl

/-- Real-valued scalar form of `MixedWeakDeriv.alternatingSum`. -/
theorem alternatingSum_real_eq (f : (Fin s → ℝ) → ℝ) (a b : Fin s → ℝ) :
    alternatingSum f a b = ∑ u : Finset (Fin s), (-1 : ℝ) ^ u.card * f (boxCorner a b u) := by
  simp [alternatingSum, zsmul_eq_mul]

/-- In dimension zero, the alternating sum evaluates `f` at the unique point `0`. -/
theorem alternatingSum_zero_dim {F : Type*} [AddCommGroup F]
    (f : (Fin 0 → ℝ) → F) (a b : Fin 0 → ℝ) :
    alternatingSum f a b = f 0 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty u
  rw [alternatingSum_def, huniv, Finset.sum_singleton]
  simp only [Finset.card_empty, pow_zero, one_zsmul, boxCorner_empty, Subsingleton.elim b 0]

/-- In dimension one, the alternating sum is the endpoint difference `f b - f a`. -/
theorem alternatingSum_one_dim {F : Type*} [AddCommGroup F]
    (f : (Fin 1 → ℝ) → F) (a b : Fin 1 → ℝ) :
    alternatingSum f a b = f b - f a := by
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by simp
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ u
    · right; ext i; fin_cases i; simpa using h0
    · left; ext i; fin_cases i; simpa using h0
  rw [alternatingSum_def, huniv, Finset.sum_pair hne]
  have hu : ({0} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
  rw [Finset.card_empty, pow_zero, one_zsmul, boxCorner_empty, hu, Finset.card_univ,
    Fintype.card_fin, pow_one, neg_one_zsmul, boxCorner_univ, sub_eq_add_neg]

/-- Inductive dimension reduction of `MixedWeakDeriv.alternatingSum` splitting off coordinate
`0`. -/
theorem alternatingSum_succ {F : Type*} [AddCommGroup F]
    (f : (Fin (s + 1) → ℝ) → F) (a b : Fin (s + 1) → ℝ) :
    alternatingSum f a b =
      alternatingSum (fun y ↦ f (Fin.cons (b 0) y)) (a ∘ Fin.succ) (b ∘ Fin.succ) -
        alternatingSum (fun y ↦ f (Fin.cons (a 0) y)) (a ∘ Fin.succ) (b ∘ Fin.succ) := by
  rw [alternatingSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Finset (Fin (s + 1)) ↦ (0 : Fin (s + 1)) ∉ u)]
  have hsum₀ :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ (0 : Fin (s + 1)) ∉ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner a b u) =
        alternatingSum (fun y ↦ f (Fin.cons (b 0) y)) (a ∘ Fin.succ) (b ∘ Fin.succ) := by
    rw [alternatingSum_def]
    refine Finset.sum_bij' (fun u _ ↦ u.preimage Fin.succ (Fin.succ_injective s).injOn)
      (fun v _ ↦ v.map (Fin.succEmb s)) ?_ ?_ ?_ ?_ ?_
    · intro u _
      simp
    · intro v _
      simp
    · intro u hu
      rw [Finset.mem_filter] at hu
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [hu.2]
      · simp
    · intro v _
      ext k
      simp
    · intro u hu
      rw [Finset.mem_filter] at hu
      have heq : u = (u.preimage Fin.succ (Fin.succ_injective s).injOn).map (Fin.succEmb s) := by
        ext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [hu.2]
        · simp
      conv_lhs => rw [heq]
      simp [Finset.card_map, boxCorner_map_succEmb]
  have hsum₁ :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ ¬(0 : Fin (s + 1)) ∉ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner a b u) =
        -alternatingSum (fun y ↦ f (Fin.cons (a 0) y)) (a ∘ Fin.succ) (b ∘ Fin.succ) := by
    rw [alternatingSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun u _ ↦ u.preimage Fin.succ (Fin.succ_injective s).injOn)
      (fun v _ ↦ insert 0 (v.map (Fin.succEmb s))) ?_ ?_ ?_ ?_ ?_
    · intro u _
      simp
    · intro v _
      simp
    · intro u hu
      rw [Finset.mem_filter, not_not] at hu
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [hu.2]
      · simp [Fin.succ_ne_zero]
    · intro v _
      ext k
      simp [Fin.succ_ne_zero]
    · intro u hu
      rw [Finset.mem_filter, not_not] at hu
      have heq :
          u = insert 0
            ((u.preimage Fin.succ (Fin.succ_injective s).injOn).map (Fin.succEmb s)) := by
        ext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [hu.2]
        · simp [Fin.succ_ne_zero]
      have hnot :
          (0 : Fin (s + 1)) ∉
            (u.preimage Fin.succ (Fin.succ_injective s).injOn).map (Fin.succEmb s) := by
        simp
      conv_lhs => rw [heq]
      simp [Finset.card_insert_of_notMem hnot, Finset.card_map,
        boxCorner_insert_zero_map_succEmb, pow_succ, mul_neg, mul_one, neg_smul]
  rw [hsum₀, hsum₁, sub_eq_add_neg]

/-- The alternating sum of a separable coordinate product factors into the product of endpoint
differences. -/
theorem alternatingSum_prod (g : Fin s → ℝ → ℝ) (a b : Fin s → ℝ) :
    alternatingSum (fun x ↦ ∏ j, g j (x j)) a b = ∏ j, (g j (b j) - g j (a j)) := by
  induction s with
  | zero =>
    rw [alternatingSum_zero_dim, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | succ s ih =>
    rw [alternatingSum_succ, Fin.prod_univ_succ]
    have hcons (t : ℝ) :
        (fun y ↦ ∏ j : Fin (s + 1), g j (Fin.cons t y j)) =
          fun y ↦ g 0 t * ∏ j : Fin s, g j.succ (y j) := by
      ext y
      simp [Fin.prod_univ_succ]
    simp_rw [hcons]
    have ih₀ := ih (fun j ↦ g j.succ) (a ∘ Fin.succ) (b ∘ Fin.succ)
    have hmul (c : ℝ) :
        alternatingSum (fun y ↦ c * ∏ j : Fin s, g j.succ (y j)) (a ∘ Fin.succ) (b ∘ Fin.succ) =
          c * alternatingSum (fun y ↦ ∏ j : Fin s, g j.succ (y j))
            (a ∘ Fin.succ) (b ∘ Fin.succ) := by
      simp only [alternatingSum_real_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hmul, hmul, ih₀]
    dsimp only [Function.comp_apply]
    ring

@[simp]
theorem alternatingSum_zero {F : Type*} [AddCommGroup F] (a b : Fin s → ℝ) :
    alternatingSum (0 : (Fin s → ℝ) → F) a b = 0 := by
  simp [alternatingSum]

/-- `MixedWeakDeriv.alternatingSum` is additive in the function argument. -/
theorem alternatingSum_add {F : Type*} [AddCommGroup F]
    (f g : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    alternatingSum (f + g) a b = alternatingSum f a b + alternatingSum g a b := by
  simp [alternatingSum, smul_add, Finset.sum_add_distrib]

/-- `MixedWeakDeriv.alternatingSum` commutes with subtraction. -/
theorem alternatingSum_sub {F : Type*} [AddCommGroup F]
    (f g : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    alternatingSum (f - g) a b = alternatingSum f a b - alternatingSum g a b := by
  simp [alternatingSum, smul_sub, Finset.sum_sub_distrib]

@[simp]
theorem alternatingSum_neg {F : Type*} [AddCommGroup F]
    (f : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    alternatingSum (-f) a b = -alternatingSum f a b := by
  simp [alternatingSum]

/-- `MixedWeakDeriv.alternatingSum` commutes with scalar multiplication. -/
theorem alternatingSum_smul {R F : Type*} [Ring R] [AddCommGroup F] [Module R F]
    (c : R) (f : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    alternatingSum (c • f) a b = c • alternatingSum f a b := by
  simp [alternatingSum, Finset.smul_sum, smul_comm _ c]

/-- An additive group homomorphism commutes with `MixedWeakDeriv.alternatingSum`. -/
theorem alternatingSum_map {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    (L : F →+ G) (f : (Fin s → ℝ) → F) (a b : Fin s → ℝ) :
    L (alternatingSum f a b) = alternatingSum (fun x ↦ L (f x)) a b := by
  simp [alternatingSum, map_sum, map_zsmul]

/-- If `f` is independent of coordinate `i`, then its alternating sum over any box vanishes. -/
theorem alternatingSum_eq_zero_of_independent {F : Type*} [AddCommGroup F]
    {f : (Fin s → ℝ) → F} (a b : Fin s → ℝ) (i : Fin s)
    (h : ∀ x y, (∀ j ≠ i, x j = y j) → f x = f y) :
    alternatingSum f a b = 0 := by
  classical
  rw [alternatingSum_def]
  refine Finset.sum_involution (fun u _ ↦ if i ∈ u then u.erase i else insert i u)
    (fun u _ ↦ ?_) (fun u _ hne ↦ ?_) (fun u _ ↦ Finset.mem_univ _) (fun u _ ↦ ?_)
  · by_cases hi : i ∈ u
    · have hcard : u.card = (u.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      have heq : f (boxCorner a b (u.erase i)) = f (boxCorner a b u) :=
        h _ _ fun j hj ↦ by simp [hj]
      simp only [hi, ↓reduceIte, hcard, pow_succ, mul_neg, mul_one, neg_smul, heq, neg_add_cancel]
    · have hcard : (insert i u).card = u.card + 1 := Finset.card_insert_of_notMem hi
      have heq : f (boxCorner a b (insert i u)) = f (boxCorner a b u) :=
        h _ _ fun j hj ↦ by simp [hj]
      simp only [hi, ↓reduceIte, hcard, pow_succ, mul_neg, mul_one, neg_smul, heq, add_neg_cancel]
  · intro heq
    by_cases hi : i ∈ u
    · simp only [hi, ↓reduceIte] at heq
      rw [← heq] at hi
      exact (Finset.notMem_erase i u) hi
    · simp only [hi, ↓reduceIte] at heq
      rw [← heq] at hi
      exact hi (Finset.mem_insert_self i u)
  · split_ifs with h1 h2 h3
    · exact absurd h2 (Finset.notMem_erase i u)
    · exact Finset.insert_erase h1
    · exact Finset.erase_insert h1
    · exact absurd (Finset.mem_insert_self i u) h3

end AlternatingSum

/-! ### Mixed partial derivatives of test functions -/

section MixedPartialTest

/-- Coordinate directional derivative operators on `𝓓(Ω, ℝ)` commute pairwise. -/
theorem lineDerivCLM_coord_commute {s : ℕ} {Ω : Opens (Fin s → ℝ)} (i j : Fin s) :
    Commute (TestFunction.lineDerivCLM ℝ (Pi.single i (1 : ℝ)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ))
      (TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) := by
  ext φ x
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
    congrArg (fun ψ : 𝓓(Ω, ℝ) ↦ (ψ : (Fin s → ℝ) → ℝ) x)
      (TestFunction.lineDerivOp_comm φ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)))

/-- The continuous linear operator on `𝓓(Ω, ℝ)` applying the mixed partial derivative
`∏_{j ∈ S} ∂_{e_j}`. -/
noncomputable def mixedPartialTestCLM {s : ℕ} {Ω : Opens (Fin s → ℝ)} (S : Finset (Fin s)) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  S.noncommProd (fun j ↦ TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)))
    fun _ _ _ _ _ ↦ lineDerivCLM_coord_commute _ _

/-- Definitional unfolding lemma for `MixedWeakDeriv.mixedPartialTestCLM`. -/
theorem mixedPartialTestCLM_def {s : ℕ} {Ω : Opens (Fin s → ℝ)} (S : Finset (Fin s)) :
    mixedPartialTestCLM (Ω := Ω) S =
      S.noncommProd (fun j ↦ TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)))
        fun _ _ _ _ _ ↦ lineDerivCLM_coord_commute _ _ :=
  rfl

@[simp]
theorem mixedPartialTestCLM_empty {s : ℕ} {Ω : Opens (Fin s → ℝ)} :
    mixedPartialTestCLM (Ω := Ω) ∅ = ContinuousLinearMap.id ℝ 𝓓(Ω, ℝ) :=
  rfl

@[simp]
theorem mixedPartialTestCLM_singleton {s : ℕ} {Ω : Opens (Fin s → ℝ)} (j : Fin s) :
    mixedPartialTestCLM (Ω := Ω) {j} = TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) := by
  simp [mixedPartialTestCLM]

/-- Inserting a fresh coordinate `j ∉ S` composes `mixedPartialTestCLM S` with `∂_{e_j}` on the
left. -/
theorem mixedPartialTestCLM_insert {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    {S : Finset (Fin s)} {j : Fin s} (hj : j ∉ S) :
    mixedPartialTestCLM (Ω := Ω) (insert j S) =
      TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) ∘L mixedPartialTestCLM S :=
  Finset.noncommProd_insert_of_notMem S j
    (fun k ↦ (TestFunction.lineDerivCLM ℝ (Pi.single k (1 : ℝ)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)))
    (fun _ _ _ _ _ ↦ lineDerivCLM_coord_commute _ _) hj

/-- Inserting a fresh coordinate `j ∉ S` composes `mixedPartialTestCLM S` with `∂_{e_j}` on the
right. -/
theorem mixedPartialTestCLM_insert' {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    {S : Finset (Fin s)} {j : Fin s} (hj : j ∉ S) :
    mixedPartialTestCLM (Ω := Ω) (insert j S) =
      mixedPartialTestCLM S ∘L TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) :=
  Finset.noncommProd_insert_of_notMem' S j
    (fun k ↦ (TestFunction.lineDerivCLM ℝ (Pi.single k (1 : ℝ)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)))
    (fun _ _ _ _ _ ↦ lineDerivCLM_coord_commute _ _) hj

/-- `MixedWeakDeriv.mixedPartialTestCLM` turns disjoint unions into composition. -/
theorem mixedPartialTestCLM_union {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    {S T : Finset (Fin s)} (hST : Disjoint S T) :
    mixedPartialTestCLM (Ω := Ω) (S ∪ T) =
      mixedPartialTestCLM S ∘L mixedPartialTestCLM T :=
  Finset.noncommProd_union_of_disjoint hST
    (fun k ↦ (TestFunction.lineDerivCLM ℝ (Pi.single k (1 : ℝ)) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)))
    (fun _ _ _ _ _ ↦ lineDerivCLM_coord_commute _ _)

/-- Mixed partial derivative operators on `𝓓(Ω, ℝ)` commute for arbitrary coordinate subsets. -/
theorem mixedPartialTestCLM_comm {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    (S T : Finset (Fin s)) (φ : 𝓓(Ω, ℝ)) :
    mixedPartialTestCLM S (mixedPartialTestCLM T φ) =
      mixedPartialTestCLM T (mixedPartialTestCLM S φ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hright :
        mixedPartialTestCLM (insert j S) (mixedPartialTestCLM T φ) =
          TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ))
            (mixedPartialTestCLM S (mixedPartialTestCLM T φ)) := by
      rw [mixedPartialTestCLM_insert hj, ContinuousLinearMap.comp_apply]
    have hleft :
        mixedPartialTestCLM T (mixedPartialTestCLM (insert j S) φ) =
          mixedPartialTestCLM T
            (TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) (mixedPartialTestCLM S φ)) := by
      rw [mixedPartialTestCLM_insert hj, ContinuousLinearMap.comp_apply]
    have hswap : ∀ (U : Finset (Fin s)) (ψ : 𝓓(Ω, ℝ)),
        TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) (mixedPartialTestCLM U ψ) =
          mixedPartialTestCLM U (TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) ψ) := by
      intro U ψ
      induction U using Finset.induction_on with
      | empty => simp
      | insert k U hk ihU =>
        rw [mixedPartialTestCLM_insert hk, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← ihU]
        have hcomm := congrArg
          (fun F : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) ↦ F ((mixedPartialTestCLM U) ψ))
          (lineDerivCLM_coord_commute (Ω := Ω) j k).eq
        simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using hcomm
    rw [hright, hleft, ih, hswap]

/-- Applying `MixedWeakDeriv.mixedPartialTestCLM S` shrinks or preserves topological support. -/
theorem tsupport_mixedPartialTestCLM_subset {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    (S : Finset (Fin s)) (φ : 𝓓(Ω, ℝ)) :
    tsupport ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) ⊆
      tsupport (φ : (Fin s → ℝ) → ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [mixedPartialTestCLM_insert hj, ContinuousLinearMap.comp_apply]
    refine Subset.trans ?_ ih
    simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
      TestFunction.tsupport_lineDerivOp_subset (mixedPartialTestCLM S φ) (Pi.single j (1 : ℝ))

private theorem lineDeriv_pi_prod {s : ℕ} {u : Fin s → ℝ → ℝ}
    (hu : ∀ j, Differentiable ℝ (u j)) (i : Fin s) (x : Fin s → ℝ) :
    lineDeriv ℝ (fun y : Fin s → ℝ ↦ ∏ j, u j (y j)) x (Pi.single i (1 : ℝ)) =
      ∏ j, if j = i then deriv (u j) (x j) else u j (x j) := by
  have heq :
      (fun t : ℝ ↦ ∏ j, u j ((x + t • (Pi.single i (1 : ℝ) : Fin s → ℝ)) j)) =
        fun t : ℝ ↦ u i (x i + t) * ∏ j ∈ Finset.univ.erase i, u j (x j) := by
    ext t
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ u j ((x + t • (Pi.single i (1 : ℝ) : Fin s → ℝ)) j)) (Finset.mem_univ i)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_erase] at hj
    simp [hj.1]
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ u i (x i + t) * ∏ j ∈ Finset.univ.erase i, u j (x j))
        (deriv (u i) (x i) * ∏ j ∈ Finset.univ.erase i, u j (x j)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have h0 : HasDerivAt (u i) (deriv (u i) (x i)) (x i + 0) := by
      simpa only [add_zero] using (hu i (x i)).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ u i (x i + t)) (deriv (u i) (x i)) 0 := by
      simpa only [Function.comp_def, mul_one] using h0.comp (0 : ℝ) hinner
    simpa using hcomp.mul_const (∏ j ∈ Finset.univ.erase i, u j (x j))
  have hline :
      HasLineDerivAt ℝ (fun y : Fin s → ℝ ↦ ∏ j, u j (y j))
        (deriv (u i) (x i) * ∏ j ∈ Finset.univ.erase i, u j (x j)) x (Pi.single i (1 : ℝ)) := by
    change HasDerivAt
      (fun t : ℝ ↦ ∏ j, u j ((x + t • (Pi.single i (1 : ℝ) : Fin s → ℝ)) j)) _ 0
    rw [heq]
    exact hderiv
  rw [hline.lineDeriv]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ if j = i then deriv (u j) (x j) else u j (x j)) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_erase] at hj
  simp [hj.1]

/-- Evaluation of `MixedWeakDeriv.mixedPartialTestCLM S` on a test function given as a
coordinatewise product of smooth 1D factors. -/
theorem mixedPartialTestCLM_apply_prod {s : ℕ} {Ω : Opens (Fin s → ℝ)}
    {φ : 𝓓(Ω, ℝ)} {ψ : Fin s → ℝ → ℝ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    (hφ : (φ : (Fin s → ℝ) → ℝ) = fun x ↦ ∏ j, ψ j (x j))
    (S : Finset (Fin s)) (x : Fin s → ℝ) :
    ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x =
      ∏ j, if j ∈ S then deriv (ψ j) (x j) else ψ j (x j) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [hφ]
  | insert i S hi ih =>
    have hcoe : ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) =
        fun y ↦ ∏ j, (if j ∈ S then deriv (ψ j) else ψ j) (y j) := by
      ext y
      rw [ih y]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
    rw [mixedPartialTestCLM_insert hi, ContinuousLinearMap.comp_apply,
      TestFunction.coe_lineDerivCLM, hcoe]
    have hdiff : ∀ j, Differentiable ℝ (if j ∈ S then deriv (ψ j) else ψ j) := fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        have hderiv_cd : ContDiff ℝ 1 (deriv (ψ j)) := by
          have := ((hψ j).fderiv_right (m := 1) (by simp)).clm_apply (contDiff_const (c := (1 : ℝ)))
          simpa [fderiv_apply_one_eq_deriv] using this
        exact hderiv_cd.differentiable one_ne_zero
      · simp only [hj, ↓reduceIte]
        exact (hψ j).differentiable (by simp)
    dsimp only
    rw [lineDeriv_pi_prod hdiff i x]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp only [hj, ↓reduceIte, Finset.mem_insert, false_or]
      split_ifs <;> rfl

private theorem coe_mixedPartialTestCLM_mono {s : ℕ} {Ω' Ω : Opens (Fin s → ℝ)}
    (hΩ : Ω' ≤ Ω) (S : Finset (Fin s)) (φ : 𝓓(Ω', ℝ)) :
    ((mixedPartialTestCLM S φ : 𝓓(Ω', ℝ)) : (Fin s → ℝ) → ℝ) =
      ((mixedPartialTestCLM S
        (⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩ : 𝓓(Ω, ℝ)) :
          𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert j S hj ih =>
    rw [mixedPartialTestCLM_insert hj, mixedPartialTestCLM_insert hj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TestFunction.coe_lineDerivCLM, TestFunction.coe_lineDerivCLM, ih]

end MixedPartialTest

/-! ### Weak mixed first-order derivatives -/

section HasWeakMixedDerivOn

variable {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure (Fin s → ℝ)} {Ω : Opens (Fin s → ℝ)} {f f' g g' : (Fin s → ℝ) → F}
  {S : Finset (Fin s)}

/-- `HasWeakMixedDerivOn μ Ω f g S` asserts that `g` is the distributional mixed first-order
partial derivative `∂^S f` on `Ω` relative to `μ`: the codomain `F` is complete, `f` and `g` are
locally integrable on `Ω`, and
`∫ x, (mixedPartialTestCLM S φ) x • f x ∂μ = (-1) ^ S.card • ∫ x, φ x • g x ∂μ`
for every test function `φ : 𝓓(Ω, ℝ)`. -/
def HasWeakMixedDerivOn (μ : Measure (Fin s → ℝ)) (Ω : Opens (Fin s → ℝ))
    (f g : (Fin s → ℝ) → F) (S : Finset (Fin s)) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • f x ∂μ =
        ((-1 : ℝ) ^ S.card) • ∫ x, (φ : (Fin s → ℝ) → ℝ) x • g x ∂μ

/-- Constructor-and-eliminator equivalence for `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem hasWeakMixedDerivOn_iff :
    HasWeakMixedDerivOn μ Ω f g S ↔
      CompleteSpace F ∧ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • f x ∂μ =
            ((-1 : ℝ) ^ S.card) • ∫ x, (φ : (Fin s → ℝ) → ℝ) x • g x ∂μ :=
  Iff.rfl

/-- The codomain of a weak mixed derivative is complete. -/
theorem HasWeakMixedDerivOn.completeSpace (h : HasWeakMixedDerivOn μ Ω f g S) :
    CompleteSpace F :=
  h.1

/-- A function admitting a weak mixed derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakMixedDerivOn.locallyIntegrableOn (h : HasWeakMixedDerivOn μ Ω f g S) :
    LocallyIntegrableOn f Ω μ :=
  h.2.1

/-- A weak mixed derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakMixedDerivOn.locallyIntegrableOn_deriv (h : HasWeakMixedDerivOn μ Ω f g S) :
    LocallyIntegrableOn g Ω μ :=
  h.2.2.1

/-- The distributional integration-by-parts identity defining
`MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.integral_eq (h : HasWeakMixedDerivOn μ Ω f g S) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • f x ∂μ =
      ((-1 : ℝ) ^ S.card) • ∫ x, (φ : (Fin s → ℝ) → ℝ) x • g x ∂μ :=
  h.2.2.2 φ

/-- For `S = ∅`, any locally integrable function is its own zero-order weak mixed derivative. -/
theorem hasWeakMixedDerivOn_empty_self [CompleteSpace F] (hf : LocallyIntegrableOn f Ω μ) :
    HasWeakMixedDerivOn μ Ω f f ∅ :=
  ⟨‹CompleteSpace F›, hf, hf, fun φ ↦ by simp⟩

/-- A zero-order (`S = ∅`) weak mixed derivative equals the original function almost everywhere on
`Ω`. -/
theorem hasWeakMixedDerivOn_empty_ae_eq (h : HasWeakMixedDerivOn μ Ω f g ∅) :
    f =ᵐ[μ.restrict Ω] g := by
  have := h.completeSpace
  have key : ∀ φ : (Fin s → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin s → ℝ)) → ∫ x, φ x • (f - g) x ∂μ = 0 := by
    intro φ hφ hφc hφs
    let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hi₁ : Integrable (fun x ↦ φ x • f x) μ :=
      Φ.integrable_smul h.locallyIntegrableOn
    have hi₂ : Integrable (fun x ↦ φ x • g x) μ :=
      Φ.integrable_smul h.locallyIntegrableOn_deriv
    have hsame : ∫ x, φ x • f x ∂μ = ∫ x, φ x • g x ∂μ := by
      simpa [Φ] using h.integral_eq Φ
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂, hsame, sub_self]
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.locallyIntegrableOn.sub h.locallyIntegrableOn_deriv) key
  exact (ae_restrict_iff' Ω.isOpen.measurableSet).2
    (hzero.mono fun _ hx hmem ↦ sub_eq_zero.1 (hx hmem))

/-- A singleton weak mixed derivative `{j}` is equivalent to a weak directional derivative along
the `j`-th standard coordinate vector `Pi.single j 1`. -/
theorem hasWeakMixedDerivOn_singleton_iff (j : Fin s) :
    HasWeakMixedDerivOn μ Ω f g {j} ↔
      HasWeakLineDerivOn μ Ω f g (Pi.single j (1 : ℝ)) := by
  rw [hasWeakMixedDerivOn_iff, hasWeakLineDerivOn_iff_testFunction]
  simp [mixedPartialTestCLM_singleton, neg_smul]

/-- Restriction to a smaller open set preserves `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.mono {Ω' : Opens (Fin s → ℝ)}
    (h : HasWeakMixedDerivOn μ Ω f g S) (hΩ : Ω' ≤ Ω) :
    HasWeakMixedDerivOn μ Ω' f g S := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.mono_set hΩ,
    h.locallyIntegrableOn_deriv.mono_set hΩ, fun φ ↦ ?_⟩
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
  have hcoeΦ : (Φ : (Fin s → ℝ) → ℝ) = φ := rfl
  rw [coe_mixedPartialTestCLM_mono hΩ S φ]
  simpa only [hcoeΦ] using h.integral_eq Φ

/-- Replacing `f` by an almost-everywhere equal function on `Ω` preserves
`MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.congr_ae (h : HasWeakMixedDerivOn μ Ω f g S)
    (hf : f =ᵐ[μ.restrict Ω] f') : HasWeakMixedDerivOn μ Ω f' g S := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.congr hf, h.locallyIntegrableOn_deriv,
    fun φ ↦ ?_⟩
  rw [← h.integral_eq φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hf] with x hx
  by_cases hxΩ : x ∈ (Ω : Set (Fin s → ℝ))
  · rw [hx hxΩ]
  · have hnot : x ∉ tsupport ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) :=
      fun hmem ↦ hxΩ ((mixedPartialTestCLM S φ).tsupport_subset hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul]

/-- Replacing `g` by an almost-everywhere equal function on `Ω` preserves
`MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.congr_ae_deriv (h : HasWeakMixedDerivOn μ Ω f g S)
    (hg : g =ᵐ[μ.restrict Ω] g') : HasWeakMixedDerivOn μ Ω f g' S := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.congr hg,
    fun φ ↦ ?_⟩
  rw [h.integral_eq φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hg] with x hx
  by_cases hxΩ : x ∈ (Ω : Set (Fin s → ℝ))
  · rw [hx hxΩ]
  · have hnot : x ∉ tsupport (φ : (Fin s → ℝ) → ℝ) :=
      fun hmem ↦ hxΩ (φ.tsupport_subset hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul]

/-- Two weak mixed derivatives of the same function on `Ω` agree almost everywhere on `Ω`. -/
theorem HasWeakMixedDerivOn.ae_eq {g₁ g₂ : (Fin s → ℝ) → F}
    (h₁ : HasWeakMixedDerivOn μ Ω f g₁ S)
    (h₂ : HasWeakMixedDerivOn μ Ω f g₂ S) : g₁ =ᵐ[μ.restrict Ω] g₂ := by
  have := h₁.completeSpace
  have key : ∀ φ : (Fin s → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin s → ℝ)) → ∫ x, φ x • (g₁ - g₂) x ∂μ = 0 := by
    intro φ hφ hφc hφs
    let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hi₁ : Integrable (fun x ↦ φ x • g₁ x) μ :=
      Φ.integrable_smul h₁.locallyIntegrableOn_deriv
    have hi₂ : Integrable (fun x ↦ φ x • g₂ x) μ :=
      Φ.integrable_smul h₂.locallyIntegrableOn_deriv
    have hpow : ((-1 : ℝ) ^ S.card) • ∫ x, φ x • g₁ x ∂μ =
        ((-1 : ℝ) ^ S.card) • ∫ x, φ x • g₂ x ∂μ :=
      (h₁.integral_eq Φ).symm.trans (h₂.integral_eq Φ)
    have hne : ((-1 : ℝ) ^ S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsame : ∫ x, φ x • g₁ x ∂μ = ∫ x, φ x • g₂ x ∂μ := smul_right_injective F hne hpow
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂, hsame, sub_self]
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h₁.locallyIntegrableOn_deriv.sub h₂.locallyIntegrableOn_deriv) key
  exact (ae_restrict_iff' Ω.isOpen.measurableSet).2
    (hzero.mono fun _ hx hmem ↦ sub_eq_zero.1 (hx hmem))

/-- The zero function has weak mixed derivative `0` for every coordinate subset `S`. -/
@[simp]
theorem hasWeakMixedDerivOn_zero [CompleteSpace F] :
    HasWeakMixedDerivOn μ Ω (0 : (Fin s → ℝ) → F) (0 : (Fin s → ℝ) → F) S :=
  ⟨‹CompleteSpace F›, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ ↦ by simp⟩

/-- A constant function has weak mixed derivative `0` for any nonempty coordinate subset `S`
when `μ` is an additive Haar measure. -/
theorem hasWeakMixedDerivOn_const_of_nonempty [CompleteSpace F] [μ.IsAddHaarMeasure]
    (hS : S.Nonempty) (c : F) :
    HasWeakMixedDerivOn μ Ω (fun _ ↦ c) (0 : (Fin s → ℝ) → F) S := by
  refine ⟨‹CompleteSpace F›, locallyIntegrableOn_const c, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
  rcases hS with ⟨j, hj⟩
  have hsplit : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
  let ψ : 𝓓(Ω, ℝ) := mixedPartialTestCLM (S.erase j) φ
  have hleft :
      ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) =
        fun x ↦ lineDeriv ℝ (ψ : (Fin s → ℝ) → ℝ) x (Pi.single j (1 : ℝ)) := by
    conv_lhs => rw [hsplit, mixedPartialTestCLM_insert (Finset.notMem_erase j S)]
    exact TestFunction.coe_lineDerivCLM ψ (Pi.single j (1 : ℝ))
  have hw :=
    (hasWeakLineDerivOn_const (μ := μ) (Ω := Ω) (v := Pi.single j (1 : ℝ)) c)
  rw [hleft, hw.integral_lineDeriv_smul_eq_neg_integral_smul ψ]
  simp

/-- Addition preserves `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.add (h₁ : HasWeakMixedDerivOn μ Ω f g S)
    (h₂ : HasWeakMixedDerivOn μ Ω f' g' S) :
    HasWeakMixedDerivOn μ Ω (f + f') (g + g') S := by
  refine ⟨h₁.completeSpace, h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn,
    h₁.locallyIntegrableOn_deriv.add h₂.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  have hleft :
      ∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • (f + f') x ∂μ =
        (∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • f x ∂μ) +
          ∫ x, ((mixedPartialTestCLM S φ : 𝓓(Ω, ℝ)) : (Fin s → ℝ) → ℝ) x • f' x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add
      ((mixedPartialTestCLM S φ).integrable_smul h₁.locallyIntegrableOn)
      ((mixedPartialTestCLM S φ).integrable_smul h₂.locallyIntegrableOn)
  have hright :
      ∫ x, (φ : (Fin s → ℝ) → ℝ) x • (g + g') x ∂μ =
        (∫ x, (φ : (Fin s → ℝ) → ℝ) x • g x ∂μ) +
          ∫ x, (φ : (Fin s → ℝ) → ℝ) x • g' x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add (φ.integrable_smul h₁.locallyIntegrableOn_deriv)
      (φ.integrable_smul h₂.locallyIntegrableOn_deriv)
  rw [hleft, hright, smul_add, h₁.integral_eq φ, h₂.integral_eq φ]

/-- Negation preserves `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.neg (h : HasWeakMixedDerivOn μ Ω f g S) :
    HasWeakMixedDerivOn μ Ω (-f) (-g) S := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.neg, h.locallyIntegrableOn_deriv.neg,
    fun φ ↦ ?_⟩
  simp only [Pi.neg_apply, smul_neg, integral_neg, h.integral_eq φ]

/-- Subtraction preserves `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.sub (h₁ : HasWeakMixedDerivOn μ Ω f g S)
    (h₂ : HasWeakMixedDerivOn μ Ω f' g' S) :
    HasWeakMixedDerivOn μ Ω (f - f') (g - g') S := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication preserves `MixedWeakDeriv.HasWeakMixedDerivOn`. -/
theorem HasWeakMixedDerivOn.const_smul (h : HasWeakMixedDerivOn μ Ω f g S) (c : ℝ) :
    HasWeakMixedDerivOn μ Ω (c • f) (c • g) S := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.smul c, h.locallyIntegrableOn_deriv.smul c,
    fun φ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_comm _ c, integral_smul, h.integral_eq φ]

/-- Inductive insertion step: if `g₁ = ∂^S f` and `g₁₂ = ∂_{e_j} g₁` weakly on `Ω` with
`j ∉ S`, then `g₁₂ = ∂^{insert j S} f` weakly on `Ω`. -/
theorem HasWeakMixedDerivOn.insert {g₁ g₁₂ : (Fin s → ℝ) → F} {j : Fin s}
    (h : HasWeakMixedDerivOn μ Ω f g₁ S)
    (hj : HasWeakLineDerivOn μ Ω g₁ g₁₂ (Pi.single j (1 : ℝ))) (hnot : j ∉ S) :
    HasWeakMixedDerivOn μ Ω f g₁₂ (Insert.insert j S) := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, hj.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (Pi.single j (1 : ℝ)) φ
  have hcomp :
      mixedPartialTestCLM (Insert.insert j S) φ = mixedPartialTestCLM S ψ := by
    rw [mixedPartialTestCLM_insert' hnot, ContinuousLinearMap.comp_apply]
  rw [hcomp, h.integral_eq ψ]
  have hψcoe :
      (ψ : (Fin s → ℝ) → ℝ) = fun x ↦ lineDeriv ℝ (φ : (Fin s → ℝ) → ℝ) x (Pi.single j 1) :=
    TestFunction.coe_lineDerivCLM φ (Pi.single j 1)
  rw [hψcoe, hj.integral_lineDeriv_smul_eq_neg_integral_smul φ, Finset.card_insert_of_notMem hnot,
    pow_succ, mul_neg, mul_one, neg_smul, smul_neg]

end HasWeakMixedDerivOn

end MixedWeakDeriv
