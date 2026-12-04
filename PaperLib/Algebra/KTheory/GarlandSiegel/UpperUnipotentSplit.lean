/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift

/-!
# Exact Central Cover Splitting over Level-Three Upper Unitriangular Subgroups

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift`, the exact
homomorphic splitting of real central extensions over the level-`3` upper unitriangular congruence
subgroup at rank `5 ≤ N`:

1. **Column Filtration `colCongSub F₀ N m` of `upperCongSub F₀ N`**:
   defines `ColTri m`, `colCongSub F₀ N m`, and `upperCongSub F₀ N = colCongSub F₀ N N`, proving
   closure under multiplication (`colTri_mul`) and inversion (`colTri_inv`) by triangular column
   elimination.
2. **Exact Group Homomorphism `upperSplit` Splitting `coverBase` (`5 ≤ N`)**:
   factors any element of `colCongSub F₀ N (m + 1)` uniquely into its `m`-th off-diagonal column
   `colBase` times a tail in `colCongSub F₀ N m`, lifts columns via `rootLift`, verifies exact
   conjugation compatibility across columns using `rootLift_chain` and `rootLift_comm`, and
   constructs `upperSplit : upperCongSub F₀ N →* CentralCover (congElem F₀ N) α` satisfying
   `(upperSplit hN u).base = u.1`.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit

universe u

/-! ### 1. Column Filtration of the Level-`3` Upper Unitriangular Subgroup -/

/-- Upper unitriangular matrix predicate with active off-diagonal columns strictly below `m`
(`\label{def:gs-uus-upper}`). -/
@[expose]
def ColTri {N : ℕ} {R : Type u} [CommRing R] (m : ℕ) (A : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i : Fin N, A i i = 1) ∧
    (∀ i j : Fin N, j < i → A i j = 0) ∧
    (∀ i j : Fin N, i < j → m ≤ j.1 → A i j = 0)

/-- The identity matrix satisfies `ColTri m` (`\label{def:gs-uus-upper}`). -/
@[simp]
theorem colTri_one {N : ℕ} {R : Type u} [CommRing R] (m : ℕ) :
    ColTri m (1 : Matrix (Fin N) (Fin N) R) :=
  ⟨fun _ ↦ Matrix.one_apply_eq _,
    fun _ _ hji ↦ Matrix.one_apply_ne (ne_of_gt hji),
    fun _ _ hij _ ↦ Matrix.one_apply_ne (ne_of_lt hij)⟩

/-- Closure of `ColTri m` under matrix multiplication (`\label{prop:gs-uus-col}`). -/
theorem colTri_mul {N : ℕ} {R : Type u} [CommRing R] {m : ℕ}
    {A B : Matrix (Fin N) (Fin N) R} (hA : ColTri m A) (hB : ColTri m B) :
    ColTri m (A * B) := by
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hmj ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, one_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.2.1 i k hlt, zero_mul]
      · rw [hB.2.1 k i hgt, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : k < i
    · rw [hA.2.1 i k hik, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hik)
      rw [hB.2.1 k j hjk, mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · rw [hB.2.2 k j hkj hmj, mul_zero]
    · rw [hA.2.2 i k hij hmj, zero_mul]
    · rw [hB.2.1 k j hjk, mul_zero]

/-- Unitriangularity of a left inverse `B` satisfying `B * A = 1` for upper unitriangular `A`
(`\label{prop:gs-uus-col}`). -/
theorem upper_tri_inv {N : ℕ} {R : Type u} [CommRing R]
    {A B : Matrix (Fin N) (Fin N) R} (hBA : B * A = 1)
    (hAdiag : ∀ i : Fin N, A i i = 1) (hAlow : ∀ i j : Fin N, j < i → A i j = 0) :
    (∀ i : Fin N, B i i = 1) ∧ ∀ i j : Fin N, j < i → B i j = 0 := by
  have hBlow : ∀ s : ℕ, ∀ i j : Fin N, j.1 = s → j < i → B i j = 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro i j hjs hji
      have hz : (B * A) i j = 0 := by
        rw [hBA]
        exact Matrix.one_apply_ne (ne_of_gt hji)
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at hz
      · rw [hAdiag j, mul_one] at hz
        exact hz
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hik : k < i := lt_trans hlt hji
          rw [ih k.1 (hjs ▸ hlt) i k rfl hik, zero_mul]
        · rw [hAlow k j hgt, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  refine ⟨fun i ↦ ?_, fun i j hji ↦ hBlow j.1 i j rfl hji⟩
  have hone : (B * A) i i = 1 := by
    rw [hBA]
    exact Matrix.one_apply_eq i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hone
  · rwa [hAdiag i, mul_one] at hone
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hBlow k.1 i k rfl hlt, zero_mul]
    · rw [hAlow k i hgt, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Left-inverse preservation `B * A = 1 → ColTri m A → ColTri m B`
(`\label{prop:gs-uus-col}`). -/
theorem colTri_inv {N : ℕ} {R : Type u} [CommRing R] {m : ℕ}
    {A B : Matrix (Fin N) (Fin N) R} (hBA : B * A = 1) (hA : ColTri m A) :
    ColTri m B := by
  obtain ⟨hBdiag, hBlow⟩ := upper_tri_inv hBA hA.1 hA.2.1
  refine ⟨hBdiag, hBlow, fun i j hij hmj ↦ ?_⟩
  have hz : (B * A) i j = 0 := by
    rw [hBA]
    exact Matrix.one_apply_ne (ne_of_lt hij)
  rw [Matrix.mul_apply, Finset.sum_eq_single j] at hz
  · rwa [hA.1 j, mul_one] at hz
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [hA.2.2 k j hlt hmj, mul_zero]
    · rw [hA.2.1 k j hgt, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Subgroup of `congElem F₀ N` consisting of upper unitriangular matrices with active columns
strictly below `m` (`\label{def:gs-uus-upper}`). -/
@[expose]
def colCongSub (F₀ : Type u) [Field F₀] (N m : ℕ) : Subgroup (congElem F₀ N) where
  carrier := {γ | ColTri m γ.1.1.1}
  one_mem' := colTri_one m
  mul_mem' {a b} ha hb := colTri_mul ha hb
  inv_mem' {a} ha := by
    have hBA : (a⁻¹).1.1.1 * a.1.1.1 = 1 :=
      congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (inv_mul_cancel a)
    exact colTri_inv hBA ha

/-- Membership characterization for `colCongSub F₀ N m` (`\label{def:gs-uus-upper}`). -/
@[simp]
theorem mem_colCongSub {F₀ : Type u} [Field F₀] {N m : ℕ} {γ : congElem F₀ N} :
    γ ∈ colCongSub F₀ N m ↔ ColTri m γ.1.1.1 :=
  Iff.rfl

/-- Full level-`3` upper unitriangular subgroup `colCongSub F₀ N N ≤ congElem F₀ N`
(`\label{def:gs-uus-upper}`). -/
@[expose]
def upperCongSub (F₀ : Type u) [Field F₀] (N : ℕ) : Subgroup (congElem F₀ N) :=
  colCongSub F₀ N N

/-- Membership characterization for `upperCongSub F₀ N` (`\label{prop:gs-uus-col}`). -/
@[simp]
theorem mem_upperCongSub {F₀ : Type u} [Field F₀] {N : ℕ} {γ : congElem F₀ N} :
    γ ∈ upperCongSub F₀ N ↔
      (∀ i : Fin N, γ.1.1.1 i i = 1) ∧ ∀ i j : Fin N, j < i → γ.1.1.1 i j = 0 := by
  rw [upperCongSub, mem_colCongSub, ColTri]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun _ j _ hNj ↦ False.elim (by omega)⟩⟩

/-! ### 2. Column Factorization and Exact Splitting `upperSplit` (`5 ≤ N`) -/

private def castCol {N m : ℕ} (hm : m < N) (t : Fin m) : Fin N :=
  ⟨t.1, lt_trans t.2 hm⟩

private theorem castCol_ne {N m : ℕ} (hm : m < N) (t : Fin m) :
    castCol hm t ≠ ⟨m, hm⟩ :=
  fin_ne_val (ne_of_lt t.2)

private def colBase (F₀ : Type u) [Field F₀] {N m : ℕ} (hm : m < N)
    (c : Fin m → 𝓞 F₀) : congElem F₀ N :=
  finProd m fun t ↦ congTransvec F₀ (castCol_ne hm t) (c t)

private theorem colBase_coe (F₀ : Type u) [Field F₀] {N m : ℕ} (hm : m < N)
    (c : Fin m → 𝓞 F₀) :
    (colBase F₀ hm c).1.1.1 =
      1 + ∑ t : Fin m, Matrix.single (castCol hm t) ⟨m, hm⟩ (3 * c t) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      (finProd k fun t : Fin k ↦
          congTransvec F₀ (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)).1.1.1 =
        1 + ∑ t : Fin k,
          Matrix.single (castCol hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩) ⟨m, hm⟩
            (3 * c ⟨t.1, lt_of_lt_of_le t.2 hk⟩) := by
    intro k hk
    induction k with
    | zero => simp [finProd_zero]
    | succ k ih =>
        let f : Fin (k + 1) → congElem F₀ N := fun t ↦
          congTransvec F₀ (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        change (finProd (k + 1) f).1.1.1 = _
        rw [finProd_succ]
        change (finProd k (f ∘ Fin.castSucc)).1.1.1 * (f (Fin.last k)).1.1.1 = _
        have hf_eq : (f ∘ Fin.castSucc) = fun t : Fin k ↦
            congTransvec F₀ (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩) := rfl
        have hf_last : (f (Fin.last k)).1.1.1 =
            Matrix.transvection (castCol hm ⟨k, hk⟩) ⟨m, hm⟩ (3 * c ⟨k, hk⟩) := rfl
        rw [hf_eq, ih (Nat.le_of_succ_le hk), hf_last]
        dsimp only [Matrix.transvection]
        rw [mul_add, mul_one, add_mul, one_mul, Finset.sum_mul]
        have hzero : (∑ x : Fin k,
            Matrix.single (castCol hm ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩)
              (⟨m, hm⟩ : Fin N) (3 * c ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩) *
              Matrix.single (castCol hm ⟨k, hk⟩) (⟨m, hm⟩ : Fin N) (3 * c ⟨k, hk⟩)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦
            single_mul_ne (castCol_ne hm ⟨k, hk⟩).symm _ _
        rw [hzero, add_zero, Fin.sum_univ_castSucc]
        simp [add_assoc]
  exact hstep m le_rfl

private theorem colBase_mem (F₀ : Type u) [Field F₀] {N m : ℕ} (hm : m < N)
    (c : Fin m → 𝓞 F₀) :
    colBase F₀ hm c ∈ colCongSub F₀ N (m + 1) := by
  rw [mem_colCongSub, colBase_coe]
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hmj ↦ ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    suffices hz : (∑ t : Fin m, Matrix.single (castCol hm t) ⟨m, hm⟩ (3 * c t) i i) = 0 by
      rw [hz, add_zero]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hti : castCol hm t = i
    · subst hti
      simp [(castCol_ne hm t).symm]
    · simp [hti]
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hti : castCol hm t = i
    · subst hti
      have hlt : j.1 < t.1 := hji
      have hne : (⟨m, hm⟩ : Fin N) ≠ j := fin_ne_val (ne_of_gt (lt_trans hlt t.2))
      simp [hne]
    · simp [hti]
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : (⟨m, hm⟩ : Fin N) ≠ j := fin_ne_val (ne_of_lt hmj)
    by_cases hti : castCol hm t = i
    · simp [hti, hne]
    · simp [hti]

private theorem colBase_add (F₀ : Type u) [Field F₀] {N m : ℕ} (hm : m < N)
    (c d : Fin m → 𝓞 F₀) :
    colBase F₀ hm (c + d) = colBase F₀ hm c * colBase F₀ hm d := by
  dsimp [colBase]
  have hterm : (fun t : Fin m ↦ congTransvec F₀ (castCol_ne hm t) (c t + d t)) =
      fun t ↦ congTransvec F₀ (castCol_ne hm t) (c t) *
        congTransvec F₀ (castCol_ne hm t) (d t) := by
    funext t
    exact (congTransvec_add F₀ (castCol_ne hm t) (c t) (d t)).symm
  change finProd m (fun t ↦ congTransvec F₀ (castCol_ne hm t) (c t + d t)) = _
  rw [hterm]
  refine finProd_mul m fun s t ↦ ?_
  exact congTransvec_comm F₀ (castCol_ne hm s) (castCol_ne hm t)
    (castCol_ne hm t).symm (castCol_ne hm s) _ _

private theorem colBase_zero (F₀ : Type u) [Field F₀] {N m : ℕ} (hm : m < N) :
    colBase F₀ hm (0 : Fin m → 𝓞 F₀) = 1 := by
  dsimp [colBase]
  have hone : (fun t : Fin m ↦ congTransvec F₀ (castCol_ne hm t) 0) = fun _ ↦ 1 := by
    funext t
    exact congTransvec_zero F₀ (castCol_ne hm t)
  change finProd m (fun t ↦ congTransvec F₀ (castCol_ne hm t) 0) = 1
  rw [hone, finProd_one]

private def colCover {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀) :
    CentralCover (congElem F₀ N) α :=
  finProd m fun t ↦ rootLift hN (α := α) (castCol_ne hm t) (c t)

private theorem colCover_base {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀) :
    (colCover hN (α := α) hm c).base = colBase F₀ hm c := by
  change coverBase (α := α) (colCover hN hm c) = colBase F₀ hm c
  rw [colCover, colBase, finProd_map (coverBase (α := α))]
  congr 1
  funext t
  exact rootLift_base hN (castCol_ne hm t) (c t)

private theorem colCover_add {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {m : ℕ} (hm : m < N) (c d : Fin m → 𝓞 F₀) :
    colCover hN (α := α) hm (c + d) = colCover hN hm c * colCover hN hm d := by
  dsimp [colCover]
  have hterm : (fun t : Fin m ↦ rootLift hN (α := α) (castCol_ne hm t) (c t + d t)) =
      fun t ↦ rootLift hN (α := α) (castCol_ne hm t) (c t) *
        rootLift hN (α := α) (castCol_ne hm t) (d t) := by
    funext t
    exact (rootLift_add hN (castCol_ne hm t) (c t) (d t)).symm
  change finProd m (fun t ↦ rootLift hN (castCol_ne hm t) (c t + d t)) = _
  rw [hterm]
  refine finProd_mul m fun s t ↦ ?_
  exact rootLift_comm hN (castCol_ne hm s) (castCol_ne hm t)
    (castCol_ne hm t).symm (castCol_ne hm s) _ _

private def colCoord {F₀ : Type u} [Field F₀] {N m : ℕ} (hm : m < N)
    (γ : congElem F₀ N) : Fin m → 𝓞 F₀ :=
  fun t ↦ threeQuot γ (castCol_ne hm t)

private theorem colCoord_base {F₀ : Type u} [Field F₀] [CharZero F₀] {N m : ℕ} (hm : m < N)
    (c : Fin m → 𝓞 F₀) :
    colCoord hm (colBase F₀ hm c) = c := by
  funext t
  refine (eq_threeQuot (colBase F₀ hm c) (castCol_ne hm t) ?_).symm
  rw [colBase_coe, Matrix.add_apply, Matrix.one_apply_ne (castCol_ne hm t), zero_add,
    Matrix.sum_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    have hne : castCol hm s ≠ castCol hm t :=
      fin_ne_val (fun hv ↦ hst (Fin.ext hv))
    simp [hne]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

private theorem tail_mem_col {F₀ : Type u} [Field F₀] {N m : ℕ} (hm : m < N)
    {u : congElem F₀ N} (hu : u ∈ colCongSub F₀ N (m + 1)) :
    (colBase F₀ hm (-colCoord hm u)) * u ∈ colCongSub F₀ N m := by
  have hmem_succ : (colBase F₀ hm (-colCoord hm u)) * u ∈ colCongSub F₀ N (m + 1) :=
    (colCongSub F₀ N (m + 1)).mul_mem (colBase_mem F₀ hm _) hu
  rw [mem_colCongSub] at hmem_succ ⊢
  refine ⟨hmem_succ.1, hmem_succ.2.1, fun i j hij hmj ↦ ?_⟩
  by_cases hjm : j.1 = m
  · have hi_lt : i.1 < m := by omega
    let ti : Fin m := ⟨i.1, hi_lt⟩
    have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm
    subst hj_eq
    change ((colBase F₀ hm (-colCoord hm u)).1.1.1 * u.1.1.1) i ⟨m, hm⟩ = 0
    rw [colBase_coe, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply, Matrix.sum_apply]
    have hsum : (∑ t : Fin m,
        (Matrix.single (castCol hm t) (⟨m, hm⟩ : Fin N) (3 * ((-colCoord hm u) t)) *
          u.1.1.1) i ⟨m, hm⟩) = -u.1.1.1 i ⟨m, hm⟩ := by
      rw [Finset.sum_eq_single ti]
      · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m, hm⟩]
        · have hi_fin : castCol hm ti = i := Fin.ext rfl
          simp only [hi_fin, Matrix.single_apply_same, hu.1 ⟨m, hm⟩, mul_one, Pi.neg_apply,
            mul_neg]
          dsimp [colCoord, ti]
          have hq : threeQuot u (castCol_ne hm ⟨i.1, hi_lt⟩) =
              threeQuot u (ne_of_lt hij) := by
            congr 1
          rw [hq, mul_threeQuot]
        · intro k _ hkm
          have hi_fin : castCol hm ti = i := Fin.ext rfl
          simp [hi_fin, hkm.symm]
        · intro hm_univ
          exact False.elim (hm_univ (Finset.mem_univ _))
      · intro s _ hsti
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hs_ne : castCol hm s ≠ i :=
          fun heq ↦ hsti (Fin.ext (congrArg (Fin.val (n := N)) heq))
        simp [hs_ne]
      · intro hti
        exact False.elim (hti (Finset.mem_univ ti))
    rw [hsum, add_neg_cancel]
  · exact hmem_succ.2.2 i j hij (by omega)

private theorem conj_base_mem {F₀ : Type u} [Field F₀] {N m n : ℕ} (hm : m ≤ n) (hn : n < N)
    {v : congElem F₀ N} (hv : v ∈ colCongSub F₀ N m) (c : Fin n → 𝓞 F₀) :
    ∃ d : Fin n → 𝓞 F₀, v * colBase F₀ hn c * v⁻¹ = colBase F₀ hn d := by
  have hvi : v⁻¹ ∈ colCongSub F₀ N m := (colCongSub F₀ N m).inv_mem hv
  let w := v * colBase F₀ hn c * v⁻¹
  refine ⟨colCoord hn w, congElem_ext ?_⟩
  let nIdx : Fin N := ⟨n, hn⟩
  have hvn : v.1.1.1 * (colBase F₀ hn c).1.1.1 * (v⁻¹).1.1.1 =
      1 + ∑ t : Fin n,
        (v.1.1.1 * Matrix.single (castCol hn t) nIdx (3 * c t)) * (v⁻¹).1.1.1 := by
    have hv_inv : v.1.1.1 * (v⁻¹).1.1.1 = 1 :=
      congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (mul_inv_cancel v)
    rw [colBase_coe, mul_add, mul_one, add_mul, hv_inv, Finset.mul_sum, Finset.sum_mul]
  have hcol_vinv :
      ∀ k : Fin N, (v⁻¹).1.1.1 nIdx k = if nIdx = k then 1 else 0 := by
    intro k
    rcases lt_trichotomy k nIdx with hlt | rfl | hgt
    · simp only [ne_of_gt hlt, ↓reduceIte]
      exact hvi.2.1 nIdx k hlt
    · simp only [↓reduceIte]
      exact hvi.1 _
    · simp only [ne_of_lt hgt, ↓reduceIte]
      exact hvi.2.2 nIdx k hgt (le_trans hm (le_of_lt hgt))
  have hmat : w.1.1.1 = 1 + ∑ s : Fin n,
      Matrix.single (castCol hn s) nIdx (w.1.1.1 (castCol hn s) nIdx) := by
    apply Matrix.ext
    intro i j
    have hw_def : w.1.1.1 = v.1.1.1 * (colBase F₀ hn c).1.1.1 * (v⁻¹).1.1.1 := rfl
    by_cases hjn : j = nIdx
    · subst hjn
      by_cases hin : i.1 < n
      · let si : Fin n := ⟨i.1, hin⟩
        rw [Matrix.add_apply, Matrix.one_apply_ne (fin_ne_val (ne_of_lt hin)), zero_add,
          Matrix.sum_apply, Finset.sum_eq_single si]
        · have hi_eq : castCol hn si = i := Fin.ext rfl
          simp [hi_eq]
        · intro s _ hssi
          have hs_ne : castCol hn s ≠ i :=
            fun heq ↦ hssi (Fin.ext (congrArg (Fin.val (n := N)) heq))
          simp [hs_ne]
        · intro hsi
          exact False.elim (hsi (Finset.mem_univ si))
      · have hin_le : n ≤ i.1 := not_lt.mp hin
        have hsum_z : (∑ t : Fin n,
            ((v.1.1.1 * Matrix.single (castCol hn t) nIdx (3 * c t)) *
              (v⁻¹).1.1.1) i nIdx) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single (castCol hn t)]
          · by_cases hkn : k = nIdx
            · subst hkn
              simp only [Matrix.single_apply_same]
              have hti : castCol hn t < i :=
                show (castCol hn t).1 < i.1 from lt_of_lt_of_le t.2 hin_le
              rw [hv.2.1 i (castCol hn t) hti, zero_mul, zero_mul]
            · simp [Ne.symm hkn]
          · intro l _ hlt
            simp [Ne.symm hlt]
          · intro ht
            exact False.elim (ht (Finset.mem_univ _))
        have hrhs_z : (∑ s : Fin n,
            Matrix.single (castCol hn s) nIdx
              (w.1.1.1 (castCol hn s) nIdx) i nIdx) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hs_ne : castCol hn s ≠ i :=
            fin_ne_val (ne_of_lt (lt_of_lt_of_le s.2 hin_le))
          simp [hs_ne]
        conv_lhs => rw [hw_def, hvn, Matrix.add_apply, Matrix.sum_apply, hsum_z]
        conv_rhs => rw [Matrix.add_apply, Matrix.sum_apply, hrhs_z]
    · have hsum_z : (∑ t : Fin n,
          ((v.1.1.1 * Matrix.single (castCol hn t) nIdx (3 * c t)) *
            (v⁻¹).1.1.1) i j) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_eq_single nIdx]
        · simp only [hcol_vinv j, Ne.symm hjn, ↓reduceIte, mul_zero]
        · intro k _ hkn
          rw [Matrix.mul_apply]
          have hz : (∑ x : Fin N, v.1.1.1 i x *
              Matrix.single (castCol hn t) nIdx (3 * c t) x k) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hxt : x = castCol hn t
            · subst hxt
              simp [Ne.symm hkn]
            · simp [Ne.symm hxt]
          rw [hz, zero_mul]
        · intro hnu
          exact False.elim (hnu (Finset.mem_univ _))
      have hrhs_z : (∑ s : Fin n,
          Matrix.single (castCol hn s) nIdx
            (w.1.1.1 (castCol hn s) nIdx) i j) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hsi : castCol hn s = i
        · simp [hsi, Ne.symm hjn]
        · simp [hsi]
      conv_lhs => rw [hw_def, hvn, Matrix.add_apply, Matrix.sum_apply, hsum_z]
      conv_rhs => rw [Matrix.add_apply, Matrix.sum_apply, hrhs_z]
  rw [hmat, colBase_coe]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp [colCoord]
  rw [mul_threeQuot]

private theorem root_conj_col {F₀ : Type u} [Field F₀] [CharZero F₀]
    {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {p q : Fin N} (hpq : p < q) {n : ℕ} (hqn : q.1 < n) (hn : n < N)
    (r : 𝓞 F₀) (c : Fin n → 𝓞 F₀) :
    rootLift hN (α := α) (ne_of_lt hpq) r * colCover hN hn c *
        (rootLift hN (α := α) (ne_of_lt hpq) r)⁻¹ =
      colCover hN hn (colCoord hn (congTransvec F₀ (ne_of_lt hpq) r * colBase F₀ hn c *
        (congTransvec F₀ (ne_of_lt hpq) r)⁻¹)) := by
  let g := rootLift hN (α := α) (ne_of_lt hpq) r
  let qFin : Fin n := ⟨q.1, hqn⟩
  let pFin : Fin n := ⟨p.1, lt_trans hpq hqn⟩
  let d : Fin n → 𝓞 F₀ := c + fun t ↦ if t = pFin then 3 * r * c qFin else 0
  have hpn_ne : p ≠ ⟨n, hn⟩ := fin_ne_val (ne_of_lt (lt_trans hpq hqn))
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      g * (finProd k fun t : Fin k ↦
          rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * g⁻¹ =
        (finProd k fun t : Fin k ↦
          rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) *
        (if q.1 < k then rootLift hN (α := α) hpn_ne (3 * r * c qFin) else 1) := by
    intro k hk
    induction k with
    | zero => simp [finProd_zero]
    | succ k ih =>
        let f : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
          rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        change g * finProd (k + 1) f * g⁻¹ = finProd (k + 1) f * _
        rw [finProd_succ]
        let tk : Fin n := ⟨k, hk⟩
        let xk := rootLift hN (α := α) (castCol_ne hn tk) (c tk)
        have hfxk : f (Fin.last k) = xk := rfl
        rw [hfxk]
        have hconj_mul : g * (finProd k (f ∘ Fin.castSucc) * xk) * g⁻¹ =
            (g * finProd k (f ∘ Fin.castSucc) * g⁻¹) * (g * xk * g⁻¹) := by group
        have ihk := ih (Nat.le_of_succ_le hk)
        have hf_eq : (f ∘ Fin.castSucc) = fun t : Fin k ↦
            rootLift hN (α := α)
              (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩) := rfl
        rw [hconj_mul, hf_eq, ihk]
        by_cases hqk_eq : q.1 = k
        · have hnot : ¬ q.1 < k := by omega
          have hlt_succ : q.1 < k + 1 := by omega
          simp only [hnot, ↓reduceIte, mul_one, hlt_succ]
          have hgxk : g * xk * g⁻¹ =
              xk * rootLift hN (α := α) hpn_ne (3 * r * c qFin) := by
            have htk_eq : tk = qFin := Fin.ext hqk_eq.symm
            dsimp [g, xk]
            rw [htk_eq]
            have hch : ⁅rootLift hN (α := α) (ne_of_lt hpq) r,
                rootLift hN (α := α) (castCol_ne hn qFin) (c qFin)⁆ =
                rootLift hN (α := α) hpn_ne (3 * r * c qFin) := by
              have hrl : rootLift hN (α := α) (castCol_ne hn qFin) (c qFin) =
                  rootLift hN (α := α) (fin_ne_val (ne_of_lt hqn) : q ≠ ⟨n, hn⟩) (c qFin) := by
                cases q
                rfl
              rw [hrl]
              exact rootLift_chain hN (ne_of_lt hpq) _ hpn_ne r (c qFin)
            have hextra := rootLift_comm (α := α) hN (castCol_ne hn qFin) hpn_ne
              hpn_ne.symm (castCol_ne hn qFin) (c qFin) (3 * r * c qFin)
            calc rootLift hN (α := α) (ne_of_lt hpq) r *
                  rootLift hN (castCol_ne hn qFin) (c qFin) *
                  (rootLift hN (ne_of_lt hpq) r)⁻¹
                = ⁅rootLift hN (ne_of_lt hpq) r,
                    rootLift hN (castCol_ne hn qFin) (c qFin)⁆ *
                    rootLift hN (castCol_ne hn qFin) (c qFin) := by
                      rw [commutatorElement_def]
                      group
              _ = rootLift hN (castCol_ne hn qFin) (c qFin) *
                    rootLift hN hpn_ne (3 * r * c qFin) := by
                      rw [hch, hextra.symm.eq]
          rw [hgxk]
          group
        · have hgxk : g * xk * g⁻¹ = xk := by
            have hcomm : Commute g xk :=
              rootLift_comm hN (ne_of_lt hpq) (castCol_ne hn tk)
                (fun heq ↦ hqk_eq (congrArg Fin.val heq)) hpn_ne r (c tk)
            rw [hcomm.eq]
            group
          rw [hgxk]
          by_cases hqk : q.1 < k
          · have hlt_succ : q.1 < k + 1 := by omega
            simp only [hqk, ↓reduceIte, hlt_succ]
            have hextra := rootLift_comm (α := α) hN hpn_ne (castCol_ne hn tk)
              (castCol_ne hn tk).symm hpn_ne (3 * r * c qFin) (c tk)
            rw [mul_assoc, hextra.eq, ← mul_assoc]
          · have hnot_succ : ¬ q.1 < k + 1 := by omega
            simp [hqk, hnot_succ]
  have hlhs : g * colCover hN (α := α) hn c * g⁻¹ = colCover hN hn d := by
    have hs := hstep n le_rfl
    simp only [hqn, ↓reduceIte] at hs
    have hextra_eq : rootLift hN (α := α) hpn_ne (3 * r * c qFin) =
        colCover hN hn (fun t ↦ if t = pFin then 3 * r * c qFin else 0) := by
      have hprod_single : ∀ (k : ℕ) (hk : k ≤ n),
          (finProd k fun t : Fin k ↦
            rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (if (⟨t.1, lt_of_lt_of_le t.2 hk⟩ : Fin n) = pFin then
                3 * r * c qFin else 0)) =
          if p.1 < k then rootLift hN (α := α) hpn_ne (3 * r * c qFin) else 1 := by
        intro k hk
        induction k with
        | zero => simp [finProd_zero]
        | succ k ih =>
            let fs : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
              rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
                (if (⟨t.1, lt_of_lt_of_le t.2 hk⟩ : Fin n) = pFin then
                  3 * r * c qFin else 0)
            change finProd (k + 1) fs = _
            rw [finProd_succ]
            have hfs_eq : (fs ∘ Fin.castSucc) = fun t : Fin k ↦
                rootLift hN (α := α)
                  (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
                  (if (⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩ : Fin n) = pFin then
                    3 * r * c qFin else 0) := rfl
            rw [hfs_eq, ih (Nat.le_of_succ_le hk)]
            dsimp [fs]
            by_cases hpk_eq : p.1 = k
            · have hnot : ¬ p.1 < k := by omega
              have hlt : p.1 < k + 1 := by omega
              have ht_eq : (⟨k, hk⟩ : Fin n) = pFin := Fin.ext hpk_eq.symm
              simp only [hnot, ↓reduceIte, one_mul, ht_eq, hlt]
              cases p
              dsimp at hpk_eq
              subst hpk_eq
              rfl
            · have ht_ne : (⟨k, hk⟩ : Fin n) ≠ pFin :=
                fun heq ↦ hpk_eq (congrArg Fin.val heq).symm
              simp only [ht_ne, ↓reduceIte, rootLift_zero, mul_one]
              by_cases hpk : p.1 < k
              · have hlt : p.1 < k + 1 := by omega
                simp [hpk, hlt]
              · have hnot : ¬ p.1 < k + 1 := by omega
                simp [hpk, hnot]
      have hps := hprod_single n le_rfl
      have hp_lt_n : p.1 < n := lt_trans hpq hqn
      simp only [hp_lt_n, ↓reduceIte] at hps
      exact hps.symm
    have hcc : (finProd n fun t : Fin n ↦
        rootLift hN (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩)
          (c ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩)) = colCover hN hn c := rfl
    rw [hcc] at hs
    rw [hs, hextra_eq, ← colCover_add]
  have hbase_eq : colBase F₀ hn d =
      congTransvec F₀ (ne_of_lt hpq) r * colBase F₀ hn c *
        (congTransvec F₀ (ne_of_lt hpq) r)⁻¹ := by
    have hb := congrArg CentralCover.base hlhs
    change coverBase (α := α) (g * colCover hN hn c * g⁻¹) =
      (colCover hN hn d).base at hb
    rw [map_mul, map_mul, map_inv, coverBase_apply, coverBase_apply, rootLift_base,
      colCover_base, colCover_base] at hb
    exact hb.symm
  rw [hlhs, ← hbase_eq, colCoord_base]

private theorem col_conj_col {F₀ : Type u} [Field F₀] [CharZero F₀]
    {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    {m n : ℕ} (hmn : m < n) (hn : n < N)
    (b : Fin m → 𝓞 F₀) (c : Fin n → 𝓞 F₀) :
    colCover hN (α := α) (lt_trans hmn hn) b * colCover hN hn c *
        (colCover hN (α := α) (lt_trans hmn hn) b)⁻¹ =
      colCover hN hn (colCoord hn (colBase F₀ (lt_trans hmn hn) b * colBase F₀ hn c *
        (colBase F₀ (lt_trans hmn hn) b)⁻¹)) := by
  let hmN : m < N := lt_trans hmn hn
  have hstep : ∀ (k : ℕ) (hk : k ≤ m) (ca : Fin n → 𝓞 F₀),
      (finProd k fun t : Fin k ↦
          rootLift hN (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * colCover hN hn ca *
        (finProd k fun t : Fin k ↦
          rootLift hN (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩))⁻¹ =
      colCover hN hn (colCoord hn
        ((finProd k fun t : Fin k ↦
            congTransvec F₀ (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * colBase F₀ hn ca *
          (finProd k fun t : Fin k ↦
            congTransvec F₀ (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩))⁻¹)) := by
    intro k hk ca
    induction k generalizing ca with
    | zero => simp [finProd_zero, colCoord_base]
    | succ k ih =>
        let fp : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
          rootLift hN (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        let fb : Fin (k + 1) → congElem F₀ N := fun t ↦
          congTransvec F₀ (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        change finProd (k + 1) fp * colCover hN hn ca * (finProd (k + 1) fp)⁻¹ =
          colCover hN hn (colCoord hn (finProd (k + 1) fb * colBase F₀ hn ca *
            (finProd (k + 1) fb)⁻¹))
        rw [finProd_succ, finProd_succ]
        let tk : Fin m := ⟨k, hk⟩
        let pk : Fin N := castCol hmN tk
        let qm : Fin N := ⟨m, hmN⟩
        have hpq : pk < qm := hk
        let rk := rootLift hN (α := α) (ne_of_lt hpq) (b tk)
        let bk := congTransvec F₀ (ne_of_lt hpq) (b tk)
        let P := finProd k (fp ∘ Fin.castSucc)
        let B := finProd k (fb ∘ Fin.castSucc)
        have hfp_last : fp (Fin.last k) = rk := rfl
        have hfb_last : fb (Fin.last k) = bk := rfl
        rw [hfp_last, hfb_last]
        have hassoc : (P * rk) * colCover hN hn ca * (P * rk)⁻¹ =
            P * (rk * colCover hN hn ca * rk⁻¹) * P⁻¹ := by group
        have hbk_mem : bk ∈ colCongSub F₀ N (m + 1) := by
          rw [mem_colCongSub]
          refine ⟨fun i ↦ ?_, fun i l hil ↦ ?_, fun i l hil hml ↦ ?_⟩
          · rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
            by_cases hpi : pk = i
            · subst hpi
              simp [(ne_of_lt hpq).symm]
            · simp [hpi]
          · rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
              Matrix.one_apply_ne (ne_of_gt hil), zero_add]
            by_cases hpi : pk = i
            · subst hpi
              have hlt : l.1 < k := hil
              have hne : qm ≠ l := fin_ne_val (ne_of_gt (lt_trans hlt hk))
              simp [hne]
            · simp [hpi]
          · rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
              Matrix.one_apply_ne (ne_of_lt hil), zero_add]
            have hne : qm ≠ l := fin_ne_val (ne_of_lt hml)
            by_cases hpi : pk = i
            · simp [hpi, hne]
            · simp [hpi]
        obtain ⟨cb, hcb⟩ := conj_base_mem (by omega : m + 1 ≤ n) hn hbk_mem ca
        have hrk_conj := root_conj_col (α := α) hN hpq hmn hn (b tk) ca
        have ihk := ih (Nat.le_of_succ_le hk) cb
        change (P * rk) * colCover hN hn ca * (P * rk)⁻¹ =
          colCover hN hn (colCoord hn ((B * bk) * colBase F₀ hn ca * (B * bk)⁻¹))
        rw [hassoc, hrk_conj, hcb, colCoord_base]
        have hb_assoc : (B * bk) * colBase F₀ hn ca * (B * bk)⁻¹ =
            B * (bk * colBase F₀ hn ca * bk⁻¹) * B⁻¹ := by group
        rw [hb_assoc, hcb]
        exact ihk
  exact hstep m le_rfl c

private def colSplitRaw {F₀ : Type u} [Field F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] :
    (m : ℕ) → (hm : m ≤ N) → colCongSub F₀ N m → CentralCover (congElem F₀ N) α
  | 0, _, _ => 1
  | m + 1, hm, u =>
      colCover hN hm (colCoord hm u.1) *
        colSplitRaw hN m (by omega)
          ⟨colBase F₀ hm (-colCoord hm u.1) * u.1, tail_mem_col hm u.2⟩

private theorem colSplit_props {F₀ : Type u} [Field F₀] [CharZero F₀]
    {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] :
    ∀ (m : ℕ) (hm : m ≤ N),
      (∀ u : colCongSub F₀ N m, (colSplitRaw hN (α := α) m hm u).base = u.1) ∧
      (∀ (n : ℕ) (_hmn : m ≤ n) (hn : n < N) (v : colCongSub F₀ N m) (c : Fin n → 𝓞 F₀),
        colSplitRaw hN (α := α) m hm v * colCover hN hn c *
            (colSplitRaw hN (α := α) m hm v)⁻¹ =
          colCover hN hn (colCoord hn (v.1 * colBase F₀ hn c * v.1⁻¹))) ∧
      (∀ u v : colCongSub F₀ N m,
        colSplitRaw hN (α := α) m hm (u * v) =
          colSplitRaw hN m hm u * colSplitRaw hN m hm v)
  | 0, _ => by
      have hu_one : ∀ u : colCongSub F₀ N 0, u.1 = 1 := fun u ↦ by
        apply congElem_ext
        apply Matrix.ext
        intro i j
        change u.1.1.1 i j = (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [u.2.2.2 i j hij (Nat.zero_le _), Matrix.one_apply_ne (ne_of_lt hij)]
        · rw [u.2.1 i, Matrix.one_apply_eq]
        · rw [u.2.2.1 i j hji, Matrix.one_apply_ne (ne_of_gt hji)]
      refine ⟨fun u ↦ (hu_one u).symm, fun n _ hn v c ↦ ?_,
        fun _ _ ↦ (mul_one (1 : CentralCover (congElem F₀ N) α)).symm⟩
      dsimp [colSplitRaw]
      rw [hu_one v]
      simp [colCoord_base]
  | m + 1, hm => by
      obtain ⟨ih_base, ih_conj, ih_mul⟩ := colSplit_props (F₀ := F₀) (α := α) hN m (by omega)
      have hbase : ∀ u : colCongSub F₀ N (m + 1),
          (colSplitRaw hN (α := α) (m + 1) hm u).base = u.1 := fun u ↦ by
        dsimp [colSplitRaw]
        change (colCover hN hm (colCoord hm u.1)).base *
          (colSplitRaw hN m _ _).base = u.1
        rw [colCover_base, ih_base]
        have hinv : colBase F₀ hm (colCoord hm u.1) * colBase F₀ hm (-colCoord hm u.1) = 1 := by
          rw [← colBase_add, add_neg_cancel, colBase_zero]
        calc colBase F₀ hm (colCoord hm u.1) * (colBase F₀ hm (-colCoord hm u.1) * u.1)
            = (colBase F₀ hm (colCoord hm u.1) * colBase F₀ hm (-colCoord hm u.1)) * u.1 := by
                group
          _ = u.1 := by rw [hinv, one_mul]
      have hconj : ∀ (n : ℕ) (hmn : m + 1 ≤ n) (hn : n < N) (v : colCongSub F₀ N (m + 1))
          (c : Fin n → 𝓞 F₀),
          colSplitRaw hN (α := α) (m + 1) hm v * colCover hN hn c *
              (colSplitRaw hN (α := α) (m + 1) hm v)⁻¹ =
            colCover hN hn (colCoord hn (v.1 * colBase F₀ hn c * v.1⁻¹)) := by
        intro n hmn hn v c
        dsimp [colSplitRaw]
        let t : colCongSub F₀ N m :=
          ⟨colBase F₀ hm (-colCoord hm v.1) * v.1, tail_mem_col hm v.2⟩
        have hv_decomp : v.1 = colBase F₀ hm (colCoord hm v.1) * t.1 := by
          dsimp [t]
          have hinv : colBase F₀ hm (colCoord hm v.1) * colBase F₀ hm (-colCoord hm v.1) = 1 := by
            rw [← colBase_add, add_neg_cancel, colBase_zero]
          calc v.1 = 1 * v.1 := (one_mul _).symm
            _ = (colBase F₀ hm (colCoord hm v.1) * colBase F₀ hm (-colCoord hm v.1)) * v.1 := by
                  rw [hinv]
            _ = colBase F₀ hm (colCoord hm v.1) * (colBase F₀ hm (-colCoord hm v.1) * v.1) := by
                  group
        obtain ⟨cb, hcb⟩ := conj_base_mem (by omega : m ≤ n) hn t.2 c
        let hm_le : m ≤ N := Nat.le_of_succ_le hm
        have hassoc : (colCover hN (α := α) hm (colCoord hm v.1) * colSplitRaw hN m hm_le t) *
            colCover hN hn c *
              (colCover hN hm (colCoord hm v.1) * colSplitRaw hN m hm_le t)⁻¹ =
            colCover hN hm (colCoord hm v.1) *
              (colSplitRaw hN m hm_le t * colCover hN hn c * (colSplitRaw hN m hm_le t)⁻¹) *
              (colCover hN hm (colCoord hm v.1))⁻¹ := by group
        rw [hassoc, ih_conj n (by omega) hn t c, hcb, colCoord_base,
          col_conj_col hN (by omega : m < n) hn (colCoord hm v.1) cb, ← hcb]
        have hbase_assoc : v.1 * colBase F₀ hn c * v.1⁻¹ =
            colBase F₀ hm (colCoord hm v.1) * (t.1 * colBase F₀ hn c * t.1⁻¹) *
              (colBase F₀ hm (colCoord hm v.1))⁻¹ := by
          conv_lhs => rw [hv_decomp]
          group
        rw [hbase_assoc]
      refine ⟨hbase, hconj, fun u v ↦ ?_⟩
      let cu := colCoord hm u.1
      let cv := colCoord hm v.1
      let tu : colCongSub F₀ N m := ⟨colBase F₀ hm (-cu) * u.1, tail_mem_col hm u.2⟩
      let tv : colCongSub F₀ N m := ⟨colBase F₀ hm (-cv) * v.1, tail_mem_col hm v.2⟩
      have hu_eq : u.1 = colBase F₀ hm cu * tu.1 := by
        dsimp [tu]
        have hinv : colBase F₀ hm cu * colBase F₀ hm (-cu) = 1 := by
          rw [← colBase_add, add_neg_cancel, colBase_zero]
        calc u.1 = (colBase F₀ hm cu * colBase F₀ hm (-cu)) * u.1 := by rw [hinv, one_mul]
          _ = colBase F₀ hm cu * (colBase F₀ hm (-cu) * u.1) := by group
      have hv_eq : v.1 = colBase F₀ hm cv * tv.1 := by
        dsimp [tv]
        have hinv : colBase F₀ hm cv * colBase F₀ hm (-cv) = 1 := by
          rw [← colBase_add, add_neg_cancel, colBase_zero]
        calc v.1 = (colBase F₀ hm cv * colBase F₀ hm (-cv)) * v.1 := by rw [hinv, one_mul]
          _ = colBase F₀ hm cv * (colBase F₀ hm (-cv) * v.1) := by group
      obtain ⟨cw, hcw⟩ := conj_base_mem le_rfl hm tu.2 cv
      have huv_eq : u.1 * v.1 = colBase F₀ hm (cu + cw) * (tu * tv).1 := by
        change u.1 * v.1 = colBase F₀ hm (cu + cw) * (tu.1 * tv.1)
        rw [hu_eq, hv_eq, colBase_add]
        calc colBase F₀ hm cu * tu.1 * (colBase F₀ hm cv * tv.1)
            = colBase F₀ hm cu * (tu.1 * colBase F₀ hm cv * tu.1⁻¹) * (tu.1 * tv.1) := by group
          _ = colBase F₀ hm cu * colBase F₀ hm cw * (tu.1 * tv.1) := by rw [hcw]
      have hcoord_uv : colCoord hm (u.1 * v.1) = cu + cw := by
        funext s
        refine (eq_threeQuot (u.1 * v.1) (castCol_ne hm s) ?_).symm
        have hsm_lt : castCol hm s < ⟨m, hm⟩ := s.2
        have htail_zero : (tu * tv).1.1.1 (castCol hm s) ⟨m, hm⟩ = 0 :=
          (tu * tv).2.2.2 (castCol hm s) ⟨m, hm⟩ hsm_lt le_rfl
        have hprod_mat : (u.1 * v.1).1.1.1 =
            (colBase F₀ hm (cu + cw)).1.1.1 * (tu * tv).1.1.1 :=
          congrArg (fun g : congElem F₀ N ↦ g.1.1.1) huv_eq
        rw [hprod_mat, colBase_coe, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply,
          htail_zero, zero_add, Matrix.sum_apply, Finset.sum_eq_single s]
        · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [Matrix.single_apply_same, (tu * tv).2.1 ⟨m, hm⟩, mul_one, Pi.add_apply]
          · intro k _ hkm
            simp [hkm.symm]
          · intro hmu
            exact False.elim (hmu (Finset.mem_univ _))
        · intro t _ hts
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have ht_ne : castCol hm t ≠ castCol hm s :=
            fin_ne_val (fun hv ↦ hts (Fin.ext hv))
          simp [ht_ne]
        · intro hs
          exact False.elim (hs (Finset.mem_univ s))
      have htail_uv :
          (⟨colBase F₀ hm (-colCoord hm (u.1 * v.1)) * (u.1 * v.1),
              tail_mem_col hm (u * v).2⟩ : colCongSub F₀ N m) = tu * tv := by
        apply Subtype.ext
        dsimp
        rw [hcoord_uv, huv_eq]
        have hinv : colBase F₀ hm (-(cu + cw)) * colBase F₀ hm (cu + cw) = 1 := by
          rw [← colBase_add, neg_add_cancel, colBase_zero]
        calc colBase F₀ hm (-(cu + cw)) * (colBase F₀ hm (cu + cw) * (tu * tv).1)
            = (colBase F₀ hm (-(cu + cw)) * colBase F₀ hm (cu + cw)) * (tu * tv).1 := by group
          _ = (tu * tv).1 := by rw [hinv, one_mul]
      let hm_le : m ≤ N := Nat.le_of_succ_le hm
      dsimp [colSplitRaw]
      rw [htail_uv, hcoord_uv, colCover_add, ih_mul tu tv]
      have hconj_tu := ih_conj m le_rfl hm tu cv
      rw [hcw, colCoord_base] at hconj_tu
      calc colCover hN (α := α) hm cu * colCover hN hm cw *
            (colSplitRaw hN m hm_le tu * colSplitRaw hN m hm_le tv)
          = colCover hN hm cu *
              (colSplitRaw hN m hm_le tu * colCover hN hm cv *
                (colSplitRaw hN m hm_le tu)⁻¹) *
              colSplitRaw hN m hm_le tu * colSplitRaw hN m hm_le tv := by
                rw [hconj_tu]
                group
        _ = (colCover hN hm cu * colSplitRaw hN m hm_le tu) *
              (colCover hN hm cv * colSplitRaw hN m hm_le tv) := by group

/-- Existence of a group homomorphism `upperCongSub F₀ N →* CentralCover (congElem F₀ N) α`
splitting `coverBase` (`5 ≤ N`) (`\label{thm:gs-uus-split}`). -/
theorem exists_upper_split {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    ∃ φ : upperCongSub F₀ N →* CentralCover (congElem F₀ N) α,
      ∀ u : upperCongSub F₀ N, (φ u).base = u.1 :=
  ⟨MonoidHom.mk' (colSplitRaw hN N le_rfl) (colSplit_props hN N le_rfl).2.2,
    (colSplit_props hN N le_rfl).1⟩

/-- Exact group homomorphism `upperCongSub F₀ N →* CentralCover (congElem F₀ N) α` splitting
`coverBase` over the level-`3` upper unitriangular congruence subgroup (`5 ≤ N`)
(`\label{thm:gs-uus-split}`). -/
@[expose]
def upperSplit {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] :
    upperCongSub F₀ N →* CentralCover (congElem F₀ N) α :=
  Classical.choose (exists_upper_split hN α)

/-- Base-section property `(upperSplit hN u).base = u.1` (`\label{thm:gs-uus-split}`). -/
@[simp]
theorem upperSplit_base {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] (u : upperCongSub F₀ N) :
    (upperSplit hN (α := α) u).base = u.1 :=
  Classical.choose_spec (exists_upper_split hN α) u

/-! ### 3. Concrete Rational Ground Witness (`F₀ = ℚ`, `N = 5`, `α = 0`) -/

/-- Ground witness exercising `ColTri`, `colCongSub`, `upperCongSub`, and `upperSplit` over `ℚ` at
rank `5` (`\label{prop:gs-uus-ground}`). -/
theorem ground_upper_split :
    let hne : (0 : Fin 5) ≠ 1 := fin_ne_val (by omega : (0 : ℕ) ≠ 1)
    let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
    ColTri 2 (1 : Matrix (Fin 5) (Fin 5) (𝓞 ℚ)) ∧
      congTransvec ℚ hne 1 ∈ upperCongSub ℚ 5 ∧
      (@upperSplit ℚ _ _ 5 le_rfl 0 hinst 1).base = 1 := by
  let hne : (0 : Fin 5) ≠ 1 := fin_ne_val (by omega : (0 : ℕ) ≠ 1)
  let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
  refine ⟨colTri_one 2, ?_, @upperSplit_base ℚ _ _ 5 le_rfl 0 hinst 1⟩
  rw [mem_upperCongSub]
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
    by_cases hi : (0 : Fin 5) = i
    · subst hi
      simp [hne.symm]
    · simp [hi]
  · rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply_ne (ne_of_gt hji), zero_add]
    by_cases hi : (0 : Fin 5) = i
    · subst hi
      exact False.elim (Nat.not_lt_zero j.1 hji)
    · simp [hi]

end PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit

end
