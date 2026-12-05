/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith

/-!
# Closed-Form Alternating `p`-Cube Chains and First Two Boundary Laws

Constructs the alternating-gap `p`-cube chains `cubeChainA p k` (degree `2k + 1`) and
`cubeChainB hp k` (degree `2k + 2`) in `CubeChains 1 p`, the general finite-chain transition sum
`transition_sum_AB`, and proves over exact `ℤ`:

1. `dTensor (cubeChainA p 0) = [1]^p - [0]^p`,
2. `dTensor (cubeChainB hp k) = cyclicShift hp (cubeChainA p k) - cubeChainA p k`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapter VII.
-/

public noncomputable section

open Finset PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeAlternating

/-! ### Closed-Form `p`-Cube Chains `cubeChainA` and `cubeChainB` -/

section CubeChainsAB

/-- Evaluation of a finite sum of `Finsupp`s at a point. -/
lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- Vertex `{0}` of `Δ^1`. -/
def v0 : NEFinset 1 := neSingleton (0 : Fin 2)

/-- Vertex `{1}` of `Δ^1`. -/
def v1 : NEFinset 1 := neSingleton (1 : Fin 2)

/-- Top edge `{0, 1}` of `Δ^1`. -/
def ve : NEFinset 1 := neUniv 1

lemma v0_val : v0.1 = {(0 : Fin 2)} := by simp [v0]

lemma v1_val : v1.1 = {(1 : Fin 2)} := by simp [v1]

lemma ve_val : ve.1 = {(0 : Fin 2), 1} := by ext x; fin_cases x <;> simp [ve]

lemma neFinset1_eq_cases (s : NEFinset 1) : s = v0 ∨ s = v1 ∨ s = ve := by
  by_cases h0 : (0 : Fin 2) ∈ s.1 <;> by_cases h1 : (1 : Fin 2) ∈ s.1
  · right; right; apply Subtype.ext; rw [ve_val]; ext x; fin_cases x <;> simp [h0, h1]
  · left; apply Subtype.ext; rw [v0_val]; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; apply Subtype.ext; rw [v1_val]; ext x; fin_cases x <;> simp [h0, h1]
  · exfalso; obtain ⟨x, hx⟩ := s.2; fin_cases x <;> contradiction

lemma v0_ne_v1 : v0 ≠ v1 := by
  intro h; have h1 := congrArg Subtype.val h; rw [v0_val, v1_val] at h1
  have : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h1 ▸ Finset.mem_singleton_self 0
  exact absurd this (by decide)

lemma v0_ne_ve : v0 ≠ ve := by
  intro h; have h1 := congrArg Subtype.val h; rw [v0_val, ve_val] at h1
  have : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h1.symm ▸ (by decide)
  exact absurd this (by decide)

lemma v1_ne_ve : v1 ≠ ve := by
  intro h; have h1 := congrArg Subtype.val h; rw [v1_val, ve_val] at h1
  have : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h1.symm ▸ (by decide)
  exact absurd this (by decide)

@[simp] lemma neDeg_v0 : neDeg v0 = 0 := by rw [neDeg_eq, v0_val]; decide

@[simp] lemma neDeg_v1 : neDeg v1 = 0 := by rw [neDeg_eq, v1_val]; decide

@[simp] lemma neDeg_ve : neDeg ve = 1 := by rw [neDeg_eq, ve_val]; decide

/-- Number of edge entries `ve` in a `p`-cube basis tuple `w : CubeBasis 1 p`. -/
def eCount {p : ℕ} (w : CubeBasis 1 p) : ℕ :=
  (Finset.univ.filter (fun i : Fin p ↦ w i = ve)).card

theorem eCount_eq {p : ℕ} (w : CubeBasis 1 p) :
    eCount w = (Finset.univ.filter (fun i : Fin p ↦ w i = ve)).card := by rfl

/-- Number of edge entries `ve` strictly before coordinate `i`. -/
def eBefore {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) : ℕ :=
  (Finset.univ.filter (fun j : Fin p ↦ j < i ∧ w j = ve)).card

theorem eBefore_eq {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) :
    eBefore w i = (Finset.univ.filter (fun j : Fin p ↦ j < i ∧ w j = ve)).card := by rfl

lemma totDeg_eq_eCount {p : ℕ} (w : CubeBasis 1 p) : totDeg w = eCount w := by
  rw [totDeg_eq]; unfold eCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases neFinset1_eq_cases (w i) with h | h | h <;> simp [h, v0_ne_ve, v1_ne_ve]

lemma prefixDeg_eq_eBefore {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) :
    prefixDeg w i = eBefore w i := by
  rw [prefixDeg_eq]; unfold eBefore
  rw [Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i
  · rcases neFinset1_eq_cases (w j) with h | h | h <;> simp [h, hji, v0_ne_ve, v1_ne_ve]
  · simp [hji]

/-- Parity-goodness predicate `goodA w i`: coordinate `i` matches `v0` after an even number of
edges and `v1` after an odd number of edges. -/
def goodA {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) : Prop :=
  w i = if Even (eBefore w i) then v0 else v1

theorem goodA_iff {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) :
    goodA w i ↔ w i = if Even (eBefore w i) then v0 else v1 := by rfl

/-- Type-A alternating-gap predicate (`v0, v1, v0, ..., v1`). -/
def isTypeA {p : ℕ} (w : CubeBasis 1 p) : Prop :=
  ∀ i : Fin p, w i ≠ ve → goodA w i

theorem isTypeA_iff {p : ℕ} (w : CubeBasis 1 p) :
    isTypeA w ↔ ∀ i : Fin p, w i ≠ ve → goodA w i := by rfl

/-- Type-B alternating-gap predicate (`v1, v0, v1, ..., v0`). -/
def isTypeB {p : ℕ} (w : CubeBasis 1 p) : Prop :=
  ∀ i : Fin p, w i ≠ ve → w i = if Even (eBefore w i) then v1 else v0

theorem isTypeB_iff {p : ℕ} (w : CubeBasis 1 p) :
    isTypeB w ↔ ∀ i : Fin p, w i ≠ ve → w i = if Even (eBefore w i) then v1 else v0 := by rfl

instance instDecidableGoodA {p : ℕ} (w : CubeBasis 1 p) (i : Fin p) : Decidable (goodA w i) :=
  inferInstanceAs (Decidable (w i = if Even (eBefore w i) then v0 else v1))

instance instDecidableIsTypeA {p : ℕ} (w : CubeBasis 1 p) : Decidable (isTypeA w) :=
  inferInstanceAs (Decidable (∀ i : Fin p, w i ≠ ve → goodA w i))

instance instDecidableIsTypeB {p : ℕ} (w : CubeBasis 1 p) : Decidable (isTypeB w) :=
  inferInstanceAs (Decidable (∀ i : Fin p, w i ≠ ve →
    w i = if Even (eBefore w i) then v1 else v0))

lemma not_goodA_iff {p : ℕ} {w : CubeBasis 1 p} {i : Fin p} (hi : w i ≠ ve) :
    ¬ goodA w i ↔ w i = if Even (eBefore w i) then v1 else v0 := by
  unfold goodA
  rcases neFinset1_eq_cases (w i) with h | h | h
  · rw [h]; split_ifs <;> simp [v0_ne_v1]
  · rw [h]; split_ifs <;> simp [v0_ne_v1.symm]
  · exact absurd h hi

/-- Closed-form alternating-gap `p`-cube chain `A(k)` of odd total degree `2k + 1` in
`CubeChains 1 p`, corresponding to the even-degree cyclic-resolution generator `e_{2k}`
(`\label{def:sct-wcc-ab}`). -/
def cubeChainA (p k : ℕ) : CubeChains 1 p :=
  ∑ w ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦ eCount w = 2 * k + 1 ∧ isTypeA w),
    Finsupp.single w 1

theorem cubeChainA_eq (p k : ℕ) :
    cubeChainA p k =
      ∑ w ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦ eCount w = 2 * k + 1 ∧ isTypeA w),
        Finsupp.single w 1 := by rfl

/-- Closed-form alternating-gap `p`-cube chain `B(k)` of even total degree `2k + 2` in
`CubeChains 1 p`, corresponding to the odd-degree cyclic-resolution generator `e_{2k + 1}`
(`\label{def:sct-wcc-ab}`). -/
def cubeChainB {p : ℕ} (hp : 0 < p) (k : ℕ) : CubeChains 1 p :=
  ∑ w ∈ Finset.univ.filter
      (fun w : CubeBasis 1 p ↦ w ⟨0, hp⟩ = ve ∧ eCount w = 2 * k + 2 ∧ isTypeB w),
    Finsupp.single w 1

theorem cubeChainB_eq {p : ℕ} (hp : 0 < p) (k : ℕ) :
    cubeChainB hp k =
      ∑ w ∈ Finset.univ.filter
          (fun w : CubeBasis 1 p ↦ w ⟨0, hp⟩ = ve ∧ eCount w = 2 * k + 2 ∧ isTypeB w),
        Finsupp.single w 1 := by rfl

lemma isPureDeg_cubeChainA (p k : ℕ) : IsPureDeg (2 * k + 1) (cubeChainA p k) := by
  unfold cubeChainA
  refine isPureDeg_sum fun w hw ↦ isPureDeg_single ?_ 1
  rw [totDeg_eq_eCount]; exact (Finset.mem_filter.1 hw).2.1

lemma isPureDeg_cubeChainB {p : ℕ} (hp : 0 < p) (k : ℕ) :
    IsPureDeg (2 * k + 2) (cubeChainB hp k) := by
  unfold cubeChainB
  refine isPureDeg_sum fun w hw ↦ isPureDeg_single ?_ 1
  rw [totDeg_eq_eCount]; exact (Finset.mem_filter.1 hw).2.2.1

private lemma dTensor_single_one_cube {p : ℕ} (w : CubeBasis 1 p) :
    dTensor (Finsupp.single w 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ w i = ve),
        (Finsupp.single (Function.update w i v1) (zSign (eBefore w i)) -
         Finsupp.single (Function.update w i v0) (zSign (eBefore w i))) := by
  rw [dTensor_single, one_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases neFinset1_eq_cases (w i) with h | h | h
  · rw [h]
    have h2 : ¬ 2 ≤ v0.1.card := by rw [v0_val]; decide
    simp only [h2, ↓reduceDIte, v0_ne_ve, ↓reduceIte]
  · rw [h]
    have h2 : ¬ 2 ≤ v1.1.card := by rw [v1_val]; decide
    simp only [h2, ↓reduceDIte, v1_ne_ve, ↓reduceIte]
  · have h2ve : 2 ≤ ve.1.card := by rw [ve_val]; decide
    rw [h]
    simp only [h2ve, ↓reduceDIte, ↓reduceIte, prefixDeg_eq_eBefore]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    have he0 : neErase ve 0 h2ve = v1 := by
      apply Subtype.ext; rw [neErase_val, ve_val, v1_val]; decide
    have he1 : neErase ve 1 h2ve = v0 := by
      apply Subtype.ext; rw [neErase_val, ve_val, v0_val]; decide
    have hr0 : rankIn ve.1 0 = 0 := by rw [rankIn_eq, ve_val]; decide
    have hr1 : rankIn ve.1 1 = 1 := by rw [rankIn_eq, ve_val]; decide
    refine (Finset.sum_congr ve_val fun _ _ ↦ rfl).trans ?_
    rw [Finset.sum_pair hne01, he0, he1, hr0, hr1, add_zero, zSign_succ, Finsupp.single_neg,
      sub_eq_add_neg]

/-- Evaluation formula for `(dTensor (∑ w ∈ S, single w 1)) u` on `CubeChains 1 p`:
each `i` with `u i ≠ ve` and `Function.update u i ve ∈ S` contributes `-1` if `goodA u i`
and `+1` if `¬goodA u i`. -/
lemma dTensor_indicator_apply {p : ℕ} (S : Finset (CubeBasis 1 p)) (u : CubeBasis 1 p) :
    dTensor (∑ w ∈ S, Finsupp.single w (1 : ℤ)) u =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧ Function.update u i ve ∈ S),
        (if goodA u i then (-1 : ℤ) else 1) := by
  rw [map_sum, finsupp_sum_apply]
  have h1 :
      (∑ w ∈ S, dTensor (Finsupp.single w 1) u) =
      ∑ w ∈ S, ∑ i : Fin p,
        if w i = ve then
          (Finsupp.single (Function.update w i v1) (zSign (eBefore w i)) u -
           Finsupp.single (Function.update w i v0) (zSign (eBefore w i)) u)
        else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [dTensor_single_one_cube, finsupp_sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hui : u i = ve
  · simp only [hui, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hwi
    · have hne1 : Function.update w i v1 ≠ u := fun h ↦
        v1_ne_ve (by have := congrFun h i; simpa [hui] using this)
      have hne0 : Function.update w i v0 ≠ u := fun h ↦
        v0_ne_ve (by have := congrFun h i; simpa [hui] using this)
      simp [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne0.symm]
    · rfl
  · let w0 : CubeBasis 1 p := Function.update u i ve
    have honly : ∀ w ∈ S, w ≠ w0 →
        (if w i = ve then
          (Finsupp.single (Function.update w i v1) (zSign (eBefore w i)) u -
           Finsupp.single (Function.update w i v0) (zSign (eBefore w i)) u)
        else 0) = 0 := by
      intro w _ hne
      split_ifs with hwi
      · have hne1 : Function.update w i v1 ≠ u := by
          intro heq; apply hne; funext k
          by_cases hk : k = i
          · subst hk; simp [w0, hwi]
          · have := congrFun heq k; simpa [w0, Function.update_of_ne hk] using this
        have hne0 : Function.update w i v0 ≠ u := by
          intro heq; apply hne; funext k
          by_cases hk : k = i
          · subst hk; simp [w0, hwi]
          · have := congrFun heq k; simpa [w0, Function.update_of_ne hk] using this
        simp [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne0.symm]
      · rfl
    by_cases hmem : w0 ∈ S
    · rw [Finset.sum_eq_single_of_mem w0 hmem honly]
      have hw0i : w0 i = ve := Function.update_self i ve u
      have heb : eBefore w0 i = eBefore u i := by
        unfold eBefore; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w0]
        constructor
        · rintro ⟨hji, hj⟩; exact ⟨hji, by rwa [Function.update_of_ne hji.ne] at hj⟩
        · rintro ⟨hji, hj⟩; exact ⟨hji, by rwa [Function.update_of_ne hji.ne]⟩
      have hmem' : Function.update u i ve ∈ S := hmem
      simp only [hui, ne_eq, not_false_eq_true, hmem', and_self, ↓reduceIte, hw0i, heb]
      rcases neFinset1_eq_cases (u i) with h | h | h
      · have hne1 : Function.update w0 i v1 ≠ u := fun heq ↦
          v1_ne_ve (by
            have := congrFun heq i; simp [h] at this; exact absurd this.symm v0_ne_v1)
        have heq0 : Function.update w0 i v0 = u := by
          funext k; by_cases hk : k = i
          · subst hk; simp [h]
          · simp [w0, Function.update_of_ne hk]
        rw [Finsupp.single_eq_of_ne hne1.symm, heq0, Finsupp.single_eq_same, zero_sub]
        have hg : goodA u i ↔ Even (eBefore u i) := by
          unfold goodA; rw [h]; by_cases hev : Even (eBefore u i) <;> simp [hev, v0_ne_v1]
        by_cases hev : Even (eBefore u i)
        · rw [zSign_even hev, ite_eq_left_iff.2 (fun hn ↦ absurd (hg.2 hev) hn)]
        · rw [zSign_odd (Nat.not_even_iff_odd.1 hev),
            ite_eq_right_iff.2 (fun h' ↦ absurd (hg.1 h') hev), neg_neg]
      · have heq1 : Function.update w0 i v1 = u := by
          funext k; by_cases hk : k = i
          · subst hk; simp [h]
          · simp [w0, Function.update_of_ne hk]
        have hne0 : Function.update w0 i v0 ≠ u := fun heq ↦
          v0_ne_v1 (by have := congrFun heq i; simpa [h] using this)
        rw [heq1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne0.symm, sub_zero]
        have hg : goodA u i ↔ ¬ Even (eBefore u i) := by
          unfold goodA; rw [h]; by_cases hev : Even (eBefore u i) <;> simp [hev, v0_ne_v1.symm]
        by_cases hev : Even (eBefore u i)
        · rw [zSign_even hev, ite_eq_right_iff.2 (fun h' ↦ absurd hev (hg.1 h'))]
        · rw [zSign_odd (Nat.not_even_iff_odd.1 hev),
            ite_eq_left_iff.2 (fun hn ↦ absurd (hg.2 hev) hn)]
      · exact absurd h hui
    · have hmem' : Function.update u i ve ∉ S := hmem
      simp only [hui, ne_eq, not_false_eq_true, hmem', and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun w hw ↦ honly w hw (fun heq ↦ hmem (heq ▸ hw))

lemma eCount_update_ve {p : ℕ} {u : CubeBasis 1 p} {i : Fin p} (hi : u i ≠ ve) :
    eCount (Function.update u i ve) = eCount u + 1 := by
  unfold eCount
  have hfilt : Finset.univ.filter (fun j : Fin p ↦ Function.update u i ve j = ve) =
      insert i (Finset.univ.filter (fun j : Fin p ↦ u j = ve)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hi])]

private lemma eBefore_update_ve_of_lt {p : ℕ} (u : CubeBasis 1 p) {i j : Fin p} (hji : j < i) :
    eBefore (Function.update u i ve) j = eBefore u j := by
  unfold eBefore; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hkj, hk⟩; exact ⟨hkj, by rwa [Function.update_of_ne (lt_trans hkj hji).ne] at hk⟩
  · rintro ⟨hkj, hk⟩; exact ⟨hkj, by rwa [Function.update_of_ne (lt_trans hkj hji).ne]⟩

private lemma eBefore_update_ve_of_gt {p : ℕ} {u : CubeBasis 1 p} {i j : Fin p}
    (hi : u i ≠ ve) (hij : i < j) :
    eBefore (Function.update u i ve) j = eBefore u j + 1 := by
  unfold eBefore
  have hfilt :
      Finset.univ.filter (fun k : Fin p ↦ k < j ∧ Function.update u i ve k = ve) =
      insert i (Finset.univ.filter (fun k : Fin p ↦ k < j ∧ u k = ve)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hi])]

lemma isTypeA_update_ve_iff {p : ℕ} {u : CubeBasis 1 p} {i : Fin p} (hi : u i ≠ ve) :
    isTypeA (Function.update u i ve) ↔
      (∀ j : Fin p, u j ≠ ve → j < i → goodA u j) ∧
      (∀ j : Fin p, u j ≠ ve → i < j → ¬ goodA u j) := by
  constructor
  · intro hA
    refine ⟨fun j hj hji ↦ ?_, fun j hj hij ↦ ?_⟩
    · have h := hA j (by rwa [Function.update_of_ne hji.ne])
      unfold goodA at h ⊢
      rwa [Function.update_of_ne hji.ne, eBefore_update_ve_of_lt u hji] at h
    · have h := hA j (by rwa [Function.update_of_ne hij.ne'])
      unfold goodA at h
      rw [Function.update_of_ne hij.ne', eBefore_update_ve_of_gt hi hij] at h
      rw [not_goodA_iff hj]
      by_cases hev : Even (eBefore u j)
      · have hev1 : ¬ Even (eBefore u j + 1) := by rwa [Nat.even_add_one, not_not]
        simpa [hev, hev1] using h
      · have hev1 : Even (eBefore u j + 1) := by rwa [Nat.even_add_one]
        simpa [hev, hev1] using h
  · rintro ⟨hL, hR⟩ j hj
    have hji : j ≠ i := fun heq ↦ hj (by subst heq; simp)
    have hju : u j ≠ ve := by rwa [Function.update_of_ne hji] at hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · unfold goodA; rw [Function.update_of_ne hji, eBefore_update_ve_of_lt u hlt]
      exact hL j hju hlt
    · unfold goodA
      rw [Function.update_of_ne hji, eBefore_update_ve_of_gt hi hgt]
      have h := (not_goodA_iff hju).1 (hR j hju hgt)
      by_cases hev : Even (eBefore u j)
      · have hev1 : ¬ Even (eBefore u j + 1) := by rwa [Nat.even_add_one, not_not]
        simpa [hev, hev1] using h
      · have hev1 : Even (eBefore u j + 1) := by rwa [Nat.even_add_one]
        simpa [hev, hev1] using h

private lemma isTypeB_update_ve_iff {p : ℕ} {u : CubeBasis 1 p} {i : Fin p} (hi : u i ≠ ve) :
    isTypeB (Function.update u i ve) ↔
      (∀ j : Fin p, u j ≠ ve → j < i → ¬ goodA u j) ∧
      (∀ j : Fin p, u j ≠ ve → i < j → goodA u j) := by
  constructor
  · intro hB
    refine ⟨fun j hj hji ↦ ?_, fun j hj hij ↦ ?_⟩
    · have h := hB j (by rwa [Function.update_of_ne hji.ne])
      rw [Function.update_of_ne hji.ne, eBefore_update_ve_of_lt u hji] at h
      exact (not_goodA_iff hj).2 h
    · have h := hB j (by rwa [Function.update_of_ne hij.ne'])
      rw [Function.update_of_ne hij.ne', eBefore_update_ve_of_gt hi hij] at h
      unfold goodA
      by_cases hev : Even (eBefore u j)
      · have hev1 : ¬ Even (eBefore u j + 1) := by rwa [Nat.even_add_one, not_not]
        simpa [hev, hev1] using h
      · have hev1 : Even (eBefore u j + 1) := by rwa [Nat.even_add_one]
        simpa [hev, hev1] using h
  · rintro ⟨hL, hR⟩ j hj
    have hji : j ≠ i := fun heq ↦ hj (by subst heq; simp)
    have hju : u j ≠ ve := by rwa [Function.update_of_ne hji] at hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [Function.update_of_ne hji, eBefore_update_ve_of_lt u hlt]
      exact (not_goodA_iff hju).1 (hL j hju hlt)
    · rw [Function.update_of_ne hji, eBefore_update_ve_of_gt hi hgt]
      have h := hR j hju hgt
      unfold goodA at h
      by_cases hev : Even (eBefore u j)
      · have hev1 : ¬ Even (eBefore u j + 1) := by rwa [Nat.even_add_one, not_not]
        simpa [hev, hev1] using h
      · have hev1 : Even (eBefore u j + 1) := by rwa [Nat.even_add_one]
        simpa [hev, hev1] using h

/-- General finite-chain transition sum on a predicate `P` over a finite set `S : Finset (Fin p)`:
summing `if P i then -1 else 1` over transition indices `i ∈ S` where `P` holds before `i`
and `¬P` holds after `i` equals:
* `-1` if `S` is nonempty and `∀ j ∈ S, P j`,
* `+1` if `S` is nonempty and `∀ j ∈ S, ¬P j`,
* `0` otherwise. -/
lemma transition_sum_AB {p : ℕ} (S : Finset (Fin p)) (P : Fin p → Prop) [DecidablePred P] :
    (∑ i ∈ S.filter (fun i ↦ (∀ j ∈ S, j < i → P j) ∧ (∀ j ∈ S, i < j → ¬ P j)),
      (if P i then (-1 : ℤ) else 1)) =
    if S.Nonempty then
      if ∀ j ∈ S, P j then -1 else if ∀ j ∈ S, ¬ P j then 1 else 0
    else 0 := by
  classical
  set T := S.filter (fun i ↦ (∀ j ∈ S, j < i → P j) ∧ (∀ j ∈ S, i < j → ¬ P j))
  by_cases hne : S.Nonempty
  · simp only [hne, ↓reduceIte]
    by_cases hallP : ∀ j ∈ S, P j
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hallP hn)]
      have hTeq : T = {S.max' hne} := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hiS, _, hR⟩
          by_contra hne_max
          have hlt : i < S.max' hne := lt_of_le_of_ne (Finset.le_max' S i hiS) hne_max
          exact hR (S.max' hne) (Finset.max'_mem S hne) hlt (hallP _ (Finset.max'_mem S hne))
        · rintro rfl
          exact ⟨Finset.max'_mem S hne, fun j hj _ ↦ hallP j hj,
            fun j hj hlt ↦ absurd (Finset.le_max' S j hj) (not_le.2 hlt)⟩
      rw [hTeq, Finset.sum_singleton,
        ite_eq_left_iff.2 (fun hn ↦ absurd (hallP _ (Finset.max'_mem S hne)) hn)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hallP)]
      by_cases hallN : ∀ j ∈ S, ¬ P j
      · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hallN hn)]
        have hTeq : T = {S.min' hne} := by
          ext i; simp only [T, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hiS, hL, _⟩
            by_contra hne_min
            have hgt : S.min' hne < i := lt_of_le_of_ne (Finset.min'_le S i hiS) (Ne.symm hne_min)
            exact hallN (S.min' hne) (Finset.min'_mem S hne) (hL _ (Finset.min'_mem S hne) hgt)
          · rintro rfl
            exact ⟨Finset.min'_mem S hne,
              fun j hj hlt ↦ absurd (Finset.min'_le S j hj) (not_le.2 hlt),
              fun j hj _ ↦ hallN j hj⟩
        rw [hTeq, Finset.sum_singleton,
          ite_eq_right_iff.2 (fun h ↦ absurd h (hallN _ (Finset.min'_mem S hne)))]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hallN)]
        set SP := S.filter P
        set SN := S.filter (fun j ↦ ¬ P j)
        have hSP : SP.Nonempty := by
          push Not at hallN; rcases hallN with ⟨j, hj, hpj⟩
          exact ⟨j, Finset.mem_filter.2 ⟨hj, hpj⟩⟩
        have hSN : SN.Nonempty := by
          push Not at hallP; rcases hallP with ⟨j, hj, hnj⟩
          exact ⟨j, Finset.mem_filter.2 ⟨hj, hnj⟩⟩
        by_cases hsep : SP.max' hSP < SN.min' hSN
        · have hTeq : T = {SP.max' hSP, SN.min' hSN} := by
            ext i; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hiS, hL, hR⟩
              by_cases hpi : P i
              · left
                have hiP : i ∈ SP := Finset.mem_filter.2 ⟨hiS, hpi⟩
                by_contra hne_m
                have hlt : i < SP.max' hSP := lt_of_le_of_ne (Finset.le_max' SP i hiP) hne_m
                have hm := Finset.mem_filter.1 (Finset.max'_mem SP hSP)
                exact hR _ hm.1 hlt hm.2
              · right
                have hiN : i ∈ SN := Finset.mem_filter.2 ⟨hiS, hpi⟩
                by_contra hne_m
                have hgt : SN.min' hSN < i :=
                  lt_of_le_of_ne (Finset.min'_le SN i hiN) (Ne.symm hne_m)
                have hm := Finset.mem_filter.1 (Finset.min'_mem SN hSN)
                exact hm.2 (hL _ hm.1 hgt)
            · rintro (rfl | rfl)
              · have hm := Finset.mem_filter.1 (Finset.max'_mem SP hSP)
                refine ⟨hm.1, fun j hj hlt ↦ ?_, fun j hj hgt ↦ ?_⟩
                · by_contra hnj
                  have hge := Finset.min'_le SN j (Finset.mem_filter.2 ⟨hj, hnj⟩)
                  exact not_lt.2 (le_trans hsep.le hge) hlt
                · intro hpj
                  exact not_lt.2 (Finset.le_max' SP j (Finset.mem_filter.2 ⟨hj, hpj⟩)) hgt
              · have hm := Finset.mem_filter.1 (Finset.min'_mem SN hSN)
                refine ⟨hm.1, fun j hj hlt ↦ ?_, fun j hj hgt ↦ ?_⟩
                · by_contra hnj
                  exact not_lt.2 (Finset.min'_le SN j (Finset.mem_filter.2 ⟨hj, hnj⟩)) hlt
                · intro hpj
                  have hle := Finset.le_max' SP j (Finset.mem_filter.2 ⟨hj, hpj⟩)
                  exact not_lt.2 (le_trans hle hsep.le) hgt
          rw [hTeq, Finset.sum_pair hsep.ne,
            ite_eq_left_iff.2 (fun hn ↦ absurd (Finset.mem_filter.1 (Finset.max'_mem SP hSP)).2 hn),
            ite_eq_right_iff.2 (fun h ↦ absurd h (Finset.mem_filter.1 (Finset.min'_mem SN hSN)).2),
            neg_add_cancel]
        · have hTeq : T = ∅ := by
            ext i; simp only [T, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, hL, hR⟩
            have hle : SN.min' hSN ≤ SP.max' hSP := not_lt.1 hsep
            have h1 := Finset.mem_filter.1 (Finset.min'_mem SN hSN)
            have h2 := Finset.mem_filter.1 (Finset.max'_mem SP hSP)
            by_cases hi1 : SN.min' hSN < i
            · exact h1.2 (hL _ h1.1 hi1)
            · have hi2 : i < SP.max' hSP := by
                rcases lt_or_eq_of_le (not_lt.1 hi1) with hlt | rfl
                · exact lt_of_lt_of_le hlt hle
                · rcases lt_or_eq_of_le hle with hlt | heq
                  · exact hlt
                  · exact absurd (heq ▸ h1.2) (not_not.2 h2.2)
              exact hR _ h2.1 hi2 h2.2
          rw [hTeq, Finset.sum_empty]
  · simp only [hne, ↓reduceIte]
    have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    simp [T, hSe]

/-- First exact `ℤ` `p`-cube identity: `dTensor (cubeChainA p 0) = [1]^p - [0]^p`
(`\label{thm:sct-wca-ab}`). -/
theorem dTensor_cubeChainA_zero {p : ℕ} (hp : 0 < p) :
    dTensor (cubeChainA p 0) =
      Finsupp.single (fun _ : Fin p ↦ v1) 1 - Finsupp.single (fun _ : Fin p ↦ v0) 1 := by
  classical
  ext u
  rw [cubeChainA, dTensor_indicator_apply, Finsupp.sub_apply]
  by_cases he : eCount u = 0
  · have hno : ∀ j : Fin p, u j ≠ ve := by
      intro j hj
      have : 0 < eCount u := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      omega
    have hfilt :
        Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
          Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
            eCount w = 2 * 0 + 1 ∧ isTypeA w)) =
        Finset.univ.filter (fun i : Fin p ↦
          (∀ j ∈ Finset.univ, j < i → goodA u j) ∧ (∀ j ∈ Finset.univ, i < j → ¬ goodA u j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_false_eq_true,
        eCount_update_ve (hno i), he, zero_add, Nat.mul_zero, isTypeA_update_ve_iff (hno i),
        hno, forall_const]
    rw [hfilt, transition_sum_AB Finset.univ (goodA u)]
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    simp only [hne, ↓reduceIte]
    have heb0 : ∀ j : Fin p, eBefore u j = 0 := by
      intro j
      have hem : Finset.univ.filter (fun k : Fin p ↦ k < j ∧ u k = ve) = ∅ := by
        ext k; simp [hno k]
      unfold eBefore; rw [hem, Finset.card_empty]
    have hgood0 : ∀ j : Fin p, goodA u j ↔ u j = v0 := fun j ↦ by
      simp [goodA, heb0 j]
    have hngood0 : ∀ j : Fin p, ¬ goodA u j ↔ u j = v1 := fun j ↦ by
      rw [not_goodA_iff (hno j)]; simp [heb0 j]
    by_cases hu0 : u = fun _ ↦ v0
    · have hall : ∀ j ∈ (Finset.univ : Finset (Fin p)), goodA u j := fun j _ ↦
        (hgood0 j).2 (by simp [hu0])
      rw [ite_eq_left_iff.2 (fun hn ↦ absurd hall hn), hu0, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by
          intro h; exact v0_ne_v1 (congrFun h ⟨0, hp⟩)), zero_sub]
    · have hnall : ¬ ∀ j ∈ (Finset.univ : Finset (Fin p)), goodA u j := by
        intro h; apply hu0; funext j; exact (hgood0 j).1 (h j (Finset.mem_univ _))
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnall)]
      by_cases hu1 : u = fun _ ↦ v1
      · have hallN : ∀ j ∈ (Finset.univ : Finset (Fin p)), ¬ goodA u j := fun j _ ↦
          (hngood0 j).2 (by simp [hu1])
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hallN hn), hu1, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by
            intro h; exact v0_ne_v1 (congrFun h ⟨0, hp⟩).symm), sub_zero]
      · have hnallN : ¬ ∀ j ∈ (Finset.univ : Finset (Fin p)), ¬ goodA u j := by
          intro h; apply hu1; funext j; exact (hngood0 j).1 (h j (Finset.mem_univ _))
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnallN), Finsupp.single_eq_of_ne hu1,
          Finsupp.single_eq_of_ne hu0, sub_self]
  · have hemp :
        Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
          Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
            eCount w = 2 * 0 + 1 ∧ isTypeA w)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hi, hec, _⟩
      rw [eCount_update_ve hi] at hec; omega
    have hne1 : u ≠ (fun _ : Fin p ↦ v1) := by
      rintro rfl; apply he; unfold eCount
      have : Finset.univ.filter (fun _ : Fin p ↦ v1 = ve) = ∅ := by ext; simp [v1_ne_ve]
      rw [this, Finset.card_empty]
    have hne0 : u ≠ (fun _ : Fin p ↦ v0) := by
      rintro rfl; apply he; unfold eCount
      have : Finset.univ.filter (fun _ : Fin p ↦ v0 = ve) = ∅ := by ext; simp [v0_ne_ve]
      rw [this, Finset.card_empty]
    rw [hemp, Finset.sum_empty, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne0,
      sub_self]

/-- Helper: cyclic-shift action on `cubeChainA p k` evaluated at `u`. -/
private lemma cyclicShift_cubeChainA_apply {p : ℕ} (hp : 0 < p) (k : ℕ) (u : CubeBasis 1 p) :
    cyclicShift hp (cubeChainA p k) u =
      if eCount u = 2 * k + 1 ∧
        isTypeA (fun i : Fin p ↦ u (shiftIdxInv hp i)) then 1 else 0 := by
  let w0 : CubeBasis 1 p := fun i ↦ u (shiftIdxInv hp i)
  have hperm_w0 : cyclicPerm hp w0 = u := by
    funext i; simp [w0, shiftIdxInv_inv]
  have hperm_inj : ∀ w : CubeBasis 1 p, cyclicPerm hp w = u ↔ w = w0 := by
    intro w; constructor
    · intro h; funext i; simp only [w0]; rw [← h]; simp [shiftIdx_inv]
    · rintro rfl; exact hperm_w0
  rw [cubeChainA, map_sum, finsupp_sum_apply]
  have hterm : ∀ w : CubeBasis 1 p,
      cyclicShift hp (Finsupp.single w 1) u =
        if w = w0 then cyclicSign hp w0 else 0 := by
    intro w
    rw [cyclicShift_single, one_mul]
    by_cases hw : w = w0
    · subst hw; rw [hperm_w0, Finsupp.single_eq_same, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hw),
        Finsupp.single_eq_of_ne (Ne.symm (mt (hperm_inj w).1 hw))]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hec_w0 : eCount w0 = eCount u := by
    rw [← totDeg_eq_eCount, ← totDeg_eq_eCount, ← hperm_w0, totDeg_cyclicPerm]
  by_cases hcond : eCount u = 2 * k + 1 ∧ isTypeA w0
  · have hmem : w0 ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦ eCount w = 2 * k + 1 ∧
        isTypeA w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hec_w0.trans hcond.1, hcond.2⟩
    rw [ite_eq_left_iff.2 (fun hn ↦ absurd hmem hn),
      ite_eq_left_iff.2 (fun hn ↦ absurd hcond hn)]
    -- Show cyclicSign hp w0 = 1 since totDeg w0 = 2k + 1 is odd!
    rw [cyclicSign_eq]
    have htot := totDeg_eq_last_add_prefixDeg hp w0
    rw [totDeg_eq_eCount, hec_w0, hcond.1] at htot
    rcases neFinset1_eq_cases (w0 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) with h | h | h
    · simp [h]
    · simp [h]
    · rw [h, neDeg_ve] at htot ⊢
      rw [one_mul]
      have hev : Even (prefixDeg w0 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) := ⟨k, by omega⟩
      exact zSign_even hev
  · have hnmem : w0 ∉ Finset.univ.filter (fun w : CubeBasis 1 p ↦ eCount w = 2 * k + 1 ∧
        isTypeA w) := by
      intro h; exact hcond ⟨hec_w0.symm.trans (Finset.mem_filter.1 h).2.1,
        (Finset.mem_filter.1 h).2.2⟩
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnmem),
      ite_eq_right_iff.2 (fun h ↦ absurd h hcond)]

private lemma eBefore_shiftLeft_cube {p : ℕ} (hp : 0 < p) (u : CubeBasis 1 p) (i : Fin p) :
    let w0 : CubeBasis 1 p := fun j ↦ u (shiftIdxInv hp j)
    if i.val + 1 < p then
      eBefore w0 i + (if u ⟨0, hp⟩ = ve then 1 else 0) = eBefore u (shiftIdxInv hp i)
    else
      eBefore w0 i + (if u ⟨0, hp⟩ = ve then 1 else 0) = eCount u := by
  dsimp only
  by_cases hi : i.val + 1 < p
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hi h)]
    unfold eBefore
    rw [shiftIdxInv_lt hp hi]
    let emb : Fin p ↪ Fin p := ⟨shiftIdxInv hp, fun a b h ↦ by
      have := congrArg (shiftIdx hp) h; rwa [shiftIdx_inv, shiftIdx_inv] at this⟩
    have hemb : ∀ x, emb x = shiftIdxInv hp x := fun _ ↦ rfl
    have hfilt :
        Finset.univ.filter (fun j : Fin p ↦ j < ⟨i.val + 1, hi⟩ ∧ u j = ve) =
        (if u ⟨0, hp⟩ = ve then {⟨0, hp⟩} else ∅) ∪
          (Finset.univ.filter (fun j : Fin p ↦ j < i ∧ u (shiftIdxInv hp j) = ve)).map emb := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        hemb]
      by_cases hm0 : m = ⟨0, hp⟩
      · subst hm0
        constructor
        · rintro ⟨_, hu0⟩; left; simp [hu0]
        · rintro (h | ⟨a, ⟨hai, _⟩, ha0⟩)
          · by_cases hu0 : u ⟨0, hp⟩ = ve
            · exact ⟨by rw [Fin.lt_def]; dsimp only; omega, hu0⟩
            · simp [hu0] at h
          · have hlt_a : a.val < i.val := Fin.lt_def.1 hai
            have ha_lt : a.val + 1 < p := by omega
            rw [shiftIdxInv_lt hp ha_lt] at ha0
            have := congrArg Fin.val ha0; simp at this
      · have hmpos : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
        have hnotL : m ∉ (if u ⟨0, hp⟩ = ve then ({⟨0, hp⟩} : Finset (Fin p)) else ∅) := by
          split_ifs <;> simp [hm0]
        simp only [hnotL, false_or]
        constructor
        · rintro ⟨hmlt, hum⟩
          refine ⟨shiftIdx hp m, ⟨?_, ?_⟩, shiftIdxInv_inv hp m⟩
          · rw [shiftIdx_pos hp hmpos, Fin.lt_def]
            have h1 : m.val < i.val + 1 := Fin.lt_def.1 hmlt; dsimp only; omega
          · rwa [shiftIdxInv_inv]
        · rintro ⟨a, ⟨hai, hua⟩, rfl⟩
          have hlt_a : a.val < i.val := Fin.lt_def.1 hai
          have ha_lt : a.val + 1 < p := by omega
          rw [shiftIdxInv_lt hp ha_lt] at hua ⊢
          exact ⟨by rw [Fin.lt_def]; dsimp only; omega, hua⟩
    rw [hfilt, Finset.card_union_of_disjoint, Finset.card_map, add_comm]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx0 : x = ⟨0, hp⟩ := by
        by_cases hu0 : u ⟨0, hp⟩ = ve
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hu0 h)] at hx1
          exact Finset.mem_singleton.1 hx1
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hu0)] at hx1; simp at hx1
      subst hx0
      rcases Finset.mem_map.1 hx2 with ⟨a, ha, ha0⟩
      rw [hemb] at ha0
      have hlt_a : a.val < i.val := Fin.lt_def.1 (Finset.mem_filter.1 ha).2.1
      have ha_lt : a.val + 1 < p := by omega
      rw [shiftIdxInv_lt hp ha_lt] at ha0
      have := congrArg Fin.val ha0; simp at this
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hi)]
    have hilast : i = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ :=
      Fin.ext (by have := i.isLt; dsimp only; omega)
    subst hilast
    have h1 := totDeg_eq_last_add_prefixDeg hp (fun j : Fin p ↦ u (shiftIdxInv hp j))
    rw [totDeg_eq_eCount, prefixDeg_eq_eBefore] at h1
    have hec : eCount (fun j : Fin p ↦ u (shiftIdxInv hp j)) = eCount u := by
      rw [← totDeg_eq_eCount, ← totDeg_eq_eCount, totDeg_eq, totDeg_eq]
      exact Fintype.sum_equiv
        ⟨shiftIdxInv hp, shiftIdx hp, shiftIdx_inv hp, shiftIdxInv_inv hp⟩ _ _ fun _ ↦ rfl
    rw [hec, shiftIdxInv_last hp] at h1
    rcases neFinset1_eq_cases (u ⟨0, hp⟩) with h | h | h
    · simp only [h, neDeg_v0, zero_add, v0_ne_ve, ↓reduceIte, add_zero] at h1 ⊢; exact h1.symm
    · simp only [h, neDeg_v1, zero_add, v1_ne_ve, ↓reduceIte, add_zero] at h1 ⊢; exact h1.symm
    · simp only [h, neDeg_ve, ↓reduceIte] at h1 ⊢; omega

/-- Second exact `ℤ` `p`-cube identity:
`dTensor (cubeChainB hp k) = cyclicShift hp (cubeChainA p k) - cubeChainA p k`
(`\label{thm:sct-wca-ab}`). -/
theorem dTensor_cubeChainB {p : ℕ} (hp : 0 < p) (k : ℕ) :
    dTensor (cubeChainB hp k) = cyclicShift hp (cubeChainA p k) - cubeChainA p k := by
  ext u
  rw [cubeChainB, dTensor_indicator_apply, Finsupp.sub_apply, cyclicShift_cubeChainA_apply hp]
  have hA_u : cubeChainA p k u = if eCount u = 2 * k + 1 ∧ isTypeA u then 1 else 0 := by
    unfold cubeChainA
    rw [finsupp_sum_apply]
    have : ∀ w : CubeBasis 1 p, Finsupp.single w (1 : ℤ) u = if w = u then 1 else 0 := by
      intro w; by_cases h : w = u
      · subst h; simp
      · simp [h]
    simp_rw [this, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hA_u]
  by_cases hec : eCount u = 2 * k + 1
  · let nonE : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ u j ≠ ve)
    by_cases hu0 : u ⟨0, hp⟩ = ve
    · -- Case u 0 = ve
      have hfilt :
          Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
            Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
              w ⟨0, hp⟩ = ve ∧ eCount w = 2 * k + 2 ∧ isTypeB w)) =
          nonE.filter (fun i ↦
            (∀ j ∈ nonE, j < i → ¬ goodA u j) ∧ (∀ j ∈ nonE, i < j → goodA u j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonE]
        constructor
        · rintro ⟨hi, _, _, hB⟩
          have hB' := (isTypeB_update_ve_iff hi).1 hB
          exact ⟨hi, fun j hj hji ↦ hB'.1 j hj hji, fun j hj hij ↦ hB'.2 j hj hij⟩
        · rintro ⟨hi, hL, hR⟩
          have hi0 : ⟨0, hp⟩ ≠ i := fun h ↦ hi (h ▸ hu0)
          refine ⟨hi, by rw [Function.update_of_ne hi0]; exact hu0,
            by rw [eCount_update_ve hi, hec],
            (isTypeB_update_ve_iff hi).2 ⟨fun j hj hji ↦ hL j hj hji,
              fun j hj hij ↦ hR j hj hij⟩⟩
      rw [hfilt]
      have hflip :
          (∑ i ∈ nonE.filter (fun i ↦
              (∀ j ∈ nonE, j < i → ¬ goodA u j) ∧ (∀ j ∈ nonE, i < j → goodA u j)),
            (if goodA u i then (-1 : ℤ) else 1)) =
          -(∑ i ∈ nonE.filter (fun i ↦
              (∀ j ∈ nonE, j < i → ¬ goodA u j) ∧ (∀ j ∈ nonE, i < j → ¬ ¬ goodA u j)),
            (if ¬ goodA u i then (-1 : ℤ) else 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr (by ext j; simp) fun i _ ↦ ?_
        split_ifs <;> simp_all
      rw [hflip, transition_sum_AB nonE (fun i ↦ ¬ goodA u i)]
      have hw0_iff : isTypeA (fun i ↦ u (shiftIdxInv hp i)) ↔ ∀ j ∈ nonE, ¬ goodA u j := by
        constructor
        · intro hA j hj
          have hju : u j ≠ ve := (Finset.mem_filter.1 hj).2
          have hj0 : j ≠ ⟨0, hp⟩ := fun h ↦ hju (h ▸ hu0)
          have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
          let i0 : Fin p := shiftIdx hp j
          have hi0_lt : i0.val + 1 < p := by
            simp only [i0, shiftIdx_pos hp hpos]; have := j.isLt; omega
          have hw0i : u (shiftIdxInv hp i0) = u j := by simp [i0, shiftIdxInv_inv]
          have heb := eBefore_shiftLeft_cube hp u i0
          dsimp only at heb
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hi0_lt h),
            ite_eq_left_iff.2 (fun h ↦ absurd hu0 h),
            show shiftIdxInv hp i0 = j from shiftIdxInv_inv hp j] at heb
          have hAi := hA i0 (by dsimp only; rwa [hw0i])
          unfold goodA at hAi
          dsimp only at hAi
          rw [hw0i] at hAi
          rw [not_goodA_iff hju]
          have hpar : Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i0) ↔ ¬ Even (eBefore u j) := by
            rw [← heb, Nat.even_add_one, not_not]
          by_cases hev : Even (eBefore u j)
          · have hnw : ¬ Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i0) :=
              fun h ↦ hpar.1 h hev
            simpa [hev, hnw] using hAi
          · have hw : Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i0) := hpar.2 hev
            simpa [hev, hw] using hAi
        · intro hall i hi
          by_cases hilt : i.val + 1 < p
          · have hj : shiftIdxInv hp i ∈ nonE :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
            have heb := eBefore_shiftLeft_cube hp u i
            dsimp only at heb
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hilt h),
              ite_eq_left_iff.2 (fun h ↦ absurd hu0 h)] at heb
            have hng := (not_goodA_iff (w := u) (i := shiftIdxInv hp i) hi).1 (hall _ hj)
            unfold goodA
            have hpar : Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i) ↔
                ¬ Even (eBefore u (shiftIdxInv hp i)) := by
              rw [← heb, Nat.even_add_one, not_not]
            by_cases hev : Even (eBefore u (shiftIdxInv hp i))
            · have hnw : ¬ Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i) :=
                fun h ↦ hpar.1 h hev
              simpa [hev, hnw] using hng
            · have hw : Even (eBefore (fun i ↦ u (shiftIdxInv hp i)) i) := hpar.2 hev
              simpa [hev, hw] using hng
          · have hilast : i = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ :=
              Fin.ext (by have := i.isLt; dsimp only; omega)
            subst hilast
            exfalso; apply hi; simp [shiftIdxInv_last hp, hu0]
      have hu_iff : isTypeA u ↔ ∀ j ∈ nonE, goodA u j := by
        simp [isTypeA, nonE]
      simp only [hec, true_and, hw0_iff, hu_iff, not_not]
      by_cases hne : nonE.Nonempty
      · simp only [hne, ↓reduceIte]
        by_cases hN : ∀ j ∈ nonE, ¬ goodA u j
        · have hnA : ¬ ∀ j ∈ nonE, goodA u j := by
            rcases hne with ⟨j, hj⟩; intro h; exact hN j hj (h j hj)
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hN h),
            ite_eq_left_iff.2 (fun h ↦ absurd hN h),
            ite_eq_right_iff.2 (fun h ↦ absurd h hnA)]
          norm_num
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hN),
            ite_eq_right_iff.2 (fun h ↦ absurd h hN)]
          by_cases hA : ∀ j ∈ nonE, goodA u j
          · rw [ite_eq_left_iff.2 (fun h ↦ absurd hA h)]
            norm_num
          · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hA)]
            norm_num
      · have hemp : nonE = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        simp [hemp]
    · -- Case u 0 ≠ ve: only i = 0 can enter B(k)
      have hfilt :
          Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
            Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
              w ⟨0, hp⟩ = ve ∧ eCount w = 2 * k + 2 ∧ isTypeB w)) =
          if ∀ j : Fin p, u j ≠ ve → ⟨0, hp⟩ < j → goodA u j then {⟨0, hp⟩} else ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hall
        · rw [Finset.mem_singleton]
          constructor
          · rintro ⟨hi, h0eq, _, _⟩
            by_contra hne0
            rw [Function.update_of_ne (Ne.symm hne0)] at h0eq
            exact hu0 h0eq
          · rintro rfl
            refine ⟨hu0, Function.update_self _ _ _, by rw [eCount_update_ve hu0, hec],
              (isTypeB_update_ve_iff hu0).2 ⟨fun j _ hlt ↦ by
                have := Fin.lt_def.1 hlt; dsimp only at this; omega, hall⟩⟩
        · simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hi, h0eq, _, hB⟩
          have hi0 : i = ⟨0, hp⟩ := by
            by_contra hne0
            rw [Function.update_of_ne (Ne.symm hne0)] at h0eq
            exact hu0 h0eq
          subst hi0
          exact hall ((isTypeB_update_ve_iff hi).1 hB).2
      rw [hfilt]
      have hw0_iff : isTypeA (fun i ↦ u (shiftIdxInv hp i)) ↔
          (¬ goodA u ⟨0, hp⟩ ∧ ∀ j : Fin p, u j ≠ ve → ⟨0, hp⟩ < j → goodA u j) := by
        constructor
        · intro hA
          refine ⟨?_, fun j hj hgt ↦ ?_⟩
          · let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
            have hlast : u (shiftIdxInv hp last) = u ⟨0, hp⟩ := by
              simp [last, shiftIdxInv_last hp]
            have heb := eBefore_shiftLeft_cube hp u last
            dsimp only at heb
            rw [ite_eq_right_iff.2 (fun h ↦ by dsimp only [last] at h; omega),
              ite_eq_right_iff.2 (fun h ↦ absurd h hu0), add_zero, hec] at heb
            have hAl := hA last (by dsimp only; rwa [hlast])
            unfold goodA at hAl
            dsimp only at hAl
            rw [hlast, heb] at hAl
            rw [not_goodA_iff hu0]
            have heb0 : eBefore u ⟨0, hp⟩ = 0 := by
              unfold eBefore; have : Finset.univ.filter (fun k : Fin p ↦ k < ⟨0, hp⟩ ∧ u k = ve) =
                ∅ := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hlt; have := Fin.lt_def.1 hlt; dsimp only at this; omega
              rw [this, Finset.card_empty]
            have hodd : ¬ Even (2 * k + 1) := by simp
            simpa [heb0, hodd] using hAl
          · have hjpos : 0 < j.val := Fin.lt_def.1 hgt
            let i0 : Fin p := shiftIdx hp j
            have hi0_lt : i0.val + 1 < p := by
              simp only [i0, shiftIdx_pos hp hjpos]; have := j.isLt; omega
            have hw0i : u (shiftIdxInv hp i0) = u j := by simp [i0, shiftIdxInv_inv]
            have heb := eBefore_shiftLeft_cube hp u i0
            dsimp only at heb
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hi0_lt h),
              ite_eq_right_iff.2 (fun h ↦ absurd h hu0), add_zero,
              show shiftIdxInv hp i0 = j from shiftIdxInv_inv hp j] at heb
            have hAi := hA i0 (by dsimp only; rwa [hw0i])
            unfold goodA at hAi ⊢
            dsimp only at hAi
            rwa [hw0i, heb] at hAi
        · rintro ⟨hng0, hrest⟩ i hi
          by_cases hilt : i.val + 1 < p
          · have heb := eBefore_shiftLeft_cube hp u i
            dsimp only at heb
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hilt h),
              ite_eq_right_iff.2 (fun h ↦ absurd h hu0), add_zero] at heb
            have hgt : ⟨0, hp⟩ < shiftIdxInv hp i := by
              rw [shiftIdxInv_lt hp hilt, Fin.lt_def]; dsimp only; omega
            have hg := hrest (shiftIdxInv hp i) hi hgt
            unfold goodA at hg ⊢
            rwa [heb]
          · have hilast : i = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ :=
              Fin.ext (by have := i.isLt; dsimp only; omega)
            subst hilast
            have hlast : u (shiftIdxInv hp ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) = u ⟨0, hp⟩ := by
              simp [shiftIdxInv_last hp]
            have heb := eBefore_shiftLeft_cube hp u ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
            dsimp only at heb
            rw [ite_eq_right_iff.2 (fun h ↦ by omega),
              ite_eq_right_iff.2 (fun h ↦ absurd h hu0), add_zero, hec] at heb
            have heb0 : eBefore u ⟨0, hp⟩ = 0 := by
              unfold eBefore; have : Finset.univ.filter (fun k : Fin p ↦ k < ⟨0, hp⟩ ∧ u k = ve) =
                ∅ := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hlt; have := Fin.lt_def.1 hlt; dsimp only at this; omega
              rw [this, Finset.card_empty]
            have h0v := (not_goodA_iff hu0).1 hng0
            unfold goodA
            dsimp only
            have hodd : ¬ Even (2 * k + 1) := by simp
            rw [hlast, heb]
            simpa [heb0, hodd] using h0v
      have hu_iff : isTypeA u ↔
          (goodA u ⟨0, hp⟩ ∧ ∀ j : Fin p, u j ≠ ve → ⟨0, hp⟩ < j → goodA u j) := by
        constructor
        · intro hA; exact ⟨hA ⟨0, hp⟩ hu0, fun j hj _ ↦ hA j hj⟩
        · rintro ⟨h0, hrest⟩ j hj
          by_cases hj0 : j = ⟨0, hp⟩
          · exact hj0 ▸ h0
          · refine hrest j hj ?_
            rw [Fin.lt_def]; dsimp only
            exact Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      simp only [hec, true_and, hw0_iff, hu_iff]
      by_cases hall : ∀ j : Fin p, u j ≠ ve → ⟨0, hp⟩ < j → goodA u j
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hall h), Finset.sum_singleton]
        by_cases hg0 : goodA u ⟨0, hp⟩
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hg0 h),
            ite_eq_right_iff.2 (fun h ↦ absurd hg0 h.1),
            ite_eq_left_iff.2 (fun h ↦ absurd ⟨hg0, hall⟩ h)]
          norm_num
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hg0),
            ite_eq_left_iff.2 (fun h ↦ absurd ⟨hg0, hall⟩ h),
            ite_eq_right_iff.2 (fun h ↦ absurd h.1 hg0)]
          norm_num
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hall), Finset.sum_empty,
          ite_eq_right_iff.2 (fun h ↦ absurd h.2 hall),
          ite_eq_right_iff.2 (fun h ↦ absurd h.2 hall), sub_self]
  · have hemp :
        Finset.univ.filter (fun i : Fin p ↦ u i ≠ ve ∧
          Function.update u i ve ∈ Finset.univ.filter (fun w : CubeBasis 1 p ↦
            w ⟨0, hp⟩ = ve ∧ eCount w = 2 * k + 2 ∧ isTypeB w)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hi, _, hec', _⟩
      rw [eCount_update_ve hi] at hec'; omega
    rw [hemp, Finset.sum_empty]
    simp [hec]

end CubeChainsAB

/-! ### Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathCubeAlternating`:
1. `dTensor (cubeChainA 3 0) = [1]^3 - [0]^3`;
2. `dTensor (cubeChainB _ 0) = (σ - 1) (cubeChainA 3 0)`;
3. Sharpness: `v0 ≠ v1` and `v0 ≠ ve` in `NEFinset 1`. -/
theorem ground_and_sharpness_wreathCubeAlternating :
    dTensor (cubeChainA 3 0) =
        Finsupp.single (fun _ : Fin 3 ↦ v1) 1 - Finsupp.single (fun _ : Fin 3 ↦ v0) 1 ∧
      dTensor (cubeChainB (by omega : 0 < 3) 0) =
        cyclicShift (by omega : 0 < 3) (cubeChainA 3 0) - cubeChainA 3 0 ∧
      v0 ≠ v1 ∧ v0 ≠ ve :=
  ⟨dTensor_cubeChainA_zero (by omega), dTensor_cubeChainB (by omega) 0, v0_ne_v1, v0_ne_ve⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeAlternating
