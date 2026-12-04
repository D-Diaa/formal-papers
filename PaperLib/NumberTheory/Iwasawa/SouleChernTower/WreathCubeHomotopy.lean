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
public import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Ring
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Contracting Homotopy and Pure-Degree Grading on Simplex Tensor Chains

Constructs the pure-degree predicate `IsPureDeg` and explicit `ℤ`-linear contracting homotopy
`cubeHomotopy : CubeChains a p →ₗ[ℤ] CubeChains a p` onto the base vertex tuple `[0]^p`,
factored through coordinate-wise differentials `dCoord`, coning homotopies `hCoord`, and prefix
projections `piPrefix`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapter VII.
-/

public noncomputable section

open Finset PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy

/-! ### Section 1: Pure-Degree Predicate and Tensor Contracting Homotopy -/

section ContractingHomotopy

/-- A chain `v : CubeChains a p` has pure homological degree `d` if every basis tuple in its
support has `totDeg w = d` (`\label{def:sct-wcc-homotopy}`). -/
def IsPureDeg {a p : ℕ} (d : ℕ) (v : CubeChains a p) : Prop :=
  ∀ w ∈ v.support, totDeg w = d

@[simp] theorem isPureDeg_zero {a p : ℕ} (d : ℕ) : IsPureDeg d (0 : CubeChains a p) := by
  intro w hw; simp at hw

theorem isPureDeg_single {a p : ℕ} {d : ℕ} {w : CubeBasis a p} (h : totDeg w = d) (c : ℤ) :
    IsPureDeg d (Finsupp.single w c) := by
  intro u hu
  have huw : u = w := Finset.mem_singleton.1 (Finsupp.support_single_subset hu)
  rwa [huw]

theorem isPureDeg_add {a p : ℕ} {d : ℕ} {u v : CubeChains a p}
    (hu : IsPureDeg d u) (hv : IsPureDeg d v) : IsPureDeg d (u + v) := by
  intro w hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
  · exact hu w h
  · exact hv w h

theorem isPureDeg_neg {a p : ℕ} {d : ℕ} {v : CubeChains a p}
    (hv : IsPureDeg d v) : IsPureDeg d (-v) := by
  intro w hw; rw [Finsupp.support_neg] at hw; exact hv w hw

theorem isPureDeg_sub {a p : ℕ} {d : ℕ} {u v : CubeChains a p}
    (hu : IsPureDeg d u) (hv : IsPureDeg d v) : IsPureDeg d (u - v) := by
  rw [sub_eq_add_neg]; exact isPureDeg_add hu (isPureDeg_neg hv)

theorem isPureDeg_smul {a p : ℕ} {d : ℕ} {v : CubeChains a p}
    (c : ℤ) (hv : IsPureDeg d v) : IsPureDeg d (c • v) := by
  intro w hw; exact hv w (Finsupp.support_smul hw)

theorem isPureDeg_sum {a p : ℕ} {ι : Type*} {s : Finset ι} {d : ℕ}
    {f : ι → CubeChains a p} (hf : ∀ i ∈ s, IsPureDeg d (f i)) :
    IsPureDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isPureDeg_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isPureDeg_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isPureDeg_cyclicShift {a p : ℕ} (hp : 0 < p) {d : ℕ} {v : CubeChains a p}
    (hv : IsPureDeg d v) : IsPureDeg d (cyclicShift hp v) := by
  rw [show v = ∑ w ∈ v.support, Finsupp.single w (v w) from (Finsupp.sum_single v).symm, map_sum]
  refine isPureDeg_sum fun w hw ↦ ?_
  rw [cyclicShift_single]
  exact isPureDeg_single (by rw [totDeg_cyclicPerm, hv w hw]) _

theorem isPureDeg_cyclicNorm {a p : ℕ} (hp : 0 < p) {d : ℕ} {v : CubeChains a p}
    (hv : IsPureDeg d v) : IsPureDeg d (cyclicNorm hp v) := by
  have hpow (k : ℕ) : IsPureDeg d (((cyclicShift hp) ^ k) v) := by
    induction k with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact isPureDeg_cyclicShift hp ih
  rw [cyclicNorm_apply]
  exact isPureDeg_sum fun k _ ↦ hpow k

theorem isPureDeg_faceMap {a p : ℕ} (i : Fin (a + 2)) {d : ℕ} {v : CubeChains a p}
    (hv : IsPureDeg d v) : IsPureDeg d (faceMap i v) := by
  rw [show v = ∑ w ∈ v.support, Finsupp.single w (v w) from (Finsupp.sum_single v).symm, map_sum]
  refine isPureDeg_sum fun w hw ↦ ?_
  rw [faceMap_single]
  exact isPureDeg_single (by rw [totDeg_basisCoface, hv w hw]) _

theorem cubeAug_eq_zero_of_isPureDeg {a p : ℕ} {d : ℕ} (hd : 0 < d) {v : CubeChains a p}
    (hv : IsPureDeg d v) : cubeAug v = 0 := by
  rw [show v = ∑ w ∈ v.support, Finsupp.single w (v w) from (Finsupp.sum_single v).symm, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hdeg : totDeg w ≠ 0 := by have := hv w hw; omega
  rw [cubeAug_single, ite_eq_right_iff.2 (fun h ↦ absurd h hdeg)]

/-- Insert vertex `0` into a nonempty face `s` (producing a nonempty face). -/
def neInsertZero {a : ℕ} (s : NEFinset a) : NEFinset a :=
  ⟨insert (0 : Fin (a + 1)) s.1, Finset.insert_nonempty _ _⟩

@[simp] lemma neInsertZero_val {a : ℕ} (s : NEFinset a) :
    (neInsertZero s).1 = insert (0 : Fin (a + 1)) s.1 := by rfl

/-- Coordinate-`i` differential `dCoord i : CubeChains a p →ₗ[ℤ] CubeChains a p`. -/
def dCoord {a p : ℕ} (i : Fin p) : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      if h : 2 ≤ (w i).1.card then
        ∑ x ∈ (w i).1,
          Finsupp.single (Function.update w i (neErase (w i) x h))
            (zSign (prefixDeg w i + rankIn (w i).1 x))
      else 0

theorem dCoord_single {a p : ℕ} (i : Fin p) (w : CubeBasis a p) (c : ℤ) :
    dCoord i (Finsupp.single w c) =
      c • (if h : 2 ≤ (w i).1.card then
        ∑ x ∈ (w i).1,
          Finsupp.single (Function.update w i (neErase (w i) x h))
            (zSign (prefixDeg w i + rankIn (w i).1 x))
      else 0) := by
  simp [dCoord]

theorem dTensor_eq_sum_dCoord {a p : ℕ} (v : CubeChains a p) :
    dTensor v = ∑ i : Fin p, dCoord i v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, Finset.sum_add_distrib, hx, hy]
  | single w c =>
    rw [dTensor_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (dCoord_single i w c).symm

/-- Coordinate-`i` vertex-`0` coning homotopy `hCoord i : CubeChains a p →ₗ[ℤ] CubeChains a p`. -/
def hCoord {a p : ℕ} (i : Fin p) : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      if (0 : Fin (a + 1)) ∈ (w i).1 then 0
      else Finsupp.single (Function.update w i (neInsertZero (w i))) (zSign (prefixDeg w i))

theorem hCoord_single {a p : ℕ} (i : Fin p) (w : CubeBasis a p) (c : ℤ) :
    hCoord i (Finsupp.single w c) =
      if (0 : Fin (a + 1)) ∈ (w i).1 then 0
      else Finsupp.single (Function.update w i (neInsertZero (w i)))
        (c * zSign (prefixDeg w i)) := by
  simp only [hCoord, Finsupp.lsum_single, zScale_apply]
  split_ifs
  · simp
  · simp [Finsupp.smul_single]

/-- Coordinate-`i` vertex-`0` projection `piCoord i : CubeChains a p →ₗ[ℤ] CubeChains a p`. -/
def piCoord {a p : ℕ} (i : Fin p) : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      if neDeg (w i) = 0 then
        Finsupp.single (Function.update w i (neSingleton 0)) 1
      else 0

theorem piCoord_single {a p : ℕ} (i : Fin p) (w : CubeBasis a p) (c : ℤ) :
    piCoord i (Finsupp.single w c) =
      if neDeg (w i) = 0 then Finsupp.single (Function.update w i (neSingleton 0)) c else 0 := by
  simp only [piCoord, Finsupp.lsum_single, zScale_apply]
  split_ifs
  · simp [Finsupp.smul_single]
  · simp

/-- Prefix projection `piPrefix k` setting all coordinates `j < k` to `{0}` if they all have
degree `0`, and `0` otherwise. -/
def piPrefix {a p : ℕ} (k : ℕ) : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      if ∀ j : Fin p, j.val < k → neDeg (w j) = 0 then
        Finsupp.single (fun j : Fin p ↦ if j.val < k then neSingleton 0 else w j) 1
      else 0

theorem piPrefix_single {a p : ℕ} (k : ℕ) (w : CubeBasis a p) (c : ℤ) :
    piPrefix k (Finsupp.single w c) =
      if ∀ j : Fin p, j.val < k → neDeg (w j) = 0 then
        Finsupp.single (fun j : Fin p ↦ if j.val < k then neSingleton 0 else w j) c
      else 0 := by
  simp only [piPrefix, Finsupp.lsum_single, zScale_apply]
  split_ifs
  · simp [Finsupp.smul_single]
  · simp

private lemma prefixDeg_update_of_le' {a p : ℕ} (w : CubeBasis a p) {i j : Fin p}
    (hji : j ≤ i) (t : NEFinset a) :
    prefixDeg (Function.update w i t) j = prefixDeg w j := by
  rw [prefixDeg_eq, prefixDeg_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (lt_of_lt_of_le (Finset.mem_filter.1 hk).2 hji).ne
  rw [Function.update_of_ne hki]

private lemma prefixDeg_update_neInsertZero_of_lt {a p : ℕ} (w : CubeBasis a p) {i j : Fin p}
    (hij : i < j) (h0 : (0 : Fin (a + 1)) ∉ (w i).1) :
    prefixDeg (Function.update w i (neInsertZero (w i))) j = prefixDeg w j + 1 := by
  rw [prefixDeg_eq, prefixDeg_eq]
  have him : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  rw [← Finset.add_sum_erase _ _ him, ← Finset.add_sum_erase _ (fun k ↦ neDeg (w k)) him]
  have hsum :
      ∑ k ∈ (Finset.univ.filter (· < j)).erase i,
          neDeg (Function.update w i (neInsertZero (w i)) k) =
        ∑ k ∈ (Finset.univ.filter (· < j)).erase i, neDeg (w k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum, Function.update_self]
  have hdeg : neDeg (neInsertZero (w i)) = neDeg (w i) + 1 := by
    simp only [neDeg_eq, neInsertZero]
    rw [Finset.card_insert_of_notMem h0]
    have hpos : 1 ≤ (w i).1.card := Finset.card_pos.2 (w i).2
    omega
  rw [hdeg]; omega

private lemma prefixDeg_update_neErase_of_lt {a p : ℕ} (w : CubeBasis a p) {i j : Fin p}
    (hij : i < j) {x : Fin (a + 1)} (hx : x ∈ (w i).1) (h2 : 2 ≤ (w i).1.card) :
    prefixDeg (Function.update w i (neErase (w i) x h2)) j + 1 = prefixDeg w j := by
  rw [prefixDeg_eq, prefixDeg_eq]
  have him : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  rw [← Finset.add_sum_erase _ _ him, ← Finset.add_sum_erase _ (fun k ↦ neDeg (w k)) him]
  have hsum :
      ∑ k ∈ (Finset.univ.filter (· < j)).erase i,
          neDeg (Function.update w i (neErase (w i) x h2) k) =
        ∑ k ∈ (Finset.univ.filter (· < j)).erase i, neDeg (w k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum, Function.update_self]
  have hdeg : neDeg (neErase (w i) x h2) + 1 = neDeg (w i) := by
    simp only [neDeg_eq, neErase_val]; rw [Finset.card_erase_of_mem hx]; omega
  omega

private lemma rankIn_zero {a : ℕ} (s : Finset (Fin (a + 1))) : rankIn s 0 = 0 := by
  simp only [rankIn_eq]
  have hem : s.filter (· < (0 : Fin (a + 1))) = ∅ := by
    ext x; simp
  rw [hem, Finset.card_empty]

private lemma rankIn_insert_zero {a : ℕ} {s : Finset (Fin (a + 1))}
    (h0 : (0 : Fin (a + 1)) ∉ s) {x : Fin (a + 1)} (hx : x ∈ s) :
    rankIn (insert 0 s) x = rankIn s x + 1 := by
  simp only [rankIn_eq]
  have hx0 : (0 : Fin (a + 1)) < x := by
    have hne : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    exact Fin.pos_of_ne_zero hne
  have hfilt : (insert (0 : Fin (a + 1)) s).filter (· < x) =
      insert (0 : Fin (a + 1)) (s.filter (· < x)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hys, hyx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hys, hyx⟩
    · rintro (rfl | ⟨hys, hyx⟩)
      · exact ⟨Or.inl rfl, hx0⟩
      · exact ⟨Or.inr hys, hyx⟩
  rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ h0 (Finset.mem_filter.1 h).1)]

private lemma dCoord_hCoord_add_same {a p : ℕ} (i : Fin p) (v : CubeChains a p) :
    dCoord i (hCoord i v) + hCoord i (dCoord i v) = v - piCoord i v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc dCoord i (hCoord i x) + dCoord i (hCoord i y) +
          (hCoord i (dCoord i x) + hCoord i (dCoord i y))
        = (dCoord i (hCoord i x) + hCoord i (dCoord i x)) +
          (dCoord i (hCoord i y) + hCoord i (dCoord i y)) := by abel
      _ = (x - piCoord i x) + (y - piCoord i y) := by rw [hx, hy]
      _ = x + y - (piCoord i x + piCoord i y) := by abel
  | single w c =>
    rw [hCoord_single, dCoord_single, piCoord_single]
    by_cases h0 : (0 : Fin (a + 1)) ∈ (w i).1
    · -- Case 0 ∈ w i
      simp only [h0, ↓reduceIte, map_zero, zero_add, map_smul]
      by_cases h2 : 2 ≤ (w i).1.card
      · have hnd : neDeg (w i) ≠ 0 := by rw [neDeg_eq]; omega
        simp only [h2, ↓reduceDIte, hnd, ↓reduceIte, sub_zero, map_sum]
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ x ∈ (w i).1.erase 0,
            hCoord i (Finsupp.single (Function.update w i (neErase (w i) x h2))
              (zSign (prefixDeg w i + rankIn (w i).1 x))) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [hCoord_single]
          have h0' : (0 : Fin (a + 1)) ∈ (Function.update w i (neErase (w i) x h2) i).1 := by
            rw [Function.update_self]
            rw [neErase_val]; exact Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hx).symm, h0⟩
          simp only [h0', ↓reduceIte]
        rw [hrest, add_zero, hCoord_single]
        have h0n : (0 : Fin (a + 1)) ∉ (Function.update w i (neErase (w i) 0 h2) i).1 := by
          rw [Function.update_self]; rw [neErase_val]; exact Finset.notMem_erase 0 _
        simp only [h0n, ↓reduceIte]
        have hupd : Function.update (Function.update w i (neErase (w i) 0 h2)) i
            (neInsertZero (Function.update w i (neErase (w i) 0 h2) i)) = w := by
          funext k
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self, neInsertZero]
            apply Subtype.ext; dsimp only
            rw [neErase_val]; exact Finset.insert_erase h0
          · simp [Function.update_of_ne hk]
        have hpd : prefixDeg (Function.update w i (neErase (w i) 0 h2)) i = prefixDeg w i :=
          prefixDeg_update_of_le' w le_rfl _
        rw [hupd, hpd, rankIn_zero, add_zero, zSign_mul_self, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      · have hcard1 : (w i).1.card = 1 := by
          have := Finset.card_pos.2 (w i).2; omega
        have hnd : neDeg (w i) = 0 := by rw [neDeg_eq]; omega
        have hsing : w i = neSingleton 0 := by
          apply Subtype.ext
          obtain ⟨a0, ha0⟩ := Finset.card_eq_one.1 hcard1
          have : (0 : Fin (a + 1)) = a0 := Finset.mem_singleton.1 (ha0 ▸ h0)
          subst this; rw [neSingleton_val]; exact ha0
        have hupd : Function.update w i (neSingleton 0) = w := by
          rw [← hsing, Function.update_eq_self]
        simp only [h2, ↓reduceDIte, map_zero, smul_zero, hnd, ↓reduceIte, hupd, sub_self]
    · -- Case 0 ∉ w i
      simp only [h0, ↓reduceIte, dCoord_single, map_smul]
      have h2ins : 2 ≤ (Function.update w i (neInsertZero (w i)) i).1.card := by
        rw [Function.update_self]
        change 2 ≤ (insert (0 : Fin (a + 1)) (w i).1).card
        rw [Finset.card_insert_of_notMem h0]
        have := Finset.card_pos.2 (w i).2; omega
      simp only [h2ins, ↓reduceDIte]
      have hset : (Function.update w i (neInsertZero (w i)) i).1 = insert 0 (w i).1 := by
        rw [Function.update_self]; rfl
      have hpd_ins : prefixDeg (Function.update w i (neInsertZero (w i))) i = prefixDeg w i :=
        prefixDeg_update_of_le' w le_rfl _
      have hsum_ins :
          (∑ x ∈ (Function.update w i (neInsertZero (w i)) i).1,
            Finsupp.single (Function.update (Function.update w i (neInsertZero (w i))) i
              (neErase (Function.update w i (neInsertZero (w i)) i) x h2ins))
              (zSign (prefixDeg (Function.update w i (neInsertZero (w i))) i +
                rankIn (Function.update w i (neInsertZero (w i)) i).1 x))) =
          Finsupp.single w (zSign (prefixDeg w i)) +
          ∑ x ∈ (w i).1,
            Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
              rw [Finset.nonempty_iff_ne_empty]; intro he
              have hc := congrArg Finset.card he
              have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                  ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                Finset.pred_card_le_card_erase
              rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
              have := Finset.card_pos.2 (w i).2; omega⟩)
              (zSign (prefixDeg w i + (rankIn (w i).1 x + 1))) := by
        have hcongr :
            (∑ x ∈ (Function.update w i (neInsertZero (w i)) i).1,
              Finsupp.single (Function.update (Function.update w i (neInsertZero (w i))) i
                (neErase (Function.update w i (neInsertZero (w i)) i) x h2ins))
                (zSign (prefixDeg (Function.update w i (neInsertZero (w i))) i +
                  rankIn (Function.update w i (neInsertZero (w i)) i).1 x))) =
            ∑ x ∈ insert 0 (w i).1,
              Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
                rw [Finset.nonempty_iff_ne_empty]; intro he
                have hc := congrArg Finset.card he
                have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                    ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                  Finset.pred_card_le_card_erase
                rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                have := Finset.card_pos.2 (w i).2; omega⟩)
                (zSign (prefixDeg w i + rankIn (insert 0 (w i).1) x)) := by
          refine Finset.sum_congr hset fun x _ ↦ ?_
          rw [hpd_ins, hset]
          congr 1
          funext k
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self, neInsertZero]
            apply Subtype.ext; simp only [neErase_val]
          · simp [Function.update_of_ne hk]
        rw [hcongr, Finset.sum_insert h0]
        congr 1
        · have hne0 : ((insert 0 (w i).1).erase 0).Nonempty := by
            rw [Finset.erase_insert h0]; exact (w i).2
          have he0 : (⟨(insert 0 (w i).1).erase 0, hne0⟩ : NEFinset a) = w i := by
            apply Subtype.ext; exact Finset.erase_insert h0
          rw [he0, Function.update_eq_self, rankIn_zero, add_zero]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [rankIn_insert_zero h0 hx]
      rw [hsum_ins, smul_add, Finsupp.smul_single, smul_eq_mul, mul_assoc, zSign_mul_self, mul_one]
      by_cases h2 : 2 ≤ (w i).1.card
      · have hnd : neDeg (w i) ≠ 0 := by rw [neDeg_eq]; omega
        simp only [h2, ↓reduceDIte, hnd, ↓reduceIte, sub_zero, map_sum]
        rw [add_assoc]
        suffices hcancel :
            (c * zSign (prefixDeg w i)) •
              (∑ x ∈ (w i).1,
                Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                      ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                    Finset.pred_card_le_card_erase
                  rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                  have := Finset.card_pos.2 (w i).2; omega⟩)
                  (zSign (prefixDeg w i + (rankIn (w i).1 x + 1)))) +
            c • (∑ x ∈ (w i).1,
              hCoord i (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x)))) = 0 by
          rw [hcancel, add_zero]
        rw [mul_smul, ← smul_add]
        suffices hinner :
            zSign (prefixDeg w i) •
              (∑ x ∈ (w i).1,
                Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                      ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                    Finset.pred_card_le_card_erase
                  rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                  have := Finset.card_pos.2 (w i).2; omega⟩)
                  (zSign (prefixDeg w i + (rankIn (w i).1 x + 1)))) +
            (∑ x ∈ (w i).1,
              hCoord i (Finsupp.single (Function.update w i (neErase (w i) x h2))
                (zSign (prefixDeg w i + rankIn (w i).1 x)))) = 0 by
          rw [hinner, smul_zero]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hCoord_single]
        have h0' : (0 : Fin (a + 1)) ∉ (Function.update w i (neErase (w i) x h2) i).1 := by
          rw [Function.update_self]; intro hm; rw [neErase_val] at hm
          exact h0 (Finset.mem_of_mem_erase hm)
        simp only [h0', ↓reduceIte]
        have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
        have hupd2 : Function.update (Function.update w i (neErase (w i) x h2)) i
            (neInsertZero (Function.update w i (neErase (w i) x h2) i)) =
            Function.update w i ⟨(insert 0 (w i).1).erase x, by
              rw [Finset.nonempty_iff_ne_empty]; intro he
              have hc := congrArg Finset.card he
              have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                  ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                Finset.pred_card_le_card_erase
              rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
              have := Finset.card_pos.2 (w i).2; omega⟩ := by
          funext k
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self, neInsertZero]
            apply Subtype.ext; dsimp only
            rw [neErase_val, Finset.erase_insert_of_ne hx0.symm]
          · simp [Function.update_of_ne hk]
        have hpd2 : prefixDeg (Function.update w i (neErase (w i) x h2)) i = prefixDeg w i :=
          prefixDeg_update_of_le' w le_rfl _
        rw [hupd2, hpd2, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
        have hs : zSign (prefixDeg w i) * zSign (prefixDeg w i + (rankIn (w i).1 x + 1)) +
            zSign (prefixDeg w i + rankIn (w i).1 x) * zSign (prefixDeg w i) = 0 := by
          rw [zSign_add (prefixDeg w i) (rankIn (w i).1 x + 1),
            zSign_add (prefixDeg w i) (rankIn (w i).1 x), zSign_succ]
          ring
        rw [hs, Finsupp.single_zero]
      · have hcard1 : (w i).1.card = 1 := by have := Finset.card_pos.2 (w i).2; omega
        have hnd : neDeg (w i) = 0 := by rw [neDeg_eq]; omega
        simp only [h2, ↓reduceDIte, map_zero, smul_zero, add_zero, hnd, ↓reduceIte]
        obtain ⟨a0, ha0⟩ := Finset.card_eq_one.1 hcard1
        have ha0_ne : a0 ≠ 0 := fun h ↦ h0 (ha0.symm ▸ Finset.mem_singleton.2 h.symm)
        have hsum_sing :
            (∑ x ∈ (w i).1,
              Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
                rw [Finset.nonempty_iff_ne_empty]; intro he
                have hc := congrArg Finset.card he
                have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                    ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                  Finset.pred_card_le_card_erase
                rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                have := Finset.card_pos.2 (w i).2; omega⟩)
                (zSign (prefixDeg w i + (rankIn (w i).1 x + 1)))) =
            Finsupp.single (Function.update w i (neSingleton 0))
              (zSign (prefixDeg w i + 1)) := by
          have h1 :
              (∑ x ∈ (w i).1,
                Finsupp.single (Function.update w i ⟨(insert 0 (w i).1).erase x, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                      ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                    Finset.pred_card_le_card_erase
                  rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                  have := Finset.card_pos.2 (w i).2; omega⟩)
                  (zSign (prefixDeg w i + (rankIn (w i).1 x + 1)))) =
              ∑ x ∈ ({a0} : Finset (Fin (a + 1))),
                Finsupp.single (Function.update w i (neSingleton 0))
                  (zSign (prefixDeg w i + 1)) := by
            refine Finset.sum_congr ha0 fun x hx ↦ ?_
            have hxa : x = a0 := Finset.mem_singleton.1 hx
            subst hxa
            have hsub0 : (⟨(insert (0 : Fin (a + 1)) (w i).1).erase x, by
                rw [Finset.nonempty_iff_ne_empty]; intro he
                have hc := congrArg Finset.card he
                have hle : (insert (0 : Fin (a + 1)) (w i).1).card - 1 ≤
                    ((insert (0 : Fin (a + 1)) (w i).1).erase x).card :=
                  Finset.pred_card_le_card_erase
                rw [hc, Finset.card_empty, Finset.card_insert_of_notMem h0] at hle
                have := Finset.card_pos.2 (w i).2; omega⟩ : NEFinset a) = neSingleton 0 := by
              apply Subtype.ext; dsimp only
              rw [neSingleton_val, ha0, Finset.erase_insert_of_ne ha0_ne.symm,
                Finset.erase_singleton]
              rfl
            have hr0 : rankIn (w i).1 x = 0 := by
              rw [ha0]; simp only [rankIn_eq]
              have : ({x} : Finset (Fin (a + 1))).filter (· < x) = ∅ := by
                ext y
                simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and, not_lt]
                rintro rfl; exact le_rfl
              rw [this, Finset.card_empty]
            rw [hsub0, hr0, zero_add]
          rw [h1, Finset.sum_singleton]
        rw [hsum_sing, Finsupp.smul_single, smul_eq_mul, zSign_succ]
        have hcoef : c * zSign (prefixDeg w i) * -zSign (prefixDeg w i) = -c := by
          have hsq := zSign_mul_self (prefixDeg w i)
          linear_combination -c * hsq
        rw [hcoef, Finsupp.single_neg, sub_eq_add_neg]

private lemma dCoord_hCoord_add_ne {a p : ℕ} {i j : Fin p} (hij : j ≠ i) (v : CubeChains a p) :
    dCoord j (hCoord i v) + hCoord i (dCoord j v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    calc dCoord j (hCoord i x) + dCoord j (hCoord i y) +
          (hCoord i (dCoord j x) + hCoord i (dCoord j y))
        = (dCoord j (hCoord i x) + hCoord i (dCoord j x)) +
          (dCoord j (hCoord i y) + hCoord i (dCoord j y)) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | single w c =>
    rw [hCoord_single, dCoord_single]
    by_cases h0 : (0 : Fin (a + 1)) ∈ (w i).1
    · simp only [h0, ↓reduceIte, map_zero, zero_add, map_smul]
      by_cases h2 : 2 ≤ (w j).1.card
      · simp only [h2, ↓reduceDIte, map_sum]
        suffices hz : ∑ x ∈ (w j).1, hCoord i (Finsupp.single (Function.update w j
            (neErase (w j) x h2)) (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 by
          rw [hz, smul_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hCoord_single]
        have h0' : (0 : Fin (a + 1)) ∈ (Function.update w j (neErase (w j) x h2) i).1 := by
          rw [Function.update_of_ne hij.symm]; exact h0
        simp only [h0', ↓reduceIte]
      · simp only [h2, ↓reduceDIte, map_zero, smul_zero]
    · simp only [h0, ↓reduceIte, dCoord_single, map_smul]
      by_cases h2 : 2 ≤ (w j).1.card
      · have h2' : 2 ≤ (Function.update w i (neInsertZero (w i)) j).1.card := by
          rw [Function.update_of_ne hij]; exact h2
        simp only [h2, h2', ↓reduceDIte, map_sum, mul_smul, ← smul_add]
        suffices hinner :
            zSign (prefixDeg w i) •
              (∑ x ∈ (Function.update w i (neInsertZero (w i)) j).1,
                Finsupp.single (Function.update (Function.update w i (neInsertZero (w i))) j
                  (neErase (Function.update w i (neInsertZero (w i)) j) x h2'))
                  (zSign (prefixDeg (Function.update w i (neInsertZero (w i))) j +
                    rankIn (Function.update w i (neInsertZero (w i)) j).1 x))) +
            ∑ x ∈ (w j).1,
              hCoord i (Finsupp.single (Function.update w j (neErase (w j) x h2))
                (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 by
          rw [hinner, smul_zero]
        have hset : (Function.update w i (neInsertZero (w i)) j).1 = (w j).1 := by
          rw [Function.update_of_ne hij]
        rw [Finset.smul_sum]
        have hrew :
            (∑ x ∈ (Function.update w i (neInsertZero (w i)) j).1,
              zSign (prefixDeg w i) •
                Finsupp.single (Function.update (Function.update w i (neInsertZero (w i))) j
                  (neErase (Function.update w i (neInsertZero (w i)) j) x h2'))
                  (zSign (prefixDeg (Function.update w i (neInsertZero (w i))) j +
                    rankIn (Function.update w i (neInsertZero (w i)) j).1 x))) =
            ∑ x ∈ (w j).1,
              Finsupp.single (Function.update (Function.update w i (neInsertZero (w i))) j
                  (neErase (w j) x h2))
                (zSign (prefixDeg w i) *
                  zSign (prefixDeg (Function.update w i (neInsertZero (w i))) j +
                    rankIn (w j).1 x)) := by
          refine Finset.sum_congr hset fun x _ ↦ ?_
          rw [Finsupp.smul_single, smul_eq_mul, hset]
          congr 1
          have hne : neErase (Function.update w i (neInsertZero (w i)) j) x h2' =
              neErase (w j) x h2 := by
            apply Subtype.ext; rw [neErase_val, neErase_val, Function.update_of_ne hij]
          rw [hne]
        rw [hrew, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hCoord_single]
        have h0' : (0 : Fin (a + 1)) ∉ (Function.update w j (neErase (w j) x h2) i).1 := by
          rw [Function.update_of_ne hij.symm]; exact h0
        simp only [h0', ↓reduceIte]
        have hne2 : neInsertZero (Function.update w j (neErase (w j) x h2) i) =
            neInsertZero (w i) := by
          apply Subtype.ext; change insert 0 (Function.update w j _ i).1 = insert 0 (w i).1
          rw [Function.update_of_ne hij.symm]
        rw [hne2, Function.update_comm hij, ← Finsupp.single_add]
        rcases lt_or_gt_of_ne hij with hji | hij_lt
        · have h1 := prefixDeg_update_of_le' w hji.le (neInsertZero (w i))
          have h2p := prefixDeg_update_neErase_of_lt w hji hx h2
          rw [h1, ← zSign_add, ← zSign_add]
          have hsum_eq :
              prefixDeg w i + (prefixDeg w j + rankIn (w j).1 x) =
              (prefixDeg w j + rankIn (w j).1 x +
                prefixDeg (Function.update w j (neErase (w j) x h2)) i) + 1 := by omega
          rw [hsum_eq, zSign_succ, neg_add_cancel, Finsupp.single_zero]
        · have h1 := prefixDeg_update_neInsertZero_of_lt w hij_lt h0
          have h2p := prefixDeg_update_of_le' w hij_lt.le (neErase (w j) x h2)
          rw [h1, h2p, ← zSign_add, ← zSign_add]
          have hsum_eq :
              prefixDeg w i + (prefixDeg w j + 1 + rankIn (w j).1 x) =
              (prefixDeg w j + rankIn (w j).1 x + prefixDeg w i) + 1 := by omega
          rw [hsum_eq, zSign_succ, neg_add_cancel, Finsupp.single_zero]
      · have h2' : ¬ 2 ≤ (Function.update w i (neInsertZero (w i)) j).1.card := by
          rw [Function.update_of_ne hij]; exact h2
        simp only [h2, h2', ↓reduceDIte, map_zero, smul_zero, add_zero]

private lemma dCoord_piPrefix_of_lt {a p : ℕ} {k : ℕ} {j : Fin p} (hjk : j.val < k)
    (v : CubeChains a p) : dCoord j (piPrefix k v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single w c =>
    rw [piPrefix_single]
    split_ifs
    · rw [dCoord_single]
      have h2 : ¬ 2 ≤ ((fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) j).1.card := by
        simp [hjk, neSingleton_val]
      simp only [h2, ↓reduceDIte, smul_zero]
    · simp

private lemma piPrefix_dCoord_of_lt {a p : ℕ} {k : ℕ} {j : Fin p} (hjk : j.val < k)
    (v : CubeChains a p) : piPrefix k (dCoord j v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single w c =>
    rw [dCoord_single, map_smul]
    by_cases h2 : 2 ≤ (w j).1.card
    · simp only [h2, ↓reduceDIte, map_sum]
      by_cases hcard2 : (w j).1.card = 2
      · by_cases hother : ∀ m : Fin p, m.val < k → m ≠ j → neDeg (w m) = 0
        · obtain ⟨x0, y0, hxy, hpair⟩ := Finset.card_eq_two.1 hcard2
          have hsum0 :
              ∑ x ∈ (w j).1, piPrefix k (Finsupp.single (Function.update w j (neErase (w j) x h2))
                (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 := by
            have hall (x : Fin (a + 1)) (hx : x ∈ (w j).1) :
                ∀ m : Fin p, m.val < k →
                  neDeg (Function.update w j (neErase (w j) x h2) m) = 0 := by
              intro m hmk
              by_cases hmj : m = j
              · subst hmj; rw [Function.update_self]; simp only [neDeg_eq, neErase_val]
                rw [Finset.card_erase_of_mem hx]; omega
              · rw [Function.update_of_ne hmj]; exact hother m hmk hmj
            have heq_tup (x : Fin (a + 1)) :
                (fun m : Fin p ↦ if m.val < k then neSingleton 0
                  else Function.update w j (neErase (w j) x h2) m) =
                (fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) := by
              funext m; split_ifs with hmk
              · rfl
              · have hmj : m ≠ j := fun h ↦ hmk (h ▸ hjk)
                exact Function.update_of_ne hmj _ _
            have hterm (x : Fin (a + 1)) (hx : x ∈ (w j).1) :
                piPrefix k (Finsupp.single (Function.update w j (neErase (w j) x h2))
                  (zSign (prefixDeg w j + rankIn (w j).1 x))) =
                Finsupp.single (fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m)
                  (zSign (prefixDeg w j + rankIn (w j).1 x)) := by
              rw [piPrefix_single, ite_eq_left_iff.2 (fun hn ↦ absurd (hall x hx) hn), heq_tup]
            rw [Finset.sum_congr rfl hterm, hpair, Finset.sum_pair hxy, ← Finsupp.single_add]
            have hrk : (rankIn {x0, y0} x0 = 0 ∧ rankIn {x0, y0} y0 = 1) ∨
                (rankIn {x0, y0} x0 = 1 ∧ rankIn {x0, y0} y0 = 0) := by
              rcases lt_or_gt_of_ne hxy with hlt | hgt
              · left; constructor
                · simp only [rankIn_eq]
                  have : ({x0, y0} : Finset (Fin (a + 1))).filter (· < x0) = ∅ := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                      Finset.notMem_empty, iff_false, not_and]
                    rintro (rfl | rfl) <;> [exact lt_irrefl _; exact not_lt.2 hlt.le]
                  rw [this, Finset.card_empty]
                · simp only [rankIn_eq]
                  have : ({x0, y0} : Finset (Fin (a + 1))).filter (· < y0) = {x0} := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hz⟩
                      · rfl
                      · exact absurd hz (lt_irrefl _)
                    · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
                  rw [this, Finset.card_singleton]
              · right; constructor
                · simp only [rankIn_eq]
                  have : ({x0, y0} : Finset (Fin (a + 1))).filter (· < x0) = {y0} := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hz⟩
                      · exact absurd hz (lt_irrefl _)
                      · rfl
                    · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
                  rw [this, Finset.card_singleton]
                · simp only [rankIn_eq]
                  have : ({x0, y0} : Finset (Fin (a + 1))).filter (· < y0) = ∅ := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                      Finset.notMem_empty, iff_false, not_and]
                    rintro (rfl | rfl) <;> [exact not_lt.2 hgt.le; exact lt_irrefl _]
                  rw [this, Finset.card_empty]
            rcases hrk with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
              simp [h1, h2', zSign_succ, add_neg_cancel, neg_add_cancel]
          rw [hsum0, smul_zero]
        · push Not at hother
          rcases hother with ⟨m, hmk, hmj, hdeg⟩
          suffices hz : ∑ x ∈ (w j).1, piPrefix k (Finsupp.single (Function.update w j
              (neErase (w j) x h2)) (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 by
            rw [hz, smul_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [piPrefix_single, ite_eq_right_iff.2]
          intro hall
          have := hall m hmk
          rw [Function.update_of_ne hmj] at this
          exact absurd this hdeg
      · suffices hz : ∑ x ∈ (w j).1, piPrefix k (Finsupp.single (Function.update w j
            (neErase (w j) x h2)) (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 by
          rw [hz, smul_zero]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [piPrefix_single, ite_eq_right_iff.2]
        intro hall
        have := hall j hjk
        rw [Function.update_self] at this
        simp only [neDeg_eq, neErase_val] at this
        rw [Finset.card_erase_of_mem hx] at this; omega
    · simp only [h2, ↓reduceDIte, map_zero, smul_zero]

private lemma dCoord_piPrefix_comm_of_le {a p : ℕ} {k : ℕ} {j : Fin p} (hkj : k ≤ j.val)
    (v : CubeChains a p) : piPrefix k (dCoord j v) = dCoord j (piPrefix k v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [dCoord_single, piPrefix_single, map_smul]
    by_cases hall : ∀ m : Fin p, m.val < k → neDeg (w m) = 0
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hall hn), dCoord_single]
      have hnot : ¬ j.val < k := by omega
      have hwj : (fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) j = w j := by
        simp [hnot]
      have hpd : prefixDeg (fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) j =
          prefixDeg w j := by
        rw [prefixDeg_eq, prefixDeg_eq]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hmk
        · rw [hall m hmk, neDeg_neSingleton]
        · rfl
      by_cases h2 : 2 ≤ (w j).1.card
      · have h2' : 2 ≤ ((fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) j).1.card :=
          hwj ▸ h2
        simp only [h2, h2', ↓reduceDIte, map_sum]
        congr 1
        refine Finset.sum_congr (congrArg Subtype.val hwj.symm) fun x _ ↦ ?_
        rw [piPrefix_single]
        have hall' : ∀ m : Fin p, m.val < k →
            neDeg (Function.update w j (neErase (w j) x h2) m) = 0 := by
          intro m hmk
          rw [Function.update_of_ne (fun h ↦ by omega)]
          exact hall m hmk
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hall' hn), hpd]
        congr 1
        · funext m
          by_cases hmj : m = j
          · subst hmj
            simp only [hnot, ↓reduceIte, Function.update_self]
          · simp only [Function.update_of_ne hmj]
        · simp only [hnot, ↓reduceIte]
      · have h2' : ¬ 2 ≤ ((fun m : Fin p ↦ if m.val < k then neSingleton 0 else w m) j).1.card :=
          by rwa [hwj]
        simp only [h2, h2', ↓reduceDIte, map_zero, smul_zero]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hall), map_zero]
      by_cases h2 : 2 ≤ (w j).1.card
      · simp only [h2, ↓reduceDIte, map_sum]
        suffices hz : ∑ x ∈ (w j).1, piPrefix k (Finsupp.single (Function.update w j
            (neErase (w j) x h2)) (zSign (prefixDeg w j + rankIn (w j).1 x))) = 0 by
          rw [hz, smul_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [piPrefix_single, ite_eq_right_iff.2]
        intro hall'
        exfalso; apply hall; intro m hmk
        have := hall' m hmk
        rwa [Function.update_of_ne (fun h ↦ by omega)] at this
      · simp only [h2, ↓reduceDIte, map_zero, smul_zero]

private lemma piCoord_comp_piPrefix {a p : ℕ} (k : Fin p) (v : CubeChains a p) :
    piCoord k (piPrefix k.val v) = piPrefix (k.val + 1) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [piPrefix_single, piPrefix_single]
    by_cases hlt : ∀ j : Fin p, j.val < k.val → neDeg (w j) = 0
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd hlt hn), piCoord_single]
      simp only [lt_irrefl, ↓reduceIte]
      by_cases hdk : neDeg (w k) = 0
      · have hall : ∀ j : Fin p, j.val < k.val + 1 → neDeg (w j) = 0 := by
          intro j hj
          by_cases hjk : j.val < k.val
          · exact hlt j hjk
          · have : j = k := Fin.ext (by omega)
            exact this ▸ hdk
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hdk hn),
          ite_eq_left_iff.2 (fun hn ↦ absurd hall hn)]
        congr 1; funext j
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          by_cases hj : j.val < k.val
          · have hj' : j.val < k.val + 1 := by omega
            simp [hj, hj']
          · have hj' : ¬ j.val < k.val + 1 := by
              intro h; exact hjk (Fin.ext (by omega))
            simp [hj, hj']
      · have hnot : ¬ ∀ j : Fin p, j.val < k.val + 1 → neDeg (w j) = 0 := fun h ↦
          hdk (h k (Nat.lt_succ_self _))
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hdk),
          ite_eq_right_iff.2 (fun h ↦ absurd h hnot)]
    · have hnot : ¬ ∀ j : Fin p, j.val < k.val + 1 → neDeg (w j) = 0 := fun h ↦
        hlt fun j hj ↦ h j (by omega)
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt),
        ite_eq_right_iff.2 (fun h ↦ absurd h hnot), map_zero]

private lemma piPrefix_zero {a p : ℕ} (v : CubeChains a p) : piPrefix 0 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single w c => simp [piPrefix_single]

private lemma piPrefix_p {a p : ℕ} (v : CubeChains a p) :
    piPrefix p v = cubeAug v • Finsupp.single (baseVertexTuple a p) 1 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | single w c =>
    rw [piPrefix_single]
    rw [cubeAug_single]
    have hiff : (∀ j : Fin p, j.val < p → neDeg (w j) = 0) ↔ totDeg w = 0 := by
      simp only [totDeg_eq]
      rw [Finset.sum_eq_zero_iff]
      exact ⟨fun h j _ ↦ h j j.isLt, fun h j _ ↦ h j (Finset.mem_univ j)⟩
    by_cases ht : totDeg w = 0
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd (hiff.2 ht) hn),
        ite_eq_left_iff.2 (fun hn ↦ absurd ht hn), Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1; funext j; simp [j.isLt, baseVertexTuple_apply]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd (hiff.1 h) ht),
        ite_eq_right_iff.2 (fun h ↦ absurd h ht), zero_smul]

/-- Explicit `ℤ`-linear contracting homotopy `cubeHomotopy : CubeChains a p →ₗ[ℤ] CubeChains a p`
onto the base vertex tuple `[0]^p` (`\label{def:sct-wcc-homotopy}`). -/
def cubeHomotopy {a p : ℕ} : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  ∑ k : Fin p, (hCoord k).comp (piPrefix k.val)

lemma cubeHomotopy_apply {a p : ℕ} (v : CubeChains a p) :
    cubeHomotopy v = ∑ k : Fin p, hCoord k (piPrefix k.val v) := by
  simp [cubeHomotopy]

/-- Contracting homotopy identity:
`dTensor (cubeHomotopy v) + cubeHomotopy (dTensor v) = v - cubeAug v • [0]^p`
(`\label{thm:sct-wcc-homotopy}`). -/
theorem dTensor_cubeHomotopy_add {a p : ℕ} (v : CubeChains a p) :
    dTensor (cubeHomotopy v) + cubeHomotopy (dTensor v) =
      v - cubeAug v • Finsupp.single (baseVertexTuple a p) 1 := by
  have hstep (k : Fin p) :
      dTensor (hCoord k (piPrefix k.val v)) + hCoord k (piPrefix k.val (dTensor v)) =
        piPrefix k.val v - piPrefix (k.val + 1) v := by
    rw [dTensor_eq_sum_dCoord, dTensor_eq_sum_dCoord, map_sum, map_sum, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ j ∈ Finset.univ.erase k,
        (dCoord j (hCoord k (piPrefix k.val v)) + hCoord k (piPrefix k.val (dCoord j v))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      by_cases hlt : j.val < k.val
      · rw [piPrefix_dCoord_of_lt hlt, map_zero, add_zero]
        have hanti := dCoord_hCoord_add_ne hjk (piPrefix k.val v)
        rw [dCoord_piPrefix_of_lt hlt, map_zero, add_zero] at hanti
        exact hanti
      · rw [dCoord_piPrefix_comm_of_le (by omega)]
        exact dCoord_hCoord_add_ne hjk (piPrefix k.val v)
    rw [hrest, add_zero, dCoord_piPrefix_comm_of_le le_rfl, dCoord_hCoord_add_same,
      piCoord_comp_piPrefix]
  unfold cubeHomotopy
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun k _ ↦ hstep k]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ piPrefix k v - piPrefix (k + 1) v) p,
    Finset.sum_range_sub' (fun k ↦ piPrefix k v) p, piPrefix_zero, piPrefix_p]

/-- `cubeHomotopy` shifts pure homological degree by `+1` (`\label{thm:sct-wcc-homotopy}`). -/
theorem isPureDeg_cubeHomotopy {a p : ℕ} {d : ℕ} {v : CubeChains a p} (hv : IsPureDeg d v) :
    IsPureDeg (d + 1) (cubeHomotopy v) := by
  unfold cubeHomotopy
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine isPureDeg_sum fun k _ ↦ ?_
  have hpi : IsPureDeg d (piPrefix k.val v) := by
    rw [show v = ∑ w ∈ v.support, Finsupp.single w (v w) from (Finsupp.sum_single v).symm, map_sum]
    refine isPureDeg_sum fun w hw ↦ ?_
    rw [piPrefix_single]
    split_ifs with hall
    · refine isPureDeg_single ?_ _
      rw [← hv w hw]; simp only [totDeg_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · rw [hall j hjk, neDeg_neSingleton]
      · rfl
    · exact isPureDeg_zero d
  set u := piPrefix k.val v
  rw [show u = ∑ w ∈ u.support, Finsupp.single w (u w) from (Finsupp.sum_single u).symm, map_sum]
  refine isPureDeg_sum fun w hw ↦ ?_
  rw [hCoord_single]
  split_ifs with h0
  · exact isPureDeg_zero (d + 1)
  · refine isPureDeg_single ?_ _
    rw [← hpi w hw]; simp only [totDeg_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun j ↦ neDeg (w j)) (Finset.mem_univ k)]
    have hsum : ∑ j ∈ Finset.univ.erase k, neDeg (Function.update w k (neInsertZero (w k)) j) =
        ∑ j ∈ Finset.univ.erase k, neDeg (w j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum, Function.update_self]
    have hdeg : neDeg (neInsertZero (w k)) = neDeg (w k) + 1 := by
      simp only [neDeg_eq, neInsertZero]
      rw [Finset.card_insert_of_notMem h0]
      have := Finset.card_pos.2 (w k).2; omega
    omega

end ContractingHomotopy

/-! ### Section 2: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathCubeHomotopy`:
1. Contracting homotopy identity on `CubeChains 1 3`;
2. `cubeHomotopy` raises pure degree `0` to `1`;
3. Sharpness: `cubeAug` vanishes on pure-degree `2` chains. -/
theorem ground_and_sharpness_wreathCubeHomotopy :
    dTensor (cubeHomotopy (Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ))) +
        cubeHomotopy (dTensor (Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ))) =
      Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ) -
        cubeAug (Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ)) •
          Finsupp.single (baseVertexTuple 1 3) 1 ∧
      IsPureDeg 1 (cubeHomotopy (Finsupp.single (baseVertexTuple 1 3) (1 : ℤ))) ∧
      cubeAug (Finsupp.single (fun _ : Fin 2 ↦ neUniv 1) (1 : ℤ)) = 0 := by
  refine ⟨dTensor_cubeHomotopy_add _, isPureDeg_cubeHomotopy ?_, ?_⟩
  · refine isPureDeg_single ?_ 1
    simp [totDeg_eq, baseVertexTuple_apply, neDeg_neSingleton]
  · exact cubeAug_eq_zero_of_isPureDeg (d := 2) (by omega)
      (isPureDeg_single (by simp [totDeg_eq, neDeg_eq, neUniv_val]) 1)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy
