/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Exact Top-Degree Diagonal Coefficient for `cubeDiag`

Proves the exact integer recurrence for the leading coefficient of the acyclic-models diagonal
`cubeDiag hp q ((p - 1) * q)` on the top simplex tuple `(neUniv q)^p`:

* for `p = 2` and every `q ≥ 1`:
  `M(q + 1) = zSign q * M(q)`;
* for every odd prime `p = 2m + 1` and every `q ≥ 1`:
  `M(q + 1) = zSign (m * q) * (m.factorial : ℤ) * M(q)`.

Consequently, for every prime `p` and every `q : ℕ`, the mod-`p` top-degree coefficient
`cubeDiagTopCoeff hp q := ((cubeDiag hp.pos q ((p - 1) * q) (fun _ ↦ neUniv q) : ℤ) : ZMod p)`
is nonzero in `ZMod p`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Ann. of Math. Studies **50**,
  Princeton Univ. Press, 1962, Chapter VII.
-/

public noncomputable section

open Finset
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeAlternating
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTopCoeff

/-! ### Section 1: Mask Tuples and Exact Homotopy/Boundary Projection -/

section MaskTuples

private lemma zSign_two_mul' (m : ℕ) : zSign (2 * m) = 1 := by
  rw [two_mul, zSign_add, zSign_mul_self]

private lemma zSign_mod_two' {x y : ℕ} (h : x % 2 = y % 2) : zSign x = zSign y := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [← two_mul, ← two_mul, zSign_two_mul', zSign_two_mul']
  · omega
  · omega
  · rw [zSign_succ, zSign_succ, zSign_two_mul', zSign_two_mul']

private lemma finsupp_sum_apply' {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private lemma mem_support_finsupp_sum' {α ι M : Type*} [AddCommMonoid M]
    {s : Finset ι} {f : ι → α →₀ M} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  by_contra hall; push Not at hall
  have hz : (∑ i ∈ s, f i) a = 0 := by
    rw [finsupp_sum_apply']
    exact Finset.sum_eq_zero fun i hi ↦ Finsupp.notMem_support_iff.1 (hall i hi)
  exact (Finsupp.mem_support_iff.1 ha) hz

/-- The codimension-`1` face `{1, …, a + 2}` of `Δ^{a + 2}` missing vertex `0`. -/
private def maskFace (a : ℕ) : NEFinset (a + 2) :=
  neCoface (0 : Fin (a + 3)) (neUniv (a + 1))

private lemma maskFace_val (a : ℕ) :
    (maskFace a).1 = Finset.univ.erase (0 : Fin (a + 3)) := by
  ext x
  simp only [maskFace, neCoface_val, Finset.mem_map, neUniv_val, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · rintro ⟨y, rfl⟩
    change cofaceMap 0 y ≠ 0
    rw [cofaceMap_apply]; exact Fin.succ_ne_zero y
  · intro hx
    refine ⟨x.pred hx, ?_⟩
    change cofaceMap 0 (x.pred hx) = x
    rw [cofaceMap_apply]; exact Fin.succ_pred x hx

private lemma zero_notMem_maskFace (a : ℕ) : (0 : Fin (a + 3)) ∉ (maskFace a).1 := by
  rw [maskFace_val]; simp

private lemma neInsertZero_maskFace (a : ℕ) : neInsertZero (maskFace a) = neUniv (a + 2) := by
  apply Subtype.ext
  rw [neInsertZero_val, maskFace_val, neUniv_val, Finset.insert_erase (Finset.mem_univ _)]

private lemma neDeg_maskFace (a : ℕ) : neDeg (maskFace a) = a + 1 := by
  rw [neDeg_eq, maskFace_val, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

private lemma neDeg_neUniv' (n : ℕ) : neDeg (neUniv n) = n := by
  rw [neDeg_eq, neUniv_val, Finset.card_univ, Fintype.card_fin]; omega

/-- Basis tuple `maskTuple a p S` on `Δ^{a + 2}` with coordinate `j` equal to `maskFace a`
(missing vertex `0`) if `j ∈ S` and `neUniv (a + 2)` otherwise. -/
private def maskTuple (a p : ℕ) (S : Finset (Fin p)) : CubeBasis (a + 2) p :=
  fun j ↦ if j ∈ S then maskFace a else neUniv (a + 2)

private lemma maskTuple_empty (a p : ℕ) :
    maskTuple a p ∅ = fun _ ↦ neUniv (a + 2) := by
  funext j; simp [maskTuple]

private lemma maskTuple_univ (a p : ℕ) :
    maskTuple a p Finset.univ =
      basisCoface (0 : Fin (a + 3)) (fun _ : Fin p ↦ neUniv (a + 1)) := by
  funext j; simp [maskTuple, basisCoface_apply, maskFace]

private lemma neDeg_maskTuple (a p : ℕ) (S : Finset (Fin p)) (j : Fin p) :
    neDeg (maskTuple a p S j) = if j ∈ S then a + 1 else a + 2 := by
  simp only [maskTuple]; split_ifs <;> simp [neDeg_maskFace, neDeg_neUniv']

private lemma totDeg_maskTuple (a p : ℕ) (S : Finset (Fin p)) :
    totDeg (maskTuple a p S) + S.card = p * (a + 2) := by
  rw [totDeg_eq]
  have hterm : ∀ j : Fin p, neDeg (maskTuple a p S j) + (if j ∈ S then 1 else 0) = a + 2 := by
    intro j; rw [neDeg_maskTuple]; split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hterm j
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Nat.cast_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

private lemma cyclicPerm_maskTuple {a p : ℕ} (hp : 0 < p) (S : Finset (Fin p)) :
    cyclicPerm hp (maskTuple a p S) = maskTuple a p (S.image (shiftIdxInv hp)) := by
  funext j
  simp only [cyclicPerm_apply, maskTuple]
  have hiff : shiftIdx hp j ∈ S ↔ j ∈ S.image (shiftIdxInv hp) := by
    simp only [Finset.mem_image]
    exact ⟨fun h ↦ ⟨shiftIdx hp j, h, shiftIdxInv_inv hp j⟩,
      fun ⟨i, hi, hij⟩ ↦ by rw [← hij, shiftIdx_inv hp i]; exact hi⟩
  by_cases h : shiftIdx hp j ∈ S
  · simp [h, hiff.1 h]
  · simp [h, mt hiff.2 h]

private lemma cyclicSign_maskTuple_mod {a p : ℕ} (hp : 0 < p) (S : Finset (Fin p)) :
    cyclicSign hp (maskTuple a p S) =
      zSign (neDeg (maskTuple a p S ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) *
        (p * (a + 2) - S.card + 1)) := by
  rw [cyclicSign_eq]
  set last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  have hsum : prefixDeg (maskTuple a p S) last + neDeg (maskTuple a p S last) =
      totDeg (maskTuple a p S) := by
    rw [prefixDeg_eq, totDeg_eq, add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Fin.lt_def]
    have hlv : last.val = p - 1 := rfl
    have hjlt := j.isLt
    constructor
    · intro hlt heq; rw [heq] at hlt; omega
    · intro hne; have hne' : j.val ≠ last.val := fun h ↦ hne (Fin.ext h); omega
  have htot := totDeg_maskTuple a p S
  have hle : neDeg (maskTuple a p S last) ≤ p * (a + 2) - S.card := by omega
  have hpref : prefixDeg (maskTuple a p S) last = p * (a + 2) - S.card -
      neDeg (maskTuple a p S last) := by omega
  rw [hpref]
  set d := neDeg (maskTuple a p S last)
  set T := p * (a + 2) - S.card
  have hpar : (d * (T - d)) % 2 = (d * (T + 1)) % 2 := by
    rcases Nat.even_or_odd d with ⟨k, hd⟩ | ⟨k, hd⟩
    · rw [hd]; simp only [← two_mul, mul_assoc, Nat.mul_mod_right]
    · rw [hd] at hle ⊢
      have h1 : (2 * k + 1) * (T - (2 * k + 1)) + 2 * (2 * k + 1) * (k + 1) =
          (2 * k + 1) * (T + 1) := by
        have h2 : T - (2 * k + 1) + 2 * (k + 1) = T + 1 := by omega
        calc (2 * k + 1) * (T - (2 * k + 1)) + 2 * (2 * k + 1) * (k + 1)
            = (2 * k + 1) * (T - (2 * k + 1) + 2 * (k + 1)) := by ring
          _ = (2 * k + 1) * (T + 1) := by rw [h2]
      have hmod := congrArg (· % 2) h1
      rw [show 2 * (2 * k + 1) * (k + 1) = (2 * k + 1) * (k + 1) * 2 by ring,
        Nat.add_mul_mod_self_right] at hmod
      exact hmod
  exact zSign_mod_two' hpar

/-- Exact coefficient of `cubeHomotopy v` on `maskTuple a p S`: vanishes if `0 ∈ S`, and equals
`v (maskTuple a p (insert 0 S))` if `0 ∉ S` (`\label{lem:sct-wtc-homotopy}`). -/
private lemma cubeHomotopy_maskTuple {a p : ℕ} (hp : 0 < p) (v : CubeChains (a + 2) p)
    (S : Finset (Fin p)) :
    (cubeHomotopy v) (maskTuple a p S) =
      if (⟨0, hp⟩ : Fin p) ∈ S then 0 else v (maskTuple a p (insert ⟨0, hp⟩ S)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | single w c =>
    rw [cubeHomotopy_apply, finsupp_sum_apply']
    have hpos : ∀ k : Fin p, k ≠ ⟨0, hp⟩ →
        (hCoord k (piPrefix k.val (Finsupp.single w c))) (maskTuple a p S) = 0 := by
      intro k hk
      rw [piPrefix_single]
      split_ifs with hall
      · rw [hCoord_single]
        simp only [lt_irrefl, ↓reduceIte]
        split_ifs with h0
        · simp
        · rw [Finsupp.single_apply, ite_eq_right_iff]
          intro heq; exfalso
          have h0eq := congrFun heq ⟨0, hp⟩
          have hk0 : (⟨0, hp⟩ : Fin p) ≠ k := hk.symm
          have hlt0 : (0 : ℕ) < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
          rw [Function.update_of_ne hk0] at h0eq
          simp only [hlt0, ↓reduceIte] at h0eq
          have hd := congrArg neDeg h0eq
          rw [neDeg_neSingleton, neDeg_maskTuple] at hd
          split_ifs at hd
      · simp
    rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p) (fun k _ hk ↦ hpos k hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [piPrefix_single]
    simp only [not_lt_zero, ↓reduceIte, forall_false, implies_true, hCoord_single]
    have hpd0 : prefixDeg w ⟨0, hp⟩ = 0 := by
      rw [prefixDeg_eq]
      have hemp : Finset.univ.filter (· < (⟨0, hp⟩ : Fin p)) = ∅ := by
        ext j; simp [Fin.lt_def]
      rw [hemp, Finset.sum_empty]
    rw [hpd0, zSign_zero, mul_one]
    by_cases h0S : (⟨0, hp⟩ : Fin p) ∈ S
    · simp only [h0S, ↓reduceIte]
      split_ifs with h0w
      · simp
      · rw [Finsupp.single_apply, ite_eq_right_iff]
        intro heq; exfalso
        have h0eq := congrFun heq ⟨0, hp⟩
        rw [Function.update_self] at h0eq
        have hm0 : (0 : Fin (a + 3)) ∈ (neInsertZero (w ⟨0, hp⟩)).1 := by
          rw [neInsertZero_val]; exact Finset.mem_insert_self _ _
        rw [h0eq, maskTuple, ite_eq_left h0S] at hm0
        exact zero_notMem_maskFace a hm0
    · simp only [h0S, ↓reduceIte]
      by_cases hw : w = maskTuple a p (insert ⟨0, hp⟩ S)
      · subst hw
        have h0w : (0 : Fin (a + 3)) ∉ (maskTuple a p (insert ⟨0, hp⟩ S) ⟨0, hp⟩).1 := by
          simp only [maskTuple, Finset.mem_insert_self, ↓reduceIte]
          exact zero_notMem_maskFace a
        simp only [h0w, ↓reduceIte, Finsupp.single_eq_same]
        have hupd : Function.update (maskTuple a p (insert ⟨0, hp⟩ S)) ⟨0, hp⟩
            (neInsertZero (maskTuple a p (insert ⟨0, hp⟩ S) ⟨0, hp⟩)) = maskTuple a p S := by
          funext j
          by_cases hj : j = ⟨0, hp⟩
          · subst hj
            simp only [Function.update_self, maskTuple, Finset.mem_insert_self, ↓reduceIte, h0S,
              neInsertZero_maskFace]
          · simp only [Function.update_of_ne hj, maskTuple, Finset.mem_insert, hj, false_or]
        rw [hupd, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hw)]
        split_ifs with h0w
        · simp
        · rw [Finsupp.single_apply, ite_eq_right_iff]
          intro heq; exfalso; apply hw
          funext j
          by_cases hj : j = ⟨0, hp⟩
          · subst hj
            have h0eq := congrFun heq ⟨0, hp⟩
            rw [Function.update_self] at h0eq
            simp only [maskTuple, Finset.mem_insert_self, ↓reduceIte]
            simp only [maskTuple, h0S, ↓reduceIte] at h0eq
            apply Subtype.ext
            rw [maskFace_val]
            have hval := congrArg Subtype.val h0eq
            rw [neInsertZero_val, neUniv_val] at hval
            rw [← hval, Finset.erase_insert h0w]
          · have hjeq := congrFun heq j
            rw [Function.update_of_ne hj] at hjeq
            simp only [maskTuple, Finset.mem_insert, hj, false_or] at hjeq ⊢
            exact hjeq

private lemma faceMap_maskTuple_of_ne_univ {a p : ℕ} (i : Fin (a + 3))
    (v : CubeChains (a + 1) p) {S : Finset (Fin p)} (hS : S ≠ Finset.univ) :
    (faceMap i v) (maskTuple a p S) = 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin p, j ∉ S := by
    by_contra hall; push Not at hall
    exact hS (Finset.eq_univ_iff_forall.2 hall)
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    rw [faceMap_single, Finsupp.single_apply, ite_eq_right_iff]
    intro heq; exfalso
    have hjeq := congrFun heq j
    simp only [basisCoface_apply, maskTuple, hj, ↓reduceIte] at hjeq
    have hi : i ∈ (neUniv (a + 2)).1 := by rw [neUniv_val]; exact Finset.mem_univ i
    rw [← hjeq, neCoface_val, Finset.mem_map] at hi
    rcases hi with ⟨x, _, hx⟩
    change cofaceMap i x = i at hx
    rw [cofaceMap_apply] at hx
    exact (Fin.succAbove_ne i x) hx

private lemma faceMap_maskTuple_univ {a p : ℕ} (hp : 0 < p) (i : Fin (a + 3))
    (v : CubeChains (a + 1) p) :
    (faceMap i v) (maskTuple a p Finset.univ) =
      if i = 0 then v (fun _ ↦ neUniv (a + 1)) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, maskTuple_univ]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w c =>
      rw [faceMap_single, Finsupp.single_apply, Finsupp.single_apply]
      have hinj : Function.Injective (basisCoface (0 : Fin (a + 3)) (p := p)) := by
        intro w₁ w₂ h
        funext j; apply Subtype.ext
        have hj := congrArg Subtype.val (congrFun h j)
        simp only [basisCoface_apply, neCoface_val] at hj
        ext x
        have hco_inj : Function.Injective (cofaceMap (0 : Fin (a + 3))) := by
          intro x₁ x₂ hx; rw [cofaceMap_apply, cofaceMap_apply] at hx
          exact Fin.succ_injective _ hx
        have hmem := Finset.ext_iff.1 hj (cofaceMap 0 x)
        simp only [Finset.mem_map] at hmem
        constructor
        · intro hx
          obtain ⟨y, hy, hyx⟩ := hmem.1 ⟨x, hx, rfl⟩
          exact (hco_inj hyx) ▸ hy
        · intro hx
          obtain ⟨y, hy, hyx⟩ := hmem.2 ⟨x, hx, rfl⟩
          exact (hco_inj hyx) ▸ hy
      simp only [hinj.eq_iff]
  · simp only [hi, ↓reduceIte]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w c =>
      rw [faceMap_single, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; exfalso
      have hj := congrFun heq ⟨0, hp⟩
      simp only [basisCoface_apply, maskTuple, Finset.mem_univ, ↓reduceIte] at hj
      have hmem : i ∈ (maskFace a).1 := by
        rw [maskFace_val, Finset.mem_erase]; exact ⟨hi, Finset.mem_univ i⟩
      rw [← hj, neCoface_val, Finset.mem_map] at hmem
      rcases hmem with ⟨x, _, hx⟩
      change cofaceMap i x = i at hx
      rw [cofaceMap_apply] at hx
      exact (Fin.succAbove_ne i x) hx

private lemma exists_zero_mem_cubeHomotopy {a p : ℕ} (v : CubeChains a p)
    {w : CubeBasis a p} (hw : w ∈ (cubeHomotopy v).support) :
    ∃ j : Fin p, (0 : Fin (a + 1)) ∈ (w j).1 := by
  rw [cubeHomotopy_apply] at hw
  obtain ⟨k, _, hk⟩ := mem_support_finsupp_sum' hw
  set u := piPrefix k.val v
  rw [show u = ∑ z ∈ u.support, Finsupp.single z (u z) from (Finsupp.sum_single u).symm,
    map_sum] at hk
  obtain ⟨z, _, hz⟩ := mem_support_finsupp_sum' hk
  rw [hCoord_single] at hz
  split_ifs at hz with h0
  · simp at hz
  · have hweq : w = Function.update z k (neInsertZero (z k)) :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
    refine ⟨k, ?_⟩
    rw [hweq, Function.update_self, neInsertZero_val]
    exact Finset.mem_insert_self _ _

private lemma wBoundaryOp_cubeDiag_maskTuple_univ {p : ℕ} (hp : 0 < p) (a r : ℕ) :
    (wBoundaryOp hp r (cubeDiag hp (a + 2) r)) (maskTuple a p Finset.univ) = 0 := by
  have hsupp : ∀ w ∈ (cubeDiag hp (a + 2) r).support,
      ∃ j : Fin p, (0 : Fin (a + 3)) ∈ (w j).1 := by
    cases r with
    | zero =>
      rw [cubeDiag_succ_succ_zero]
      exact fun w hw ↦ exists_zero_mem_cubeHomotopy _ hw
    | succ r' =>
      rw [cubeDiag_succ_succ_succ]
      exact fun w hw ↦ exists_zero_mem_cubeHomotopy _ hw
  have hshift : ∀ (u : CubeChains (a + 2) p),
      (∀ w ∈ u.support, ∃ j : Fin p, (0 : Fin (a + 3)) ∈ (w j).1) →
      ∀ w ∈ (cyclicShift hp u).support, ∃ j : Fin p, (0 : Fin (a + 3)) ∈ (w j).1 := by
    intro u hu w hw
    rw [show u = ∑ z ∈ u.support, Finsupp.single z (u z) from (Finsupp.sum_single u).symm,
      map_sum] at hw
    obtain ⟨z, hz, hzw⟩ := mem_support_finsupp_sum' hw
    rw [cyclicShift_single] at hzw
    have hweq : w = cyclicPerm hp z := Finset.mem_singleton.1 (Finsupp.support_single_subset hzw)
    obtain ⟨j, hj⟩ := hu z hz
    refine ⟨shiftIdxInv hp j, ?_⟩
    rw [hweq, cyclicPerm_apply, shiftIdx_inv hp j]; exact hj
  have hpow : ∀ (t : ℕ) (w : CubeBasis (a + 2) p),
      w ∈ (((cyclicShift hp) ^ t) (cubeDiag hp (a + 2) r)).support →
      ∃ j : Fin p, (0 : Fin (a + 3)) ∈ (w j).1 := by
    intro t
    induction t with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hsupp
    | succ t ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp] at hw
      exact hshift _ ih w hw
  have hwb : ∀ w ∈ (wBoundaryOp hp r (cubeDiag hp (a + 2) r)).support,
      ∃ j : Fin p, (0 : Fin (a + 3)) ∈ (w j).1 := by
    rw [wBoundaryOp_eq]
    split_ifs
    · intro w hw
      rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h | h
      · exact hshift _ hsupp w h
      · exact hsupp w h
    · intro w hw
      rw [cyclicNorm_apply] at hw
      obtain ⟨t, _, ht⟩ := mem_support_finsupp_sum' hw
      exact hpow t w ht
  by_contra hne
  have hmem : maskTuple a p Finset.univ ∈ (wBoundaryOp hp r (cubeDiag hp (a + 2) r)).support :=
    Finsupp.mem_support_iff.2 hne
  obtain ⟨j, hj⟩ := hwb _ hmem
  simp only [maskTuple, Finset.mem_univ, ↓reduceIte] at hj
  exact zero_notMem_maskFace a hj

private lemma cyclicShift_apply_maskTuple {a p : ℕ} (hp : 0 < p) (v : CubeChains (a + 2) p)
    (T : Finset (Fin p)) :
    (cyclicShift hp v) (maskTuple a p T) =
      v (maskTuple a p (T.image (shiftIdx hp))) *
        cyclicSign hp (maskTuple a p (T.image (shiftIdx hp))) := by
  have hpre : cyclicPerm hp (maskTuple a p (T.image (shiftIdx hp))) = maskTuple a p T := by
    rw [cyclicPerm_maskTuple, Finset.image_image]
    congr 1; ext j
    simp only [Finset.mem_image, Function.comp_apply, shiftIdxInv_inv hp, exists_eq_right]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_mul]
  | single w c =>
    rw [cyclicShift_single, Finsupp.single_apply, Finsupp.single_apply]
    have hinj : Function.Injective (cyclicPerm (a := a + 2) hp) := by
      intro w₁ w₂ h; funext j
      have := congrFun h (shiftIdxInv hp j)
      simpa [cyclicPerm_apply, shiftIdx_inv hp j] using this
    by_cases hw : w = maskTuple a p (T.image (shiftIdx hp))
    · subst hw; simp [hpre]
    · have hne : cyclicPerm hp w ≠ maskTuple a p T := fun h ↦ hw (hinj (h.trans hpre.symm))
      simp [hw, hne]

private lemma cyclicShift_pow_apply_maskTuple {a p : ℕ} (hp : 0 < p) (t : ℕ)
    (v : CubeChains (a + 2) p) (T : Finset (Fin p)) :
    (((cyclicShift hp) ^ t) v) (maskTuple a p T) =
      v (maskTuple a p (T.image ((shiftIdx hp)^[t]))) *
        ∏ s ∈ Finset.range t,
          cyclicSign hp (maskTuple a p (T.image ((shiftIdx hp)^[s + 1]))) := by
  induction t generalizing T with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShift_apply_maskTuple hp _ T, ih]
    rw [Finset.prod_range_succ']
    have hcomp : ∀ s : ℕ, (T.image (shiftIdx hp)).image ((shiftIdx hp)^[s]) =
        T.image ((shiftIdx hp)^[s + 1]) := fun s ↦ by
      rw [Finset.image_image]; rfl
    rw [hcomp t]
    have hprod : ∏ s ∈ Finset.range t,
        cyclicSign hp (maskTuple a p ((T.image (shiftIdx hp)).image ((shiftIdx hp)^[s + 1]))) =
        ∏ s ∈ Finset.range t,
          cyclicSign hp (maskTuple a p (T.image ((shiftIdx hp)^[s + 1 + 1]))) :=
      Finset.prod_congr rfl fun s _ ↦ by rw [hcomp]
    rw [hprod, show ((shiftIdx hp)^[1]) = shiftIdx hp from rfl]
    ring

/-- Base mask step (`k = p - 1`, `r = (p - 1) * (a + 1)`):
`cubeDiag hp (a + 2) ((p - 1) * (a + 1))` on `maskTuple a p S` for `|S| = p - 1`. -/
private lemma cubeDiag_maskTuple_base {p : ℕ} (hp : 2 ≤ p) (a : ℕ) (S : Finset (Fin p))
    (hcard : S.card = p - 1) :
    (cubeDiag (by omega : 0 < p) (a + 2) ((p - 1) * (a + 1))) (maskTuple a p S) =
      if (⟨0, by omega⟩ : Fin p) ∈ S then 0
      else zSign ((p - 1) * (a + 1)) *
        (cubeDiag (by omega : 0 < p) (a + 1) ((p - 1) * (a + 1))) (fun _ ↦ neUniv (a + 1)) := by
  have hp0 : 0 < p := by omega
  have hrpos : 1 ≤ (p - 1) * (a + 1) := Nat.mul_pos (by omega) (Nat.succ_pos a)
  set r₀ := (p - 1) * (a + 1) - 1
  have hr : (p - 1) * (a + 1) = r₀ + 1 := by omega
  rw [hr, cubeDiag_succ_succ_succ, cubeHomotopy_maskTuple hp0]
  split_ifs with h0S
  · rfl
  · have huniv : insert (⟨0, hp0⟩ : Fin p) S = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem h0S, hcard, Fintype.card_fin]; omega
    rw [huniv, Finsupp.add_apply, wBoundaryOp_cubeDiag_maskTuple_univ hp0 a r₀, zero_add,
      Finsupp.smul_apply, smul_eq_mul, finsupp_sum_apply']
    have hsum : ∑ i : Fin (a + 3),
        (zSign i.val • faceMap i (cubeDiag hp0 (a + 1) (r₀ + 1))) (maskTuple a p Finset.univ) =
        (cubeDiag hp0 (a + 1) (r₀ + 1)) (fun _ ↦ neUniv (a + 1)) := by
      rw [Finset.sum_eq_single (0 : Fin (a + 3))]
      · rw [Finsupp.smul_apply, Fin.val_zero, zSign_zero, one_smul,
          faceMap_maskTuple_univ hp0 0, ite_eq_left rfl]
      · intro i _ hi
        rw [Finsupp.smul_apply, faceMap_maskTuple_univ hp0 i, ite_eq_right hi, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]

/-- Inductive mask step (`r ≥ 1`, `|S| ≤ p - 2`): `faceMap` vanishes, leaving pure `wBoundaryOp`. -/
private lemma cubeDiag_maskTuple_step {p : ℕ} (hp : 0 < p) (a r : ℕ) {S : Finset (Fin p)}
    (hcard : S.card + 2 ≤ p) :
    (cubeDiag hp (a + 2) (r + 1)) (maskTuple a p S) =
      if (⟨0, hp⟩ : Fin p) ∈ S then 0
      else (wBoundaryOp hp r (cubeDiag hp (a + 2) r)) (maskTuple a p (insert ⟨0, hp⟩ S)) := by
  rw [cubeDiag_succ_succ_succ, cubeHomotopy_maskTuple hp]
  split_ifs with h0S
  · rfl
  · have hne : insert (⟨0, hp⟩ : Fin p) S ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem h0S, Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [Finsupp.add_apply, Finsupp.smul_apply, finsupp_sum_apply']
    have hzero : ∑ i : Fin (a + 3),
        (zSign i.val • faceMap i (cubeDiag hp (a + 1) (r + 1)))
          (maskTuple a p (insert ⟨0, hp⟩ S)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Finsupp.smul_apply, faceMap_maskTuple_of_ne_univ i _ hne, smul_zero]
    rw [hzero, smul_zero, add_zero]

end MaskTuples

/-! ### Section 2: Alternating Masks and Exact `ℤ` Recurrence -/

section AlternatingRecurrence

/-- An alternating mask `S ⊆ Fin p \ {0}` satisfies `(x + #{y ∈ S | y < x} + |S|) % 2 = 1`
for every `x ∈ S`. For even `|S|` the sorted entries alternate `(odd, even, …, odd, even)`;
for odd `|S|` they alternate `(even, odd, …, even)`. -/
private def IsAltMask {p : ℕ} (hp : 0 < p) (S : Finset (Fin p)) : Prop :=
  (⟨0, hp⟩ : Fin p) ∉ S ∧
    ∀ x ∈ S, (x.val + (S.filter (· < x)).card + S.card) % 2 = 1

private instance {p : ℕ} (hp : 0 < p) (S : Finset (Fin p)) : Decidable (IsAltMask hp S) := by
  unfold IsAltMask; infer_instance

private lemma shiftIdx_injective {p : ℕ} (hp : 0 < p) : Function.Injective (shiftIdx hp) := by
  intro a b h
  have := congrArg (shiftIdxInv hp) h
  rwa [shiftIdxInv_inv, shiftIdxInv_inv] at this

private lemma shiftIdx_val_eq {p : ℕ} (hp : 0 < p) (x : Fin p) :
    (shiftIdx hp x).val = (x.val + (p - 1)) % p := by
  by_cases hx : x.val = 0
  · have hx0 : x = ⟨0, hp⟩ := Fin.ext hx
    subst hx0; rw [shiftIdx_zero hp]
    dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hxp : 0 < x.val := Nat.pos_of_ne_zero hx
    rw [shiftIdx_pos hp hxp]; dsimp
    have hxlt := x.isLt
    rw [show x.val + (p - 1) = (x.val - 1) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma shiftIdx_iterate_val {p : ℕ} (hp : 0 < p) (t : ℕ) (x : Fin p) :
    (((shiftIdx hp)^[t]) x).val = (x.val + t * (p - 1)) % p := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', shiftIdx_val_eq hp, ih, Nat.mod_add_mod,
      show x.val + t * (p - 1) + (p - 1) = x.val + (t + 1) * (p - 1) by ring]

private lemma shiftIdx_iterate_val_sub {p : ℕ} (hp : 0 < p) {t : ℕ} (ht : t < p) (x : Fin p) :
    (((shiftIdx hp)^[t]) x).val = (x.val + p - t) % p := by
  rw [shiftIdx_iterate_val hp t x]
  have hp1 : 1 ≤ p := hp
  have h1 : x.val + t * (p - 1) + t = x.val + t * p := by
    calc x.val + t * (p - 1) + t = x.val + (t * (p - 1) + t * 1) := by ring
      _ = x.val + t * (p - 1 + 1) := by rw [← mul_add]
      _ = x.val + t * p := by rw [Nat.sub_add_cancel hp1]
  have h2 : x.val + t * (p - 1) + p = (x.val + p - t) + t * p := by omega
  have hmod := congrArg (· % p) h2
  rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at hmod
  exact hmod

private lemma isAltMask_univ_erase_zero {p : ℕ} (hp : 0 < p) (hodd : Odd p) :
    IsAltMask hp (Finset.univ.erase ⟨0, hp⟩) := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  have hx0 : x ≠ ⟨0, hp⟩ := (Finset.mem_erase.1 hx).1
  have hxp : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
  have hfilt : (Finset.univ.erase (⟨0, hp⟩ : Fin p)).filter (· < x) =
      (Finset.Ico 1 x.val).attach.image fun y ↦
        ⟨y.1, by have := (Finset.mem_Ico.1 y.2).2; omega⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    constructor
    · rintro ⟨hz0, hzx⟩
      have hzpos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz0 (Fin.ext h)
      exact ⟨z.val, ⟨hzpos, Fin.lt_def.1 hzx⟩, Fin.ext rfl⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Fin.lt_def.2 hy2⟩
  have hcard_f : ((Finset.univ.erase (⟨0, hp⟩ : Fin p)).filter (· < x)).card = x.val - 1 := by
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  have hcard_u : (Finset.univ.erase (⟨0, hp⟩ : Fin p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard_f, hcard_u]
  rcases hodd with ⟨m, rfl⟩
  omega

/-- Bijective step from even `|S| = 2j` to odd `|T| = 2j - 1` via `shiftIdx`. -/
private lemma isAltMask_even_shift_iff {p : ℕ} (hp : 0 < p) (hodd : Odd p) {T : Finset (Fin p)}
    (h0T : (⟨0, hp⟩ : Fin p) ∉ T) (hoddT : Odd T.card) :
    IsAltMask hp ((insert ⟨0, hp⟩ T).image (shiftIdx hp)) ↔ IsAltMask hp T := by
  set U := insert (⟨0, hp⟩ : Fin p) T
  set S := U.image (shiftIdx hp)
  have hS_card : S.card = T.card + 1 := by
    rw [Finset.card_image_of_injective _ (shiftIdx_injective hp),
      Finset.card_insert_of_notMem h0T]
  have hp2 : 2 ≤ p := by
    by_contra hlt; have hp1 : p = 1 := by omega
    subst hp1
    have h0 : T.card = 0 := by
      by_contra hne0
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
      exact h0T (by convert hx)
    rcases hoddT with ⟨k, hk⟩; omega
  have hsh0 : shiftIdxInv hp ⟨0, hp⟩ = ⟨1, by omega⟩ :=
    shiftIdxInv_lt hp (by dsimp; omega)
  have h0S : (⟨0, hp⟩ : Fin p) ∉ S ↔ (⟨1, by omega⟩ : Fin p) ∉ T := by
    have hmem : (⟨0, hp⟩ : Fin p) ∈ S ↔ (⟨1, by omega⟩ : Fin p) ∈ U := by
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hy0⟩
        have hyeq : y = shiftIdxInv hp ⟨0, hp⟩ := by rw [← hy0, shiftIdxInv_inv]
        rwa [hyeq, hsh0] at hy
      · intro h
        exact ⟨shiftIdxInv hp ⟨0, hp⟩, hsh0.symm ▸ h, shiftIdx_inv hp _⟩
    rw [not_iff_not, hmem]
    simp only [U, Finset.mem_insert, Fin.ext_iff]
    exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
  have hS_elem : ∀ y ∈ T, shiftIdx hp y ∈ S ∧ (shiftIdx hp y).val = y.val - 1 ∧
      (S.filter (· < shiftIdx hp y)).card = (T.filter (· < y)).card := by
    intro y hy
    have hy0 : y ≠ ⟨0, hp⟩ := fun h ↦ h0T (h ▸ hy)
    have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
    have hsh : (shiftIdx hp y).val = y.val - 1 := by rw [shiftIdx_pos hp hypos]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hy), hsh, ?_⟩
    have hfilt : S.filter (· < shiftIdx hp y) = (T.filter (· < y)).image (shiftIdx hp) := by
      ext z
      simp only [Finset.mem_filter, S, Finset.mem_image, U, Finset.mem_insert]
      constructor
      · rintro ⟨⟨u, rfl | huT, rfl⟩, hlt⟩
        · exfalso
          rw [shiftIdx_zero hp, Fin.lt_def, hsh] at hlt
          dsimp at hlt; have := y.isLt; omega
        · have hu0 : u ≠ ⟨0, hp⟩ := fun h ↦ h0T (h ▸ huT)
          have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
          rw [Fin.lt_def, shiftIdx_pos hp hupos, hsh] at hlt
          exact ⟨u, ⟨huT, Fin.lt_def.2 (by dsimp at hlt; omega)⟩, rfl⟩
      · rintro ⟨u, ⟨huT, hlt⟩, rfl⟩
        have hu0 : u ≠ ⟨0, hp⟩ := fun h ↦ h0T (h ▸ huT)
        have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
        refine ⟨⟨u, Or.inr huT, rfl⟩, ?_⟩
        rw [Fin.lt_def, shiftIdx_pos hp hupos, hsh]
        have := Fin.lt_def.1 hlt; dsimp; omega
    rw [hfilt, Finset.card_image_of_injective _ (shiftIdx_injective hp)]
  constructor
  · rintro ⟨_, hS⟩
    refine ⟨h0T, fun y hy ↦ ?_⟩
    obtain ⟨hm, hval, hfilt⟩ := hS_elem y hy
    have hpy := hS (shiftIdx hp y) hm
    rw [hval, hfilt, hS_card] at hpy
    have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ h0T ((Fin.ext h : y = ⟨0, hp⟩) ▸ hy)
    omega
  · rintro ⟨_, hT⟩
    have h1nT : (⟨1, by omega⟩ : Fin p) ∉ T := by
      intro h1
      have hp1 := hT ⟨1, by omega⟩ h1
      have hfilt0 : (T.filter (· < ⟨1, by omega⟩)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz; rw [Fin.lt_def]
        have hz0 : z ≠ ⟨0, hp⟩ := fun h ↦ h0T (h ▸ hz)
        have hzpos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz0 (Fin.ext h)
        dsimp; omega
      rw [hfilt0] at hp1
      rcases hoddT with ⟨k, hk⟩; dsimp at hp1; omega
    refine ⟨h0S.2 h1nT, fun z hz ↦ ?_⟩
    rcases Finset.mem_image.1 hz with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.1 hu with rfl | huT
    · rw [shiftIdx_zero hp, hS_card]
      set last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      have hlv : last.val = p - 1 := rfl
      have hfilt_last : (S.filter (· < last)).card = T.card := by
        have hset : S.filter (· < last) = S.erase last := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def]
          have hwlt := w.isLt
          constructor
          · rintro ⟨hwS, hlt⟩; exact ⟨fun h ↦ by rw [h] at hlt; omega, hwS⟩
          · rintro ⟨hne, hwS⟩
            have hne' : w.val ≠ last.val := fun h ↦ hne (Fin.ext h)
            exact ⟨hwS, by omega⟩
        have hmem : last ∈ S := by
          change (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p) ∈ S
          rw [← shiftIdx_zero hp]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
        rw [hset, Finset.card_erase_of_mem hmem, hS_card]; omega
      change (last.val + (S.filter (· < last)).card + (T.card + 1)) % 2 = 1
      rw [hfilt_last, hlv]
      rcases hodd with ⟨m, hm⟩; rcases hoddT with ⟨k, hk⟩; omega
    · obtain ⟨_, hval, hfilt⟩ := hS_elem u huT
      have hpu := hT u huT
      have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ h0T ((Fin.ext h : u = ⟨0, hp⟩) ▸ huT)
      rw [hval, hfilt, hS_card]; omega

/-- Characterization of when a `t`-fold left shift of `insert 0 T` (even `|T|`) is alternating. -/
private lemma isAltMask_odd_shift_iff {p : ℕ} (hp : 0 < p) (hodd : Odd p) {T : Finset (Fin p)}
    (h0T : (⟨0, hp⟩ : Fin p) ∉ T) (hevT : Even T.card) {t : ℕ} (ht : t < p) :
    IsAltMask hp ((insert ⟨0, hp⟩ T).image ((shiftIdx hp)^[t])) ↔
      IsAltMask hp T ∧ (⟨t, ht⟩ : Fin p) ∉ insert ⟨0, hp⟩ T ∧
        (t + ((insert ⟨0, hp⟩ T).filter (· < ⟨t, ht⟩)).card) % 2 = 0 := by
  set U := insert (⟨0, hp⟩ : Fin p) T
  set f := (shiftIdx hp)^[t]
  set S := U.image f
  set tFin : Fin p := ⟨t, ht⟩
  have hfinj : Function.Injective f := (shiftIdx_injective hp).iterate t
  have hU_card : U.card = T.card + 1 := Finset.card_insert_of_notMem h0T
  have hS_card : S.card = T.card + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, hU_card]
  have h0S : (⟨0, hp⟩ : Fin p) ∉ S ↔ tFin ∉ U := by
    rw [not_iff_not]; simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, hfu⟩
      have hfv := congrArg Fin.val hfu
      rw [shiftIdx_iterate_val_sub hp ht u] at hfv
      have hueq : u = tFin := Fin.ext (by
        have hu' := u.isLt
        by_cases htu : t ≤ u.val
        · have hmod : (u.val + p - t) % p = u.val - t := by
            rw [show u.val + p - t = (u.val - t) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          dsimp [tFin] at hfv ⊢; omega
        · have hmod : (u.val + p - t) % p = u.val + p - t := Nat.mod_eq_of_lt (by omega)
          dsimp at hfv; omega)
      rwa [← hueq]
    · intro htU
      refine ⟨tFin, htU, Fin.ext ?_⟩
      rw [shiftIdx_iterate_val_sub hp ht tFin]
      simp [tFin]
  have hpar_u : ∀ u ∈ U,
      ((f u).val + (S.filter (· < f u)).card + S.card) % 2 =
        (u.val + (U.filter (· < u)).card + t + (U.filter (· < tFin)).card + 1) % 2 := by
    intro u hu
    have hfv := shiftIdx_iterate_val_sub hp ht u
    have hfilt_eq : S.filter (· < f u) = (U.filter (fun v ↦ f v < f u)).image f := by
      ext z; simp only [Finset.mem_filter, S, Finset.mem_image]
      exact ⟨fun ⟨⟨v, hv, hfvz⟩, hlt⟩ ↦ ⟨v, ⟨hv, hfvz.symm ▸ hlt⟩, hfvz⟩,
        fun ⟨v, ⟨hv, hlt⟩, hfvz⟩ ↦ ⟨⟨v, hv, hfvz⟩, hfvz ▸ hlt⟩⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ hfinj]
    by_cases htu : t ≤ u.val
    · have hfu_val : (f u).val = u.val - t := by
        rw [hfv, show u.val + p - t = (u.val - t) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hset : U.filter (fun v ↦ f v < f u) = U.filter (· < u) \ U.filter (· < tFin) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, Fin.lt_def, hfu_val]
        constructor
        · rintro ⟨hv, hlt⟩
          have hfv' := shiftIdx_iterate_val_sub hp ht v
          have hvlt := v.isLt
          by_cases htv : t ≤ v.val
          · have hfv_v : (f v).val = v.val - t := by
              rw [hfv', show v.val + p - t = (v.val - t) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hfv_v] at hlt
            exact ⟨⟨hv, by omega⟩, fun _ ↦ by dsimp [tFin]; omega⟩
          · have hfv_v : (f v).val = v.val + p - t := by
              rw [hfv', Nat.mod_eq_of_lt (by omega)]
            rw [hfv_v] at hlt; omega
        · rintro ⟨⟨hv, hvu⟩, hnt⟩
          have htv : t ≤ v.val := by have := hnt hv; dsimp [tFin] at this; omega
          have hfv_v : (f v).val = v.val - t := by
            rw [shiftIdx_iterate_val_sub hp ht v, show v.val + p - t = (v.val - t) + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact ⟨hv, by omega⟩
      have hsub : U.filter (· < tFin) ⊆ U.filter (· < u) := by
        intro v hv; rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, lt_of_lt_of_le hv.2 (Fin.le_def.2 htu)⟩
      rw [hset, Finset.card_sdiff_of_subset hsub, hfu_val, hS_card]
      have hle_c : (U.filter (· < tFin)).card ≤ (U.filter (· < u)).card :=
        Finset.card_le_card hsub
      rcases hevT with ⟨k, hk⟩; omega
    · have hfu_val : (f u).val = u.val + p - t := by
        rw [hfv, Nat.mod_eq_of_lt (by omega)]
      have hset : U.filter (fun v ↦ f v < f u) =
          U.filter (· < u) ∪ (U \ U.filter (· < tFin)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Fin.lt_def, hfu_val]
        have hfv' := shiftIdx_iterate_val_sub hp ht v
        have hvlt := v.isLt
        by_cases htv : t ≤ v.val
        · have hfv_v : (f v).val = v.val - t := by
            rw [hfv', show v.val + p - t = (v.val - t) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hfv_v]; dsimp [tFin]
          exact ⟨fun ⟨hv, _⟩ ↦ Or.inr ⟨hv, fun h ↦ by omega⟩,
            fun h ↦ h.elim (fun ⟨hv, hlt⟩ ↦ by omega) (fun ⟨hv, _⟩ ↦ ⟨hv, by omega⟩)⟩
        · have hfv_v : (f v).val = v.val + p - t := by
            rw [hfv', Nat.mod_eq_of_lt (by omega)]
          rw [hfv_v]; dsimp [tFin]
          exact ⟨fun ⟨hv, hlt⟩ ↦ Or.inl ⟨hv, by omega⟩,
            fun h ↦ h.elim (fun ⟨hv, hlt⟩ ↦ ⟨hv, by omega⟩)
              (fun ⟨hv, hnt⟩ ↦ absurd ⟨hv, by omega⟩ hnt)⟩
      have hdisj : Disjoint (U.filter (· < u)) (U \ U.filter (· < tFin)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1
        rw [Finset.mem_sdiff, Finset.mem_filter] at hv2
        exact hv2.2 ⟨hv1.1, lt_trans hv1.2 (Fin.lt_def.2 (by dsimp [tFin]; omega))⟩
      rw [hset, Finset.card_union_of_disjoint hdisj,
        Finset.card_sdiff_of_subset (Finset.filter_subset _ U), hfu_val, hS_card, hU_card]
      have hle_c : (U.filter (· < tFin)).card ≤ T.card + 1 := by
        rw [← hU_card]; exact Finset.card_le_card (Finset.filter_subset _ U)
      rcases hodd with ⟨m, hm⟩; rcases hevT with ⟨k, hk⟩; omega
  have hU_vs_T : ∀ u ∈ T, (U.filter (· < u)).card = (T.filter (· < u)).card + 1 := by
    intro u hu
    have hu0 : (⟨0, hp⟩ : Fin p) < u :=
      Fin.lt_def.2 (Nat.pos_of_ne_zero fun h ↦ h0T ((Fin.ext h : u = ⟨0, hp⟩) ▸ hu))
    have hfilt : U.filter (· < u) = insert ⟨0, hp⟩ (T.filter (· < u)) := by
      ext v; simp only [U, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hv, hvu⟩ ↦ hv.elim (fun h ↦ Or.inl h) (fun hvT ↦ Or.inr ⟨hvT, hvu⟩),
        fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hu0⟩) (fun ⟨hvT, hvu⟩ ↦ ⟨Or.inr hvT, hvu⟩)⟩
    rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ h0T (Finset.mem_filter.1 h).1)]
  constructor
  · rintro ⟨h0n, hS⟩
    have htU : tFin ∉ U := h0S.1 h0n
    have h0_mem : f ⟨0, hp⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_insert_self _ _)
    have hp0 := hS (f ⟨0, hp⟩) h0_mem
    rw [hpar_u ⟨0, hp⟩ (Finset.mem_insert_self _ _)] at hp0
    have hfilt0 : (U.filter (· < ⟨0, hp⟩)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _; simp [Fin.lt_def]
    rw [hfilt0] at hp0
    have htev : (t + (U.filter (· < tFin)).card) % 2 = 0 := by dsimp at hp0; omega
    refine ⟨⟨h0T, fun u hu ↦ ?_⟩, htU, htev⟩
    have hpu := hS (f u) (Finset.mem_image_of_mem f (Finset.mem_insert_of_mem hu))
    rw [hpar_u u (Finset.mem_insert_of_mem hu), hU_vs_T u hu] at hpu
    rcases hevT with ⟨k, hk⟩; omega
  · rintro ⟨⟨_, hT⟩, htU, htev⟩
    refine ⟨h0S.2 htU, fun z hz ↦ ?_⟩
    rcases Finset.mem_image.1 hz with ⟨u, hu, rfl⟩
    rw [hpar_u u hu]
    rcases Finset.mem_insert.1 hu with rfl | huT
    · have hfilt0 : (U.filter (· < ⟨0, hp⟩)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _; simp [Fin.lt_def]
      rw [hfilt0]; dsimp; omega
    · have hpu := hT u huT
      rw [hU_vs_T u huT]
      rcases hevT with ⟨k, hk⟩; omega

/-- The sign product of `t` cyclic shifts on `insert 0 T` equals `1` whenever
`(t + #{u ∈ insert 0 T | u < t}) % 2 = 0`. -/
private lemma odd_shift_sign_prod_eq_one {a p : ℕ} (hp : 0 < p) (hodd : Odd p)
    {T : Finset (Fin p)} (h0T : (⟨0, hp⟩ : Fin p) ∉ T) (hevT : Even T.card)
    {t : ℕ} (ht : t < p)
    (htev : (t + ((insert ⟨0, hp⟩ T).filter (· < ⟨t, ht⟩)).card) % 2 = 0) :
    ∏ s ∈ Finset.range t,
      cyclicSign hp (maskTuple a p ((insert ⟨0, hp⟩ T).image ((shiftIdx hp)^[s + 1]))) = 1 := by
  set U := insert (⟨0, hp⟩ : Fin p) T
  have hU_card : U.card = T.card + 1 := Finset.card_insert_of_notMem h0T
  have hterm : ∀ s ∈ Finset.range t,
      cyclicSign hp (maskTuple a p (U.image ((shiftIdx hp)^[s + 1]))) =
        if ∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U then 1 else zSign a := by
    intro s hs
    have hslt : s < t := Finset.mem_range.1 hs
    have hsp : s < p := lt_trans hslt ht
    have hs1 : s + 1 < p := by omega
    rw [cyclicSign_maskTuple_mod hp,
      Finset.card_image_of_injective _ ((shiftIdx_injective hp).iterate _),
      hU_card, neDeg_maskTuple]
    have hlast : (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p) ∈ U.image ((shiftIdx hp)^[s + 1]) ↔
        (⟨s, hsp⟩ : Fin p) ∈ U := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩
        have hv := congrArg Fin.val heq
        rw [shiftIdx_iterate_val_sub hp hs1 u] at hv
        have hueq : u = ⟨s, hsp⟩ := Fin.ext (by
          have hu' := u.isLt
          have hv' : (u.val + p - (s + 1)) % p = p - 1 := hv
          change u.val = s
          by_cases hsu : s + 1 ≤ u.val
          · have hmod : (u.val + p - (s + 1)) % p = u.val - (s + 1) := by
              rw [show u.val + p - (s + 1) = (u.val - (s + 1)) + p by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hv'; omega
          · have hmod : (u.val + p - (s + 1)) % p = u.val + p - (s + 1) :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hv'; omega)
        rwa [← hueq]
      · intro hsU
        refine ⟨⟨s, hsp⟩, hsU, Fin.ext ?_⟩
        rw [shiftIdx_iterate_val_sub hp hs1]
        dsimp
        rw [show s + p - (s + 1) = p - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hTc : T.card + 1 ≤ p * (a + 2) := by
      have : U.card ≤ p := by simpa using Finset.card_le_univ U
      have : p ≤ p * (a + 2) := Nat.le_mul_of_pos_right p (by omega)
      omega
    rcases hodd with ⟨m, hm⟩; rcases hevT with ⟨k, hk⟩
    have hTmod : (p * (a + 2) - (T.card + 1) + 1) % 2 = a % 2 := by
      have hm1 : p * (a + 2) = (2 * m + 1) * (a + 2) := congrArg (· * (a + 2)) hm
      have h1 : p * (a + 2) - (T.card + 1) + 1 + (2 * k + 1) = (2 * m + 1) * (a + 2) + 1 := by
        omega
      have h2 : ((2 * m + 1) * (a + 2) + 1) % 2 = (a + 1) % 2 := by
        rw [show (2 * m + 1) * (a + 2) + 1 = 2 * (m * (a + 2) + 1) + (a + 1) by ring,
          Nat.mul_add_mod]
      omega
    have hex : (∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U) ↔ (⟨s, hsp⟩ : Fin p) ∈ U :=
      ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsp, h⟩⟩
    by_cases hmem : (⟨s, hsp⟩ : Fin p) ∈ U
    · rw [ite_eq_left (hlast.2 hmem), ite_eq_left (hex.2 hmem), ← zSign_zero]
      apply zSign_mod_two'
      have hev : ((a + 1) * (p * (a + 2) - (T.card + 1) + 1)) % 2 = 0 := by
        rw [Nat.mul_mod, hTmod, ← Nat.mul_mod]
        rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (r + r + 1) * (r + r) = 2 * ((2 * r + 1) * r) by ring]; simp
        · rw [show (2 * r + 1 + 1) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) by ring]; simp
      simpa using hev
    · rw [ite_eq_right (mt hlast.1 hmem), ite_eq_right (mt hex.1 hmem)]
      apply zSign_mod_two'
      rw [Nat.mul_mod, hTmod]
      rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : (r + r + 2) % 2 = 0 := by omega
        have h2 : (r + r) % 2 = 0 := by omega
        rw [h1, h2]
      · have h1 : (2 * r + 1 + 2) % 2 = 1 := by omega
        have h2 : (2 * r + 1) % 2 = 1 := by omega
        rw [h1, h2]
  rw [Finset.prod_congr rfl hterm]
  have hprod_ite : ∀ (S' : Finset ℕ) (P : ℕ → Prop) [DecidablePred P],
      ∏ s ∈ S', (if P s then (1 : ℤ) else zSign a) =
        zSign ((S'.filter (fun s ↦ ¬ P s)).card * a) := by
    intro S' P _
    induction S' using Finset.induction_on with
    | empty => simp [zSign_zero]
    | insert s S' hs ih =>
      rw [Finset.prod_insert hs, ih, Finset.filter_insert]
      by_cases hPs : P s
      · simp [hPs]
      · rw [ite_eq_right hPs, ite_eq_left hPs, Finset.card_insert_of_notMem (by simp [hs]),
          Nat.succ_mul, add_comm, zSign_add]
  have hcount : ((Finset.range t).filter (fun s ↦ ¬ ∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U)).card +
      (U.filter (· < ⟨t, ht⟩)).card = t := by
    have hmap : (U.filter (· < ⟨t, ht⟩)).card =
        ((Finset.range t).filter (fun s ↦ ∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U)).card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_range.2 (Fin.lt_def.1 hu.2), u.isLt, hu.1⟩
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rcases hs.2 with ⟨hsp, hsU⟩
        exact ⟨⟨s, hsp⟩, Finset.mem_filter.2 ⟨hsU, Fin.lt_def.2 hs.1⟩, rfl⟩
    rw [hmap, add_comm, Finset.card_filter_add_card_filter_not
      (p := fun s ↦ ∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U), Finset.card_range]
  rw [hprod_ite, ← zSign_zero]
  apply zSign_mod_two'
  have hevc : ((Finset.range t).filter
      (fun s ↦ ¬ ∃ h : s < p, (⟨s, h⟩ : Fin p) ∈ U)).card % 2 = 0 := by omega
  rw [Nat.mul_mod, hevc]; simp

/-- Counting valid norm shifts via `f(n) = n + #{u ∈ U | u < n}`:
there are exactly `m - j` elements `t ∈ Fin p \ U` with `f(t)` even. -/
private lemma card_valid_norm_shifts {m j : ℕ} (hjm : j ≤ m) {U : Finset (Fin (2 * m + 1))}
    (hcard : U.card = 2 * j + 1)
    (heven : ∀ u ∈ U, (u.val + (U.filter (· < u)).card) % 2 = 0) :
    (Finset.univ.filter (fun x : Fin (2 * m + 1) ↦
      x ∉ U ∧ (x.val + (U.filter (· < x)).card) % 2 = 0)).card = m - j := by
  let f : ℕ → ℕ := fun n ↦ n + (U.filter (fun u : Fin (2 * m + 1) ↦ u.val < n)).card
  have hf_fin : ∀ x : Fin (2 * m + 1), f x.val = x.val + (U.filter (· < x)).card := fun x ↦ by
    dsimp [f]; rfl
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_p : f (2 * m + 1) = 2 * (m + j + 1) := by
    have hall : U.filter (fun u : Fin (2 * m + 1) ↦ u.val < 2 * m + 1) = U :=
      Finset.filter_true_of_mem fun u _ ↦ u.isLt
    dsimp [f]; rw [hall, hcard]; omega
  have hf_step : ∀ (n : ℕ) (hn : n < 2 * m + 1),
      f (n + 1) = f n + (if (⟨n, hn⟩ : Fin (2 * m + 1)) ∈ U then 2 else 1) := by
    intro n hn
    have hfilt : U.filter (fun u : Fin (2 * m + 1) ↦ u.val < n + 1) =
        if (⟨n, hn⟩ : Fin (2 * m + 1)) ∈ U then
          insert ⟨n, hn⟩ (U.filter (fun u : Fin (2 * m + 1) ↦ u.val < n))
        else U.filter (fun u : Fin (2 * m + 1) ↦ u.val < n) := by
      split_ifs with hmem
      · ext u; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hu, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
          · exact Or.inr ⟨hu, h⟩
          · exact Or.inl h
        · rintro (rfl | ⟨hu, hlt⟩)
          · exact ⟨hmem, Nat.lt_succ_self _⟩
          · exact ⟨hu, Nat.lt_succ_of_lt hlt⟩
      · ext u; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hu, hlt⟩
          refine ⟨hu, ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
          · exact h
          · exfalso; exact hmem (by convert hu; exact h.symm)
        · rintro ⟨hu, hlt⟩; exact ⟨hu, Nat.lt_succ_of_lt hlt⟩
    dsimp [f]; rw [hfilt]
    split_ifs with hmem
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega
  have hf_strict : ∀ n₁ n₂ : ℕ, n₁ < n₂ → n₂ ≤ 2 * m + 1 → f n₁ < f n₂ := by
    intro n₁ n₂ hlt hle
    induction n₂ with
    | zero => omega
    | succ k ih =>
      have hk := hf_step k (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
      · have := ih h (by omega); split_ifs at hk <;> omega
      · split_ifs at hk <;> omega
  have hhit : ∀ c : ℕ, c < m + j + 1 → ∃ x : Fin (2 * m + 1), f x.val = 2 * c := by
    intro c hc
    let n := Nat.findGreatest (fun k ↦ f k ≤ 2 * c) (2 * m + 1)
    have hn_le : n ≤ 2 * m + 1 := Nat.findGreatest_le (2 * m + 1)
    have hfn_le : f n ≤ 2 * c :=
      Nat.findGreatest_spec (P := fun k ↦ f k ≤ 2 * c) (Nat.zero_le (2 * m + 1))
        (by rw [hf_zero]; omega)
    have hn_lt : n < 2 * m + 1 := by
      rcases lt_or_eq_of_le hn_le with h | heq
      · exact h
      · rw [heq, hf_p] at hfn_le; omega
    have hnext : 2 * c < f (n + 1) := by
      by_contra hle; push Not at hle
      have hge : n + 1 ≤ n :=
        Nat.le_findGreatest (P := fun k ↦ f k ≤ 2 * c) (by omega) hle
      omega
    have hstep := hf_step n hn_lt
    refine ⟨⟨n, hn_lt⟩, ?_⟩
    change f n = 2 * c
    by_cases hmem : (⟨n, hn_lt⟩ : Fin (2 * m + 1)) ∈ U
    · rw [ite_eq_left hmem] at hstep
      have hev := heven ⟨n, hn_lt⟩ hmem
      rw [← hf_fin] at hev; dsimp only at hev
      omega
    · rw [ite_eq_right hmem] at hstep; omega
  have hcard_even :
      (Finset.univ.filter (fun x : Fin (2 * m + 1) ↦ f x.val % 2 = 0)).card = m + j + 1 := by
    have hbij : (Finset.univ.filter (fun x : Fin (2 * m + 1) ↦ f x.val % 2 = 0)).card =
        (Finset.univ : Finset (Fin (m + j + 1))).card := by
      refine Finset.card_bij
        (fun (x : Fin (2 * m + 1)) _ ↦ (⟨f x.val / 2, by
          have hlt : f x.val < f (2 * m + 1) := hf_strict x.val (2 * m + 1) x.isLt le_rfl
          rw [hf_p] at hlt; omega⟩ : Fin (m + j + 1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have hv := congrArg Fin.val heq; dsimp at hv
        have he1 := (Finset.mem_filter.1 hx₁).2
        have he2 := (Finset.mem_filter.1 hx₂).2
        have hfeq : f x₁.val = f x₂.val := by omega
        rcases lt_trichotomy x₁.val x₂.val with h | h | h
        · exfalso; exact (ne_of_lt (hf_strict _ _ h x₂.isLt.le)) hfeq
        · exact Fin.ext h
        · exfalso; exact (ne_of_gt (hf_strict _ _ h x₁.isLt.le)) hfeq
      · intro c _
        obtain ⟨x, hx⟩ := hhit c.val c.isLt
        refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, Fin.ext (by dsimp; omega)⟩
    simpa using hbij
  have hsub : U ⊆ Finset.univ.filter (fun x : Fin (2 * m + 1) ↦ f x.val % 2 = 0) := by
    intro u hu; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hf_fin]; exact heven u hu⟩
  have hsdiff :
      Finset.univ.filter (fun x : Fin (2 * m + 1) ↦
        x ∉ U ∧ (x.val + (U.filter (· < x)).card) % 2 = 0) =
      Finset.univ.filter (fun x : Fin (2 * m + 1) ↦ f x.val % 2 = 0) \ U := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hf_fin]
    tauto
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, hcard_even, hcard]; omega

/-- Exact recurrence for `p = 2`: `M(a + 2) = zSign (a + 1) * M(a + 1)`
(`\label{thm:sct-wtc-recurrence}`). -/
theorem cubeDiag_top_step_two (a : ℕ) :
    (cubeDiag Nat.prime_two.pos (a + 2) ((2 - 1) * (a + 2))) (fun _ ↦ neUniv (a + 2)) =
      zSign (a + 1) *
        (cubeDiag Nat.prime_two.pos (a + 1) ((2 - 1) * (a + 1))) (fun _ ↦ neUniv (a + 1)) := by
  have hp2 : (2 : ℕ) ≤ 2 := le_rfl
  rw [← maskTuple_empty a 2]
  have hr : (2 - 1) * (a + 2) = (2 - 1) * (a + 1) + 1 := by omega
  rw [hr, cubeDiag_maskTuple_step Nat.prime_two.pos a ((2 - 1) * (a + 1)) (by simp)]
  have hins : insert (⟨0, Nat.prime_two.pos⟩ : Fin 2) (∅ : Finset (Fin 2)) =
      {⟨0, Nat.prime_two.pos⟩} := rfl
  simp only [Finset.notMem_empty, ↓reduceIte, hins]
  rw [wBoundaryOp_eq]
  have h01 : ({⟨0, Nat.prime_two.pos⟩} : Finset (Fin 2)).image (shiftIdx Nat.prime_two.pos) =
      {⟨1, by omega⟩} := by
    ext x; simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    rw [shiftIdx_zero Nat.prime_two.pos]; exact eq_comm
  have hsign1 : cyclicSign Nat.prime_two.pos (maskTuple a 2 {⟨1, by omega⟩}) = 1 := by
    rw [cyclicSign_maskTuple_mod Nat.prime_two.pos, neDeg_maskTuple]
    simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton]
    rw [← zSign_zero]; apply zSign_mod_two'
    have h2 : 2 * (a + 2) - 1 + 1 = 2 * (a + 2) := by omega
    rw [h2]; simp [Nat.mul_mod]
  have hbase0 : (cubeDiag Nat.prime_two.pos (a + 2) ((2 - 1) * (a + 1)))
      (maskTuple a 2 {⟨0, Nat.prime_two.pos⟩}) = 0 := by
    rw [cubeDiag_maskTuple_base hp2 a _ (by simp), ite_eq_left (Finset.mem_singleton_self _)]
  have hbase1 : (cubeDiag Nat.prime_two.pos (a + 2) ((2 - 1) * (a + 1)))
      (maskTuple a 2 {⟨1, by omega⟩}) =
      zSign (a + 1) * (cubeDiag Nat.prime_two.pos (a + 1) ((2 - 1) * (a + 1)))
        (fun _ ↦ neUniv (a + 1)) := by
    rw [cubeDiag_maskTuple_base hp2 a _ (by simp),
      ite_eq_right (by simp), show (2 - 1) * (a + 1) = a + 1 by omega]
  split_ifs
  · rw [Finsupp.sub_apply, cyclicShift_apply_maskTuple, h01, hsign1, hbase0, hbase1]
    ring
  · rw [cyclicNorm_apply, finsupp_sum_apply', Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, one_apply_eq_self, cyclicShift_apply_maskTuple, h01, hsign1,
      hbase0, hbase1]
    ring

/-- Exact recurrence for every odd `p = 2m + 1`:
`M(a + 2) = zSign (m * (a + 1)) * (m.factorial : ℤ) * M(a + 1)`
(`\label{thm:sct-wtc-recurrence}`). -/
theorem cubeDiag_top_step_odd (m a : ℕ) :
    (cubeDiag (by omega : 0 < 2 * m + 1) (a + 2) ((2 * m + 1 - 1) * (a + 2)))
        (fun _ ↦ neUniv (a + 2)) =
      zSign (m * (a + 1)) * (m.factorial : ℤ) *
        (cubeDiag (by omega : 0 < 2 * m + 1) (a + 1) ((2 * m + 1 - 1) * (a + 1)))
          (fun _ ↦ neUniv (a + 1)) := by
  set p := 2 * m + 1
  have hp0 : 0 < p := by omega
  have hodd : Odd p := ⟨m, rfl⟩
  set M := (cubeDiag hp0 (a + 1) (2 * m * (a + 1))) (fun _ ↦ neUniv (a + 1))
  have hrec : ∀ t : ℕ, t ≤ 2 * m → ∀ S : Finset (Fin p), S.card = 2 * m - t →
      (cubeDiag hp0 (a + 2) (2 * m * (a + 1) + t)) (maskTuple a p S) =
        if IsAltMask hp0 S then
          zSign (((t + 1) / 2) * (a + 1)) * ((t / 2).factorial : ℤ) * M
        else 0 := by
    intro t
    induction t with
    | zero =>
      intro _ S hcard
      by_cases hm : m = 0
      · subst hm
        have hS : S = ∅ := Finset.card_eq_zero.1 hcard
        subst hS
        have hne0 : (⟨0, hp0⟩ : Fin 1) ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty _
        have halt : IsAltMask hp0 (∅ : Finset (Fin 1)) :=
          ⟨hne0, fun x hx ↦ absurd hx (Finset.notMem_empty _)⟩
        rw [ite_eq_left halt, Nat.zero_div, Nat.factorial_zero,
          show (0 + 1) / 2 = 0 by omega, zero_mul, zSign_zero, add_zero]
        have hins : insert (⟨0, hp0⟩ : Fin 1) (∅ : Finset (Fin 1)) = {⟨0, hp0⟩} := rfl
        simp only [Nat.cast_one, one_mul, mul_zero, zero_mul, cubeDiag_succ_succ_zero,
          cubeHomotopy_maskTuple hp0, hne0, ↓reduceIte, hins]
        have huniv : ({⟨0, hp0⟩} : Finset (Fin 1)) = Finset.univ := by
          apply Finset.eq_univ_of_card; simp
        rw [huniv, finsupp_sum_apply', Finset.sum_eq_single (0 : Fin (a + 3))]
        · rw [Finsupp.smul_apply, Fin.val_zero, zSign_zero, one_smul,
            faceMap_maskTuple_univ hp0 0, ite_eq_left rfl]; simp [M]
        · intro i _ hi
          rw [Finsupp.smul_apply, faceMap_maskTuple_univ hp0 i, ite_eq_right hi, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hp2 : 2 ≤ p := by omega
        have hb := cubeDiag_maskTuple_base hp2 a S (by omega)
        simp only [show p - 1 = 2 * m by omega] at hb
        rw [add_zero, hb]
        by_cases h0S : (⟨0, hp0⟩ : Fin p) ∈ S
        · rw [ite_eq_left h0S, ite_eq_right (fun h ↦ h.1 h0S)]
        · have hSu : S = Finset.univ.erase ⟨0, hp0⟩ := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; rw [Finset.mem_erase]
              exact ⟨fun h ↦ h0S (h ▸ hx), Finset.mem_univ _⟩
            · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
              omega
          have hzs : zSign (2 * m * (a + 1)) = 1 := by
            rw [show 2 * m * (a + 1) = 2 * (m * (a + 1)) by ring, zSign_two_mul']
          rw [ite_eq_right h0S, hSu, ite_eq_left (isAltMask_univ_erase_zero hp0 hodd), hzs,
            show (0 + 1) / 2 = 0 by omega, zero_mul, Nat.factorial_zero, zSign_zero]
          simp [M]
    | succ t ih =>
      intro ht S hcard
      have hcard2 : S.card + 2 ≤ p := by omega
      rw [← add_assoc, cubeDiag_maskTuple_step hp0 a _ hcard2]
      by_cases h0S : (⟨0, hp0⟩ : Fin p) ∈ S
      · rw [ite_eq_left h0S, ite_eq_right (fun h ↦ h.1 h0S)]
      · rw [ite_eq_right h0S, wBoundaryOp_eq]
        rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · -- Even `t = 2k`: `wBoundaryOp` is `cyclicShift - id`
          have hev_r : Even (2 * m * (a + 1) + (k + k)) := ⟨m * (a + 1) + k, by ring⟩
          rw [ite_eq_left hev_r, Finsupp.sub_apply, cyclicShift_apply_maskTuple hp0]
          have hsub_zero : (cubeDiag hp0 (a + 2) (2 * m * (a + 1) + (k + k)))
              (maskTuple a p (insert ⟨0, hp0⟩ S)) = 0 := by
            rw [ih (by omega) _ (by rw [Finset.card_insert_of_notMem h0S]; omega)]
            exact ite_eq_right (fun h ↦ h.1 (Finset.mem_insert_self _ _))
          rw [hsub_zero, sub_zero]
          have hcard_im : ((insert ⟨0, hp0⟩ S).image (shiftIdx hp0)).card = 2 * m - (k + k) := by
            rw [Finset.card_image_of_injective _ (shiftIdx_injective hp0),
              Finset.card_insert_of_notMem h0S]; omega
          rw [ih (by omega) _ hcard_im]
          have hoddS : Odd S.card := ⟨m - k - 1, by omega⟩
          have hiff := isAltMask_even_shift_iff hp0 hodd h0S hoddS
          by_cases hS : IsAltMask hp0 S
          · rw [ite_eq_left (hiff.2 hS), ite_eq_left hS]
            have hlast_mem : (⟨p - 1, Nat.sub_lt hp0 Nat.one_pos⟩ : Fin p) ∈
                (insert ⟨0, hp0⟩ S).image (shiftIdx hp0) := by
              rw [← shiftIdx_zero hp0]
              exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
            have hsign : cyclicSign hp0
                (maskTuple a p ((insert ⟨0, hp0⟩ S).image (shiftIdx hp0))) = zSign (a + 1) := by
              rw [cyclicSign_maskTuple_mod hp0, neDeg_maskTuple, ite_eq_left hlast_mem, hcard_im]
              apply zSign_mod_two'
              have hT : (p * (a + 2) - (2 * m - (k + k)) + 1) % 2 = (a + 1) % 2 := by
                have hle : 2 * m - (k + k) ≤ (2 * m + 1) * (a + 2) := by
                  have h1 : 2 * m + 1 ≤ (2 * m + 1) * (a + 2) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  omega
                have h1 : p * (a + 2) - (2 * m - (k + k)) + 1 + (2 * m - (k + k)) =
                    (2 * m + 1) * (a + 2) + 1 := by
                  dsimp only [p]; omega
                have h2 : ((2 * m + 1) * (a + 2) + 1) % 2 = (a + 1) % 2 := by
                  rw [show (2 * m + 1) * (a + 2) + 1 = 2 * (m * (a + 2) + 1) + (a + 1) by ring,
                    Nat.mul_add_mod]
                omega
              rw [Nat.mul_mod, hT]
              rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
              · have h1 : (r + r + 1) % 2 = 1 := by omega
                rw [h1]
              · have h1 : (2 * r + 1 + 1) % 2 = 0 := by omega
                rw [h1]
            rw [hsign]
            have hd1 : (k + k + 1) / 2 = k := by omega
            have hd2 : (k + k) / 2 = k := by omega
            have hd3 : (k + k + 1 + 1) / 2 = k + 1 := by omega
            rw [hd1, hd2, hd3]
            calc zSign (k * (a + 1)) * (k.factorial : ℤ) * M * zSign (a + 1)
                = (zSign (k * (a + 1)) * zSign (a + 1)) * (k.factorial : ℤ) * M := by ring
              _ = zSign (k * (a + 1) + (a + 1)) * (k.factorial : ℤ) * M := by
                  rw [← zSign_add]
              _ = zSign ((k + 1) * (a + 1)) * (k.factorial : ℤ) * M := by
                  rw [show k * (a + 1) + (a + 1) = (k + 1) * (a + 1) by ring]
          · rw [ite_eq_right (mt hiff.1 hS), ite_eq_right hS, zero_mul]
        · -- Odd `t = 2k + 1`: `wBoundaryOp` is `cyclicNorm`
          have hno_r : ¬ Even (2 * m * (a + 1) + (2 * k + 1)) := by
            rw [Nat.not_even_iff_odd]; exact ⟨m * (a + 1) + k, by ring⟩
          rw [ite_eq_right hno_r, cyclicNorm_apply, finsupp_sum_apply']
          have hevS : Even S.card := ⟨m - k - 1, by omega⟩
          have hterm : ∀ s ∈ Finset.range p,
              (((cyclicShift hp0) ^ s) (cubeDiag hp0 (a + 2) (2 * m * (a + 1) + (2 * k + 1))))
                (maskTuple a p (insert ⟨0, hp0⟩ S)) =
              if ∃ h : s < p, IsAltMask hp0 S ∧ (⟨s, h⟩ : Fin p) ∉ insert ⟨0, hp0⟩ S ∧
                  (s + ((insert ⟨0, hp0⟩ S).filter (· < ⟨s, h⟩)).card) % 2 = 0
              then zSign ((k + 1) * (a + 1)) * (k.factorial : ℤ) * M else 0 := by
            intro s hs
            have hsp : s < p := Finset.mem_range.1 hs
            rw [cyclicShift_pow_apply_maskTuple hp0 s]
            have hcard_s : ((insert ⟨0, hp0⟩ S).image ((shiftIdx hp0)^[s])).card =
                2 * m - (2 * k + 1) := by
              rw [Finset.card_image_of_injective _ ((shiftIdx_injective hp0).iterate s),
                Finset.card_insert_of_notMem h0S]; omega
            rw [ih (by omega) _ hcard_s]
            have hiff := isAltMask_odd_shift_iff hp0 hodd h0S hevS hsp
            by_cases hcond : IsAltMask hp0 S ∧ (⟨s, hsp⟩ : Fin p) ∉ insert ⟨0, hp0⟩ S ∧
                (s + ((insert ⟨0, hp0⟩ S).filter (· < ⟨s, hsp⟩)).card) % 2 = 0
            · rw [ite_eq_left (hiff.2 hcond), ite_eq_left ⟨hsp, hcond⟩,
                odd_shift_sign_prod_eq_one hp0 hodd h0S hevS hsp hcond.2.2, mul_one]
              have hd1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
              have hd2 : (2 * k + 1) / 2 = k := by omega
              rw [hd1, hd2]
            · rw [ite_eq_right (mt hiff.1 hcond), ite_eq_right (fun ⟨_, h⟩ ↦ hcond h), zero_mul]
          rw [Finset.sum_congr rfl hterm]
          by_cases hS : IsAltMask hp0 S
          · rw [ite_eq_left hS]
            have hsum_fin : ∑ s ∈ Finset.range p,
                (if ∃ h : s < p, IsAltMask hp0 S ∧ (⟨s, h⟩ : Fin p) ∉ insert ⟨0, hp0⟩ S ∧
                    (s + ((insert ⟨0, hp0⟩ S).filter (· < ⟨s, h⟩)).card) % 2 = 0
                  then zSign ((k + 1) * (a + 1)) * (k.factorial : ℤ) * M else 0) =
                ∑ x : Fin p,
                  (if x ∉ insert ⟨0, hp0⟩ S ∧
                      (x.val + ((insert ⟨0, hp0⟩ S).filter (· < x)).card) % 2 = 0
                    then zSign ((k + 1) * (a + 1)) * (k.factorial : ℤ) * M else 0) := by
              refine Finset.sum_nbij' (fun s ↦ if h : s < p then ⟨s, h⟩ else ⟨0, hp0⟩)
                (fun x ↦ x.val) (fun _ _ ↦ Finset.mem_univ _)
                (fun x _ ↦ Finset.mem_range.2 x.isLt)
                (fun s hs ↦ by simp [Finset.mem_range.1 hs])
                (fun x _ ↦ by simp [x.isLt])
                (fun s hs ↦ by simp [Finset.mem_range.1 hs, hS])
            rw [hsum_fin, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
            set j := m - k - 1
            have hU_card : (insert (⟨0, hp0⟩ : Fin p) S).card = 2 * j + 1 := by
              rw [Finset.card_insert_of_notMem h0S]; omega
            have hU_even : ∀ u ∈ insert (⟨0, hp0⟩ : Fin p) S,
                (u.val + ((insert ⟨0, hp0⟩ S).filter (· < u)).card) % 2 = 0 := by
              intro u hu
              rcases Finset.mem_insert.1 hu with rfl | huS
              · have hfilt0 :
                    ((insert (⟨0, hp0⟩ : Fin p) S).filter (· < ⟨0, hp0⟩)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro z _; simp
                rw [hfilt0]; simp
              · have hu0 : (⟨0, hp0⟩ : Fin p) < u :=
                  Fin.lt_def.2 (Nat.pos_of_ne_zero fun h ↦ h0S ((Fin.ext h : u = ⟨0, hp0⟩) ▸ huS))
                have hfilt : (insert (⟨0, hp0⟩ : Fin p) S).filter (· < u) =
                    insert ⟨0, hp0⟩ (S.filter (· < u)) := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_insert]
                  exact ⟨fun ⟨hv, hvu⟩ ↦ hv.elim Or.inl (fun hvS ↦ Or.inr ⟨hvS, hvu⟩),
                    fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hu0⟩)
                      (fun ⟨hvS, hvu⟩ ↦ ⟨Or.inr hvS, hvu⟩)⟩
                rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ h0S (Finset.mem_filter.1 h).1)]
                have hpu := hS.2 u huS
                rcases hevS with ⟨r, hr⟩; omega
            have hcnt := card_valid_norm_shifts (m := m) (j := j) (by omega) hU_card hU_even
            rw [hcnt, show m - j = k + 1 by omega]
            have hd1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
            have hd2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
            rw [hd1, hd2, Nat.factorial_succ, Nat.cast_mul]; ring
          · rw [ite_eq_right hS]
            exact Finset.sum_eq_zero fun s _ ↦ by simp [hS]
  have hfinal := hrec (2 * m) le_rfl ∅ (by simp)
  have halt0 : IsAltMask hp0 (∅ : Finset (Fin p)) :=
    ⟨Finset.notMem_empty _, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  rw [maskTuple_empty, ite_eq_left halt0] at hfinal
  have hdeg : 2 * m * (a + 1) + 2 * m = (2 * m + 1 - 1) * (a + 2) := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
  have hd1 : (2 * m + 1) / 2 = m := by omega
  have hd2 : 2 * m / 2 = m := by omega
  rw [hdeg, hd1, hd2] at hfinal
  simpa [M] using hfinal

/-- Mod-`p` top-degree diagonal coefficient of `cubeDiag hp.pos q ((p - 1) * q)` on `(neUniv q)^p`
(`\label{def:sct-wtc-topcoeff}`). -/
@[expose] def cubeDiagTopCoeff {p : ℕ} (hp : p.Prime) (q : ℕ) : ZMod p :=
  ((cubeDiag hp.pos q ((p - 1) * q) (fun _ : Fin p ↦ neUniv q) : ℤ) : ZMod p)

theorem cubeDiagTopCoeff_zero {p : ℕ} (hp : p.Prime) :
    cubeDiagTopCoeff hp 0 = 1 := by
  unfold cubeDiagTopCoeff
  rw [mul_zero, cubeDiag_zero_zero]
  have hbv : baseVertexTuple 0 p = fun _ : Fin p ↦ neUniv 0 := by
    funext i; apply Subtype.ext
    rw [baseVertexTuple_apply, neSingleton_val, neUniv_val]
    ext x; fin_cases x; simp
  rw [hbv, Finsupp.single_eq_same, Int.cast_one]

/-- **Main Theorem (`cubeDiagTopCoeff_ne_zero`)**: For every prime `p` and every degree `q : ℕ`,
the mod-`p` top-degree coefficient `cubeDiagTopCoeff hp q` is nonzero in `ZMod p`
(`\label{thm:sct-wtc-nonzero}`). -/
theorem cubeDiagTopCoeff_ne_zero {p : ℕ} (hp : p.Prime) (q : ℕ) :
    cubeDiagTopCoeff hp q ≠ 0 := by
  induction q with
  | zero =>
    have : Fact p.Prime := ⟨hp⟩
    rw [cubeDiagTopCoeff_zero hp]; exact one_ne_zero
  | succ q ih =>
    cases q with
    | zero =>
      unfold cubeDiagTopCoeff
      change ((cubeDiag hp.pos 1 ((p - 1) * 1) (fun _ : Fin p ↦ neUniv 1) : ℤ) : ZMod p) ≠ 0
      rw [mul_one]
      have hve : (fun _ : Fin p ↦ neUniv 1) = fun _ : Fin p ↦ ve := by
        funext _; apply Subtype.ext; rw [neUniv_val, ve_val]; ext x; fin_cases x <;> simp
      rw [hve]
      exact cubeDiag_one_top_coeff_ne_zero hp
    | succ a =>
      unfold cubeDiagTopCoeff at ih ⊢
      by_cases hp2 : p = 2
      · subst hp2
        have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
        rw [cubeDiag_top_step_two a, Int.cast_mul]
        refine mul_ne_zero ?_ ih
        rcases Nat.even_or_odd (a + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, zSign_two_mul', Int.cast_one]; exact one_ne_zero
        · rw [hr, zSign_succ, zSign_two_mul', Int.cast_neg, Int.cast_one]
          exact neg_ne_zero.2 one_ne_zero
      · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
        subst hm
        have : Fact (2 * m + 1).Prime := ⟨hp⟩
        rw [cubeDiag_top_step_odd m a, Int.cast_mul, Int.cast_mul]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ih
        · rcases Nat.even_or_odd (m * (a + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, ← two_mul, zSign_two_mul', Int.cast_one]; exact one_ne_zero
          · rw [hr, zSign_succ, zSign_two_mul', Int.cast_neg, Int.cast_one]
            exact neg_ne_zero.2 one_ne_zero
        · rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
          have hndvd : ∀ n : ℕ, n < 2 * m + 1 → ¬ (2 * m + 1) ∣ n.factorial := by
            intro n; induction n with
            | zero =>
              intro _; rw [Nat.factorial_zero]
              intro hd; have := Nat.le_of_dvd Nat.one_pos hd; have := hp.two_le; omega
            | succ n ih =>
              intro hn hd
              rw [Nat.factorial_succ] at hd
              rcases hp.dvd_mul.1 hd with h1 | h2
              · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
              · exact ih (by omega) h2
          exact hndvd m (by omega)

end AlternatingRecurrence

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathTopCoeff`:
`cubeDiagTopCoeff` is nonzero at `(p, q) = (2, 2)`, `(3, 2)`, `(5, 3)`, and `= 1` at `q = 0`. -/
theorem ground_and_sharpness_wreathTopCoeff :
    cubeDiagTopCoeff Nat.prime_two 2 ≠ 0 ∧
      cubeDiagTopCoeff Nat.prime_three 2 ≠ 0 ∧
      cubeDiagTopCoeff Nat.prime_five 3 ≠ 0 ∧
      cubeDiagTopCoeff Nat.prime_five 0 = 1 :=
  ⟨cubeDiagTopCoeff_ne_zero Nat.prime_two 2,
    cubeDiagTopCoeff_ne_zero Nat.prime_three 2,
    cubeDiagTopCoeff_ne_zero Nat.prime_five 3,
    cubeDiagTopCoeff_zero Nat.prime_five⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTopCoeff
