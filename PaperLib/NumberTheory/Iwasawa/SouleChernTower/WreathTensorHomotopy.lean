/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Contracting Homotopy and Projective Resolution `B_•(H)^{⊗ p}` for `H^p`

Constructs the explicit coordinate-telescoping `k`-linear contracting homotopy `tensorBarHomotopy`
for `tensorBarComplex k H p` and deduces `tensorBarAugToSingle₀_quasiIso`, yielding the free
projective resolution `tensorBarResolution k H p` of `Rep.trivial k (Fin p → H) k`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy

section TensorBarHomotopy

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ)

/-- Prepends `h : H` to the `i`-th inhomogeneous bar slot of `x : TensorBarIdx H p m`. -/
def consBarIdx {H : Type} {p m : ℕ} (x : TensorBarIdx H p m) (i : Fin p) (h : H) :
    TensorBarIdx H p (m + 1) where
  deg := Function.update x.deg i (x.deg i + 1)
  sum_deg := by
    have h1 := Finset.add_sum_erase _ x.deg (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase _ (Function.update x.deg i (x.deg i + 1)) (Finset.mem_univ i)
    rw [Function.update_self] at h2
    have hrest :
        ∑ j ∈ Finset.univ.erase i, Function.update x.deg i (x.deg i + 1) j =
          ∑ j ∈ Finset.univ.erase i, x.deg j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 _ x.deg
    rw [hrest] at h2
    have hs := x.sum_deg; omega
  tuple j :=
    if hji : j = i then
      Fin.cons h (x.tuple i) ∘ Fin.cast (by subst hji; rw [Function.update_self])
    else
      x.tuple j ∘ Fin.cast (by rw [Function.update_of_ne hji])

private lemma consBarIdx_tuple_self {H : Type} {p m : ℕ} (x : TensorBarIdx H p m)
    (i : Fin p) (h : H) :
    (consBarIdx x i h).tuple i =
      Fin.cons h (x.tuple i) ∘ Fin.cast (by simp [consBarIdx]) := by
  simp [consBarIdx]

/-- Coordinate-`i` telescoping contracting homotopy on `B_•(H)^{⊗ p}`: acts on `x` ONLY when
all coordinates `j < i` have `x.deg j = 0`, replacing `g_i` by `1` and prepending `g_i` to
`x.tuple i`, and setting `g_j = 1` for `j < i` (`\label{def:sct-wth-homotopy}`). -/
@[expose] def tensorBarHomotopy (m : ℕ) :
    (free k (Fin p → H) (TensorBarIdx H p m)).V →ₗ[k]
      (free k (Fin p → H) (TensorBarIdx H p (m + 1))).V :=
  Finsupp.lsum k fun x ↦
    (Finsupp.lsum k fun g : Fin p → H ↦
      LinearMap.toSpanSingleton k _
        (∑ i : Fin p,
          if ∀ j : Fin p, j < i → x.deg j = 0 then
            Finsupp.single (consBarIdx x i (g i))
              (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else g j) 1)
          else 0)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem tensorBarHomotopy_single (m : ℕ) (x : TensorBarIdx H p m) (g : Fin p → H) :
    tensorBarHomotopy k H p m (Finsupp.single x (MonoidAlgebra.single g 1)) =
      ∑ i : Fin p,
        if ∀ j : Fin p, j < i → x.deg j = 0 then
          Finsupp.single (consBarIdx x i (g i))
            (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else g j) 1)
        else 0 := by
  simp [tensorBarHomotopy]

/-- Prefix-killing projection `P_i` setting `g_j = 1` for `j < i` when `∀ j < i, x.deg j = 0`
(`\label{def:sct-wth-homotopy}`). -/
private def prefixProj (m : ℕ) (l : ℕ) (x : TensorBarIdx H p m) (g : Fin p → H) :
    (free k (Fin p → H) (TensorBarIdx H p m)).V :=
  if ∀ j : Fin p, j.val < l → x.deg j = 0 then
    Finsupp.single x (MonoidAlgebra.single (fun j ↦ if j.val < l then 1 else g j) 1)
  else 0

private lemma coord_s_step (m : ℕ) (i : Fin p) (x : TensorBarIdx H p m) (g : Fin p → H) :
    let si : (free k (Fin p → H) (TensorBarIdx H p m)).V →ₗ[k]
        (free k (Fin p → H) (TensorBarIdx H p (m + 1))).V :=
      Finsupp.lsum k fun y ↦
        (Finsupp.lsum k fun h : Fin p → H ↦
          LinearMap.toSpanSingleton k _
            (if ∀ j : Fin p, j < i → y.deg j = 0 then
              Finsupp.single (consBarIdx y i (h i))
                (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else h j) 1)
            else 0)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    (tensorBarDiff k H p m).hom (si (Finsupp.single x (MonoidAlgebra.single g 1))) +
      (match m with
        | 0 => (0 : (free k (Fin p → H) (TensorBarIdx H p 0)).V)
        | m' + 1 =>
          Finsupp.lsum k (fun y ↦
            (Finsupp.lsum k fun h : Fin p → H ↦
              LinearMap.toSpanSingleton k _
                (if ∀ j : Fin p, j < i → y.deg j = 0 then
                  Finsupp.single (consBarIdx y i (h i))
                    (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else h j) (1 : k))
                else 0)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            ((tensorBarDiff k H p m').hom (Finsupp.single x (MonoidAlgebra.single g 1)))) =
      prefixProj k H p m i.val x g - prefixProj k H p m (i.val + 1) x g := by
  intro si
  have hsi_apply : ∀ (n : ℕ) (y : TensorBarIdx H p n) (h : Fin p → H) (c : k),
      (Finsupp.lsum k fun z : TensorBarIdx H p n ↦
        (Finsupp.lsum k fun w : Fin p → H ↦
          LinearMap.toSpanSingleton k _
            (if ∀ j : Fin p, j < i → z.deg j = 0 then
              Finsupp.single (consBarIdx z i (w i))
                (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else w j) (1 : k))
            else 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (Finsupp.single y (MonoidAlgebra.single h c)) =
      c • (if ∀ j : Fin p, j < i → y.deg j = 0 then
        Finsupp.single (consBarIdx y i (h i))
          (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else h j) (1 : k))
      else 0) := by
    intro n y h c; simp
  have hsi_x : si (Finsupp.single x (MonoidAlgebra.single g 1)) =
      if ∀ j : Fin p, j < i → x.deg j = 0 then
        Finsupp.single (consBarIdx x i (g i))
          (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else g j) 1)
      else 0 := by simp [si]
  by_cases hpre : ∀ j : Fin p, j < i → x.deg j = 0
  · have hpre' : ∀ j : Fin p, j.val < i.val → x.deg j = 0 := fun j hj ↦ hpre j (Fin.lt_def.2 hj)
    have hsi_x' : si (Finsupp.single x (MonoidAlgebra.single g 1)) =
        Finsupp.single (consBarIdx x i (g i))
          (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else g j) 1) :=
      hsi_x.trans (ite_eq_left_iff.2 fun hn ↦ absurd hpre hn)
    rw [hsi_x', map_free_single_mul_gen, tensorBarDiff_eq_sum_coord, rep_hom_sum_apply,
      mapRange_mulLeft_finset_sum]
    have hdp_i : degPrefix (consBarIdx x i (g i)).deg i = 0 := by
      simp_rw [degPrefix_eq_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.1 hj).2
      simp [consBarIdx, Function.update_of_ne hji.ne, hpre j hji]
    have hlt_zero : ∀ j : Fin p, j < i →
        ((coordBarDiff k H p m j).hom
          (Finsupp.single (consBarIdx x i (g i)) (MonoidAlgebra.single 1 1))).mapRange
            (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) = 0 := by
      intro j hj
      rw [coordBarDiff_single_zero k H p m j _
        (by simp [consBarIdx, Function.update_of_ne hj.ne, hpre j hj]), Finsupp.mapRange_zero]
    have hpi_i : ((coordBarDiff k H p m i).hom
          (Finsupp.single (consBarIdx x i (g i)) (MonoidAlgebra.single 1 1))).mapRange
            (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) =
        Finsupp.single x (MonoidAlgebra.single (fun l ↦ if l.val < i.val then 1 else g l) 1) +
        ∑ l : Fin (x.deg i + 1),
          Finsupp.single (updateBarIdx (consBarIdx x i (g i)) i
              (by simp [consBarIdx]) (l.contractNth (· * ·) (Fin.cons (g i) (x.tuple i))))
            (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r) ((-1 : k) ^ (l.val + 1))) := by
      rw [coordBarDiff_single_succ k H p m i _ (n := x.deg i) (by simp [consBarIdx]), hdp_i,
        zSign_zero, Int.cast_one, one_smul, Finsupp.mapRange_add (mul_add _),
        Finsupp.mapRange_single, mapRange_mulLeft_finset_sum]
      have hcons_eq : ((consBarIdx x i (g i)).tuple i ∘
          Fin.cast (show (consBarIdx x i (g i)).deg i = x.deg i + 1 by simp [consBarIdx]).symm) =
          Fin.cons (g i) (x.tuple i) := by
        funext a; simp only [Function.comp_apply, consBarIdx, ↓reduceDIte]
        exact congrArg (Fin.cons (g i) (x.tuple i)) (Fin.ext rfl)
      simp only [hcons_eq, Fin.cons_zero, Fin.cons_succ, Finsupp.mapRange_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]
      congr 1
      · congr 1
        · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by simp [updateBarIdx_deg, consBarIdx], ?_⟩
          refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
          obtain rfl : j₁ = j₂ := eq_of_heq hj
          by_cases hji : j₁ = i
          · subst hji
            have hlen : (updateBarIdx (consBarIdx x j₁ (g j₁)) j₁
                (by simp [consBarIdx]) (x.tuple j₁)).deg j₁ = x.deg j₁ := by
              simp [updateBarIdx_deg, consBarIdx]
            refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
            have hav : a.val = b.val := fin_heq_val hlen hab
            refine heq_of_eq ?_
            simp only [updateBarIdx_tuple_self, Function.comp_apply]
            exact congrArg (x.tuple j₁) (Fin.ext hav)
          · have hlen : (updateBarIdx (consBarIdx x i (g i)) i
                (by simp [consBarIdx]) (x.tuple i)).deg j₁ = x.deg j₁ := by
              simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hji]
            refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
            have hav : a.val = b.val := fin_heq_val hlen hab
            refine heq_of_eq ?_
            rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
            simp only [consBarIdx, hji, ↓reduceDIte]
            exact congrArg (x.tuple j₁) (Fin.ext hav)
        · congr 1; funext r
          by_cases hri : r = i
          · subst hri; simp [Pi.mulSingle_eq_same]
          · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hri, mul_one]
            by_cases hlt : r.val < i.val
            · have hle : r ≤ i := Fin.le_def.2 (le_of_lt hlt)
              simp [hlt, hle]
            · have hnle : ¬ r ≤ i := fun h ↦ hri (Fin.ext (by
                have := Fin.le_def.1 h; omega))
              simp [hlt, hnle]
    -- Now split into `m = 0` and `m = m' + 1`
    cases m with
    | zero =>
      have hx0 := eq_emptyTensorBar x
      subst hx0
      have hgt_zero : ∀ j : Fin p, i < j →
          ((coordBarDiff k H p 0 j).hom
            (Finsupp.single (consBarIdx (emptyTensorBar H p) i (g i))
              (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) = 0 := by
        intro j hj
        rw [coordBarDiff_single_zero k H p 0 j _
          (by simp [consBarIdx, Function.update_of_ne hj.ne', emptyTensorBar_deg]),
          Finsupp.mapRange_zero]
      have hsum_only : ∑ j : Fin p, ((coordBarDiff k H p 0 j).hom
            (Finsupp.single (consBarIdx (emptyTensorBar H p) i (g i))
              (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) =
          ((coordBarDiff k H p 0 i).hom
            (Finsupp.single (consBarIdx (emptyTensorBar H p) i (g i))
              (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) := by
        refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ i) hm)
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact hlt_zero j hlt
        · exact hgt_zero j hgt
      rw [hsum_only, hpi_i, add_zero]
      have hdeg0 : (emptyTensorBar H p).deg i = 0 := rfl
      have hsum1 : ∑ l : Fin ((emptyTensorBar H p).deg i + 1),
          Finsupp.single (updateBarIdx (consBarIdx (emptyTensorBar H p) i (g i)) i
              (by simp [consBarIdx]) (l.contractNth (· * ·) (Fin.cons (g i)
                ((emptyTensorBar H p).tuple i))))
            (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r) ((-1 : k) ^ (l.val + 1))) =
          -Finsupp.single (emptyTensorBar H p)
            (MonoidAlgebra.single (fun r ↦ if r.val < i.val + 1 then 1 else g r) (1 : k)) := by
        have h1 : (emptyTensorBar H p).deg i + 1 = 1 := rfl
        rw [← Equiv.sum_comp (finCongr h1.symm), Fin.sum_univ_one]
        simp only [Fin.val_zero, zero_add, pow_one, eq_emptyTensorBar, finCongr_apply, Fin.val_cast]
        rw [← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
        congr 2; funext r
        have : r ≤ i ↔ r.val < i.val + 1 := by simp only [Fin.le_def]; omega
        simp only [this]
      rw [hsum1, ← sub_eq_add_neg]
      have hpre1 : ∀ j : Fin p, j.val < i.val + 1 → (emptyTensorBar H p).deg j = 0 := fun _ _ ↦ rfl
      rw [prefixProj, prefixProj, ite_eq_left_iff.2 fun h ↦ absurd hpre' h,
        ite_eq_left_iff.2 fun h ↦ absurd hpre1 h]
    | succ m' =>
      dsimp only
      -- Expand `si (d (x))` by coordinates `j : Fin p`
      rw [map_free_single_mul_gen, tensorBarDiff_eq_sum_coord, rep_hom_sum_apply,
        mapRange_mulLeft_finset_sum, map_sum]
      rw [← Finset.sum_add_distrib]
      -- Each `j < i` contributes `0`; `j > i` cancels by sign; `j = i` gives `P_i - P_{i+1}`
      have hterm_lt (j : Fin p) (hj : j < i) :
          ((coordBarDiff k H p (m' + 1) j).hom
            (Finsupp.single (consBarIdx x i (g i)) (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) +
          (Finsupp.lsum k fun y : TensorBarIdx H p m' ↦
            (Finsupp.lsum k fun h : Fin p → H ↦ LinearMap.toSpanSingleton k _
              (if ∀ l : Fin p, l < i → y.deg l = 0 then
                Finsupp.single (consBarIdx y i (h i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) 1)
              else 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (((coordBarDiff k H p m' j).hom (Finsupp.single x (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single g 1 * ·) (mul_zero _)) = 0 := by
        rw [hlt_zero j hj, coordBarDiff_single_zero k H p m' j x (hpre j hj),
          Finsupp.mapRange_zero, map_zero, add_zero]
      have hterm_gt (j : Fin p) (hj : i < j) :
          ((coordBarDiff k H p (m' + 1) j).hom
            (Finsupp.single (consBarIdx x i (g i)) (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) +
          (Finsupp.lsum k fun y : TensorBarIdx H p m' ↦
            (Finsupp.lsum k fun h : Fin p → H ↦ LinearMap.toSpanSingleton k _
              (if ∀ l : Fin p, l < i → y.deg l = 0 then
                Finsupp.single (consBarIdx y i (h i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) 1)
              else 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (((coordBarDiff k H p m' j).hom (Finsupp.single x (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single g 1 * ·) (mul_zero _)) = 0 := by
        rcases hdj : x.deg j with _ | nj
        · rw [coordBarDiff_single_zero k H p (m' + 1) j _
            (by simp [consBarIdx, Function.update_of_ne hj.ne', hdj]),
            coordBarDiff_single_zero k H p m' j x hdj, Finsupp.mapRange_zero,
            Finsupp.mapRange_zero, map_zero, add_zero]
        · let xj : Fin (nj + 1) → H := x.tuple j ∘ Fin.cast hdj.symm
          have hcons_deg_j : (consBarIdx x i (g i)).deg j = nj + 1 := by
            simp [consBarIdx, Function.update_of_ne hj.ne', hdj]
          have hdp_step : degPrefix (consBarIdx x i (g i)).deg j = degPrefix x.deg j + 1 := by
            have hi : x.deg i ≤ degPrefix x.deg j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
            change degPrefix (Function.update x.deg i (x.deg i + 1)) j = _
            have h := degPrefix_update_of_lt x.deg hj (x.deg i + 1)
            omega
          have hcons_xj : ((consBarIdx x i (g i)).tuple j ∘ Fin.cast hcons_deg_j.symm) = xj := by
            funext l; simp only [Function.comp_apply, consBarIdx, hj.ne', ↓reduceDIte, xj]
            exact congrArg (x.tuple j) (Fin.ext rfl)
          have hcomm_idx : ∀ (uj : Fin nj → H),
              updateBarIdx (consBarIdx x i (g i)) j hcons_deg_j uj =
                consBarIdx (updateBarIdx x j hdj uj) i (g i) := by
            intro uj
            refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
              funext l; by_cases hli : l = i
              · subst hli; simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hj.ne]
              · by_cases hlj : l = j
                · subst hlj; simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hj.ne']
                · simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hli,
                    Function.update_of_ne hlj], ?_⟩
            refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
            obtain rfl : l₁ = l₂ := eq_of_heq hl
            by_cases hli : l₁ = i
            · subst hli
              have hlen : (updateBarIdx (consBarIdx x l₁ (g l₁)) j hcons_deg_j uj).deg l₁ =
                  (consBarIdx (updateBarIdx x j hdj uj) l₁ (g l₁)).deg l₁ := by
                simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hj.ne]
              refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
              have hav : a.val = b.val := fin_heq_val hlen hab
              have hdeg_eq : (updateBarIdx x j hdj uj).deg l₁ = x.deg l₁ := by
                simp [updateBarIdx_deg, Function.update_of_ne hj.ne]
              have heq_f : ∀ (b' : Fin ((updateBarIdx x j hdj uj).deg l₁ + 1)),
                  Fin.cons (α := fun _ ↦ H) (g l₁) (x.tuple l₁)
                      (b'.cast (congrArg (· + 1) hdeg_eq)) =
                    Fin.cons (α := fun _ ↦ H) (g l₁) (x.tuple l₁ ∘ Fin.cast hdeg_eq) b' := by
                intro b'; refine Fin.cases rfl (fun _ ↦ rfl) b'
              refine heq_of_eq ?_
              rw [updateBarIdx_tuple_of_ne _ _ _ _ hj.ne, consBarIdx_tuple_self,
                consBarIdx_tuple_self, updateBarIdx_tuple_of_ne _ _ _ _ hj.ne]
              dsimp only [Function.comp_apply]
              refine (congrArg (Fin.cons (g l₁) (x.tuple l₁)) ?_).trans (heq_f _)
              exact Fin.ext hav
            · by_cases hlj : l₁ = j
              · subst hlj
                have hlen : (updateBarIdx (consBarIdx x i (g i)) l₁ hcons_deg_j uj).deg l₁ =
                    (consBarIdx (updateBarIdx x l₁ hdj uj) i (g i)).deg l₁ := by
                  simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hj.ne']
                refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                refine heq_of_eq ?_
                rw [updateBarIdx_tuple_self]
                simp only [consBarIdx, hj.ne', ↓reduceDIte]
                rw [updateBarIdx_tuple_self]
                exact congrArg uj (Fin.ext hav)
              · have hlen : (updateBarIdx (consBarIdx x i (g i)) j hcons_deg_j uj).deg l₁ =
                    (consBarIdx (updateBarIdx x j hdj uj) i (g i)).deg l₁ := by
                  simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hli,
                    Function.update_of_ne hlj]
                refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                refine heq_of_eq ?_
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hlj]
                simp only [consBarIdx, hli, ↓reduceDIte]
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hlj]
                exact congrArg (x.tuple l₁) (Fin.ext hav)
          have hpre_upd : ∀ (uj : Fin nj → H) (l : Fin p),
              l < i → (updateBarIdx x j hdj uj).deg l = 0 := fun uj l hl ↦ by
            simp [updateBarIdx_deg, Function.update_of_ne (lt_trans hl hj).ne, hpre l hl]
          rw [coordBarDiff_single_succ k H p (m' + 1) j _ hcons_deg_j,
            coordBarDiff_single_succ k H p m' j x hdj, hdp_step, zSign_succ, Int.cast_neg,
            mapRange_mulLeft_smul, mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _),
            Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single, Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum, mapRange_mulLeft_finset_sum, map_smul, map_add, map_sum]
          simp only [hcons_xj, Finsupp.mapRange_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, hsi_apply, hcomm_idx,
            neg_smul]
          have hpre_it : ∀ (uj : Fin nj → H) (h : Fin p → H),
              (if ∀ l : Fin p, l < i → (updateBarIdx x j hdj uj).deg l = 0 then
                Finsupp.single (consBarIdx (updateBarIdx x j hdj uj) i (h i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) (1 : k))
              else 0) =
              Finsupp.single (consBarIdx (updateBarIdx x j hdj uj) i (h i))
                (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) (1 : k)) :=
            fun uj h ↦ ite_eq_left_iff.2 fun hn ↦ absurd (hpre_upd uj) hn
          simp_rw [hpre_it]
          have hgi_mul : (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j (xj 0)) i = g i := by
            simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne hj.ne]
          have hfun_mul : (fun l : Fin p ↦
                if l ≤ i then 1 else (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j (xj 0)) l) =
              (fun l ↦ if l ≤ i then 1 else g l) *
                Pi.mulSingle (M := fun _ : Fin p ↦ H) j (xj 0) := by
            funext l
            by_cases hlj : l = j
            · subst hlj; have hnle : ¬ l ≤ i := not_le.2 hj
              simp [hnle, Pi.mulSingle_eq_same]
            · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hlj, mul_one]
          have hsum_eq :
              ∑ l : Fin (nj + 1),
                Finsupp.single (consBarIdx (updateBarIdx x j hdj (l.contractNth (· * ·) xj)) i
                    (g i))
                  (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r)
                    ((-1 : k) ^ (l.val + 1))) =
              ∑ l : Fin (nj + 1),
                ((-1 : k) ^ (l.val + 1)) •
                  Finsupp.single (consBarIdx (updateBarIdx x j hdj (l.contractNth (· * ·) xj)) i
                    (g i))
                    (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r) 1) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hgi_mul, hfun_mul, one_smul, hsum_eq, neg_add_cancel]
      have hterm_eq :
          ((coordBarDiff k H p (m' + 1) i).hom
            (Finsupp.single (consBarIdx x i (g i)) (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else g l) 1 * ·) (mul_zero _) +
          (Finsupp.lsum k fun y : TensorBarIdx H p m' ↦
            (Finsupp.lsum k fun h : Fin p → H ↦ LinearMap.toSpanSingleton k _
              (if ∀ l : Fin p, l < i → y.deg l = 0 then
                Finsupp.single (consBarIdx y i (h i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) 1)
              else 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (((coordBarDiff k H p m' i).hom (Finsupp.single x (MonoidAlgebra.single 1 1))).mapRange
              (MonoidAlgebra.single g 1 * ·) (mul_zero _)) =
          prefixProj k H p (m' + 1) i.val x g - prefixProj k H p (m' + 1) (i.val + 1) x g := by
        rw [hpi_i]
        by_cases hdi0 : x.deg i = 0
        · rw [coordBarDiff_single_zero k H p m' i x hdi0, Finsupp.mapRange_zero, map_zero, add_zero]
          have hsum1 : ∑ l : Fin (x.deg i + 1),
              Finsupp.single (updateBarIdx (consBarIdx x i (g i)) i
                  (by simp [consBarIdx]) (l.contractNth (· * ·) (Fin.cons (g i) (x.tuple i))))
                (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r)
                  ((-1 : k) ^ (l.val + 1))) =
              -Finsupp.single x
                (MonoidAlgebra.single (fun r ↦ if r.val < i.val + 1 then 1 else g r) (1 : k)) := by
            have heq : x.deg i + 1 = 1 := by omega
            rw [← Equiv.sum_comp (finCongr heq.symm), Fin.sum_univ_one]
            simp only [Fin.val_zero, zero_add, pow_one, finCongr_apply, Fin.val_cast]
            rw [← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
            congr 1
            · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by simp [updateBarIdx_deg, consBarIdx], ?_⟩
              refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
              obtain rfl : j₁ = j₂ := eq_of_heq hj
              by_cases hji : j₁ = i
              · subst hji
                refine Function.hfunext (by simp [updateBarIdx_deg, consBarIdx]) fun a _ _ ↦
                  Fin.elim0 (a.cast (by simp [updateBarIdx_deg, consBarIdx, hdi0]))
              · have hlen : (updateBarIdx (consBarIdx x i (g i)) i (by simp [consBarIdx])
                    (fun l : Fin (x.deg i) ↦
                      Fin.cons (α := fun _ ↦ H) (g i) (x.tuple i) l.succ)).deg j₁ =
                    x.deg j₁ := by
                  simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hji]
                refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                refine heq_of_eq ?_
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
                simp only [consBarIdx, hji, ↓reduceDIte]
                exact congrArg (x.tuple j₁) (Fin.ext hav)
            · congr 1; funext r
              have : r ≤ i ↔ r.val < i.val + 1 := by simp only [Fin.le_def]; omega
              simp only [this]
          have hpre1 : ∀ j : Fin p, j.val < i.val + 1 → x.deg j = 0 := fun j hj ↦ by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
            · exact hpre' j hlt
            · obtain rfl : j = i := Fin.ext heq; exact hdi0
          rw [hsum1, ← sub_eq_add_neg, prefixProj, prefixProj,
            ite_eq_left_iff.2 fun h ↦ absurd hpre' h, ite_eq_left_iff.2 fun h ↦ absurd hpre1 h]
        · obtain ⟨ni, hdi⟩ := Nat.exists_eq_succ_of_ne_zero hdi0
          -- `x.deg i = ni + 1`: `P_{i+1} = 0`, and all `l` terms cancel with `si (d_i x)`!
          let xi : Fin (ni + 1) → H := x.tuple i ∘ Fin.cast hdi.symm
          have hpre_i : degPrefix x.deg i = 0 := by
            simp_rw [degPrefix_eq_sum]
            exact Finset.sum_eq_zero fun j hj ↦ hpre j (Finset.mem_filter.1 hj).2
          have hpre_upd : ∀ (ui : Fin ni → H) (l : Fin p),
              l < i → (updateBarIdx x i hdi ui).deg l = 0 := fun ui l hl ↦ by
            simp [updateBarIdx_deg, Function.update_of_ne hl.ne, hpre l hl]
          rw [coordBarDiff_single_succ k H p m' i x hdi, hpre_i, zSign_zero, Int.cast_one,
            one_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum, map_add, map_sum]
          simp only [Finsupp.mapRange_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, hsi_apply]
          have hpre_it : ∀ (ui : Fin ni → H) (h : Fin p → H),
              (if ∀ l : Fin p, l < i → (updateBarIdx x i hdi ui).deg l = 0 then
                Finsupp.single (consBarIdx (updateBarIdx x i hdi ui) i (h i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) (1 : k))
              else 0) =
              Finsupp.single (consBarIdx (updateBarIdx x i hdi ui) i (h i))
                (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else h l) (1 : k)) :=
            fun ui h ↦ ite_eq_left_iff.2 fun hn ↦ absurd (hpre_upd ui) hn
          simp_rw [hpre_it]
          have hnot_pre1 : ¬ ∀ j : Fin p, j.val < i.val + 1 → x.deg j = 0 := fun h ↦ by
            have := h i (Nat.lt_succ_self i.val); omega
          have hP1 : prefixProj k H p (m' + 1) (i.val + 1) x g = 0 :=
            ite_eq_right_iff.2 fun h ↦ absurd h hnot_pre1
          have hP0 : prefixProj k H p (m' + 1) i.val x g =
              Finsupp.single x
                (MonoidAlgebra.single (fun l ↦ if l.val < i.val then 1 else g l) 1) :=
            ite_eq_left_iff.2 fun h ↦ absurd hpre' h
          rw [hP0, hP1, sub_zero, one_smul]
          -- Split `∑ l : Fin (x.deg i + 1)` into `l = 0` and `l = l'.succ`
          have hsplit : ∑ l : Fin (x.deg i + 1),
              Finsupp.single (updateBarIdx (consBarIdx x i (g i)) i
                  (by simp [consBarIdx]) (l.contractNth (· * ·) (Fin.cons (g i) (x.tuple i))))
                (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r)
                  ((-1 : k) ^ (l.val + 1))) =
              -(Finsupp.single (consBarIdx (updateBarIdx x i hdi (fun l ↦ xi l.succ)) i
                    ((g * Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) i))
                  (MonoidAlgebra.single (fun l ↦ if l ≤ i then 1 else
                    (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) l) (1 : k)) +
                ∑ l : Fin (ni + 1), ((-1 : k) ^ (l.val + 1)) •
                  Finsupp.single (consBarIdx (updateBarIdx x i hdi (l.contractNth (· * ·) xi)) i
                      (g i))
                    (MonoidAlgebra.single (fun r ↦ if r ≤ i then 1 else g r) (1 : k))) := by
            have hcast : ni + 1 + 1 = x.deg i + 1 := by omega
            rw [← Equiv.sum_comp (finCongr hcast), Fin.sum_univ_succ, neg_add]
            congr 1
            · simp only [Fin.val_zero, zero_add, pow_one, finCongr_apply, Fin.val_cast]
              rw [← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
              congr 1
              · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
                  simp [updateBarIdx_deg, consBarIdx, hdi], ?_⟩
                refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
                obtain rfl : j₁ = j₂ := eq_of_heq hj
                by_cases hji : j₁ = i
                · subst hji
                  have hlen : (updateBarIdx (consBarIdx x j₁ (g j₁)) j₁
                      (by simp [consBarIdx])
                      (Fin.contractNth (0 : Fin (x.deg j₁ + 1)) (· * ·)
                        (Fin.cons (g j₁) (x.tuple j₁)))).deg j₁ =
                      (consBarIdx (updateBarIdx x j₁ hdi (fun l : Fin ni ↦ xi l.succ)) j₁
                        ((g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j₁ (xi 0)) j₁)).deg j₁ := by
                    simp [updateBarIdx_deg, consBarIdx, hdi]
                  refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                  have hav : a.val = b.val := fin_heq_val hlen hab
                  have h0_eq : ∀ (a' : Fin (ni + 1)),
                      (Fin.contractNth (0 : Fin (x.deg j₁ + 1)) (· * ·)
                        (Fin.cons (g j₁) (x.tuple j₁))) (a'.cast hdi.symm) =
                      Fin.cons (α := fun _ ↦ H) (g j₁ * xi 0) (fun l ↦ xi l.succ) a' := by
                    intro a'
                    refine Fin.cases ?_ (fun l ↦ ?_) a'
                    · change Fin.contractNth 0 (· * ·) (Fin.cons (g j₁) (x.tuple j₁))
                          ⟨0, by omega⟩ = g j₁ * xi 0
                      rw [Fin.contractNth_apply_of_eq 0 _ _ _ rfl]; rfl
                    · change Fin.contractNth 0 (· * ·) (Fin.cons (g j₁) (x.tuple j₁))
                          (l.succ.cast hdi.symm) = xi l.succ
                      rw [Fin.contractNth_apply_of_gt (0 : Fin (x.deg j₁ + 1)) _ _
                        (l.succ.cast hdi.symm) (by simp)]; rfl
                  have hgi : (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j₁ (xi 0)) j₁ =
                      g j₁ * xi 0 := by
                    simp [Pi.mul_apply, Pi.mulSingle_eq_same]
                  have hdeg_self : (updateBarIdx x j₁ hdi (fun l : Fin ni ↦ xi l.succ)).deg j₁ =
                      ni := by simp [updateBarIdx_deg]
                  have hcons_cast :
                      ∀ (b' : Fin ((updateBarIdx x j₁ hdi
                        (fun l : Fin ni ↦ xi l.succ)).deg j₁ + 1)),
                      Fin.cons (α := fun _ ↦ H) (g j₁ * xi 0) (fun l : Fin ni ↦ xi l.succ)
                          (b'.cast (congrArg (· + 1) hdeg_self)) =
                        Fin.cons (α := fun _ ↦ H) (g j₁ * xi 0)
                          ((fun l : Fin ni ↦ xi l.succ) ∘ Fin.cast hdeg_self) b' := by
                    intro b'; refine Fin.cases rfl (fun _ ↦ rfl) b'
                  refine heq_of_eq ?_
                  rw [updateBarIdx_tuple_self, consBarIdx_tuple_self, hgi,
                    updateBarIdx_tuple_self]
                  dsimp only [Function.comp_apply]
                  refine (congrArg (Fin.contractNth (0 : Fin (x.deg j₁ + 1)) (· * ·)
                      (Fin.cons (g j₁) (x.tuple j₁))) ?_).trans <|
                    (h0_eq _).trans (hcons_cast _)
                  exact Fin.ext hav
                · have hlen : (updateBarIdx (consBarIdx x i (g i)) i
                      (by simp [consBarIdx])
                      (Fin.contractNth (0 : Fin (x.deg i + 1)) (· * ·)
                        (Fin.cons (g i) (x.tuple i)))).deg j₁ =
                      (consBarIdx (updateBarIdx x i hdi (fun l : Fin ni ↦ xi l.succ)) i
                        ((g * Pi.mulSingle (M := fun _ : Fin p ↦ H) i (xi 0)) i)).deg j₁ := by
                    simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hji]
                  refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                  have hav : a.val = b.val := fin_heq_val hlen hab
                  refine heq_of_eq ?_
                  rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
                  simp only [consBarIdx, hji, ↓reduceDIte]
                  rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
                  exact congrArg (x.tuple j₁) (Fin.ext hav)
              · congr 1; funext r
                by_cases hri : r = i
                · subst hri; simp
                · simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne hri]
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, pow_succ, mul_neg_one]
              rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
                ← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
              congr 1
              refine (TensorBarIdx.ext_iff' _ _).2 ⟨by simp [updateBarIdx_deg, consBarIdx, hdi], ?_⟩
              refine Function.hfunext rfl fun j₁ j₂ hj ↦ ?_
              obtain rfl : j₁ = j₂ := eq_of_heq hj
              by_cases hji : j₁ = i
              · subst hji
                have hlen : (updateBarIdx (consBarIdx x j₁ (g j₁)) j₁ (by simp [consBarIdx])
                    (Fin.contractNth (l.succ.cast hcast) (· * ·)
                      (Fin.cons (g j₁) (x.tuple j₁)))).deg j₁ =
                    (consBarIdx (updateBarIdx x j₁ hdi (l.contractNth (· * ·) xi)) j₁
                      (g j₁)).deg j₁ := by
                  simp [updateBarIdx_deg, consBarIdx, hdi]
                refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                have hl_eq : ∀ (a' : Fin (ni + 1)),
                    (Fin.contractNth (l.succ.cast hcast) (· * ·)
                      (Fin.cons (g j₁) (x.tuple j₁))) (a'.cast hdi.symm) =
                    Fin.cons (α := fun _ ↦ H) (g j₁) (l.contractNth (· * ·) xi) a' := by
                  intro a'
                  refine Fin.cases ?_ (fun r ↦ ?_) a'
                  · change Fin.contractNth (l.succ.cast hcast) (· * ·)
                        (Fin.cons (g j₁) (x.tuple j₁)) ⟨0, by omega⟩ = g j₁
                    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; rfl
                  · change Fin.contractNth (l.succ.cast hcast) (· * ·)
                        (Fin.cons (g j₁) (x.tuple j₁)) (r.succ.cast hdi.symm) =
                      l.contractNth (· * ·) xi r
                    rcases lt_trichotomy r.val l.val with hlt | heq | hgt
                    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt]),
                        Fin.contractNth_apply_of_lt _ _ _ _ hlt]; rfl
                    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq]),
                        Fin.contractNth_apply_of_eq _ _ _ _ heq]; rfl
                    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt]),
                        Fin.contractNth_apply_of_gt _ _ _ _ hgt]; rfl
                have hdeg_self :
                    (updateBarIdx x j₁ hdi (l.contractNth (· * ·) xi)).deg j₁ = ni := by
                  simp [updateBarIdx_deg]
                have hcons_cast :
                    ∀ (b' : Fin ((updateBarIdx x j₁ hdi (l.contractNth (· * ·) xi)).deg j₁ + 1)),
                    Fin.cons (α := fun _ ↦ H) (g j₁) (l.contractNth (· * ·) xi)
                        (b'.cast (congrArg (· + 1) hdeg_self)) =
                      Fin.cons (α := fun _ ↦ H) (g j₁)
                        ((l.contractNth (· * ·) xi) ∘ Fin.cast hdeg_self) b' := by
                  intro b'; refine Fin.cases rfl (fun _ ↦ rfl) b'
                refine heq_of_eq ?_
                rw [updateBarIdx_tuple_self, consBarIdx_tuple_self, updateBarIdx_tuple_self]
                dsimp only [Function.comp_apply]
                refine (congrArg (Fin.contractNth (l.succ.cast hcast) (· * ·)
                    (Fin.cons (g j₁) (x.tuple j₁))) ?_).trans <|
                  (hl_eq _).trans (hcons_cast _)
                exact Fin.ext hav
              · have hlen : (updateBarIdx (consBarIdx x i (g i)) i (by simp [consBarIdx])
                    (Fin.contractNth (l.succ.cast hcast) (· * ·)
                      (Fin.cons (g i) (x.tuple i)))).deg j₁ =
                    (consBarIdx (updateBarIdx x i hdi (l.contractNth (· * ·) xi)) i
                      (g i)).deg j₁ := by
                  simp [updateBarIdx_deg, consBarIdx, Function.update_of_ne hji]
                refine Function.hfunext (congrArg Fin hlen) fun a b hab ↦ ?_
                have hav : a.val = b.val := fin_heq_val hlen hab
                refine heq_of_eq ?_
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
                simp only [consBarIdx, hji, ↓reduceDIte]
                rw [updateBarIdx_tuple_of_ne _ _ _ _ hji]
                exact congrArg (x.tuple j₁) (Fin.ext hav)
          rw [hsplit]
          abel
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      · exact hterm_eq
      · rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact hterm_lt j hlt
        · exact hterm_gt j hgt
  · -- `¬ ∀ j < i, x.deg j = 0`: both `P_i = 0`, `P_{i+1} = 0`, `si x = 0`, and `si (d x) = 0`!
    have hnot' : ¬ ∀ j : Fin p, j.val < i.val → x.deg j = 0 := fun h ↦
      hpre fun j hj ↦ h j (Fin.lt_def.1 hj)
    have hnot1 : ¬ ∀ j : Fin p, j.val < i.val + 1 → x.deg j = 0 := fun h ↦
      hnot' fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hP0 : prefixProj k H p m i.val x g = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hnot'
    have hP1 : prefixProj k H p m (i.val + 1) x g = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hnot1
    have hsi_x' : si (Finsupp.single x (MonoidAlgebra.single g 1)) = 0 :=
      hsi_x.trans (ite_eq_right_iff.2 fun h ↦ absurd h hpre)
    rw [hsi_x', map_zero, zero_add, hP0, hP1, sub_self]
    cases m with
    | zero => rfl
    | succ m' =>
      dsimp only
      -- Every `j : Fin p` in `d_j x` still fails `∀ l < i, deg l = 0` unless `j < i` is the UNIQUE
      -- nonzero coordinate `< i` and has `x.deg j = 1`!
      rw [map_free_single_mul_gen, tensorBarDiff_eq_sum_coord, rep_hom_sum_apply,
        mapRange_mulLeft_finset_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hdj : x.deg j with _ | nj
      · rw [coordBarDiff_single_zero k H p m' j x hdj, Finsupp.mapRange_zero, map_zero]
      · by_cases hkill : ∀ l : Fin p, l < i → Function.update x.deg j nj l = 0
        · -- Then `j < i`, `nj = 0`, and `d_j x` is `g_j * [1] - [1]` whose two terms have the SAME
          -- `h i = g i` and `fun l ↦ if l ≤ i then 1 else h l`, so they CANCEL!
          have hji : j < i := by
            by_contra hnj; apply hpre; intro l hl
            have hlj : l ≠ j := fun h ↦ hnj (h ▸ hl)
            have := hkill l hl; rwa [Function.update_of_ne hlj] at this
          have hnj0 : nj = 0 := by
            have := hkill j hji; rwa [Function.update_self] at this
          subst hnj0
          rw [coordBarDiff_single_succ k H p m' j x hdj, mapRange_mulLeft_smul,
            Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum, map_smul, map_add, map_sum,
            Fin.sum_univ_one]
          simp only [Finsupp.mapRange_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, Fin.val_zero, zero_add, pow_one,
            hsi_apply]
          have hupd_eq : updateBarIdx x j hdj (fun l ↦ (x.tuple j ∘ Fin.cast hdj.symm) l.succ) =
              updateBarIdx x j hdj (Fin.contractNth (0 : Fin 1) (· * ·)
                (x.tuple j ∘ Fin.cast hdj.symm)) := by
            refine (TensorBarIdx.ext_iff' _ _).2 ⟨rfl, ?_⟩
            refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
            obtain rfl : l₁ = l₂ := eq_of_heq hl
            by_cases hlj : l₁ = j
            · subst hlj; simp only [updateBarIdx_tuple_self]
              refine Function.hfunext rfl fun a _ _ ↦ Fin.elim0 (a.cast (by simp))
            · simp only [updateBarIdx_tuple_of_ne _ _ _ _ hlj]; rfl
          have hgi_eq : (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j
              ((x.tuple j ∘ Fin.cast hdj.symm) 0)) i = g i := by
            simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne hji.ne']
          have hfun_eq : (fun l : Fin p ↦
                if l ≤ i then 1 else (g * Pi.mulSingle (M := fun _ : Fin p ↦ H) j
                  ((x.tuple j ∘ Fin.cast hdj.symm) 0)) l) =
              fun l : Fin p ↦ if l ≤ i then 1 else g l := by
            funext l; by_cases hli : l ≤ i
            · simp [hli]
            · have hlj : l ≠ j := fun h ↦ hli (h ▸ hji.le)
              simp [hli, Pi.mul_apply, Pi.mulSingle_eq_of_ne hlj]
          rw [hupd_eq, hgi_eq, hfun_eq, one_smul, neg_one_smul, add_neg_cancel, smul_zero]
        · rw [coordBarDiff_single_succ k H p m' j x hdj, mapRange_mulLeft_smul,
            Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
            mapRange_mulLeft_finset_sum, map_smul, map_add, map_sum]
          simp only [Finsupp.mapRange_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, hsi_apply]
          have hneg : ¬ ∀ l : Fin p, l < i → Function.update x.deg j nj l = 0 := hkill
          simp [hneg]

theorem tensorBarHomotopy_zero (u : (free k (Fin p → H) (TensorBarIdx H p 0)).V) :
    (tensorBarDiff k H p 0).hom (tensorBarHomotopy k H p 0 u) =
      u - (tensorBarAug k H p).hom u •
        Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]; abel
  | single x m =>
    obtain rfl : x = emptyTensorBar H p := eq_emptyTensorBar x
    induction m using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, tensorBarHomotopy_single, map_sum]
      have htele : ∑ i : Fin p,
          (prefixProj k H p 0 i.val (emptyTensorBar H p) g -
            prefixProj k H p 0 (i.val + 1) (emptyTensorBar H p) g) =
          prefixProj k H p 0 0 (emptyTensorBar H p) g -
            prefixProj k H p 0 p (emptyTensorBar H p) g := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦
          prefixProj k H p 0 t (emptyTensorBar H p) g -
            prefixProj k H p 0 (t + 1) (emptyTensorBar H p) g) p]
        exact Finset.sum_range_sub' (fun t ↦ prefixProj k H p 0 t (emptyTensorBar H p) g) p
      have hsum_eq : ∑ i : Fin p, (tensorBarDiff k H p 0).hom
          (if ∀ j : Fin p, j < i → (emptyTensorBar H p).deg j = 0 then
            Finsupp.single (consBarIdx (emptyTensorBar H p) i (g i))
              (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else g j) 1)
          else 0) =
          prefixProj k H p 0 0 (emptyTensorBar H p) g -
            prefixProj k H p 0 p (emptyTensorBar H p) g := by
        rw [← htele]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := coord_s_step k H p 0 i (emptyTensorBar H p) g
        simpa [add_zero] using h
      have hP0 : prefixProj k H p 0 0 (emptyTensorBar H p) g =
          Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g 1) := by
        simp [prefixProj]
      have hPp : prefixProj k H p 0 p (emptyTensorBar H p) g =
          Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1) := by
        have hall : ∀ j : Fin p, j.val < p → (emptyTensorBar H p).deg j = 0 := fun _ _ ↦ rfl
        have hone : (fun j : Fin p ↦ if j.val < p then (1 : H) else g j) = 1 := by
          funext j; simp [j.isLt]
        rw [prefixProj, ite_eq_left_iff.2 fun h ↦ absurd hall h, hone]
      have haug : (tensorBarAug k H p).hom
          (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g 1)) = 1 := by
        have hs : Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g (1 : k)) =
            (free k (Fin p → H) (TensorBarIdx H p 0)).ρ g
              (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1)) := by
          simp [Rep.free, Representation.ofMulAction_single]
        rw [hs, Rep.hom_comm_apply]
        exact tensorBarAug_single_one k H p _
      rw [hsum_eq, hP0, hPp, haug, one_smul]
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, add_smul, h₁, h₂]; abel
    | smul _ _ hm =>
      rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, hm, smul_sub, smul_smul,
        smul_eq_mul]

theorem tensorBarHomotopy_succ (m : ℕ) (u : (free k (Fin p → H) (TensorBarIdx H p (m + 1))).V) :
    (tensorBarDiff k H p (m + 1)).hom (tensorBarHomotopy k H p (m + 1) u) +
      tensorBarHomotopy k H p m ((tensorBarDiff k H p m).hom u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    have := congrArg₂ (· + ·) h₁ h₂; rw [← this]; abel
  | single x a =>
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply]
      have hsplit_s : ∀ (n : ℕ) (v : (free k (Fin p → H) (TensorBarIdx H p n)).V),
          tensorBarHomotopy k H p n v =
            ∑ i : Fin p,
              (Finsupp.lsum k fun y : TensorBarIdx H p n ↦
                (Finsupp.lsum k fun h : Fin p → H ↦ LinearMap.toSpanSingleton k _
                  (if ∀ j : Fin p, j < i → y.deg j = 0 then
                    Finsupp.single (consBarIdx y i (h i))
                      (MonoidAlgebra.single (fun j ↦ if j ≤ i then 1 else h j) 1)
                  else 0)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v := by
        intro n v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
        | single y b =>
          induction b using MonoidAlgebra.induction_on with
          | of h => rw [MonoidAlgebra.of_apply, tensorBarHomotopy_single]; simp
          | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, Finset.sum_add_distrib]
          | smul _ _ hb =>
            rw [← Finsupp.smul_single, map_smul, hb, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      rw [hsplit_s (m + 1), map_sum, hsplit_s m, ← Finset.sum_add_distrib]
      have hsum_eq : ∑ i : Fin p,
          (prefixProj k H p (m + 1) i.val x g - prefixProj k H p (m + 1) (i.val + 1) x g) =
          prefixProj k H p (m + 1) 0 x g - prefixProj k H p (m + 1) p x g := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦
          prefixProj k H p (m + 1) t x g - prefixProj k H p (m + 1) (t + 1) x g) p]
        exact Finset.sum_range_sub' (fun t ↦ prefixProj k H p (m + 1) t x g) p
      rw [Finset.sum_congr rfl fun i _ ↦ coord_s_step k H p (m + 1) i x g, hsum_eq]
      have hP0 : prefixProj k H p (m + 1) 0 x g = Finsupp.single x (MonoidAlgebra.single g 1) := by
        simp [prefixProj]
      have hPp : prefixProj k H p (m + 1) p x g = 0 := by
        refine ite_eq_right_iff.2 fun hall ↦ ?_
        have h0 : ∑ j : Fin p, x.deg j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j j.isLt
        have hs := x.sum_deg; omega
      rw [hP0, hPp, sub_zero]
    | add _ _ h₁ h₂ =>
      simp only [Finsupp.single_add, map_add]
      have := congrArg₂ (· + ·) h₁ h₂; rw [← this]; abel
    | smul _ _ ha =>
      rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, ← smul_add, ha]

/-- The base tensor bar augmentation `B_•(H)^{⊗ p} ⟶ k[0]` is a quasi-isomorphism
(`\label{thm:sct-wrc-tensorbar-qiso}`). -/
theorem tensorBarAugToSingle₀_quasiIso : QuasiIso (tensorBarAugToSingle₀ k H p) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ _ (ModuleCat k))]
  let F := (forget₂ (Rep k (Fin p → H)) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℕ)
  let C₀ := F.obj (tensorBarComplex k H p)
  let M₀ := (forget₂ (Rep k (Fin p → H)) (ModuleCat k)).obj (Rep.trivial k (Fin p → H) k)
  let hhom : C₀ ⟶ (ChainComplex.single₀ (ModuleCat k)).obj M₀ :=
    F.map (tensorBarAugToSingle₀ k H p) ≫
      (HomologicalComplex.singleMapHomologicalComplex (forget₂ _ (ModuleCat k))
        (ComplexShape.down ℕ) 0).hom.app (Rep.trivial k (Fin p → H) k)
  have hhom0 : hhom.f 0 = (forget₂ _ (ModuleCat k)).map (tensorBarAug k H p) := by
    change (forget₂ _ (ModuleCat k)).map ((tensorBarAugToSingle₀ k H p).f 0) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact congrArg _ (ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _)
  let hsec : M₀ ⟶ C₀.X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (free k (Fin p → H) (TensorBarIdx H p 0)).V
      (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1)))
  let hinv : (ChainComplex.single₀ (ModuleCat k)).obj M₀ ⟶ C₀ :=
    (ChainComplex.fromSingle₀Equiv C₀ M₀).symm hsec
  let ht : ∀ i j, C₀.X i ⟶ C₀.X j := fun i j ↦
    if hij : i + 1 = j then
      ModuleCat.ofHom (-(tensorBarHomotopy k H p i)) ≫ eqToHom (by subst hij; rfl)
    else 0
  have hht (n : ℕ) : ht n (n + 1) = ModuleCat.ofHom (-(tensorBarHomotopy k H p n)) := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun u ↦ ?_
    dsimp only [ht]; rw [dite_eq_left rfl]; rfl
  have hd (n : ℕ) : C₀.d (n + 1) n = (forget₂ _ (ModuleCat k)).map (tensorBarDiff k H p n) :=
    congrArg (forget₂ (Rep k (Fin p → H)) (ModuleCat k)).map
      (ChainComplex.of_d (fun m ↦ free k (Fin p → H) (TensorBarIdx H p m))
        (tensorBarDiff k H p) n)
  let he : HomotopyEquiv C₀ ((ChainComplex.single₀ (ModuleCat k)).obj M₀) :=
    { hom := hhom
      inv := hinv
      homotopyHomInvId :=
        { hom := ht
          zero := fun i j h ↦ dite_eq_right_iff.mpr fun hij ↦ absurd hij h
          comm := fun i ↦ by
            cases i with
            | zero =>
              rw [dNext_eq_zero _ _ (by simp),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl), HomologicalComplex.comp_f,
                HomologicalComplex.id_f, zero_add, hhom0,
                show hinv.f 0 = hsec from ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _,
                hht 0, hd 0]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (Fin p → H) (TensorBarIdx H p 0)).V) ↦ ?_
              change ((tensorBarAug k H p).hom u : k) •
                  Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1) =
                (tensorBarDiff k H p 0).hom ((-(tensorBarHomotopy k H p 0)) u) + u
              rw [LinearMap.neg_apply, map_neg, tensorBarHomotopy_zero]; abel
            | succ d =>
              rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (d + 1) d from rfl),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel (d + 2) (d + 1) from rfl),
                HomologicalComplex.comp_f, HomologicalComplex.id_f,
                show hinv.f (d + 1) = 0 from ChainComplex.fromSingle₀Equiv_symm_apply_f_succ _ d,
                comp_zero, hht d, hht (d + 1), hd d, hd (d + 1)]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (Fin p → H) (TensorBarIdx H p (d + 1))).V) ↦ ?_
              have hab := tensorBarHomotopy_succ k H p d u
              change (0 : (free k (Fin p → H) (TensorBarIdx H p (d + 1))).V) =
                (-(tensorBarHomotopy k H p d)) ((tensorBarDiff k H p d).hom u) +
                (tensorBarDiff k H p (d + 1)).hom ((-(tensorBarHomotopy k H p (d + 1))) u) + u
              simp only [LinearMap.neg_apply, map_neg]
              have hre : -(tensorBarHomotopy k H p d) ((tensorBarDiff k H p d).hom u) +
                  -(tensorBarDiff k H p (d + 1)).hom (tensorBarHomotopy k H p (d + 1) u) + u =
                  u - ((tensorBarDiff k H p (d + 1)).hom (tensorBarHomotopy k H p (d + 1) u) +
                    tensorBarHomotopy k H p d ((tensorBarDiff k H p d).hom u)) := by abel
              rw [hre, hab, sub_self] }
      homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun i ↦ by
        cases i with
        | zero =>
          refine (HomologicalComplex.comp_f _ _ 0).trans ((congrArg₂ (· ≫ ·)
            (ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _) hhom0).trans ?_)
          refine ConcreteCategory.hom_ext _ _ fun (x : k) ↦ ?_
          change (tensorBarAug k H p).hom (LinearMap.toSpanSingleton k _ _ x) = x
          rw [LinearMap.toSpanSingleton_apply, map_smul, tensorBarAug_single_one]; simp
        | succ d =>
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _) }
  exact quasiIso_of_comp_right (hφφ' := he.quasiIso_hom)

/-- Projective resolution `B_•(H)^{⊗ p}` of `Rep.trivial k (Fin p → H) k`
(`\label{thm:sct-wth-tensorbar-res}`). -/
@[expose] def tensorBarResolution : ProjectiveResolution (Rep.trivial k (Fin p → H) k) where
  complex := tensorBarComplex k H p
  projective m := (inferInstance : Projective (free k (Fin p → H) (TensorBarIdx H p m)))
  π := tensorBarAugToSingle₀ k H p
  quasiIso := tensorBarAugToSingle₀_quasiIso k H p

@[simp] theorem tensorBarResolution_π_f_zero :
    (tensorBarResolution k H p).π.f 0 = tensorBarAug k H p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem tensorBarResolution_complex_d (m : ℕ) :
    (tensorBarResolution k H p).complex.d (m + 1) m = tensorBarDiff k H p m :=
  ChainComplex.of_d (fun n ↦ free k (Fin p → H) (TensorBarIdx H p n)) (tensorBarDiff k H p) m

end TensorBarHomotopy

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathTensorHomotopy`:
1. `tensorBarResolution (ZMod 2) (Cyc 2) 2` has augmentation `tensorBarAug`;
2. `tensorBarHomotopy_zero` kills `tensorBarAug`-kernel on `emptyTensorBar`. -/
theorem ground_and_sharpness_wreathTensorHomotopy :
    (tensorBarResolution (ZMod 2) (Cyc 2) 2).π.f 0 = tensorBarAug (ZMod 2) (Cyc 2) 2 ∧
      (tensorBarDiff (ZMod 2) (Cyc 2) 2 0).hom
        (tensorBarHomotopy (ZMod 2) (Cyc 2) 2 0
          (Finsupp.single (emptyTensorBar (Cyc 2) 2) (MonoidAlgebra.single 1 1))) = 0 := by
  refine ⟨tensorBarResolution_π_f_zero _ _ _, ?_⟩
  rw [tensorBarHomotopy_zero, tensorBarAug_single_one]
  simp

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy
