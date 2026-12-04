/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multi-Factor Alexander–Whitney Comparison `B_•(H^p) ⟶ B_•(H)^{⊗ p}`

Constructs the explicit `p`-fold Alexander–Whitney chain map
`barToTensorBar : (Rep.barResolution k (Fin p → H)).complex ⟶ (tensorBarResolution k H p).complex`
covering `𝟙 k`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorAw

section AlexanderWhitney

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ)

/-- Canonical `Fintype` instance on `p`-tuples of natural numbers summing to `d`. -/
@[instance_reducible] def degTupleFintype (p d : ℕ) :
    Fintype {a : Fin p → ℕ // ∑ i : Fin p, a i = d} :=
  Fintype.ofInjective
    (fun a : {a : Fin p → ℕ // ∑ i : Fin p, a i = d} ↦ fun i : Fin p ↦
      (⟨a.1 i, by
        have hle : a.1 i ≤ ∑ j : Fin p, a.1 j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have ha := a.2; omega⟩ : Fin (d + 1)))
    fun a b hab ↦ Subtype.ext <| funext fun i ↦ by
      have h := congrFun hab i
      exact congrArg Fin.val h

attribute [local instance] degTupleFintype

private lemma degPrefix_add_le {p : ℕ} (a : Fin p → ℕ) (i : Fin p) :
    degPrefix a i + a i ≤ ∑ l : Fin p, a l := by
  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
  simp_rw [degPrefix_eq_sum]
  rw [add_comm, ← Finset.sum_insert hmem]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma zSign_cast_eq (n : ℕ) : (zSign n : k) = (-1 : k) ^ n := by
  induction n with
  | zero => simp [zSign_zero]
  | succ n ih => rw [zSign_succ, Int.cast_neg, ih, pow_succ, mul_neg_one]

/-- Degree-`d` Alexander–Whitney map `B_d(H^p) ⟶ (B_•(H)^{⊗ p})_d`. -/
def barToTensorBarF (d : ℕ) :
    free k (Fin p → H) (Fin d → Fin p → H) ⟶ free k (Fin p → H) (TensorBarIdx H p d) :=
  freeLift k (Fin p → H) _ fun v ↦
    ∑ a : {a : Fin p → ℕ // ∑ i : Fin p, a i = d},
      Finsupp.single
        ({ deg := a.1
           sum_deg := a.2
           tuple := fun i j ↦
             v ⟨degPrefix a.1 i + j.val, by
               have hle := degPrefix_add_le a.1 i; have h2 := a.2; omega⟩ i } : TensorBarIdx H p d)
        (MonoidAlgebra.single (fun i ↦ prefixProd (degPrefix a.1 i) (fun l ↦ v l i)) 1)

theorem barToTensorBarF_single (d : ℕ) (v : Fin d → Fin p → H) :
    (barToTensorBarF k H p d).hom (Finsupp.single v (MonoidAlgebra.single 1 1)) =
      ∑ a : {a : Fin p → ℕ // ∑ i : Fin p, a i = d},
        Finsupp.single
          ({ deg := a.1
             sum_deg := a.2
             tuple := fun i j ↦
               v ⟨degPrefix a.1 i + j.val, by
                 have hle := degPrefix_add_le a.1 i; omega⟩ i } : TensorBarIdx H p d)
          (MonoidAlgebra.single (fun i ↦ prefixProd (degPrefix a.1 i) (fun l ↦ v l i)) 1) := by
  simp [barToTensorBarF]

/-- Chain-map property of `barToTensorBarF`: `barToTensorBarF (d+1) ≫ tensorBarDiff d =
barComplex.d d ≫ barToTensorBarF d` (`\label{thm:sct-wrc-aw}`). -/
private lemma prefixProd_contractNth_of_lt' {r m : ℕ} (hm : m ≤ r) (j : Fin (r + 1))
    (hj : j.val < m) (v : Fin (r + 1) → H) :
    prefixProd m (Fin.contractNth j (· * ·) v) = prefixProd (m + 1) v := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · rw [prefixProd_succ_of_lt hm, ih (Nat.le_of_lt hm) hlt,
        prefixProd_succ_of_lt (Nat.succ_lt_succ hm)]
      exact congrArg _ (Fin.contractNth_apply_of_gt j (· * ·) v ⟨m, hm⟩ hlt)
    · rw [prefixProd_succ_of_lt hm, prefixProd_succ_of_lt (Nat.succ_lt_succ hm),
        prefixProd_succ_of_lt (Nat.lt_succ_of_lt hm), mul_assoc]
      exact congrArg₂ (· * ·)
        (prefixProd_congr (Nat.le_of_lt hm) (Nat.le_of_lt (Nat.lt_succ_of_lt hm))
          fun l hl₁ _ hl ↦ Fin.contractNth_apply_of_lt j (· * ·) v ⟨l, hl₁⟩ (heq ▸ hl))
        (Fin.contractNth_apply_of_eq j (· * ·) v ⟨m, hm⟩ heq.symm)

private lemma prefixProd_contractNth_of_ge' {r m : ℕ} (hm : m ≤ r) (j : Fin (r + 1))
    (hj : m ≤ j.val) (v : Fin (r + 1) → H) :
    prefixProd m (Fin.contractNth j (· * ·) v) = prefixProd m v :=
  prefixProd_congr hm (Nat.le_succ_of_le hm) fun l hl₁ _ hl ↦
    Fin.contractNth_apply_of_lt j (· * ·) v ⟨l, hl₁⟩ (Nat.lt_of_lt_of_le hl hj)

theorem barToTensorBarF_comm (d : ℕ) :
    barToTensorBarF k H p (d + 1) ≫ tensorBarDiff k H p d =
      Rep.barComplex.d k (Fin p → H) d ≫ barToTensorBarF k H p d := by
  refine free_ext _ _ _ _ _ fun v ↦ ?_
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, barToTensorBarF_single, Rep.barComplex.d_single,
    map_sum, map_add, map_sum]
  -- Canonical AW block term for `b : {b : Fin p → ℕ // ∑ b = d}` and `u : Fin d → Fin p → H`
  let awCell (u : Fin d → Fin p → H) (b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}) :
      TensorBarIdx H p d :=
    { deg := b.1
      sum_deg := b.2
      tuple := fun i l ↦
        u ⟨degPrefix b.1 i + l.val, by
          have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩ i }
  let bdyAt (b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}) (t : ℕ) :
      free k (Fin p → H) (TensorBarIdx H p d) :=
    Finsupp.single
      ({ deg := b.1
         sum_deg := b.2
         tuple := fun r l ↦
           v ⟨(if r.val < t then degPrefix b.1 r else degPrefix b.1 r + 1) + l.val, by
             have hle := degPrefix_add_le b.1 r; have h2 := b.2; split_ifs <;> omega⟩ r } :
          TensorBarIdx H p d)
      (MonoidAlgebra.single
        (fun r ↦ prefixProd (if r.val < t then degPrefix b.1 r else degPrefix b.1 r + 1)
          (fun l ↦ v l r)) 1)
  let cTerm (b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}) (j : Fin (d + 1)) :
      free k (Fin p → H) (TensorBarIdx H p d) :=
    (-1 : k) ^ (j.val + 1) •
      Finsupp.single (awCell (j.contractNth (· * ·) v) b)
        (MonoidAlgebra.single (fun r ↦ prefixProd (degPrefix b.1 r)
          (fun l ↦ (j.contractNth (· * ·) v) l r)) 1)
  -- Rewrite LHS by swapping `∑ a` and `∑ i`, reindexing `(a, i)` (with `a i ≥ 1`) by `(b, i)` via
  -- `a = Function.update b i (b i + 1)`!
  have hLHS : ∑ a : {a : Fin p → ℕ // ∑ i : Fin p, a i = d + 1},
      (tensorBarDiff k H p d).hom
        (Finsupp.single
          ({ deg := a.1
             sum_deg := a.2
             tuple := fun i j ↦
               v ⟨degPrefix a.1 i + j.val, by
                 have hle := degPrefix_add_le a.1 i
                 have h2 := a.2; omega⟩ i } : TensorBarIdx H p (d + 1))
          (MonoidAlgebra.single (fun i ↦ prefixProd (degPrefix a.1 i) (fun l ↦ v l i)) 1)) =
      ∑ b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d},
        (∑ i : Fin p,
          ((zSign (degPrefix b.1 i) : k) • bdyAt b i.val +
           (∑ l : Fin (b.1 i), cTerm b ⟨degPrefix b.1 i + l.val, by
             have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩) +
           (-(zSign (degPrefix b.1 i + b.1 i) : k)) • bdyAt b (i.val + 1))) := by
    have hswap : ∀ a : {a : Fin p → ℕ // ∑ i : Fin p, a i = d + 1},
        (tensorBarDiff k H p d).hom
          (Finsupp.single
            ({ deg := a.1
               sum_deg := a.2
               tuple := fun i j ↦
                 v ⟨degPrefix a.1 i + j.val, by
                   have hle := degPrefix_add_le a.1 i; have h2 := a.2; omega⟩ i } :
              TensorBarIdx H p (d + 1))
            (MonoidAlgebra.single (fun i ↦ prefixProd (degPrefix a.1 i) (fun l ↦ v l i)) 1)) =
        ∑ i : Fin p, ((coordBarDiff k H p d i).hom
          (Finsupp.single
            ({ deg := a.1
               sum_deg := a.2
               tuple := fun i j ↦
                 v ⟨degPrefix a.1 i + j.val, by
                   have hle := degPrefix_add_le a.1 i; have h2 := a.2; omega⟩ i } :
              TensorBarIdx H p (d + 1))
            (MonoidAlgebra.single 1 1))).mapRange
          (MonoidAlgebra.single (fun i ↦ prefixProd (degPrefix a.1 i) (fun l ↦ v l i)) 1 * ·)
          (mul_zero _) := fun a ↦ by
      rw [map_free_single_mul_gen, tensorBarDiff_eq_sum_coord, rep_hom_sum_apply,
        mapRange_mulLeft_finset_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ hswap a, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let inc (b : {b : Fin p → ℕ // ∑ l : Fin p, b l = d}) :
        {a : Fin p → ℕ // ∑ l : Fin p, a l = d + 1} :=
      ⟨Function.update b.1 i (b.1 i + 1), by
        have h1 := Finset.add_sum_erase _ b.1 (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase _ (Function.update b.1 i (b.1 i + 1)) (Finset.mem_univ i)
        rw [Function.update_self] at h2
        have hrest : ∑ j ∈ Finset.univ.erase i, Function.update b.1 i (b.1 i + 1) j =
            ∑ j ∈ Finset.univ.erase i, b.1 j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _
        rw [hrest] at h2; have hb := b.2; omega⟩
    let dec (a : {a : Fin p → ℕ // ∑ l : Fin p, a l = d + 1}) (h : 0 < a.1 i) :
        {b : Fin p → ℕ // ∑ l : Fin p, b l = d} :=
      ⟨Function.update a.1 i (a.1 i - 1), by
        have h1 := Finset.add_sum_erase _ a.1 (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase _ (Function.update a.1 i (a.1 i - 1)) (Finset.mem_univ i)
        rw [Function.update_self] at h2
        have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a.1 i (a.1 i - 1) j =
            ∑ j ∈ Finset.univ.erase i, a.1 j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _
        rw [hrest] at h2; have ha := a.2; omega⟩
    rw [← Finset.sum_subset
      (Finset.filter_subset
        (fun a : {a : Fin p → ℕ // ∑ l : Fin p, a l = d + 1} ↦ 0 < a.1 i) Finset.univ)
      (fun a _ ha ↦ by
        have h0 : a.1 i = 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; omega
        rw [coordBarDiff_single_zero k H p d i _ h0, Finsupp.mapRange_zero])]
    refine Finset.sum_nbij'
      (fun a ↦ if h : 0 < a.1 i then dec a h else
        ⟨Function.update (fun _ ↦ 0) i d, by
          rw [Finset.sum_update_of_mem (Finset.mem_univ i)]; simp⟩)
      inc
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [inc]⟩)
      (fun a ha ↦ ?_)
      (fun b _ ↦ ?_)
      (fun a ha ↦ ?_)
    · have hpos : 0 < a.1 i := (Finset.mem_filter.1 ha).2
      simp only [hpos, ↓reduceDIte]
      apply Subtype.ext; funext l
      by_cases hli : l = i
      · subst hli; simp [inc, dec]; omega
      · simp [inc, dec, hli]
    · have hpos : 0 < (inc b).1 i := by simp [inc]
      simp only [hpos, ↓reduceDIte]
      apply Subtype.ext; funext l
      by_cases hli : l = i
      · subst hli; simp [inc, dec]
      · simp [inc, dec, hli]
    · have hpos : 0 < a.1 i := (Finset.mem_filter.1 ha).2
      have hdite : (if h : 0 < a.1 i then dec a h else
          ⟨Function.update (fun _ ↦ 0) i d, by
            rw [Finset.sum_update_of_mem (Finset.mem_univ i)]; simp⟩) = dec a hpos :=
        dite_eq_left_of_eq_true (eq_true hpos)
      rw [hdite]
      set b := dec a hpos
      have ha_eq : a.1 = Function.update b.1 i (b.1 i + 1) := by
        funext l; by_cases hli : l = i
        · subst hli; simp [b, dec]; omega
        · simp [b, dec, hli]
      have hbi : a.1 i = b.1 i + 1 := by simp [b, dec]; omega
      have hdp_le : ∀ r : Fin p, r ≤ i → degPrefix a.1 r = degPrefix b.1 r := fun r hr ↦ by
        rw [ha_eq]; exact degPrefix_update_of_le b.1 hr _
      have hdp_gt : ∀ r : Fin p, i < r → degPrefix a.1 r = degPrefix b.1 r + 1 := fun r hr ↦ by
        rw [ha_eq]; have h := degPrefix_update_of_lt b.1 hr (b.1 i + 1); omega
      rw [coordBarDiff_single_succ k H p d i _ hbi, mapRange_mulLeft_smul,
        Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
        mapRange_mulLeft_finset_sum, Fin.sum_univ_castSucc, hdp_le i le_rfl]
      simp only [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, smul_add, Finset.smul_sum]
      rw [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · -- `0`-th face = `(zSign (degPrefix b.1 i) : k) • bdyAt b i.val`
        congr 1
        refine congrArg₂ Finsupp.single ?_ ?_
        · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
            funext r; by_cases hri : r = i
            · subst hri; simp [updateBarIdx_deg, b, dec]
            · simp [updateBarIdx_deg, b, dec, hri], ?_⟩
          refine Function.hfunext rfl fun r₁ r₂ hr ↦ ?_
          obtain rfl : r₁ = r₂ := eq_of_heq hr
          by_cases hri : r₁ = i
          · subst hri
            simp only [updateBarIdx_tuple_self]
            have hlen : Function.update a.1 r₁ (b.1 r₁) r₁ = b.1 r₁ := by simp [b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun l₁ l₂ hl ↦ ?_
            have hlv : l₁.val = l₂.val := fin_heq_val hlen hl
            have hni : ¬ r₁.val < r₁.val := lt_irrefl _
            simp only [hni, ↓reduceIte, Function.comp_apply, hdp_le r₁ le_rfl]
            exact heq_of_eq (congrArg (fun idx ↦ v idx r₁)
              (Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, hlv]; omega)))
          · simp only [updateBarIdx_tuple_of_ne _ _ _ _ hri]
            have hlen : Function.update a.1 i (b.1 i) r₁ = b.1 r₁ := by
              simp [Function.update_of_ne hri, b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun l₁ l₂ hl ↦ ?_
            have hlv : l₁.val = l₂.val := fin_heq_val hlen hl
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · have hltv : r₁.val < i.val := Fin.lt_def.1 hlt
              simp only [hltv, ↓reduceIte, hdp_le r₁ hlt.le]
              exact heq_of_eq (congrArg (fun idx ↦ v idx r₁)
                (Fin.ext (by simp only [Fin.val_cast, hlv])))
            · have hngtv : ¬ r₁.val < i.val := by have := Fin.lt_def.1 hgt; omega
              simp only [hngtv, ↓reduceIte, hdp_gt r₁ hgt]
              exact heq_of_eq (congrArg (fun idx ↦ v idx r₁)
                (Fin.ext (by simp only [Fin.val_cast, hlv])))
        · congr 1; funext r
          by_cases hri : r = i
          · subst hri
            have hni : ¬ r.val < r.val := lt_irrefl _
            simp only [Pi.mul_apply, Pi.mulSingle_eq_same, hni, ↓reduceIte, hdp_le r le_rfl,
              Function.comp_apply, Fin.val_cast, Fin.val_zero, add_zero]
            have hlt : degPrefix b.1 r < d + 1 := by
              have hle := degPrefix_add_le b.1 r; have h2 := b.2; omega
            rw [← prefixProd_succ_of_lt hlt]
          · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hri, mul_one]
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · have hltv : r.val < i.val := Fin.lt_def.1 hlt
              simp only [hltv, ↓reduceIte, hdp_le r hlt.le]
            · have hngtv : ¬ r.val < i.val := by have := Fin.lt_def.1 hgt; omega
              simp only [hngtv, ↓reduceIte, hdp_gt r hgt]
      · -- interior contractions `l : Fin (b.1 i)` = `cTerm b (degPrefix b.1 i + l)`
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [cTerm]
        rw [show MonoidAlgebra.single _ ((-1 : k) ^ (l.castSucc.val + 1)) =
            (-1 : k) ^ (l.val + 1) • MonoidAlgebra.single _ (1 : k) by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl,
          ← Finsupp.smul_single, smul_smul]
        have hsign_eq : (zSign (degPrefix b.1 i) : k) * (-1 : k) ^ (l.val + 1) =
            (-1 : k) ^ (degPrefix b.1 i + l.val + 1) := by
          rw [zSign_cast_eq, ← pow_add, add_assoc]
        rw [hsign_eq]; congr 1
        let idx : Fin (d + 1) := ⟨degPrefix b.1 i + l.val, by
          have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩
        refine congrArg₂ Finsupp.single ?_ ?_
        · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
            funext r; by_cases hri : r = i
            · subst hri; simp [updateBarIdx_deg, b, dec, awCell]
            · simp [updateBarIdx_deg, b, dec, awCell, hri], ?_⟩
          refine Function.hfunext rfl fun r₁ r₂ hr ↦ ?_
          obtain rfl : r₁ = r₂ := eq_of_heq hr
          by_cases hri : r₁ = i
          · subst hri; simp only [updateBarIdx_tuple_self, awCell]
            have hlen : Function.update a.1 r₁ (b.1 r₁) r₁ = b.1 r₁ := by simp [b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun t₁ t₂ ht ↦ ?_
            have htv : t₁.val = t₂.val := fin_heq_val hlen ht
            refine heq_of_eq ?_
            simp only [Function.comp_apply]
            rcases lt_trichotomy t₂.val l.val with h1 | h2 | h3
            · rw [Fin.contractNth_apply_of_lt l.castSucc _ _ _
                  (by simp only [Fin.val_cast, Fin.val_castSucc, htv]; exact h1),
                Fin.contractNth_apply_of_lt idx _ _ _ (by dsimp [idx]; omega)]
              dsimp only [Function.comp_apply]
              exact congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_le r₁ le_rfl, htv]))
            · rw [Fin.contractNth_apply_of_eq l.castSucc _ _ _
                  (by simp only [Fin.val_cast, Fin.val_castSucc, htv]; exact h2),
                Fin.contractNth_apply_of_eq idx _ _ _ (by dsimp [idx]; omega), Pi.mul_apply]
              dsimp only [Function.comp_apply]
              exact congrArg₂ (· * ·)
                (congrArg (fun m ↦ v m r₁)
                  (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_le r₁ le_rfl, htv])))
                (congrArg (fun m ↦ v m r₁)
                  (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_le r₁ le_rfl, htv]; omega)))
            · rw [Fin.contractNth_apply_of_gt l.castSucc _ _ _
                  (by simp only [Fin.val_cast, Fin.val_castSucc, htv]; exact h3),
                Fin.contractNth_apply_of_gt idx _ _ _ (by dsimp [idx]; omega)]
              dsimp only [Function.comp_apply]
              exact congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_le r₁ le_rfl, htv]; omega))
          · simp only [updateBarIdx_tuple_of_ne _ _ _ _ hri, awCell]
            have hlen : Function.update a.1 i (b.1 i) r₁ = b.1 r₁ := by
              simp [Function.update_of_ne hri, b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun t₁ t₂ ht ↦ ?_
            have htv : t₁.val = t₂.val := fin_heq_val hlen ht
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · have hlt' : degPrefix b.1 r₁ + t₂.val < degPrefix b.1 i + l.val := by
                have hle : degPrefix b.1 r₁ + b.1 r₁ ≤ degPrefix b.1 i := by
                  simp_rw [degPrefix_eq_sum]
                  have hmem : r₁ ∉ Finset.univ.filter (· < r₁) := by simp
                  rw [add_comm, ← Finset.sum_insert hmem]
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
                  intro s hs; rw [Finset.mem_insert, Finset.mem_filter] at hs
                  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  rcases hs with rfl | hs
                  · exact hlt
                  · exact lt_trans hs.2 hlt
                omega
              rw [Fin.contractNth_apply_of_lt idx _ _ _ (by dsimp [idx]; omega)]
              exact heq_of_eq (congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_le r₁ hlt.le, htv])))
            · have hgt' : degPrefix b.1 i + l.val < degPrefix b.1 r₁ + t₂.val := by
                have hle : degPrefix b.1 i + b.1 i ≤ degPrefix b.1 r₁ := by
                  simp_rw [degPrefix_eq_sum]
                  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
                  rw [add_comm, ← Finset.sum_insert hmem]
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
                  intro s hs; rw [Finset.mem_insert, Finset.mem_filter] at hs
                  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  rcases hs with rfl | hs
                  · exact hgt
                  · exact lt_trans hs.2 hgt
                omega
              rw [Fin.contractNth_apply_of_gt idx _ _ _ (by dsimp [idx]; omega)]
              exact heq_of_eq (congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [hdp_gt r₁ hgt, htv]; omega)))
        · congr 1; funext r
          have hcomp_r : (fun t : Fin d ↦ (idx.contractNth (· * ·) v) t r) =
              idx.contractNth (· * ·) (fun t ↦ v t r) := by
            funext t
            rcases lt_trichotomy t.val idx.val with h1 | h2 | h3
            · rw [Fin.contractNth_apply_of_lt _ _ _ _ h1, Fin.contractNth_apply_of_lt _ _ _ _ h1]
            · rw [Fin.contractNth_apply_of_eq _ _ _ _ h2,
                Fin.contractNth_apply_of_eq _ _ _ _ h2]; rfl
            · rw [Fin.contractNth_apply_of_gt _ _ _ _ h3, Fin.contractNth_apply_of_gt _ _ _ _ h3]
          rw [hcomp_r]
          rcases le_or_gt r i with hle | hgt
          · have hge : degPrefix b.1 r ≤ idx.val := by
              have hmono : degPrefix b.1 r ≤ degPrefix b.1 i := by
                simp_rw [degPrefix_eq_sum]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
                intro s hs; rw [Finset.mem_filter] at hs ⊢
                exact ⟨Finset.mem_univ _, lt_of_lt_of_le hs.2 hle⟩
              dsimp [idx]; omega
            rw [hdp_le r hle, prefixProd_contractNth_of_ge' H (by
              have := b.2
              have : degPrefix b.1 r ≤ ∑ j : Fin p, b.1 j :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega) idx hge]
          · have hlt_i : idx.val < degPrefix b.1 r := by
              have hle : degPrefix b.1 i + b.1 i ≤ degPrefix b.1 r := by
                simp_rw [degPrefix_eq_sum]
                have hmem : i ∉ Finset.univ.filter (· < i) := by simp
                rw [add_comm, ← Finset.sum_insert hmem]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
                intro s hs; rw [Finset.mem_insert, Finset.mem_filter] at hs
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                rcases hs with rfl | hs
                · exact hgt
                · exact lt_trans hs.2 hgt
              dsimp [idx]; omega
            rw [hdp_gt r hgt, prefixProd_contractNth_of_lt' H (by
              have := b.2
              have : degPrefix b.1 r ≤ ∑ j : Fin p, b.1 j :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              omega) idx hlt_i]
      · -- last face `Fin.last (b.1 i)` gives `-(zSign (degPrefix b.1 i + b.1 i) : k) • bdyAt`
        rw [show MonoidAlgebra.single _ ((-1 : k) ^ ((Fin.last (b.1 i)).val + 1)) =
            (-1 : k) ^ (b.1 i + 1) • MonoidAlgebra.single _ (1 : k) by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, Fin.val_last],
          ← Finsupp.smul_single, smul_smul]
        have hsign_eq : (zSign (degPrefix b.1 i) : k) * (-1 : k) ^ (b.1 i + 1) =
            -(zSign (degPrefix b.1 i + b.1 i) : k) := by
          rw [zSign_cast_eq, zSign_cast_eq, pow_succ, mul_neg_one, mul_neg, ← pow_add]
        rw [hsign_eq]; congr 1
        refine congrArg₂ Finsupp.single ?_ ?_
        · refine (TensorBarIdx.ext_iff' _ _).2 ⟨by
            funext r; by_cases hri : r = i
            · subst hri; simp [updateBarIdx_deg, b, dec]
            · simp [updateBarIdx_deg, b, dec, hri], ?_⟩
          refine Function.hfunext rfl fun r₁ r₂ hr ↦ ?_
          obtain rfl : r₁ = r₂ := eq_of_heq hr
          by_cases hri : r₁ = i
          · subst hri
            simp only [updateBarIdx_tuple_self]
            have hlen : Function.update a.1 r₁ (b.1 r₁) r₁ = b.1 r₁ := by simp [b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun t₁ t₂ ht ↦ ?_
            have htv : t₁.val = t₂.val := fin_heq_val hlen ht
            refine heq_of_eq ?_
            simp only [Function.comp_apply]
            rw [Fin.contractNth_apply_of_lt (Fin.last (b.1 r₁)) _ _ _
              (by simp only [Fin.val_cast, Fin.val_last, htv]; exact t₂.isLt)]
            simp only [Nat.lt_succ_self, ↓reduceIte, hdp_le r₁ le_rfl]
            exact congrArg (fun m ↦ v m r₁) (Fin.ext (by dsimp only [Fin.cast]; simp [b, htv]))
          · simp only [updateBarIdx_tuple_of_ne _ _ _ _ hri]
            have hlen : Function.update a.1 i (b.1 i) r₁ = b.1 r₁ := by
              simp [Function.update_of_ne hri, b, dec]
            refine Function.hfunext (congrArg Fin hlen) fun t₁ t₂ ht ↦ ?_
            have htv : t₁.val = t₂.val := fin_heq_val hlen ht
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · have hltv : r₁.val < i.val + 1 := Nat.lt_succ_of_lt (Fin.lt_def.1 hlt)
              simp only [hltv, ↓reduceIte, hdp_le r₁ hlt.le]
              exact heq_of_eq (congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [b, htv])))
            · have hngtv : ¬ r₁.val < i.val + 1 := by have := Fin.lt_def.1 hgt; omega
              simp only [hngtv, ↓reduceIte, hdp_gt r₁ hgt]
              exact heq_of_eq (congrArg (fun m ↦ v m r₁)
                (Fin.ext (by dsimp only [Fin.cast]; simp [b, htv])))
        · congr 1; funext r
          rcases le_or_gt r i with hle | hgt
          · have hltv : r.val < i.val + 1 := Nat.lt_succ_of_le (Fin.le_def.1 hle)
            simp only [hltv, ↓reduceIte, hdp_le r hle]
          · have hngtv : ¬ r.val < i.val + 1 := by have := Fin.lt_def.1 hgt; omega
            simp only [hngtv, ↓reduceIte, hdp_gt r hgt]
  -- Simplify each inner `∑ i : Fin p` on LHS by telescoping `bdyAt b i - bdyAt b (i + 1)`!
  have hRHS : (barToTensorBarF k H p d).hom
        (Finsupp.single (fun i ↦ v i.succ) (MonoidAlgebra.single (v 0) 1)) +
      ∑ j : Fin (d + 1), (barToTensorBarF k H p d).hom
        (Finsupp.single (j.contractNth (· * ·) v)
          (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
      ∑ b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d},
        (bdyAt b 0 + ∑ j : Fin (d + 1), cTerm b j) := by
    have hR0 : (barToTensorBarF k H p d).hom
        (Finsupp.single (fun i ↦ v i.succ) (MonoidAlgebra.single (v 0) 1)) =
        ∑ b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}, bdyAt b 0 := by
      rw [map_free_single_mul_gen, barToTensorBarF_single, mapRange_mulLeft_finset_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, one_mul]
      dsimp only [bdyAt]
      refine congrArg₂ Finsupp.single ?_ ?_
      · refine (TensorBarIdx.ext_iff' _ _).2 ⟨rfl, ?_⟩
        refine Function.hfunext rfl fun r₁ r₂ hr ↦ ?_
        obtain rfl : r₁ = r₂ := eq_of_heq hr
        refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
        obtain rfl : l₁ = l₂ := eq_of_heq hl
        have hnot0 : ¬ r₁.val < 0 := Nat.not_lt_zero _
        simp only [hnot0, ↓reduceIte]
        exact heq_of_eq (congrArg (fun idx ↦ v idx r₁) (Fin.ext (by dsimp; omega)))
      · congr 1; funext r
        have hnot0 : ¬ r.val < 0 := Nat.not_lt_zero _
        simp only [Pi.mul_apply, hnot0, ↓reduceIte]
        have hle : degPrefix b.1 r ≤ d := by
          have := b.2; have : degPrefix b.1 r ≤ ∑ j : Fin p, b.1 j :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          omega
        exact (prefixProd_succ_eq_mul_tail hle (fun l ↦ v l r)).symm
    have hRj : ∑ j : Fin (d + 1), (barToTensorBarF k H p d).hom
          (Finsupp.single (j.contractNth (· * ·) v)
            (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
        ∑ b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}, ∑ j : Fin (d + 1), cTerm b j := by
      have hstep (j : Fin (d + 1)) : (barToTensorBarF k H p d).hom
          (Finsupp.single (j.contractNth (· * ·) v)
            (MonoidAlgebra.single 1 ((-1 : k) ^ (j.val + 1)))) =
          ∑ b : {b : Fin p → ℕ // ∑ i : Fin p, b i = d}, cTerm b j := by
        have hs : Finsupp.single (j.contractNth (· * ·) v)
              (MonoidAlgebra.single (1 : Fin p → H) ((-1 : k) ^ (j.val + 1))) =
            (-1 : k) ^ (j.val + 1) • Finsupp.single (j.contractNth (· * ·) v)
              (MonoidAlgebra.single 1 1) := by
          rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, barToTensorBarF_single, Finset.smul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_comm]
    rw [hR0, hRj, ← Finset.sum_add_distrib]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  -- Telescope boundary terms and combine interior blocks + `cTerm b (Fin.last d)`!
  have hbdy_p : bdyAt b p =
      Finsupp.single (awCell ((Fin.last d).contractNth (· * ·) v) b)
        (MonoidAlgebra.single (fun r ↦ prefixProd (degPrefix b.1 r)
          (fun l ↦ ((Fin.last d).contractNth (· * ·) v) l r)) 1) := by
    dsimp only [bdyAt, awCell]
    refine congrArg₂ Finsupp.single ?_ ?_
    · refine (TensorBarIdx.ext_iff' _ _).2 ⟨rfl, ?_⟩
      refine Function.hfunext rfl fun r₁ r₂ hr ↦ ?_
      obtain rfl : r₁ = r₂ := eq_of_heq hr
      refine Function.hfunext rfl fun l₁ l₂ hl ↦ ?_
      obtain rfl : l₁ = l₂ := eq_of_heq hl
      simp only [r₁.isLt, ↓reduceIte]
      have hlt : degPrefix b.1 r₁ + l₁.val < d := by
        have hl1 : l₁.val < b.1 r₁ := l₁.isLt
        have hle := degPrefix_add_le b.1 r₁; have h2 := b.2; omega
      rw [Fin.contractNth_apply_of_lt (Fin.last d) _ _ _ hlt]; rfl
    · congr 1; funext r
      simp only [r.isLt, ↓reduceIte]
      have hle : degPrefix b.1 r ≤ d := by
        have h2 := b.2; have : degPrefix b.1 r ≤ ∑ j : Fin p, b.1 j :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      refine (prefixProd_congr hle (Nat.le_succ_of_le hle) fun l hl₁ _ _ ↦ ?_).symm
      rw [Fin.contractNth_apply_of_lt (Fin.last d) _ _ ⟨l, hl₁⟩ (by simp [hl₁])]; rfl
  -- Partition `∑ j : Fin (d + 1), cTerm b j` into `∑ i : Fin p, ∑ l : Fin (b.1 i), cTerm b ...`
  -- plus `cTerm b (Fin.last d)`!
  have hpart : ∑ j : Fin (d + 1), cTerm b j =
      (∑ i : Fin p, ∑ l : Fin (b.1 i), cTerm b ⟨degPrefix b.1 i + l.val, by
        have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩) + cTerm b (Fin.last d) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    -- Bijection `(Σ i : Fin p, Fin (b.1 i)) ≃ Fin d` via `degPrefix b.1 i + l.val`!
    have hbij : ∀ (n : ℕ) (f : Fin n → ℕ) (S : ℕ) (hS : ∑ i : Fin n, f i = S)
        (g : Fin S → free k (Fin p → H) (TensorBarIdx H p d)),
        ∑ j : Fin S, g j =
          ∑ x : Σ i : Fin n, Fin (f i),
            g ⟨∑ r ∈ Finset.univ.filter (· < x.1), f r + x.2.val, by
              have hle := degPrefix_add_le f x.1; rw [degPrefix_eq_sum] at hle; omega⟩ := by
      intro n; induction n with
      | zero =>
        intro f S hS g
        have hS0 : S = 0 := by simpa using hS.symm
        subst hS0; simp
      | succ n ih =>
        intro f S hS g
        rw [Fin.sum_univ_castSucc] at hS
        let S' := ∑ i : Fin n, f i.castSucc
        have hsplit : S' + f (Fin.last n) = S := hS
        rw [← Equiv.sum_comp (finCongr hsplit), Fin.sum_univ_add]
        simp only [finCongr_apply]
        have h1 := ih (fun i ↦ f i.castSucc) S' rfl (fun j ↦ g (Fin.cast hsplit (Fin.castAdd _ j)))
        rw [h1]
        have hlt_f : ∀ (i : Fin (n + 1)) (l : Fin (f i)),
            ∑ r ∈ Finset.univ.filter (· < i), f r + l.val < S := fun i l ↦ by
          have hle := degPrefix_add_le f i; rw [degPrefix_eq_sum] at hle
          rw [Fin.sum_univ_castSucc] at hle; omega
        have hsig : (∑ x : Σ i : Fin (n + 1), Fin (f i),
              g ⟨∑ r ∈ Finset.univ.filter (· < x.1), f r + x.2.val, hlt_f x.1 x.2⟩) =
            (∑ x : Σ i : Fin n, Fin (f i.castSucc),
              g ⟨∑ r ∈ Finset.univ.filter (· < x.1.castSucc), f r + x.2.val,
                hlt_f x.1.castSucc x.2⟩) +
            ∑ l : Fin (f (Fin.last n)),
              g ⟨∑ r ∈ Finset.univ.filter (· < Fin.last n), f r + l.val,
                hlt_f (Fin.last n) l⟩ := by
          rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, Fintype.sum_sigma]
        rw [hsig]; congr 1
        · refine Finset.sum_congr rfl fun ⟨i, l⟩ _ ↦ ?_
          congr 1; ext; dsimp only [Fin.val_cast, Fin.val_castAdd]
          congr 1
          refine Finset.sum_nbij (fun r : Fin n ↦ r.castSucc)
            (fun r hr ↦ by
              rw [Finset.mem_filter] at hr ⊢
              exact ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 hr.2⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
            (fun r hr ↦ by
              have hlt : r.val < i.val := Fin.lt_def.1 (Finset.mem_filter.1 hr).2
              exact ⟨⟨r.val, lt_trans hlt i.isLt⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hlt⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1; ext; dsimp only [Fin.val_cast, Fin.val_natAdd]
          congr 1; dsimp only [S']
          refine Finset.sum_nbij (fun r : Fin n ↦ r.castSucc)
            (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last r⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
            (fun r hr ↦ by
              have hlt : r.val < n := Fin.lt_def.1 (Finset.mem_filter.1 hr).2
              exact ⟨⟨r.val, hlt⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
    exact (hbij p b.1 d b.2 (fun j ↦ cTerm b j.castSucc)).trans (Fintype.sum_sigma _)
  -- Now telescope the boundary terms!
  have htele : ∑ i : Fin p,
      ((zSign (degPrefix b.1 i) : k) • bdyAt b i.val +
        (-(zSign (degPrefix b.1 i + b.1 i) : k)) • bdyAt b (i.val + 1)) =
      bdyAt b 0 + cTerm b (Fin.last d) := by
    let F : ℕ → free k (Fin p → H) (TensorBarIdx H p d) := fun t ↦
      (zSign (∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.val < t), b.1 r) : k) • bdyAt b t
    have hstep (i : Fin p) :
        (zSign (degPrefix b.1 i) : k) • bdyAt b i.val +
          (-(zSign (degPrefix b.1 i + b.1 i) : k)) • bdyAt b (i.val + 1) =
        F i.val - F (i.val + 1) := by
      rw [sub_eq_add_neg, ← neg_smul]
      have h1 : degPrefix b.1 i =
          ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.val < i.val), b.1 r := by
        simp_rw [degPrefix_eq_sum]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      have h2 : degPrefix b.1 i + b.1 i =
          ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ r.val < i.val + 1), b.1 r := by
        have hset : Finset.univ.filter (fun r : Fin p ↦ r.val < i.val + 1) =
            insert i (Finset.univ.filter (· < i)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff]; omega
        have hnot : i ∉ Finset.univ.filter (· < i) := by simp
        rw [hset, Finset.sum_insert hnot, add_comm]; rfl
      simp only [F]
      rw [h2, h1]
    rw [Finset.sum_congr rfl fun i _ ↦ hstep i,
      Fin.sum_univ_eq_sum_range (fun t ↦ F t - F (t + 1)) p,
      Finset.sum_range_sub' F p]
    have hF0 : F 0 = bdyAt b 0 := by simp [F, zSign_zero]
    have hFp : F p = -cTerm b (Fin.last d) := by
      have hall : Finset.univ.filter (fun r : Fin p ↦ r.val < p) = Finset.univ := by
        ext r; simp
      dsimp only [F, cTerm]
      rw [hall, b.2, hbdy_p, Fin.val_last, ← neg_smul]
      congr 1; rw [zSign_cast_eq, pow_succ, mul_neg_one, neg_neg]
    rw [hF0, hFp, sub_neg_eq_add]
  have hrearr : ∑ i : Fin p,
      ((zSign (degPrefix b.1 i) : k) • bdyAt b i.val +
        (∑ l : Fin (b.1 i), cTerm b ⟨degPrefix b.1 i + l.val, by
          have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩) +
        (-(zSign (degPrefix b.1 i + b.1 i) : k)) • bdyAt b (i.val + 1)) =
      (∑ i : Fin p, ((zSign (degPrefix b.1 i) : k) • bdyAt b i.val +
        (-(zSign (degPrefix b.1 i + b.1 i) : k)) • bdyAt b (i.val + 1))) +
      (∑ i : Fin p, ∑ l : Fin (b.1 i), cTerm b ⟨degPrefix b.1 i + l.val, by
        have hle := degPrefix_add_le b.1 i; have h2 := b.2; omega⟩) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by abel
  rw [hrearr, htele, hpart]; abel

/-- Explicit Alexander–Whitney comparison chain map `B_•(H^p) ⟶ B_•(H)^{⊗ p}` covering `𝟙 k`
(`\label{thm:sct-wrc-aw}`). -/
@[expose] def barToTensorBar :
    (Rep.barResolution k (Fin p → H)).complex ⟶ (tensorBarResolution k H p).complex where
  f := barToTensorBarF k H p
  comm' := by
    rintro i j rfl
    rw [tensorBarResolution_complex_d]
    exact (barToTensorBarF_comm k H p j).trans
      (congrArg (· ≫ _) (Rep.barComplex.d_def k (Fin p → H)).symm)

/-- Degree-`d` component of the Alexander–Whitney comparison chain map `barToTensorBar`. -/
@[simp] theorem barToTensorBar_f (d : ℕ) : (barToTensorBar k H p).f d = barToTensorBarF k H p d :=
  rfl

theorem barToTensorBar_f_zero_comp_π :
    (barToTensorBar k H p).f 0 ≫ (tensorBarResolution k H p).π.f 0 =
      (Rep.barResolution k (Fin p → H)).π.f 0 := by
  change barToTensorBarF k H p 0 ≫ _ = _
  rw [tensorBarResolution_π_f_zero]
  refine free_ext _ _ _ _ _ fun v ↦ ?_
  change (tensorBarAug k H p).hom ((barToTensorBarF k H p 0).hom
      (Finsupp.single v (MonoidAlgebra.single 1 1))) = _
  rw [barToTensorBarF_single]
  have huniq : (Finset.univ : Finset {a : Fin p → ℕ // ∑ i : Fin p, a i = 0}) =
      {⟨fun _ ↦ 0, by simp⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    funext i
    have hle : a i ≤ ∑ j : Fin p, a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [huniq, Finset.sum_singleton]
  have hpref0 : (fun i : Fin p ↦
      prefixProd (degPrefix (fun _ : Fin p ↦ 0) i) (fun l ↦ v l i)) = 1 := by
    funext i
    have h0 : degPrefix (fun _ : Fin p ↦ 0) i = 0 := degPrefix_const_zero i
    rw [h0, prefixProd_zero]; rfl
  rw [hpref0]
  have hl : ∀ z : TensorBarIdx H p 0,
      (tensorBarAug k H p).hom (Finsupp.single z (MonoidAlgebra.single 1 1)) = 1 :=
    fun z ↦ tensorBarAug_single_one k H p z
  exact (hl _).trans (TauCeti.Rep.barResolution_π_f_zero_single (k := k) v 1 1).symm

end AlexanderWhitney

section GroundAndSharpness

/-- Ground witness for `WreathTensorAw`: `barToTensorBar` commutes with the degree-`0` augmentation
for `H = Cyc 2`, `p = 2`, `k = ZMod 2`. -/
theorem ground_and_sharpness_wreathTensorAw :
    (barToTensorBar (ZMod 2) (Cyc 2) 2).f 0 ≫ (tensorBarResolution (ZMod 2) (Cyc 2) 2).π.f 0 =
      (Rep.barResolution (ZMod 2) (Fin 2 → Cyc 2)).π.f 0 :=
  barToTensorBar_f_zero_comp_π (ZMod 2) (Cyc 2) 2

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorAw
