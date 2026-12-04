/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.FuzzyKrasner
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring

import PaperLib.Algebra.Hyperstructure.FuzzyKrasnerQuotient
import PaperLib.Algebra.Hyperstructure.Hyperideal
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Crisp Commutative Krasner Hyperrings as Krasner $F^{(m,2)}$-Hyperrings

This module lifts any crisp commutative Krasner hyperring `R` to a commutative Krasner
$F^{(m,2)}$-hyperring at any positive membership level `t ∈ (0, 1]`:

1. **Crisp-to-fuzzy lifting (`CommKrasnerHyperringToFHyper`)**: for every `m ≥ 2` and `t > 0`,
   defines `hadd a := fuzzySetOfSet (haddList (List.ofFn a)) t` and
   `fhop x := fuzzySetOfSet {x 0 * x 1} t`, verifying all `CommKrasnerFHyperring m 2 R` axioms.
2. **Scalar $F$-identity (`commKrasnerHyperringToFHyper_isScalarFId`)**: shows `(1 : R)` is a
   scalar $F$-identity for `CommKrasnerHyperringToFHyper hm t ht`.

## Main definitions

- `FuzzyHyperstructure.CommKrasnerHyperringToFHyper`: canonical `CommKrasnerFHyperring m 2 R`
  structure on any `CommKrasnerHyperring R`.

## Main results

- `FuzzyHyperstructure.commKrasnerHyperringToFHyper_hadd`,
  `FuzzyHyperstructure.commKrasnerHyperringToFHyper_fhop`,
  `FuzzyHyperstructure.commKrasnerHyperringToFHyper_zero`,
  `FuzzyHyperstructure.commKrasnerHyperringToFHyper_inv`,
  `FuzzyHyperstructure.commKrasnerHyperringToFHyper_mulVal`: projection and evaluation simp laws.
- `FuzzyHyperstructure.commKrasnerHyperringToFHyper_isScalarFId`: scalar $F$-identity witness
  `(1 : R)`.

## References

- M. Krasner, *A class of hyperrings and hyperfields*, International Journal of Mathematics and
  Mathematical Sciences **6** (1983), no. 2, 307–311, doi:10.1155/S0161171283000265.
- B. Davvaz and V. Leoreanu-Fotea, *Hyperring Theory and Applications*, International Academic
  Press, Palm Harbor, FL, 2007, ISBN 978-1-57485-064-2.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet Hyperop

section CrispToFuzzy

private lemma list_ofFn_comp_perm {α : Type*} {m : ℕ} (a : Fin m → α)
    (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (a ∘ σ)).Perm (List.ofFn a) := by
  classical
  rw [List.perm_iff_count]
  intro x
  rw [List.count_ofFn, List.count_ofFn]
  refine Finset.card_nbij' (fun i ↦ σ i) (fun j ↦ σ.symm j) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro j hj
    simpa using hj
  · intro i _
    simp
  · intro j _
    simp

private lemma haddList_perm {H : Type*} [AddCanonicalHypergroup H] {l₁ l₂ : List H}
    (hp : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, ← haddSet_singleton_left, ← haddSet_singleton_left,
      ← haddSet_singleton_left, ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
      ← AddMartyHypergroup.haddSet_assoc, haddSet_singleton_singleton,
      haddSet_singleton_singleton, AddCanonicalHypergroup.hadd_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma haddList_nonempty {H : Type*} [Polygroup H] :
    ∀ l : List H, (haddList l).Nonempty
  | [] => ⟨0, by simp⟩
  | [x] => ⟨x, by simp⟩
  | x :: y :: xs => by
    rw [Polygroup.haddList_cons]
    rcases haddList_nonempty (y :: xs) with ⟨s, hs⟩
    rcases Polygroup.hadd_nonempty x s with ⟨z, hz⟩
    exact ⟨z, mem_haddLeft_iff.mpr ⟨s, hs, hz⟩⟩

private lemma haddList_replicate_zero {H : Type*} [Polygroup H] (l : List H) :
    ∀ k : ℕ, haddList (l ++ List.replicate k (0 : H)) = haddList l
  | 0 => by simp
  | k + 1 => by
    rw [Polygroup.haddList_append]
    have hrep : haddList (List.replicate (k + 1) (0 : H)) = {(0 : H)} := by
      clear l
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, Polygroup.haddList_cons, ih]
        simp
    rw [hrep, haddSet_singleton_right]
    ext z
    simp

private lemma list_ofFn_split {α : Type*} :
    ∀ {N : ℕ} (k : ℕ) (hk : k ≤ N) (f : Fin N → α),
      List.ofFn f = List.ofFn (fun j : Fin k ↦ f ⟨j.val, by omega⟩) ++
        List.ofFn (fun j : Fin (N - k) ↦ f ⟨k + j.val, by omega⟩) := by
  intro N k hk f
  refine List.ext_getElem ?_ ?_
  · simp [hk]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hik
    · simp
    · have hksub : k + (i - k) = i := by omega
      congr 1; exact Fin.ext hksub.symm

private lemma hadd_assocTerm_eq {m : ℕ} {R : Type*} [AddCanonicalHypergroup R]
    (t : unitInterval) (ht : 0 < t) (s : Fin m) (a : Fin (2 * m - 1) → R) :
    assocTerm (fun b : Fin m → R ↦ fuzzySetOfSet (haddList (List.ofFn b)) t) s a =
      fuzzySetOfSet (haddList (List.ofFn a)) t := by
  rw [assocTerm_def]
  have hev := eval_fuzzySetOfSet_eq (fun b : Fin m → R ↦ haddList (List.ofFn b)) t ht
  change eval (fun b ↦ fuzzySetOfSet (haddList (List.ofFn b)) t) _ = _
  rw [hev]
  congr 1
  let l₁ := List.ofFn (fun k : Fin s.val ↦
    a ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩)
  let lmid := List.ofFn (innerSlice s a)
  let l₂ := List.ofFn (fun k : Fin (m - 1 - s.val) ↦
    a ⟨s.val + m + k.val, by have := k.isLt; have := s.isLt; omega⟩)
  have ha_split : List.ofFn a = l₁ ++ lmid ++ l₂ := by
    have h1 := list_ofFn_split s.val (by have := s.isLt; omega) a
    have h2 := list_ofFn_split m (by omega)
      (fun j : Fin (2 * m - 1 - s.val) ↦ a ⟨s.val + j.val, by have := j.isLt; omega⟩)
    rw [h1, h2, List.append_assoc]
    congr 1
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.ext_getElem (by simp [lmid]) fun p hp1 hp2 ↦ ?_
      simp [lmid, innerSlice_def]
    · refine List.ext_getElem (by simp [l₂]; omega) fun p hp1 hp2 ↦ ?_
      simp only [l₂, List.getElem_ofFn]
      congr 1; ext; dsimp; omega
  have hsub : ∀ b : Fin m → R,
      (∀ k : Fin m, b k ∈ supp (if k < s then
          crisp {a ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩}
        else if k = s then fuzzySetOfSet (haddList lmid) t
        else crisp {a ⟨m - 1 + k.val, by have := k.isLt; omega⟩})) →
      List.ofFn b = l₁ ++ [b s] ++ l₂ ∧ b s ∈ haddList lmid := by
    intro b hb
    refine ⟨?_, ?_⟩
    · have hbs := list_ofFn_split s.val (by have := s.isLt; omega) b
      have hbs2 := list_ofFn_split 1 (by have := s.isLt; omega)
        (fun j : Fin (m - s.val) ↦ b ⟨s.val + j.val, by have := j.isLt; omega⟩)
      rw [hbs, hbs2, List.append_assoc]
      congr 1
      · refine List.ext_getElem (by simp [l₁]) fun p hp1 hp2 ↦ ?_
        have hp_lt : p < s.val := by simp only [List.length_ofFn] at hp1; exact hp1
        have hpk : (⟨p, by have := s.isLt; omega⟩ : Fin m) < s := hp_lt
        have hbp := hb ⟨p, by have := s.isLt; omega⟩
        simp only [hpk, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbp
        simp [l₁, hbp]
      · refine congrArg₂ (· ++ ·) ?_ ?_
        · refine List.ext_getElem (by simp) fun p hp1 hp2 ↦ ?_
          have hp0 : p = 0 := by simp at hp1; omega
          subst hp0
          simp
        · refine List.ext_getElem (by simp [l₂]; omega) fun p hp1 hp2 ↦ ?_
          have hnot : ¬ (⟨s.val + (1 + p), by simp at hp1; omega⟩ : Fin m) < s := by
            change ¬ s.val + (1 + p) < s.val; omega
          have hne : (⟨s.val + (1 + p), by simp at hp1; omega⟩ : Fin m) ≠ s := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hbp := hb ⟨s.val + (1 + p), by simp at hp1; omega⟩
          simp only [hnot, hne, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbp
          simp only [l₂, List.getElem_ofFn, hbp]
          congr 1; ext; dsimp; omega
    · have hbs := hb s
      have hnot : ¬ s < s := lt_irrefl _
      simpa [hnot, supp_fuzzySetOfSet ht] using hbs
  ext z
  rw [mem_supp_eval_iff]
  simp only [supp_fuzzySetOfSet ht]
  constructor
  · rintro ⟨b, hb, hzb⟩
    rcases hsub b hb with ⟨hblist, hbs⟩
    rw [ha_split, Polygroup.haddList_append, Polygroup.haddList_append]
    rw [hblist, Polygroup.haddList_append, Polygroup.haddList_append,
      haddList_singleton] at hzb
    exact haddSet_mono (haddSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hbs))
      Set.Subset.rfl hzb
  · intro hz
    rw [ha_split, Polygroup.haddList_append, Polygroup.haddList_append] at hz
    rcases mem_haddSet_iff.mp hz with ⟨u, hu, z2, hz2, hzu⟩
    rcases mem_haddSet_iff.mp hu with ⟨u1, hu1, x, hx, hux⟩
    let b : Fin m → R := fun k ↦
      if k < s then a ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩
      else if k = s then x
      else a ⟨m - 1 + k.val, by have := k.isLt; omega⟩
    have hb : ∀ k : Fin m, b k ∈ supp (if k < s then
        crisp {a ⟨k.val, by have := k.isLt; have := s.isLt; omega⟩}
      else if k = s then fuzzySetOfSet (haddList lmid) t
      else crisp {a ⟨m - 1 + k.val, by have := k.isLt; omega⟩}) := fun k ↦ by
      dsimp only [b]
      split_ifs
      · simp
      · simpa [supp_fuzzySetOfSet ht, lmid] using hx
      · simp
    refine ⟨b, hb, ?_⟩
    have hblist := (hsub b hb).1
    rw [hblist, Polygroup.haddList_append, Polygroup.haddList_append, haddList_singleton]
    have hxs : b s = x := by dsimp [b]; simp
    rw [hxs]
    exact mem_haddSet_iff.mpr ⟨u, mem_haddSet_iff.mpr
      ⟨u1, hu1, x, rfl, hux⟩, z2, hz2, hzu⟩

private lemma haddList_rev {m : ℕ} (hm : 2 ≤ m) {R : Type*} [AddCanonicalHypergroup R]
    (a : Fin m → R) (y : R) (i : Fin m) (hy : y ∈ haddList (List.ofFn a)) :
    a i ∈ haddList (List.ofFn (Function.update (fun j ↦ -a j) i y)) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
  have hy' : y ∈ haddList (List.ofFn (a ∘ σ)) := by
    rwa [haddList_perm (list_ofFn_comp_perm a σ)]
  have hsucc : List.ofFn (a ∘ σ) = a i :: List.ofFn (fun j : Fin (m - 1) ↦
      (a ∘ σ) ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun p hp1 hp2 ↦ ?_
    by_cases hp0 : p = 0
    · subst hp0; simp [σ, i₀]
    · rcases p with _ | p'
      · contradiction
      · simp
  rw [hsucc, Polygroup.haddList_cons, mem_haddLeft_iff] at hy'
  rcases hy' with ⟨s, hs, hys⟩
  have hrev := (Polygroup.mem_hadd_rev hys).1
  have hnegs : -s ∈ haddList ((List.ofFn (fun j : Fin (m - 1) ↦
      (a ∘ σ) ⟨j.val + 1, by have := j.isLt; omega⟩)).map (- ·)) := by
    rw [← AddCanonicalHypergroup.image_neg_haddList]
    exact ⟨s, hs, rfl⟩
  have hupd_succ : List.ofFn (Function.update (fun j ↦ -a j) i y ∘ σ) =
      y :: (List.ofFn (fun j : Fin (m - 1) ↦
        (a ∘ σ) ⟨j.val + 1, by have := j.isLt; omega⟩)).map (- ·) := by
    refine List.ext_getElem (by simp; omega) fun p hp1 hp2 ↦ ?_
    by_cases hp0 : p = 0
    · subst hp0; simp [σ, i₀]
    · rcases p with _ | p'
      · contradiction
      · have hne : σ ⟨p' + 1, by simp at hp1; omega⟩ ≠ i := by
          intro h
          have heq := σ.injective (h.trans (Equiv.swap_apply_left i₀ i).symm)
          have := congrArg Fin.val heq
          simp [i₀] at this
        simp [Function.update_of_ne hne]
  rw [← haddList_perm (list_ofFn_comp_perm (Function.update (fun j ↦ -a j) i y) σ), hupd_succ,
    Polygroup.haddList_cons, mem_haddLeft_iff]
  exact ⟨-s, hnegs, hrev⟩

private lemma hmul_hadd_proof {m : ℕ} {R : Type*} [NonUnitalKrasnerHyperring R]
    (t : unitInterval) (ht : 0 < t) (i : Fin 2) (x : Fin 2 → R) (a : Fin m → R) :
    eval (fun b : Fin 2 → R ↦ fuzzySetOfSet {b 0 * b 1} t)
        (Function.update (fun j ↦ crisp {x j}) i (fuzzySetOfSet (haddList (List.ofFn a)) t)) =
      eval (fun b : Fin m → R ↦ fuzzySetOfSet (haddList (List.ofFn b)) t)
        (fun k ↦ fuzzySetOfSet
          {Function.update x i (a k) 0 * Function.update x i (a k) 1} t) := by
  have hevL := eval_fuzzySetOfSet_eq (fun b : Fin 2 → R ↦ ({b 0 * b 1} : Set R)) t ht
  have hevR := eval_fuzzySetOfSet_eq (fun b : Fin m → R ↦ haddList (List.ofFn b)) t ht
  rw [hevL, hevR]
  congr 1
  ext z
  rw [mem_supp_eval_iff, mem_supp_eval_iff]
  simp only [supp_fuzzySetOfSet ht, Set.mem_singleton_iff]
  fin_cases i
  · constructor
    · rintro ⟨b, hb, rfl⟩
      have hb0 : b 0 ∈ haddList (List.ofFn a) := by
        simpa [supp_fuzzySetOfSet ht] using hb 0
      have hb1 : b 1 = x 1 := by
        have h := hb 1
        change b 1 ∈ supp (Function.update (fun j ↦ crisp {x j})
          (0 : Fin 2) (fuzzySetOfSet (haddList (List.ofFn a)) t) 1) at h
        simpa using h
      refine ⟨fun k ↦ a k * x 1, fun _ ↦ rfl, ?_⟩
      have hmap : List.ofFn (fun k : Fin m ↦ a k * x 1) = (List.ofFn a).map (· * x 1) := by
        rw [List.map_ofFn]; rfl
      rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_right_haddList, hb1]
      exact ⟨b 0, hb0, rfl⟩
    · rintro ⟨w, hw, hzw⟩
      have hw' : w = fun k : Fin m ↦ a k * x 1 := funext fun k ↦ hw k
      rw [hw'] at hzw
      have hmap : List.ofFn (fun k : Fin m ↦ a k * x 1) = (List.ofFn a).map (· * x 1) := by
        rw [List.map_ofFn]; rfl
      rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_right_haddList] at hzw
      rcases hzw with ⟨u, hu, rfl⟩
      refine ⟨![u, x 1], fun j ↦ ?_, rfl⟩
      fin_cases j
      · simpa [supp_fuzzySetOfSet ht] using hu
      · simp
  · constructor
    · rintro ⟨b, hb, rfl⟩
      have hb0 : b 0 = x 0 := by
        have h := hb 0
        change b 0 ∈ supp (Function.update (fun j ↦ crisp {x j})
          (1 : Fin 2) (fuzzySetOfSet (haddList (List.ofFn a)) t) 0) at h
        simpa using h
      have hb1 : b 1 ∈ haddList (List.ofFn a) := by
        simpa [supp_fuzzySetOfSet ht] using hb 1
      refine ⟨fun k ↦ x 0 * a k, fun _ ↦ rfl, ?_⟩
      have hmap : List.ofFn (fun k : Fin m ↦ x 0 * a k) = (List.ofFn a).map (x 0 * ·) := by
        rw [List.map_ofFn]; rfl
      rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_left_haddList, hb0]
      exact ⟨b 1, hb1, rfl⟩
    · rintro ⟨w, hw, hzw⟩
      have hw' : w = fun k : Fin m ↦ x 0 * a k := funext fun k ↦ hw k
      rw [hw'] at hzw
      have hmap : List.ofFn (fun k : Fin m ↦ x 0 * a k) = (List.ofFn a).map (x 0 * ·) := by
        rw [List.map_ofFn]; rfl
      rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_left_haddList] at hzw
      rcases hzw with ⟨u, hu, rfl⟩
      refine ⟨![x 0, u], fun j ↦ ?_, rfl⟩
      fin_cases j
      · simp
      · simpa [supp_fuzzySetOfSet ht] using hu

/-- Lift any crisp commutative Krasner hyperring `R` to a `CommKrasnerFHyperring m 2 R`
at level `t ∈ (0, 1]`. -/
@[expose, instance_reducible] noncomputable def CommKrasnerHyperringToFHyper {m : ℕ}
    (hm : 2 ≤ m) {R : Type*} [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) :
    CommKrasnerFHyperring m 2 R where
  hadd a := fuzzySetOfSet (haddList (List.ofFn a)) t
  hadd_ne_bot a := by exact fuzzySetOfSet_ne_bot (haddList_nonempty _) ht
  two_le_add := hm
  hadd_assoc i j a := by
    rw [hadd_assocTerm_eq t ht i a, hadd_assocTerm_eq t ht j a]
  hadd_comm a σ := by
    change fuzzySetOfSet (haddList (List.ofFn (a ∘ σ))) t = _
    rw [haddList_perm (list_ofFn_comp_perm a σ)]
  zero := 0
  inv := Neg.neg
  supp_hadd_zero a := by
    rw [supp_fuzzySetOfSet ht]
    have hsingle : List.ofFn (singleVec (m := m) ⟨0, by omega⟩ a (0 : R)) =
        [a] ++ List.replicate (m - 1) (0 : R) := by
      refine List.ext_getElem (by simp; omega) fun p hp1 hp2 ↦ ?_
      simp only [List.getElem_ofFn, List.cons_append, List.nil_append]
      rcases p with _ | p'
      · simp
      · have hne : (⟨p' + 1, by simp only [List.length_ofFn] at hp1; exact hp1⟩ : Fin m) ≠
            ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
        rw [singleVec_of_ne hne]
        simp
    rw [hsingle, haddList_replicate_zero, haddList_singleton]
  zero_mem_hadd_inv a := by
    rw [supp_fuzzySetOfSet ht]
    have hpair : List.ofFn (pairVec (m := m) a (-a) (0 : R)) =
        [a, -a] ++ List.replicate (m - 2) (0 : R) := by
      refine List.ext_getElem (by simp; omega) fun p hp1 hp2 ↦ ?_
      simp only [List.getElem_ofFn, List.cons_append, List.nil_append]
      by_cases hp0 : p = 0
      · subst hp0; simp [pairVec_def]
      · by_cases hp1' : p = 1
        · subst hp1'; simp
        · have hge2 : 2 ≤ p := by omega
          have hpv := pairVec_of_two_le
            (k := (⟨p, by simp only [List.length_ofFn] at hp1; exact hp1⟩ : Fin m))
            hge2 a (-a) 0
          rcases p with _ | _ | p' <;> simp_all
    rw [hpair, haddList_replicate_zero, haddList_cons_cons, haddList_singleton, haddLeft_singleton]
    exact Polygroup.zero_mem_hadd_neg a
  hadd_rev a y i hy := by
    rw [supp_fuzzySetOfSet ht] at hy ⊢
    exact haddList_rev hm a y i hy
  fhop x := fuzzySetOfSet {x 0 * x 1} t
  fhop_ne_bot x := fuzzySetOfSet_ne_bot (Set.singleton_nonempty _) ht
  one_le := by omega
  fhop_assoc i j a := by
    have hterm : ∀ k : Fin 2, assocTerm (fun x : Fin 2 → R ↦ fuzzySetOfSet {x 0 * x 1} t) k a =
        fuzzySetOfSet {a 0 * a 1 * a 2} t := fun k ↦ by
      rw [assocTerm_fuzzySetOfSet_singleton t ht (fun x : Fin 2 → R ↦ x 0 * x 1) k a]
      fin_cases k
      · simp [innerSlice_def]
      · simp [innerSlice_def, mul_assoc]
    rw [hterm i, hterm j]
  fhop_singleValued x := by rw [supp_fuzzySetOfSet ht]; exact Set.subsingleton_singleton
  two_le_mul := le_rfl
  hmul_hadd i x a := by exact hmul_hadd_proof t ht i x a
  zero_hmul x i hi := by
    rw [supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff]
    fin_cases i
    · change x 0 = 0 at hi; rw [hi, zero_mul]
    · change x 1 = 0 at hi; rw [hi, mul_zero]
  hmul_comm x σ := by
    change fuzzySetOfSet {x (σ 0) * x (σ 1)} t = fuzzySetOfSet {x 0 * x 1} t
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne; omega
      simp [h0, h1]
    · have h0' : σ 0 = 1 := by omega
      have h1 : σ 1 = 0 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0'] at hne; omega
      simp [h0', h1, mul_comm]

@[simp] theorem commKrasnerHyperringToFHyper_hadd {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) (a : Fin m → R) :
    (@CanonicalFHypergroup.hadd m R
      (CommKrasnerHyperringToFHyper hm t ht).toCanonicalFHypergroup) a =
      fuzzySetOfSet (haddList (List.ofFn a)) t := rfl

@[simp] theorem commKrasnerHyperringToFHyper_fhop {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) (x : Fin 2 → R) :
    (@FSemihypergroup.fhop 2 R
      (CommKrasnerHyperringToFHyper hm t ht).toFSemihypergroup) x =
      fuzzySetOfSet {x 0 * x 1} t := rfl

@[simp] theorem commKrasnerHyperringToFHyper_zero {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) :
    (@CanonicalFHypergroup.zero m R
      (CommKrasnerHyperringToFHyper hm t ht).toCanonicalFHypergroup) = (0 : R) := rfl

@[simp] theorem commKrasnerHyperringToFHyper_inv {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) (a : R) :
    (@CanonicalFHypergroup.inv m R
      (CommKrasnerHyperringToFHyper hm t ht).toCanonicalFHypergroup) a = -a := rfl

@[simp] theorem commKrasnerHyperringToFHyper_mulVal {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) (x : Fin 2 → R) :
    @FSemigroup.mulVal 2 R
      (CommKrasnerHyperringToFHyper hm t ht).toFSemigroup x = x 0 * x 1 := by
  have hmem := @FSemigroup.mulVal_mem_supp 2 R
    (CommKrasnerHyperringToFHyper hm t ht).toFSemigroup x
  rw [commKrasnerHyperringToFHyper_fhop, supp_fuzzySetOfSet ht, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Scalar $F$-identity `1` for `CommKrasnerHyperringToFHyper`. -/
theorem commKrasnerHyperringToFHyper_isScalarFId {m : ℕ} (hm : 2 ≤ m)
    {R : Type*} [CommKrasnerHyperring R] (t : unitInterval) (ht : 0 < t) :
    @IsScalarFId m 2 R (CommKrasnerHyperringToFHyper hm t ht).toKrasnerFHyperring (1 : R) := by
  intro a
  rw [commKrasnerHyperringToFHyper_fhop, supp_fuzzySetOfSet ht]
  simp

end CrispToFuzzy

end FuzzyHyperstructure
