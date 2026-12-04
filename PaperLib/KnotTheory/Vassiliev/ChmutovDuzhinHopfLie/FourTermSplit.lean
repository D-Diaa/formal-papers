/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ChordSplitting

import PaperLib.Combinatorics.ChordDiagram.WeightSystem
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Four-Term Invariance of Chord-Subset Splitting

This module proves that the chord-subset splitting functional `splitEval` annihilates four-term
relators whenever the evaluation map satisfies `(4T)` in each argument using standard Lean axioms.
-/

public section

open scoped BigOperators
open Combinatorics PaperLib.KnotTheory.Vassiliev TauCeti

namespace KnotTheory.Vassiliev

/-! ### 1. Cyclic Dart Ranking on `FourTermConfig` -/

private theorem lt_length_dartList {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) {i : ℕ}
    (hi : i < 2 * (n + 2)) : i < (cfg.dartList idx).length := by
  rw [cfg.length_dartList]
  exact hi

private def dartRank {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    FourTermConfig.ModelDart n → ℕ
  | none => match idx with
    | ⟨0, _⟩ => cfg.a + 1
    | ⟨1, _⟩ => cfg.a + 3
    | ⟨2, _⟩ => cfg.a + cfg.b + 4
    | ⟨3, _⟩ => cfg.a + cfg.b + 6
  | some (Sum.inl ⟨0, _⟩) => 0
  | some (Sum.inl ⟨1, _⟩) => cfg.a + 2
  | some (Sum.inl ⟨2, _⟩) => cfg.a + cfg.b + 5
  | some (Sum.inr u) =>
    if u.1 < cfg.a then u.1 + 1
    else if u.1 < cfg.a + cfg.b then u.1 + 4
    else u.1 + 7

private theorem dartRank_inr_a {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (u : Fin (2 * n)) (hu : u.1 < cfg.a) :
    dartRank cfg idx (some (Sum.inr u)) = u.1 + 1 := by
  simp [dartRank, hu]

private theorem dartRank_inr_b {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (u : Fin (2 * n)) (ha : cfg.a ≤ u.1) (hb : u.1 < cfg.a + cfg.b) :
    dartRank cfg idx (some (Sum.inr u)) = u.1 + 4 := by
  simp [dartRank, Nat.not_lt.mpr ha, hb]

private theorem dartRank_inr_c {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (u : Fin (2 * n)) (hc : cfg.a + cfg.b ≤ u.1) :
    dartRank cfg idx (some (Sum.inr u)) = u.1 + 7 := by
  have ha : ¬ u.1 < cfg.a := by omega
  have hb : ¬ u.1 < cfg.a + cfg.b := by omega
  simp [dartRank, ha, hb]

private theorem dartRank_dartList_zero {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    dartRank cfg idx ((cfg.dartList idx)[0]'(lt_length_dartList cfg idx (by omega))) = 0 := by
  have h0 : (cfg.dartList idx)[0]'(lt_length_dartList cfg idx (by omega)) = some (Sum.inl 0) := by
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) idx with rfl | rfl | rfl | rfl
    all_goals rfl
  rw [h0]; simp [dartRank]

private theorem dartRank_dartList_segA {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    {i : ℕ} (hi1 : 1 ≤ i) (hia : i < cfg.a + 1) :
    dartRank cfg idx ((cfg.dartList idx)[i]'(lt_length_dartList cfg idx
      (by have := cfg.sum_eq; omega))) = i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
  have h1m : m < cfg.a := by omega
  have hsum := cfg.sum_eq
  have hget : ∀ (mid : List (FourTermConfig.ModelDart n)) (hm : mid.length = cfg.b + 3),
      ([some (Sum.inl 0)] ++
          ((List.finRange cfg.a).map fun j : Fin cfg.a ↦
            (some (Sum.inr ⟨j.1, by omega⟩) : FourTermConfig.ModelDart n)) ++
          mid ++
          ((List.finRange cfg.c).map fun j : Fin cfg.c ↦
            (some (Sum.inr ⟨cfg.a + cfg.b + j.1, by omega⟩) : FourTermConfig.ModelDart n)))[m +
              1]'(by
            simp [hm]; omega) =
        some (Sum.inr ⟨m, by omega⟩) := by
    intro mid hm
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ]
    exact (List.getElem_append_left (by simp [h1m])).trans (by
      simp only [List.getElem_map, List.getElem_finRange]
      exact congrArg (fun x ↦ some (Sum.inr x)) (Fin.ext (by simp)))
  have hd : (cfg.dartList idx)[m + 1]'(lt_length_dartList cfg idx (by omega)) =
      some (Sum.inr ⟨m, by omega⟩) := by
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) idx with rfl | rfl | rfl | rfl
    all_goals exact hget _ (by simp)
  rw [hd, dartRank_inr_a _ _ _ h1m]

private theorem dartRank_dartList_segC {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    {i : ℕ} (hiab : cfg.a + cfg.b + 4 ≤ i) (hi : i < 2 * (n + 2)) :
    dartRank cfg idx ((cfg.dartList idx)[i]'(lt_length_dartList cfg idx hi)) = i + 3 := by
  have hsum := cfg.sum_eq
  have hget : ∀ (m : List (FourTermConfig.ModelDart n)) (hm : m.length = cfg.b + 3),
      ([some (Sum.inl 0)] ++
          ((List.finRange cfg.a).map fun j : Fin cfg.a ↦
            (some (Sum.inr ⟨j.1, by omega⟩) : FourTermConfig.ModelDart n)) ++
          m ++
          ((List.finRange cfg.c).map fun j : Fin cfg.c ↦
            (some (Sum.inr ⟨cfg.a + cfg.b + j.1, by omega⟩) : FourTermConfig.ModelDart n)))[i]'(by
            simp [hm]; omega) =
        some (Sum.inr ⟨cfg.a + cfg.b + (i - (cfg.a + cfg.b + 4)), by omega⟩) := by
    intro m hm
    have hle : ([some (Sum.inl 0)] ++
        ((List.finRange cfg.a).map fun j : Fin cfg.a ↦
          (some (Sum.inr ⟨j.1, by omega⟩) : FourTermConfig.ModelDart n)) ++ m).length ≤ i := by
      simp [hm]; omega
    simp only [List.getElem_append_right hle, List.getElem_map, List.getElem_finRange]
    exact congrArg (fun x ↦ some (Sum.inr x)) (Fin.ext (by simp [hm]; omega))
  have hd : (cfg.dartList idx)[i]'(lt_length_dartList cfg idx hi) =
      some (Sum.inr ⟨cfg.a + cfg.b + (i - (cfg.a + cfg.b + 4)), by omega⟩) := by
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) idx with rfl | rfl | rfl | rfl
    all_goals exact hget _ (by simp)
  rw [hd, dartRank_inr_c _ _ _ (by dsimp only; omega)]
  dsimp only; omega

private theorem mid_two_getElem_inr {n : ℕ} (cfg : FourTermConfig n)
    (d₀ d₁ d₂ : FourTermConfig.ModelDart n) {m : ℕ} (hm : m < cfg.b) :
    ([d₀, d₁] ++ ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++ [d₂])[m + 2]'(by
          simp; omega) =
      some (Sum.inr ⟨cfg.a + m, by have := cfg.sum_eq; omega⟩) := by
  have hm' : m < ((List.finRange cfg.b).map fun i : Fin cfg.b ↦
      (some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩) :
        FourTermConfig.ModelDart n)).length := by simp [hm]
  simp only [List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_append_left hm', List.getElem_map,
    List.getElem_finRange]
  exact congrArg (fun x ↦ some (Sum.inr x)) (Fin.ext (by simp))

private theorem mid_one_getElem_inr {n : ℕ} (cfg : FourTermConfig n)
    (d₀ : FourTermConfig.ModelDart n) (tl : List (FourTermConfig.ModelDart n))
    (htl : tl.length = 2) {m : ℕ} (hm : m < cfg.b) :
    ([d₀] ++ ((List.finRange cfg.b).map fun i ↦
        some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++ tl)[m + 1]'(by
          simp [htl]; omega) =
      some (Sum.inr ⟨cfg.a + m, by have := cfg.sum_eq; omega⟩) := by
  have hm' : m < ((List.finRange cfg.b).map fun i : Fin cfg.b ↦
      (some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩) :
        FourTermConfig.ModelDart n)).length := by simp [hm]
  simp only [List.cons_append, List.nil_append,
    List.getElem_cons_succ, List.getElem_append_left hm', List.getElem_map,
    List.getElem_finRange]
  exact congrArg (fun x ↦ some (Sum.inr x)) (Fin.ext (by simp))

private theorem dartRank_mid_0 {n : ℕ} (cfg : FourTermConfig n) {k : ℕ} (hk : k < cfg.b + 3) :
    let mid : List (FourTermConfig.ModelDart n) :=
      [none, some (Sum.inl 1)] ++
        ((List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
        [some (Sum.inl 2)]
    dartRank cfg 0 (mid[k]'(by simp [mid]; omega)) =
      if k = 0 then cfg.a + 1
      else if k = 1 then cfg.a + 2
      else if k < cfg.b + 2 then cfg.a + k + 2
      else cfg.a + cfg.b + 5 := by
  intro mid
  by_cases h0 : k = 0
  · subst h0; simp [mid, dartRank]
  · by_cases h1 : k = 1
    · subst h1; simp [mid, dartRank]
    · by_cases h2 : k < cfg.b + 2
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [mid_two_getElem_inr cfg none (some (Sum.inl 1)) (some (Sum.inl 2)) (by omega)]
        rw [dartRank_inr_b _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
        simp [h1, h2]; omega
      · have hk2 : k = cfg.b + 2 := by omega
        subst hk2
        have hmem : mid[cfg.b + 2]'(by simp [mid]) = some (Sum.inl 2) := by simp [mid]
        rw [hmem]; simp [dartRank, h1]

private theorem dartRank_mid_1 {n : ℕ} (cfg : FourTermConfig n) {k : ℕ} (hk : k < cfg.b + 3) :
    let mid : List (FourTermConfig.ModelDart n) :=
      [some (Sum.inl 1), none] ++
        ((List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
        [some (Sum.inl 2)]
    dartRank cfg 1 (mid[k]'(by simp [mid]; omega)) =
      if k = 0 then cfg.a + 2
      else if k = 1 then cfg.a + 3
      else if k < cfg.b + 2 then cfg.a + k + 2
      else cfg.a + cfg.b + 5 := by
  intro mid
  by_cases h0 : k = 0
  · subst h0; simp [mid, dartRank]
  · by_cases h1 : k = 1
    · subst h1; simp [mid, dartRank]
    · by_cases h2 : k < cfg.b + 2
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [mid_two_getElem_inr cfg (some (Sum.inl 1)) none (some (Sum.inl 2)) (by omega)]
        rw [dartRank_inr_b _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
        simp [h1, h2]; omega
      · have hk2 : k = cfg.b + 2 := by omega
        subst hk2
        have hmem : mid[cfg.b + 2]'(by simp [mid]) = some (Sum.inl 2) := by simp [mid]
        rw [hmem]; simp [dartRank, h1]

private theorem dartRank_mid_2 {n : ℕ} (cfg : FourTermConfig n) {k : ℕ} (hk : k < cfg.b + 3) :
    let mid : List (FourTermConfig.ModelDart n) :=
      [some (Sum.inl 1)] ++
        ((List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
        [none, some (Sum.inl 2)]
    dartRank cfg 2 (mid[k]'(by simp [mid]; omega)) =
      if k = 0 then cfg.a + 2
      else if k < cfg.b + 1 then cfg.a + k + 3
      else if k = cfg.b + 1 then cfg.a + cfg.b + 4
      else cfg.a + cfg.b + 5 := by
  intro mid
  by_cases h0 : k = 0
  · subst h0; simp [mid, dartRank]
  · by_cases h1 : k < cfg.b + 1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [mid_one_getElem_inr cfg (some (Sum.inl 1)) [none, some (Sum.inl 2)] rfl (by omega)]
      rw [dartRank_inr_b _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
      simp [h1]; omega
    · have hle : ([some (Sum.inl 1)] ++ ((List.finRange cfg.b).map fun i : Fin cfg.b ↦
          (some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩) :
            FourTermConfig.ModelDart n))).length ≤ k := by simp; omega
      have hmem : mid[k]'(by simp [mid]; omega) =
          ([none, some (Sum.inl 2)] : List (FourTermConfig.ModelDart n))[k - (cfg.b + 1)]'(by
            simp; omega) := by
        simp only [mid, List.getElem_append_right hle]
        congr 1; simp
      by_cases h2 : k = cfg.b + 1
      · subst h2; simp [hmem, dartRank]
      · have hk2 : k = cfg.b + 2 := by omega
        subst hk2
        simp [hmem, (by omega : cfg.b + 2 - (cfg.b + 1) = 1), dartRank, h1]

private theorem dartRank_mid_3 {n : ℕ} (cfg : FourTermConfig n) {k : ℕ} (hk : k < cfg.b + 3) :
    let mid : List (FourTermConfig.ModelDart n) :=
      [some (Sum.inl 1)] ++
        ((List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)) ++
        [some (Sum.inl 2), none]
    dartRank cfg 3 (mid[k]'(by simp [mid]; omega)) =
      if k = 0 then cfg.a + 2
      else if k < cfg.b + 1 then cfg.a + k + 3
      else if k = cfg.b + 1 then cfg.a + cfg.b + 5
      else cfg.a + cfg.b + 6 := by
  intro mid
  by_cases h0 : k = 0
  · subst h0; simp [mid, dartRank]
  · by_cases h1 : k < cfg.b + 1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [mid_one_getElem_inr cfg (some (Sum.inl 1)) [some (Sum.inl 2), none] rfl (by omega)]
      rw [dartRank_inr_b _ _ _ (by dsimp only; omega) (by dsimp only; omega)]
      simp [h1]; omega
    · have hle : ([some (Sum.inl 1)] ++ ((List.finRange cfg.b).map fun i : Fin cfg.b ↦
          (some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩) :
            FourTermConfig.ModelDart n))).length ≤ k := by simp; omega
      have hmem : mid[k]'(by simp [mid]; omega) =
          ([some (Sum.inl 2), none] : List (FourTermConfig.ModelDart n))[k - (cfg.b + 1)]'(by
            simp; omega) := by
        simp only [mid, List.getElem_append_right hle]
        congr 1; simp
      by_cases h2 : k = cfg.b + 1
      · subst h2; simp [hmem, dartRank]
      · have hk2 : k = cfg.b + 2 := by omega
        subst hk2
        simp [hmem, (by omega : cfg.b + 2 - (cfg.b + 1) = 1), dartRank, h1]

private theorem dartList_mid_getElem {n : ℕ} (cfg : FourTermConfig n)
    (mid : List (FourTermConfig.ModelDart n)) (hm : mid.length = cfg.b + 3)
    {i : ℕ} (hi1 : cfg.a + 1 ≤ i) (hi2 : i < cfg.a + cfg.b + 4) :
    ([some (Sum.inl 0)] ++
        ((List.finRange cfg.a).map fun j ↦
          some (Sum.inr ⟨j.1, by have := cfg.sum_eq; omega⟩)) ++
        mid ++
        ((List.finRange cfg.c).map fun j ↦
          some (Sum.inr ⟨cfg.a + cfg.b + j.1, by have := cfg.sum_eq; omega⟩)))[i]'(by
            have := cfg.sum_eq; simp [hm]; omega) =
      mid[i - (cfg.a + 1)]'(by rw [hm]; omega) := by
  rw [List.getElem_append_left (by simp [hm]; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp

private theorem dartRank_dartList_mid_bounds {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    {i : ℕ} (hi1 : cfg.a + 1 ≤ i) (hi2 : i < cfg.a + cfg.b + 4) :
    cfg.a + 1 ≤ dartRank cfg idx ((cfg.dartList idx)[i]'(lt_length_dartList cfg idx
      (by have := cfg.sum_eq; omega))) ∧
      dartRank cfg idx ((cfg.dartList idx)[i]'(lt_length_dartList cfg idx
        (by have := cfg.sum_eq; omega))) ≤ cfg.a + cfg.b + 6 := by
  have hk : i - (cfg.a + 1) < cfg.b + 3 := by omega
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) idx with rfl | rfl | rfl | rfl
  · have hdl : (cfg.dartList 0)[i]'(lt_length_dartList cfg 0 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) hi1 hi2
    rw [hdl, dartRank_mid_0 cfg hk]; split_ifs <;> omega
  · have hdl : (cfg.dartList 1)[i]'(lt_length_dartList cfg 1 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) hi1 hi2
    rw [hdl, dartRank_mid_1 cfg hk]; split_ifs <;> omega
  · have hdl : (cfg.dartList 2)[i]'(lt_length_dartList cfg 2 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) hi1 hi2
    rw [hdl, dartRank_mid_2 cfg hk]; split_ifs <;> omega
  · have hdl : (cfg.dartList 3)[i]'(lt_length_dartList cfg 3 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) hi1 hi2
    rw [hdl, dartRank_mid_3 cfg hk]; split_ifs <;> omega

private theorem dartRank_dartList_mid_mono {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    {i₁ i₂ : ℕ} (h1 : cfg.a + 1 ≤ i₁) (h2 : i₂ < cfg.a + cfg.b + 4) (hlt : i₁ < i₂) :
    dartRank cfg idx ((cfg.dartList idx)[i₁]'(lt_length_dartList cfg idx
      (by have := cfg.sum_eq; omega))) <
      dartRank cfg idx ((cfg.dartList idx)[i₂]'(lt_length_dartList cfg idx
        (by have := cfg.sum_eq; omega))) := by
  have hk1 : i₁ - (cfg.a + 1) < cfg.b + 3 := by omega
  have hk2 : i₂ - (cfg.a + 1) < cfg.b + 3 := by omega
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) idx with rfl | rfl | rfl | rfl
  · have h1e : (cfg.dartList 0)[i₁]'(lt_length_dartList cfg 0 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) h1 (by omega)
    have h2e : (cfg.dartList 0)[i₂]'(lt_length_dartList cfg 0 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) (by omega) h2
    rw [h1e, h2e, dartRank_mid_0 cfg hk1, dartRank_mid_0 cfg hk2]; split_ifs <;> omega
  · have h1e : (cfg.dartList 1)[i₁]'(lt_length_dartList cfg 1 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) h1 (by omega)
    have h2e : (cfg.dartList 1)[i₂]'(lt_length_dartList cfg 1 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) (by omega) h2
    rw [h1e, h2e, dartRank_mid_1 cfg hk1, dartRank_mid_1 cfg hk2]; split_ifs <;> omega
  · have h1e : (cfg.dartList 2)[i₁]'(lt_length_dartList cfg 2 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) h1 (by omega)
    have h2e : (cfg.dartList 2)[i₂]'(lt_length_dartList cfg 2 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) (by omega) h2
    rw [h1e, h2e, dartRank_mid_2 cfg hk1, dartRank_mid_2 cfg hk2]; split_ifs <;> omega
  · have h1e : (cfg.dartList 3)[i₁]'(lt_length_dartList cfg 3 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) h1 (by omega)
    have h2e : (cfg.dartList 3)[i₂]'(lt_length_dartList cfg 3 (by have := cfg.sum_eq; omega)) =
        _ := dartList_mid_getElem cfg _ (by simp) (by omega) h2
    rw [h1e, h2e, dartRank_mid_3 cfg hk1, dartRank_mid_3 cfg hk2]; split_ifs <;> omega

private theorem dartRank_dartEquiv_strictMono {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    StrictMono (fun i : Fin (2 * (n + 2)) ↦ dartRank cfg idx (cfg.dartEquiv idx i)) := by
  intro i j hij
  simp only [FourTermConfig.dartEquiv_apply]
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hsum := cfg.sum_eq
  have hlt : i.1 < j.1 := hij
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hip
  · have hi_eq : (cfg.dartList idx)[i.1]'(lt_length_dartList cfg idx hi_lt) =
        (cfg.dartList idx)[0]'(lt_length_dartList cfg idx (by omega)) := by
      simp only [hi0]
    rw [hi_eq, dartRank_dartList_zero]
    by_cases hja : j.1 < cfg.a + 1
    · rw [dartRank_dartList_segA cfg idx (by omega) hja]; omega
    · by_cases hjb : j.1 < cfg.a + cfg.b + 4
      · have hb := (dartRank_dartList_mid_bounds cfg idx (by omega) hjb).1; omega
      · rw [dartRank_dartList_segC cfg idx (by omega) hj_lt]; omega
  · by_cases hia : i.1 < cfg.a + 1
    · rw [dartRank_dartList_segA cfg idx hip hia]
      by_cases hja : j.1 < cfg.a + 1
      · rw [dartRank_dartList_segA cfg idx (by omega) hja]; omega
      · by_cases hjb : j.1 < cfg.a + cfg.b + 4
        · have hb := (dartRank_dartList_mid_bounds cfg idx (by omega) hjb).1; omega
        · rw [dartRank_dartList_segC cfg idx (by omega) hj_lt]; omega
    · by_cases hib : i.1 < cfg.a + cfg.b + 4
      · by_cases hjb : j.1 < cfg.a + cfg.b + 4
        · exact dartRank_dartList_mid_mono cfg idx (by omega) hjb hlt
        · have hb := (dartRank_dartList_mid_bounds cfg idx (by omega) hib).2
          rw [dartRank_dartList_segC cfg idx (by omega) hj_lt]
          omega
      · rw [dartRank_dartList_segC cfg idx (by omega) hi_lt,
          dartRank_dartList_segC cfg idx (by omega) hj_lt]
        omega

private theorem dartRank_dartEquiv_lt_iff {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (i j : Fin (2 * (n + 2))) :
    dartRank cfg idx (cfg.dartEquiv idx i) < dartRank cfg idx (cfg.dartEquiv idx j) ↔ i < j := by
  have hsm := dartRank_dartEquiv_strictMono cfg idx
  constructor
  · intro hlt
    by_contra hle
    exact absurd hlt (not_lt.mpr (hsm.monotone (not_lt.mp hle)))
  · exact fun h ↦ hsm h

/-! ### 2. Decomposition of `SplitSet (cfg.diagram idx)` -/

private noncomputable def splitSetConfigEquiv {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    SplitSet cfg.matching × Bool × Bool ≃ SplitSet (cfg.diagram idx) where
  toFun := fun ⟨U, b₀, b₁⟩ ↦
    ⟨Finset.univ.filter fun i : Fin (2 * (n + 2)) ↦
        (match cfg.dartEquiv idx i with
          | none => b₀
          | some (Sum.inl ⟨0, _⟩) => b₀
          | some (Sum.inl ⟨1, _⟩) => b₁
          | some (Sum.inl ⟨2, _⟩) => b₁
          | some (Sum.inr u) => decide (u ∈ U.1)) = true,
      fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : (FourTermConfig.modelMatching cfg.matching).val (cfg.dartEquiv idx i) =
            cfg.dartEquiv idx ((cfg.diagram idx).val i) :=
          (cfg.diagram_val_eq_iff idx i ((cfg.diagram idx).val i)).mp rfl
        rcases hdi : cfg.dartEquiv idx i with _ | ⟨k | u⟩
        · rw [hdi, FourTermConfig.modelMatching_none] at hval
          rw [← hval]
        · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
          · rw [hdi, FourTermConfig.modelMatching_inl_zero] at hval
            rw [← hval]
          · rw [hdi, FourTermConfig.modelMatching_inl_one] at hval
            rw [← hval]
          · rw [hdi, FourTermConfig.modelMatching_inl_two] at hval
            rw [← hval]
        · rw [hdi, FourTermConfig.modelMatching_inr] at hval
          rw [← hval]
          simp only [decide_eq_true_eq, U.2 u]⟩
  invFun := fun S ↦
    (⟨Finset.univ.filter fun u : Fin (2 * n) ↦
          (cfg.dartEquiv idx).symm (some (Sum.inr u)) ∈ S.1, fun u ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval := (cfg.diagram_val_eq_iff idx
          ((cfg.dartEquiv idx).symm (some (Sum.inr u)))
          ((cfg.dartEquiv idx).symm (some (Sum.inr (cfg.matching.val u))))).mpr (by
            simp only [Equiv.apply_symm_apply, FourTermConfig.modelMatching_inr])
        rw [← hval]
        exact S.2 _⟩,
      decide ((cfg.dartEquiv idx).symm none ∈ S.1),
      decide ((cfg.dartEquiv idx).symm (some (Sum.inl 1)) ∈ S.1))
  left_inv := fun ⟨U, b₀, b₁⟩ ↦ by
    ext u
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
        decide_eq_true_eq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      cases b₀ <;> rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      cases b₁ <;> rfl
  right_inv := fun S ↦ Subtype.ext (by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdi : cfg.dartEquiv idx i with _ | ⟨k | u⟩
    · have hi : i = (cfg.dartEquiv idx).symm none := (Equiv.eq_symm_apply _).mpr hdi
      simp [hi]
    · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
      · have h01 : (cfg.diagram idx).val ((cfg.dartEquiv idx).symm none) = i :=
          (cfg.diagram_val_eq_iff idx _ i).mpr (by
            rw [Equiv.apply_symm_apply, hdi, FourTermConfig.modelMatching_none])
        have hs := S.2 ((cfg.dartEquiv idx).symm none)
        rw [h01] at hs
        simp [hs]
      · have hi : i = (cfg.dartEquiv idx).symm (some (Sum.inl 1)) :=
          (Equiv.eq_symm_apply _).mpr hdi
        simp [hi]
      · have h12 : (cfg.diagram idx).val ((cfg.dartEquiv idx).symm (some (Sum.inl 1))) = i :=
          (cfg.diagram_val_eq_iff idx _ i).mpr (by
            rw [Equiv.apply_symm_apply, hdi, FourTermConfig.modelMatching_inl_one])
        have hs := S.2 ((cfg.dartEquiv idx).symm (some (Sum.inl 1)))
        rw [h12] at hs
        simp [hs]
    · have hi : i = (cfg.dartEquiv idx).symm (some (Sum.inr u)) :=
        (Equiv.eq_symm_apply _).mpr hdi
      simp [← hi])

private theorem splitSetConfigEquiv_compl {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (U : SplitSet cfg.matching) (b₀ b₁ : Bool) :
    (splitSetConfigEquiv cfg idx (U, b₀, b₁)).1ᶜ =
      (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, !b₀, !b₁)).1 := by
  ext i
  simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases cfg.dartEquiv idx i with _ | ⟨k | u⟩
  · cases b₀ <;> simp
  · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
    · cases b₀ <;> simp
    · cases b₁ <;> simp
    · cases b₁ <;> simp
  · simp

/-! ### 3. Cancellation for Separated Special Chords (`b₀ ≠ b₁`) -/

private theorem dartRank_0_lt_1_of_sep {n : ℕ} (cfg : FourTermConfig n)
    (d₁ d₂ : FourTermConfig.ModelDart n)
    (h1 : ¬ (d₁ = none ∧ d₂ = some (Sum.inl 1)))
    (h2 : ¬ (d₁ = some (Sum.inl 1) ∧ d₂ = none)) :
    dartRank cfg 0 d₁ < dartRank cfg 0 d₂ ↔ dartRank cfg 1 d₁ < dartRank cfg 1 d₂ := by
  rcases d₁ with _ | ⟨k₁ | u₁⟩ <;> rcases d₂ with _ | ⟨k₂ | u₂⟩
  · simp [dartRank]
  · fin_cases k₂
    · simp only [dartRank]; constructor <;> intro <;> omega
    · exfalso; exact h1 ⟨rfl, rfl⟩
    · simp only [dartRank]; constructor <;> intro <;> omega
  · simp only [dartRank]
    split_ifs <;> omega
  · fin_cases k₁
    · simp only [dartRank]; constructor <;> intro <;> omega
    · exfalso; exact h2 ⟨rfl, rfl⟩
    · simp only [dartRank]; constructor <;> intro <;> omega
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [dartRank]
  · fin_cases k₁ <;> simp [dartRank]
  · simp only [dartRank]
    split_ifs <;> omega
  · fin_cases k₂ <;> simp [dartRank]
  · simp only [dartRank]

private theorem dartRank_2_lt_3_of_sep {n : ℕ} (cfg : FourTermConfig n)
    (d₁ d₂ : FourTermConfig.ModelDart n)
    (h1 : ¬ (d₁ = none ∧ d₂ = some (Sum.inl 2)))
    (h2 : ¬ (d₁ = some (Sum.inl 2) ∧ d₂ = none)) :
    dartRank cfg 2 d₁ < dartRank cfg 2 d₂ ↔ dartRank cfg 3 d₁ < dartRank cfg 3 d₂ := by
  rcases d₁ with _ | ⟨k₁ | u₁⟩ <;> rcases d₂ with _ | ⟨k₂ | u₂⟩
  · simp [dartRank]
  · fin_cases k₂
    · simp only [dartRank]; constructor <;> intro <;> omega
    · simp only [dartRank]; constructor <;> intro <;> omega
    · exfalso; exact h1 ⟨rfl, rfl⟩
  · simp only [dartRank]
    split_ifs <;> omega
  · fin_cases k₁
    · simp only [dartRank]; constructor <;> intro <;> omega
    · simp only [dartRank]; constructor <;> intro <;> omega
    · exfalso; exact h2 ⟨rfl, rfl⟩
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [dartRank]
  · fin_cases k₁ <;> simp [dartRank]
  · simp only [dartRank]
    split_ifs <;> omega
  · fin_cases k₂ <;> simp [dartRank]
  · simp only [dartRank]

private theorem restrictMatching_config_adj_01 {n : ℕ} (cfg : FourTermConfig n)
    (T₀ T₁ : Finset (Fin (2 * (n + 2))))
    (hT₀ : ∀ x, (cfg.diagram 0).val x ∈ T₀ ↔ x ∈ T₀)
    (hT₁ : ∀ x, (cfg.diagram 1).val x ∈ T₁ ↔ x ∈ T₁)
    (hmem : ∀ d : FourTermConfig.ModelDart n,
      (cfg.dartEquiv 0).symm d ∈ T₀ ↔ (cfg.dartEquiv 1).symm d ∈ T₁)
    (hsep : (cfg.dartEquiv 0).symm none ∈ T₀ →
      (cfg.dartEquiv 0).symm (some (Sum.inl 1)) ∉ T₀) :
    ∃ _ : T₀.card / 2 = T₁.card / 2,
      HEq (ChordDiagram.mk (restrictMatching (cfg.diagram 0) T₀ hT₀))
        (ChordDiagram.mk (restrictMatching (cfg.diagram 1) T₁ hT₁)) := by
  let e : T₀ ≃ T₁ :=
    { toFun := fun x ↦
        ⟨(cfg.dartEquiv 1).symm (cfg.dartEquiv 0 x.1), by
          rw [← hmem, Equiv.symm_apply_apply]; exact x.2⟩
      invFun := fun y ↦
        ⟨(cfg.dartEquiv 0).symm (cfg.dartEquiv 1 y.1), by
          rw [hmem, Equiv.symm_apply_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; simp only [Equiv.apply_symm_apply,
        Equiv.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by dsimp only; simp only [Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]) }
  have hTcard : T₀.card = T₁.card := by
    rw [← Fintype.card_coe T₀, Fintype.card_congr e, Fintype.card_coe T₁]
  have hcard : T₀.card / 2 = T₁.card / 2 := congrArg (· / 2) hTcard
  refine ⟨hcard, ?_⟩
  have he_perm : ∀ x : T₀, (cfg.diagram 1).val (e x).1 =
      (e ⟨(cfg.diagram 0).val x.1, (hT₀ x.1).mpr x.2⟩).1 := fun x ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    rw [cfg.diagram_val_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (cfg.diagram_val_eq_iff 0 x.1 _).mp rfl
  have he_mono : StrictMono (fun i : Fin (2 * (T₀.card / 2)) ↦
      (e (restrictEquiv (cfg.diagram 0) T₀ hT₀ i) : Fin (2 * (n + 2)))) := by
    intro a b hab
    let xa := restrictEquiv (cfg.diagram 0) T₀ hT₀ a
    let xb := restrictEquiv (cfg.diagram 0) T₀ hT₀ b
    have hlt : xa.1 < xb.1 := restrictEquiv_strictMono (cfg.diagram 0) T₀ hT₀ hab
    have hrank0 := (dartRank_dartEquiv_lt_iff cfg 0 xa.1 xb.1).mpr hlt
    have hn1 : ¬ (cfg.dartEquiv 0 xa.1 = none ∧
        cfg.dartEquiv 0 xb.1 = some (Sum.inl 1)) := by
      rintro ⟨ha, hb⟩
      have hxa : (cfg.dartEquiv 0).symm none = xa.1 := (Equiv.symm_apply_eq _).mpr ha.symm
      have hxb : (cfg.dartEquiv 0).symm (some (Sum.inl 1)) = xb.1 :=
        (Equiv.symm_apply_eq _).mpr hb.symm
      exact hsep (hxa ▸ xa.2) (hxb ▸ xb.2)
    have hn2 : ¬ (cfg.dartEquiv 0 xa.1 = some (Sum.inl 1) ∧
        cfg.dartEquiv 0 xb.1 = none) := by
      rintro ⟨ha, hb⟩
      have hxa : (cfg.dartEquiv 0).symm (some (Sum.inl 1)) = xa.1 :=
        (Equiv.symm_apply_eq _).mpr ha.symm
      have hxb : (cfg.dartEquiv 0).symm none = xb.1 := (Equiv.symm_apply_eq _).mpr hb.symm
      exact hsep (hxb ▸ xb.2) (hxa ▸ xa.2)
    have hrank1 := (dartRank_0_lt_1_of_sep cfg _ _ hn1 hn2).mp hrank0
    change (cfg.dartEquiv 1).symm (cfg.dartEquiv 0 xa.1) <
      (cfg.dartEquiv 1).symm (cfg.dartEquiv 0 xb.1)
    rw [← dartRank_dartEquiv_lt_iff cfg 1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hrank1
  have heq := restrictMatching_eq_of_strictMono (cfg.diagram 0) (cfg.diagram 1) T₀ T₁
    hT₀ hT₁ hcard e he_perm he_mono
  have hcd := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram hcard] at hcd
  exact (eqRec_heq hcard _).symm.trans (heq_of_eq hcd)

private theorem restrictMatching_config_adj_23 {n : ℕ} (cfg : FourTermConfig n)
    (T₂ T₃ : Finset (Fin (2 * (n + 2))))
    (hT₂ : ∀ x, (cfg.diagram 2).val x ∈ T₂ ↔ x ∈ T₂)
    (hT₃ : ∀ x, (cfg.diagram 3).val x ∈ T₃ ↔ x ∈ T₃)
    (hmem : ∀ d : FourTermConfig.ModelDart n,
      (cfg.dartEquiv 2).symm d ∈ T₂ ↔ (cfg.dartEquiv 3).symm d ∈ T₃)
    (hsep : (cfg.dartEquiv 2).symm none ∈ T₂ →
      (cfg.dartEquiv 2).symm (some (Sum.inl 2)) ∉ T₂) :
    ∃ _ : T₂.card / 2 = T₃.card / 2,
      HEq (ChordDiagram.mk (restrictMatching (cfg.diagram 2) T₂ hT₂))
        (ChordDiagram.mk (restrictMatching (cfg.diagram 3) T₃ hT₃)) := by
  let e : T₂ ≃ T₃ :=
    { toFun := fun x ↦
        ⟨(cfg.dartEquiv 3).symm (cfg.dartEquiv 2 x.1), by
          rw [← hmem, Equiv.symm_apply_apply]; exact x.2⟩
      invFun := fun y ↦
        ⟨(cfg.dartEquiv 2).symm (cfg.dartEquiv 3 y.1), by
          rw [hmem, Equiv.symm_apply_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; simp only [Equiv.apply_symm_apply,
        Equiv.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by dsimp only; simp only [Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]) }
  have hTcard : T₂.card = T₃.card := by
    rw [← Fintype.card_coe T₂, Fintype.card_congr e, Fintype.card_coe T₃]
  have hcard : T₂.card / 2 = T₃.card / 2 := congrArg (· / 2) hTcard
  refine ⟨hcard, ?_⟩
  have he_perm : ∀ x : T₂, (cfg.diagram 3).val (e x).1 =
      (e ⟨(cfg.diagram 2).val x.1, (hT₂ x.1).mpr x.2⟩).1 := fun x ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    rw [cfg.diagram_val_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (cfg.diagram_val_eq_iff 2 x.1 _).mp rfl
  have he_mono : StrictMono (fun i : Fin (2 * (T₂.card / 2)) ↦
      (e (restrictEquiv (cfg.diagram 2) T₂ hT₂ i) : Fin (2 * (n + 2)))) := by
    intro a b hab
    let xa := restrictEquiv (cfg.diagram 2) T₂ hT₂ a
    let xb := restrictEquiv (cfg.diagram 2) T₂ hT₂ b
    have hlt : xa.1 < xb.1 := restrictEquiv_strictMono (cfg.diagram 2) T₂ hT₂ hab
    have hrank2 := (dartRank_dartEquiv_lt_iff cfg 2 xa.1 xb.1).mpr hlt
    have hn1 : ¬ (cfg.dartEquiv 2 xa.1 = none ∧
        cfg.dartEquiv 2 xb.1 = some (Sum.inl 2)) := by
      rintro ⟨ha, hb⟩
      have hxa : (cfg.dartEquiv 2).symm none = xa.1 := (Equiv.symm_apply_eq _).mpr ha.symm
      have hxb : (cfg.dartEquiv 2).symm (some (Sum.inl 2)) = xb.1 :=
        (Equiv.symm_apply_eq _).mpr hb.symm
      exact hsep (hxa ▸ xa.2) (hxb ▸ xb.2)
    have hn2 : ¬ (cfg.dartEquiv 2 xa.1 = some (Sum.inl 2) ∧
        cfg.dartEquiv 2 xb.1 = none) := by
      rintro ⟨ha, hb⟩
      have hxa : (cfg.dartEquiv 2).symm (some (Sum.inl 2)) = xa.1 :=
        (Equiv.symm_apply_eq _).mpr ha.symm
      have hxb : (cfg.dartEquiv 2).symm none = xb.1 := (Equiv.symm_apply_eq _).mpr hb.symm
      exact hsep (hxb ▸ xb.2) (hxa ▸ xa.2)
    have hrank3 := (dartRank_2_lt_3_of_sep cfg _ _ hn1 hn2).mp hrank2
    change (cfg.dartEquiv 3).symm (cfg.dartEquiv 2 xa.1) <
      (cfg.dartEquiv 3).symm (cfg.dartEquiv 2 xb.1)
    rw [← dartRank_dartEquiv_lt_iff cfg 3, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hrank3
  have heq := restrictMatching_eq_of_strictMono (cfg.diagram 2) (cfg.diagram 3) T₂ T₃
    hT₂ hT₃ hcard e he_perm he_mono
  have hcd := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram hcard] at hcd
  exact (eqRec_heq hcard _).symm.trans (heq_of_eq hcd)

/-! ### 4. Restricted Configurations for `(false, false)` and `(true, true)` -/

private noncomputable def restrictConfig {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) :
    FourTermConfig (U.card / 2) where
  a := (U.filter fun u : Fin (2 * n) ↦ u.1 < cfg.a).card
  b := (U.filter fun u : Fin (2 * n) ↦ cfg.a ≤ u.1 ∧ u.1 < cfg.a + cfg.b).card
  c := (U.filter fun u : Fin (2 * n) ↦ cfg.a + cfg.b ≤ u.1).card
  sum_eq := by
    have h1 := Finset.card_filter_add_card_filter_not (fun u : Fin (2 * n) ↦ u.1 < cfg.a) (s := U)
    have h2 := Finset.card_filter_add_card_filter_not
      (fun u : Fin (2 * n) ↦ u.1 < cfg.a + cfg.b)
      (s := U.filter fun u : Fin (2 * n) ↦ ¬ u.1 < cfg.a)
    have hb : (U.filter fun u : Fin (2 * n) ↦ cfg.a ≤ u.1 ∧ u.1 < cfg.a + cfg.b) =
        (U.filter fun u : Fin (2 * n) ↦ ¬ u.1 < cfg.a).filter
          (fun u : Fin (2 * n) ↦ u.1 < cfg.a + cfg.b) := by
      ext u; simp only [Finset.mem_filter, not_lt, and_assoc]
    have hc : (U.filter fun u : Fin (2 * n) ↦ cfg.a + cfg.b ≤ u.1) =
        (U.filter fun u : Fin (2 * n) ↦ ¬ u.1 < cfg.a).filter
          (fun u : Fin (2 * n) ↦ ¬ u.1 < cfg.a + cfg.b) := by
      ext u; simp only [Finset.mem_filter, not_lt]
      exact ⟨fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    have hcard := two_mul_half_card hU
    rw [hb, hc]
    omega
  matching := restrictMatching cfg.matching U hU

private theorem card_filter_lt_of_downward {N : ℕ} (T : Finset (Fin N))
    (hdown : ∀ ⦃i j : Fin N⦄, i ≤ j → j ∈ T → i ∈ T) (j : Fin N) :
    j ∈ T ↔ j.1 < T.card := by
  constructor
  · intro hj
    let f : Fin (j.1 + 1) → T := fun x ↦
      ⟨⟨x.1, by omega⟩, hdown (Fin.mk_le_mk.mpr (by omega)) hj⟩
    have hinj : Function.Injective f := fun a b hab ↦
      Fin.ext (by simpa [f] using congrArg (fun z : T ↦ z.1.1) hab)
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  · intro hlt
    by_contra hj
    let g : T → Fin j.1 := fun x ↦
      ⟨x.1.1, by
        have hnot : ¬ j ≤ x.1 := fun h ↦ hj (hdown h x.2)
        rw [Fin.le_def, not_le] at hnot
        exact hnot⟩
    have hinj : Function.Injective g := fun a b hab ↦
      Subtype.ext (Fin.ext (by simpa [g] using congrArg Fin.val hab))
    have hle := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    omega

private theorem restrictEquiv_lt_threshold {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (U : Finset (Fin (2 * n))) (hU : ∀ x, p.val x ∈ U ↔ x ∈ U) (K : ℕ)
    (j : Fin (2 * (U.card / 2))) :
    (restrictEquiv p U hU j).1.1 < K ↔ j.1 < (U.filter fun u : Fin (2 * n) ↦ u.1 < K).card := by
  let r := restrictEquiv p U hU
  let T : Finset (Fin (2 * (U.card / 2))) := Finset.univ.filter fun i ↦ (r i).1.1 < K
  let e : T ≃ ↥(U.filter fun u : Fin (2 * n) ↦ u.1 < K) :=
    { toFun := fun i ↦ ⟨(r i.1).1, Finset.mem_filter.mpr ⟨(r i.1).2,
        (Finset.mem_filter.mp i.2).2⟩⟩
      invFun := fun u ↦ ⟨r.symm ⟨u.1, (Finset.mem_filter.mp u.2).1⟩, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp u.2).2⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun u ↦ Subtype.ext (by simp) }
  have hTcard : T.card = (U.filter fun u : Fin (2 * n) ↦ u.1 < K).card := by
    rw [← Fintype.card_coe T, Fintype.card_congr e, Fintype.card_coe]
  rw [← hTcard]
  have hjmem : j ∈ T ↔ (r j).1.1 < K := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hjmem]
  exact card_filter_lt_of_downward T (fun i₁ i₂ hi h₂ ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h₂ ⊢
    have hm := (restrictEquiv_strictMono p U hU).monotone hi
    change (r i₁).1.1 ≤ (r i₂).1.1 at hm
    omega) j

private theorem restrictConfig_lt_a {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (j : Fin (2 * (U.card / 2))) :
    j.1 < (restrictConfig cfg U hU).a ↔ (restrictEquiv cfg.matching U hU j).1.1 < cfg.a :=
  (restrictEquiv_lt_threshold cfg.matching U hU cfg.a j).symm

private theorem restrictConfig_lt_ab {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (j : Fin (2 * (U.card / 2))) :
    j.1 < (restrictConfig cfg U hU).a + (restrictConfig cfg U hU).b ↔
      (restrictEquiv cfg.matching U hU j).1.1 < cfg.a + cfg.b := by
  have hab : (restrictConfig cfg U hU).a + (restrictConfig cfg U hU).b =
      (U.filter fun u : Fin (2 * n) ↦ u.1 < cfg.a + cfg.b).card := by
    dsimp only [restrictConfig]
    have hdisj : Disjoint
        (U.filter fun u : Fin (2 * n) ↦ u.1 < cfg.a)
        (U.filter fun u : Fin (2 * n) ↦ cfg.a ≤ u.1 ∧ u.1 < cfg.a + cfg.b) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [Finset.mem_filter] at hu1 hu2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases ha : u.1 < cfg.a
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr ⟨h1, by omega, h2⟩
  rw [hab]
  exact (restrictEquiv_lt_threshold cfg.matching U hU (cfg.a + cfg.b) j).symm

private noncomputable def liftModelDart {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) :
    FourTermConfig.ModelDart (U.card / 2) → FourTermConfig.ModelDart n
  | none => none
  | some (Sum.inl k) => some (Sum.inl k)
  | some (Sum.inr j) => some (Sum.inr (restrictEquiv cfg.matching U hU j).1)

private theorem liftModelDart_lt_inr_inr {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) (idx : Fin 4)
    (j₁ j₂ : Fin (2 * (U.card / 2))) :
    dartRank (restrictConfig cfg U hU) idx (some (Sum.inr j₁)) <
        dartRank (restrictConfig cfg U hU) idx (some (Sum.inr j₂)) →
      dartRank cfg idx (liftModelDart cfg U hU (some (Sum.inr j₁))) <
        dartRank cfg idx (liftModelDart cfg U hU (some (Sum.inr j₂))) := by
  have hr : j₁ < j₂ → (restrictEquiv cfg.matching U hU j₁).1.1 <
      (restrictEquiv cfg.matching U hU j₂).1.1 := fun h ↦ restrictEquiv_strictMono _ _ _ h
  dsimp only [liftModelDart]
  by_cases h1a : j₁.1 < (restrictConfig cfg U hU).a <;>
    by_cases h1ab : j₁.1 < (restrictConfig cfg U hU).a + (restrictConfig cfg U hU).b <;>
    by_cases h2a : j₂.1 < (restrictConfig cfg U hU).a <;>
    by_cases h2ab : j₂.1 < (restrictConfig cfg U hU).a + (restrictConfig cfg U hU).b
  all_goals try (exfalso; omega)
  all_goals first
    | (rw [dartRank_inr_a (restrictConfig cfg U hU) idx j₁ h1a,
        dartRank_inr_a (restrictConfig cfg U hU) idx j₂ h2a,
        dartRank_inr_a cfg idx _ ((restrictConfig_lt_a cfg U hU j₁).mp h1a),
        dartRank_inr_a cfg idx _ ((restrictConfig_lt_a cfg U hU j₂).mp h2a)]
       intro hlt; have := hr (Fin.mk_lt_mk.mpr (by omega)); omega)
    | (rw [dartRank_inr_a (restrictConfig cfg U hU) idx j₁ h1a,
        dartRank_inr_b (restrictConfig cfg U hU) idx j₂ (by omega) h2ab,
        dartRank_inr_a cfg idx _ ((restrictConfig_lt_a cfg U hU j₁).mp h1a),
        dartRank_inr_b cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j₂).not.mp h2a))
          ((restrictConfig_lt_ab cfg U hU j₂).mp h2ab)]
       have := (restrictConfig_lt_a cfg U hU j₁).mp h1a
       have := Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j₂).not.mp h2a); omega)
    | (rw [dartRank_inr_a (restrictConfig cfg U hU) idx j₁ h1a,
        dartRank_inr_c (restrictConfig cfg U hU) idx j₂ (by omega),
        dartRank_inr_a cfg idx _ ((restrictConfig_lt_a cfg U hU j₁).mp h1a),
        dartRank_inr_c cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₂).not.mp h2ab))]
       have := (restrictConfig_lt_a cfg U hU j₁).mp h1a
       have := Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₂).not.mp h2ab); omega)
    | (rw [dartRank_inr_b (restrictConfig cfg U hU) idx j₁ (by omega) h1ab,
        dartRank_inr_a (restrictConfig cfg U hU) idx j₂ h2a]; omega)
    | (rw [dartRank_inr_c (restrictConfig cfg U hU) idx j₁ (by omega),
        dartRank_inr_a (restrictConfig cfg U hU) idx j₂ h2a]; omega)
    | (rw [dartRank_inr_b (restrictConfig cfg U hU) idx j₁ (by omega) h1ab,
        dartRank_inr_b (restrictConfig cfg U hU) idx j₂ (by omega) h2ab,
        dartRank_inr_b cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j₁).not.mp h1a))
          ((restrictConfig_lt_ab cfg U hU j₁).mp h1ab),
        dartRank_inr_b cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j₂).not.mp h2a))
          ((restrictConfig_lt_ab cfg U hU j₂).mp h2ab)]
       intro hlt; have := hr (Fin.mk_lt_mk.mpr (by omega)); omega)
    | (rw [dartRank_inr_b (restrictConfig cfg U hU) idx j₁ (by omega) h1ab,
        dartRank_inr_c (restrictConfig cfg U hU) idx j₂ (by omega),
        dartRank_inr_b cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j₁).not.mp h1a))
          ((restrictConfig_lt_ab cfg U hU j₁).mp h1ab),
        dartRank_inr_c cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₂).not.mp h2ab))]
       have := (restrictConfig_lt_ab cfg U hU j₁).mp h1ab
       have := Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₂).not.mp h2ab); omega)
    | (rw [dartRank_inr_c (restrictConfig cfg U hU) idx j₁ (by omega),
        dartRank_inr_b (restrictConfig cfg U hU) idx j₂ (by omega) h2ab]; omega)
    | (rw [dartRank_inr_c (restrictConfig cfg U hU) idx j₁ (by omega),
        dartRank_inr_c (restrictConfig cfg U hU) idx j₂ (by omega),
        dartRank_inr_c cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₁).not.mp h1ab)),
        dartRank_inr_c cfg idx _
          (Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j₂).not.mp h2ab))]
       intro hlt; have := hr (Fin.mk_lt_mk.mpr (by omega)); omega)

private theorem liftModelDart_lt_spec_inr {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) (idx : Fin 4)
    (d : FourTermConfig.ModelDart (U.card / 2)) (hd : ∀ j, d ≠ some (Sum.inr j))
    (j : Fin (2 * (U.card / 2))) :
    (dartRank (restrictConfig cfg U hU) idx d <
        dartRank (restrictConfig cfg U hU) idx (some (Sum.inr j)) →
      dartRank cfg idx (liftModelDart cfg U hU d) <
        dartRank cfg idx (liftModelDart cfg U hU (some (Sum.inr j)))) ∧
    (dartRank (restrictConfig cfg U hU) idx (some (Sum.inr j)) <
        dartRank (restrictConfig cfg U hU) idx d →
      dartRank cfg idx (liftModelDart cfg U hU (some (Sum.inr j))) <
        dartRank cfg idx (liftModelDart cfg U hU d)) := by
  dsimp only [liftModelDart]
  by_cases ha : j.1 < (restrictConfig cfg U hU).a
  · have ha' := (restrictConfig_lt_a cfg U hU j).mp ha
    rw [dartRank_inr_a (restrictConfig cfg U hU) idx j ha,
      dartRank_inr_a cfg idx (restrictEquiv cfg.matching U hU j).1 ha']
    rcases d with _ | ⟨k | j'⟩
    · fin_cases idx <;> (simp only [dartRank]; constructor <;> intro <;> omega)
    · fin_cases k <;> (simp only [dartRank]; constructor <;> intro <;> omega)
    · exact absurd rfl (hd j')
  · by_cases hab : j.1 < (restrictConfig cfg U hU).a + (restrictConfig cfg U hU).b
    · have ha' := Nat.not_lt.mp ((restrictConfig_lt_a cfg U hU j).not.mp ha)
      have hab' := (restrictConfig_lt_ab cfg U hU j).mp hab
      rw [dartRank_inr_b (restrictConfig cfg U hU) idx j (Nat.not_lt.mp ha) hab,
        dartRank_inr_b cfg idx (restrictEquiv cfg.matching U hU j).1 ha' hab']
      rcases d with _ | ⟨k | j'⟩
      · fin_cases idx <;> (simp only [dartRank]; constructor <;> intro <;> omega)
      · fin_cases k <;> (simp only [dartRank]; constructor <;> intro <;> omega)
      · exact absurd rfl (hd j')
    · have hab' := Nat.not_lt.mp ((restrictConfig_lt_ab cfg U hU j).not.mp hab)
      rw [dartRank_inr_c (restrictConfig cfg U hU) idx j (Nat.not_lt.mp hab),
        dartRank_inr_c cfg idx (restrictEquiv cfg.matching U hU j).1 hab']
      rcases d with _ | ⟨k | j'⟩
      · fin_cases idx <;> (simp only [dartRank]; constructor <;> intro <;> omega)
      · fin_cases k <;> (simp only [dartRank]; constructor <;> intro <;> omega)
      · exact absurd rfl (hd j')

private theorem liftModelDart_lt_of_dartRank_lt {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) (idx : Fin 4)
    (d₁ d₂ : FourTermConfig.ModelDart (U.card / 2)) :
    dartRank (restrictConfig cfg U hU) idx d₁ < dartRank (restrictConfig cfg U hU) idx d₂ →
      dartRank cfg idx (liftModelDart cfg U hU d₁) <
        dartRank cfg idx (liftModelDart cfg U hU d₂) := by
  rcases d₁ with _ | ⟨k₁ | j₁⟩ <;> rcases d₂ with _ | ⟨k₂ | j₂⟩
  · simp [dartRank]
  · fin_cases idx <;> fin_cases k₂ <;> simp [dartRank, liftModelDart] <;> omega
  · exact (liftModelDart_lt_spec_inr cfg U hU idx none (fun _ h ↦ by cases h) j₂).1
  · fin_cases idx <;> fin_cases k₁ <;> simp [dartRank, liftModelDart] <;> omega
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [dartRank, liftModelDart] <;> omega
  · fin_cases k₁ <;>
      exact (liftModelDart_lt_spec_inr cfg U hU idx _ (fun _ h ↦ by cases h) j₂).1
  · exact (liftModelDart_lt_spec_inr cfg U hU idx none (fun _ h ↦ by cases h) j₁).2
  · fin_cases k₂ <;>
      exact (liftModelDart_lt_spec_inr cfg U hU idx _ (fun _ h ↦ by cases h) j₁).2
  · exact liftModelDart_lt_inr_inr cfg U hU idx j₁ j₂

private noncomputable def bgDartToU {n : ℕ} (U : Finset (Fin (2 * n))) :
    (d : FourTermConfig.ModelDart n) → (∃ u ∈ U, d = some (Sum.inr u)) → U
  | some (Sum.inr u), h => ⟨u, by rcases h with ⟨u', hu', h'⟩; cases h'; exact hu'⟩
  | none, h => False.elim (by rcases h with ⟨_, _, h'⟩; cases h')
  | some (Sum.inl _), h => False.elim (by rcases h with ⟨_, _, h'⟩; cases h')

private theorem bgDartToU_eq {n : ℕ} (U : Finset (Fin (2 * n)))
    (d : FourTermConfig.ModelDart n) (h : ∃ u ∈ U, d = some (Sum.inr u))
    {u : Fin (2 * n)} (hd : d = some (Sum.inr u)) :
    (bgDartToU U d h).1 = u := by
  subst hd; rfl

private theorem restrictMatching_config_bg {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (T : Finset (Fin (2 * (n + 2))))
    (hT : ∀ x, (cfg.diagram idx).val x ∈ T ↔ x ∈ T)
    (hTdef : ∀ i : Fin (2 * (n + 2)), i ∈ T ↔
      ∃ u ∈ U, cfg.dartEquiv idx i = some (Sum.inr u)) :
    ∃ _ : T.card / 2 = U.card / 2,
      HEq (ChordDiagram.mk (restrictMatching (cfg.diagram idx) T hT))
        (ChordDiagram.mk (restrictMatching cfg.matching U hU)) := by
  let e : T ≃ U :=
    { toFun := fun x ↦ bgDartToU U (cfg.dartEquiv idx x.1) ((hTdef x.1).mp x.2)
      invFun := fun u ↦
        ⟨(cfg.dartEquiv idx).symm (some (Sum.inr u.1)),
          (hTdef _).mpr ⟨u.1, u.2, Equiv.apply_symm_apply _ _⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        obtain ⟨u, _, hdu⟩ := (hTdef x.1).mp x.2
        have h1 : (bgDartToU U (cfg.dartEquiv idx x.1) ((hTdef x.1).mp x.2)).1 = u :=
          bgDartToU_eq U _ _ hdu
        rw [h1, ← hdu, Equiv.symm_apply_apply])
      right_inv := fun u ↦ Subtype.ext (by
        dsimp only
        exact bgDartToU_eq U _ _ (Equiv.apply_symm_apply _ _)) }
  have hTcard : T.card = U.card := by
    rw [← Fintype.card_coe T, Fintype.card_congr e, Fintype.card_coe U]
  have hcard : T.card / 2 = U.card / 2 := congrArg (· / 2) hTcard
  refine ⟨hcard, ?_⟩
  have he_perm : ∀ x : T, cfg.matching.val (e x).1 =
      (e ⟨(cfg.diagram idx).val x.1, (hT x.1).mpr x.2⟩).1 := fun x ↦ by
    obtain ⟨u, _, hdu⟩ := (hTdef x.1).mp x.2
    have hd2 : cfg.dartEquiv idx ((cfg.diagram idx).val x.1) =
        some (Sum.inr (cfg.matching.val u)) := by
      have h := (cfg.diagram_val_eq_iff idx x.1 ((cfg.diagram idx).val x.1)).mp rfl
      rw [hdu, FourTermConfig.modelMatching_inr] at h
      exact h.symm
    have h1 : (e x).1 = u := bgDartToU_eq U _ _ hdu
    have h2 : (e ⟨(cfg.diagram idx).val x.1, (hT x.1).mpr x.2⟩).1 = cfg.matching.val u :=
      bgDartToU_eq U _ _ hd2
    rw [h1, h2]
  have he_mono : StrictMono (fun i : Fin (2 * (T.card / 2)) ↦
      (e (restrictEquiv (cfg.diagram idx) T hT i) : Fin (2 * n))) := by
    intro a b hab
    let xa := restrictEquiv (cfg.diagram idx) T hT a
    let xb := restrictEquiv (cfg.diagram idx) T hT b
    have hlt : xa.1 < xb.1 := restrictEquiv_strictMono (cfg.diagram idx) T hT hab
    have hrank := (dartRank_dartEquiv_lt_iff cfg idx xa.1 xb.1).mpr hlt
    obtain ⟨ua, _, hda⟩ := (hTdef xa.1).mp xa.2
    obtain ⟨ub, _, hdb⟩ := (hTdef xb.1).mp xb.2
    have h1 : (e xa).1 = ua := bgDartToU_eq U _ _ hda
    have h2 : (e xb).1 = ub := bgDartToU_eq U _ _ hdb
    change (e xa).1 < (e xb).1
    rw [h1, h2]
    rw [hda, hdb] at hrank
    dsimp only [dartRank] at hrank
    by_contra hle
    have : ub.1 ≤ ua.1 := Fin.le_def.mp (not_lt.mp hle)
    split_ifs at hrank <;> omega
  have heq := restrictMatching_eq_of_strictMono (cfg.diagram idx) cfg.matching T U hT hU hcard
    e he_perm he_mono
  have hcd := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram hcard] at hcd
  exact (eqRec_heq hcard _).symm.trans (heq_of_eq hcd)

private def dartInU {n : ℕ} (U : Finset (Fin (2 * n))) : FourTermConfig.ModelDart n → Prop
  | some (Sum.inr u) => u ∈ U
  | _ => True

private noncomputable def restrictModelDart {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) :
    (d : FourTermConfig.ModelDart n) → dartInU U d → FourTermConfig.ModelDart (U.card / 2)
  | none, _ => none
  | some (Sum.inl k), _ => some (Sum.inl k)
  | some (Sum.inr u), hu => some (Sum.inr ((restrictEquiv cfg.matching U hU).symm ⟨u, hu⟩))

private theorem restrictModelDart_eq {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    {d₁ d₂ : FourTermConfig.ModelDart n} (h1 : dartInU U d₁) (h2 : dartInU U d₂) (hd : d₁ = d₂) :
    restrictModelDart cfg U hU d₁ h1 = restrictModelDart cfg U hU d₂ h2 := by
  subst hd; rfl

private theorem restrictModelDart_liftModelDart {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (d : FourTermConfig.ModelDart (U.card / 2)) (hd : dartInU U (liftModelDart cfg U hU d)) :
    restrictModelDart cfg U hU (liftModelDart cfg U hU d) hd = d := by
  rcases d with _ | ⟨k | j⟩
  · rfl
  · rfl
  · dsimp only [liftModelDart, restrictModelDart]
    have hsub : (⟨(restrictEquiv cfg.matching U hU j).1, hd⟩ : U) =
        restrictEquiv cfg.matching U hU j := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]

private theorem liftModelDart_restrictModelDart {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (d : FourTermConfig.ModelDart n) (hd : dartInU U d) :
    liftModelDart cfg U hU (restrictModelDart cfg U hU d hd) = d := by
  rcases d with _ | ⟨k | u⟩
  · rfl
  · rfl
  · dsimp only [restrictModelDart, liftModelDart]
    simp only [Equiv.apply_symm_apply]

private theorem restrictModelDart_modelMatching {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (d : FourTermConfig.ModelDart n) (hd : dartInU U d)
    (hpd : dartInU U ((FourTermConfig.modelMatching cfg.matching).val d)) :
    (FourTermConfig.modelMatching (restrictConfig cfg U hU).matching).val
        (restrictModelDart cfg U hU d hd) =
      restrictModelDart cfg U hU ((FourTermConfig.modelMatching cfg.matching).val d) hpd := by
  rcases d with _ | ⟨k | u⟩
  · rw [restrictModelDart_eq cfg U hU hpd (by trivial) (FourTermConfig.modelMatching_none _)]
    exact FourTermConfig.modelMatching_none _
  · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
    · rw [restrictModelDart_eq cfg U hU hpd (by trivial) (FourTermConfig.modelMatching_inl_zero _)]
      exact FourTermConfig.modelMatching_inl_zero _
    · rw [restrictModelDart_eq cfg U hU hpd (by trivial) (FourTermConfig.modelMatching_inl_one _)]
      exact FourTermConfig.modelMatching_inl_one _
    · rw [restrictModelDart_eq cfg U hU hpd (by trivial) (FourTermConfig.modelMatching_inl_two _)]
      exact FourTermConfig.modelMatching_inl_two _
  · have hpuU : dartInU U (some (Sum.inr (cfg.matching.val u))) := (hU u).mpr hd
    rw [restrictModelDart_eq cfg U hU hpd hpuU (FourTermConfig.modelMatching_inr _ _)]
    dsimp only [restrictModelDart]
    rw [FourTermConfig.modelMatching_inr]
    have hru : (restrictMatching cfg.matching U hU).val
        ((restrictEquiv cfg.matching U hU).symm ⟨u, hd⟩) =
        (restrictEquiv cfg.matching U hU).symm ⟨cfg.matching.val u, hpuU⟩ :=
      (restrictMatching_val_eq_iff cfg.matching U hU _ _).mpr (by simp)
    exact congrArg (fun z ↦ some (Sum.inr z)) hru

private theorem restrictMatching_config_fg {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U)
    (T : Finset (Fin (2 * (n + 2))))
    (hT : ∀ x, (cfg.diagram idx).val x ∈ T ↔ x ∈ T)
    (hTdef : ∀ i : Fin (2 * (n + 2)), i ∈ T ↔ dartInU U (cfg.dartEquiv idx i)) :
    ∃ _ : T.card / 2 = U.card / 2 + 2,
      HEq (ChordDiagram.mk (restrictMatching (cfg.diagram idx) T hT))
        (ChordDiagram.mk ((restrictConfig cfg U hU).diagram idx)) := by
  let rcfg := restrictConfig cfg U hU
  let e' : Fin (2 * (U.card / 2 + 2)) ≃ T :=
    { toFun := fun j ↦
        ⟨(cfg.dartEquiv idx).symm (liftModelDart cfg U hU (rcfg.dartEquiv idx j)), by
          rw [hTdef, Equiv.apply_symm_apply]
          rcases rcfg.dartEquiv idx j with _ | ⟨k | j'⟩ <;> simp [liftModelDart, dartInU]⟩
      invFun := fun x ↦
        (rcfg.dartEquiv idx).symm
          (restrictModelDart cfg U hU (cfg.dartEquiv idx x.1) ((hTdef x.1).mp x.2))
      left_inv := fun j ↦ by
        dsimp only
        have hd : dartInU U (liftModelDart cfg U hU (rcfg.dartEquiv idx j)) := by
          rcases rcfg.dartEquiv idx j with _ | ⟨k | j'⟩ <;> simp [liftModelDart, dartInU]
        rw [restrictModelDart_eq cfg U hU _ hd (Equiv.apply_symm_apply _ _),
          restrictModelDart_liftModelDart, Equiv.symm_apply_apply]
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only
        rw [Equiv.apply_symm_apply, liftModelDart_restrictModelDart, Equiv.symm_apply_apply]) }
  have hTcard : 2 * (U.card / 2 + 2) = T.card := by
    rw [← Fintype.card_fin (2 * (U.card / 2 + 2)), Fintype.card_congr e', Fintype.card_coe T]
  have hcard : T.card / 2 = U.card / 2 + 2 := by omega
  refine ⟨hcard, ?_⟩
  let e : T ≃ (Finset.univ : Finset (Fin (2 * (U.card / 2 + 2)))) :=
    e'.symm.trans
      { toFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
        invFun := fun j ↦ j.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he_perm : ∀ x : T, (rcfg.diagram idx).val (e x).1 =
      (e ⟨(cfg.diagram idx).val x.1, (hT x.1).mpr x.2⟩).1 := fun x ↦ by
    dsimp only [e, e', Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hx := (cfg.diagram_val_eq_iff idx x.1 ((cfg.diagram idx).val x.1)).mp rfl
    rw [rcfg.diagram_val_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hxmem : dartInU U (cfg.dartEquiv idx x.1) := (hTdef x.1).mp x.2
    have hpxmem : dartInU U
        ((FourTermConfig.modelMatching cfg.matching).val (cfg.dartEquiv idx x.1)) := by
      rw [hx]; exact (hTdef _).mp ((hT x.1).mpr x.2)
    rw [restrictModelDart_eq cfg U hU ((hTdef _).mp ((hT x.1).mpr x.2)) hpxmem hx.symm]
    exact restrictModelDart_modelMatching cfg U hU (cfg.dartEquiv idx x.1) hxmem hpxmem
  have he_mono : StrictMono (fun i : Fin (2 * (T.card / 2)) ↦
      (e (restrictEquiv (cfg.diagram idx) T hT i) : Fin (2 * (U.card / 2 + 2)))) := by
    intro a b hab
    let xa := restrictEquiv (cfg.diagram idx) T hT a
    let xb := restrictEquiv (cfg.diagram idx) T hT b
    have hlt : xa.1 < xb.1 := restrictEquiv_strictMono (cfg.diagram idx) T hT hab
    have hrank := (dartRank_dartEquiv_lt_iff cfg idx xa.1 xb.1).mpr hlt
    change (e'.symm xa).1 < (e'.symm xb).1
    by_contra hge
    have hle : e'.symm xb ≤ e'.symm xa := not_lt.mp hge
    rcases hle.eq_or_lt with heq | hlt'
    · exact absurd (e'.symm.injective heq) (ne_of_gt (Subtype.coe_lt_coe.mp hlt))
    · have hrank' := (dartRank_dartEquiv_lt_iff rcfg idx (e'.symm xb) (e'.symm xa)).mpr hlt'
      have hlift := liftModelDart_lt_of_dartRank_lt cfg U hU idx _ _ hrank'
      have hx_eq : ∀ y : T, liftModelDart cfg U hU (rcfg.dartEquiv idx (e'.symm y)) =
          cfg.dartEquiv idx y.1 := fun y ↦ by
        have h := congrArg (fun z : T ↦ cfg.dartEquiv idx z.1) (e'.apply_symm_apply y)
        dsimp only [e', Equiv.coe_fn_mk] at h
        rw [Equiv.apply_symm_apply] at h
        exact h
      rw [hx_eq xb, hx_eq xa] at hlift
      omega
  have heq := restrictMatching_eq_of_strictMono (cfg.diagram idx) (rcfg.diagram idx) T Finset.univ
    hT (fun _ ↦ by simp) (by rw [hcard]; simp) e he_perm he_mono
  have hu := restrictMatching_univ (k := U.card / 2 + 2) (rcfg.diagram idx)
  have hcast : (Finset.univ : Finset (Fin (2 * (U.card / 2 + 2)))).card / 2 = U.card / 2 + 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have h1 := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram (by rw [hcard]; simp)] at h1
  have h2 := congrArg ChordDiagram.mk hu
  rw [castMatching_chordDiagram hcast] at h2
  have hheq1 : HEq (ChordDiagram.mk (restrictMatching (cfg.diagram idx) T hT))
      (ChordDiagram.mk (restrictMatching (rcfg.diagram idx) Finset.univ (fun _ ↦ by simp))) :=
    (eqRec_heq _ _).symm.trans (heq_of_eq h1)
  have hheq2 : HEq
      (ChordDiagram.mk (restrictMatching (rcfg.diagram idx) Finset.univ (fun _ ↦ by simp)))
      (ChordDiagram.mk (rcfg.diagram idx)) :=
    (eqRec_heq hcast _).symm.trans (heq_of_eq h2)
  exact hheq1.trans hheq2

/-! ### 5. Four-Term Invariance of `splitEval` -/

private theorem restrictConfig_fourTerm {n : ℕ} (cfg : FourTermConfig n)
    (U : Finset (Fin (2 * n))) (hU : ∀ x, cfg.matching.val x ∈ U ↔ x ∈ U) :
    IsFourTermTuple ((restrictConfig cfg U hU).chordDiagram 0)
      ((restrictConfig cfg U hU).chordDiagram 1)
      ((restrictConfig cfg U hU).chordDiagram 2)
      ((restrictConfig cfg U hU).chordDiagram 3) :=
  (isFourTermTuple_def _ _ _ _).mpr ⟨U.card / 2, rfl, restrictConfig cfg U hU, rfl, rfl, rfl, rfl⟩

private theorem splitEval_fourTerm_sep_term {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {n : ℕ} (cfg : FourTermConfig n)
    (U : SplitSet cfg.matching) {b₀ b₁ : Bool} (hb : b₀ ≠ b₁) :
    let term := fun idx : Fin 4 ↦
      f (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
          (splitSetConfigEquiv cfg idx (U, b₀, b₁)).1
          (splitSetConfigEquiv cfg idx (U, b₀, b₁)).2))
        (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
          (splitSetConfigEquiv cfg idx (U, b₀, b₁)).1ᶜ
          (splitCompl_inv (splitSetConfigEquiv cfg idx (U, b₀, b₁)).2)))
    term 0 - term 1 + term 2 - term 3 = 0 := by
  have hmemL : ∀ (idx₀ idx₁ : Fin 4) (d : FourTermConfig.ModelDart n),
      (cfg.dartEquiv idx₀).symm d ∈ (splitSetConfigEquiv cfg idx₀ (U, b₀, b₁)).1 ↔
        (cfg.dartEquiv idx₁).symm d ∈ (splitSetConfigEquiv cfg idx₁ (U, b₀, b₁)).1 :=
    fun idx₀ idx₁ d ↦ by
      simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.apply_symm_apply]
  have hmemR : ∀ (idx₀ idx₁ : Fin 4) (d : FourTermConfig.ModelDart n),
      (cfg.dartEquiv idx₀).symm d ∈ (splitSetConfigEquiv cfg idx₀ (U, b₀, b₁)).1ᶜ ↔
        (cfg.dartEquiv idx₁).symm d ∈ (splitSetConfigEquiv cfg idx₁ (U, b₀, b₁)).1ᶜ :=
    fun idx₀ idx₁ d ↦ by simp only [Finset.mem_compl, hmemL idx₀ idx₁ d]
  obtain ⟨hcL01, hL01⟩ := restrictMatching_config_adj_01 cfg
    (splitSetConfigEquiv cfg 0 (U, b₀, b₁)).1 (splitSetConfigEquiv cfg 1 (U, b₀, b₁)).1
    (splitSetConfigEquiv cfg 0 (U, b₀, b₁)).2 (splitSetConfigEquiv cfg 1 (U, b₀, b₁)).2
    (hmemL 0 1) (by
      cases b₀ <;> cases b₁ <;> try exact absurd rfl hb
      all_goals
        simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, Equiv.apply_symm_apply]; decide)
  obtain ⟨hcR01, hR01⟩ := restrictMatching_config_adj_01 cfg
    (splitSetConfigEquiv cfg 0 (U, b₀, b₁)).1ᶜ (splitSetConfigEquiv cfg 1 (U, b₀, b₁)).1ᶜ
    (splitCompl_inv (splitSetConfigEquiv cfg 0 (U, b₀, b₁)).2)
    (splitCompl_inv (splitSetConfigEquiv cfg 1 (U, b₀, b₁)).2) (hmemR 0 1) (by
      cases b₀ <;> cases b₁ <;> try exact absurd rfl hb
      all_goals
        simp only [Finset.mem_compl, splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, Equiv.apply_symm_apply]; decide)
  obtain ⟨hcL23, hL23⟩ := restrictMatching_config_adj_23 cfg
    (splitSetConfigEquiv cfg 2 (U, b₀, b₁)).1 (splitSetConfigEquiv cfg 3 (U, b₀, b₁)).1
    (splitSetConfigEquiv cfg 2 (U, b₀, b₁)).2 (splitSetConfigEquiv cfg 3 (U, b₀, b₁)).2
    (hmemL 2 3) (by
      cases b₀ <;> cases b₁ <;> try exact absurd rfl hb
      all_goals
        simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, Equiv.apply_symm_apply]; decide)
  obtain ⟨hcR23, hR23⟩ := restrictMatching_config_adj_23 cfg
    (splitSetConfigEquiv cfg 2 (U, b₀, b₁)).1ᶜ (splitSetConfigEquiv cfg 3 (U, b₀, b₁)).1ᶜ
    (splitCompl_inv (splitSetConfigEquiv cfg 2 (U, b₀, b₁)).2)
    (splitCompl_inv (splitSetConfigEquiv cfg 3 (U, b₀, b₁)).2) (hmemR 2 3) (by
      cases b₀ <;> cases b₁ <;> try exact absurd rfl hb
      all_goals
        simp only [Finset.mem_compl, splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, Equiv.apply_symm_apply]; decide)
  dsimp only
  rw [f_heq f hcL01 hcR01 hL01 hR01, f_heq f hcL23 hcR23 hL23 hR23, sub_self, zero_add, sub_self]

/-- `splitEval` satisfies `(4T)` whenever `f` satisfies `(4T)` in each chord-diagram argument. -/
theorem splitEval_fourTerm {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M)
    (hfL : ∀ {m n : ℕ} (c : ChordDiagram n), SatisfiesFourTerm (fun x : ChordDiagram m ↦ f x c))
    (hfR : ∀ {m n : ℕ} (c : ChordDiagram m), SatisfiesFourTerm (fun y : ChordDiagram n ↦ f c y))
    {n : ℕ} (cfg : FourTermConfig n) :
    splitEval f (cfg.diagram 0) - splitEval f (cfg.diagram 1) +
      splitEval f (cfg.diagram 2) - splitEval f (cfg.diagram 3) = 0 := by
  have hterm : ∀ idx : Fin 4, splitEval f (cfg.diagram idx) =
      ∑ x : SplitSet cfg.matching × Bool × Bool,
        f (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx x).1 (splitSetConfigEquiv cfg idx x).2))
          (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx x).1ᶜ
            (splitCompl_inv (splitSetConfigEquiv cfg idx x).2))) := fun idx ↦ by
    rw [splitEval_def]
    exact (Fintype.sum_equiv (splitSetConfigEquiv cfg idx) _ _ fun _ ↦ rfl).symm
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases x with ⟨U, b₀, b₁⟩
  cases b₀ <;> cases b₁
  · have hfg : ∀ idx : Fin 4,
        f (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx (U, false, false)).1
            (splitSetConfigEquiv cfg idx (U, false, false)).2))
          (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx (U, false, false)).1ᶜ
            (splitCompl_inv (splitSetConfigEquiv cfg idx (U, false, false)).2))) =
        f (ChordDiagram.mk (restrictMatching cfg.matching U.1 U.2))
          ((restrictConfig cfg U.1ᶜ (splitCompl_inv U.2)).chordDiagram idx) :=
      fun idx ↦ by
        obtain ⟨hcL, hL⟩ := restrictMatching_config_bg cfg idx U.1 U.2
          (splitSetConfigEquiv cfg idx (U, false, false)).1
          (splitSetConfigEquiv cfg idx (U, false, false)).2 fun i ↦ by
            simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rcases cfg.dartEquiv idx i with _ | ⟨k | u⟩
            · simp
            · fin_cases k <;> simp
            · simp
        have hcomp := splitSetConfigEquiv_compl cfg idx U false false
        obtain ⟨hcR, hR⟩ := restrictMatching_config_fg cfg idx U.1ᶜ (splitCompl_inv U.2)
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, true, true)).1
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, true, true)).2 fun i ↦ by
            simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rcases cfg.dartEquiv idx i with _ | ⟨k | u⟩
            · simp [dartInU]
            · fin_cases k <;> simp [dartInU]
            · simp [dartInU]
        have hR' := (restrictChord_set_heq (cfg.diagram idx)
          (splitCompl_inv (splitSetConfigEquiv cfg idx (U, false, false)).2)
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, true, true)).2 hcomp).trans hR
        have hcR' : (splitSetConfigEquiv cfg idx (U, false, false)).1ᶜ.card / 2 =
            U.1ᶜ.card / 2 + 2 := by
          rw [hcomp]; exact hcR
        rw [FourTermConfig.chordDiagram_def]
        exact f_heq f hcL hcR' hL hR'
    rw [hfg 0, hfg 1, hfg 2, hfg 3]
    exact (satisfiesFourTerm_iff _).mp (hfR _)
      (restrictConfig_fourTerm cfg U.1ᶜ (splitCompl_inv U.2))
  · exact splitEval_fourTerm_sep_term f cfg U (by decide)
  · exact splitEval_fourTerm_sep_term f cfg U (by decide)
  · have hfg : ∀ idx : Fin 4,
        f (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx (U, true, true)).1
            (splitSetConfigEquiv cfg idx (U, true, true)).2))
          (ChordDiagram.mk (restrictMatching (cfg.diagram idx)
            (splitSetConfigEquiv cfg idx (U, true, true)).1ᶜ
            (splitCompl_inv (splitSetConfigEquiv cfg idx (U, true, true)).2))) =
        f ((restrictConfig cfg U.1 U.2).chordDiagram idx)
          (ChordDiagram.mk (restrictMatching cfg.matching U.1ᶜ (splitCompl_inv U.2))) :=
      fun idx ↦ by
        obtain ⟨hcL, hL⟩ := restrictMatching_config_fg cfg idx U.1 U.2
          (splitSetConfigEquiv cfg idx (U, true, true)).1
          (splitSetConfigEquiv cfg idx (U, true, true)).2 fun i ↦ by
            simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rcases cfg.dartEquiv idx i with _ | ⟨k | u⟩
            · simp [dartInU]
            · fin_cases k <;> simp [dartInU]
            · simp [dartInU]
        have hcomp := splitSetConfigEquiv_compl cfg idx U true true
        obtain ⟨hcR, hR⟩ := restrictMatching_config_bg cfg idx U.1ᶜ (splitCompl_inv U.2)
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, false, false)).1
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, false, false)).2 fun i ↦ by
            simp only [splitSetConfigEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rcases cfg.dartEquiv idx i with _ | ⟨k | u⟩
            · simp
            · fin_cases k <;> simp
            · simp
        have hR' := (restrictChord_set_heq (cfg.diagram idx)
          (splitCompl_inv (splitSetConfigEquiv cfg idx (U, true, true)).2)
          (splitSetConfigEquiv cfg idx (⟨U.1ᶜ, splitCompl_inv U.2⟩, false, false)).2 hcomp).trans hR
        have hcR' : (splitSetConfigEquiv cfg idx (U, true, true)).1ᶜ.card / 2 =
            U.1ᶜ.card / 2 := by
          rw [hcomp]; exact hcR
        rw [FourTermConfig.chordDiagram_def]
        exact f_heq f hcL hcR' hL hR'
    rw [hfg 0, hfg 1, hfg 2, hfg 3]
    exact (satisfiesFourTerm_iff _).mp (hfL _) (restrictConfig_fourTerm cfg U.1 U.2)

end KnotTheory.Vassiliev
