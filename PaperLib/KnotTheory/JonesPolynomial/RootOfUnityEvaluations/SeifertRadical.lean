/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.SeifertMatrix.ArfInvariant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic
public import TauCeti.KnotTheory.Markov.Basic

import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesLinking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Seifert Surface Modulo-2 Radical, Boundary Cycles, and Parity

This module builds directly on precompiled `TauCeti` braid, Markov-braid, and Seifert-matrix
carriers together with `PaperLib.KnotTheory.SeifertMatrix.ArfInvariant`. For any braid word
`w : BraidWord (n + 1)` with Seifert matrix `w.seifertMatrix`, it characterizes
`LinearMap.ker (seifertModTwoBilin w.seifertMatrix)` via component boundary cycles, computes its
`ZMod 2`-dimension `c - 1 - u` (where `c` is the link component count and `u` is the number of
unused Artin generator levels in `w`), and proves the parity relation `u - #loops ≡ c - 1 (mod 2)`.
All results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti

/-! ### Section 1: Unused Levels, Seifert Loop Count, and Parity -/

private def unusedLevelCount {n : ℕ} (w : BraidWord (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card

private lemma unusedLevelCount_le {n : ℕ} (w : BraidWord (n + 1)) :
    unusedLevelCount w ≤ n := by
  rw [unusedLevelCount]
  simpa only [Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i)

private lemma unusedLevelCount_append_singleton_of_mem {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (hi : ∃ x ∈ v, x.1 = i) :
    unusedLevelCount (v ++ [(i, ε)]) = unusedLevelCount v := by
  obtain ⟨x₀, hx₀, hx₀i⟩ := hi
  refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr ⟨fun ⟨y, hy, hyj⟩ ↦ (List.mem_append.mp hy).elim
      (fun hy ↦ ⟨y, hy, hyj⟩)
      (fun hy ↦ ⟨x₀, hx₀,
        hx₀i.trans ((congrArg Prod.fst (List.mem_singleton.mp hy)).symm.trans hyj)⟩),
    fun ⟨y, hy, hyj⟩ ↦ ⟨y, List.mem_append.mpr (Or.inl hy), hyj⟩⟩

private lemma unusedLevelCount_append_singleton_of_not_mem {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (hi : ¬∃ x ∈ v, x.1 = i) :
    unusedLevelCount (v ++ [(i, ε)]) + 1 = unusedLevelCount v := by
  let i' : Fin n := i
  let s := Finset.univ.filter fun j : Fin n ↦ ¬∃ x ∈ v ++ [(i, ε)], x.1 = j
  let t := Finset.univ.filter fun j : Fin n ↦ ¬∃ x ∈ v, x.1 = j
  have hi_not : i' ∉ s := by simp [s, i']
  have hst : insert i' s = t := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_append, List.mem_singleton, s, t, i']
    by_cases hji : j = i
    · subst hji
      refine iff_of_true (Or.inl rfl) fun ⟨x, hx, hxj⟩ ↦ hi ⟨x, hx, hxj⟩
    · simp only [hji, false_or]
      exact ⟨fun h0 ⟨x, hx, hxj⟩ ↦ h0 ⟨x, Or.inl hx, hxj⟩,
        fun h0 ⟨x, hx, hxj⟩ ↦ hx.elim (fun hx ↦ h0 ⟨x, hx, hxj⟩)
          (fun hx ↦ absurd (congrArg Prod.fst hx ▸ hxj).symm hji)⟩
  have hc := congrArg Finset.card hst
  rwa [Finset.card_insert_of_notMem hi_not] at hc

private lemma isSeifertLoop_append_singleton_last {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) :
    (v ++ [(i, ε)]).IsSeifertLoop (t, v.length) := by
  refine (BraidWord.isSeifertLoop_iff _).2 ⟨ht, by simp, ?_, fun k hk hk' ↦ ?_⟩
  · simp only
    rw [BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ ht, htl]
  · simp only at hk hk'
    rw [BraidWord.levelAt_append_singleton_of_lt v _ hk,
      BraidWord.levelAt_append_singleton_of_lt v _ ht, htl]
    exact htg k hk'

private lemma isSeifertLoop_append_singleton_cases {n : ℕ} {v : BraidWord n} {i : Fin (n - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) {ε : ℤˣ} {c : ℕ × ℕ}
    (hc : (v ++ [(i, ε)]).IsSeifertLoop c) : c.2 < v.length ∨ c = (t, v.length) := by
  obtain ⟨h12, h2, hl, hb⟩ := (BraidWord.isSeifertLoop_iff _).1 hc
  simp only [List.length_append, List.length_singleton] at h2
  rcases Nat.lt_or_ge c.2 v.length with h | h
  · exact Or.inl h
  · right
    have h2' : c.2 = v.length := by omega
    have h1 : c.1 < v.length := h2' ▸ h12
    rw [h2', BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ h1] at hl
    have hle : c.1 ≤ t := not_lt.1 fun hlt ↦ htg _ hlt hl.symm
    have hge : t ≤ c.1 := not_lt.1 fun hlt ↦ hb t (h2' ▸ ht) hlt (by
      rw [BraidWord.levelAt_append_singleton_of_lt v _ ht,
        BraidWord.levelAt_append_singleton_of_lt v _ h1, htl, ← hl])
    exact Prod.ext (le_antisymm hle hge) h2'

private lemma card_seifertLoops_append_singleton_of_mem {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (hi : ∃ x ∈ v, x.1 = i) :
    (v ++ [(i, ε)]).seifertLoops.card = v.seifertLoops.card + 1 := by
  obtain ⟨x₀, hx₀, hx₀i⟩ := hi
  obtain ⟨t, ht, htl, htg⟩ := BraidWord.exists_last_levelAt v ⟨x₀, hx₀, congrArg Fin.val hx₀i⟩
  let α : (v ++ [(i, ε)]).seifertLoops := ⟨(t, v.length),
    (BraidWord.mem_seifertLoops _).2 (isSeifertLoop_append_singleton_last ht htl htg ε)⟩
  have hsub : {c : (v ++ [(i, ε)]).seifertLoops // c ≠ α} ≃ v.seifertLoops :=
    { toFun := fun c ↦ ⟨c.1.1, (BraidWord.mem_seifertLoops _).2
        ((BraidWord.isSeifertLoop_append_singleton_iff v _
          ((isSeifertLoop_append_singleton_cases ht htl htg
            ((BraidWord.mem_seifertLoops _).1 c.1.2)).resolve_right
              fun h ↦ c.2 (Subtype.ext h))).1
          ((BraidWord.mem_seifertLoops _).1 c.1.2))⟩
      invFun := fun d ↦ by
        have hd := (BraidWord.mem_seifertLoops _).1 d.2
        have hd2 : d.1.2 < v.length := ((BraidWord.isSeifertLoop_iff _).1 hd).2.1
        refine ⟨⟨d.1, (BraidWord.mem_seifertLoops _).2
          ((BraidWord.isSeifertLoop_append_singleton_iff v _ hd2).2 hd)⟩, fun h ↦ ?_⟩
        have : d.1.2 = v.length := congrArg (fun c : (v ++ [(i, ε)]).seifertLoops ↦ c.1.2) h
        omega
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (v ++ [(i, ε)]).seifertLoops ≃ v.seifertLoops ⊕ Unit :=
    { toFun := fun c ↦ if hc : c = α then Sum.inr () else Sum.inl (hsub ⟨c, hc⟩)
      invFun := Sum.elim (fun d ↦ (hsub.symm d).1) (fun _ ↦ α)
      left_inv := fun c ↦ by
        by_cases hc : c = α <;> simp [hc, Equiv.symm_apply_apply]
      right_inv := fun s ↦ by
        cases s with
        | inl d => have hne : (hsub.symm d).1 ≠ α := (hsub.symm d).2; simp [hne]
        | inr u => cases u; simp }
  simpa [Fintype.card_coe] using Fintype.card_congr e

private lemma seifertLoops_append_singleton_of_not_mem {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (hi : ¬∃ x ∈ v, x.1 = i) :
    (v ++ [(i, ε)]).seifertLoops = v.seifertLoops := by
  ext p; simp only [BraidWord.mem_seifertLoops]
  refine ⟨fun hp ↦ ?_, fun hp ↦ (BraidWord.isSeifertLoop_append_singleton_iff _ _
    ((BraidWord.isSeifertLoop_iff _).1 hp).2.1).mpr hp⟩
  have hlt : p.2 < v.length := by
    obtain ⟨h12, h2, hl, -⟩ := (BraidWord.isSeifertLoop_iff _).1 hp
    simp only [List.length_append, List.length_singleton] at h2
    by_contra hge
    have hp2 : p.2 = v.length := by omega
    have hp1 : p.1 < v.length := by omega
    rw [hp2, BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ hp1] at hl
    have hl' := ((BraidWord.levelAt_eq_some_iff _).mp hl.symm)
    exact hi ⟨v[p.1], List.getElem_mem hl'.1, Fin.ext hl'.2⟩
  exact (BraidWord.isSeifertLoop_append_singleton_iff _ _ hlt).mp hp

private lemma seifertLoops_card_add_used_eq_length {n : ℕ} (w : BraidWord (n + 1)) :
    w.seifertLoops.card + (n - unusedLevelCount w) = w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    have hl : BraidWord.seifertLoops ([] : BraidWord (n + 1)) = ∅ := by
      ext p; simp [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff]
    have hu : unusedLevelCount ([] : BraidWord (n + 1)) = n := by
      simp [unusedLevelCount]
    simp [hl, hu]
  | append_singleton v x ih =>
    rcases x with ⟨i, ε⟩
    have huv : unusedLevelCount v ≤ n := unusedLevelCount_le v
    by_cases hi : ∃ y ∈ v, y.1 = i
    · rw [card_seifertLoops_append_singleton_of_mem v i ε hi,
        unusedLevelCount_append_singleton_of_mem v i ε hi, List.length_append,
        List.length_singleton]
      omega
    · have hu' := unusedLevelCount_append_singleton_of_not_mem v i ε hi
      have hl' : (BraidWord.seifertLoops (v ++ [(i, ε)])).card =
          (BraidWord.seifertLoops v).card := by
        rw [seifertLoops_append_singleton_of_not_mem v i ε hi]
      rw [hl', List.length_append, List.length_singleton]
      omega

private lemma sign_permHom_toBraid {n : ℕ} (w : BraidWord (n + 1)) :
    Equiv.Perm.sign (BraidGroup.permHom (n + 1) w.toBraid) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => rw [BraidWord.toBraid_nil, map_one, map_one]; rfl
  | cons x w ih =>
    rcases x with ⟨i, ε⟩
    have hτ : BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i ^ (ε : ℤ)) =
        BraidGroup.transposition i := by
      rw [map_zpow, BraidGroup.permHom_sigma]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [BraidGroup.transposition_eq_swap]
    rw [BraidWord.toBraid_cons, map_mul, hτ, map_mul, ih, BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i), List.length_cons, pow_succ']

/-- Parity relation `unusedLevels - #seifertLoops ≡ componentCount - 1 (mod 2)`. -/
theorem even_unusedLevelCount_sub_seifertLoops_card_sub {n : ℕ} (w : BraidWord (n + 1)) :
    Even (((Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card : ℤ) -
      (w.seifertLoops.card : ℤ) - ((MarkovBraid.componentCount ⟨n, w.toBraid⟩ : ℤ) - 1)) := by
  have heq : ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ)) =
      (n : ℤ) - (w.length : ℤ) := by
    have hcard := seifertLoops_card_add_used_eq_length w
    have hle := unusedLevelCount_le w
    omega
  change Even ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ) -
    ((MarkovBraid.componentCount ⟨n, w.toBraid⟩ : ℤ) - 1))
  rw [heq]
  have hsign := sign_permHom_toBraid w
  have horb := componentCount_eq_orbitCount ⟨n, w.toBraid⟩
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin, ← horb] at hsign
  have hpow : ∀ a b : ℕ, (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b → Even ((a : ℤ) - (b : ℤ)) := by
    intro a b h
    have h2 : (-1 : ℤˣ) ^ (a % 2) = (-1 : ℤˣ) ^ (b % 2) := by
      have hmod : ∀ m : ℕ, (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ (m % 2) := fun m ↦ by
        conv_lhs => rw [← Nat.div_add_mod m 2]
        rw [pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 from by decide, one_pow, one_mul]
      rw [← hmod a, ← hmod b, h]
    have hab : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb] at h2 ⊢
    rw [even_iff_two_dvd]
    omega
  have hev := hpow (n + 1 - MarkovBraid.componentCount ⟨n, w.toBraid⟩) w.length hsign
  have hpos : 1 ≤ MarkovBraid.componentCount ⟨n, w.toBraid⟩ := componentCount_pos ⟨n, w.toBraid⟩
  have hle : MarkovBraid.componentCount ⟨n, w.toBraid⟩ ≤ n + 1 := by
    rw [componentCount_eq_orbitCount]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Equiv.Perm.orbitCount_le_card (BraidGroup.permHom (n + 1) w.toBraid)
  have hcast : ((n : ℤ) - (w.length : ℤ)) -
      ((MarkovBraid.componentCount ⟨n, w.toBraid⟩ : ℤ) - 1) =
      (((n + 1 - MarkovBraid.componentCount ⟨n, w.toBraid⟩ : ℕ) : ℤ) - (w.length : ℤ)) := by
    omega
  rw [hcast]
  exact hev

/-! ### Section 2: Active Strand Flows and `seifertModTwoBilin` -/

/-- Prefix braid permutation after applying the first `t` letters of `w`. -/
noncomputable def braidPrefixPerm {n : ℕ} (w : BraidWord n) (t : ℕ) : Equiv.Perm (Fin n) :=
  BraidGroup.permHom n (BraidWord.toBraid (w.take t))

/-- Defining expression for `braidPrefixPerm`. -/
theorem braidPrefixPerm_def {n : ℕ} (w : BraidWord n) (t : ℕ) :
    braidPrefixPerm w t = BraidGroup.permHom n (BraidWord.toBraid (w.take t)) := by
  unfold braidPrefixPerm; rfl

@[simp]
theorem braidPrefixPerm_zero {n : ℕ} (w : BraidWord n) : braidPrefixPerm w 0 = 1 := by
  simp [braidPrefixPerm, BraidWord.toBraid_nil]

@[simp]
theorem braidPrefixPerm_length {n : ℕ} (w : BraidWord n) :
    braidPrefixPerm w w.length = BraidGroup.permHom n w.toBraid := by
  simp [braidPrefixPerm]

private lemma permHom_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    BraidGroup.permHom n (BraidGroup.sigma i ^ (ε : ℤ)) = BraidGroup.transposition i := by
  rw [map_zpow, BraidGroup.permHom_sigma]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [BraidGroup.transposition_eq_swap]

theorem braidPrefixPerm_succ {n : ℕ} (w : BraidWord n) {t : ℕ} (ht : t < w.length) :
    braidPrefixPerm w (t + 1) = braidPrefixPerm w t * BraidGroup.transposition w[t].1 := by
  rw [braidPrefixPerm, List.take_add_one, List.getElem?_eq_getElem ht]
  change BraidGroup.permHom n (BraidWord.toBraid (w.take t ++ [w[t]])) = _
  rw [BraidWord.toBraid_append, map_mul, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
    permHom_sigma_zpow, braidPrefixPerm]

private lemma levelAt_snd_eq {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) :
    w.levelAt c.1.2 = w.levelAt c.1.1 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.2.1

private lemma fst_lt_snd {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) : c.1.1 < c.1.2 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).1

private lemma snd_lt_length {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) : c.1.2 < w.length :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.1

private lemma fst_lt_length {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) : c.1.1 < w.length :=
  (fst_lt_snd c).trans (snd_lt_length c)

private lemma levelAt_ne_between {n : ℕ} {w : BraidWord n} (c : w.seifertLoops) {k : ℕ}
    (hk1 : c.1.1 < k) (hk2 : k < c.1.2) : w.levelAt k ≠ w.levelAt c.1.1 :=
  ((BraidWord.isSeifertLoop_iff _).1 ((BraidWord.mem_seifertLoops _).1 c.2)).2.2.2 k hk2 hk1

private lemma levelAt_fst_eq_some {n : ℕ} {w : BraidWord (n + 1)} (c : w.seifertLoops) :
    ∃ l : Fin n, w.levelAt c.1.1 = some l.val := by
  have hlt := fst_lt_length c
  exact ⟨w[c.1.1].1, (BraidWord.levelAt_eq_some_iff _).mpr ⟨hlt, rfl⟩⟩

private lemma eq_of_fst_eq {n : ℕ} {w : BraidWord n} {a c : w.seifertLoops}
    (h1 : a.1.1 = c.1.1) : a = c := by
  apply Subtype.ext; apply Prod.ext h1
  rcases lt_trichotomy a.1.2 c.1.2 with hlt | heq | hgt
  · exact absurd ((levelAt_snd_eq a).trans (congrArg w.levelAt h1))
      (levelAt_ne_between c (h1 ▸ fst_lt_snd a) hlt)
  · exact heq
  · exact absurd ((levelAt_snd_eq c).trans (congrArg w.levelAt h1.symm))
      (levelAt_ne_between a (h1.symm ▸ fst_lt_snd c) hgt)

private lemma eq_of_snd_eq {n : ℕ} {w : BraidWord n} {a c : w.seifertLoops}
    (h2 : a.1.2 = c.1.2) : a = c := by
  apply Subtype.ext; refine Prod.ext ?_ h2
  rcases lt_trichotomy a.1.1 c.1.1 with hlt | heq | hgt
  · exact absurd ((levelAt_snd_eq c).symm.trans (congrArg w.levelAt h2.symm |>.trans
      (levelAt_snd_eq a))) (levelAt_ne_between a hlt (h2 ▸ fst_lt_snd c))
  · exact heq
  · exact absurd ((levelAt_snd_eq a).symm.trans (congrArg w.levelAt h2 |>.trans
      (levelAt_snd_eq c))) (levelAt_ne_between c hgt (h2.symm ▸ fst_lt_snd a))

/-- Active modulo-`2` loop sum at step `t` and level `l` along `w`. -/
def braidActiveSum {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t l : ℕ) : ZMod 2 :=
  ∑ a : w.seifertLoops, if w.levelAt a.1.1 = some l ∧ a.1.1 < t ∧ t ≤ a.1.2 then x a else 0

/-- Defining expression for `braidActiveSum`. -/
theorem braidActiveSum_def {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t l : ℕ) :
    braidActiveSum w x t l =
      ∑ a : w.seifertLoops, if w.levelAt a.1.1 = some l ∧ a.1.1 < t ∧
        t ≤ a.1.2 then x a else 0 := by
  unfold braidActiveSum; rfl

private lemma activeSum_zero {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (l : ℕ) : braidActiveSum w x 0 l = 0 := by
  simp [braidActiveSum]

private lemma activeSum_length {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (l : ℕ) : braidActiveSum w x w.length l = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hlt := snd_lt_length a
  rw [ite_eq_right_iff]; intro h; omega

private lemma activeSum_ge {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t : ℕ) {l : ℕ} (hl : n ≤ l) : braidActiveSum w x t l = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [ite_eq_right_iff]; rintro ⟨h1, -, -⟩
  obtain ⟨k, hk⟩ := levelAt_fst_eq_some a
  rw [hk, Option.some.injEq] at h1
  omega

private lemma activeSum_succ_ne {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    {t : ℕ} (ht : t < w.length) {l : ℕ} (hl : l ≠ w[t].1.val) :
    braidActiveSum w x (t + 1) l = braidActiveSum w x t l := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : w.levelAt a.1.1 = some l
  · have ha1 : a.1.1 ≠ t := fun h ↦ by
      subst h; have h1 := (BraidWord.levelAt_eq_some_iff _).mp ha; exact hl h1.2.symm
    have ha2 : a.1.2 ≠ t := fun h ↦ by
      rw [← levelAt_snd_eq a] at ha; subst h
      have h1 := (BraidWord.levelAt_eq_some_iff _).mp ha; exact hl h1.2.symm
    have hiff : (a.1.1 < t + 1 ∧ t + 1 ≤ a.1.2) ↔ (a.1.1 < t ∧ t ≤ a.1.2) := by omega
    simp only [ha, true_and, hiff]
  · simp [ha]

theorem braidActiveSum_at_snd_eq {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    {t : ℕ} (ht : t < w.length) :
    braidActiveSum w x t w[t].1.val = ∑ a : w.seifertLoops, if a.1.2 = t then x a else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hwt : w.levelAt t = some w[t].1.val := (BraidWord.levelAt_eq_some_iff _).mpr ⟨ht, rfl⟩
  refine if_congr ⟨fun ⟨hl, h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩ rfl rfl
  · by_contra hne
    exact levelAt_ne_between a h1 (by omega) (hwt.trans hl.symm)
  · have hl : w.levelAt a.1.1 = some w[t].1.val := by rw [← levelAt_snd_eq a, h2, hwt]
    exact ⟨hl, h2 ▸ fst_lt_snd a, by omega⟩

theorem braidActiveSum_succ_at_fst_eq {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) {t : ℕ} (ht : t < w.length) :
    braidActiveSum w x (t + 1) w[t].1.val =
      ∑ a : w.seifertLoops, if a.1.1 = t then x a else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hwt : w.levelAt t = some w[t].1.val := (BraidWord.levelAt_eq_some_iff _).mpr ⟨ht, rfl⟩
  refine if_congr ⟨fun ⟨hl, h1, h2⟩ ↦ ?_, fun h1 ↦ ?_⟩ rfl rfl
  · by_contra hne
    exact levelAt_ne_between a (by omega) (by omega) (hwt.trans hl.symm)
  · exact ⟨h1 ▸ hwt, by omega, by have := fst_lt_snd a; omega⟩

private lemma activeSum_loop_mid {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (c : w.seifertLoops) (l : ℕ) (hl : w.levelAt c.1.1 = some l) :
    braidActiveSum w x (c.1.1 + 1) l = x c ∧ braidActiveSum w x c.1.2 l = x c := by
  have hc1 := fst_lt_length c
  have hc2 := snd_lt_length c
  have hwl1 : w.levelAt c.1.1 = some w[c.1.1].1.val :=
    (BraidWord.levelAt_eq_some_iff _).mpr ⟨hc1, rfl⟩
  have hwl2 : w.levelAt c.1.2 = some w[c.1.2].1.val :=
    (BraidWord.levelAt_eq_some_iff _).mpr ⟨hc2, rfl⟩
  have h1 : w[c.1.1].1.val = l := Option.some.inj (hwl1.symm.trans hl)
  have h2 : w[c.1.2].1.val = l :=
    Option.some.inj (hwl2.symm.trans ((levelAt_snd_eq c).trans hl))
  constructor
  · rw [← h1, braidActiveSum_succ_at_fst_eq w x hc1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [↓reduceIte]
    have h0 : ∑ a ∈ Finset.univ.erase c, (if a.1.1 = c.1.1 then x a else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (eq_of_fst_eq h) (Finset.mem_erase.mp ha).1
    rw [h0, add_zero]
  · rw [← h2, braidActiveSum_at_snd_eq w x hc2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [↓reduceIte]
    have h0 : ∑ a ∈ Finset.univ.erase c, (if a.1.2 = c.1.2 then x a else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (eq_of_snd_eq h) (Finset.mem_erase.mp ha).1
    rw [h0, add_zero]

private def vertexResidue {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t : ℕ) : ZMod 2 :=
  match w.levelAt t with
  | none => 0
  | some l =>
    braidActiveSum w x t l + braidActiveSum w x (t + 1) l +
      (if l = 0 then 0 else braidActiveSum w x t (l - 1)) + braidActiveSum w x t (l + 1)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

private lemma seifertModTwoBilin_single_eq_vertexResidue_add {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) (c : w.seifertLoops) :
    TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix x (Pi.single c 1) =
      vertexResidue w x c.1.1 + vertexResidue w x c.1.2 := by
  obtain ⟨l, hl⟩ := levelAt_fst_eq_some c
  have hl2 : w.levelAt c.1.2 = some l.val := (levelAt_snd_eq c).trans hl
  have hc1 := fst_lt_length c
  have hc2 := snd_lt_length c
  have hwl1 : w[c.1.1].1.val = l.val :=
    Option.some.inj (((BraidWord.levelAt_eq_some_iff _).mpr ⟨hc1, rfl⟩).symm.trans hl)
  have hwl2 : w[c.1.2].1.val = l.val :=
    Option.some.inj (((BraidWord.levelAt_eq_some_iff _).mpr ⟨hc2, rfl⟩).symm.trans hl2)
  have hmid := activeSum_loop_mid w x c l.val hl
  have hvr : vertexResidue w x c.1.1 + vertexResidue w x c.1.2 =
      (braidActiveSum w x c.1.1 l.val + braidActiveSum w x (c.1.2 + 1) l.val) +
      ((if l.val = 0 then 0 else braidActiveSum w x c.1.1 (l.val - 1)) +
       (if l.val = 0 then 0 else braidActiveSum w x c.1.2 (l.val - 1))) +
      (braidActiveSum w x c.1.1 (l.val + 1) + braidActiveSum w x c.1.2 (l.val + 1)) := by
    simp only [vertexResidue, hl, hl2, hmid.1, hmid.2]
    have hz : x c + x c = 0 := zmod2_add_self (x c)
    linear_combination hz
  rw [hvr, TauCeti.KnotTheory.seifertModTwoBilin_apply]
  have hinner : ∀ a : w.seifertLoops,
      (∑ b : w.seifertLoops,
        x a * ((w.seifertMatrix a b : ZMod 2) - (w.seifertMatrix b a : ZMod 2)) *
          (Pi.single c (1 : ZMod 2) : w.seifertLoops → ZMod 2) b) =
      x a * ((w.seifertMatrix a c : ZMod 2) - (w.seifertMatrix c a : ZMod 2)) := fun a ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [Pi.single_eq_same, mul_one]
    have h0 : ∑ b ∈ Finset.univ.erase c,
        x a * ((w.seifertMatrix a b : ZMod 2) - (w.seifertMatrix b a : ZMod 2)) *
          (Pi.single c (1 : ZMod 2) : w.seifertLoops → ZMod 2) b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hb).1]
    rw [h0, add_zero]
  simp_rw [hinner]
  have hterm : ∀ a : w.seifertLoops,
      x a * ((w.seifertMatrix a c : ZMod 2) - (w.seifertMatrix c a : ZMod 2)) =
      (if a.1.2 = c.1.1 then x a else 0) + (if a.1.1 = c.1.2 then x a else 0) +
      (if l.val = 0 then 0
       else (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
             then x a else 0) +
            (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
             then x a else 0)) +
      ((if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
        then x a else 0) +
       (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
        then x a else 0)) := by
    intro a
    obtain ⟨la, hla⟩ := levelAt_fst_eq_some a
    have ha2 : a.1.2 < w.length := snd_lt_length a
    have hdisj : ∀ (hlne : la.val ≠ l.val),
        a.1.1 ≠ c.1.1 ∧ a.1.1 ≠ c.1.2 ∧ a.1.2 ≠ c.1.1 ∧ a.1.2 ≠ c.1.2 := fun hlne ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hlne
      · exact Option.some.inj (hla.symm.trans (heq ▸ hl))
      · exact Option.some.inj (hla.symm.trans (heq ▸ hl2))
      · exact Option.some.inj (hla.symm.trans ((levelAt_snd_eq a).symm.trans (heq ▸ hl)))
      · exact Option.some.inj (hla.symm.trans ((levelAt_snd_eq a).symm.trans (heq ▸ hl2)))
    have hinterleave : ∀ (hlne : la.val ≠ l.val),
        (if (c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2) ∨
            (a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2) then x a else 0) =
        (if a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2 then x a else 0) +
          (if a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2 then x a else 0) := fun hlne ↦ by
      obtain ⟨h11, h12, h21, h22⟩ := hdisj hlne
      have ha12 := fst_lt_snd a
      have hc12 := fst_lt_snd c
      by_cases r1 : a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2 <;>
        by_cases r2 : a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
      · have hor : ¬((c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2) ∨
            (a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2)) := by omega
        rw [ite_eq_right hor, ite_eq_left r1, ite_eq_left r2, zmod2_add_self]
      · have hor : (c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2) ∨
            (a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2) := by right; omega
        rw [ite_eq_left hor, ite_eq_left r1, ite_eq_right r2, add_zero]
      · have hor : (c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2) ∨
            (a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2) := by left; omega
        rw [ite_eq_left hor, ite_eq_right r1, ite_eq_left r2, zero_add]
      · have hor : ¬((c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2) ∨
            (a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2)) := by omega
        rw [ite_eq_right hor, ite_eq_right r1, ite_eq_right r2, add_zero]
    by_cases hll : la.val = l.val
    · have hla' : w.levelAt a.1.1 = some l.val := hla.trans (congrArg some hll)
      have h0_1 : (if l.val = 0 then (0 : ZMod 2)
          else (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
                then x a else 0) +
               (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
                then x a else 0)) = 0 := by
        by_cases h0 : l.val = 0
        · simp only [h0, ↓reduceIte]
        · have hne : w.levelAt a.1.1 ≠ some (l.val - 1) := by
            rw [hla', ne_eq, Option.some.injEq]; omega
          simp only [h0, ↓reduceIte, hne, false_and, add_zero]
      have h0_2 : (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
            then x a else 0) +
          (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
            then x a else 0) = 0 := by
        have hne : w.levelAt a.1.1 ≠ some (l.val + 1) := by
          rw [hla', ne_eq, Option.some.injEq]; omega
        simp only [hne, false_and, ↓reduceIte, add_zero]
      rw [h0_1, h0_2, add_zero, add_zero]
      by_cases hac : a = c
      · subst hac
        have ha12 := fst_lt_snd a
        simp [Nat.ne_of_gt ha12, Nat.ne_of_lt ha12]
      · simp only [BraidWord.seifertMatrix_apply, hac, Ne.symm hac, ↓reduceIte, hla', hl]
        by_cases h1 : a.1.2 = c.1.1
        · have h2 : c.1.2 ≠ a.1.1 := by
            have := fst_lt_snd a; have := fst_lt_snd c; omega
          simp only [h1, ↓reduceIte, h2, Ne.symm h2, add_zero]
          rcases BraidWord.signAt_eq_one_or_eq_neg_one w hc1 with hs | hs <;> simp [hs]
        · by_cases h2 : c.1.2 = a.1.1
          · simp only [h1, ↓reduceIte, h2, zero_add]
            have hsign : w.signAt a.1.1 = w.signAt c.1.2 := congrArg w.signAt h2.symm
            rcases BraidWord.signAt_eq_one_or_eq_neg_one w hc2 with hs | hs <;> simp [hsign, hs]
          · simp [h1, h2, Ne.symm h2]
    · obtain ⟨h11, h12, h21, h22⟩ := hdisj hll
      have hac : a ≠ c := fun h ↦ h11 (congrArg (fun p : w.seifertLoops ↦ p.1.1) h)
      have hlne : w.levelAt a.1.1 ≠ w.levelAt c.1.1 := by
        rw [hla, hl, ne_eq, Option.some.injEq]; exact hll
      by_cases hp : la.val = l.val + 1
      · have hla' : w.levelAt a.1.1 = some (l.val + 1) := hla.trans (congrArg some hp)
        have h0_1 : (if l.val = 0 then (0 : ZMod 2)
            else (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
                  then x a else 0) +
                 (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
                  then x a else 0)) = 0 := by
          have hne : w.levelAt a.1.1 ≠ some (l.val - 1) := by
            rw [hla', ne_eq, Option.some.injEq]; omega
          simp only [hne, false_and, ↓reduceIte, add_zero, ite_self]
        have hm1 : w.levelAt a.1.1 = (w.levelAt c.1.1).map (· + 1) := by
          rw [hla', hl, Option.map_some]
        have hm2 : w.levelAt c.1.1 ≠ (w.levelAt a.1.1).map (· + 1) := by
          rw [hl, hla', Option.map_some, ne_eq, Option.some.injEq]; omega
        rw [h0_1, add_zero, BraidWord.seifertMatrix_apply, BraidWord.seifertMatrix_apply,
          ite_eq_right hac, ite_eq_right hlne, ite_eq_left hm1, ite_eq_right hac.symm,
          ite_eq_right hlne.symm, ite_eq_right hm2]
        simp only [h21, h12, hla', true_and, ↓reduceIte, zero_add]
        rw [← hinterleave hll]
        by_cases h1' : a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2 <;>
          by_cases h2' : c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2 <;>
          simp [h1', h2']
      · by_cases hm : l.val ≠ 0 ∧ la.val = l.val - 1
        · have hla' : w.levelAt a.1.1 = some (l.val - 1) := hla.trans (congrArg some hm.2)
          have hlpos : l.val - 1 + 1 = l.val := by omega
          have h0_2 : (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
                then x a else 0) +
              (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
                then x a else 0) = 0 := by
            have hne : w.levelAt a.1.1 ≠ some (l.val + 1) := by
              rw [hla', ne_eq, Option.some.injEq]; omega
            simp only [hne, false_and, ↓reduceIte, add_zero]
          have hm1 : w.levelAt a.1.1 ≠ (w.levelAt c.1.1).map (· + 1) := by
            rw [hla', hl, Option.map_some, ne_eq, Option.some.injEq]; omega
          have hm2 : w.levelAt c.1.1 = (w.levelAt a.1.1).map (· + 1) := by
            rw [hla', hl, Option.map_some, hlpos]
          rw [h0_2, add_zero, BraidWord.seifertMatrix_apply, BraidWord.seifertMatrix_apply,
            ite_eq_right hac, ite_eq_right hlne, ite_eq_right hm1, ite_eq_right hac.symm,
            ite_eq_right hlne.symm, ite_eq_left hm2]
          simp only [hm.1, ↓reduceIte, hla', true_and, h21, h12, zero_add]
          rw [← hinterleave hll]
          by_cases h1' : a.1.1 < c.1.1 ∧ c.1.1 < a.1.2 ∧ a.1.2 < c.1.2 <;>
            by_cases h2' : c.1.1 < a.1.1 ∧ a.1.1 < c.1.2 ∧ c.1.2 < a.1.2 <;>
            simp [h1', h2']
        · have hn1 : ¬(l.val ≠ 0 ∧ w.levelAt a.1.1 = some (l.val - 1)) := fun ⟨h0, heq⟩ ↦
            hm ⟨h0, Option.some.inj (hla.symm.trans heq)⟩
          have hn2 : w.levelAt a.1.1 ≠ some (l.val + 1) := fun heq ↦
            hp (Option.some.inj (hla.symm.trans heq))
          have h0_1 : (if l.val = 0 then (0 : ZMod 2)
              else (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
                    then x a else 0) +
                   (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
                    then x a else 0)) = 0 := by
            by_cases h0 : l.val = 0
            · simp only [h0, ↓reduceIte]
            · have hne : w.levelAt a.1.1 ≠ some (l.val - 1) := fun heq ↦ hn1 ⟨h0, heq⟩
              simp only [h0, ↓reduceIte, hne, false_and, add_zero]
          have h0_2 : (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2
                then x a else 0) +
              (if w.levelAt a.1.1 = some (l.val + 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2
                then x a else 0) = 0 := by
            simp only [hn2, false_and, ↓reduceIte, add_zero]
          have hm1 : w.levelAt a.1.1 ≠ (w.levelAt c.1.1).map (· + 1) := by
            rw [hl, Option.map_some]; exact hn2
          have hm2 : w.levelAt c.1.1 ≠ (w.levelAt a.1.1).map (· + 1) := by
            rw [hla, hl, Option.map_some, ne_eq, Option.some.injEq]
            intro heq; exact hm ⟨by omega, by omega⟩
          rw [h0_1, h0_2, add_zero, add_zero, BraidWord.seifertMatrix_apply,
            BraidWord.seifertMatrix_apply, ite_eq_right hac, ite_eq_right hlne, ite_eq_right hm1,
            ite_eq_right hac.symm, ite_eq_right hlne.symm, ite_eq_right hm2]
          simp [h21, h12]
  simp_rw [hterm, Finset.sum_add_distrib]
  have ha_snd : (∑ a : w.seifertLoops, if a.1.2 = c.1.1 then x a else 0) =
      braidActiveSum w x c.1.1 l.val := by rw [← hwl1, braidActiveSum_at_snd_eq w x hc1]
  have ha_fst : (∑ a : w.seifertLoops, if a.1.1 = c.1.2 then x a else 0) =
      braidActiveSum w x (c.1.2 + 1) l.val := by rw [← hwl2, braidActiveSum_succ_at_fst_eq w x hc2]
  have ha_lo : (∑ a : w.seifertLoops, if l.val = 0 then (0 : ZMod 2)
      else (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.1 ∧ c.1.1 ≤ a.1.2 then x a
            else 0) +
           (if w.levelAt a.1.1 = some (l.val - 1) ∧ a.1.1 < c.1.2 ∧ c.1.2 ≤ a.1.2 then x a
            else 0)) =
      (if l.val = 0 then 0 else braidActiveSum w x c.1.1 (l.val - 1)) +
        (if l.val = 0 then 0 else braidActiveSum w x c.1.2 (l.val - 1)) := by
    by_cases h0 : l.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.sum_add_distrib, braidActiveSum]
  rw [ha_snd, ha_fst, ha_lo]
  simp only [braidActiveSum]

private lemma mem_ker_seifertModTwoBilin_iff {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) :
    x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix) ↔
      ∀ c : w.seifertLoops, vertexResidue w x c.1.1 = vertexResidue w x c.1.2 := by
  classical
  rw [LinearMap.mem_ker]
  constructor
  · intro hx c
    have h0 := congrArg (· (Pi.single c (1 : ZMod 2))) hx
    simp only [LinearMap.zero_apply, seifertModTwoBilin_single_eq_vertexResidue_add] at h0
    have hadd := congrArg (· + vertexResidue w x c.1.2) h0
    simpa [add_assoc, zmod2_add_self] using hadd
  · intro h
    refine LinearMap.ext fun y ↦ ?_
    have hy : y = ∑ c : w.seifertLoops, y c • Pi.single c (1 : ZMod 2) := by
      ext d; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul, seifertModTwoBilin_single_eq_vertexResidue_add, h c,
      zmod2_add_self, mul_zero]

private lemma vertexResidue_const_of_mem_ker {n : ℕ} {w : BraidWord (n + 1)}
    {x : w.seifertLoops → ZMod 2}
    (hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix))
    {l s t : ℕ} (hs : s < w.length) (ht : t < w.length)
    (hsl : w.levelAt s = some l) (htl : w.levelAt t = some l) :
    vertexResidue w x s = vertexResidue w x t := by
  have hloop := (mem_ker_seifertModTwoBilin_iff w x).mp hx
  have haux : ∀ b : ℕ, ∀ a : ℕ, a ≤ b → b < w.length → w.levelAt a = some l →
      w.levelAt b = some l → vertexResidue w x a = vertexResidue w x b := by
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro a hab hb hal hbl
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · let prevs := Finset.univ.filter fun k : Fin b ↦ w.levelAt k.val = some l
        have hne : prevs.Nonempty := ⟨⟨a, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩⟩
        let m := prevs.max' hne
        have hm_mem := Finset.mem_filter.mp (prevs.max'_mem hne)
        have hloop_m : (m.val, b) ∈ w.seifertLoops := by
          rw [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff]
          refine ⟨m.isLt, hb, hbl.trans hm_mem.2.symm, fun k hk1 hk2 heq ↦ ?_⟩
          have hk_mem : ⟨k, hk1⟩ ∈ prevs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hm_mem.2⟩
          have hle := prevs.le_max' ⟨k, hk1⟩ hk_mem
          change k ≤ m.val at hle
          omega
        have ha_le : a ≤ m.val := by
          have ha_mem : ⟨a, hlt⟩ ∈ prevs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩
          exact prevs.le_max' ⟨a, hlt⟩ ha_mem
        have ihm := ih m.val m.isLt a ha_le (m.isLt.trans hb) hal hm_mem.2
        exact ihm.trans (hloop ⟨(m.val, b), hloop_m⟩)
  rcases le_total s t with hst | hts
  · exact haux t s hst ht hsl htl
  · exact (haux s t hts hs htl hsl).symm

/-! ### Section 3: Boundary Cycles, Surjectivity, and `finrank` of the Radical -/

/-- Modulo-`2` partial sum of `f` over strands below level `l` at step `t` along `w`. -/
noncomputable def braidStrandSumBelow {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) (t l : ℕ) : ZMod 2 :=
  ∑ r : Fin (n + 1), if r.val < l then f (braidPrefixPerm w t r) else 0

/-- Defining expression for `braidStrandSumBelow`. -/
theorem braidStrandSumBelow_def {n : ℕ} (w : BraidWord (n + 1)) (f : Fin (n + 1) → ZMod 2)
    (t l : ℕ) :
    braidStrandSumBelow w f t l =
      ∑ r : Fin (n + 1), if r.val < l then f (braidPrefixPerm w t r) else 0 := by
  unfold braidStrandSumBelow; rfl

@[simp]
theorem braidStrandSumBelow_zero {n : ℕ} (w : BraidWord (n + 1)) (f : Fin (n + 1) → ZMod 2)
    (t : ℕ) : braidStrandSumBelow w f t 0 = 0 := by
  simp [braidStrandSumBelow]

private lemma strandSumBelow_ge {n : ℕ} (w : BraidWord (n + 1)) (f : Fin (n + 1) → ZMod 2)
    (t : ℕ) {l : ℕ} (hl : n + 1 ≤ l) :
    braidStrandSumBelow w f t l = ∑ r : Fin (n + 1), f r := by
  have h1 : braidStrandSumBelow w f t l = ∑ r : Fin (n + 1), f (braidPrefixPerm w t r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le r.isLt hl) h
  rw [h1]
  exact Fintype.sum_equiv (braidPrefixPerm w t) _ _ fun _ ↦ rfl

private lemma strandSumBelow_length {n : ℕ} (w : BraidWord (n + 1)) (f : Fin (n + 1) → ZMod 2)
    (hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r) (l : ℕ) :
    braidStrandSumBelow w f w.length l = braidStrandSumBelow w f 0 l := by
  simp only [braidStrandSumBelow, braidPrefixPerm_length, braidPrefixPerm_zero,
    Equiv.Perm.one_apply, hf]

private lemma strandSumBelow_succ_ne {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) {t : ℕ} (ht : t < w.length) {l : ℕ} (hl : l ≠ w[t].1.val + 1) :
    braidStrandSumBelow w f (t + 1) l = braidStrandSumBelow w f t l := by
  let τ := BraidGroup.transposition w[t].1
  have hlt : ∀ r : Fin (n + 1), (τ r).val < l ↔ r.val < l := fun r ↦ by
    dsimp only [τ]; rw [BraidGroup.val_transposition_apply]; split_ifs <;> omega
  refine (Fintype.sum_equiv τ _ _ fun r ↦ ?_).symm
  rw [braidPrefixPerm_succ w ht,
    ← Equiv.Perm.mul_apply (f := braidPrefixPerm w t * BraidGroup.transposition w[t].1) (g := τ)]
  dsimp only [τ]
  rw [mul_assoc, BraidGroup.transposition_mul_self, mul_one]
  exact if_congr (hlt r).symm rfl rfl

theorem braidStrandSumBelow_succ_add_eq {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) {t : ℕ} (ht : t < w.length) :
    braidStrandSumBelow w f (t + 1) (w[t].1.val + 1) +
        braidStrandSumBelow w f t (w[t].1.val + 1) =
      f (braidPrefixPerm w t (BraidGroup.strand w[t].1)) +
        f (braidPrefixPerm w t (BraidGroup.strandSucc w[t].1)) := by
  set i := w[t].1
  have hti : w[t].1 = i := rfl
  let τ := BraidGroup.transposition i
  have hsum : braidStrandSumBelow w f (t + 1) (i.val + 1) =
      ∑ r : Fin (n + 1), if (τ r).val < i.val + 1 then f (braidPrefixPerm w t r) else 0 := by
    refine (Fintype.sum_equiv τ _ _ fun r ↦ ?_).symm
    rw [braidPrefixPerm_succ w ht, hti,
      ← Equiv.Perm.mul_apply (f := braidPrefixPerm w t * BraidGroup.transposition i) (g := τ)]
    dsimp only [τ]
    rw [mul_assoc, BraidGroup.transposition_mul_self, mul_one]
  rw [hsum, braidStrandSumBelow, ← Finset.sum_add_distrib]
  have hne := BraidGroup.strand_ne_strandSucc i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (BraidGroup.strand i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have h0 : ∑ r ∈ (Finset.univ.erase (BraidGroup.strand i)).erase (BraidGroup.strandSucc i),
      ((if (τ r).val < i.val + 1 then f (braidPrefixPerm w t r) else 0) +
       (if r.val < i.val + 1 then f (braidPrefixPerm w t r) else 0)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      simp only [Finset.mem_erase] at hr
      have hval : (τ r).val = r.val := by
        dsimp only [τ]; rw [BraidGroup.val_transposition_apply]
        have h1' : r.val ≠ i.val := fun h ↦ hr.2.1 (Fin.ext (by simp [h]))
        have h2' : r.val ≠ i.val + 1 := fun h ↦ hr.1 (Fin.ext (by simp [h]))
        simp [h1', h2']
      rw [hval]; split_ifs <;> simp [zmod2_add_self]
  rw [h0, add_zero]
  simp [τ]

/-- Modulo-`2` Seifert-loop boundary cycle associated to a strand-coloring `f`. -/
noncomputable def braidBoundaryCycle {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) : w.seifertLoops → ZMod 2 := fun c ↦
  match w.levelAt c.1.1 with
  | none => 0
  | some l =>
    braidStrandSumBelow w f (c.1.1 + 1) (l + 1) + braidStrandSumBelow w f 0 (l + 1)

/-- Defining expression for `braidBoundaryCycle`. -/
theorem braidBoundaryCycle_def {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) (c : w.seifertLoops) :
    braidBoundaryCycle w f c =
      match w.levelAt c.1.1 with
      | none => 0
      | some l =>
        braidStrandSumBelow w f (c.1.1 + 1) (l + 1) + braidStrandSumBelow w f 0 (l + 1) := by
  unfold braidBoundaryCycle; rfl

theorem braidBoundaryCycle_add {n : ℕ} (w : BraidWord (n + 1)) (f g : Fin (n + 1) → ZMod 2) :
    braidBoundaryCycle w (f + g) = braidBoundaryCycle w f + braidBoundaryCycle w g := by
  ext c; obtain ⟨l, hl⟩ := levelAt_fst_eq_some c
  simp only [braidBoundaryCycle, hl, Pi.add_apply, braidStrandSumBelow, Finset.sum_add_distrib,
    ite_add_zero]
  ring

theorem braidBoundaryCycle_smul {n : ℕ} (w : BraidWord (n + 1)) (a : ZMod 2)
    (f : Fin (n + 1) → ZMod 2) : braidBoundaryCycle w (a • f) = a • braidBoundaryCycle w f := by
  ext c; obtain ⟨l, hl⟩ := levelAt_fst_eq_some c
  simp only [braidBoundaryCycle, hl, Pi.smul_apply, smul_eq_mul, braidStrandSumBelow,
    mul_add, Finset.mul_sum, mul_ite, mul_zero]

private lemma strandSumBelow_const_between {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) {l a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (hnone : ∀ k, a ≤ k → k < b → w.levelAt k ≠ some l) :
    braidStrandSumBelow w f b (l + 1) = braidStrandSumBelow w f a (l + 1) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hm : m < w.length := by omega
      have hne : l + 1 ≠ w[m].1.val + 1 := fun h ↦
        hnone m (by omega) (Nat.lt_succ_self m)
          ((BraidWord.levelAt_eq_some_iff _).mpr ⟨hm, by omega⟩)
      rw [strandSumBelow_succ_ne w f hm hne]
      exact ih (by omega) (by omega) fun k hk1 hk2 ↦ hnone k hk1 (hk2.trans (Nat.lt_succ_self m))

theorem braidActiveSum_braidBoundaryCycle {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) (hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r)
    {t : ℕ} (ht : t ≤ w.length) (l : ℕ) :
    braidActiveSum w (braidBoundaryCycle w f) t l =
      braidStrandSumBelow w f t (l + 1) + braidStrandSumBelow w f 0 (l + 1) := by
  by_cases hln : n ≤ l
  · rw [activeSum_ge w _ t hln, strandSumBelow_ge w f t (by omega),
      strandSumBelow_ge w f 0 (by omega), zmod2_add_self]
  · push Not at hln
    by_cases hloop : ∃ c : w.seifertLoops, w.levelAt c.1.1 = some l ∧ c.1.1 < t ∧ t ≤ c.1.2
    · obtain ⟨c, hcl, hc1, hc2⟩ := hloop
      have hact : braidActiveSum w (braidBoundaryCycle w f) t l = braidBoundaryCycle w f c := by
        rw [braidActiveSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        simp only [hcl, hc1, hc2, and_self, ↓reduceIte]
        have h0 : ∑ a ∈ Finset.univ.erase c,
            (if w.levelAt a.1.1 = some l ∧ a.1.1 < t ∧ t ≤ a.1.2 then braidBoundaryCycle w f a
             else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun ⟨hal, ha1, ha2⟩ ↦ ?_
          have hne := (Finset.mem_erase.mp ha).1
          exfalso
          rcases lt_trichotomy a.1.1 c.1.1 with hlt | heq | hgt
          · exact levelAt_ne_between a hlt (by omega) (hcl.trans hal.symm)
          · exact hne (eq_of_fst_eq heq)
          · exact levelAt_ne_between c hgt (by omega) (hal.trans hcl.symm)
        rw [h0, add_zero]
      rw [hact, braidBoundaryCycle, hcl]
      have hst := strandSumBelow_const_between w f (l := l) (a := c.1.1 + 1) (b := t)
        hc1 ht fun k hk1 hk2 hkl ↦ levelAt_ne_between c hk1 (by omega) (hkl.trans hcl.symm)
      rw [hst]
    · have hact : braidActiveSum w (braidBoundaryCycle w f) t l = 0 :=
        Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨c, h⟩ hloop
      rw [hact]
      by_cases hpre : ∃ k, k < t ∧ w.levelAt k = some l
      · have hpost : ∀ k, t ≤ k → k < w.length → w.levelAt k ≠ some l := by
          intro k htk hkw hkl
          let s_set := Finset.univ.filter fun m : Fin t ↦ w.levelAt m.val = some l
          obtain ⟨k0, hk0t, hk0l⟩ := hpre
          have hsne : s_set.Nonempty :=
            ⟨⟨k0, hk0t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0l⟩⟩
          let s := s_set.max' hsne
          have hsl : w.levelAt s.val = some l := (Finset.mem_filter.mp (s_set.max'_mem hsne)).2
          let m_set := Finset.univ.filter fun m : Fin w.length ↦ t ≤ m.val ∧
            w.levelAt m.val = some l
          have hmne : m_set.Nonempty :=
            ⟨⟨k, hkw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk, hkl⟩⟩
          let m := m_set.min' hmne
          have hm_mem := Finset.mem_filter.mp (m_set.min'_mem hmne)
          have hmem : (s.val, m.val) ∈ w.seifertLoops := by
            rw [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff]
            refine ⟨lt_of_lt_of_le s.isLt hm_mem.2.1, m.isLt, hm_mem.2.2.trans hsl.symm,
              fun r hr1 hr2 hrl ↦ ?_⟩
            by_cases hrt : r < t
            · have hr_mem : ⟨r, hrt⟩ ∈ s_set :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrl.trans hsl⟩
              have hle := s_set.le_max' ⟨r, hrt⟩ hr_mem
              change r ≤ s.val at hle; omega
            · have hrt' : t ≤ r := not_lt.mp hrt
              have hr_mem : ⟨r, hr1.trans m.isLt⟩ ∈ m_set :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt', hrl.trans hsl⟩
              have hle := m_set.min'_le ⟨r, hr1.trans m.isLt⟩ hr_mem
              change m.val ≤ r at hle; omega
          exact hloop ⟨⟨(s.val, m.val), hmem⟩, hsl, s.isLt, hm_mem.2.1⟩
        rw [← strandSumBelow_const_between w f ht (le_refl w.length) hpost,
          strandSumBelow_length w f hf, zmod2_add_self]
      · have hnone : ∀ k, 0 ≤ k → k < t → w.levelAt k ≠ some l :=
        fun k _ hkt hkl ↦ hpre ⟨k, hkt, hkl⟩
        rw [strandSumBelow_const_between w f (Nat.zero_le t) ht hnone, zmod2_add_self]

private lemma vertexResidue_boundaryCycle {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) (hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r)
    {t : ℕ} (ht : t < w.length) :
    vertexResidue w (braidBoundaryCycle w f) t =
      f (BraidGroup.strand w[t].1) + f (BraidGroup.strandSucc w[t].1) := by
  have hwt : w.levelAt t = some w[t].1.val := (BraidWord.levelAt_eq_some_iff _).mpr ⟨ht, rfl⟩
  simp only [vertexResidue, hwt, braidActiveSum_braidBoundaryCycle w f hf ht.le,
    braidActiveSum_braidBoundaryCycle w f hf ht]
  have hlo : (if w[t].1.val = 0 then (0 : ZMod 2)
      else braidStrandSumBelow w f t (w[t].1.val - 1 + 1) +
        braidStrandSumBelow w f 0 (w[t].1.val - 1 + 1)) =
      braidStrandSumBelow w f t w[t].1.val + braidStrandSumBelow w f 0 w[t].1.val := by
    by_cases h0 : w[t].1.val = 0
    · simp [h0, braidStrandSumBelow_zero]
    · have : w[t].1.val - 1 + 1 = w[t].1.val := by omega
      simp [h0, this]
  rw [hlo]
  have hdiff : ∀ s : ℕ,
      braidStrandSumBelow w f s w[t].1.val + braidStrandSumBelow w f s (w[t].1.val + 2) =
      f (braidPrefixPerm w s (BraidGroup.strand w[t].1)) +
        f (braidPrefixPerm w s (BraidGroup.strandSucc w[t].1)) := fun s ↦ by
    simp only [braidStrandSumBelow, ← Finset.sum_add_distrib]
    have hsplit : ∀ r : Fin (n + 1),
        (if r.val < w[t].1.val then f (braidPrefixPerm w s r) else 0) +
          (if r.val < w[t].1.val + 2 then f (braidPrefixPerm w s r) else 0) =
        if r = BraidGroup.strand w[t].1 ∨ r = BraidGroup.strandSucc w[t].1
          then f (braidPrefixPerm w s r) else 0 := fun r ↦ by
      by_cases hr1 : r = BraidGroup.strand w[t].1
      · subst hr1; simp
      · by_cases hr2 : r = BraidGroup.strandSucc w[t].1
        · subst hr2; simp [hr1]
        · have hlt : r.val < w[t].1.val ↔ r.val < w[t].1.val + 2 := by
            have : r.val ≠ w[t].1.val := fun h ↦ hr1 (Fin.ext (by simp [h]))
            have : r.val ≠ w[t].1.val + 1 := fun h ↦ hr2 (Fin.ext (by simp [h]))
            omega
          by_cases h : r.val < w[t].1.val
          · simp [hr1, hr2, h, hlt.mp h, zmod2_add_self]
          · simp [hr1, hr2, h, mt hlt.mpr h]
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (BraidGroup.strand w[t].1)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨(BraidGroup.strand_ne_strandSucc w[t].1).symm, Finset.mem_univ _⟩)]
    have h0 : ∑ r ∈ (Finset.univ.erase (BraidGroup.strand w[t].1)).erase
          (BraidGroup.strandSucc w[t].1),
        (if r = BraidGroup.strand w[t].1 ∨ r = BraidGroup.strandSucc w[t].1
          then f (braidPrefixPerm w s r) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp only [Finset.mem_erase] at hr
        simp [hr.1, hr.2.1]
    rw [h0, add_zero]
    simp [BraidGroup.strand_ne_strandSucc w[t].1]
  have hstep := braidStrandSumBelow_succ_add_eq w f ht
  have hd0 := hdiff 0
  rw [braidPrefixPerm_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at hd0
  have hz := zmod2_add_self (braidStrandSumBelow w f 0 (w[t].1.val + 1))
  have hz1 := zmod2_add_self (f (braidPrefixPerm w t (BraidGroup.strand w[t].1)))
  have hz2 := zmod2_add_self (f (braidPrefixPerm w t (BraidGroup.strandSucc w[t].1)))
  linear_combination hstep + hdiff t + hd0 + hz + hz1 + hz2

/-- Any strand coloring `f` invariant under `permHom w.toBraid` yields a boundary cycle in the
modulo-`2` radical `LinearMap.ker (seifertModTwoBilin w.seifertMatrix)`. -/
theorem braidBoundaryCycle_mem_ker {n : ℕ} (w : BraidWord (n + 1)) (f : Fin (n + 1) → ZMod 2)
    (hf : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r) :
    braidBoundaryCycle w f ∈
      LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix) := by
  rw [mem_ker_seifertModTwoBilin_iff]
  intro c
  have hc1 := fst_lt_length c
  have hc2 := snd_lt_length c
  rw [vertexResidue_boundaryCycle w f hf hc1, vertexResidue_boundaryCycle w f hf hc2]
  have hwl1 : w.levelAt c.1.1 = some w[c.1.1].1.val :=
    (BraidWord.levelAt_eq_some_iff _).mpr ⟨hc1, rfl⟩
  have hwl2 : w.levelAt c.1.2 = some w[c.1.2].1.val :=
    (BraidWord.levelAt_eq_some_iff _).mpr ⟨hc2, rfl⟩
  have heq : w[c.1.2].1 = w[c.1.1].1 :=
    Fin.ext (Option.some.inj (hwl2.symm.trans ((levelAt_snd_eq c).trans hwl1)))
  rw [heq]

private noncomputable def kerLevelDiff {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) (i : Fin n) : ZMod 2 :=
  if h : ∃ k < w.length, w.levelAt k = some i.val then vertexResidue w x (Nat.find h) else 0

private lemma vertexResidue_eq_kerLevelDiff {n : ℕ} {w : BraidWord (n + 1)}
    {x : w.seifertLoops → ZMod 2}
    (hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix))
    {t : ℕ} (ht : t < w.length) (i : Fin n) (hti : w.levelAt t = some i.val) :
    vertexResidue w x t = kerLevelDiff w x i := by
  have hex : ∃ k < w.length, w.levelAt k = some i.val := ⟨t, ht, hti⟩
  dsimp only [kerLevelDiff]
  simp only [hex, ↓reduceDIte]
  exact vertexResidue_const_of_mem_ker hx ht (Nat.find_spec hex).1 hti (Nat.find_spec hex).2

private noncomputable def kerBoundaryPreimage {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) (r : Fin (n + 1)) : ZMod 2 :=
  ∑ i : Fin n, if i.val < r.val then kerLevelDiff w x i else 0

private lemma kerBoundaryPreimage_diff {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) (l : Fin n) :
    kerBoundaryPreimage w x (BraidGroup.strand l) +
      kerBoundaryPreimage w x (BraidGroup.strandSucc l) = kerLevelDiff w x l := by
  simp only [kerBoundaryPreimage, BraidGroup.val_strand, BraidGroup.val_strandSucc,
    ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, zero_add]
  have h0 : ∑ i ∈ Finset.univ.erase l,
      ((if i.val < l.val then kerLevelDiff w x i else 0) +
       (if i.val < l.val + 1 then kerLevelDiff w x i else 0)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : i.val ≠ l.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      by_cases hlt : i.val < l.val
      · have hlt' : i.val < l.val + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, zmod2_add_self]
      · have hlt' : ¬(i.val < l.val + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte, add_zero]
  rw [h0, add_zero]

private def kerUPos {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t : ℕ) (r : Fin (n + 1)) : ZMod 2 :=
  (if r.val = 0 then 0 else braidActiveSum w x t (r.val - 1)) + braidActiveSum w x t r.val

private noncomputable def kerHVal {n : ℕ} (w : BraidWord (n + 1)) (x : w.seifertLoops → ZMod 2)
    (t : ℕ) (r : Fin (n + 1)) : ZMod 2 :=
  kerUPos w x t r + kerBoundaryPreimage w x r

private lemma kerHVal_step {n : ℕ} {w : BraidWord (n + 1)} {x : w.seifertLoops → ZMod 2}
    (hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix))
    {t : ℕ} (ht : t < w.length) (r : Fin (n + 1)) :
    kerHVal w x (t + 1) r = kerHVal w x t (BraidGroup.transposition w[t].1 r) := by
  set l := w[t].1
  have hl_eq : w[t].1.val = l.val := rfl
  have htl : w.levelAt t = some l.val := (BraidWord.levelAt_eq_some_iff _).mpr ⟨ht, rfl⟩
  have hvr_def : kerLevelDiff w x l =
      braidActiveSum w x t l.val + braidActiveSum w x (t + 1) l.val +
        (if l.val = 0 then 0 else braidActiveSum w x t (l.val - 1)) +
        braidActiveSum w x t (l.val + 1) := by
    rw [← vertexResidue_eq_kerLevelDiff hx ht l htl, vertexResidue, htl]
  by_cases hr1 : r = BraidGroup.strand l
  · subst hr1
    rw [BraidGroup.transposition_apply_strand]
    simp only [kerHVal, kerUPos, BraidGroup.val_strand, BraidGroup.val_strandSucc,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hd_eq : kerBoundaryPreimage w x (BraidGroup.strand l) =
        kerBoundaryPreimage w x (BraidGroup.strandSucc l) + kerLevelDiff w x l := by
      rw [← kerBoundaryPreimage_diff w x l, add_left_comm, zmod2_add_self, add_zero]
    have hne1 : (if l.val = 0 then (0 : ZMod 2) else braidActiveSum w x (t + 1) (l.val - 1)) =
        if l.val = 0 then 0 else braidActiveSum w x t (l.val - 1) := by
      by_cases h0 : l.val = 0
      · simp only [h0, ↓reduceIte]
      · have hne : l.val - 1 ≠ w[t].1.val := by rw [hl_eq]; omega
        simp only [h0, ↓reduceIte, activeSum_succ_ne w x ht hne]
    rw [hd_eq, hvr_def, hne1]
    have h0 := zmod2_add_self (if l.val = 0 then (0 : ZMod 2) else braidActiveSum w x t (l.val - 1))
    have h1 := zmod2_add_self (braidActiveSum w x (t + 1) l.val)
    linear_combination h0 + h1
  · by_cases hr2 : r = BraidGroup.strandSucc l
    · subst hr2
      rw [BraidGroup.transposition_apply_strandSucc]
      simp only [kerHVal, kerUPos, BraidGroup.val_strandSucc, BraidGroup.val_strand,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hd_eq : kerBoundaryPreimage w x (BraidGroup.strandSucc l) =
          kerBoundaryPreimage w x (BraidGroup.strand l) + kerLevelDiff w x l := by
        rw [← kerBoundaryPreimage_diff w x l, ← add_assoc, zmod2_add_self, zero_add]
      have hne : l.val + 1 ≠ w[t].1.val := by rw [hl_eq]; omega
      have hne2 : braidActiveSum w x (t + 1) (l.val + 1) = braidActiveSum w x t (l.val + 1) :=
        activeSum_succ_ne w x ht hne
      rw [hd_eq, hvr_def, hne2]
      have h1 := zmod2_add_self (braidActiveSum w x (t + 1) l.val)
      have h2 := zmod2_add_self (braidActiveSum w x t (l.val + 1))
      linear_combination h1 + h2
    · rw [BraidGroup.transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
      have hr_ne1 : r.val ≠ l.val := fun h ↦ hr1 (Fin.ext (by simp [h]))
      have hr_ne2 : r.val ≠ l.val + 1 := fun h ↦ hr2 (Fin.ext (by simp [h]))
      have hne1 : (if r.val = 0 then (0 : ZMod 2) else braidActiveSum w x (t + 1) (r.val - 1)) =
          if r.val = 0 then 0 else braidActiveSum w x t (r.val - 1) := by
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceIte]
        · have hne : r.val - 1 ≠ w[t].1.val := by rw [hl_eq]; omega
          simp only [h0, ↓reduceIte, activeSum_succ_ne w x ht hne]
      have hne2' : r.val ≠ w[t].1.val := by rw [hl_eq]; exact hr_ne1
      have hne2 : braidActiveSum w x (t + 1) r.val = braidActiveSum w x t r.val :=
        activeSum_succ_ne w x ht hne2'
      simp only [kerHVal, kerUPos, hne1, hne2]

private lemma kerHVal_eq_prefixPerm {n : ℕ} {w : BraidWord (n + 1)} {x : w.seifertLoops → ZMod 2}
    (hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix))
    (t : ℕ) (ht : t ≤ w.length) (r : Fin (n + 1)) :
    kerHVal w x t r = kerBoundaryPreimage w x (braidPrefixPerm w t r) := by
  induction t generalizing r with
  | zero =>
    simp only [kerHVal, kerUPos, activeSum_zero, ite_self, add_zero, zero_add,
      braidPrefixPerm_zero, Equiv.Perm.one_apply]
  | succ m ih =>
    have hm : m < w.length := by omega
    rw [kerHVal_step hx hm r, braidPrefixPerm_succ w hm, Equiv.Perm.mul_apply, ih hm.le]

private lemma sum_kerUPos_eq_braidActiveSum {n : ℕ} (w : BraidWord (n + 1))
    (x : w.seifertLoops → ZMod 2) (t : ℕ) (k : ℕ) (hk : k ≤ n) :
    (∑ r : Fin (n + 1), if r.val < k + 1 then kerUPos w x t r else 0) =
      braidActiveSum w x t k := by
  induction k with
  | zero =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have h0 : ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (if r.val < 1 then kerUPos w x t r else 0) = 0 := Finset.sum_eq_zero fun r hr ↦ by
      have : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [show ¬(r.val < 1) by omega]
    rw [h0, add_zero]; simp [kerUPos]
  | succ m ih =>
    let r_last : Fin (n + 1) := ⟨m + 1, by omega⟩
    have hstep : ∀ r : Fin (n + 1),
        (if r.val < m + 2 then kerUPos w x t r else 0) =
        (if r.val < m + 1 then kerUPos w x t r else 0) +
          (if r = r_last then kerUPos w x t r else 0) := fun r ↦ by
      by_cases hr : r = r_last
      · subst hr; simp [r_last]
      · have hneq : r.val ≠ m + 1 := fun h ↦ hr (Fin.ext h)
        have hlt : r.val < m + 2 ↔ r.val < m + 1 := by omega
        simp [hr, hlt]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    rw [ih (by omega)]
    simp only [kerUPos, r_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hz := zmod2_add_self (braidActiveSum w x t m)
    linear_combination hz

/-- Every element of `LinearMap.ker (seifertModTwoBilin w.seifertMatrix)` is a `braidBoundaryCycle`
of an invariant strand coloring `f`. -/
theorem exists_braidBoundaryCycle_eq_of_mem_ker {n : ℕ} (w : BraidWord (n + 1))
    {x : w.seifertLoops → ZMod 2}
    (hx : x ∈ LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix)) :
    ∃ f : Fin (n + 1) → ZMod 2,
      (∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r) ∧ braidBoundaryCycle w f = x := by
  let f := kerBoundaryPreimage w x
  have hf_inv : ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r := fun r ↦ by
    dsimp only [f]
    rw [← braidPrefixPerm_length w, ← kerHVal_eq_prefixPerm hx w.length (le_refl _) r]
    simp only [kerHVal, kerUPos, activeSum_length, ite_self, add_zero, zero_add]
  refine ⟨f, hf_inv, ?_⟩
  ext c
  obtain ⟨l, hl⟩ := levelAt_fst_eq_some c
  have hc1 := fst_lt_length c
  have hmid := (activeSum_loop_mid w x c l.val hl).1
  rw [braidBoundaryCycle, hl]
  dsimp only
  have htel : braidStrandSumBelow w f (c.1.1 + 1) (l.val + 1) +
      braidStrandSumBelow w f 0 (l.val + 1) = braidActiveSum w x (c.1.1 + 1) l.val := by
    simp only [braidStrandSumBelow, braidPrefixPerm_zero, Equiv.Perm.one_apply,
      ← Finset.sum_add_distrib]
    have hterm : ∀ r : Fin (n + 1),
        (if r.val < l.val + 1 then f (braidPrefixPerm w (c.1.1 + 1) r) else 0) +
          (if r.val < l.val + 1 then f r else 0) =
        if r.val < l.val + 1 then kerUPos w x (c.1.1 + 1) r else 0 := fun r ↦ by
      by_cases hr : r.val < l.val + 1
      · simp only [hr, ↓reduceIte, ← kerHVal_eq_prefixPerm hx (c.1.1 + 1) hc1 r, kerHVal, f]
        have hz := zmod2_add_self (kerBoundaryPreimage w x r)
        linear_combination hz
      · simp [hr]
    simp_rw [hterm]
    exact sum_kerUPos_eq_braidActiveSum w x (c.1.1 + 1) l.val (by omega)
  rw [htel, hmid]

private def invSpace {n : ℕ} (w : BraidWord (n + 1)) : Submodule (ZMod 2) (Fin (n + 1) →
    ZMod 2) where
  carrier := { f | ∀ r, f (BraidGroup.permHom (n + 1) w.toBraid r) = f r }
  zero_mem' _ := rfl
  add_mem' ha hb r := by simp [ha r, hb r]
  smul_mem' _ _ ha r := by simp [ha r]

private lemma invSpace_sameCycle {n : ℕ} {w : BraidWord (n + 1)} {f : Fin (n + 1) → ZMod 2}
    (hf : f ∈ invSpace w) {a b : Fin (n + 1)}
    (h : (BraidGroup.permHom (n + 1) w.toBraid).SameCycle a b) : f a = f b := by
  obtain ⟨k, rfl⟩ := h
  set π := BraidGroup.permHom (n + 1) w.toBraid
  have hinv : ∀ r, f (π⁻¹ r) = f r := fun r ↦ by simpa [π] using (hf (π⁻¹ r)).symm
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ m ih => rw [_root_.zpow_add_one, Equiv.Perm.mul_apply, ← ih, hf]
  | pred m ih => rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply, ← ih, hinv]

private noncomputable def invSpaceEquiv {n : ℕ} (w : BraidWord (n + 1)) :
    invSpace w ≃ₗ[ZMod 2] ((⟨n, w.toBraid⟩ : MarkovBraid).Components → ZMod 2) where
  toFun f := Quotient.lift f.1 fun _ _ h ↦ invSpace_sameCycle f.2 h
  invFun g := ⟨fun r ↦ g (Quotient.mk _ r), fun r ↦ by
    have hsc : (BraidGroup.permHom (n + 1) w.toBraid).SameCycle
        (BraidGroup.permHom (n + 1) w.toBraid r) r :=
      Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩
    exact congrArg g (Quotient.sound hsc)⟩
  left_inv _ := rfl
  right_inv g := funext fun K ↦ Quotient.inductionOn K fun _ ↦ rfl
  map_add' _ _ := funext fun K ↦ Quotient.inductionOn K fun _ ↦ rfl
  map_smul' _ _ := funext fun K ↦ Quotient.inductionOn K fun _ ↦ rfl

private lemma finrank_invSpace {n : ℕ} (w : BraidWord (n + 1)) :
    Module.finrank (ZMod 2) (invSpace w) = MarkovBraid.componentCount ⟨n, w.toBraid⟩ := by
  classical
  rw [LinearEquiv.finrank_eq (invSpaceEquiv w), Module.finrank_pi, componentCount_eq_orbitCount,
    orbitCount_def, Nat.card_eq_fintype_card]

private noncomputable def boundaryCycleMap {n : ℕ} (w : BraidWord (n + 1)) :
    invSpace w →ₗ[ZMod 2]
      LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix) where
  toFun f := ⟨braidBoundaryCycle w f.1, braidBoundaryCycle_mem_ker w f.1 f.2⟩
  map_add' f g := Subtype.ext (braidBoundaryCycle_add w f.1 g.1)
  map_smul' c f := Subtype.ext (braidBoundaryCycle_smul w c f.1)

private noncomputable def levelDiffMap {n : ℕ} (w : BraidWord (n + 1)) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ({ i : Fin n // ∃ x ∈ w, x.1 = i } → ZMod 2) where
  toFun f i := f (BraidGroup.strand i.1) + f (BraidGroup.strandSucc i.1)
  map_add' f g := funext fun i ↦ by simp only [Pi.add_apply]; ring
  map_smul' c f := funext fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma levelDiffMap_surjective {n : ℕ} (w : BraidWord (n + 1)) :
    Function.Surjective (levelDiffMap w) := by
  classical
  intro g
  refine ⟨fun r ↦ ∑ i : Fin n, if h : i.val < r.val ∧ ∃ x ∈ w, x.1 = i then g ⟨i, h.2⟩ else 0,
    funext fun ⟨i, hi⟩ ↦ ?_⟩
  simp only [levelDiffMap, LinearMap.coe_mk, AddHom.coe_mk, BraidGroup.val_strand,
    BraidGroup.val_strandSucc, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_self_iff_false, false_and, ↓reduceDIte, Nat.lt_succ_self, hi, and_self, zero_add]
  have h0 : ∑ j ∈ Finset.univ.erase i,
      ((if h : j.val < i.val ∧ ∃ x ∈ w, x.1 = j then g ⟨j, h.2⟩ else 0) +
       (if h : j.val < i.val + 1 ∧ ∃ x ∈ w, x.1 = j then g ⟨j, h.2⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : j.val ≠ i.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases h1 : j.val < i.val
      · have h2 : j.val < i.val + 1 := by omega
        by_cases hmem : ∃ x ∈ w, x.1 = j
        · rw [dite_eq_left ⟨h1, hmem⟩, dite_eq_left ⟨h2, hmem⟩, zmod2_add_self]
        · rw [dite_eq_right (fun h ↦ hmem h.2), dite_eq_right (fun h ↦ hmem h.2), add_zero]
      · have h2 : ¬(j.val < i.val + 1) := by omega
        rw [dite_eq_right (fun h ↦ h1 h.1), dite_eq_right (fun h ↦ h2 h.1), add_zero]
  rw [h0, add_zero]

private lemma mem_ker_levelDiffMap_iff {n : ℕ} (w : BraidWord (n + 1))
    (f : Fin (n + 1) → ZMod 2) :
    f ∈ LinearMap.ker (levelDiffMap w) ↔
      ∀ i : Fin n, (∃ x ∈ w, x.1 = i) →
        f (BraidGroup.strand i) = f (BraidGroup.strandSucc i) := by
  rw [LinearMap.mem_ker, funext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
  · have h0 := h ⟨i, hi⟩
    simp only [levelDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have h1 := congrArg (· + f (BraidGroup.strandSucc i)) h0
    simpa only [add_assoc, zmod2_add_self, add_zero, zero_add] using h1
  · simp only [levelDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, h i hi,
      zmod2_add_self]

private lemma prefixPerm_apply_eq_of_mem_ker_levelDiffMap {n : ℕ} {w : BraidWord (n + 1)}
    {f : Fin (n + 1) → ZMod 2} (hf : f ∈ LinearMap.ker (levelDiffMap w))
    (t : ℕ) (r : Fin (n + 1)) : f (braidPrefixPerm w t r) = f r := by
  have hdiff := (mem_ker_levelDiffMap_iff w f).mp hf
  have htake : ∀ u : BraidWord (n + 1),
      (∀ i : Fin n, (∃ x ∈ u, x.1 = i) →
        f (BraidGroup.strand i) = f (BraidGroup.strandSucc i)) →
      ∀ s : Fin (n + 1), f (BraidGroup.permHom (n + 1) u.toBraid s) = f s := by
    intro u hu
    induction u with
    | nil => intro s; rw [BraidWord.toBraid_nil, map_one, Equiv.Perm.one_apply]
    | cons x u ih =>
      intro s
      rcases x with ⟨i, ε⟩
      have hswap : ∀ q : Fin (n + 1), f (BraidGroup.transposition i q) = f q := fun q ↦ by
        rw [BraidGroup.transposition_eq_swap]
        by_cases hq1 : q = BraidGroup.strand i
        · subst hq1; simp [hu i ⟨(i, ε), List.mem_cons_self, rfl⟩]
        · by_cases hq2 : q = BraidGroup.strandSucc i
          · subst hq2; simp [hu i ⟨(i, ε), List.mem_cons_self, rfl⟩]
          · rw [Equiv.swap_apply_of_ne_of_ne hq1 hq2]
      rw [BraidWord.toBraid_cons, map_mul, permHom_sigma_zpow, Equiv.Perm.mul_apply, hswap]
      exact ih (fun j hj ↦ hu j (let ⟨y, hy, hyj⟩ := hj; ⟨y, List.mem_cons_of_mem _ hy, hyj⟩)) s
  exact htake (w.take t)
    (fun i ⟨x, hx, hxi⟩ ↦ hdiff i ⟨x, List.mem_of_mem_take hx, hxi⟩) r

private noncomputable def kerBoundaryEquiv {n : ℕ} (w : BraidWord (n + 1)) :
    LinearMap.ker (boundaryCycleMap w) ≃ₗ[ZMod 2] LinearMap.ker (levelDiffMap w) where
  toFun f := ⟨f.1.1, by
    rw [mem_ker_levelDiffMap_iff]
    intro i ⟨x, hx, hxi⟩
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    have hvr := vertexResidue_boundaryCycle w f.1.1 f.1.2 ht
    have h0 : braidBoundaryCycle w f.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp f.2)
    have hres0 : vertexResidue w (braidBoundaryCycle w f.1.1) t = 0 := by
      simp only [vertexResidue, h0, braidActiveSum, Pi.zero_apply, ite_self,
        Finset.sum_const_zero, add_zero]
      split <;> rfl
    rw [hres0] at hvr
    have hwi : w[t].1 = i := htx ▸ hxi
    rw [hwi] at hvr
    have h1 := congrArg (· + f.1.1 (BraidGroup.strandSucc i)) hvr.symm
    simpa only [add_assoc, zmod2_add_self, add_zero, zero_add] using h1⟩
  invFun f := ⟨⟨f.1, fun r ↦ by
    rw [← braidPrefixPerm_length w]
    exact prefixPerm_apply_eq_of_mem_ker_levelDiffMap f.2 w.length r⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    ext c
    obtain ⟨l, hl⟩ := levelAt_fst_eq_some c
    simp only [boundaryCycleMap, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk,
      ZeroMemClass.coe_zero, Pi.zero_apply, braidBoundaryCycle, hl, braidStrandSumBelow,
      braidPrefixPerm_zero, Equiv.Perm.one_apply,
      prefixPerm_apply_eq_of_mem_ker_levelDiffMap f.2 (c.1.1 + 1)]
    exact zmod2_add_self _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_ker_boundaryCycleMap {n : ℕ} (w : BraidWord (n + 1)) :
    Module.finrank (ZMod 2) (LinearMap.ker (boundaryCycleMap w)) = unusedLevelCount w + 1 := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker (levelDiffMap w)
  rw [LinearMap.range_eq_top.mpr (levelDiffMap_surjective w), finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h1
  let p : Fin n → Prop := fun i ↦ ∃ x ∈ w, x.1 = i
  have hc1 : Nat.card { i : Fin n // ∃ x ∈ w, x.1 = i } = (Finset.univ.filter p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc2 : unusedLevelCount w = { i ∈ (Finset.univ : Finset (Fin n)) | ¬p i }.card := by
    unfold unusedLevelCount; congr!
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) p
  rw [Finset.card_univ, Fintype.card_fin, ← hc2, ← hc1] at hsum
  rw [← LinearEquiv.finrank_eq (kerBoundaryEquiv w)] at h1
  omega

private lemma finrank_ker_add_unused_eq_comp {n : ℕ} (w : BraidWord (n + 1)) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix)) +
      (unusedLevelCount w + 1) = MarkovBraid.componentCount ⟨n, w.toBraid⟩ := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (boundaryCycleMap w)
  have hsurj : Function.Surjective (boundaryCycleMap w) := fun ⟨x, hx⟩ ↦
    let ⟨f, hf, hfx⟩ := exists_braidBoundaryCycle_eq_of_mem_ker w hx
    ⟨⟨f, hf⟩, Subtype.ext hfx⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_invSpace,
    finrank_ker_boundaryCycleMap] at h1
  exact h1

/-- The `ZMod 2`-nullity of `seifertModTwoBilin w.seifertMatrix` equals `c - 1 - u`, where `c`
is `MarkovBraid.componentCount ⟨n, w.toBraid⟩` and `u` is the number of unused levels in `w`. -/
theorem finrank_ker_seifertModTwoBilin {n : ℕ} (w : BraidWord (n + 1)) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (TauCeti.KnotTheory.seifertModTwoBilin w.seifertMatrix)) =
      MarkovBraid.componentCount ⟨n, w.toBraid⟩ - 1 -
        (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card := by
  have h1 := finrank_ker_add_unused_eq_comp w
  change _ = MarkovBraid.componentCount ⟨n, w.toBraid⟩ - 1 - unusedLevelCount w
  omega

/-- The number of unused levels in `w` is at most
`MarkovBraid.componentCount ⟨n, w.toBraid⟩ - 1`. -/
theorem unusedLevelCount_le_componentCount_sub_one {n : ℕ} (w : BraidWord (n + 1)) :
    (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card ≤
      MarkovBraid.componentCount ⟨n, w.toBraid⟩ - 1 := by
  have h1 := finrank_ker_add_unused_eq_comp w
  change unusedLevelCount w ≤ MarkovBraid.componentCount ⟨n, w.toBraid⟩ - 1
  omega

end KnotTheory.BMWTangleJonesRoots
