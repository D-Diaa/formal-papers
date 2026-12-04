/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Subregular.OrderedSeparations

import Mathlib.Tactic.FinCases

/-!
# Power-Separating, Suffix-Closed, Circular, and Commutative Language Separations

This module establishes strict separation witnesses among the power-separating, suffix-closed,
circular, commutative, and union-free subregular language predicates over small finite alphabets
(`Unit`, `Bool`, `Fin 3`), proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Language.exists_ps_not_nc`: `b(aa)∗` over `Bool` is regular and power-separating yet
  not non-counting (`PS \ NC`).
* `PaperLib.Language.exists_suf_not_nc`: `a∗ ∪ b(aa)∗` over `Bool` is regular and suffix-closed yet
  not non-counting (`SUF \ NC`).
* `PaperLib.Language.exists_even_length_separations`, `PaperLib.Language.exists_reg_not_ps`:
  `(aa)∗` over `Unit` lies in `RL_2^P ∩ REG_2^Z ∩ UF ∩ COMM` (and is regular) yet is not
  power-separating.
* `PaperLib.Language.exists_circ_not_comm_bool`: `{0011, 0110, 1100, 1001}` over `Bool` is
  regular and circular yet not commutative (`CIRC \ COMM`).
* `PaperLib.Language.exists_circ_not_comm`: `{[0, 1, 2], [1, 2, 0], [2, 0, 1]}` over `Fin 3` is
  regular and circular yet not commutative (`CIRC \ COMM`).
* `PaperLib.Language.exists_suf_not_circ`: `{[], [true], [false, true]}` over `Bool` is regular and
  suffix-closed yet not circular (`SUF \ CIRC`).

## References

* H. J. Shyr and G. Thierrin, *Power-separating regular languages*, Math. Systems Theory 8 (1974),
  90–95, doi:10.1007/BF01761710.
* M. Holzer and B. Truthe, *Subregular language families*, Developments in Language Theory (2015),
  LNCS 9168, Springer, doi:10.1007/978-3-319-21500-6.

## Tags

subregular languages, power-separating languages, circular languages, suffix-closed languages
-/

public section

open scoped Computability _root_.List

namespace PaperLib

namespace Language

/-- `PS \ NC` is nonempty over `Bool` (`b(aa)∗` is regular and power-separating, yet not
non-counting). -/
theorem exists_ps_not_nc :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ IsPowerSeparating L ∧ ¬ IsNonCounting L := by
  let L : _root_.Language Bool :=
    { w : _root_.List Bool | ∃ k : ℕ, w = true :: _root_.List.replicate (2 * k) false }
  let M : _root_.DFA Bool (Fin 4) :=
    { step := fun q c ↦
        match q, c with
        | 0, true => 1 | 0, false => 3
        | 1, false => 2 | 1, true => 3
        | 2, false => 1 | 2, true => 3
        | 3, _ => 3
      start := 0
      accept := {1} }
  have heval12 : ∀ n : ℕ,
      (M.evalFrom 1 (_root_.List.replicate n false) = if Even n then 1 else 2) ∧
      (M.evalFrom 2 (_root_.List.replicate n false) = if Even n then 2 else 1) := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      simp only [_root_.List.replicate_succ, _root_.DFA.evalFrom_cons, Nat.even_add_one]
      by_cases he : Even n <;> simp [he, M, ih]
  have hdead : ∀ u : _root_.List Bool, M.evalFrom 3 u = 3 := by
    intro u
    induction u with
    | nil => rfl
    | cons _ u ih => simpa [M, _root_.DFA.evalFrom_cons] using ih
  have hM : M.accepts = L := by
    ext w
    rw [_root_.DFA.mem_accepts]
    rcases w with _ | ⟨c, w⟩
    · change M.eval [] ∈ M.accept ↔
        ∃ k : ℕ, ([] : _root_.List Bool) = true :: _root_.List.replicate (2 * k) false
      simp [M, _root_.DFA.eval]
    · cases c
      · change M.evalFrom (M.step M.start false) w ∈ M.accept ↔
          ∃ k : ℕ, false :: w = true :: _root_.List.replicate (2 * k) false
        simp [M, hdead w]
      · by_cases hall : ∀ b ∈ w, b = false
        · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = _root_.List.replicate n false :=
            ⟨w.length, _root_.List.eq_replicate_iff.mpr ⟨rfl, hall⟩⟩
          simp only [_root_.DFA.eval, _root_.DFA.evalFrom_cons, M, Set.mem_singleton_iff]
          change (M.evalFrom 1 (_root_.List.replicate n false) = 1) ↔
            ∃ k : ℕ, true :: _root_.List.replicate n false =
              true :: _root_.List.replicate (2 * k) false
          rw [(heval12 n).1]
          split_ifs with he
          · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
            obtain ⟨k, hk⟩ := he
            exact ⟨k, by rw [hk, two_mul]⟩
          · constructor
            · intro h; cases h
            · rintro ⟨k, h⟩
              have hlen := congrArg _root_.List.length h
              simp only [_root_.List.length_cons, _root_.List.length_replicate] at hlen
              exact absurd ⟨k, by omega⟩ he
        · push Not at hall
          obtain ⟨b, hb, hbf⟩ := hall
          have hb1 : b = true := Bool.eq_true_of_not_eq_false hbf
          subst hb1
          obtain ⟨u, v, rfl⟩ := _root_.List.append_of_mem hb
          have hne0 : ∀ (z : _root_.List Bool) (q : Fin 4), q ≠ 0 → M.evalFrom q z ≠ 0 := by
            intro z; induction z with
            | nil => intro q hq; exact hq
            | cons d z ih =>
              intro q hq
              rw [_root_.DFA.evalFrom_cons]
              exact ih (M.step q d)
                (by fin_cases q <;> cases d <;> first | exact absurd rfl hq | decide)
          have hu0 : M.evalFrom 1 u ≠ 0 := hne0 u 1 (by decide)
          have hstep_true : M.step (M.evalFrom 1 u) true = 3 := by
            generalize M.evalFrom 1 u = q at hu0 ⊢
            fin_cases q <;> first | exact absurd rfl hu0 | rfl
          have hbad : M.eval (true :: (u ++ true :: v)) = 3 := by
            simp only [_root_.DFA.eval, _root_.DFA.evalFrom_cons, _root_.DFA.evalFrom_of_append]
            change M.evalFrom (M.step (M.evalFrom 1 u) true) v = 3
            rw [hstep_true, hdead]
          rw [hbad]
          change (3 : Fin 4) ∈ M.accept ↔
            ∃ k : ℕ, true :: (u ++ true :: v) = true :: _root_.List.replicate (2 * k) false
          simp only [M, Set.mem_singleton_iff]
          constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨k, h⟩
            have hmem2 : true ∈ _root_.List.replicate (2 * k) false := by
              have htail := (_root_.List.cons.inj h).2
              rw [← htail]; simp
            simp at hmem2
  refine ⟨L, ⟨Fin 4, inferInstance, M, hM⟩, ⟨2, by decide, fun x ↦ ?_⟩, ?_⟩
  · by_cases htrue : true ∈ x
    · left
      intro n hn hmem
      obtain ⟨k, hk⟩ := hmem
      have hc1 : (List.repeatWord x n).count true = 1 := by
        rw [hk, _root_.List.count_cons_self, _root_.List.count_replicate]
        simp
      have hc2 : 1 ≤ x.count true := _root_.List.count_pos_iff.mpr htrue
      rw [List.count_repeatWord] at hc1
      have hmul : 2 ≤ n * x.count true := Nat.mul_le_mul hn hc2
      omega
    · left
      intro n _ hmem
      obtain ⟨k, hk⟩ := hmem
      have h1 : true ∈ List.repeatWord x n := by rw [hk]; simp
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at h1
      · exact htrue ((List.mem_repeatWord_iff (Nat.pos_of_ne_zero hn0)).mp h1)
  · rintro ⟨k, _, hnc⟩
    have hstep := hnc [true] [false] []
    simp only [_root_.List.append_nil, List.repeatWord_singleton,
      _root_.List.singleton_append] at hstep
    have heven : ∀ m : ℕ, true :: _root_.List.replicate m false ∈ L ↔ Even m := fun m ↦ by
      constructor
      · rintro ⟨t, ht⟩
        have hlen := congrArg _root_.List.length ht
        simp only [_root_.List.length_cons, _root_.List.length_replicate] at hlen
        exact ⟨t, by omega⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, by rw [ht, two_mul]⟩
    rw [heven k, heven (k + 1), Nat.even_add_one] at hstep
    exact iff_not_self hstep

/-- `SUF \ NC` is nonempty over `Bool` (`false∗ ∪ true(false false)∗` is regular and suffix-closed,
yet not non-counting). -/
theorem exists_suf_not_nc :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ IsSuffixClosed L ∧ ¬ IsNonCounting L := by
  let r : _root_.RegularExpression Bool :=
    (_root_.RegularExpression.char false).star +
      _root_.RegularExpression.char true *
        (_root_.RegularExpression.char false * _root_.RegularExpression.char false).star
  let L : _root_.Language Bool := r.matches'
  have hreg : L.IsRegular := (IsUnionFree.isRegular ⟨(_root_.RegularExpression.char false).star,
    .star (.char false), rfl⟩).add
    (IsUnionFree.isRegular ⟨_root_.RegularExpression.char true *
      (_root_.RegularExpression.char false * _root_.RegularExpression.char false).star,
      .comp (.char true) (.star (.comp (.char false) (.char false))), rfl⟩)
  have hchar_false : ∀ w : _root_.List Bool,
      w ∈ ((_root_.RegularExpression.char false).star).matches' ↔ ∀ c ∈ w, c = false := by
    intro w
    simp only [_root_.RegularExpression.matches'_star, _root_.RegularExpression.matches'_char,
      _root_.Language.mem_kstar]
    constructor
    · rintro ⟨S, rfl, hS⟩ c hc
      obtain ⟨s, hsS, hcs⟩ := _root_.List.mem_flatten.mp hc
      have hs : s = [false] := hS s hsS
      subst hs; simpa using hcs
    · intro hw
      refine ⟨w.map fun _ ↦ [false], ?_, fun s hs ↦ ?_⟩
      · induction w with
        | nil => rfl
        | cons a u ih =>
          have ihu := ih fun b hb ↦ hw b (_root_.List.mem_cons_of_mem _ hb)
          rw [_root_.List.map_cons, _root_.List.flatten_cons, ← ihu,
            hw a _root_.List.mem_cons_self]
          rfl
      · obtain ⟨_, _, rfl⟩ := _root_.List.mem_map.mp hs; rfl
  have hchar_pair : ∀ w : _root_.List Bool,
      w ∈ ((_root_.RegularExpression.char false *
          _root_.RegularExpression.char false).star).matches' ↔
        (∀ c ∈ w, c = false) ∧ Even w.length := by
    intro w
    simp only [_root_.RegularExpression.matches'_star, _root_.RegularExpression.matches'_mul,
      _root_.RegularExpression.matches'_char, _root_.Language.mem_kstar]
    constructor
    · rintro ⟨S, rfl, hS⟩
      have hpair : ∀ s ∈ S, s = [false, false] := fun s hs ↦ by
        obtain ⟨u, hu, v, hv, rfl⟩ := _root_.Language.mem_mul.mp (hS s hs)
        change u = [false] at hu; change v = [false] at hv; subst hu hv; rfl
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · obtain ⟨s, hsS, hcs⟩ := _root_.List.mem_flatten.mp hc
        rw [hpair s hsS] at hcs; simpa using hcs
      · clear hS hreg hchar_false L r
        induction S with
        | nil => simp
        | cons s S ih =>
          rw [_root_.List.flatten_cons, hpair s _root_.List.mem_cons_self,
            _root_.List.length_append]
          obtain ⟨m, hm⟩ := ih fun t ht ↦ hpair t (_root_.List.mem_cons_of_mem _ ht)
          exact ⟨m + 1, by simp [hm]; omega⟩
    · rintro ⟨hall, m, hm⟩
      have hrep : w = (_root_.List.replicate m [false, false]).flatten := by
        have hw' : w = _root_.List.replicate (2 * m) false :=
          _root_.List.eq_replicate_iff.mpr ⟨by omega, hall⟩
        rw [hw']
        clear hall hm hw' w hreg hchar_false L r
        induction m with
        | zero => rfl
        | succ m ih =>
          have h2 : _root_.List.replicate 2 false = [false, false] := rfl
          rw [Nat.mul_succ, _root_.List.replicate_add, h2, ih,
            _root_.List.replicate_succ', _root_.List.flatten_append]
          rfl
      rw [hrep]
      refine ⟨_root_.List.replicate m [false, false], rfl, fun s hs ↦ ?_⟩
      rw [(_root_.List.mem_replicate.mp hs).2]
      exact _root_.Language.append_mem_mul (a := [false]) (b := [false]) rfl rfl
  have hmemL : ∀ w : _root_.List Bool, w ∈ L ↔
      (∀ c ∈ w, c = false) ∨ (∃ u, w = true :: u ∧ (∀ c ∈ u, c = false) ∧ Even u.length) := by
    intro w
    simp only [L, r, _root_.RegularExpression.matches'_add, _root_.RegularExpression.matches'_mul,
      _root_.RegularExpression.matches'_char, _root_.Language.mem_add]
    rw [hchar_false]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · intro hw
      obtain ⟨p, hp, u, hu, rfl⟩ := _root_.Language.mem_mul.mp hw
      change p = [true] at hp; subst hp
      exact ⟨u, rfl, (hchar_pair u).mp hu⟩
    · rintro ⟨u, rfl, hu⟩
      exact _root_.Language.append_mem_mul (a := [true]) rfl ((hchar_pair u).mpr hu)
  refine ⟨L, hreg, ?_, ?_⟩
  · intro x y hxy
    rw [hmemL] at hxy ⊢
    rcases hxy with hall | ⟨u, hxy_eq, hall, hev⟩
    · exact Or.inl fun c hc ↦ hall c (_root_.List.mem_append_right x hc)
    · cases x with
      | nil => exact Or.inr ⟨u, by simpa using hxy_eq, hall, hev⟩
      | cons a x' =>
        simp only [_root_.List.cons_append, _root_.List.cons.injEq] at hxy_eq
        exact Or.inl fun c hc ↦ hall c (hxy_eq.2 ▸ _root_.List.mem_append_right x' hc)
  · rintro ⟨k, hk, hnc⟩
    have hiff := IsNonCounting.iff_of_ge hnc (m := 2 * k) (by omega) 1 [true] [false] []
    simp only [_root_.List.append_nil, List.repeatWord_singleton,
      _root_.List.singleton_append] at hiff
    have hin : true :: _root_.List.replicate (2 * k) false ∈ L :=
      (hmemL _).mpr (Or.inr ⟨_, rfl, fun _ hc ↦ (_root_.List.mem_replicate.mp hc).2,
        ⟨k, by simp; omega⟩⟩)
    have hout : true :: _root_.List.replicate (2 * k + 1) false ∉ L := by
      rw [hmemL]
      rintro (hall | ⟨u, heq, _, m, hm⟩)
      · cases hall true _root_.List.mem_cons_self
      · have hlen := congrArg _root_.List.length (Option.some.inj (congrArg _root_.List.tail? heq))
        simp only [_root_.List.length_replicate] at hlen
        omega
    exact hout (hiff.mp hin)

/-- Over `Unit`, the even-length language `(aa)∗` lies simultaneously in `RL_2^P`, `REG_2^Z`, `UF`,
and `COMM` (and is regular), yet is not power-separating. -/
theorem exists_even_length_separations :
    ∃ L : _root_.Language Unit,
      HasRightLinearRuleBound 2 L ∧ HasDFAStateBound 2 L ∧ IsUnionFree L ∧ IsCommutative L ∧
        ¬ IsPowerSeparating L := by
  let L : _root_.Language Unit := { w : _root_.List Unit | 2 ∣ w.length }
  let M : _root_.DFA Unit Bool :=
    { step := fun q _ ↦ !q
      start := false
      accept := {false} }
  have hM : M.accepts = L := by
    ext w
    rw [_root_.DFA.mem_accepts]
    have hev : ∀ u : _root_.List Unit, M.eval u = decide (¬ 2 ∣ u.length) := by
      intro u
      induction u using _root_.List.reverseRecOn with
      | nil => simp [M, _root_.DFA.eval]
      | append_singleton u _ ih =>
        rw [_root_.DFA.eval_append_singleton, ih]
        simp only [M, _root_.List.length_append, _root_.List.length_singleton]
        by_cases h2 : 2 ∣ u.length
        · have hnot : ¬ 2 ∣ u.length + 1 := by omega
          simp [h2, hnot]
        · have hyes : 2 ∣ u.length + 1 := by omega
          simp [h2, hyes]
    rw [hev]
    change (decide (¬ 2 ∣ w.length) = false) ↔ 2 ∣ w.length
    simp only [decide_eq_false_iff_not, not_not]
  have hdfa : HasDFAStateBound 2 L :=
    hasDFAStateBound_iff.mpr ⟨Bool, inferInstance, M, Fintype.card_bool.le, hM⟩
  let G : RightLinearGrammar Unit :=
    ⟨Unit, inferInstance, (), {⟨(), [(), ()], some ()⟩, ⟨(), [], none⟩}⟩
  have hrlP : HasRightLinearRuleBound 2 L := by
    refine ⟨G, Finset.card_insert_le _ _, ?_⟩
    ext w
    rw [RightLinearGrammar.mem_language_iff]
    constructor
    · intro hg
      change 2 ∣ w.length
      generalize G.initial = q at hg
      induction hg with
      | term hr =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · cases congrArg RightLinearRule.rhs h1
        · have hw := congrArg RightLinearRule.prefixWord (Finset.mem_singleton.mp h2)
          dsimp only at hw
          simp [hw]
      | nonterm hr _ ih =>
        rcases Finset.mem_insert.mp hr with h1 | h2
        · have hp := congrArg RightLinearRule.prefixWord h1
          dsimp only at hp
          rw [_root_.List.length_append, hp]
          obtain ⟨k, hk⟩ := ih
          exact ⟨k + 1, by simp [hk]; omega⟩
        · cases congrArg RightLinearRule.rhs (Finset.mem_singleton.mp h2)
    · rintro ⟨k, hk⟩
      have hw : w = _root_.List.replicate (2 * k) () :=
        _root_.List.eq_replicate_iff.mpr ⟨hk, fun _ _ ↦ rfl⟩
      rw [hw]
      clear hk hw w
      induction k with
      | zero =>
        exact RightLinearGrammar.Generates.term
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 + 2 * k from by omega, _root_.List.replicate_add]
        exact RightLinearGrammar.Generates.nonterm (Finset.mem_insert_self _ _) ih
  have huf : IsUnionFree L := by
    refine ⟨(_root_.RegularExpression.char () * _root_.RegularExpression.char ()).star,
      .star (.comp (.char ()) (.char ())), ?_⟩
    ext w
    simp only [_root_.RegularExpression.matches'_star, _root_.RegularExpression.matches'_mul,
      _root_.RegularExpression.matches'_char, _root_.Language.mem_kstar]
    constructor
    · rintro ⟨S, rfl, hS⟩
      change 2 ∣ S.flatten.length
      induction S with
      | nil => simp
      | cons s S ih =>
        obtain ⟨u, hu, v, hv, rfl⟩ := _root_.Language.mem_mul.mp (hS s _root_.List.mem_cons_self)
        change u = [()] at hu; change v = [()] at hv; subst hu hv
        obtain ⟨k, hk⟩ := ih fun t ht ↦ hS t (_root_.List.mem_cons_of_mem _ ht)
        exact ⟨k + 1, by simp [hk]; omega⟩
    · rintro ⟨k, hk⟩
      have hw : w = (_root_.List.replicate k [(), ()]).flatten := by
        have hw' : w = _root_.List.replicate (2 * k) () :=
          _root_.List.eq_replicate_iff.mpr ⟨hk, fun _ _ ↦ rfl⟩
        rw [hw']
        clear hk hw' w
        induction k with
        | zero => rfl
        | succ k ih =>
          have h2 : _root_.List.replicate 2 () = [(), ()] := rfl
          rw [Nat.mul_succ, _root_.List.replicate_add, h2, ih,
            _root_.List.replicate_succ', _root_.List.flatten_append]
          rfl
      rw [hw]
      refine ⟨_root_.List.replicate k [(), ()], rfl, fun s hs ↦ ?_⟩
      rw [(_root_.List.mem_replicate.mp hs).2]
      exact _root_.Language.append_mem_mul (a := [()]) (b := [()]) rfl rfl
  have hcomm : IsCommutative L := fun x y hx hp ↦ by
    change 2 ∣ y.length
    change 2 ∣ x.length at hx
    rw [← hp.length_eq]; exact hx
  refine ⟨L, hrlP, hdfa, huf, hcomm, ?_⟩
  rintro ⟨m, _, hps⟩
  rcases hps [()] with hout | hin
  · exact hout (2 * m) (by omega) (by change 2 ∣ (List.repeatWord [()] (2 * m)).length; simp)
  · have hmem : List.repeatWord [()] (2 * m + 1) ∈ L := hin (2 * m + 1) (by omega)
    change 2 ∣ (List.repeatWord [()] (2 * m + 1)).length at hmem
    simp at hmem

/-- `REG \ PS` is nonempty over `Unit` (`(aa)∗` is regular yet not power-separating). -/
theorem exists_reg_not_ps :
    ∃ L : _root_.Language Unit, L.IsRegular ∧ ¬ IsPowerSeparating L := by
  obtain ⟨L, _, hdfa, _, _, hnps⟩ := exists_even_length_separations
  exact ⟨L, hdfa.isRegular, hnps⟩

/-- `CIRC \ COMM` is nonempty over `Bool` (`{[false, false, true, true],
[false, true, true, false], [true, true, false, false], [true, false, false, true]}` is regular
and circular yet not commutative). -/
theorem exists_circ_not_comm_bool :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ IsCircular L ∧ ¬ IsCommutative L := by
  let L : _root_.Language Bool :=
    ({[false, false, true, true], [false, true, true, false],
      [true, true, false, false], [true, false, false, true]} : Set (_root_.List Bool))
  have hfin : (L : Set (_root_.List Bool)).Finite :=
    (((Set.finite_singleton [true, false, false, true]).insert [true, true, false, false]).insert
      [false, true, true, false]).insert [false, false, true, true]
  have hmem : ∀ s : _root_.List Bool,
      s ∈ L ↔
        s = [false, false, true, true] ∨ s = [false, true, true, false] ∨
          s = [true, true, false, false] ∨ s = [true, false, false, true] := fun _ ↦ Iff.rfl
  refine ⟨L, (HasRightLinearVarBound.of_finite hfin).isRegular, ?_, ?_⟩
  · intro u v huv
    rcases u with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
    · rw [_root_.List.nil_append] at huv; rwa [_root_.List.append_nil]
    · rcases (hmem _).mp huv with h | h | h | h <;> cases h <;> (rw [hmem]; decide)
    · rcases (hmem _).mp huv with h | h | h | h <;> cases h <;> (rw [hmem]; decide)
    · rcases (hmem _).mp huv with h | h | h | h <;> cases h <;> (rw [hmem]; decide)
    · rcases (hmem _).mp huv with h | h | h | h <;> cases h <;> (rw [hmem]; decide)
    · rcases (hmem _).mp huv with h | h | h | h <;> cases h
  · intro hcomm
    have hp : ([false, false, true, true] : _root_.List Bool) ~ [false, true, false, true] := by
      decide
    have hbad : ([false, true, false, true] : _root_.List Bool) ∈ L :=
      hcomm [false, false, true, true] [false, true, false, true]
        ((hmem _).mpr (Or.inl rfl)) hp
    rcases (hmem _).mp hbad with h | h | h | h <;> cases h

/-- `CIRC \ COMM` is nonempty over `Fin 3` (`{[0, 1, 2], [1, 2, 0], [2, 0, 1]}` is regular and
circular yet not commutative). -/
theorem exists_circ_not_comm :
    ∃ L : _root_.Language (Fin 3), L.IsRegular ∧ IsCircular L ∧ ¬ IsCommutative L := by
  let L : _root_.Language (Fin 3) := ({[0, 1, 2], [1, 2, 0], [2, 0, 1]} : Set (_root_.List (Fin 3)))
  have hfin : (L : Set (_root_.List (Fin 3))).Finite :=
    ((Set.finite_singleton [2, 0, 1]).insert [1, 2, 0]).insert [0, 1, 2]
  have hmem : ∀ s : _root_.List (Fin 3),
      s ∈ L ↔ s = [0, 1, 2] ∨ s = [1, 2, 0] ∨ s = [2, 0, 1] := fun _ ↦ Iff.rfl
  refine ⟨L, (HasRightLinearVarBound.of_finite hfin).isRegular, ?_, ?_⟩
  · intro u v huv
    rcases (hmem _).mp huv with h | h | h
    · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u'⟩⟩⟩⟩
      · rw [_root_.List.nil_append] at h; rw [h, _root_.List.append_nil]
        exact (hmem [0, 1, 2]).mpr (Or.inl rfl)
      · cases h; exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · cases h; exact (hmem _).mpr (Or.inr (Or.inr rfl))
      · cases h; exact (hmem _).mpr (Or.inl rfl)
      · have hlen := congrArg _root_.List.length h
        simp only [_root_.List.length_append, _root_.List.length_cons,
          _root_.List.length_nil] at hlen; omega
    · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u'⟩⟩⟩⟩
      · rw [_root_.List.nil_append] at h; rw [h, _root_.List.append_nil]
        exact (hmem [1, 2, 0]).mpr (Or.inr (Or.inl rfl))
      · cases h; exact (hmem _).mpr (Or.inr (Or.inr rfl))
      · cases h; exact (hmem _).mpr (Or.inl rfl)
      · cases h; exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · have hlen := congrArg _root_.List.length h
        simp only [_root_.List.length_append, _root_.List.length_cons,
          _root_.List.length_nil] at hlen; omega
    · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u'⟩⟩⟩⟩
      · rw [_root_.List.nil_append] at h; rw [h, _root_.List.append_nil]
        exact (hmem [2, 0, 1]).mpr (Or.inr (Or.inr rfl))
      · cases h; exact (hmem _).mpr (Or.inl rfl)
      · cases h; exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · cases h; exact (hmem _).mpr (Or.inr (Or.inr rfl))
      · have hlen := congrArg _root_.List.length h
        simp only [_root_.List.length_append, _root_.List.length_cons,
          _root_.List.length_nil] at hlen; omega
  · intro hcomm
    have hp : ([0, 1, 2] : _root_.List (Fin 3)) ~ [0, 2, 1] := by decide
    have hbad : ([0, 2, 1] : _root_.List (Fin 3)) ∈ L :=
      hcomm [0, 1, 2] [0, 2, 1] ((hmem _).mpr (Or.inl rfl)) hp
    rcases (hmem _).mp hbad with h | h | h <;> cases h

/-- `SUF \ CIRC` is nonempty over `Bool` (`{[], [true], [false, true]}` is regular and
suffix-closed yet not circular). -/
theorem exists_suf_not_circ :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ IsSuffixClosed L ∧ ¬ IsCircular L := by
  let L : _root_.Language Bool := ({[], [true], [false, true]} : Set (_root_.List Bool))
  have hfin : (L : Set (_root_.List Bool)).Finite :=
    ((Set.finite_singleton [false, true]).insert [true]).insert []
  have hmem : ∀ s : _root_.List Bool,
      s ∈ L ↔ s = [] ∨ s = [true] ∨ s = [false, true] := fun _ ↦ Iff.rfl
  refine ⟨L, (HasRightLinearVarBound.of_finite hfin).isRegular, ?_, ?_⟩
  · intro x y hxy
    rcases (hmem _).mp hxy with h | h | h
    · obtain ⟨_, rfl⟩ := _root_.List.append_eq_nil_iff.mp h
      exact (hmem _).mpr (Or.inl rfl)
    · rcases x with _ | ⟨a, _ | ⟨b, _⟩⟩
      · rw [_root_.List.nil_append] at h; exact (hmem _).mpr (Or.inr (Or.inl h))
      · cases h; exact (hmem _).mpr (Or.inl rfl)
      · cases h
    · rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
      · rw [_root_.List.nil_append] at h; exact (hmem _).mpr (Or.inr (Or.inr h))
      · cases h; exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · cases h; exact (hmem _).mpr (Or.inl rfl)
      · cases h
  · intro hcirc
    have hbad : [true] ++ [false] ∈ L :=
      hcirc [false] [true] ((hmem _).mpr (Or.inr (Or.inr rfl)))
    rcases (hmem _).mp hbad with h | h | h <;> cases h

end Language

end PaperLib
