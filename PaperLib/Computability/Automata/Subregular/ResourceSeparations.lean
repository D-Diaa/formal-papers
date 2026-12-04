/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Subregular.Inclusions

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Descriptional and Structural-vs-Resource Separations in the Subregular Hierarchy

This module establishes strict separations between structural subregular language predicates and the
parametric descriptional complexity hierarchies `RL_n^V` (`HasRightLinearVarBound`), `RL_n^P`
(`HasRightLinearRuleBound`), and `REG_n^Z` (`HasDFAStateBound`) via nonterminal cut-point
pumping, initial-letter bounds, and minimal-word uniqueness, proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.Language.exists_fin_not_rlP`: `{[c] | c : Fin (n + 1)}` lies in `RL_{n+1}^P` (and is
  finite) yet not in `RL_n^P`.
* `PaperLib.Language.exists_rlP_one_not_regZ`: `{List.replicate n ()}` over `Unit` lies in `RL_1^P`
  yet not in `REG_n^Z` (`n ≥ 1`).
* `PaperLib.Language.exists_comb_not_nil_suf_circ`,
  `PaperLib.Language.exists_comb_not_uf`,
  `PaperLib.Language.exists_comb_not_rlP`: combinational separations against `NIL`, `SUF`, `CIRC`,
  `UF`, and `RL_n^P`.
* `PaperLib.Language.exists_def_not_rlV_one`: `1 + ⊤ * {[true]}` over `Bool` is definite yet not in
  `RL_1^V`.
* `PaperLib.Language.exists_ord_comm_suf_not_rlV`: `{w : List Bool | w.count true ≤ n}` is ordered,
  commutative, and suffix-closed yet not in `RL_n^V` (`n ≥ 1`).
* `PaperLib.Language.exists_uf_ord_comm_not_rlV`: `{w : List Bool | w.count true = n}` is
  union-free, ordered, and commutative yet not in `RL_n^V` (`n ≥ 1`).
* `PaperLib.Language.exists_regZ_succ_not_rlV`: `{w : List Bool | (n + 1) ∣ w.count true}` lies in
  `REG_{n+1}^Z` yet not in `RL_n^V` (`n ≥ 1`).
* `PaperLib.Language.exists_rlP_odd_not_rlV`: `true (false∗ true)^n` over `Bool` lies in
  `RL_{2n+1}^P` yet not in `RL_n^V` (`n ≥ 1`).

## References

* J. Gruska, *Descriptional complexity of context-free languages*, Proc. Symp. Math. Found. Comput.
  Sci. (MFCS 1973), High Tatras, 71–83.
* M. Holzer and B. Truthe, *Subregular language families*, Developments in Language Theory (2015),
  LNCS 9168, Springer, doi:10.1007/978-3-319-21500-6.

## Tags

subregular languages, right-linear grammars, nonterminal complexity, state complexity
-/

public section

open scoped Computability _root_.List

namespace PaperLib

namespace Language

/-- For every `n : ℕ`, the `(n + 1)`-singleton alphabet language `{[c] | c : Fin (n + 1)}` is
finite and lies in `RL_{n+1}^P`, yet does not lie in `RL_n^P`. -/
theorem exists_fin_not_rlP (n : ℕ) :
    ∃ L : _root_.Language (Fin (n + 1)),
      (L : Set (_root_.List (Fin (n + 1)))).Finite ∧
      HasRightLinearRuleBound (n + 1) L ∧ ¬ HasRightLinearRuleBound n L := by
  let S : Finset (_root_.List (Fin (n + 1))) :=
    Finset.univ.map ⟨fun c ↦ [c], fun a b h ↦ by simpa using h⟩
  let L : _root_.Language (Fin (n + 1)) := (S : Set (_root_.List (Fin (n + 1))))
  have hfin : (L : Set (_root_.List (Fin (n + 1)))).Finite := S.finite_toSet
  have hcard : hfin.toFinset.card ≤ n + 1 := by
    have heq : hfin.toFinset = S := S.finite_toSet_toFinset
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨L, hfin, HasRightLinearRuleBound.of_finite_card_le hfin hcard, fun h ↦ ?_⟩
  have hle := h.card_first_letters_le Finset.univ fun c _ ↦
    ⟨[], Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩)⟩
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- For every `n : ℕ`, `{List.replicate n ()}` over `Unit` lies in `RL_1^P` yet not in `REG_n^Z`. -/
theorem exists_rlP_one_not_regZ (n : ℕ) :
    ∃ L : _root_.Language Unit,
      HasRightLinearRuleBound 1 L ∧ ¬ HasDFAStateBound n L := by
  refine ⟨{_root_.List.replicate n ()}, HasRightLinearRuleBound.of_singleton _, fun h ↦ ?_⟩
  obtain ⟨u, hu, hlt⟩ := h.exists_length_lt (w := _root_.List.replicate n ()) rfl
  change u = _root_.List.replicate n () at hu
  rw [hu, _root_.List.length_replicate] at hlt
  exact Nat.lt_irrefl n hlt

/-- Over `Bool`, `⊤ * {[true]}` is combinational yet neither nilpotent, suffix-closed, nor circular.
-/
theorem exists_comb_not_nil_suf_circ :
    ∃ L : _root_.Language Bool,
      IsCombinational L ∧ ¬ IsNilpotent L ∧ ¬ IsSuffixClosed L ∧ ¬ IsCircular L := by
  let L : _root_.Language Bool :=
    ⊤ * (show _root_.Language Bool from { w | ∃ a ∈ ({true} : Set Bool), w = [a] })
  have hmem : ∀ w : _root_.List Bool, w ∈ L ↔ ∃ u : _root_.List Bool, w = u ++ [true] := by
    intro w
    rw [mem_univ_mul_singletons_iff]
    simp
  refine ⟨L, ⟨{true}, rfl⟩, ?_, ?_, ?_⟩
  · rintro (hfin | hfin_c)
    · have hinj : Function.Injective (fun k : ℕ ↦ _root_.List.replicate k false ++ [true]) := by
        intro a b h
        have hlen := congrArg _root_.List.length h
        simp only [_root_.List.length_append, _root_.List.length_replicate,
          _root_.List.length_singleton] at hlen
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨k, rfl⟩
      exact (hmem _).mpr ⟨_root_.List.replicate k false, rfl⟩
    · have hinj : Function.Injective (fun k : ℕ ↦ _root_.List.replicate k false) := by
        intro a b h
        have hlen := congrArg _root_.List.length h
        simpa using hlen
      refine Set.infinite_range_of_injective hinj (hfin_c.subset ?_)
      rintro _ ⟨k, rfl⟩ hbad
      obtain ⟨u, hu⟩ := (hmem _).mp hbad
      dsimp only at hu
      have hmem_t : true ∈ _root_.List.replicate k false := by rw [hu]; simp
      simp at hmem_t
  · intro hsuf
    have hin : [true] ++ [] ∈ L := (hmem [true]).mpr ⟨[], rfl⟩
    have hnil : ([] : _root_.List Bool) ∈ L := hsuf [true] [] hin
    exact (IsCombinational.nil_notMem ⟨{true}, rfl⟩) hnil
  · intro hcirc
    have hin : [false] ++ [true] ∈ L := (hmem [false, true]).mpr ⟨[false], rfl⟩
    have hbad : [true] ++ [false] ∈ L := hcirc [false] [true] hin
    obtain ⟨u, hu⟩ := (hmem [true, false]).mp hbad
    have hlast := congrArg _root_.List.getLast? hu
    simp at hlast

/-- Over `Bool`, `⊤ * {[false], [true]}` is combinational yet not union-free. -/
theorem exists_comb_not_uf :
    ∃ L : _root_.Language Bool, IsCombinational L ∧ ¬ IsUnionFree L := by
  let L : _root_.Language Bool :=
    ⊤ * (show _root_.Language Bool from { w | ∃ a ∈ (Set.univ : Set Bool), w = [a] })
  have hcomb : IsCombinational L := ⟨Set.univ, rfl⟩
  have hmem : ∀ b : Bool, [b] ∈ L := fun b ↦
    (mem_univ_mul_singletons_iff Set.univ [b]).mpr ⟨[], b, trivial, rfl⟩
  have hmin : ∀ w ∈ L, 1 ≤ w.length := fun w hw ↦ by
    by_contra hlt
    have hw0 : w = [] := _root_.List.eq_nil_of_length_eq_zero (by omega)
    exact hcomb.nil_notMem (hw0 ▸ hw)
  refine ⟨L, hcomb, fun huf ↦ ?_⟩
  have heq := huf.eq_of_min_length (hmem false) (hmem true) hmin hmin
  cases heq

/-- For every `n : ℕ`, `⊤ * {[c] | c : Fin (n + 1)}` is combinational yet not in `RL_n^P`. -/
theorem exists_comb_not_rlP (n : ℕ) :
    ∃ L : _root_.Language (Fin (n + 1)),
      IsCombinational L ∧ ¬ HasRightLinearRuleBound n L := by
  let L : _root_.Language (Fin (n + 1)) :=
    ⊤ * (show _root_.Language (Fin (n + 1)) from
      { w | ∃ a ∈ (Set.univ : Set (Fin (n + 1))), w = [a] })
  refine ⟨L, ⟨Set.univ, rfl⟩, fun h ↦ ?_⟩
  have hle := h.card_first_letters_le Finset.univ fun c _ ↦
    ⟨[], (mem_univ_mul_singletons_iff Set.univ [c]).mpr ⟨[], c, trivial, rfl⟩⟩
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Over `Bool`, `1 + ⊤ * {[true]}` is definite yet not in `RL_1^V`. -/
theorem exists_def_not_rlV_one :
    ∃ L : _root_.Language Bool, IsDefinite L ∧ ¬ HasRightLinearVarBound 1 L := by
  let B : _root_.Language Bool := ({[true]} : Set (_root_.List Bool))
  let L : _root_.Language Bool := 1 + ⊤ * B
  have hdef : IsDefinite L := ⟨1, B, Set.finite_singleton [], Set.finite_singleton [true], rfl⟩
  refine ⟨L, hdef, ?_⟩
  rintro ⟨G, hcard, hlang⟩
  have hsub : Subsingleton G.NT := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hnil_L : ([] : _root_.List Bool) ∈ G.language := by
    rw [hlang]; exact Or.inl rfl
  have hnil_gen : ∀ A : G.NT, G.Generates A [] := fun A ↦
    Subsingleton.elim G.initial A ▸ hnil_L
  let M := G.maxRuleLen
  let w : _root_.List Bool := _root_.List.replicate (M + 1) false ++ [true]
  have hw_L : w ∈ G.language := by
    rw [hlang]
    exact Or.inr (_root_.Language.append_mem_mul (Set.mem_univ _) rfl)
  obtain ⟨B_nt, u, v, hw_eq, hu_lo, hu_hi, hreach, _⟩ :=
    G.exists_cut_in_interval hw_L (a := 1) (b := M + 1) (by omega)
      (by simp [w, _root_.List.length_replicate])
  have hu_gen : G.Generates G.initial u := by
    simpa using hreach.trans_generates (hnil_gen B_nt)
  have hu_L : u ∈ L := hlang ▸ hu_gen
  have hu_false : ∀ c ∈ u, c = false := by
    have htake : u = w.take u.length := by
      have := congrArg (_root_.List.take u.length) hw_eq
      simpa [_root_.List.take_left] using this.symm
    have hw_take : w.take u.length =
        (_root_.List.replicate (M + 1) false).take u.length := by
      simp only [w]
      exact _root_.List.take_append_of_le_length (by simp [_root_.List.length_replicate]; omega)
    rw [htake, hw_take, _root_.List.take_replicate]
    intro c hc
    exact (_root_.List.mem_replicate.mp hc).2
  rcases hu_L with hu1 | huB
  · change u = [] at hu1; subst hu1; simp at hu_lo
  · obtain ⟨p, _, q, hq, rfl⟩ := _root_.Language.mem_mul.mp huB
    change q = [true] at hq; subst hq
    have hbad := hu_false true (by simp)
    cases hbad

section PumpingBlocks

private lemma count_true_replicate_false (k : ℕ) :
    (_root_.List.replicate k false).count true = 0 := by
  simp [_root_.List.count_replicate]

private def pumpBlk (M : ℕ) : _root_.List Bool :=
  _root_.List.replicate (M + 1) false ++ [true]

private lemma length_pumpBlk (M : ℕ) : (pumpBlk M).length = M + 2 := by
  simp [pumpBlk]

private lemma count_true_pumpBlk (M : ℕ) : (pumpBlk M).count true = 1 := by
  simp [pumpBlk, count_true_replicate_false]

private lemma count_true_take_pumpBlk {M d : ℕ} (hd : d ≤ M) :
    ((pumpBlk M).take d).count true = 0 := by
  simp only [pumpBlk]
  rw [_root_.List.take_append_of_le_length (by simp; omega), _root_.List.take_replicate,
    count_true_replicate_false]

private lemma count_true_pumpWord_split {M k i : ℕ} (hi : i ≤ k)
    {u v : _root_.List Bool}
    (huv : List.repeatWord (pumpBlk M) k ++ _root_.List.replicate (M + 1) false = u ++ v)
    (hlo : i * (M + 2) ≤ u.length) (hhi : u.length ≤ i * (M + 2) + M) :
    u.count true = i ∧ v.count true = k - i := by
  let d := u.length - i * (M + 2)
  have hd : d ≤ M := by omega
  have hulen : u.length = i * (M + 2) + d := by omega
  have htot : (List.repeatWord (pumpBlk M) k ++ _root_.List.replicate (M + 1) false).count true =
      k := by
    simp [List.count_repeatWord, count_true_pumpBlk, count_true_replicate_false]
  have hutake : u =
      (List.repeatWord (pumpBlk M) k ++ _root_.List.replicate (M + 1) false).take u.length := by
    have h1 := congrArg (_root_.List.take u.length) huv
    simpa [_root_.List.take_left] using h1.symm
  have hucnt : u.count true = i := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [hutake, hulen, List.repeatWord_add, _root_.List.append_assoc]
    have hlen_i : (List.repeatWord (pumpBlk M) i).length = i * (M + 2) := by
      simp [List.length_repeatWord, length_pumpBlk]
    rw [_root_.List.take_append, hlen_i, _root_.List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left]
    cases r with
    | zero =>
      simp only [List.repeatWord_zero, _root_.List.nil_append, _root_.List.take_replicate,
        _root_.List.count_append, List.count_repeatWord, count_true_pumpBlk,
        count_true_replicate_false]
      omega
    | succ r' =>
      rw [List.repeatWord_succ, _root_.List.append_assoc,
        _root_.List.take_append_of_le_length (by rw [length_pumpBlk]; omega)]
      simp [List.count_repeatWord, count_true_pumpBlk, count_true_take_pumpBlk hd]
  have hsum : u.count true + v.count true = k := by
    rw [← _root_.List.count_append, ← huv, htot]
  exact ⟨hucnt, by omega⟩

private def countTrueDFA (n : ℕ) (acc : Finset (Fin (n + 2))) : _root_.DFA Bool (Fin (n + 2)) where
  step q c := if c then ⟨min (q.val + 1) (n + 1), by omega⟩ else q
  start := 0
  accept := (acc : Set (Fin (n + 2)))

private lemma eval_countTrueDFA (n : ℕ) (acc : Finset (Fin (n + 2))) (w : _root_.List Bool) :
    (countTrueDFA n acc).eval w = ⟨min (w.count true) (n + 1), by omega⟩ := by
  induction w using _root_.List.reverseRecOn with
  | nil => apply Fin.ext; simp [countTrueDFA, _root_.DFA.eval]
  | append_singleton w c ih =>
    rw [_root_.DFA.eval_append_singleton, ih]
    apply Fin.ext
    cases c
    · simp [countTrueDFA, _root_.List.count_append]
    · simp [countTrueDFA, _root_.List.count_append]

private lemma monotone_countTrueDFA (n : ℕ) (acc : Finset (Fin (n + 2))) :
    ∀ c : Bool, Monotone (fun q ↦ (countTrueDFA n acc).step q c) := by
  intro c q₁ q₂ hq
  cases c
  · exact hq
  · simp only [countTrueDFA, ↓reduceIte, Fin.le_iff_val_le_val] at hq ⊢
    omega

private lemma exists_pumped_counts_of_card_nt_le {n K : ℕ} (hnK : n ≤ K)
    (G : RightLinearGrammar Bool) (hcard : Fintype.card G.NT ≤ n)
    (hw : G.Generates G.initial
      (List.repeatWord (pumpBlk G.maxRuleLen) K ++
        _root_.List.replicate (G.maxRuleLen + 1) false)) :
    ∃ (j i : Fin (n + 1)) (w_gt w_lt : _root_.List Bool),
      j.val < i.val ∧
      G.Generates G.initial w_gt ∧ w_gt.count true = i.val + (K - j.val) ∧
      G.Generates G.initial w_lt ∧ w_lt.count true = j.val + (K - i.val) := by
  let M := G.maxRuleLen
  let w := List.repeatWord (pumpBlk M) K ++ _root_.List.replicate (M + 1) false
  have hcut : ∀ k : Fin (n + 1), ∃ (B : G.NT) (u v : _root_.List Bool),
      w = u ++ v ∧ k.val * (M + 2) ≤ u.length ∧ u.length ≤ k.val * (M + 2) + M ∧
      G.Reaches G.initial u B ∧ G.Generates B v := fun k ↦ by
    refine G.exists_cut_in_interval hw (a := k.val * (M + 2)) (b := k.val * (M + 2) + M)
      (by dsimp only [M]; omega) ?_
    dsimp only [w, M]
    simp only [_root_.List.length_append, List.length_repeatWord, length_pumpBlk,
      _root_.List.length_replicate]
    have hk_le : k.val ≤ K := (Nat.le_of_lt_succ k.isLt).trans hnK
    have hmul : k.val * (G.maxRuleLen + 2) ≤ K * (G.maxRuleLen + 2) :=
      Nat.mul_le_mul_right _ hk_le
    omega
  choose B u v hw_eq hlo hhi hreach hgen using hcut
  obtain ⟨j, i, hne, hBij⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by simp; omega)
  wlog hlt : j.val < i.val generalizing i j
  · exact this i j hne.symm hBij.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm)
  have hiK : i.val ≤ K := (Nat.le_of_lt_succ i.isLt).trans hnK
  have hjK : j.val ≤ K := (Nat.le_of_lt_succ j.isLt).trans hnK
  have hi_sp := count_true_pumpWord_split hiK (hw_eq i) (hlo i) (hhi i)
  have hj_sp := count_true_pumpWord_split hjK (hw_eq j) (hlo j) (hhi j)
  refine ⟨j, i, u i ++ v j, u j ++ v i, hlt,
    (hreach i).trans_generates (hBij ▸ hgen j), ?_,
    (hreach j).trans_generates (hBij.symm ▸ hgen i), ?_⟩
  · rw [_root_.List.count_append, hi_sp.1, hj_sp.2]
  · rw [_root_.List.count_append, hj_sp.1, hi_sp.2]

/-- For every `n ≥ 1`, `{w : List Bool | w.count true ≤ n}` is ordered, commutative, and
suffix-closed, yet does not lie in `RL_n^V`. -/
theorem exists_ord_comm_suf_not_rlV {n : ℕ} (_hn : 1 ≤ n) :
    ∃ L : _root_.Language Bool,
      IsOrdered L ∧ IsCommutative L ∧ IsSuffixClosed L ∧ ¬ HasRightLinearVarBound n L := by
  let L : _root_.Language Bool := { w : _root_.List Bool | w.count true ≤ n }
  let acc : Finset (Fin (n + 2)) := Finset.univ.filter fun q ↦ q.val ≤ n
  have hord : IsOrdered L := by
    refine isOrdered_iff.mpr ⟨Fin (n + 2), inferInstance, inferInstance, countTrueDFA n acc, ?_,
      monotone_countTrueDFA n acc⟩
    ext w
    rw [_root_.DFA.mem_accepts, eval_countTrueDFA]
    change (⟨min (w.count true) (n + 1), _⟩ : Fin (n + 2)) ∈ (acc : Set (Fin (n + 2))) ↔
      w.count true ≤ n
    simp only [acc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcomm : IsCommutative L := fun x y hx hp ↦ by
    change y.count true ≤ n
    rw [← hp.count_eq]
    exact hx
  have hsuf : IsSuffixClosed L := fun x y hxy ↦ by
    change (x ++ y).count true ≤ n at hxy
    rw [_root_.List.count_append] at hxy
    change y.count true ≤ n; omega
  refine ⟨L, hord, hcomm, hsuf, ?_⟩
  rintro ⟨G, hcard, hlang⟩
  have hw_gen : G.Generates G.initial
      (List.repeatWord (pumpBlk G.maxRuleLen) n ++
        _root_.List.replicate (G.maxRuleLen + 1) false) := by
    rw [← G.mem_language_iff, hlang]
    change _ ≤ n
    simp [List.count_repeatWord, count_true_pumpBlk, count_true_replicate_false]
  obtain ⟨j, i, w_gt, _, hlt, hgen_gt, hcnt_gt, _, _⟩ :=
    exists_pumped_counts_of_card_nt_le le_rfl G hcard hw_gen
  have hpumpL : w_gt ∈ L := hlang ▸ (G.mem_language_iff w_gt).mpr hgen_gt
  have hpump : w_gt.count true ≤ n := hpumpL
  have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  omega

private def exactCountRegex : ℕ → _root_.RegularExpression Bool
  | 0 => (_root_.RegularExpression.char false).star
  | k + 1 =>
    exactCountRegex k * _root_.RegularExpression.char true *
      (_root_.RegularExpression.char false).star

private lemma isUnionFree_exactCountRegex (k : ℕ) :
    RegularExpression.IsUnionFree (exactCountRegex k) := by
  induction k with
  | zero => exact .star (.char false)
  | succ k ih => exact .comp (.comp ih (.char true)) (.star (.char false))

private lemma mem_false_star_iff (w : _root_.List Bool) :
    w ∈ ((_root_.RegularExpression.char false).star).matches' ↔ w.count true = 0 := by
  simp only [_root_.RegularExpression.matches'_star, _root_.RegularExpression.matches'_char,
    _root_.Language.mem_kstar, _root_.List.count_eq_zero]
  constructor
  · rintro ⟨S, rfl, hS⟩ hmem
    obtain ⟨s, hsS, hts⟩ := _root_.List.mem_flatten.mp hmem
    have hs : s = [false] := hS s hsS
    subst hs; simp at hts
  · intro hnot
    have hall : ∀ c ∈ w, c = false := fun c hc ↦
      Bool.eq_false_iff.mpr fun hct ↦ hnot (hct ▸ hc)
    refine ⟨w.map fun _ ↦ [false], ?_, fun s hs ↦ ?_⟩
    · induction w with
      | nil => rfl
      | cons a u ih =>
        have ihu := ih (fun htu ↦ hnot (_root_.List.mem_cons.mpr (Or.inr htu)))
          (fun b hb ↦ hall b (_root_.List.mem_cons.mpr (Or.inr hb)))
        rw [_root_.List.map_cons, _root_.List.flatten_cons, ← ihu,
          hall a _root_.List.mem_cons_self]
        rfl
    · obtain ⟨_, _, rfl⟩ := _root_.List.mem_map.mp hs; rfl

private lemma matches'_exactCountRegex (k : ℕ) :
    (exactCountRegex k).matches' = { w : _root_.List Bool | w.count true = k } := by
  induction k with
  | zero => ext w; exact mem_false_star_iff w
  | succ k ih =>
    ext w
    simp only [exactCountRegex, _root_.RegularExpression.matches'_mul,
      _root_.RegularExpression.matches'_char]
    constructor
    · intro hw
      obtain ⟨u, hu, r, hr, rfl⟩ := _root_.Language.mem_mul.mp hw
      obtain ⟨p, hp, q, hq, rfl⟩ := _root_.Language.mem_mul.mp hu
      rw [ih] at hp
      change p.count true = k at hp
      change q = [true] at hq; subst hq
      have hr0 := (mem_false_star_iff r).mp hr
      change (p ++ [true] ++ r).count true = k + 1
      simp [_root_.List.count_append, hp, hr0]
    · intro hcnt
      change w.count true = k + 1 at hcnt
      have hsplit : ∀ x : _root_.List Bool, x.count true = k + 1 →
          ∃ p r : _root_.List Bool, x = p ++ [true] ++ r ∧ p.count true = k ∧ r.count true = 0 := by
        intro x hx
        induction x using _root_.List.reverseRecOn with
        | nil => simp at hx
        | append_singleton x c ihx =>
          cases c
          · simp only [_root_.List.count_append, _root_.List.count_singleton] at hx
            obtain ⟨p, r, rfl, hp, hr⟩ := ihx (by simpa using hx)
            refine ⟨p, r ++ [false], by simp [_root_.List.append_assoc], hp, ?_⟩
            simp [_root_.List.count_append, hr]
          · simp only [_root_.List.count_append, _root_.List.count_cons_self,
              _root_.List.count_nil] at hx
            exact ⟨x, [], by simp, by omega, rfl⟩
      obtain ⟨p, r, rfl, hp, hr⟩ := hsplit w hcnt
      refine _root_.Language.append_mem_mul ?_ ((mem_false_star_iff r).mpr hr)
      exact _root_.Language.append_mem_mul (b := [true]) (by rw [ih]; exact hp) rfl

/-- For every `n ≥ 1`, `{w : List Bool | w.count true = n}` is union-free, ordered, and
commutative, yet does not lie in `RL_n^V`. -/
theorem exists_uf_ord_comm_not_rlV {n : ℕ} (_hn : 1 ≤ n) :
    ∃ L : _root_.Language Bool,
      IsUnionFree L ∧ IsOrdered L ∧ IsCommutative L ∧ ¬ HasRightLinearVarBound n L := by
  let L : _root_.Language Bool := { w : _root_.List Bool | w.count true = n }
  have huf : IsUnionFree L :=
    ⟨exactCountRegex n, isUnionFree_exactCountRegex n, matches'_exactCountRegex n⟩
  let acc : Finset (Fin (n + 2)) := {⟨n, by omega⟩}
  have hord : IsOrdered L := by
    refine isOrdered_iff.mpr ⟨Fin (n + 2), inferInstance, inferInstance, countTrueDFA n acc, ?_,
      monotone_countTrueDFA n acc⟩
    ext w
    rw [_root_.DFA.mem_accepts, eval_countTrueDFA]
    change (⟨min (w.count true) (n + 1), _⟩ : Fin (n + 2)) ∈ (acc : Set (Fin (n + 2))) ↔
      w.count true = n
    simp only [acc, Finset.coe_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  have hcomm : IsCommutative L := fun x y hx hp ↦ by
    change y.count true = n
    rw [← hp.count_eq]
    exact hx
  refine ⟨L, huf, hord, hcomm, ?_⟩
  rintro ⟨G, hcard, hlang⟩
  have hw_gen : G.Generates G.initial
      (List.repeatWord (pumpBlk G.maxRuleLen) n ++
        _root_.List.replicate (G.maxRuleLen + 1) false) := by
    rw [← G.mem_language_iff, hlang]
    change _ = n
    simp [List.count_repeatWord, count_true_pumpBlk, count_true_replicate_false]
  obtain ⟨j, i, w_gt, _, hlt, hgen_gt, hcnt_gt, _, _⟩ :=
    exists_pumped_counts_of_card_nt_le le_rfl G hcard hw_gen
  have hpumpL : w_gt ∈ L := hlang ▸ (G.mem_language_iff w_gt).mpr hgen_gt
  have hpump : w_gt.count true = n := hpumpL
  have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  omega

/-- For every `n ≥ 1`, `{w : List Bool | (n + 1) ∣ w.count true}` lies in `REG_{n+1}^Z` yet does
not lie in `RL_n^V`. -/
theorem exists_regZ_succ_not_rlV {n : ℕ} (_hn : 1 ≤ n) :
    ∃ L : _root_.Language Bool, HasDFAStateBound (n + 1) L ∧ ¬ HasRightLinearVarBound n L := by
  let L : _root_.Language Bool := { w : _root_.List Bool | (n + 1) ∣ w.count true }
  let M_dfa : _root_.DFA Bool (Fin (n + 1)) :=
    { step := fun q c ↦ if c then ⟨(q.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ else q
      start := 0
      accept := {0} }
  have hev : ∀ w : _root_.List Bool, (M_dfa.eval w).val = w.count true % (n + 1) := by
    intro w
    induction w using _root_.List.reverseRecOn with
    | nil => simp [M_dfa, _root_.DFA.eval]
    | append_singleton w c ih =>
      rw [_root_.DFA.eval_append_singleton]
      cases c
      · simpa [M_dfa, _root_.List.count_append] using ih
      · simp only [M_dfa, ↓reduceIte, _root_.List.count_append, _root_.List.count_singleton,
          beq_self_eq_true]
        rw [ih, Nat.mod_add_mod]
  have hdfa : HasDFAStateBound (n + 1) L := by
    refine hasDFAStateBound_iff.mpr ⟨Fin (n + 1), inferInstance, M_dfa, by simp, ?_⟩
    ext w
    rw [_root_.DFA.mem_accepts]
    change M_dfa.eval w = 0 ↔ (n + 1) ∣ w.count true
    rw [Fin.ext_iff, hev, Fin.val_zero, ← Nat.dvd_iff_mod_eq_zero]
  refine ⟨L, hdfa, ?_⟩
  rintro ⟨G, hcard, hlang⟩
  have hw_gen : G.Generates G.initial
      (List.repeatWord (pumpBlk G.maxRuleLen) (n + 1) ++
        _root_.List.replicate (G.maxRuleLen + 1) false) := by
    rw [← G.mem_language_iff, hlang]
    change (n + 1) ∣ _
    simp only [_root_.List.count_append, List.count_repeatWord, count_true_pumpBlk,
      count_true_replicate_false, mul_one, add_zero]
    exact dvd_rfl
  obtain ⟨j, i, _, w_lt, hlt, _, _, hgen_lt, hcnt_lt⟩ :=
    exists_pumped_counts_of_card_nt_le (Nat.le_succ n) G hcard hw_gen
  have hpumpL : w_lt ∈ L := hlang ▸ (G.mem_language_iff w_lt).mpr hgen_lt
  have hpump : (n + 1) ∣ w_lt.count true := hpumpL
  rw [hcnt_lt] at hpump
  have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hpos : 0 < j.val + (n + 1 - i.val) := by omega
  have hle_dvd := Nat.le_of_dvd hpos hpump
  omega

/-- For every `n ≥ 1`, there exists a language over `Bool` in `RL_{2n+1}^P` that does not lie in
`RL_n^V` (establishing sharpness of `RL_{2n}^P ⊆ RL_n^V`). -/
theorem exists_rlP_odd_not_rlV {n : ℕ} (_hn : 1 ≤ n) :
    ∃ L : _root_.Language Bool,
      HasRightLinearRuleBound (2 * n + 1) L ∧ ¬ HasRightLinearVarBound n L := by
  classical
  let rInit : RightLinearRule Bool (Fin (n + 1)) := ⟨0, [true], some ⟨1, by omega⟩⟩
  let rLoops : Finset (RightLinearRule Bool (Fin (n + 1))) :=
    (Finset.univ : Finset (Fin n)).image fun k ↦ ⟨k.succ, [false], some k.succ⟩
  let rSteps : Finset (RightLinearRule Bool (Fin (n + 1))) :=
    (Finset.univ : Finset (Fin n)).image fun k ↦
      if h : k.val + 1 < n then
        ⟨k.succ, [true], some ⟨k.val + 2, by omega⟩⟩
      else
        ⟨k.succ, [true], none⟩
  let G₀ : RightLinearGrammar Bool :=
    ⟨Fin (n + 1), inferInstance, 0, insert rInit (rLoops ∪ rSteps)⟩
  have hG₀_card : G₀.rules.card ≤ 2 * n + 1 := by
    calc G₀.rules.card
        ≤ (rLoops ∪ rSteps).card + 1 := Finset.card_insert_le _ _
      _ ≤ rLoops.card + rSteps.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card + 1 :=
          Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = 2 * n + 1 := by simp; omega
  have hG₀_cnt : ∀ (q : G₀.NT) (w : _root_.List Bool),
      G₀.Generates q w → w.count true = n + 1 - (q : Fin (n + 1)).val := by
    intro q w hg
    induction hg with
    | @term q w hr =>
      rcases Finset.mem_insert.mp hr with h1 | h2
      · cases congrArg RightLinearRule.rhs h1
      · rcases Finset.mem_union.mp h2 with hl | hs
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hl
          cases congrArg RightLinearRule.rhs hk
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs
          by_cases hlt : k.val + 1 < n
          · simp only [hlt, ↓reduceDIte] at hk
            cases congrArg RightLinearRule.rhs hk
          · simp only [hlt, ↓reduceDIte] at hk
            have hq : (q : Fin (n + 1)).val = k.val + 1 := by
              have h1 := congrArg RightLinearRule.lhs hk
              exact (congrArg Fin.val h1).symm
            have hw : w = [true] := (congrArg RightLinearRule.prefixWord hk).symm
            rw [hw, hq]
            simp only [_root_.List.count_singleton, beq_self_eq_true, ↓reduceIte]
            have hk_lt := k.isLt
            omega
    | @nonterm q q' p u hr _ ih =>
      rcases Finset.mem_insert.mp hr with h1 | h2
      · dsimp only [rInit] at h1
        have hq : (q : Fin (n + 1)).val = 0 := congrArg (Fin.val ∘ RightLinearRule.lhs) h1
        have hp : p = [true] := congrArg RightLinearRule.prefixWord h1
        have hq' : (q' : Fin (n + 1)).val = 1 :=
          congrArg Fin.val (Option.some.inj (congrArg RightLinearRule.rhs h1))
        rw [hp, hq]
        rw [hq'] at ih
        simp only [_root_.List.count_append, _root_.List.count_singleton, beq_self_eq_true,
          ↓reduceIte, ih]
        omega
      · rcases Finset.mem_union.mp h2 with hl | hs
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hl
          have hq : (q : Fin (n + 1)) = (q' : Fin (n + 1)) :=
            (congrArg RightLinearRule.lhs hk).symm.trans
              (Option.some.inj (congrArg RightLinearRule.rhs hk))
          have hp : p = [false] := (congrArg RightLinearRule.prefixWord hk).symm
          rw [hp, hq]
          simpa [_root_.List.count_append] using ih
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hs
          by_cases hlt : k.val + 1 < n
          · simp only [hlt, ↓reduceDIte] at hk
            have hq : (q : Fin (n + 1)).val = k.val + 1 :=
              (congrArg (Fin.val ∘ RightLinearRule.lhs) hk).symm
            have hp : p = [true] := (congrArg RightLinearRule.prefixWord hk).symm
            have hq' : (q' : Fin (n + 1)).val = k.val + 2 :=
              (congrArg Fin.val (Option.some.inj (congrArg RightLinearRule.rhs hk))).symm
            rw [hp, hq]
            rw [hq'] at ih
            simp only [_root_.List.count_append, _root_.List.count_singleton, beq_self_eq_true,
              ↓reduceIte, ih]
            omega
          · simp only [hlt, ↓reduceDIte] at hk
            cases congrArg RightLinearRule.rhs hk
  have hG₀_gen_blk : ∀ (M : ℕ) (k : Fin n),
      G₀.Generates k.succ (List.repeatWord (pumpBlk M) (n - k.val)) := by
    intro M k
    suffices ∀ (r : ℕ) (k : Fin n), n - k.val = r + 1 →
        G₀.Generates k.succ (List.repeatWord (pumpBlk M) (r + 1)) by
      have hk_lt := k.isLt
      exact (show n - k.val = (n - k.val - 1) + 1 from by omega) ▸
        this (n - k.val - 1) k (by omega)
    intro r
    induction r with
    | zero =>
      intro k hnk
      have hk_eq : k.val + 1 = n := by have := k.isLt; omega
      have hnot : ¬ k.val + 1 < n := by omega
      have hloop : ∀ m : ℕ, G₀.Reaches k.succ (_root_.List.replicate m false) k.succ := by
        intro m; induction m with
        | zero => exact RightLinearGrammar.Reaches.refl _
        | succ m ihm =>
          rw [_root_.List.replicate_succ]
          change G₀.Reaches k.succ ([false] ++ _root_.List.replicate m false) k.succ
          refine RightLinearGrammar.Reaches.step ?_ ihm
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
      have hterm : G₀.Generates k.succ [true] := by
        refine RightLinearGrammar.Generates.term (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩)))
        simp [hnot]
      simpa [List.repeatWord_one, pumpBlk] using (hloop (M + 1)).trans_generates hterm
    | succ r ihr =>
      intro k hnk
      have hlt : k.val + 1 < n := by omega
      have hloop : ∀ m : ℕ, G₀.Reaches k.succ (_root_.List.replicate m false) k.succ := by
        intro m; induction m with
        | zero => exact RightLinearGrammar.Reaches.refl _
        | succ m ihm =>
          rw [_root_.List.replicate_succ]
          change G₀.Reaches k.succ ([false] ++ _root_.List.replicate m false) k.succ
          refine RightLinearGrammar.Reaches.step ?_ ihm
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
      let k' : Fin n := ⟨k.val + 1, hlt⟩
      have hstep : (⟨k.succ, [true], some k'.succ⟩ : RightLinearRule Bool (Fin (n + 1))) ∈
          G₀.rules := by
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩))
        simp [hlt, k']
      have hrest := ihr k' (by simp [k']; omega)
      rw [List.repeatWord_succ, pumpBlk, _root_.List.append_assoc]
      exact (hloop (M + 1)).trans_generates (RightLinearGrammar.Generates.nonterm hstep hrest)
  refine ⟨G₀.language, ⟨G₀, hG₀_card, rfl⟩, ?_⟩
  rintro ⟨G, hcard, hlang⟩
  let M := G.maxRuleLen
  let w₀ := [true] ++ List.repeatWord (pumpBlk M) n
  have hw₀_G₀ : w₀ ∈ G₀.language := by
    change G₀.Generates 0 ([true] ++ List.repeatWord (pumpBlk M) n)
    have h0 := hG₀_gen_blk M ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h0
    exact RightLinearGrammar.Generates.nonterm (Finset.mem_insert_self rInit _) h0
  have hw₀_G : G.Generates G.initial w₀ := (G.mem_language_iff w₀).mp (hlang.symm ▸ hw₀_G₀)
  let tailW := List.repeatWord (pumpBlk M) n ++ _root_.List.replicate (M + 1) false
  have hcut_pos : ∀ k : Fin n, ∃ (B : G.NT) (u v : _root_.List Bool),
      w₀ = u ++ v ∧ 1 + k.val * (M + 2) ≤ u.length ∧ u.length ≤ 1 + k.val * (M + 2) + M ∧
      G.Reaches G.initial u B ∧ G.Generates B v := fun k ↦ by
    refine G.exists_cut_in_interval hw₀_G (a := 1 + k.val * (M + 2))
      (b := 1 + k.val * (M + 2) + M) (by omega) ?_
    simp only [w₀, _root_.List.length_append, _root_.List.length_singleton,
      List.length_repeatWord, length_pumpBlk]
    have hk_le : k.val + 1 ≤ n := k.isLt
    have hmul : (k.val + 1) * (M + 2) ≤ n * (M + 2) := Nat.mul_le_mul_right _ hk_le
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  choose Bp up vp hwp hlop hhip hreachp hgenp using hcut_pos
  let B : Fin (n + 1) → G.NT := fun i ↦
    if h0 : i.val = 0 then G.initial else Bp ⟨i.val - 1, by omega⟩
  let u : Fin (n + 1) → _root_.List Bool := fun i ↦
    if h0 : i.val = 0 then [] else up ⟨i.val - 1, by omega⟩
  let v : Fin (n + 1) → _root_.List Bool := fun i ↦
    if h0 : i.val = 0 then w₀ else vp ⟨i.val - 1, by omega⟩
  have hstate : ∀ i : Fin (n + 1),
      G.Reaches G.initial (u i) (B i) ∧ G.Generates (B i) (v i) ∧
      (u i).count true = i.val ∧ (v i).count true = n + 1 - i.val := by
    intro i
    by_cases h0 : i.val = 0
    · simp only [B, u, v, h0, ↓reduceDIte]
      refine ⟨RightLinearGrammar.Reaches.refl _, hw₀_G, by simp, ?_⟩
      simp [w₀, List.count_repeatWord, count_true_pumpBlk]
    · simp only [B, u, v, h0, ↓reduceDIte]
      let k : Fin n := ⟨i.val - 1, by omega⟩
      have hne_nil : up k ≠ [] := by
        intro hnil; have := hlop k; simp [hnil] at this
      obtain ⟨c, u', hu_eq⟩ := _root_.List.exists_cons_of_ne_nil hne_nil
      have hw_cons : true :: List.repeatWord (pumpBlk M) n = c :: (u' ++ vp k) := by
        simpa [w₀, hu_eq] using hwp k
      obtain ⟨rfl, htail⟩ := _root_.List.cons.inj hw_cons
      have hpad : tailW = u' ++ (vp k ++ _root_.List.replicate (M + 1) false) := by
        simp only [tailW, htail, _root_.List.append_assoc]
      have hu'_lo : k.val * (M + 2) ≤ u'.length := by
        have := hlop k; simp only [hu_eq, _root_.List.length_cons] at this; omega
      have hu'_hi : u'.length ≤ k.val * (M + 2) + M := by
        have := hhip k; simp only [hu_eq, _root_.List.length_cons] at this; omega
      obtain ⟨hu'_cnt, hv'_cnt⟩ :=
        count_true_pumpWord_split (Nat.le_of_lt k.isLt) hpad hu'_lo hu'_hi
      have hvp_cnt : (vp k).count true = n - k.val := by
        simpa [_root_.List.count_append, count_true_replicate_false] using hv'_cnt
      refine ⟨hreachp k, hgenp k, ?_, ?_⟩
      · simp only [hu_eq, _root_.List.count_cons_self, hu'_cnt, k]; omega
      · simp only [hvp_cnt, k]; omega
  obtain ⟨i, j, hne, hBij⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by simp; omega)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm hBij.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm)
  obtain ⟨hri, _, hui, _⟩ := hstate i
  obtain ⟨_, hgj, _, hvj⟩ := hstate j
  have hpump : u i ++ v j ∈ G₀.language := hlang ▸ hri.trans_generates (hBij ▸ hgj)
  have htot := hG₀_cnt 0 (u i ++ v j) hpump
  simp only [Fin.val_zero, Nat.sub_zero, _root_.List.count_append, hui, hvj] at htot
  have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  omega

end PumpingBlocks

end Language

end PaperLib
