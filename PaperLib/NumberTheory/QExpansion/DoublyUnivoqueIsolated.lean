/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.QExpansion.WordDoubleComponent

public import Mathlib.Topology.Perfect

/-!
# Topological Structure of Univoque Closure and Doubly Univoque Isolated Bases

Topological perfection of `closure (univoqueBaseSet m)` for `m ≥ 1`, connected-component
decomposition of `(((m / 2 : ℕ) : ℝ) + 1, (m : ℝ) + 1] \ closure (univoqueBaseSet m)`, and the
word-doubling characterization of isolated bases in
`doublyUnivoqueBaseSet m \ (closure (univoqueBaseSet m) ∪ {generalizedGoldenRatio m})`.

## Main declarations

* `perfect_closure_univoqueBaseSet`: for every `m ≥ 1`, `closure (univoqueBaseSet m)` is a
  perfect subset of `ℝ`.
* `exists_component_of_mem_Ioc_diff_closure`: every base in
  `(((m / 2 : ℕ) : ℝ) + 1, (m : ℝ) + 1] \ closure (univoqueBaseSet m)` lies in a maximal open
  component `(q₀, q₀Star)` disjoint from `closure (univoqueBaseSet m)`.
* `exists_alphaSeq_doublyUnivoqueBaseSet_diff`: every
  `q ∈ doublyUnivoqueBaseSet m \ (closure (univoqueBaseSet m) ∪ {generalizedGoldenRatio m})`
  satisfies `alphaSeq m q = (wordInc a ++ wordReflect (wordInc a))^∞` for a nonempty block `a`
  with `a.getLast < Fin.last m`, `GoodWord (wordInc a)`, and
  `qReflect (a^∞) ≤ σ^n (a^∞) ≤ a^∞` for all `n ≥ 1`.
-/

public section

open scoped BigOperators Topology
open Filter Set Function

namespace NumberTheory.QExpansion

/-! ### Private word, approximation, and component helpers -/

private lemma lex_lt_elim {m : ℕ} {a b : ℕ → Fin (m + 1)} (h : toLex a < toLex b) :
    ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := h

private lemma list_getElem_congr {α : Type*} {u v : List α} (h : u = v) {i j : ℕ} (hij : i = j)
    (hi : i < u.length) : u[i]'hi = v[j]'(hij ▸ h ▸ hi) := by subst h; subst hij; rfl

private lemma periodic_mod {α : Type*} {f : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic f p) (n : ℕ) : f (n % p) = f n := by
  induction n using Nat.strong_induction_on with | _ n ihn =>
    rcases lt_or_ge n p with hn | hn
    · rw [Nat.mod_eq_of_lt hn]
    · rw [Nat.mod_eq_sub_mod hn, ihn (n - p) (by omega), ← hper (n - p),
        show n - p + p = n by omega]

private lemma fin_val_add_one {m : ℕ} {a : Fin (m + 1)} (h : a < Fin.last m) :
    ((a + 1 : Fin (m + 1)) : ℕ) = (a : ℕ) + 1 := by
  have ha : (a : ℕ) < m := Fin.lt_def.mp h
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by simp; omega
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private lemma wordReflect_ne_nil {m : ℕ} {w : List (Fin (m + 1))} (hw : w ≠ []) :
    wordReflect w ≠ [] := by simpa [wordReflect_def] using hw

private lemma wordReflect_getLast_lt {m : ℕ} {w : List (Fin (m + 1))} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) :
    (wordReflect w).getLast (wordReflect_ne_nil hw) < Fin.last m := by
  rw [List.getLast_eq_getElem, wordReflect_getElem]
  have heq : w[(wordReflect w).length - 1]'(by
      rw [wordReflect_length]; exact Nat.sub_lt (List.length_pos_of_ne_nil hw) one_pos) =
      w.getLast hw := by
    rw [List.getLast_eq_getElem]
    exact list_getElem_congr rfl (congrArg (· - 1) (wordReflect_length w)) _
  rw [heq, Fin.lt_def, Fin.val_rev, Fin.val_last]
  have : 0 < (w.getLast hw : ℕ) := hlast
  omega

private lemma wordDec_wordDouble {m : ℕ} {c : List (Fin (m + 1))} (hc : GoodWord c) :
    wordDec (wordDouble c) = c ++ wordReflect c := by
  set u := wordReflect c
  have hu_ne : u ≠ [] := wordReflect_ne_nil hc.1
  have hu_last : u.getLast hu_ne < Fin.last m := wordReflect_getLast_lt hc.1 hc.2.1
  have hinc : wordInc u = u.dropLast ++ [u.getLast hu_ne + 1] := by
    simp only [wordInc_def, hu_ne, ↓reduceDIte, hu_last, ↓reduceIte]
  have hpos : (0 : Fin (m + 1)) < u.getLast hu_ne + 1 := by
    rw [Fin.lt_def, Fin.val_zero, fin_val_add_one hu_last]; omega
  have hsub : u.getLast hu_ne + 1 - 1 = u.getLast hu_ne := by
    ext; rw [Fin.val_sub_one_of_ne_zero hpos.ne', fin_val_add_one hu_last]; omega
  rw [wordDouble_def, show wordReflect c = u from rfl, hinc, ← List.append_assoc,
    wordDec_append_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hsub,
    List.append_assoc, List.dropLast_append_getLast hu_ne]

private lemma not_list_lex_self {α : Type*} [Preorder α] (u : List α) :
    ¬ List.Lex (· < ·) u u := by
  induction u with
  | nil => intro h; cases h
  | cons a u ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons h' => exact ih h'

private lemma upper_mem_univoqueBaseSet {m : ℕ} (hm : 0 < m) :
    (m : ℝ) + 1 ∈ univoqueBaseSet m := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_add_of_pos_left hm
  have hdiv : (m : ℝ) / ((m : ℝ) + 1 - 1) = 1 := by
    rw [add_sub_cancel_right]; exact div_self (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨⟨hm1, le_rfl⟩, ⟨⟨zero_le_one, hdiv.symm.le⟩, fun _ ↦ Fin.last m, ?_, fun _ hc ↦ ?_⟩⟩
  · dsimp only; rw [qEval_const_last hm1, hdiv]
  · exact (qEval_eq_upper_iff hm1).mp (hc.trans hdiv.symm)

private lemma goodWord_replicate_last {m : ℕ} (hm : 0 < m) (N : ℕ) :
    GoodWord (List.replicate (N + 2) (Fin.last m)) := by
  set w : List (Fin (m + 1)) := List.replicate (N + 2) (Fin.last m)
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w])
  have h0_lt : (0 : Fin (m + 1)) < Fin.last m := Fin.lt_def.mpr (by simpa using hm)
  have hlast_pos : 0 < w.getLast hw_ne := by
    rw [List.getLast_eq_getElem]; simpa [w] using h0_lt
  have href_eq : ∀ k : ℕ, wordReflect (List.replicate k (Fin.last m)) =
      List.replicate k (0 : Fin (m + 1)) := fun k ↦ by
    rw [wordReflect_def, List.map_replicate, Fin.rev_last]
  have href_lt : List.Lex (· < ·) (wordReflect w) w := by
    dsimp only [w]; rw [href_eq, List.replicate_succ, List.replicate_succ]
    exact List.Lex.rel h0_lt
  refine ⟨hw_ne, hlast_pos, href_lt, fun j hj0 hj_lt ↦ ?_⟩
  have hw_len : w.length = N + 2 := List.length_replicate
  rw [hw_len] at hj_lt ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℕ, N + 2 - j = t + 1 := ⟨N + 1 - j, by omega⟩
  have htake : w.take (N + 2 - j) = List.replicate (t + 1) (Fin.last m) := by
    dsimp only [w]; rw [List.take_replicate, Nat.min_eq_left (by omega), ht]
  have hdrop : w.drop j = List.replicate (t + 1) (Fin.last m) := by
    dsimp only [w]; rw [List.drop_replicate, ht]
  refine ⟨?_, ?_⟩
  · rw [htake, hdrop, href_eq, List.replicate_succ, List.replicate_succ]
    exact List.Lex.rel h0_lt
  · rw [htake, hdrop]; exact not_list_lex_self _

private lemma tendsto_wordDoubleEndpoint_replicate_last {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ ↦ wordDoubleEndpoint (List.replicate (N + 2) (Fin.last m)))
      atTop (𝓝 ((m : ℝ) + 1)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let r : ℝ := max (1 + (m : ℝ) / 2) ((m : ℝ) + 1 - ε / 2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_gt1 : 1 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt : r < (m : ℝ) + 1 := max_lt (by linarith) (by linarith)
  have hr_ioc : r ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨hr_gt1, hr_lt.le⟩
  have hm_ioc : (m : ℝ) + 1 ∈ Set.Ioc 1 ((m : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  have hα_lt : toLex (alphaSeq m r) < toLex (alphaSeq m ((m : ℝ) + 1)) :=
    alphaSeq_strictMonoOn hr_ioc hm_ioc hr_lt
  rw [alphaSeq_upper] at hα_lt
  obtain ⟨K, hK_eq, hK_lt⟩ := lex_lt_elim hα_lt
  refine ⟨K, fun N hNK ↦ ?_⟩
  set w : List (Fin (m + 1)) := List.replicate (N + 2) (Fin.last m)
  have hw : GoodWord w := goodWord_replicate_last hm N
  have hu_ioo := wordDoubleEndpoint_mem_Ioo hw
  have hu_ioc := Ioo_subset_Ioc_self hu_ioo
  have hagree : ∀ i ≤ K, alphaSeq m (wordDoubleEndpoint w) i = Fin.last m := fun i hi ↦ by
    have hi_len : i < (wordDoubleIter w 0).length := by
      rw [wordDoubleIter_zero, List.length_replicate]; omega
    rw [alphaSeq_wordDoubleEndpoint hw, wordDoubleSeq_apply_eq_iter hw.1 0 i hi_len]
    simp [w]
  have hr_lt_u : toLex (alphaSeq m r) < toLex (alphaSeq m (wordDoubleEndpoint w)) :=
    toLex_lt_of_eq_lt (fun i hi ↦ (hK_eq i hi).trans (hagree i hi.le).symm)
      ((hagree K le_rfl).symm ▸ hK_lt)
  have hru : r < wordDoubleEndpoint w := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact lt_asymm hr_lt_u (alphaSeq_strictMonoOn hu_ioc hr_ioc hlt)
    · rw [heq] at hr_lt_u; exact lt_irrefl _ hr_lt_u
  have hlow : (m : ℝ) + 1 - ε / 2 < wordDoubleEndpoint w :=
    lt_of_le_of_lt (le_max_right _ _) hru
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_ioo.2), neg_sub]
  linarith

/-! ### Perfection of the closure of the univoque base set -/

/-- For every `m ≥ 1`, `closure (univoqueBaseSet m)` is a perfect subset of `ℝ`. -/
theorem perfect_closure_univoqueBaseSet {m : ℕ} (hm : 0 < m) :
    Perfect (closure (univoqueBaseSet m)) := by
  refine Preperfect.perfect_closure (preperfect_iff_nhds.mpr fun q hq U hU ↦ ?_)
  by_cases htop : q = (m : ℝ) + 1
  · subst htop
    have hlim := tendsto_wordDoubleEndpoint_replicate_last hm
    obtain ⟨N, hN⟩ := (hlim.eventually hU).exists
    have hmem := wordDoubleEndpoint_mem_univoqueBaseSet (goodWord_replicate_last hm N)
    exact ⟨_, ⟨hN, hmem.1⟩, hmem.2⟩
  · obtain ⟨u, hu_mem, hu_lim⟩ := exists_tendsto_Ioi_univoqueBaseSet ⟨hq, htop⟩
    obtain ⟨N, hN⟩ := (hu_lim.eventually hU).exists
    exact ⟨u N, ⟨hN, (hu_mem N).1⟩, (hu_mem N).2.ne'⟩

/-! ### Connected-component decomposition of `(⌊m / 2⌋ + 1, m + 1] \ closure 𝒰_m` -/

/-- Every `q ∈ (⌊m / 2⌋ + 1, m + 1] \ closure (univoqueBaseSet m)` lies in a connected
component `(q₀, q₀Star)` of `(⌊m / 2⌋ + 1, m + 1] \ closure (univoqueBaseSet m)` with
`q₀ ∈ {⌊m / 2⌋ + 1} ∪ closure (univoqueBaseSet m)` and
`q₀Star ∈ closure (univoqueBaseSet m)`. -/
theorem exists_component_of_mem_Ioc_diff_closure {m : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc (((m / 2 : ℕ) : ℝ) + 1) ((m : ℝ) + 1) \ closure (univoqueBaseSet m)) :
    ∃ q₀ q₀Star : ℝ,
      ((m / 2 : ℕ) : ℝ) + 1 ≤ q₀ ∧ q₀ < q ∧ q < q₀Star ∧ q₀Star ≤ (m : ℝ) + 1 ∧
      (q₀ = ((m / 2 : ℕ) : ℝ) + 1 ∨ q₀ ∈ closure (univoqueBaseSet m)) ∧
      q₀Star ∈ closure (univoqueBaseSet m) ∧
      Disjoint (Set.Ioo q₀ q₀Star) (closure (univoqueBaseSet m)) := by
  obtain ⟨⟨hM_lt_q, hq_le_up⟩, hq_ncl⟩ := hq
  have hm : 0 < m := by
    by_contra! hm0
    obtain rfl : m = 0 := by omega
    norm_num at hM_lt_q hq_le_up
    linarith
  set C := closure (univoqueBaseSet m)
  set M : ℝ := ((m / 2 : ℕ) : ℝ) + 1
  have hup_cl : (m : ℝ) + 1 ∈ C := subset_closure (upper_mem_univoqueBaseSet hm)
  set S_right : Set ℝ := C ∩ Set.Ici q
  have hSr_closed : IsClosed S_right := isClosed_closure.inter isClosed_Ici
  have hSr_ne : S_right.Nonempty := ⟨(m : ℝ) + 1, hup_cl, hq_le_up⟩
  have hSr_bdd : BddBelow S_right := ⟨q, fun _ hx ↦ hx.2⟩
  set q₀Star : ℝ := sInf S_right
  have hq₀Star_mem : q₀Star ∈ S_right := hSr_closed.csInf_mem hSr_ne hSr_bdd
  have hq_lt_star : q < q₀Star :=
    lt_of_le_of_ne hq₀Star_mem.2 (fun heq ↦ hq_ncl (heq ▸ hq₀Star_mem.1))
  have hstar_le : q₀Star ≤ (m : ℝ) + 1 := csInf_le hSr_bdd ⟨hup_cl, hq_le_up⟩
  have hdisj_right : Disjoint (Set.Ioo q q₀Star) C := by
    rw [Set.disjoint_left]
    intro x ⟨hxq, hx_star⟩ hxC
    exact not_lt_of_ge (csInf_le hSr_bdd ⟨hxC, hxq.le⟩) hx_star
  suffices hleft : ∃ q₀ : ℝ, M ≤ q₀ ∧ q₀ < q ∧ (q₀ = M ∨ q₀ ∈ C) ∧ Disjoint (Set.Ioo q₀ q) C by
    obtain ⟨q₀, hM_le, hq₀_lt, hq₀_mem, hdisj_left⟩ := hleft
    refine ⟨q₀, q₀Star, hM_le, hq₀_lt, hq_lt_star, hstar_le, hq₀_mem, hq₀Star_mem.1, ?_⟩
    rw [Set.disjoint_left]
    intro x ⟨hx_left, hx_right⟩ hxC
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · exact Set.disjoint_left.mp hdisj_left ⟨hx_left, hlt⟩ hxC
    · exact hq_ncl hxC
    · exact Set.disjoint_left.mp hdisj_right ⟨hgt, hx_right⟩ hxC
  set S_left : Set ℝ := C ∩ Set.Icc M q
  by_cases hSl_ne : S_left.Nonempty
  · have hSl_closed : IsClosed S_left := isClosed_closure.inter isClosed_Icc
    have hSl_bdd : BddAbove S_left := ⟨q, fun _ hx ↦ hx.2.2⟩
    set q₀ : ℝ := sSup S_left
    have hq₀_mem : q₀ ∈ S_left := hSl_closed.csSup_mem hSl_ne hSl_bdd
    refine ⟨q₀, hq₀_mem.2.1, lt_of_le_of_ne hq₀_mem.2.2 (fun heq ↦ hq_ncl (heq ▸ hq₀_mem.1)),
      Or.inr hq₀_mem.1, ?_⟩
    rw [Set.disjoint_left]
    intro x ⟨hq₀_x, hxq⟩ hxC
    exact not_lt_of_ge (le_csSup hSl_bdd ⟨hxC, hq₀_mem.2.1.trans hq₀_x.le, hxq.le⟩) hq₀_x
  · refine ⟨M, le_rfl, hM_lt_q, Or.inl rfl, ?_⟩
    rw [Set.disjoint_left]
    intro x ⟨hMx, hxq⟩ hxC
    exact hSl_ne ⟨x, hxC, hMx.le, hxq.le⟩

/-! ### Isolated doubly univoque bases outside `closure 𝒰_m ∪ {𝒢(m)}` -/

private lemma exists_alphaSeq_of_eq_wordDoubleVBase_succ {m : ℕ} {w : List (Fin (m + 1))}
    (hw : GoodWord w) {q : ℝ} (ℓ : ℕ) (hq : q = wordDoubleVBase w (ℓ + 1)) :
    ∃ a : List (Fin (m + 1)), ∃ ha : a ≠ [],
      a.getLast ha < Fin.last m ∧ GoodWord (wordInc a) ∧
      (∀ i : ℕ, alphaSeq m q i =
        (wordInc a ++ wordReflect (wordInc a))[i % (2 * a.length)]'(by
          rw [List.length_append, wordReflect_length, wordInc_length, ← two_mul]
          exact Nat.mod_lt _ (Nat.mul_pos (by decide) (List.length_pos_of_ne_nil ha)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        toLex (qReflect (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ≤
          toLex (PiNat.shift^[n] (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ∧
        toLex (PiNat.shift^[n] (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ≤
          toLex (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) := by
  set c := wordDoubleIter w (ℓ + 1)
  have hc : GoodWord c := goodWord_wordDoubleIter hw (ℓ + 1)
  set a := wordDec c
  have ha : a ≠ [] := wordDec_ne_nil hc.1
  have ha_last : a.getLast ha < Fin.last m := by
    rw [Fin.lt_def, Fin.val_last, wordDec_getLast_val hc.1 hc.2.1]
    have h1 : 0 < (c.getLast hc.1 : ℕ) := hc.2.1
    have h2 : (c.getLast hc.1 : ℕ) ≤ m := Nat.le_of_lt_succ (c.getLast hc.1).isLt
    omega
  have hinc : wordInc a = c := wordInc_wordDec hc.1 hc.2.1
  have halen : a.length = c.length := wordDec_length c
  refine ⟨a, ha, ha_last, hinc ▸ hc, fun i ↦ ?_, ?_⟩
  · rw [hq, alphaSeq_wordDoubleVBase hw (ℓ + 1)]
    exact list_getElem_congr (congrArg (fun u ↦ u ++ wordReflect u) hinc.symm)
      (congrArg (fun k ↦ i % (2 * k)) halen.symm) _
  · set d := wordDoubleIter w ℓ
    have hd : GoodWord d := goodWord_wordDoubleIter hw ℓ
    have ha_eq : a = d ++ wordReflect d := by
      dsimp only [a, c]; rw [wordDoubleIter_succ]; exact wordDec_wordDouble hd
    have ha_len_d : a.length = 2 * d.length := by
      rw [halen]; dsimp only [c]; rw [wordDoubleIter_succ, wordDouble_length]
    have ha_inf :
        (fun i : ℕ ↦ a[i % a.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ha))) =
          alphaSeq m (wordDoubleVBase w ℓ) := by
      funext i; rw [alphaSeq_wordDoubleVBase hw ℓ]
      exact list_getElem_congr ha_eq (congrArg (i % ·) ha_len_d) _
    rw [ha_inf]
    exact (mem_doublyUnivoqueBaseSet_iff.mp (wordDoubleVBase_mem_doublyUnivoqueBaseSet hw ℓ).1).2

private lemma wordDoubleVBase_mid_zero_odd (k : ℕ) :
    wordDoubleVBase [(⟨(2 * k + 1) / 2 + 1, by omega⟩ : Fin ((2 * k + 1) + 1))] 0 =
      generalizedGoldenRatio (2 * k + 1) := by
  set w : List (Fin ((2 * k + 1) + 1)) := [⟨(2 * k + 1) / 2 + 1, by omega⟩]
  have hw : GoodWord w := goodWord_singleton_mid (m := 2 * k + 1) (by omega)
  have hq_ioc := Ioo_subset_Ioc_self (wordDoubleVBase_mem_Ioo hw 0)
  have hg_ioc := Ioo_subset_Ioc_self (generalizedGoldenRatio_mem_Ioo (m := 2 * k + 1) (by omega))
  refine alphaSeq_strictMonoOn.injOn hq_ioc hg_ioc (congrArg toLex ?_)
  rw [alphaSeq_wordDoubleVBase hw 0, alphaSeq_generalizedGoldenRatio_odd k]
  funext i
  have hrev : (⟨(2 * k + 1) / 2 + 1, by omega⟩ : Fin ((2 * k + 1) + 1)).rev =
      ⟨k, by omega⟩ := by
    ext; rw [Fin.val_rev]; dsimp only; omega
  have hw1 : (⟨(2 * k + 1) / 2 + 1, by omega⟩ : Fin ((2 * k + 1) + 1)) =
      ⟨k + 1, by omega⟩ := by
    ext; dsimp only; omega
  have hw_eq : wordDoubleIter w 0 ++ wordReflect (wordDoubleIter w 0) =
      [⟨k + 1, by omega⟩, ⟨k, by omega⟩] := by
    rw [wordDoubleIter_zero]; dsimp only [w]
    rw [List.singleton_append, wordReflect_cons, wordReflect_nil, hrev, hw1]
  have hlen : 2 * (wordDoubleIter w 0).length = 2 := by
    rw [wordDoubleIter_zero, List.length_singleton, mul_one]
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · rw [list_getElem_congr hw_eq (by rw [hlen, hi0]) _,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]; rfl
  · rw [list_getElem_congr hw_eq (by rw [hlen, hi1]) _,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]; rfl

/-- Characterization of isolated doubly univoque bases outside
`closure (univoqueBaseSet m) ∪ {generalizedGoldenRatio m}`: every such base `q` satisfies
`alphaSeq m q = (wordInc a ++ wordReflect (wordInc a))^∞` for a nonempty block `a` with
`a.getLast < Fin.last m`, `GoodWord (wordInc a)`, and
`qReflect (a^∞) ≤ σ^n (a^∞) ≤ a^∞` for all `n ≥ 1`. -/
theorem exists_alphaSeq_doublyUnivoqueBaseSet_diff {m : ℕ} {q : ℝ}
    (hq : q ∈ doublyUnivoqueBaseSet m \
      (closure (univoqueBaseSet m) ∪ {generalizedGoldenRatio m})) :
    ∃ a : List (Fin (m + 1)), ∃ ha : a ≠ [],
      a.getLast ha < Fin.last m ∧ GoodWord (wordInc a) ∧
      (∀ i : ℕ, alphaSeq m q i =
        (wordInc a ++ wordReflect (wordInc a))[i % (2 * a.length)]'(by
          rw [List.length_append, wordReflect_length, wordInc_length, ← two_mul]
          exact Nat.mod_lt _ (Nat.mul_pos (by decide) (List.length_pos_of_ne_nil ha)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        toLex (qReflect (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ≤
          toLex (PiNat.shift^[n] (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ∧
        toLex (PiNat.shift^[n] (fun i ↦ a[i % a.length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil ha)))) ≤
          toLex (fun i ↦ a[i % a.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ha)))) := by
  obtain ⟨hq_v, hq_nmem⟩ := hq
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hq_nmem
  obtain ⟨hq_ncl, hq_ng⟩ := hq_nmem
  have hm : 0 < m := by
    by_contra! hm0
    obtain rfl : m = 0 := by omega
    have hq_ioc := (mem_doublyUnivoqueBaseSet_def_iff.mp hq_v).1
    norm_num at hq_ioc
  have hq_ioc_v := (mem_doublyUnivoqueBaseSet_def_iff.mp hq_v).1
  have hdiv_le : ((m / 2 : ℕ) : ℝ) + 1 ≤ 1 + (m : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
    linarith
  have hM_lt_q : ((m / 2 : ℕ) : ℝ) + 1 < q :=
    lt_of_le_of_lt (hdiv_le.trans (one_add_half_le_generalizedGoldenRatio m))
      (generalizedGoldenRatio_lt_of_mem_doublyUnivoqueBaseSet_ne hm hq_v hq_ng)
  obtain ⟨q₀, q₀Star, hM, hq₀_lt, hlt_star, hup, hq₀_mem, hq₀Star_mem, hdisj⟩ :=
    exists_component_of_mem_Ioc_diff_closure ⟨⟨hM_lt_q, hq_ioc_v.2⟩, hq_ncl⟩
  have hlt : q₀ < q₀Star := hq₀_lt.trans hlt_star
  rcases exists_goodWord_of_component hM hlt hup hq₀_mem hq₀Star_mem hdisj with
    ⟨hq₀_eq, _, hq₀Star_eq, _⟩ |
    ⟨_, hq₀_diff, n, hn, hper, _, a₀, ha₀_eq, ha₀_ne, ha₀_last, hw_good, hq₀Star_eq⟩
  · set w : List (Fin (m + 1)) := [⟨m / 2 + 1, by omega⟩]
    have hw : GoodWord w := goodWord_singleton_mid hm
    have hq_inter : q ∈ Set.Ioo (((m / 2 : ℕ) : ℝ) + 1) (komornikLoretiBase m) ∩
        doublyUnivoqueBaseSet m :=
      ⟨⟨hq₀_eq ▸ hq₀_lt, hq₀Star_eq ▸ hlt_star⟩, hq_v⟩
    rw [Ioo_half_add_one_komornikLoretiBase_inter_doublyUnivoqueBaseSet hm] at hq_inter
    obtain ⟨ℓ, hq_eq⟩ := hq_inter
    rcases ℓ with _ | ℓ
    · rcases Nat.even_or_odd m with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
      · have hk_pos : 0 < k := by omega
        set a : List (Fin (m + 1)) := [⟨m / 2, by omega⟩]
        have ha : a ≠ [] := List.cons_ne_nil _ _
        have hlt_last : (⟨m / 2, by omega⟩ : Fin (m + 1)) < Fin.last m := by
          rw [Fin.lt_def, Fin.val_last]; dsimp only; omega
        have ha_last : a.getLast ha < Fin.last m := by
          simpa [a] using hlt_last
        have hinc : wordInc a = w := by
          have happ := wordInc_append_singleton ([] : List (Fin (m + 1))) ⟨m / 2, by omega⟩
          rw [List.nil_append, ite_eq_left_iff.mpr (fun h ↦ absurd hlt_last h)] at happ
          dsimp only [a, w]; rw [happ, List.nil_append, List.singleton_inj]
          ext; rw [fin_val_add_one hlt_last]
        refine ⟨a, ha, ha_last, hinc ▸ hw, fun i ↦ ?_, fun s _ ↦ ?_⟩
        · rw [← hq_eq, alphaSeq_wordDoubleVBase hw 0]
          exact list_getElem_congr (congrArg (fun u ↦ u ++ wordReflect u) hinc.symm)
            (by simp [a, w]) _
        · set c0 : ℕ → Fin (m + 1) :=
            fun i ↦ a[i % a.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ha))
          have hc0_const : ∀ i : ℕ, c0 i = ⟨m / 2, by omega⟩ := fun i ↦ by
            simp only [c0, a, List.length_singleton, Nat.mod_one, List.getElem_singleton]
          have hqref_eq : qReflect c0 = c0 := by
            funext i; rw [qReflect_apply, hc0_const]; ext; simp [Fin.val_rev]; omega
          have hsh_eq : PiNat.shift^[s] c0 = c0 := by
            funext i; rw [PiNat.shift_iterate_apply, hc0_const, hc0_const]
          rw [hqref_eq, hsh_eq]; exact ⟨le_rfl, le_rfl⟩
      · obtain rfl : m = 2 * k + 1 := by omega
        exact absurd (hq_eq.symm.trans (wordDoubleVBase_mid_zero_odd k)) hq_ng
    · exact exists_alphaSeq_of_eq_wordDoubleVBase_succ hw ℓ hq_eq.symm
  · have hq₀_ioc := (mem_closure_univoqueBaseSet_iff.mp hq₀_diff.1).1
    have hq₀_ioo : q₀ ∈ Set.Ioo 1 (wordDoubleEndpoint (wordInc a₀)) :=
      ⟨hq₀_ioc.1, hq₀Star_eq ▸ hlt⟩
    have hdec : wordDec (wordInc a₀) = List.ofFn (fun i : Fin n ↦ alphaSeq m q₀ i) :=
      (wordDec_wordInc ha₀_ne ha₀_last).trans ha₀_eq
    have ha₀_len : a₀.length = n := by rw [ha₀_eq, List.length_ofFn]
    have hlen : (wordInc a₀).length = n := by rw [wordInc_length, ha₀_len]
    have hα₀ : alphaSeq m q₀ = fun i ↦ (wordDec (wordInc a₀))[(i % (wordInc a₀).length)]'(by
        rw [wordDec_length]; exact Nat.mod_lt _ (List.length_pos_of_ne_nil hw_good.1)) := by
      funext i
      rw [← periodic_mod hn hper i, list_getElem_congr hdec (by rw [hlen]) _]
      simp only [List.getElem_ofFn]
    have hq_inter : q ∈ Set.Ioo q₀ (wordDoubleEndpoint (wordInc a₀)) ∩
        doublyUnivoqueBaseSet m := ⟨⟨hq₀_lt, hq₀Star_eq ▸ hlt_star⟩, hq_v⟩
    rw [Ioo_inter_doublyUnivoqueBaseSet_eq_range_wordDoubleVBase hw_good hq₀_ioo hα₀] at hq_inter
    obtain ⟨ℓ, hq_eq⟩ := hq_inter
    rcases ℓ with _ | ℓ
    · refine ⟨a₀, ha₀_ne, ha₀_last, hw_good, fun i ↦ ?_, fun s hs ↦ ?_⟩
      · rw [← hq_eq, alphaSeq_wordDoubleVBase hw_good 0]
        exact list_getElem_congr (by simp) (by simp [wordInc_length]) _
      · have ha₀_inf :
            (fun i : ℕ ↦ a₀[i % a₀.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ha₀_ne))) =
              alphaSeq m q₀ := by
          funext i
          rw [← periodic_mod hn hper i,
            list_getElem_congr ha₀_eq (congrArg (i % ·) ha₀_len) _]
          simp only [List.getElem_ofFn]
        rw [ha₀_inf]
        have hsh := (mem_closure_univoqueBaseSet_iff.mp hq₀_diff.1).2 s hs
        exact ⟨hsh.1.le, hsh.2⟩
    · exact exists_alphaSeq_of_eq_wordDoubleVBase_succ hw_good ℓ hq_eq.symm

end NumberTheory.QExpansion
