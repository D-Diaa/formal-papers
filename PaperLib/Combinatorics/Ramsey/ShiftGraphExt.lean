module

public import PaperLib.Combinatorics.Digraph.LineDigraphColoring
public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Data.Finset.Sort

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Bitwise

/-!
# Shift Graphs, Line Digraph Isomorphisms, and Tower Chromatic Bounds

This module develops finite shift digraphs `Digraph.shiftDigraph` and finite shift graphs
`SimpleGraph.finsetShiftGraph`, connects higher-order shift digraphs to iterated line digraphs via
`Digraph.shiftDigraphSuccIsoLineDigraph`, and establishes tight exponential-tower upper bounds
and odd-cycle lower bounds on the chromatic number of `SimpleGraph.finsetShiftGraph N l`:

1. **Shift digraphs and shift graphs**:
   `Digraph.shiftDigraph N l` has vertex type `{s : Finset (Fin N) // s.card = l}` and a directed
   arc `u → v` (for `0 < l`) whenever an `(l + 1)`-element set `w ⊆ Fin N` yields `u` upon
   deleting its maximum and `v` upon deleting its minimum (equivalently, in `Finset.orderEmbOfFin`
   coordinates, `u_0 < v_0` and `u_{i + 1} = v_i`). Its inclusive underlying simple graph is
   `SimpleGraph.finsetShiftGraph N l`. We show that `Digraph.shiftDigraph N l` is oriented and
   loopless, `SimpleGraph.finsetShiftGraph N 0 = ⊥`, `SimpleGraph.finsetShiftGraph N 1 ≃g ⊤`, and
   `SimpleGraph.finsetShiftGraph` is monotone in `N` and antimonotone in colorability with respect
   to `l ≥ 1`.
2. **Line digraph isomorphism and chromatic step-down recurrences**:
   For `1 ≤ l`, `Digraph.shiftDigraphSuccIsoLineDigraph` establishes a canonical digraph
   isomorphism between `Digraph.shiftDigraph N (l + 1)` and
   `(Digraph.shiftDigraph N l).arcLineDigraph`.
   Combined with `PaperLib.Combinatorics.Digraph.LineDigraphColoring`, this yields the
   binary step-down (`2 ^ s → 2 * s`), Harner–Entringer binomial step-down
   (`choose (2 * s) s → 2 * s`), and two-step Poljak–Schmerl step-down (`4 → 3`).
3. **Most-significant differing bit coloring for pairs**:
   For `N ≤ 2 ^ k`, `SimpleGraph.finsetShiftGraphTwoColoringOfLeTwoPow` constructs a computable
   `Fin k`-coloring of `SimpleGraph.finsetShiftGraph N 2` by assigning each pair `{x < y}` the
   largest bit position `i < k` where `x` and `y` differ.
4. **Modified exponential tower and `3`-colorability bound**:
   `Nat.overlineExpTowerTwo` formalizes the tower `overline_tw_1(x) = 2x`,
   `overline_tw_{i + 1}(x) = 2 ^ (overline_tw_i(x) / 2)`. Comparing it with `Nat.expTowerTwo` and
   iterating the binary, Harner–Entringer, and Poljak–Schmerl step-downs produces both the
   colorability bound `SimpleGraph.finsetShiftGraph_colorable_three` and a computable
   `Fin 3`-coloring `SimpleGraph.finsetShiftGraphThreeColoring` whenever `4 ≤ l` and
   `N ≤ 4 * Nat.expTowerTwo (l - 3)`.
5. **Odd-cycle lower bound and exact chromatic number**:
   For `1 ≤ l` and `2 * l + 1 ≤ N`, constructing an explicit closed walk of length `2 * l + 1` in
   `SimpleGraph.finsetShiftGraph N l` proves
   `3 ≤ (SimpleGraph.finsetShiftGraph N l).chromaticNumber`,
   yielding `(SimpleGraph.finsetShiftGraph N l).chromaticNumber = 3` in the window
   `4 ≤ l` and `2 * l + 1 ≤ N ≤ 4 * Nat.expTowerTwo (l - 3)` (nonempty for all `l ≥ 5`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Digraph.shiftDigraph`, `Digraph.shiftDigraph_def`, `Digraph.shiftDigraph_adj_iff`,
  `Digraph.shiftDigraph_adj_iff_orderEmbOfFin`, `Digraph.shiftDigraph_zero`,
  `Digraph.isOriented_shiftDigraph`, `Digraph.isLoopless_shiftDigraph`,
  `Digraph.shiftDigraphSuccIsoLineDigraph`, `Digraph.shiftDigraphDropMaxHom`,
  `Digraph.shiftDigraphMonoEmb`
- `SimpleGraph.finsetShiftGraph`, `SimpleGraph.finsetShiftGraph_def`,
  `SimpleGraph.finsetShiftGraph_adj_iff`,
  `SimpleGraph.finsetShiftGraph_adj_iff_orderEmbOfFin`, `SimpleGraph.finsetShiftGraph_zero`,
  `SimpleGraph.finsetShiftGraphOneIsoTop`, `SimpleGraph.chromaticNumber_finsetShiftGraph_one`,
  `SimpleGraph.finsetShiftGraphSuccIsoLineDigraph`, `SimpleGraph.finsetShiftGraphDropMaxHom`,
  `SimpleGraph.finsetShiftGraphMonoEmb`, `SimpleGraph.finsetShiftGraph_colorable_mono_left`,
  `SimpleGraph.finsetShiftGraph_colorable_mono_right`,
  `SimpleGraph.finsetShiftGraph_chromaticNumber_mono_right`
- `SimpleGraph.finsetShiftGraphTwoColoringOfLeTwoPow`,
  `SimpleGraph.finsetShiftGraph_two_colorable_of_le_two_pow`,
  `SimpleGraph.finsetShiftGraph_colorable_two_mul_of_two_pow`,
  `SimpleGraph.finsetShiftGraph_colorable_of_choose`,
  `SimpleGraph.finsetShiftGraph_colorable_of_choose_two_mul`,
  `SimpleGraph.finsetShiftGraph_colorable_three_of_four`
- `Nat.overlineExpTowerTwo`, `Nat.overlineExpTowerTwo_def`, `Nat.overlineExpTowerTwo_zero`,
  `Nat.overlineExpTowerTwo_one`, `Nat.overlineExpTowerTwo_succ_succ`,
  `Nat.overlineExpTowerTwo_succ_of_one_le`, `Nat.even_overlineExpTowerTwo`,
  `Nat.four_mul_iterExpTwo_le_overlineExpTowerTwo`,
  `Nat.four_mul_expTowerTwo_le_overlineExpTowerTwo`,
  `Nat.four_mul_expTowerTwo_succ_le_overlineExpTowerTwo_six`
- `SimpleGraph.finsetShiftGraphThreeColoring`, `SimpleGraph.finsetShiftGraph_colorable_three`,
  `SimpleGraph.finsetShiftGraph_chromaticNumber_le_three`,
  `SimpleGraph.finsetShiftGraph_colorable_overlineExpTowerTwo_step`,
  `SimpleGraph.finsetShiftGraph_colorable_two_mul_of_le_overlineExpTowerTwo`,
  `SimpleGraph.finsetShiftGraph_colorable_eight_of_le_overlineExpTowerTwo`,
  `SimpleGraph.finsetShiftGraph_chromaticNumber_le_eight_of_le_overlineExpTowerTwo`,
  `SimpleGraph.finsetShiftGraph_colorable_three_of_le_overlineExpTowerTwo`,
  `SimpleGraph.finsetShiftGraph_chromaticNumber_le_three_of_le_overlineExpTowerTwo`,
  `SimpleGraph.exists_odd_walk_finsetShiftGraph`,
  `SimpleGraph.three_le_chromaticNumber_finsetShiftGraph`,
  `SimpleGraph.finsetShiftGraph_chromaticNumber_eq_three`,
  `SimpleGraph.finsetShiftGraph_five_eleven_chromaticNumber_eq_three`
-/

public section

namespace Digraph

section ShiftDigraphBasic

private def eraseMax {N l : ℕ} (w : {s : Finset (Fin N) // s.card = l + 1}) :
    {s : Finset (Fin N) // s.card = l} :=
  have hw : w.1.Nonempty := Finset.card_pos.mp (by omega)
  ⟨w.1.erase (w.1.max' hw), by rw [Finset.card_erase_of_mem (w.1.max'_mem hw), w.2]; omega⟩

private def eraseMin {N l : ℕ} (w : {s : Finset (Fin N) // s.card = l + 1}) :
    {s : Finset (Fin N) // s.card = l} :=
  have hw : w.1.Nonempty := Finset.card_pos.mp (by omega)
  ⟨w.1.erase (w.1.min' hw), by rw [Finset.card_erase_of_mem (w.1.min'_mem hw), w.2]; omega⟩

private theorem union_eq_of_erase_max_min {N l : ℕ} {u v w : Finset (Fin N)}
    (hw : w.Nonempty) (hcard : w.card = l + 1) (hl : 0 < l)
    (hu : w.erase (w.max' hw) = u) (hv : w.erase (w.min' hw) = v) :
    u ∪ v = w := by
  have hlt : w.min' hw < w.max' hw := w.min'_lt_max'_of_card (by omega)
  ext x
  simp only [Finset.mem_union, ← hu, ← hv, Finset.mem_erase]
  constructor
  · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  · intro hx
    by_cases hmax : x = w.max' hw
    · right; exact ⟨hmax ▸ hlt.ne', hx⟩
    · left; exact ⟨hmax, hx⟩

/-- The finite shift digraph `shiftDigraph N l` on `l`-element subsets of `Fin N`, with a directed
arc `u → v` (for `0 < l`) whenever an `(l + 1)`-element subset `w ⊆ Fin N` yields `u` upon
deleting its maximum and `v` upon deleting its minimum. -/
def shiftDigraph (N l : ℕ) : Digraph {s : Finset (Fin N) // s.card = l} where
  Adj u v :=
    0 < l ∧
      ∃ w : Finset (Fin N), ∃ hw : w.Nonempty,
        w.card = l + 1 ∧ w.erase (w.max' hw) = u.1 ∧ w.erase (w.min' hw) = v.1

/-- Definitional unfolding of `Digraph.shiftDigraph`. -/
theorem shiftDigraph_def (N l : ℕ) :
    shiftDigraph N l =
      ⟨fun u v ↦
        0 < l ∧
          ∃ w : Finset (Fin N), ∃ hw : w.Nonempty,
            w.card = l + 1 ∧ w.erase (w.max' hw) = u.1 ∧ w.erase (w.min' hw) = v.1⟩ := by rfl

/-- Adjacency characterization for `Digraph.shiftDigraph`. -/
@[simp, grind =]
theorem shiftDigraph_adj_iff (N l : ℕ) (u v : {s : Finset (Fin N) // s.card = l}) :
    (shiftDigraph N l).Adj u v ↔
      0 < l ∧
        ∃ w : Finset (Fin N), ∃ hw : w.Nonempty,
          w.card = l + 1 ∧ w.erase (w.max' hw) = u.1 ∧ w.erase (w.min' hw) = v.1 := by rfl

/-- At `l = 0`, `Digraph.shiftDigraph N 0` is the empty digraph `⊥`. -/
@[simp]
theorem shiftDigraph_zero (N : ℕ) : shiftDigraph N 0 = ⊥ := by
  ext u v; simp [shiftDigraph_adj_iff]

/-- Ordered-enumeration characterization of `Digraph.shiftDigraph`: `u → v` holds if and only if
`0 < l`, the minimum of `u` is strictly less than the minimum of `v`, and each non-minimal
element of `u` agrees with the preceding element of `v`. -/
theorem shiftDigraph_adj_iff_orderEmbOfFin (N l : ℕ)
    (u v : {s : Finset (Fin N) // s.card = l}) :
    (shiftDigraph N l).Adj u v ↔
      ∃ h0 : 0 < l,
        u.1.orderEmbOfFin u.2 ⟨0, h0⟩ < v.1.orderEmbOfFin v.2 ⟨0, h0⟩ ∧
          ∀ i : Fin (l - 1),
            u.1.orderEmbOfFin u.2 ⟨i.1 + 1, by omega⟩ =
              v.1.orderEmbOfFin v.2 ⟨i.1, by omega⟩ := by
  rw [shiftDigraph_adj_iff]
  constructor
  · rintro ⟨h0, w, hw, hcard, hu, hv⟩
    let e := w.orderEmbOfFin hcard
    have hmin : w.min' hw = e ⟨0, by omega⟩ :=
      (Finset.orderEmbOfFin_zero (s := w) hcard (by omega)).symm
    have hmax : w.max' hw = e ⟨l, by omega⟩ :=
      (Finset.orderEmbOfFin_last (s := w) hcard (by omega)).symm
    let f' : Fin l → Fin N := fun i ↦ e ⟨i.1, by omega⟩
    let g' : Fin l → Fin N := fun i ↦ e ⟨i.1 + 1, by omega⟩
    have hf_eq : f' = u.1.orderEmbOfFin u.2 :=
      Finset.orderEmbOfFin_unique u.2
        (fun i ↦ hu ▸ Finset.mem_erase.mpr
          ⟨hmax ▸ e.injective.ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr i.2)),
            Finset.orderEmbOfFin_mem w hcard _⟩)
        (fun _ _ hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab))
    have hg_eq : g' = v.1.orderEmbOfFin v.2 :=
      Finset.orderEmbOfFin_unique v.2
        (fun i ↦ hv ▸ Finset.mem_erase.mpr
          ⟨hmin ▸ e.injective.ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.succ_pos i.1))),
            Finset.orderEmbOfFin_mem w hcard _⟩)
        (fun _ _ hab ↦ e.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1)))
    refine ⟨h0, ?_, fun i ↦ by rw [← hf_eq, ← hg_eq]⟩
    rw [← hf_eq, ← hg_eq]
    exact e.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  · rintro ⟨h0, hfirst, hshift⟩
    let h : Fin (l + 1) → Fin N := fun j ↦
      if hj : j.1 = 0 then u.1.orderEmbOfFin u.2 ⟨0, h0⟩
      else v.1.orderEmbOfFin v.2 ⟨j.1 - 1, by omega⟩
    have hmono : StrictMono h := fun a b hab ↦ by
      by_cases ha : a.1 = 0
      · have hb : b.1 ≠ 0 := by omega
        dsimp only [h]; split_ifs
        exact lt_of_lt_of_le hfirst
          ((v.1.orderEmbOfFin v.2).monotone (Fin.mk_le_mk.mpr (by omega)))
      · have hb : b.1 ≠ 0 := by omega
        dsimp only [h]; split_ifs
        exact (v.1.orderEmbOfFin v.2).strictMono (Fin.mk_lt_mk.mpr (by omega))
    let w : Finset (Fin N) := Finset.univ.image h
    have hw : w.Nonempty := ⟨h ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hcard : w.card = l + 1 := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    have he_eq : h = w.orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        hmono
    have hmin : w.min' hw = h ⟨0, by omega⟩ := by
      rw [← Finset.orderEmbOfFin_zero (s := w) hcard (by omega), ← he_eq]
    have hmax : w.max' hw = h ⟨l, by omega⟩ := by
      rw [← Finset.orderEmbOfFin_last (s := w) hcard (by omega), ← he_eq]; rfl
    have hval_u : ∀ j : Fin l, u.1.orderEmbOfFin u.2 j = h ⟨j.1, by omega⟩ := fun j ↦ by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [show j = ⟨0, h0⟩ from Fin.ext hj0]; dsimp only [h]; split_ifs <;> [rfl; omega]
      · dsimp only [h]; split_ifs
        · omega
        · convert hshift ⟨j.1 - 1, by omega⟩ using 2
          exact Fin.ext (by dsimp only; omega)
    have hval_v : ∀ j : Fin l, v.1.orderEmbOfFin v.2 j = h ⟨j.1 + 1, by omega⟩ := fun j ↦ by
      dsimp only [h]; rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero j.1))]; rfl
    refine ⟨h0, w, hw, hcard, ?_, ?_⟩
    · refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · obtain ⟨j, rfl⟩ : x ∈ Set.range (u.1.orderEmbOfFin u.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rw [hval_u j]
        exact Finset.mem_erase.mpr
          ⟨hmax ▸ (hmono (Fin.mk_lt_mk.mpr j.2)).ne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · rw [Finset.card_erase_of_mem (w.max'_mem hw), hcard, u.2]; omega
    · refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
      · obtain ⟨j, rfl⟩ : y ∈ Set.range (v.1.orderEmbOfFin v.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        rw [hval_v j]
        exact Finset.mem_erase.mpr
          ⟨hmin ▸ (hmono (Fin.mk_lt_mk.mpr (Nat.succ_pos j.1))).ne',
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · rw [Finset.card_erase_of_mem (w.min'_mem hw), hcard, v.2]; omega

/-- Every arc `u → v` in `Digraph.shiftDigraph N l` strictly increases element sums. -/
theorem shiftDigraph_sum_lt {N l : ℕ} {u v : {s : Finset (Fin N) // s.card = l}}
    (h : (shiftDigraph N l).Adj u v) :
    ∑ x ∈ u.1, x.val < ∑ x ∈ v.1, x.val := by
  obtain ⟨hl, w, hw, hcard, hu, hv⟩ := (shiftDigraph_adj_iff N l u v).mp h
  have hlt : w.min' hw < w.max' hw := w.min'_lt_max'_of_card (by omega)
  have hsum_u := Finset.add_sum_erase w Fin.val (w.max'_mem hw)
  have hsum_v := Finset.add_sum_erase w Fin.val (w.min'_mem hw)
  rw [hu] at hsum_u; rw [hv] at hsum_v
  have hval : (w.min' hw).val < (w.max' hw).val := hlt
  omega

/-- Every `Digraph.shiftDigraph N l` is oriented (asymmetric). -/
theorem isOriented_shiftDigraph (N l : ℕ) : (shiftDigraph N l).IsOriented :=
  fun _ _ huv hvu ↦ lt_asymm (shiftDigraph_sum_lt huv) (shiftDigraph_sum_lt hvu)

/-- Every `Digraph.shiftDigraph N l` is loopless. -/
@[simp]
theorem isLoopless_shiftDigraph (N l : ℕ) : (shiftDigraph N l).IsLoopless :=
  (isOriented_shiftDigraph N l).isLoopless

/-- **Line digraph isomorphism for shift digraphs**: for `1 ≤ l`, `Digraph.shiftDigraph N (l + 1)`
is canonically isomorphic to `(Digraph.shiftDigraph N l).arcLineDigraph` via
`w ↦ (w \ {max w}, w \ {min w})`. -/
def shiftDigraphSuccIsoLineDigraph (N l : ℕ) (hl : 1 ≤ l) :
    (shiftDigraph N (l + 1)).Iso (shiftDigraph N l).arcLineDigraph where
  toFun w :=
    ⟨(eraseMax w, eraseMin w), ⟨by omega, w.1, Finset.card_pos.mp (by omega), w.2, rfl, rfl⟩⟩
  invFun e :=
    ⟨e.1.1.1 ∪ e.1.2.1, by
      obtain ⟨_, w, hw, hcard, hu, hv⟩ := e.2
      rw [union_eq_of_erase_max_min hw hcard (by omega) hu hv]
      exact hcard⟩
  left_inv w := Subtype.ext
    (union_eq_of_erase_max_min (Finset.card_pos.mp (by omega)) w.2 (by omega) rfl rfl)
  right_inv e := by
    apply Subtype.ext
    obtain ⟨_, w, hw, hcard, hu, hv⟩ := e.2
    have hunion := union_eq_of_erase_max_min hw hcard (by omega) hu hv
    ext1 <;> apply Subtype.ext
    · dsimp only [eraseMax]; simp_rw [hunion]; exact hu
    · dsimp only [eraseMin]; simp_rw [hunion]; exact hv
  map_rel_iff' := by
    intro w₁ w₂
    have hw₁ : w₁.1.Nonempty := Finset.card_pos.mp (by omega)
    have hw₂ : w₂.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [arcLineDigraph_adj]
    constructor
    · intro heq
      have hm_eq : w₁.1.erase (w₁.1.min' hw₁) = w₂.1.erase (w₂.1.max' hw₂) :=
        congrArg Subtype.val heq
      set a := w₁.1.min' hw₁
      set b := w₂.1.max' hw₂
      have hm_card : (w₁.1.erase a).card = l := by
        rw [Finset.card_erase_of_mem (w₁.1.min'_mem hw₁), w₁.2]; omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (w₁.1.erase a).card)
      have ha_lt_y₀ : a < y₀ := lt_of_le_of_ne
        (w₁.1.min'_le y₀ (Finset.erase_subset _ _ hy₀)) (Finset.mem_erase.mp hy₀).1.symm
      have hy₀' : y₀ ∈ w₂.1.erase b := hm_eq ▸ hy₀
      have hab : a < b := lt_trans ha_lt_y₀ (lt_of_le_of_ne
        (w₂.1.le_max' y₀ (Finset.erase_subset _ _ hy₀')) (Finset.mem_erase.mp hy₀').1)
      have hb_notin : b ∉ w₁.1 := fun hb ↦ by
        by_cases hba : b = a
        · exact hab.ne hba.symm
        · exact Finset.notMem_erase b w₂.1 (hm_eq ▸ Finset.mem_erase.mpr ⟨hba, hb⟩)
      have ha_notin : a ∉ w₂.1 := fun ha ↦ by
        by_cases hab_eq : a = b
        · exact hab.ne hab_eq
        · exact Finset.notMem_erase a w₁.1 (hm_eq.symm ▸ Finset.mem_erase.mpr ⟨hab_eq, ha⟩)
      let z := w₁.1 ∪ w₂.1
      have hz_eq_b : z = insert b w₁.1 := by
        ext x; simp only [z, Finset.mem_union, Finset.mem_insert]; constructor
        · rintro (hx | hx)
          · exact Or.inr hx
          · by_cases hxb : x = b
            · exact Or.inl hxb
            · exact Or.inr (Finset.erase_subset a w₁.1
                (hm_eq ▸ Finset.mem_erase.mpr ⟨hxb, hx⟩))
        · rintro (rfl | hx) <;> [exact Or.inr (w₂.1.max'_mem hw₂); exact Or.inl hx]
      have hz_eq_a : z = insert a w₂.1 := by
        ext x; simp only [z, Finset.mem_union, Finset.mem_insert]; constructor
        · rintro (hx | hx)
          · by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr (Finset.erase_subset b w₂.1
                (hm_eq.symm ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩))
          · exact Or.inr hx
        · rintro (rfl | hx) <;> [exact Or.inl (w₁.1.min'_mem hw₁); exact Or.inr hx]
      have hz : z.Nonempty := ⟨a, hz_eq_a ▸ Finset.mem_insert_self a w₂.1⟩
      have hz_card : z.card = l + 2 := by
        rw [hz_eq_b, Finset.card_insert_of_notMem hb_notin, w₁.2]
      have hz_max : z.max' hz = b :=
        (Finset.max'_eq_iff z hz b).mpr ⟨hz_eq_b ▸ Finset.mem_insert_self b w₁.1, fun x hx ↦ by
          rw [hz_eq_b, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · by_cases hxa : x = a
            · exact hxa ▸ hab.le
            · exact w₂.1.le_max' x
                (Finset.erase_subset b w₂.1 (hm_eq ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩))⟩
      have hz_min : z.min' hz = a :=
        (Finset.min'_eq_iff z hz a).mpr ⟨hz_eq_a ▸ Finset.mem_insert_self a w₂.1, fun x hx ↦ by
          rw [hz_eq_a, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · by_cases hxb : x = b
            · exact hxb ▸ hab.le
            · exact w₁.1.min'_le x
                (Finset.erase_subset a w₁.1 (hm_eq.symm ▸ Finset.mem_erase.mpr ⟨hxb, hx⟩))⟩
      refine ⟨by omega, z, hz, hz_card, ?_, ?_⟩
      · rw [hz_max, hz_eq_b, Finset.erase_insert hb_notin]
      · rw [hz_min, hz_eq_a, Finset.erase_insert ha_notin]
    · rintro ⟨_, z, hz, hzcard, hz₁, hz₂⟩
      have hz_lt : z.min' hz < z.max' hz := z.min'_lt_max'_of_card (by omega)
      have hmin_eq : w₁.1.min' hw₁ = z.min' hz := (Finset.min'_eq_iff w₁.1 hw₁ _).mpr
        ⟨by rw [← hz₁]; exact Finset.mem_erase.mpr ⟨hz_lt.ne, z.min'_mem hz⟩,
          fun x hx ↦ by rw [← hz₁] at hx; exact z.min'_le x (Finset.erase_subset _ _ hx)⟩
      have hmax_eq : w₂.1.max' hw₂ = z.max' hz := (Finset.max'_eq_iff w₂.1 hw₂ _).mpr
        ⟨by rw [← hz₂]; exact Finset.mem_erase.mpr ⟨hz_lt.ne', z.max'_mem hz⟩,
          fun x hx ↦ by rw [← hz₂] at hx; exact z.le_max' x (Finset.erase_subset _ _ hx)⟩
      change eraseMin w₁ = eraseMax w₂
      apply Subtype.ext; dsimp only [eraseMin, eraseMax]
      rw [hmin_eq, hmax_eq, ← hz₁, ← hz₂]
      ext x; simp only [Finset.mem_erase]; exact and_left_comm

/-- First coordinate evaluation of `Digraph.shiftDigraphSuccIsoLineDigraph`. -/
@[simp, grind =]
theorem shiftDigraphSuccIsoLineDigraph_apply_fst (N l : ℕ) (hl : 1 ≤ l)
    (w : {s : Finset (Fin N) // s.card = l + 1}) :
    (shiftDigraphSuccIsoLineDigraph N l hl w).1.1.1 =
      w.1.erase (w.1.max' (Finset.card_pos.mp (by omega))) := by rfl

/-- Second coordinate evaluation of `Digraph.shiftDigraphSuccIsoLineDigraph`. -/
@[simp, grind =]
theorem shiftDigraphSuccIsoLineDigraph_apply_snd (N l : ℕ) (hl : 1 ≤ l)
    (w : {s : Finset (Fin N) // s.card = l + 1}) :
    (shiftDigraphSuccIsoLineDigraph N l hl w).1.2.1 =
      w.1.erase (w.1.min' (Finset.card_pos.mp (by omega))) := by rfl

/-- Evaluation of `(Digraph.shiftDigraphSuccIsoLineDigraph).symm` on an arc. -/
@[simp, grind =]
theorem shiftDigraphSuccIsoLineDigraph_symm_apply (N l : ℕ) (hl : 1 ≤ l)
    (e : (shiftDigraph N l).arcSet) :
    ((shiftDigraphSuccIsoLineDigraph N l hl).symm e).1 = e.1.1.1 ∪ e.1.2.1 := by rfl

/-- For `1 ≤ h`, deleting the maximum element yields a digraph homomorphism
`Digraph.shiftDigraph N (h + 1) → Digraph.shiftDigraph N h`. -/
def shiftDigraphDropMaxHom (N h : ℕ) (hh : 1 ≤ h) :
    (shiftDigraph N (h + 1)).Hom (shiftDigraph N h) where
  toFun := eraseMax
  map_rel' := by
    intro w₁ w₂ hadj
    have hline := (shiftDigraphSuccIsoLineDigraph N h hh).map_rel_iff.mpr hadj
    rw [arcLineDigraph_adj] at hline
    have heq : eraseMin w₁ = eraseMax w₂ := hline
    rw [← heq]
    exact ⟨hh, w₁.1, Finset.card_pos.mp (by omega), w₁.2, rfl, rfl⟩

/-- Evaluation of `Digraph.shiftDigraphDropMaxHom` on a vertex. -/
@[simp, grind =]
theorem shiftDigraphDropMaxHom_apply (N h : ℕ) (hh : 1 ≤ h)
    (w : {s : Finset (Fin N) // s.card = h + 1}) :
    (shiftDigraphDropMaxHom N h hh w).1 =
      w.1.erase (w.1.max' (Finset.card_pos.mp (by omega))) := by rfl

private theorem shiftDigraph_map_adj_iff {N N' : ℕ} (hNN' : N ≤ N') (l : ℕ)
    (u v : {s : Finset (Fin N) // s.card = l}) :
    (shiftDigraph N' l).Adj
        ⟨u.1.map (Fin.castLEEmb hNN'), by rw [Finset.card_map, u.2]⟩
        ⟨v.1.map (Fin.castLEEmb hNN'), by rw [Finset.card_map, v.2]⟩ ↔
      (shiftDigraph N l).Adj u v := by
  rw [shiftDigraph_adj_iff_orderEmbOfFin, shiftDigraph_adj_iff_orderEmbOfFin]
  have hmap_emb : ∀ (s : {s : Finset (Fin N) // s.card = l}) (i : Fin l),
      (s.1.map (Fin.castLEEmb hNN')).orderEmbOfFin (by rw [Finset.card_map, s.2]) i =
        Fin.castLE hNN' (s.1.orderEmbOfFin s.2 i) := fun s i ↦ by
    have hunique := Finset.orderEmbOfFin_unique
      (s := s.1.map (Fin.castLEEmb hNN')) (by rw [Finset.card_map, s.2])
      (fun j ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem s.1 s.2 j, rfl⟩)
      (fun _ _ hab ↦ Fin.lt_def.mpr ((s.1.orderEmbOfFin s.2).strictMono hab))
    exact (congrFun hunique i).symm
  constructor <;> rintro ⟨h0, hfirst, hshift⟩ <;> refine ⟨h0, ?_, fun i ↦ ?_⟩
  · rw [hmap_emb, hmap_emb] at hfirst; exact Fin.lt_def.mp hfirst
  · have := hshift i; dsimp only at this; rw [hmap_emb, hmap_emb] at this
    exact Fin.castLE_injective hNN' this
  · rw [hmap_emb, hmap_emb]; exact Fin.lt_def.mpr hfirst
  · rw [hmap_emb, hmap_emb]; exact congrArg (Fin.castLE hNN') (hshift i)

/-- Monotonicity embedding `Digraph.shiftDigraph N l ↪ Digraph.shiftDigraph N' l`
when `N ≤ N'`. -/
def shiftDigraphMonoEmb {N N' : ℕ} (hNN' : N ≤ N') (l : ℕ) :
    (shiftDigraph N l).Embedding (shiftDigraph N' l) where
  toFun u := ⟨u.1.map (Fin.castLEEmb hNN'), by rw [Finset.card_map, u.2]⟩
  inj' := fun _ _ heq ↦ Subtype.ext (Finset.map_inj.mp (Subtype.ext_iff.mp heq))
  map_rel_iff' := fun {u v} ↦ shiftDigraph_map_adj_iff hNN' l u v

/-- Evaluation of `Digraph.shiftDigraphMonoEmb` on a vertex. -/
@[simp, grind =]
theorem shiftDigraphMonoEmb_apply {N N' : ℕ} (hNN' : N ≤ N') (l : ℕ)
    (u : {s : Finset (Fin N) // s.card = l}) :
    (shiftDigraphMonoEmb hNN' l u).1 = u.1.map (Fin.castLEEmb hNN') := by
  simp [shiftDigraphMonoEmb]; rfl

end ShiftDigraphBasic

end Digraph

namespace SimpleGraph

section ShiftGraphBasic

private def isoToSimpleGraphInclusive {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv,
      ne_eq, φ.injective.eq_iff, φ.map_rel_iff]

/-- The finite shift graph `SimpleGraph.finsetShiftGraph N l`, defined as the inclusive underlying
simple graph of `Digraph.shiftDigraph N l`. -/
def finsetShiftGraph (N l : ℕ) : SimpleGraph {s : Finset (Fin N) // s.card = l} :=
  (Digraph.shiftDigraph N l).toSimpleGraphInclusive

/-- Definitional unfolding of `SimpleGraph.finsetShiftGraph`. -/
theorem finsetShiftGraph_def (N l : ℕ) :
    finsetShiftGraph N l = (Digraph.shiftDigraph N l).toSimpleGraphInclusive := by rfl

/-- Adjacency characterization for `SimpleGraph.finsetShiftGraph`. -/
@[simp, grind =]
theorem finsetShiftGraph_adj_iff (N l : ℕ) (u v : {s : Finset (Fin N) // s.card = l}) :
    (finsetShiftGraph N l).Adj u v ↔
      (Digraph.shiftDigraph N l).Adj u v ∨ (Digraph.shiftDigraph N l).Adj v u := by
  rw [finsetShiftGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  rcases h with h | h <;> exact (Digraph.isLoopless_shiftDigraph N l).not_adj_self _ h

/-- Ordered-enumeration adjacency characterization for `SimpleGraph.finsetShiftGraph`. -/
theorem finsetShiftGraph_adj_iff_orderEmbOfFin (N l : ℕ)
    (u v : {s : Finset (Fin N) // s.card = l}) :
    (finsetShiftGraph N l).Adj u v ↔
      (∃ h0 : 0 < l,
        u.1.orderEmbOfFin u.2 ⟨0, h0⟩ < v.1.orderEmbOfFin v.2 ⟨0, h0⟩ ∧
          ∀ i : Fin (l - 1),
            u.1.orderEmbOfFin u.2 ⟨i.1 + 1, by omega⟩ =
              v.1.orderEmbOfFin v.2 ⟨i.1, by omega⟩) ∨
      (∃ h0 : 0 < l,
        v.1.orderEmbOfFin v.2 ⟨0, h0⟩ < u.1.orderEmbOfFin u.2 ⟨0, h0⟩ ∧
          ∀ i : Fin (l - 1),
            v.1.orderEmbOfFin v.2 ⟨i.1 + 1, by omega⟩ =
              u.1.orderEmbOfFin u.2 ⟨i.1, by omega⟩) := by
  rw [finsetShiftGraph_adj_iff, Digraph.shiftDigraph_adj_iff_orderEmbOfFin,
    Digraph.shiftDigraph_adj_iff_orderEmbOfFin]

/-- At `l = 0`, `SimpleGraph.finsetShiftGraph N 0` is the empty graph `⊥`. -/
@[simp]
theorem finsetShiftGraph_zero (N : ℕ) : finsetShiftGraph N 0 = ⊥ := by
  ext u v; simp

/-- At `l = 1`, `SimpleGraph.finsetShiftGraph N 1` is isomorphic to the complete graph `⊤`
on `Fin N`. -/
def finsetShiftGraphOneIsoTop (N : ℕ) :
    finsetShiftGraph N 1 ≃g (⊤ : SimpleGraph (Fin N)) where
  toFun u := u.1.min' (Finset.card_pos.mp (by omega))
  invFun x := ⟨{x}, Finset.card_singleton x⟩
  left_inv u := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2
    exact Subtype.ext (by simp [ha])
  right_inv x := by simp
  map_rel_iff' := by
    intro u v
    have hu : u.1.min' (Finset.card_pos.mp (by omega)) = u.1.orderEmbOfFin u.2 0 :=
      (Finset.orderEmbOfFin_zero u.2 Nat.zero_lt_one).symm
    have hv : v.1.min' (Finset.card_pos.mp (by omega)) = v.1.orderEmbOfFin v.2 0 :=
      (Finset.orderEmbOfFin_zero v.2 Nat.zero_lt_one).symm
    change (⊤ : SimpleGraph (Fin N)).Adj
        (u.1.min' (Finset.card_pos.mp (by omega)))
        (v.1.min' (Finset.card_pos.mp (by omega))) ↔
      (finsetShiftGraph N 1).Adj u v
    rw [hu, hv, SimpleGraph.top_adj, finsetShiftGraph_adj_iff_orderEmbOfFin]
    simp only [Nat.zero_lt_one, Fin.zero_eta, exists_true_left]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, fun i ↦ Fin.elim0 i⟩
      · exact Or.inr ⟨h, fun i ↦ Fin.elim0 i⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h.ne; exact h.ne']

/-- Evaluation of `SimpleGraph.finsetShiftGraphOneIsoTop` on a singleton vertex. -/
@[simp, grind =]
theorem finsetShiftGraphOneIsoTop_apply (N : ℕ) (u : {s : Finset (Fin N) // s.card = 1}) :
    finsetShiftGraphOneIsoTop N u = u.1.min' (Finset.card_pos.mp (by omega)) := by rfl

/-- Evaluation of `(SimpleGraph.finsetShiftGraphOneIsoTop).symm` on `Fin N`. -/
@[simp, grind =]
theorem finsetShiftGraphOneIsoTop_symm_apply (N : ℕ) (x : Fin N) :
    ((finsetShiftGraphOneIsoTop N).symm x).1 = {x} := by rfl

/-- The chromatic number of `SimpleGraph.finsetShiftGraph N 1` equals `N`. -/
theorem chromaticNumber_finsetShiftGraph_one (N : ℕ) :
    (finsetShiftGraph N 1).chromaticNumber = N := by
  have h1 : (finsetShiftGraph N 1).chromaticNumber ≤ (⊤ : SimpleGraph (Fin N)).chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom (finsetShiftGraphOneIsoTop N).toHom
  have h2 : (⊤ : SimpleGraph (Fin N)).chromaticNumber ≤ (finsetShiftGraph N 1).chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom (finsetShiftGraphOneIsoTop N).symm.toHom
  rw [le_antisymm h1 h2, SimpleGraph.chromaticNumber_top, Fintype.card_fin]

/-- Simple-graph isomorphism between `SimpleGraph.finsetShiftGraph N (l + 1)` and the inclusive
underlying graph of `(Digraph.shiftDigraph N l).arcLineDigraph`, for `1 ≤ l`. -/
def finsetShiftGraphSuccIsoLineDigraph (N l : ℕ) (hl : 1 ≤ l) :
    finsetShiftGraph N (l + 1) ≃g
      (Digraph.shiftDigraph N l).arcLineDigraph.toSimpleGraphInclusive :=
  isoToSimpleGraphInclusive (Digraph.shiftDigraphSuccIsoLineDigraph N l hl)

/-- Simple-graph homomorphism `finsetShiftGraph N (h + 1) →g finsetShiftGraph N h` induced by
deleting the maximum element, for `1 ≤ h`. -/
def finsetShiftGraphDropMaxHom (N h : ℕ) (hh : 1 ≤ h) :
    finsetShiftGraph N (h + 1) →g finsetShiftGraph N h :=
  (Digraph.shiftDigraphDropMaxHom N h hh).toSimpleGraphInclusive
    (Digraph.isLoopless_shiftDigraph N h)

/-- Monotonicity embedding `finsetShiftGraph N l ↪g finsetShiftGraph N' l` when `N ≤ N'`. -/
def finsetShiftGraphMonoEmb {N N' : ℕ} (hNN' : N ≤ N') (l : ℕ) :
    finsetShiftGraph N l ↪g finsetShiftGraph N' l where
  toEmbedding := (Digraph.shiftDigraphMonoEmb hNN' l).toEmbedding
  map_rel_iff' := by
    intro u v
    simp only [finsetShiftGraph_adj_iff, RelEmbedding.coe_toEmbedding]
    rw [(Digraph.shiftDigraphMonoEmb hNN' l).map_rel_iff,
      (Digraph.shiftDigraphMonoEmb hNN' l).map_rel_iff]

/-- If `N ≤ N'` and `finsetShiftGraph N' l` is `c`-colorable, then `finsetShiftGraph N l` is
`c`-colorable. -/
theorem finsetShiftGraph_colorable_mono_left {N N' l c : ℕ} (hNN' : N ≤ N')
    (hc : (finsetShiftGraph N' l).Colorable c) : (finsetShiftGraph N l).Colorable c :=
  hc.of_hom (finsetShiftGraphMonoEmb hNN' l).toHom

/-- Single-step colorability transfer from `finsetShiftGraph N h` to `finsetShiftGraph N (h + 1)`
for `1 ≤ h`. -/
theorem finsetShiftGraph_colorable_succ {N h c : ℕ} (hh : 1 ≤ h)
    (hc : (finsetShiftGraph N h).Colorable c) : (finsetShiftGraph N (h + 1)).Colorable c :=
  hc.of_hom (finsetShiftGraphDropMaxHom N h hh)

/-- Colorability transfers upward in `l`: if `1 ≤ h ≤ l` and `finsetShiftGraph N h` is
`c`-colorable, then `finsetShiftGraph N l` is `c`-colorable. -/
theorem finsetShiftGraph_colorable_mono_right {N h l c : ℕ} (hh : 1 ≤ h) (hhl : h ≤ l)
    (hc : (finsetShiftGraph N h).Colorable c) : (finsetShiftGraph N l).Colorable c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hhl
  clear hhl
  induction d with
  | zero => exact hc
  | succ d ih => rw [← Nat.add_assoc]; exact finsetShiftGraph_colorable_succ (by omega) ih

/-- Chromatic number monotonicity in `l`: for `1 ≤ h ≤ l`,
`(finsetShiftGraph N l).chromaticNumber ≤ (finsetShiftGraph N h).chromaticNumber`. -/
theorem finsetShiftGraph_chromaticNumber_mono_right {N h l : ℕ} (hh : 1 ≤ h) (hhl : h ≤ l) :
    (finsetShiftGraph N l).chromaticNumber ≤ (finsetShiftGraph N h).chromaticNumber := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hhl
  clear hhl
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (SimpleGraph.chromaticNumber_mono_of_hom
      (finsetShiftGraphDropMaxHom N (h + d) (by omega))).trans ih

end ShiftGraphBasic

section StepDownAndBinaryColoring

private theorem exists_lt_testBit_ne {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hne : x ≠ y) :
    ∃ i ∈ Finset.range k, x.testBit i ≠ y.testBit i := by
  by_contra h
  push Not at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i (Finset.mem_range.mpr hi)
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy hle)]

private def msbDiffBit {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hne : x ≠ y) : Fin k :=
  let S := (Finset.range k).filter fun i ↦ x.testBit i ≠ y.testBit i
  have hS : S.Nonempty := by
    obtain ⟨i, hi_mem, hi_ne⟩ := exists_lt_testBit_ne hx hy hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi_mem, hi_ne⟩⟩
  ⟨S.max' hS, Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem hS)).1⟩

private theorem msbDiffBit_spec {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hlt : x < y) :
    x.testBit (msbDiffBit hx hy hlt.ne).1 = false ∧
      y.testBit (msbDiffBit hx hy hlt.ne).1 = true := by
  let S := (Finset.range k).filter fun i ↦ x.testBit i ≠ y.testBit i
  have hS : S.Nonempty := by
    obtain ⟨i, hi_mem, hi_ne⟩ := exists_lt_testBit_ne hx hy hlt.ne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi_mem, hi_ne⟩⟩
  set i := S.max' hS
  have hi_ne : x.testBit i ≠ y.testBit i := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hhi : ∀ j, i < j → x.testBit j = y.testBit j := fun j hj ↦ by
    by_cases hjk : j < k
    · by_contra hdiff
      exact absurd (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hdiff⟩))
        (not_le_of_gt hj)
    · have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hjk)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hle),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy hle)]
  change x.testBit i = false ∧ y.testBit i = true
  rcases hxb : x.testBit i with _ | _ <;> rcases hyb : y.testBit i with _ | _
  · exact absurd (hxb.trans hyb.symm) hi_ne
  · exact ⟨rfl, rfl⟩
  · exact False.elim (lt_asymm hlt (Nat.lt_of_testBit i hyb hxb fun j hj ↦ (hhi j hj).symm))
  · exact absurd (hxb.trans hyb.symm) hi_ne

/-- Explicit computable `Fin k`-coloring of `SimpleGraph.finsetShiftGraph N 2` for `N ≤ 2 ^ k`,
assigning each `2`-element subset `{x < y}` the most significant bit index `i < k` where the
binary expansions of `x` and `y` differ. -/
def finsetShiftGraphTwoColoringOfLeTwoPow {N k : ℕ} (hN : N ≤ 2 ^ k) :
    (finsetShiftGraph N 2).Coloring (Fin k) :=
  let colorFn (u : {s : Finset (Fin N) // s.card = 2}) : Fin k :=
    let x := u.1.orderEmbOfFin u.2 0
    let y := u.1.orderEmbOfFin u.2 1
    have hxy : x < y := (u.1.orderEmbOfFin u.2).strictMono (by decide)
    msbDiffBit (lt_of_lt_of_le x.2 hN) (lt_of_lt_of_le y.2 hN) (Fin.val_ne_of_ne hxy.ne)
  have hdir : ∀ {u v : {s : Finset (Fin N) // s.card = 2}},
      (Digraph.shiftDigraph N 2).Adj u v → colorFn u ≠ colorFn v := by
    intro u v huv heq
    obtain ⟨_, _, hshift⟩ := (Digraph.shiftDigraph_adj_iff_orderEmbOfFin N 2 u v).mp huv
    have huv_eq : u.1.orderEmbOfFin u.2 1 = v.1.orderEmbOfFin v.2 0 := hshift 0
    have hspec_u := msbDiffBit_spec (lt_of_lt_of_le (u.1.orderEmbOfFin u.2 0).2 hN)
      (lt_of_lt_of_le (u.1.orderEmbOfFin u.2 1).2 hN)
      ((u.1.orderEmbOfFin u.2).strictMono (by decide : (0 : Fin 2) < 1))
    have hspec_v := msbDiffBit_spec (lt_of_lt_of_le (v.1.orderEmbOfFin v.2 0).2 hN)
      (lt_of_lt_of_le (v.1.orderEmbOfFin v.2 1).2 hN)
      ((v.1.orderEmbOfFin v.2).strictMono (by decide : (0 : Fin 2) < 1))
    have hbit_u : (u.1.orderEmbOfFin u.2 1).val.testBit (colorFn u).1 = true := hspec_u.2
    have hbit_v : (v.1.orderEmbOfFin v.2 0).val.testBit (colorFn v).1 = false := hspec_v.1
    rw [← huv_eq, ← congrArg Fin.val heq] at hbit_v
    exact Bool.false_ne_true (hbit_v.symm.trans hbit_u)
  SimpleGraph.Coloring.mk colorFn fun {u v} hadj ↦ by
    rcases (finsetShiftGraph_adj_iff N 2 u v).mp hadj with h | h
    · exact hdir h
    · exact (hdir h).symm

/-- For `N ≤ 2 ^ k`, `SimpleGraph.finsetShiftGraph N 2` is `k`-colorable. -/
theorem finsetShiftGraph_two_colorable_of_le_two_pow {N k : ℕ} (hN : N ≤ 2 ^ k) :
    (finsetShiftGraph N 2).Colorable k :=
  ⟨finsetShiftGraphTwoColoringOfLeTwoPow hN⟩

/-- Binary step-down coloring on shift graphs: for `1 ≤ h`, any `Fin (2 ^ s)`-coloring of
`SimpleGraph.finsetShiftGraph N h` explicitly induces a `Fin (2 * s)`-coloring of
`SimpleGraph.finsetShiftGraph N (h + 1)`. -/
def finsetShiftGraphColoringTwoMulOfTwoPow {N h s : ℕ} (hh : 1 ≤ h)
    (C : (finsetShiftGraph N h).Coloring (Fin (2 ^ s))) :
    (finsetShiftGraph N (h + 1)).Coloring (Fin (2 * s)) :=
  (Digraph.lineDigraphColoringOfTwoPow (Digraph.isLoopless_shiftDigraph N h) C).comap
    (finsetShiftGraphSuccIsoLineDigraph N h hh).toHom

/-- Binary step-down colorability for shift graphs: for `1 ≤ h`, if
`SimpleGraph.finsetShiftGraph N h` is `(2 ^ s)`-colorable, then
`SimpleGraph.finsetShiftGraph N (h + 1)` is `(2 * s)`-colorable. -/
theorem finsetShiftGraph_colorable_two_mul_of_two_pow {N h s : ℕ} (hh : 1 ≤ h)
    (hc : (finsetShiftGraph N h).Colorable (2 ^ s)) :
    (finsetShiftGraph N (h + 1)).Colorable (2 * s) :=
  (Digraph.colorable_lineDigraph_two_mul_of_two_pow
    (Digraph.isLoopless_shiftDigraph N h) hc).of_hom
    (finsetShiftGraphSuccIsoLineDigraph N h hh).toHom

/-- Harner–Entringer / Erdős–Hajnal step-down for shift graphs: for `1 ≤ h`, if
`SimpleGraph.finsetShiftGraph N h` is `k.choose (k / 2)`-colorable, then
`SimpleGraph.finsetShiftGraph N (h + 1)` is `k`-colorable. -/
theorem finsetShiftGraph_colorable_of_choose {N h k : ℕ} (hh : 1 ≤ h)
    (hc : (finsetShiftGraph N h).Colorable (k.choose (k / 2))) :
    (finsetShiftGraph N (h + 1)).Colorable k :=
  (Digraph.colorable_lineDigraph_of_choose
    (Digraph.isLoopless_shiftDigraph N h) hc).of_hom
    (finsetShiftGraphSuccIsoLineDigraph N h hh).toHom

/-- Even-arity binomial step-down on shift graphs: for `1 ≤ h`, if
`SimpleGraph.finsetShiftGraph N h` is `(2 * s).choose s`-colorable, then
`SimpleGraph.finsetShiftGraph N (h + 1)` is `(2 * s)`-colorable. -/
theorem finsetShiftGraph_colorable_of_choose_two_mul {N h s : ℕ} (hh : 1 ≤ h)
    (hc : (finsetShiftGraph N h).Colorable ((2 * s).choose s)) :
    (finsetShiftGraph N (h + 1)).Colorable (2 * s) := by
  have hdiv : (2 * s) / 2 = s := Nat.mul_div_right s (by decide)
  rw [show (2 * s).choose s = (2 * s).choose ((2 * s) / 2) by rw [hdiv]] at hc
  exact finsetShiftGraph_colorable_of_choose hh hc

private def doubleShiftToLineDigraphHom (N h : ℕ) (hh : 1 ≤ h) :
    finsetShiftGraph N (h + 2) →g
      (Digraph.shiftDigraph N h).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive :=
  let φ₁ :=
    (Digraph.shiftDigraphSuccIsoLineDigraph N (h + 1) (by omega)).toRelEmbedding.toRelHom
  let φ₂ :=
    (Digraph.shiftDigraphSuccIsoLineDigraph N h hh).lineDigraph.toRelEmbedding.toRelHom
  Digraph.Hom.toSimpleGraphInclusive (φ₂.comp φ₁)
    (Digraph.isLoopless_shiftDigraph N h).lineDigraph.lineDigraph

/-- Two-step Poljak–Schmerl coloring on shift graphs: for `1 ≤ h`, any `Fin 4`-coloring of
`SimpleGraph.finsetShiftGraph N h` explicitly induces a `Fin 3`-coloring of
`SimpleGraph.finsetShiftGraph N (h + 2)`. -/
def finsetShiftGraphColoringThreeOfFour {N h : ℕ} (hh : 1 ≤ h)
    (C : (finsetShiftGraph N h).Coloring (Fin 4)) :
    (finsetShiftGraph N (h + 2)).Coloring (Fin 3) :=
  (Digraph.doubleLineDigraphColoringOfFourColoring (Digraph.isLoopless_shiftDigraph N h) C).comap
    (doubleShiftToLineDigraphHom N h hh)

/-- Two-step Poljak–Schmerl colorability for shift graphs: for `1 ≤ h`, if
`SimpleGraph.finsetShiftGraph N h` is `4`-colorable, then `SimpleGraph.finsetShiftGraph N (h + 2)`
is `3`-colorable. -/
theorem finsetShiftGraph_colorable_three_of_four {N h : ℕ} (hh : 1 ≤ h)
    (hc : (finsetShiftGraph N h).Colorable 4) :
    (finsetShiftGraph N (h + 2)).Colorable 3 :=
  (Digraph.colorable_doubleLineDigraph_three_of_four
    (Digraph.isLoopless_shiftDigraph N h) hc).of_hom
    (doubleShiftToLineDigraphHom N h hh)

end StepDownAndBinaryColoring

end SimpleGraph

namespace Nat

section OverlineExpTowerTwo

/-- Modified base-`2` exponential tower `overline_tw_i(x)`:
`overlineExpTowerTwo 0 x = x`, `overlineExpTowerTwo 1 x = 2 * x`, and
`overlineExpTowerTwo (i + 2) x = 2 ^ (overlineExpTowerTwo (i + 1) x / 2)`. -/
def overlineExpTowerTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | 1, x => 2 * x
  | i + 2, x => 2 ^ (overlineExpTowerTwo (i + 1) x / 2)

/-- Definitional unfolding of `Nat.overlineExpTowerTwo`. -/
theorem overlineExpTowerTwo_def (i x : ℕ) :
    overlineExpTowerTwo i x =
      match i with
      | 0 => x
      | 1 => 2 * x
      | i + 2 => 2 ^ (overlineExpTowerTwo (i + 1) x / 2) := by
  rcases i with _ | _ | i <;> rfl

/-- Base case `Nat.overlineExpTowerTwo 0 x = x`. -/
@[simp, grind =]
theorem overlineExpTowerTwo_zero (x : ℕ) : overlineExpTowerTwo 0 x = x := by rfl

/-- Level-`1` value `Nat.overlineExpTowerTwo 1 x = 2 * x`. -/
@[simp, grind =]
theorem overlineExpTowerTwo_one (x : ℕ) : overlineExpTowerTwo 1 x = 2 * x := by rfl

/-- Double-successor recurrence `Nat.overlineExpTowerTwo (i + 2) x`. -/
@[simp, grind =]
theorem overlineExpTowerTwo_succ_succ (i x : ℕ) :
    overlineExpTowerTwo (i + 2) x = 2 ^ (overlineExpTowerTwo (i + 1) x / 2) := by rfl

/-- Single-successor recurrence for `1 ≤ i`. -/
theorem overlineExpTowerTwo_succ_of_one_le {i : ℕ} (hi : 1 ≤ i) (x : ℕ) :
    overlineExpTowerTwo (i + 1) x = 2 ^ (overlineExpTowerTwo i x / 2) := by
  rcases i with _ | i
  · omega
  · rfl

/-- For `1 ≤ i` and `1 ≤ x`, `Nat.overlineExpTowerTwo i x` is at least `2`. -/
theorem two_le_overlineExpTowerTwo {i x : ℕ} (hi : 1 ≤ i) (hx : 1 ≤ x) :
    2 ≤ overlineExpTowerTwo i x := by
  rcases i with _ | i
  · omega
  · induction i with
    | zero => rw [overlineExpTowerTwo_one]; omega
    | succ i ih =>
      have hdiv : 1 ≤ overlineExpTowerTwo (i + 1) x / 2 := Nat.div_pos (ih (by omega)) (by decide)
      rw [overlineExpTowerTwo_succ_succ]
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hdiv

/-- For `1 ≤ i` and `1 ≤ x`, `Nat.overlineExpTowerTwo i x` is an even natural number. -/
theorem even_overlineExpTowerTwo {i x : ℕ} (hi : 1 ≤ i) (hx : 1 ≤ x) :
    Even (overlineExpTowerTwo i x) := by
  rcases i with _ | i
  · omega
  · rcases i with _ | i
    · exact ⟨x, by rw [overlineExpTowerTwo_one]; omega⟩
    · have hge := two_le_overlineExpTowerTwo (i := i + 1) (by omega) hx
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hge (by decide)).ne'
      rw [overlineExpTowerTwo_succ_succ, hm, Nat.pow_succ']
      exact ⟨2 ^ m, by ring⟩

/-- Exact halving identity `2 * (overlineExpTowerTwo i x / 2) = overlineExpTowerTwo i x` for
`1 ≤ i` and `1 ≤ x`. -/
theorem two_mul_div_two_overlineExpTowerTwo {i x : ℕ} (hi : 1 ≤ i) (hx : 1 ≤ x) :
    2 * (overlineExpTowerTwo i x / 2) = overlineExpTowerTwo i x := by
  rcases even_overlineExpTowerTwo hi hx with ⟨k, hk⟩
  rw [hk]; omega

/-- Monotonicity of `Nat.overlineExpTowerTwo i` in its input argument. -/
theorem monotone_overlineExpTowerTwo (i : ℕ) : Monotone (overlineExpTowerTwo i) := by
  rcases i with _ | i
  · intro a b hab; rw [overlineExpTowerTwo_zero, overlineExpTowerTwo_zero]; exact hab
  · induction i with
    | zero => intro a b hab; rw [overlineExpTowerTwo_one, overlineExpTowerTwo_one]; omega
    | succ i ih =>
      intro a b hab
      simp only [overlineExpTowerTwo_succ_succ]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_div_right (ih hab))

private theorem two_le_iterExpTwo {d x : ℕ} (hx : 2 ≤ x) : 2 ≤ iterExpTwo d x := by
  induction d with
  | zero => rw [iterExpTwo_zero]; exact hx
  | succ d ih =>
    rw [iterExpTwo_succ]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ iterExpTwo d x)

/-- Comparison between `Nat.iterExpTwo` and `Nat.overlineExpTowerTwo`: for `1 ≤ i` and `2 ≤ x`,
`4 * iterExpTwo (i - 1) x ≤ overlineExpTowerTwo i (2 * x)`. -/
theorem four_mul_iterExpTwo_le_overlineExpTowerTwo {i x : ℕ} (hi : 1 ≤ i) (hx : 2 ≤ x) :
    4 * iterExpTwo (i - 1) x ≤ overlineExpTowerTwo i (2 * x) := by
  rcases i with _ | i
  · omega
  · induction i with
    | zero => simp [overlineExpTowerTwo_one]; omega
    | succ i ih =>
      have hIH := ih (by omega)
      simp only [Nat.add_sub_cancel] at hIH
      have hge2 : 2 ≤ iterExpTwo i x := two_le_iterExpTwo hx
      have hsucc : 4 * iterExpTwo (i + 1) x = 2 ^ (iterExpTwo i x + 2) := by
        rw [iterExpTwo_succ, Nat.pow_add]; ring
      rw [show (i + 1 + 1 - 1) = i + 1 by rfl, hsucc, overlineExpTowerTwo_succ_succ]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem iterExpTwo_pred_two_eq_expTowerTwo {i : ℕ} (hi : 1 ≤ i) :
    iterExpTwo (i - 1) 2 = expTowerTwo i := by
  rcases i with _ | i
  · omega
  · induction i with
    | zero => simp [expTowerTwo_succ, expTowerTwo_zero, iterExpTwo_zero]
    | succ i ih =>
      have h := ih (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw [show i + 1 + 1 - 1 = i + 1 by omega, iterExpTwo_succ, h]
      exact (expTowerTwo_succ (i + 1)).symm

/-- For all `1 ≤ i`, `4 * Nat.expTowerTwo i ≤ Nat.overlineExpTowerTwo i 4`. -/
theorem four_mul_expTowerTwo_le_overlineExpTowerTwo {i : ℕ} (hi : 1 ≤ i) :
    4 * expTowerTwo i ≤ overlineExpTowerTwo i 4 := by
  rw [← iterExpTwo_pred_two_eq_expTowerTwo hi]
  exact four_mul_iterExpTwo_le_overlineExpTowerTwo hi le_rfl

/-- Shifted comparison at base `6`: for `2 ≤ i`, `4 * Nat.expTowerTwo (i + 1) ≤
Nat.overlineExpTowerTwo i 6`. -/
theorem four_mul_expTowerTwo_succ_le_overlineExpTowerTwo_six {i : ℕ} (hi : 2 ≤ i) :
    4 * expTowerTwo (i + 1) ≤ overlineExpTowerTwo i 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero =>
    rw [Nat.add_zero, overlineExpTowerTwo_succ_succ, overlineExpTowerTwo_one]
    simp only [expTowerTwo_succ, expTowerTwo_zero]; norm_num
  | succ k ih =>
    have hIH := ih (by omega)
    have hge2 : 2 ≤ expTowerTwo (2 + k + 1) := by
      rw [← iterExpTwo_pred_two_eq_expTowerTwo (by omega)]
      exact two_le_iterExpTwo le_rfl
    have hsucc : 4 * expTowerTwo (2 + (k + 1) + 1) = 2 ^ (expTowerTwo (2 + k + 1) + 2) := by
      rw [show 2 + (k + 1) + 1 = (2 + k + 1) + 1 by omega, expTowerTwo_succ, Nat.pow_add]; ring
    rw [hsucc, show 2 + (k + 1) = (2 + k) + 1 by omega,
      overlineExpTowerTwo_succ_of_one_le (by omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

/-- For `7 ≤ l`, `4 * Nat.expTowerTwo (l - 3) ≤ 2 ^ Nat.overlineExpTowerTwo (l - 5) 6`. -/
theorem four_mul_expTowerTwo_le_two_pow_overlineExpTowerTwo_six {l : ℕ} (hl : 7 ≤ l) :
    4 * expTowerTwo (l - 3) ≤ 2 ^ overlineExpTowerTwo (l - 5) 6 := by
  have hsub : 4 * expTowerTwo (l - 4) ≤ overlineExpTowerTwo (l - 5) 6 := by
    rw [show l - 4 = (l - 5) + 1 by omega]
    exact four_mul_expTowerTwo_succ_le_overlineExpTowerTwo_six (by omega)
  have hpos : 1 ≤ expTowerTwo (l - 4) := by
    rw [← iterExpTwo_pred_two_eq_expTowerTwo (by omega)]
    exact le_trans (by decide) (two_le_iterExpTwo le_rfl)
  have hpow : 4 * expTowerTwo (l - 3) = 2 ^ (expTowerTwo (l - 4) + 2) := by
    rw [show l - 3 = (l - 4) + 1 by omega, expTowerTwo_succ, Nat.pow_add]; ring
  rw [hpow]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end OverlineExpTowerTwo

end Nat

namespace SimpleGraph

section ThreeColoringAndLowerBound

private def coloringFinCast {V : Type*} {G : SimpleGraph V} {a b : ℕ} (h : a = b)
    (C : G.Coloring (Fin a)) : G.Coloring (Fin b) :=
  SimpleGraph.Coloring.mk (fun v ↦ Fin.cast h (C v)) fun hadj heq ↦
    C.valid hadj (Fin.ext (by simpa using congrArg Fin.val heq))

private def finsetShiftGraphCastHom {N a b : ℕ} (h : a = b) :
    finsetShiftGraph N a →g finsetShiftGraph N b where
  toFun u := ⟨u.1, u.2.trans h⟩
  map_rel' := by
    intro u v huv
    simp only [finsetShiftGraph_adj_iff, Digraph.shiftDigraph_adj_iff] at huv ⊢
    rcases huv with h1 | h1
    · left; refine ⟨h ▸ h1.1, ?_⟩; obtain ⟨w, hw, hc, hu, hv⟩ := h1.2
      exact ⟨w, hw, h ▸ hc, hu, hv⟩
    · right; refine ⟨h ▸ h1.1, ?_⟩; obtain ⟨w, hw, hc, hv, hu⟩ := h1.2
      exact ⟨w, hw, h ▸ hc, hv, hu⟩

private def lineDigraphColoringOfSubsetFamily {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    {n k : ℕ} (f : Fin n → Finset (Fin k)) (hf_inj : Function.Injective f)
    (hf_card : ∀ i, (f i).card = k / 2)
    (C : D.toSimpleGraphInclusive.Coloring (Fin n)) :
    D.arcLineDigraph.toSimpleGraphInclusive.Coloring (Fin k) :=
  have hsdiff : ∀ e : D.arcSet, (f (C e.1.1) \ f (C e.1.2)).Nonempty := fun e ↦ by
    have hne_c : C e.1.1 ≠ C e.1.2 := C.valid (hD.toSimpleGraphInclusive_adj_of_adj e.2)
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne_c (hf_inj (Finset.eq_of_subset_of_card_le hsub (by rw [hf_card, hf_card])))
  let colorFn (e : D.arcSet) : Fin k := (f (C e.1.1) \ f (C e.1.2)).min' (hsdiff e)
  have hdir : ∀ {e₁ e₂ : D.arcSet}, e₁.1.2 = e₂.1.1 → colorFn e₁ ≠ colorFn e₂ := by
    intro e₁ e₂ hmatch hEq
    have hnotin : colorFn e₁ ∉ f (C e₁.1.2) :=
      (Finset.mem_sdiff.mp (Finset.min'_mem _ (hsdiff e₁))).2
    have hin : colorFn e₂ ∈ f (C e₂.1.1) :=
      (Finset.mem_sdiff.mp (Finset.min'_mem _ (hsdiff e₂))).1
    rw [← hmatch, ← hEq] at hin
    exact hnotin hin
  SimpleGraph.Coloring.mk colorFn fun {e₁ e₂} hadj ↦ by
    rcases (hD.lineDigraph_toSimpleGraphInclusive_adj e₁ e₂).mp hadj with h | h
    · exact hdir h
    · exact (hdir h).symm

private def fourChooseTwoList : List (Finset (Fin 4)) :=
  [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

private theorem fourChooseTwoList_nodup : fourChooseTwoList.Nodup := by decide

private theorem fourChooseTwoList_card : ∀ s ∈ fourChooseTwoList, s.card = 2 := by decide

private def finsetShiftGraphColoring_four_of_six {N h : ℕ} (hh : 1 ≤ h)
    (C : (finsetShiftGraph N h).Coloring (Fin 6)) :
    (finsetShiftGraph N (h + 1)).Coloring (Fin 4) :=
  (lineDigraphColoringOfSubsetFamily (Digraph.isLoopless_shiftDigraph N h)
    (fun i : Fin 6 ↦ fourChooseTwoList[i.1]'i.2)
    (fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff fourChooseTwoList_nodup).mp hij))
    (fun i ↦ fourChooseTwoList_card _ (List.getElem_mem i.2)) C).comap
    (finsetShiftGraphSuccIsoLineDigraph N h hh).toHom

private def sixChooseThreeList : List (Finset (Fin 6)) :=
  [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4},
   {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}]

private theorem sixChooseThreeList_nodup : sixChooseThreeList.Nodup := by decide

private theorem sixChooseThreeList_card : ∀ s ∈ sixChooseThreeList, s.card = 3 := by decide

private def finsetShiftGraphColoring_six_of_twelve {N h : ℕ} (hh : 1 ≤ h)
    (C : (finsetShiftGraph N h).Coloring (Fin 12)) :
    (finsetShiftGraph N (h + 1)).Coloring (Fin 6) :=
  (lineDigraphColoringOfSubsetFamily (Digraph.isLoopless_shiftDigraph N h)
    (fun i : Fin 12 ↦ sixChooseThreeList[i.1]'i.2)
    (fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff sixChooseThreeList_nodup).mp hij))
    (fun i ↦ sixChooseThreeList_card _ (List.getElem_mem i.2)) C).comap
    (finsetShiftGraphSuccIsoLineDigraph N h hh).toHom

private def finsetShiftGraphColoringTowerStep (N : ℕ) :
    ∀ (m h : ℕ), 1 ≤ h →
      (finsetShiftGraph N h).Coloring (Fin (Nat.overlineExpTowerTwo (m + 1) 6)) →
        (finsetShiftGraph N (h + m)).Coloring (Fin 12)
  | 0, _, _, C => C
  | m + 1, h, hh, C =>
    have hpow : Nat.overlineExpTowerTwo (m + 2) 6 =
        2 ^ (Nat.overlineExpTowerTwo (m + 1) 6 / 2) :=
      Nat.overlineExpTowerTwo_succ_succ m 6
    have hmul : 2 * (Nat.overlineExpTowerTwo (m + 1) 6 / 2) =
        Nat.overlineExpTowerTwo (m + 1) 6 :=
      Nat.two_mul_div_two_overlineExpTowerTwo (by omega) (by decide)
    let C1 := finsetShiftGraphColoringTwoMulOfTwoPow hh (coloringFinCast hpow C)
    (finsetShiftGraphColoringTowerStep N m (h + 1) (by omega) (coloringFinCast hmul C1)).comap
      (finsetShiftGraphCastHom (by omega))

/-- **Computable `3`-coloring of shift graphs**: for `4 ≤ l` and
`N ≤ 4 * Nat.expTowerTwo (l - 3)`, explicitly constructs a proper `Fin 3`-coloring of
`SimpleGraph.finsetShiftGraph N l`. -/
def finsetShiftGraphThreeColoring {l N : ℕ} (hl : 4 ≤ l) (hN : N ≤ 4 * Nat.expTowerTwo (l - 3)) :
    (finsetShiftGraph N l).Coloring (Fin 3) :=
  if hl4 : l = 4 then
    have hN' : N ≤ 2 ^ 3 := by subst hl4; simpa using hN
    let C3 := (finsetShiftGraphTwoColoringOfLeTwoPow hN').comap
      (finsetShiftGraphDropMaxHom N 2 (by decide))
    (C3.comap (finsetShiftGraphDropMaxHom N 3 (by decide))).comap (finsetShiftGraphCastHom hl4)
  else if hl5 : l = 5 then
    have hN' : N ≤ 2 ^ 4 := by subst hl5; simpa using hN
    let C4 := finsetShiftGraphColoringThreeOfFour (by decide)
      (finsetShiftGraphTwoColoringOfLeTwoPow hN')
    (C4.comap (finsetShiftGraphDropMaxHom N 4 (by decide))).comap (finsetShiftGraphCastHom hl5)
  else if hl6 : l = 6 then
    have hN' : N ≤ 2 ^ 6 := by subst hl6; simpa using hN
    let C3 := finsetShiftGraphColoring_four_of_six (by decide)
      (finsetShiftGraphTwoColoringOfLeTwoPow hN')
    let C5 := finsetShiftGraphColoringThreeOfFour (by decide) C3
    (C5.comap (finsetShiftGraphDropMaxHom N 5 (by decide))).comap (finsetShiftGraphCastHom hl6)
  else
    have hl7 : 7 ≤ l := by omega
    have hN' : N ≤ 2 ^ (Nat.overlineExpTowerTwo ((l - 6) + 1) 6) := by
      have h1 := Nat.four_mul_expTowerTwo_le_two_pow_overlineExpTowerTwo_six hl7
      rw [show l - 5 = (l - 6) + 1 by omega] at h1
      exact hN.trans h1
    let C_sub4 :=
      (finsetShiftGraphColoringTowerStep N (l - 6) 2 (by decide)
        (finsetShiftGraphTwoColoringOfLeTwoPow hN')).comap
        (finsetShiftGraphCastHom (by omega : l - 4 = 2 + (l - 6)))
    let C_sub3 := finsetShiftGraphColoring_six_of_twelve (by omega) C_sub4
    let C_sub2 := finsetShiftGraphColoring_four_of_six (by omega) C_sub3
    (finsetShiftGraphColoringThreeOfFour (by omega) C_sub2).comap
      (finsetShiftGraphCastHom (by omega : l = (l - 4) + 1 + 1 + 2))

private theorem finsetShiftGraph_colorable_tower_step (N : ℕ) :
    ∀ (m h : ℕ), 1 ≤ h →
      (finsetShiftGraph N h).Colorable (Nat.overlineExpTowerTwo (m + 1) 6) →
        (finsetShiftGraph N (h + m)).Colorable 12
  | 0, _, _, hc => hc
  | m + 1, h, hh, hc => by
    rw [Nat.overlineExpTowerTwo_succ_succ] at hc
    have hstep := finsetShiftGraph_colorable_two_mul_of_two_pow hh hc
    rw [Nat.two_mul_div_two_overlineExpTowerTwo (by omega) (by decide)] at hstep
    rw [show h + (m + 1) = (h + 1) + m by omega]
    exact finsetShiftGraph_colorable_tower_step N m (h + 1) (by omega) hstep

/-- **Upper bound on shift graph chromatic number**: if `4 ≤ l` and
`N ≤ 4 * Nat.expTowerTwo (l - 3)`, then `SimpleGraph.finsetShiftGraph N l` is `3`-colorable. -/
theorem finsetShiftGraph_colorable_three {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ 4 * Nat.expTowerTwo (l - 3)) :
    (finsetShiftGraph N l).Colorable 3 := by
  by_cases hl4 : l = 4
  · subst hl4
    have hN' : N ≤ 2 ^ 3 := by simpa using hN
    exact finsetShiftGraph_colorable_mono_right (by decide) (by decide)
      (finsetShiftGraph_two_colorable_of_le_two_pow hN')
  · by_cases hl5 : l = 5
    · subst hl5
      have hN' : N ≤ 2 ^ 4 := by simpa using hN
      exact finsetShiftGraph_colorable_succ (by decide)
        (finsetShiftGraph_colorable_three_of_four (by decide)
          (finsetShiftGraph_two_colorable_of_le_two_pow hN'))
    · by_cases hl6 : l = 6
      · subst hl6
        have hN' : N ≤ 2 ^ 6 := by simpa using hN
        have h3 := finsetShiftGraph_colorable_of_choose (h := 2) (k := 4) (by decide)
          ((finsetShiftGraph_two_colorable_of_le_two_pow hN').mono (by decide))
        exact finsetShiftGraph_colorable_succ (by decide)
          (finsetShiftGraph_colorable_three_of_four (by decide) h3)
      · have hl7 : 7 ≤ l := by omega
        have hN' : N ≤ 2 ^ (Nat.overlineExpTowerTwo ((l - 6) + 1) 6) := by
          have h1 := Nat.four_mul_expTowerTwo_le_two_pow_overlineExpTowerTwo_six hl7
          rw [show l - 5 = (l - 6) + 1 by omega] at h1
          exact hN.trans h1
        have h_sub4 : (finsetShiftGraph N (l - 4)).Colorable 12 := by
          rw [show l - 4 = 2 + (l - 6) by omega]
          exact finsetShiftGraph_colorable_tower_step N (l - 6) 2 (by decide)
            (finsetShiftGraph_two_colorable_of_le_two_pow hN')
        have h_sub3 : (finsetShiftGraph N (l - 3)).Colorable 6 := by
          rw [show l - 3 = (l - 4) + 1 by omega]
          exact finsetShiftGraph_colorable_of_choose (k := 6) (by omega)
            (h_sub4.mono (by decide : 12 ≤ Nat.choose 6 (6 / 2)))
        have h_sub2 : (finsetShiftGraph N (l - 2)).Colorable 4 := by
          rw [show l - 2 = (l - 3) + 1 by omega]
          exact finsetShiftGraph_colorable_of_choose (k := 4) (by omega) h_sub3
        rw [show l = (l - 2) + 2 by omega]
        exact finsetShiftGraph_colorable_three_of_four (by omega) h_sub2

/-- Chromatic-number upper bound: if `4 ≤ l` and `N ≤ 4 * Nat.expTowerTwo (l - 3)`, then
`(SimpleGraph.finsetShiftGraph N l).chromaticNumber ≤ 3`. -/
theorem finsetShiftGraph_chromaticNumber_le_three {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ 4 * Nat.expTowerTwo (l - 3)) :
    (finsetShiftGraph N l).chromaticNumber ≤ 3 :=
  (finsetShiftGraph_colorable_three hl hN).chromaticNumber_le

/-- Single step-down along `Nat.overlineExpTowerTwo`: if `1 ≤ h`, `1 ≤ i`, `1 ≤ s`, and
`SimpleGraph.finsetShiftGraph N h` is `Nat.overlineExpTowerTwo (i + 1) s`-colorable, then
`SimpleGraph.finsetShiftGraph N (h + 1)` is `Nat.overlineExpTowerTwo i s`-colorable. -/
theorem finsetShiftGraph_colorable_overlineExpTowerTwo_step {N h i s : ℕ} (hh : 1 ≤ h)
    (hi : 1 ≤ i) (hs : 1 ≤ s)
    (hc : (finsetShiftGraph N h).Colorable (Nat.overlineExpTowerTwo (i + 1) s)) :
    (finsetShiftGraph N (h + 1)).Colorable (Nat.overlineExpTowerTwo i s) := by
  rw [Nat.overlineExpTowerTwo_succ_of_one_le hi] at hc
  have hstep := finsetShiftGraph_colorable_two_mul_of_two_pow hh hc
  rwa [Nat.two_mul_div_two_overlineExpTowerTwo hi hs] at hstep

private theorem finsetShiftGraph_colorable_overlineExpTowerTwo_iter (N s : ℕ) (hs : 1 ≤ s) :
    ∀ (m h j : ℕ), 1 ≤ h → 1 ≤ j →
      (finsetShiftGraph N h).Colorable (Nat.overlineExpTowerTwo (j + m) s) →
        (finsetShiftGraph N (h + m)).Colorable (Nat.overlineExpTowerTwo j s)
  | 0, _, _, _, _, hc => hc
  | m + 1, h, j, hh, hj, hc => by
    rw [show j + (m + 1) = (j + m) + 1 by omega] at hc
    have hstep := finsetShiftGraph_colorable_overlineExpTowerTwo_step hh (by omega) hs hc
    rw [show h + (m + 1) = (h + 1) + m by omega]
    exact finsetShiftGraph_colorable_overlineExpTowerTwo_iter N s hs m (h + 1) j (by omega) hj hstep

/-- Iterated step-down from `SimpleGraph.finsetShiftGraph N 1`: if `1 ≤ i`, `1 ≤ s`, and
`N ≤ Nat.overlineExpTowerTwo i s`, then `SimpleGraph.finsetShiftGraph N i` is
`(2 * s)`-colorable. -/
theorem finsetShiftGraph_colorable_two_mul_of_le_overlineExpTowerTwo {N i s : ℕ} (hi : 1 ≤ i)
    (hs : 1 ≤ s) (hN : N ≤ Nat.overlineExpTowerTwo i s) :
    (finsetShiftGraph N i).Colorable (2 * s) := by
  have h1 : (finsetShiftGraph N 1).Colorable (Nat.overlineExpTowerTwo (1 + (i - 1)) s) := by
    rw [show 1 + (i - 1) = i by omega]
    exact SimpleGraph.Colorable.mono hN ⟨SimpleGraph.Coloring.mk (finsetShiftGraphOneIsoTop N)
      fun h ↦ (finsetShiftGraphOneIsoTop N).map_rel_iff.mpr h⟩
  have hiter := finsetShiftGraph_colorable_overlineExpTowerTwo_iter N s hs (i - 1) 1 1
    (by decide) (by decide) h1
  rwa [show 1 + (i - 1) = i by omega, Nat.overlineExpTowerTwo_one] at hiter

/-- If `4 ≤ l` and `N ≤ Nat.overlineExpTowerTwo (l - 3) 4`, then
`SimpleGraph.finsetShiftGraph N (l - 3)` is `8`-colorable. -/
theorem finsetShiftGraph_colorable_eight_of_le_overlineExpTowerTwo {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ Nat.overlineExpTowerTwo (l - 3) 4) :
    (finsetShiftGraph N (l - 3)).Colorable 8 :=
  finsetShiftGraph_colorable_two_mul_of_le_overlineExpTowerTwo (by omega) (by decide) hN

/-- Chromatic-number form: if `4 ≤ l` and `N ≤ Nat.overlineExpTowerTwo (l - 3) 4`, then
`(SimpleGraph.finsetShiftGraph N (l - 3)).chromaticNumber ≤ 8`. -/
theorem finsetShiftGraph_chromaticNumber_le_eight_of_le_overlineExpTowerTwo {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ Nat.overlineExpTowerTwo (l - 3) 4) :
    (finsetShiftGraph N (l - 3)).chromaticNumber ≤ 8 :=
  (finsetShiftGraph_colorable_eight_of_le_overlineExpTowerTwo hl hN).chromaticNumber_le

/-- Stronger modified-tower `3`-colorability bound: if `4 ≤ l` and
`N ≤ Nat.overlineExpTowerTwo (l - 3) 4`, then `SimpleGraph.finsetShiftGraph N l` is
`3`-colorable. -/
theorem finsetShiftGraph_colorable_three_of_le_overlineExpTowerTwo {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ Nat.overlineExpTowerTwo (l - 3) 4) :
    (finsetShiftGraph N l).Colorable 3 := by
  by_cases hl4 : l = 4
  · subst hl4
    have hN' : N ≤ 2 ^ 3 := by simpa using hN
    exact finsetShiftGraph_colorable_mono_right (by decide) (by decide)
      (finsetShiftGraph_two_colorable_of_le_two_pow hN')
  · by_cases hl5 : l = 5
    · subst hl5
      have hN' : N ≤ 2 ^ 4 := by simpa using hN
      exact finsetShiftGraph_colorable_succ (by decide)
        (finsetShiftGraph_colorable_three_of_four (by decide)
          (finsetShiftGraph_two_colorable_of_le_two_pow hN'))
    · by_cases hl6 : l = 6
      · subst hl6
        have hN' : N ≤ 2 ^ 8 := by simpa using hN
        have h2 : (finsetShiftGraph N 2).Colorable (2 ^ 3) :=
          finsetShiftGraph_two_colorable_of_le_two_pow hN'
        have h3 : (finsetShiftGraph N 3).Colorable 6 :=
          finsetShiftGraph_colorable_two_mul_of_two_pow (by decide) h2
        have h4 : (finsetShiftGraph N 4).Colorable 4 :=
          finsetShiftGraph_colorable_of_choose (k := 4) (by decide) h3
        exact finsetShiftGraph_colorable_three_of_four (by decide) h4
      · have hl7 : 7 ≤ l := by omega
        have hN2 : N ≤ 2 ^ (Nat.overlineExpTowerTwo (l - 4) 4 / 2) := by
          have heq : Nat.overlineExpTowerTwo (l - 3) 4 =
              2 ^ (Nat.overlineExpTowerTwo (l - 4) 4 / 2) := by
            rw [show l - 3 = (l - 4) + 1 by omega]
            exact Nat.overlineExpTowerTwo_succ_of_one_le (by omega) 4
          exact hN.trans_eq heq
        have h2 : (finsetShiftGraph N 2).Colorable (Nat.overlineExpTowerTwo (l - 4) 4) :=
          (finsetShiftGraph_two_colorable_of_le_two_pow hN2).mono (Nat.div_le_self _ 2)
        have h3 : (finsetShiftGraph N 3).Colorable (Nat.overlineExpTowerTwo (l - 5) 4) := by
          rw [show l - 4 = (l - 5) + 1 by omega] at h2
          exact finsetShiftGraph_colorable_overlineExpTowerTwo_step (by decide) (by omega)
            (by decide) h2
        have h_sub4 : (finsetShiftGraph N (l - 4)).Colorable 16 := by
          have h3' :
              (finsetShiftGraph N 3).Colorable (Nat.overlineExpTowerTwo (2 + (l - 7)) 4) := by
            rwa [show 2 + (l - 7) = l - 5 by omega]
          have hiter := finsetShiftGraph_colorable_overlineExpTowerTwo_iter N 4 (by decide)
            (l - 7) 3 2 (by decide) (by decide) h3'
          rw [show 3 + (l - 7) = l - 4 by omega] at hiter
          exact hiter
        have h_sub3 : (finsetShiftGraph N (l - 3)).Colorable 6 := by
          rw [show l - 3 = (l - 4) + 1 by omega]
          exact finsetShiftGraph_colorable_of_choose (k := 6) (by omega)
            (h_sub4.mono (by decide : 16 ≤ Nat.choose 6 (6 / 2)))
        have h_sub2 : (finsetShiftGraph N (l - 2)).Colorable 4 := by
          rw [show l - 2 = (l - 3) + 1 by omega]
          exact finsetShiftGraph_colorable_of_choose (k := 4) (by omega) h_sub3
        rw [show l = (l - 2) + 2 by omega]
        exact finsetShiftGraph_colorable_three_of_four (by omega) h_sub2

/-- Stronger modified-tower chromatic-number bound: if `4 ≤ l` and
`N ≤ Nat.overlineExpTowerTwo (l - 3) 4`, then
`(SimpleGraph.finsetShiftGraph N l).chromaticNumber ≤ 3`. -/
theorem finsetShiftGraph_chromaticNumber_le_three_of_le_overlineExpTowerTwo {l N : ℕ} (hl : 4 ≤ l)
    (hN : N ≤ Nat.overlineExpTowerTwo (l - 3) 4) :
    (finsetShiftGraph N l).chromaticNumber ≤ 3 :=
  (finsetShiftGraph_colorable_three_of_le_overlineExpTowerTwo hl hN).chromaticNumber_le

private def walkOfAdjSucc {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ n : ℕ, (∀ i < n, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f n)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, h =>
    (walkOfAdjSucc f n (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))).concat (h n (Nat.lt_succ_self n))

private theorem walkOfAdjSucc_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    (walkOfAdjSucc f n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walkOfAdjSucc, ih]

private def monoBlock {N M l : ℕ} (f : ℕ → Fin N)
    (hf_mono : ∀ ⦃a b : ℕ⦄, a < b → b < M → f a < f b)
    (k : ℕ) (hk : k + l ≤ M) : {s : Finset (Fin N) // s.card = l} :=
  ⟨(Finset.Ico k (k + l)).image f, by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]; · omega
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hf_mono hlt (by omega)).ne hab
    · exact (hf_mono hlt (by omega)).ne' hab⟩

private theorem monoBlock_orderEmbOfFin {N M l : ℕ} (f : ℕ → Fin N)
    (hf_mono : ∀ ⦃a b : ℕ⦄, a < b → b < M → f a < f b)
    (k : ℕ) (hk : k + l ≤ M) (i : Fin l) :
    (monoBlock f hf_mono k hk).1.orderEmbOfFin (monoBlock f hf_mono k hk).2 i =
      f (k + i.1) := by
  have hunique := Finset.orderEmbOfFin_unique (monoBlock f hf_mono k hk).2
    (fun j ↦ Finset.mem_image.mpr ⟨k + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
    (fun a b hab ↦ hf_mono (Nat.add_lt_add_left hab k) (by omega))
  exact (congrFun hunique i).symm

private theorem monoBlock_adj_succ {N M l : ℕ} (hl : 0 < l) (f : ℕ → Fin N)
    (hf_mono : ∀ ⦃a b : ℕ⦄, a < b → b < M → f a < f b)
    (k : ℕ) (hk : k + l < M) :
    (finsetShiftGraph N l).Adj (monoBlock f hf_mono k (by omega))
      (monoBlock f hf_mono (k + 1) (by omega)) := by
  rw [finsetShiftGraph_adj_iff_orderEmbOfFin]
  left
  refine ⟨hl, ?_, fun i ↦ ?_⟩
  · rw [monoBlock_orderEmbOfFin, monoBlock_orderEmbOfFin]
    exact hf_mono (by omega) (by omega)
  · rw [monoBlock_orderEmbOfFin, monoBlock_orderEmbOfFin]
    dsimp only
    exact congrArg f (by omega)

/-- Explicit odd closed walk of length `2 * l + 1` in `SimpleGraph.finsetShiftGraph N l` whenever
`1 ≤ l` and `2 * l + 1 ≤ N`. -/
theorem exists_odd_walk_finsetShiftGraph {N l : ℕ} (hl : 1 ≤ l) (hN : 2 * l + 1 ≤ N) :
    ∃ u : {s : Finset (Fin N) // s.card = l},
      ∃ p : (finsetShiftGraph N l).Walk u u, p.length = 2 * l + 1 ∧ Odd p.length := by
  let fTop : ℕ → Fin N := fun t ↦ ⟨min t (N - 1), by omega⟩
  have hfTop_mono : ∀ ⦃a b : ℕ⦄, a < b → b < 2 * l + 1 → fTop a < fTop b := fun a b hab hb ↦
    Fin.lt_def.mpr (by dsimp only [fTop]; omega)
  let fBot : ℕ → Fin N := fun t ↦ ⟨min (if t < l then t else t + 1) (N - 1), by omega⟩
  have hfBot_mono : ∀ ⦃a b : ℕ⦄, a < b → b < 2 * l → fBot a < fBot b := fun a b hab hb ↦
    Fin.lt_def.mpr (by dsimp only [fBot]; split_ifs <;> omega)
  let topVert : ℕ → {s : Finset (Fin N) // s.card = l} := fun k ↦
    if hk : k + l ≤ 2 * l + 1 then monoBlock fTop hfTop_mono k hk
    else monoBlock fTop hfTop_mono 0 (by omega)
  let botVert : ℕ → {s : Finset (Fin N) // s.card = l} := fun k ↦
    if hk : k + l ≤ 2 * l then monoBlock fBot hfBot_mono k hk
    else monoBlock fBot hfBot_mono 0 (by omega)
  have htop_adj :
      ∀ i < l + 1, (finsetShiftGraph N l).Adj (topVert i) (topVert (i + 1)) := fun i hi ↦ by
    dsimp only [topVert]; split_ifs
    · exact monoBlock_adj_succ (by omega) fTop hfTop_mono i (by omega)
    all_goals omega
  have hbot_adj : ∀ i < l, (finsetShiftGraph N l).Adj (botVert i) (botVert (i + 1)) := fun i hi ↦ by
    dsimp only [botVert]; split_ifs
    · exact monoBlock_adj_succ (by omega) fBot hfBot_mono i (by omega)
    all_goals omega
  have h0 : botVert 0 = topVert 0 := by
    apply Subtype.ext; dsimp only [botVert, topVert]; split_ifs
    · refine Finset.image_congr fun t ht ↦ Fin.ext ?_
      have htl : t < l := by have := (Finset.mem_Ico.mp ht).2; omega
      dsimp only [fBot, fTop]; split_ifs; omega
    all_goals omega
  have h1 : botVert l = topVert (l + 1) := by
    apply Subtype.ext; dsimp only [botVert, topVert]; split_ifs
    · ext x; simp only [monoBlock, Finset.mem_image, Finset.mem_Ico]; constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨t + 1, ⟨by omega, by omega⟩, Fin.ext ?_⟩
        dsimp only [fBot, fTop]; split_ifs <;> omega
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨t - 1, ⟨by omega, by omega⟩, Fin.ext ?_⟩
        dsimp only [fBot, fTop]; split_ifs <;> omega
    all_goals omega
  let p := (walkOfAdjSucc topVert (l + 1) htop_adj).append
    ((walkOfAdjSucc botVert l hbot_adj).reverse.copy h1 h0)
  have hlen : p.length = 2 * l + 1 := by
    simp only [p, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_reverse, walkOfAdjSucc_length]
    omega
  exact ⟨topVert 0, p, hlen, hlen ▸ ⟨l, rfl⟩⟩

/-- **Odd-cycle lower bound on shift graph chromatic number**: if `1 ≤ l` and `2 * l + 1 ≤ N`,
then `3 ≤ (SimpleGraph.finsetShiftGraph N l).chromaticNumber`. -/
theorem three_le_chromaticNumber_finsetShiftGraph {N l : ℕ} (hl : 1 ≤ l) (hN : 2 * l + 1 ≤ N) :
    3 ≤ (finsetShiftGraph N l).chromaticNumber := by
  obtain ⟨u, p, _, hodd⟩ := exists_odd_walk_finsetShiftGraph hl hN
  exact p.three_le_chromaticNumber_of_odd_loop hodd

/-- **Exact chromatic number of shift graphs**: for `4 ≤ l` and
`2 * l + 1 ≤ N ≤ 4 * Nat.expTowerTwo (l - 3)`,
`(SimpleGraph.finsetShiftGraph N l).chromaticNumber = 3`. -/
theorem finsetShiftGraph_chromaticNumber_eq_three {l N : ℕ} (hl : 4 ≤ l)
    (hlo : 2 * l + 1 ≤ N) (hhi : N ≤ 4 * Nat.expTowerTwo (l - 3)) :
    (finsetShiftGraph N l).chromaticNumber = 3 :=
  le_antisymm (finsetShiftGraph_chromaticNumber_le_three hl hhi)
    (three_le_chromaticNumber_finsetShiftGraph (by omega) hlo)

/-- Non-vacuity witness: `SimpleGraph.finsetShiftGraph 11 5` has chromatic number `3`. -/
theorem finsetShiftGraph_five_eleven_chromaticNumber_eq_three :
    (finsetShiftGraph 11 5).chromaticNumber = 3 :=
  finsetShiftGraph_chromaticNumber_eq_three (by omega) (by omega) (by simp)

end ThreeColoringAndLowerBound

end SimpleGraph
