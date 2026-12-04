/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.LadybugBridge

/-!
# Enumeration Completeness for `n = 2` Matchings and `n = 3` Ladybug Lifts

Proves that every `PDCode n` canonical arc-pair list `edgePairsNat D` belongs to
`genMatchingsNat (List.range (4 * n))`, and that every normalized `3`-crossing diagram
`D : PDCode 3` whose crossing-`0` resolution has `edgePairsNat (D.resolveCrossing 0 t) = L0Pairs`
belongs to the `99`-element lift list `allLiftsNat t` from
`PaperLib.KnotTheory.Khovanov.LadybugCerts`.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. **27** (2014),
  983–1042, Lemmas 5.5 and 5.7, doi:10.1090/S0894-0347-2014-00785-2.
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category, and products*,
  Geom. Topol. **24** (2020), 623–745, Proposition 6.1, doi:10.2140/gt.2020.24.623.
-/

public section

namespace PaperLib.KhovanovHomotopy

open TauCeti TauCeti.PDCode

/-! ### 1. Completeness of `genMatchingsNat` -/

private lemma removeNat_sublist (b : ℕ) (xs : List ℕ) : (removeNat b xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x rest ih =>
    simp only [removeNat_cons]
    split_ifs
    · exact List.Sublist.cons x (List.Sublist.refl rest)
    · exact List.Sublist.cons_cons x ih

private lemma removeNat_mem_of_ne {b x : ℕ} {xs : List ℕ} (hx : x ∈ xs) (hne : x ≠ b) :
    x ∈ removeNat b xs := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [removeNat_cons]
    rcases List.mem_cons.1 hx with rfl | hxr
    · have hab : (x == b) = false := beq_false_of_ne hne
      simp [hab]
    · split_ifs with hab
      · exact hxr
      · exact List.mem_cons_of_mem a (ih hxr)

private lemma not_mem_removeNat_of_nodup {b : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    b ∉ removeNat b xs := by
  induction xs with
  | nil => simp [removeNat_nil]
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.1 hnd
    simp only [removeNat_cons]
    split_ifs with hab
    · have : a = b := beq_iff_eq.1 hab
      subst this; exact ha
    · have hne : a ≠ b := fun h ↦ hab (beq_iff_eq.2 h)
      intro hmem
      rcases List.mem_cons.1 hmem with rfl | hmr
      · exact hne rfl
      · exact ih hr hmr

private lemma removeNat_length_le (b : ℕ) (xs : List ℕ) :
    (removeNat b xs).length ≤ xs.length :=
  (removeNat_sublist b xs).length_le

private lemma canonPairsAux_removeNat (f : ℕ → ℕ) (b : ℕ) (hb : ¬ b < f b) (xs : List ℕ) :
    canonPairsAux f (removeNat b xs) = canonPairsAux f xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [removeNat_cons]
    split_ifs with hab
    · have hba : a = b := beq_iff_eq.1 hab
      subst hba
      simp [canonPairsAux_cons, hb]
    · simp only [canonPairsAux_cons]
      split_ifs
      · rw [ih]
      · rw [ih]

private lemma canonPairsAux_mem_genMatchingsAux (f : ℕ → ℕ) :
    ∀ (fuel : ℕ) (xs : List ℕ), xs.length ≤ fuel → xs.Pairwise (· < ·) →
      (∀ x ∈ xs, f x ∈ xs) → (∀ x ∈ xs, f (f x) = x) → (∀ x ∈ xs, f x ≠ x) →
      canonPairsAux f xs ∈ genMatchingsAux fuel xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen _ _ _ _
    cases xs with
    | nil => simp [canonPairsAux_nil, genMatchingsAux_nil]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen hpw hmem hinv hne
    cases xs with
    | nil => simp [canonPairsAux_nil, genMatchingsAux_nil]
    | cons a rest =>
      obtain ⟨ha_lt, hpw_rest⟩ := List.pairwise_cons.1 hpw
      have hfa_mem : f a ∈ rest := by
        rcases List.mem_cons.1 (hmem a (by simp)) with heq | hmr
        · exact absurd heq (hne a (by simp))
        · exact hmr
      have ha_lt_fa : a < f a := ha_lt (f a) hfa_mem
      have hffa : f (f a) = a := hinv a (by simp)
      have hnot_lt_fa : ¬ f a < f (f a) := by omega
      have hnd_rest : rest.Nodup := hpw_rest.imp fun h ↦ Nat.ne_of_lt h
      have hrem_len : (removeNat (f a) rest).length ≤ fuel := by
        have h1 := removeNat_length_le (f a) rest
        simp only [List.length_cons] at hlen
        omega
      have hrem_pw : (removeNat (f a) rest).Pairwise (· < ·) :=
        hpw_rest.sublist (removeNat_sublist (f a) rest)
      have hrem_mem : ∀ x ∈ removeNat (f a) rest, f x ∈ removeNat (f a) rest := by
        intro x hx
        have hx_rest : x ∈ rest := (removeNat_sublist (f a) rest).subset hx
        have hx_xs : x ∈ a :: rest := List.mem_cons_of_mem a hx_rest
        have hx_ne_a : x ≠ a := Nat.ne_of_gt (ha_lt x hx_rest)
        have hx_ne_fa : x ≠ f a := fun heq ↦
          not_mem_removeNat_of_nodup hnd_rest (heq ▸ hx)
        have hfx_ne_a : f x ≠ a := fun h ↦ by
          have : x = f a := by rw [← hinv x hx_xs, h]
          exact hx_ne_fa this
        have hfx_ne_fa : f x ≠ f a := fun h ↦ by
          have : x = a := by rw [← hinv x hx_xs, h, hffa]
          exact hx_ne_a this
        have hfx_rest : f x ∈ rest := by
          rcases List.mem_cons.1 (hmem x hx_xs) with heq | hmr
          · exact absurd heq hfx_ne_a
          · exact hmr
        exact removeNat_mem_of_ne hfx_rest hfx_ne_fa
      have hrem_inv : ∀ x ∈ removeNat (f a) rest, f (f x) = x := fun x hx ↦
        hinv x (List.mem_cons_of_mem a ((removeNat_sublist (f a) rest).subset hx))
      have hrem_ne : ∀ x ∈ removeNat (f a) rest, f x ≠ x := fun x hx ↦
        hne x (List.mem_cons_of_mem a ((removeNat_sublist (f a) rest).subset hx))
      have hih := ih (removeNat (f a) rest) hrem_len hrem_pw hrem_mem hrem_inv hrem_ne
      simp only [canonPairsAux_cons, ha_lt_fa, ↓reduceIte, genMatchingsAux_succ_cons,
        List.mem_flatMap, List.mem_map]
      refine ⟨f a, hfa_mem, canonPairsAux f (removeNat (f a) rest), hih, ?_⟩
      rw [canonPairsAux_removeNat f (f a) hnot_lt_fa rest]

/-- The canonical arc-pair list of any `PDCode n` belongs to `genMatchingsNat (List.range (4 * n))`.
-/
lemma edgePairsNat_mem_genMatchingsNat {n : ℕ} (D : PDCode n) :
    edgePairsNat D ∈ genMatchingsNat (List.range (4 * n)) := by
  rw [edgePairsNat_def, canonPairs_def, genMatchingsNat_def]
  refine canonPairsAux_mem_genMatchingsAux _ _ (List.range (4 * n)) le_rfl
    List.pairwise_lt_range ?_ ?_ ?_
  · intro x hx
    have hx' : x < 4 * n := List.mem_range.1 hx
    simp [hx']
  · intro x hx
    have hx' : x < 4 * n := List.mem_range.1 hx
    simp only [hx', ↓reduceDIte, Fin.is_lt, D.edgePair.apply_apply]
  · intro x hx
    have hx' : x < 4 * n := List.mem_range.1 hx
    simp only [hx', ↓reduceDIte]
    intro heq
    exact D.edgePair.apply_ne ⟨x, hx'⟩ (Fin.ext heq)

/-! ### 2. Finite Combinatorial Helpers for `L0Shifted` and `allLiftsNat` -/

private lemma L0Pairs_iff_L0Shifted :
    ∀ u : Fin 12, ∀ v : Fin 12, 4 ≤ u.val → 4 ≤ v.val →
      (pairLookupNat L0Pairs (u.val - 4) = v.val - 4 ↔
        ∃ idx : Fin 4,
          L0Shifted.getD idx.val (0, 0) = (u.val, v.val) ∨
          L0Shifted.getD idx.val (0, 0) = (v.val, u.val)) := by
  decide

private lemma case0_cov_and_L0Shifted :
    (genMatchingsNat [0, 1, 2, 3]).all (fun m0 ↦
      (List.range 12).all (fun x ↦
        (m0 ++ L0Shifted).any (fun p ↦ p.1 == x || p.2 == x))) = true ∧
    L0Shifted.all (fun p ↦
      decide (4 ≤ p.1 ∧ p.1 < 12 ∧ 4 ≤ p.2 ∧ p.2 < 12 ∧
        pairLookupNat L0Pairs (p.1 - 4) = p.2 - 4)) = true := by
  decide

private lemma case1_others_spec (t : Bool) (s1 : Fin 4) :
    let s1p := slotSmoothNat t s1.val
    let others := (List.range 4).filter (fun x ↦ x != s1.val && x != s1p)
    let r0 := others.getD 0 0
    let r1 := others.getD 1 0
    s1p < 4 ∧ s1p ≠ s1.val ∧ slotSmoothNat t s1p = s1.val ∧
    r0 < 4 ∧ r1 < 4 ∧ r0 ≠ r1 ∧
    r0 ≠ s1.val ∧ r0 ≠ s1p ∧ r1 ≠ s1.val ∧ r1 ≠ s1p ∧
    slotSmoothNat t r0 = r1 ∧ slotSmoothNat t r1 = r0 ∧
    (∀ x : Fin 4, x.val = s1.val ∨ x.val = s1p ∨ x.val = r0 ∨ x.val = r1) := by
  revert t s1; decide

private lemma case1_lists_cov_and_rem (t : Bool) (idx s1 : Fin 4) :
    let uv := L0Shifted.getD idx.val (0, 0)
    let rem := L0Shifted.eraseIdx idx.val
    let s1p := slotSmoothNat t s1.val
    let others := (List.range 4).filter (fun x ↦ x != s1.val && x != s1p)
    let r0 := others.getD 0 0
    let r1 := others.getD 1 0
    let p1a := (uv.1, s1.val) :: (s1p, uv.2) :: (r0, r1) :: rem
    let p1b1 := (uv.1, s1.val) :: (s1p, r0) :: (r1, uv.2) :: rem
    let p1b2 := (uv.1, s1.val) :: (s1p, r1) :: (r0, uv.2) :: rem
    (∀ x : Fin 12,
      (∃ p ∈ p1a, p.1 = x.val ∨ p.2 = x.val) ∧
      (∃ p ∈ p1b1, p.1 = x.val ∨ p.2 = x.val) ∧
      (∃ p ∈ p1b2, p.1 = x.val ∨ p.2 = x.val)) ∧
    (∀ p ∈ rem, 4 ≤ p.1 ∧ p.1 < 12 ∧ 4 ≤ p.2 ∧ p.2 < 12 ∧
      p.1 ≠ uv.1 ∧ p.1 ≠ uv.2 ∧ p.2 ≠ uv.1 ∧ p.2 ≠ uv.2 ∧
      pairLookupNat L0Pairs (p.1 - 4) = p.2 - 4) := by
  revert t idx s1; decide

private lemma case2_sp_spec (t : Bool) :
    let sp : List (ℕ × ℕ) := if t then [(0, 1), (2, 3)] else [(0, 3), (1, 2)]
    let ab0 := sp.getD 0 (0, 0)
    let ab1 := sp.getD 1 (0, 0)
    ab0.1 < 4 ∧ ab0.2 < 4 ∧ ab1.1 < 4 ∧ ab1.2 < 4 ∧
    slotSmoothNat t ab0.1 = ab0.2 ∧ slotSmoothNat t ab1.1 = ab1.2 ∧
    ab0.1 ≠ ab0.2 ∧ ab1.1 ≠ ab1.2 ∧
    ab0.1 ≠ ab1.1 ∧ ab0.1 ≠ ab1.2 ∧ ab0.2 ≠ ab1.1 ∧ ab0.2 ≠ ab1.2 ∧
    (∀ x : Fin 4, x.val = ab0.1 ∨ x.val = ab0.2 ∨ x.val = ab1.1 ∨ x.val = ab1.2) := by
  revert t; decide

private lemma case2_lists_cov_and_rem (t bswap b1 b2 : Bool) (i j : Fin 4) (hij : i.val < j.val) :
    let sp : List (ℕ × ℕ) := if t then [(0, 1), (2, 3)] else [(0, 3), (1, 2)]
    let ab0 := sp.getD 0 (0, 0)
    let ab1 := sp.getD 1 (0, 0)
    let uv1 := L0Shifted.getD i.val (0, 0)
    let uv2 := L0Shifted.getD j.val (0, 0)
    let rem := (List.range 4).filterMap fun k ↦
      if k != i.val && k != j.val then some (L0Shifted.getD k (0, 0)) else none
    let xy := if bswap then (ab1, ab0) else (ab0, ab1)
    let pq1 := if b1 then (uv1.2, uv1.1) else (uv1.1, uv1.2)
    let pq2 := if b2 then (uv2.2, uv2.1) else (uv2.1, uv2.2)
    let L := (pq1.1, xy.1.1) :: (xy.1.2, pq1.2) :: (pq2.1, xy.2.1) :: (xy.2.2, pq2.2) :: rem
    (i.val, j.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] ∧
    (∀ x : Fin 12, ∃ p ∈ L, p.1 = x.val ∨ p.2 = x.val) ∧
    (∀ p ∈ rem, 4 ≤ p.1 ∧ p.1 < 12 ∧ 4 ≤ p.2 ∧ p.2 < 12 ∧
      p.1 ≠ uv1.1 ∧ p.1 ≠ uv1.2 ∧ p.1 ≠ uv2.1 ∧ p.1 ≠ uv2.2 ∧
      p.2 ≠ uv1.1 ∧ p.2 ≠ uv1.2 ∧ p.2 ≠ uv2.1 ∧ p.2 ≠ uv2.2 ∧
      pairLookupNat L0Pairs (p.1 - 4) = p.2 - 4) := by
  fin_cases i <;> fin_cases j <;>
    first | (dsimp only at hij; omega) | (clear hij; revert t bswap b1 b2; decide)

private lemma slotSmoothing_val_eq_slotSmoothNat (t : Bool) (m : Fin 4) :
    (slotSmoothing t m).val = slotSmoothNat t m.val := by
  cases t <;> fin_cases m <;>
    (simp only [slotSmoothing_true, slotSmoothing_false, slotSmoothNat_def]; decide)

/-! ### 3. Resolution Arc Bridges for Crossing `0` of `PDCode 3` -/

private lemma edgePairsNat_eq_canonPairs_of_list (D : PDCode 3) (L : List (ℕ × ℕ))
    (hcov : ∀ x : Fin 12, ∃ p ∈ L, p.1 = x.val ∨ p.2 = x.val)
    (hmatch : ∀ p ∈ L, ∃ hp1 : p.1 < 12, (D.edgePair.val ⟨p.1, hp1⟩).val = p.2) :
    edgePairsNat D = canonPairs 12 (pairLookupNat L) := by
  let g : ℕ → ℕ := fun x ↦ if h : x < 12 then (D.edgePair.val ⟨x, h⟩).val else x
  have hginv : ∀ x, g (g x) = x := fun x ↦ by
    by_cases hx : x < 12
    · simp only [g, hx, ↓reduceDIte, Fin.is_lt, D.edgePair.apply_apply]
    · simp [g, hx]
  have hgL : ∀ p ∈ L, g p.1 = p.2 := fun p hp ↦ by
    obtain ⟨hp1, hval⟩ := hmatch p hp
    simp [g, hp1, hval]
  rw [edgePairsNat_def]
  refine canonPairs_congr fun x hx ↦ ?_
  have hlk := pairLookupNat_eq_of_mem hginv hgL (hcov ⟨x, hx⟩)
  simpa [g, hx] using hlk.symm

private lemma crossing3_zero_val (D : PDCode 3) (hh : D.halfEdge = 1) (m : Fin 4) :
    D.crossing (0 : Fin 3) m = ⟨m.val, by omega⟩ := by
  apply Fin.ext
  rw [D.crossing_apply, hh, Equiv.Perm.one_apply, crossingSlotEquiv_apply_val]
  simp

private lemma crossing3_succ_val (D : PDCode 3) (hh : D.halfEdge = 1)
    (x : Fin 12) (hx : 4 ≤ x.val) :
    D.crossing ((0 : Fin 3).succAbove ⟨x.val / 4 - 1, by omega⟩) ⟨x.val % 4, by omega⟩ = x := by
  apply Fin.ext
  rw [D.crossing_apply, hh, Equiv.Perm.one_apply, crossingSlotEquiv_apply_val]
  have hs : ((0 : Fin 3).succAbove ⟨x.val / 4 - 1, by omega⟩).val = x.val / 4 := by
    simp only [Fin.succAbove_zero, Fin.val_succ]; omega
  rw [hs]; dsimp only; omega

private lemma slotEquiv2_val (x : Fin 12) (hx : 4 ≤ x.val) :
    crossingSlotEquiv 2 (⟨x.val / 4 - 1, by omega⟩, ⟨x.val % 4, by omega⟩) =
      ⟨x.val - 4, by omega⟩ := by
  apply Fin.ext
  rw [crossingSlotEquiv_apply_val]
  dsimp only; omega

private lemma l0_pair_of_direct (D : PDCode 3) (hh : D.halfEdge = 1) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    {u v : Fin 12} (hu : 4 ≤ u.val) (hv : 4 ≤ v.val) (huv : D.edgePair.val u = v) :
    pairLookupNat L0Pairs (u.val - 4) = v.val - 4 := by
  have h' : D.edgePair.val (D.crossing ((0 : Fin 3).succAbove ⟨u.val / 4 - 1, by omega⟩)
        ⟨u.val % 4, by omega⟩) =
      D.crossing ((0 : Fin 3).succAbove ⟨v.val / 4 - 1, by omega⟩) ⟨v.val % 4, by omega⟩ := by
    rw [crossing3_succ_val D hh u hu, crossing3_succ_val D hh v hv, huv]
  have hr := D.resolveCrossing_edgePair_val_of_edgePair_val_eq (c := 0) (t := t) h'
  rw [slotEquiv2_val u hu, slotEquiv2_val v hv] at hr
  have hlk := pairLookupNat_edgePairsNat (D.resolveCrossing 0 t) ⟨u.val - 4, by omega⟩
  rw [hres, hr] at hlk
  exact hlk

private lemma l0_pair_of_crossing_once (D : PDCode 3) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    {u v : Fin 12} (hu : 4 ≤ u.val) (hv : 4 ≤ v.val) (m : Fin 4)
    (h1 : D.edgePair.val u = ⟨m.val, by omega⟩)
    (h2 : D.edgePair.val ⟨slotSmoothNat t m.val, by
      have := (case1_others_spec t m).1; omega⟩ = v) :
    pairLookupNat L0Pairs (u.val - 4) = v.val - 4 := by
  have h1' : D.edgePair.val (D.crossing ((0 : Fin 3).succAbove ⟨u.val / 4 - 1, by omega⟩)
        ⟨u.val % 4, by omega⟩) = D.crossing 0 m := by
    rw [crossing3_succ_val D hh u hu, crossing3_zero_val D hh m, h1]
  have hb : (bif t then D.overPair 0 else !D.overPair 0) = t := by
    rw [ho 0]; cases t <;> rfl
  have h2' : D.edgePair.val
        (D.crossing 0 (slotSmoothing (bif t then D.overPair 0 else !D.overPair 0) m)) =
      D.crossing ((0 : Fin 3).succAbove ⟨v.val / 4 - 1, by omega⟩) ⟨v.val % 4, by omega⟩ := by
    rw [hb, crossing3_zero_val D hh, crossing3_succ_val D hh v hv]
    convert h2 using 2
    exact Fin.ext (slotSmoothing_val_eq_slotSmoothNat t m)
  have hr := D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing (c := 0) (t := t) h1' h2'
  rw [slotEquiv2_val u hu, slotEquiv2_val v hv] at hr
  have hlk := pairLookupNat_edgePairsNat (D.resolveCrossing 0 t) ⟨u.val - 4, by omega⟩
  rw [hres, hr] at hlk
  exact hlk

private lemma l0_pair_of_crossing_twice (D : PDCode 3) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    {u v : Fin 12} (hu : 4 ≤ u.val) (hv : 4 ≤ v.val) (m m' : Fin 4)
    (h1 : D.edgePair.val u = ⟨m.val, by omega⟩)
    (h2 : D.edgePair.val ⟨slotSmoothNat t m.val, by
      have := (case1_others_spec t m).1; omega⟩ = ⟨m'.val, by omega⟩)
    (h3 : D.edgePair.val ⟨slotSmoothNat t m'.val, by
      have := (case1_others_spec t m').1; omega⟩ = v) :
    pairLookupNat L0Pairs (u.val - 4) = v.val - 4 := by
  have hb : (bif t then D.overPair 0 else !D.overPair 0) = t := by
    rw [ho 0]; cases t <;> rfl
  have h1' : D.edgePair.val (D.crossing ((0 : Fin 3).succAbove ⟨u.val / 4 - 1, by omega⟩)
        ⟨u.val % 4, by omega⟩) = D.crossing 0 m := by
    rw [crossing3_succ_val D hh u hu, crossing3_zero_val D hh m, h1]
  have h2' : D.edgePair.val
        (D.crossing 0 (slotSmoothing (bif t then D.overPair 0 else !D.overPair 0) m)) =
      D.crossing 0 m' := by
    rw [hb, crossing3_zero_val D hh, crossing3_zero_val D hh]
    convert h2 using 2
    exact Fin.ext (slotSmoothing_val_eq_slotSmoothNat t m)
  have h3' : D.edgePair.val
        (D.crossing 0 (slotSmoothing (bif t then D.overPair 0 else !D.overPair 0) m')) =
      D.crossing ((0 : Fin 3).succAbove ⟨v.val / 4 - 1, by omega⟩) ⟨v.val % 4, by omega⟩ := by
    rw [hb, crossing3_zero_val D hh, crossing3_succ_val D hh v hv]
    convert h3 using 2
    exact Fin.ext (slotSmoothing_val_eq_slotSmoothNat t m')
  have hr :=
    D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice (c := 0) (t := t) h1' h2' h3'
  rw [slotEquiv2_val u hu, slotEquiv2_val v hv] at hr
  have hlk := pairLookupNat_edgePairsNat (D.resolveCrossing 0 t) ⟨u.val - 4, by omega⟩
  rw [hres, hr] at hlk
  exact hlk

private lemma direct_arc_eq_of_L0Pairs (D : PDCode 3) (hh : D.halfEdge = 1) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    {a b : ℕ} (ha4 : 4 ≤ a) (ha12 : a < 12) (hb4 : 4 ≤ b) (hb12 : b < 12)
    (hlk : pairLookupNat L0Pairs (a - 4) = b - 4)
    (hge : 4 ≤ (D.edgePair.val ⟨a, ha12⟩).val) :
    (D.edgePair.val ⟨a, ha12⟩).val = b := by
  have h1 := l0_pair_of_direct D hh t hres ha4 hge rfl
  rw [hlk] at h1
  omega

/-! ### 4. Exhaustive Case Split on `allLiftsNat t` -/

private lemma n3_lift_case0 (D : PDCode 3) (hh : D.halfEdge = 1) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    (h0 : ∀ k : Fin 4, (D.edgePair.val ⟨k.val, by omega⟩).val < 4) :
    edgePairsNat D ∈ allLiftsNat t := by
  let g0 : ℕ → ℕ := fun x ↦ if h : x < 4 then (D.edgePair.val ⟨x, by omega⟩).val else x
  let m0 : List (ℕ × ℕ) := canonPairsAux g0 [0, 1, 2, 3]
  have hm0_mem : m0 ∈ genMatchingsNat [0, 1, 2, 3] := by
    rw [genMatchingsNat_def]
    refine canonPairsAux_mem_genMatchingsAux g0 4 [0, 1, 2, 3] le_rfl (by decide) ?_ ?_ ?_
    · intro x hx
      have hx4 : x < 4 := by simp at hx; omega
      have hlt : (D.edgePair.val ⟨x, by omega⟩).val < 4 := h0 ⟨x, hx4⟩
      simp only [g0, hx4, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro x hx
      have hx4 : x < 4 := by simp at hx; omega
      have hlt : (D.edgePair.val ⟨x, by omega⟩).val < 4 := h0 ⟨x, hx4⟩
      simp only [g0, hx4, ↓reduceDIte, hlt]
      exact congrArg Fin.val (D.edgePair.apply_apply ⟨x, by omega⟩)
    · intro x hx
      have hx4 : x < 4 := by simp at hx; omega
      simp only [g0, hx4, ↓reduceDIte]
      intro heq
      exact D.edgePair.apply_ne ⟨x, by omega⟩ (Fin.ext heq)
  have hm0_match : ∀ p ∈ m0, ∃ hp1 : p.1 < 12, (D.edgePair.val ⟨p.1, hp1⟩).val = p.2 := by
    have haux : ∀ (xs : List ℕ) (p : ℕ × ℕ), (∀ z ∈ xs, z < 4) →
        p ∈ canonPairsAux g0 xs → p.1 < 4 ∧ g0 p.1 = p.2 := by
      intro xs p hxs hp
      induction xs with
      | nil => cases hp
      | cons a rest ih =>
        simp only [canonPairsAux_cons] at hp
        split_ifs at hp
        · rcases List.mem_cons.1 hp with rfl | hpr
          · exact ⟨hxs a (by simp), rfl⟩
          · exact ih (fun z hz ↦ hxs z (by simp [hz])) hpr
        · exact ih (fun z hz ↦ hxs z (by simp [hz])) hp
    intro p hp
    obtain ⟨hp1, hgp⟩ := haux [0, 1, 2, 3] p (by decide) hp
    refine ⟨by omega, ?_⟩
    simpa [g0, hp1] using hgp
  have hcov_all := (List.all_eq_true.1 case0_cov_and_L0Shifted.1) m0 hm0_mem
  have hcov : ∀ x : Fin 12, ∃ p ∈ m0 ++ L0Shifted, p.1 = x.val ∨ p.2 = x.val := fun x ↦ by
    have hx := (List.all_eq_true.1 hcov_all) x.val (List.mem_range.2 x.isLt)
    obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.1 hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hpeq
    exact ⟨p, hp, hpeq⟩
  have hmatch : ∀ p ∈ m0 ++ L0Shifted,
      ∃ hp1 : p.1 < 12, (D.edgePair.val ⟨p.1, hp1⟩).val = p.2 := by
    intro p hp
    rcases List.mem_append.1 hp with hp0 | hpL
    · exact hm0_match p hp0
    · have hp_spec := (List.all_eq_true.1 case0_cov_and_L0Shifted.2) p hpL
      simp only [decide_eq_true_eq] at hp_spec
      obtain ⟨ha4, ha12, hb4, hb12, hlk⟩ := hp_spec
      have hge : 4 ≤ (D.edgePair.val ⟨p.1, ha12⟩).val := by
        by_contra hlt
        push Not at hlt
        have hback := h0 ⟨(D.edgePair.val ⟨p.1, ha12⟩).val, hlt⟩
        have happ : D.edgePair.val ⟨(D.edgePair.val ⟨p.1, ha12⟩).val, by omega⟩ = ⟨p.1, ha12⟩ :=
          D.edgePair.apply_apply ⟨p.1, ha12⟩
        rw [happ] at hback; dsimp only at hback; omega
      exact ⟨ha12, direct_arc_eq_of_L0Pairs D hh t hres ha4 ha12 hb4 hb12 hlk hge⟩
  have heq := edgePairsNat_eq_canonPairs_of_list D (m0 ++ L0Shifted) hcov hmatch
  rw [heq]
  exact mem_allLiftsNat_of_case0 t hm0_mem

private lemma n3_lift_case1 (D : PDCode 3) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    (s1 s2 : Fin 4) (hsne : s1 ≠ s2)
    (hs1 : 4 ≤ (D.edgePair.val ⟨s1.val, by omega⟩).val)
    (hs2 : 4 ≤ (D.edgePair.val ⟨s2.val, by omega⟩).val)
    (hoth : ∀ k : Fin 4, k ≠ s1 → k ≠ s2 →
      (D.edgePair.val ⟨k.val, by omega⟩).val < 4) :
    edgePairsNat D ∈ allLiftsNat t := by
  let u : Fin 12 := D.edgePair.val ⟨s1.val, by omega⟩
  let v : Fin 12 := D.edgePair.val ⟨s2.val, by omega⟩
  have hu_eq : D.edgePair.val u = ⟨s1.val, by omega⟩ := D.edgePair.apply_apply _
  have hv_eq : D.edgePair.val v = ⟨s2.val, by omega⟩ := D.edgePair.apply_apply _
  have huv_L0 : pairLookupNat L0Pairs (u.val - 4) = v.val - 4 := by
    by_cases hsm : s2.val = slotSmoothNat t s1.val
    · refine l0_pair_of_crossing_once D hh ho t hres hs1 hs2 s1 hu_eq ?_
      have : (⟨slotSmoothNat t s1.val, by
          have := (case1_others_spec t s1).1; omega⟩ : Fin 12) = ⟨s2.val, by omega⟩ :=
        Fin.ext hsm.symm
      rw [this]
    · have hspec := case1_others_spec t s1
      set s1p := slotSmoothNat t s1.val
      have hs1p_lt : s1p < 4 := hspec.1
      have hs1p_ne1 : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ s1 := fun h ↦ hspec.2.1 (congrArg Fin.val h)
      have hs1p_ne2 : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ s2 := fun h ↦ hsm (congrArg Fin.val h).symm
      have hm'_lt : (D.edgePair.val ⟨s1p, by omega⟩).val < 4 :=
        hoth ⟨s1p, hs1p_lt⟩ hs1p_ne1 hs1p_ne2
      let m' : Fin 4 := ⟨(D.edgePair.val ⟨s1p, by omega⟩).val, hm'_lt⟩
      have hm'_ne1 : m' ≠ s1 := fun h ↦ by
        have happ : D.edgePair.val ⟨m'.val, by omega⟩ = ⟨s1p, by omega⟩ :=
          D.edgePair.apply_apply ⟨s1p, by omega⟩
        have hfin : (⟨m'.val, by omega⟩ : Fin 12) = ⟨s1.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val (n := 4)) h)
        rw [hfin] at happ
        have : (D.edgePair.val ⟨s1.val, by omega⟩).val = s1p := congrArg Fin.val happ
        omega
      have hm'_ne2 : m' ≠ s2 := fun h ↦ by
        have happ : D.edgePair.val ⟨m'.val, by omega⟩ = ⟨s1p, by omega⟩ :=
          D.edgePair.apply_apply ⟨s1p, by omega⟩
        have hfin : (⟨m'.val, by omega⟩ : Fin 12) = ⟨s2.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val (n := 4)) h)
        rw [hfin] at happ
        have : (D.edgePair.val ⟨s2.val, by omega⟩).val = s1p := congrArg Fin.val happ
        omega
      have hm'_nes1p : m'.val ≠ s1p := fun h ↦
        D.edgePair.apply_ne ⟨s1p, by omega⟩ (Fin.ext h)
      have hm'_smooth : slotSmoothNat t m'.val = s2.val := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hsr0, hsr1, hall⟩ := hspec
        rcases hall s2 with h | h | h | h
        · exact absurd (Fin.ext h) hsne.symm
        · exact absurd h hsm
        · rcases hall m' with hm | hm | hm | hm
          · exact absurd (Fin.ext hm) hm'_ne1
          · exact absurd hm hm'_nes1p
          · exact absurd (Fin.ext (hm.trans h.symm)) hm'_ne2
          · rw [hm, hsr1, h]
        · rcases hall m' with hm | hm | hm | hm
          · exact absurd (Fin.ext hm) hm'_ne1
          · exact absurd hm hm'_nes1p
          · rw [hm, hsr0, h]
          · exact absurd (Fin.ext (hm.trans h.symm)) hm'_ne2
      refine l0_pair_of_crossing_twice D hh ho t hres hs1 hs2 s1 m' hu_eq rfl ?_
      have : (⟨slotSmoothNat t m'.val, by
          have := (case1_others_spec t m').1; omega⟩ : Fin 12) = ⟨s2.val, by omega⟩ :=
        Fin.ext hm'_smooth
      rw [this]
  obtain ⟨idx, hidx⟩ := (L0Pairs_iff_L0Shifted u v hs1 hs2).1 huv_L0
  have hmem_core : ∀ (sa sb : Fin 4), sa ≠ sb →
      (D.edgePair.val ⟨sa.val, by omega⟩).val = (L0Shifted.getD idx.val (0, 0)).1 →
      (D.edgePair.val ⟨sb.val, by omega⟩).val = (L0Shifted.getD idx.val (0, 0)).2 →
      (∀ k : Fin 4, k ≠ sa → k ≠ sb → (D.edgePair.val ⟨k.val, by omega⟩).val < 4) →
      edgePairsNat D ∈ allLiftsNat t := by
    intro sa sb hsab hsa hsb hoth'
    set uv := L0Shifted.getD idx.val (0, 0)
    set rem := L0Shifted.eraseIdx idx.val
    set s1p := slotSmoothNat t sa.val
    set others := (List.range 4).filter (fun x ↦ x != sa.val && x != s1p)
    set r0 := others.getD 0 0
    set r1 := others.getD 1 0
    have hsp := case1_others_spec t sa
    have hs1p_lt : s1p < 4 := hsp.1
    have hs1p_ne : s1p ≠ sa.val := hsp.2.1
    have hr0_lt : r0 < 4 := hsp.2.2.2.1
    have hr1_lt : r1 < 4 := hsp.2.2.2.2.1
    have hr0_1 : r0 ≠ sa.val := hsp.2.2.2.2.2.2.1
    have hr0_p : r0 ≠ s1p := hsp.2.2.2.2.2.2.2.1
    have hr1_p : r1 ≠ s1p := hsp.2.2.2.2.2.2.2.2.2.1
    have hall : ∀ x : Fin 4, x.val = sa.val ∨ x.val = s1p ∨ x.val = r0 ∨ x.val = r1 :=
      hsp.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hcovs, hrem_spec⟩ := case1_lists_cov_and_rem t idx sa
    have huv1_lt : uv.1 < 12 := by rw [← hsa]; exact Fin.is_lt _
    have huv2_lt : uv.2 < 12 := by rw [← hsb]; exact Fin.is_lt _
    have huv_ge : 4 ≤ uv.1 ∧ 4 ≤ uv.2 := by
      rcases hidx with he | he
      · exact ⟨by rw [he]; exact hs1, by rw [he]; exact hs2⟩
      · exact ⟨by rw [he]; exact hs2, by rw [he]; exact hs1⟩
    have hrem_match : ∀ p ∈ rem,
        ∃ hp1 : p.1 < 12, (D.edgePair.val ⟨p.1, hp1⟩).val = p.2 := by
      intro p hp
      obtain ⟨ha4, ha12, hb4, hb12, hna1, hna2, _, _, hlk⟩ := hrem_spec p hp
      have hge : 4 ≤ (D.edgePair.val ⟨p.1, ha12⟩).val := by
        by_contra hlt; push Not at hlt
        set k : Fin 4 := ⟨(D.edgePair.val ⟨p.1, ha12⟩).val, hlt⟩
        have hback : (D.edgePair.val ⟨k.val, by omega⟩).val = p.1 :=
          congrArg Fin.val (D.edgePair.apply_apply ⟨p.1, ha12⟩)
        by_cases hka : k = sa
        · subst hka; rw [hsa] at hback; exact hna1 hback.symm
        · by_cases hkb : k = sb
          · subst hkb; rw [hsb] at hback; exact hna2 hback.symm
          · have := hoth' k hka hkb; omega
      exact ⟨ha12, direct_arc_eq_of_L0Pairs D hh t hres ha4 ha12 hb4 hb12 hlk hge⟩
    have huv1_val : (D.edgePair.val ⟨uv.1, huv1_lt⟩).val = sa.val := by
      have : (⟨uv.1, huv1_lt⟩ : Fin 12) = D.edgePair.val ⟨sa.val, by omega⟩ := Fin.ext hsa.symm
      rw [this, D.edgePair.apply_apply]
    have hsb_val : (D.edgePair.val ⟨sb.val, by omega⟩).val = uv.2 := hsb
    have hput : ∀ L ∈ [
          (uv.1, sa.val) :: (s1p, uv.2) :: (r0, r1) :: rem,
          (uv.1, sa.val) :: (s1p, r0) :: (r1, uv.2) :: rem,
          (uv.1, sa.val) :: (s1p, r1) :: (r0, uv.2) :: rem],
        edgePairsNat D = canonPairs 12 (pairLookupNat L) →
        edgePairsNat D ∈ allLiftsNat t := by
      intro L hL heq
      rw [heq]
      exact mem_allLiftsNat_of_case1 t idx.isLt sa.isLt hL
    rcases hall sb with h | h | h | h
    · exact absurd (Fin.ext h) hsab.symm
    · have hr0_ne_sa : (⟨r0, hr0_lt⟩ : Fin 4) ≠ sa := fun he ↦ hr0_1 (congrArg Fin.val he)
      have hr0_ne_sb : (⟨r0, hr0_lt⟩ : Fin 4) ≠ sb := fun he ↦
        hr0_p ((congrArg Fin.val he).trans h)
      have hr0_img : (D.edgePair.val ⟨r0, by omega⟩).val = r1 := by
        have hlt := hoth' ⟨r0, hr0_lt⟩ hr0_ne_sa hr0_ne_sb
        rcases hall ⟨(D.edgePair.val ⟨r0, by omega⟩).val, hlt⟩ with hm | hm | hm | hm
        · have happ : D.edgePair.val ⟨sa.val, by omega⟩ = ⟨r0, by omega⟩ := by
            have : (⟨sa.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨r0, by omega⟩ :=
              Fin.ext hm.symm
            rw [this, D.edgePair.apply_apply]
          have : uv.1 = r0 := hsa.symm.trans (congrArg Fin.val happ)
          omega
        · have happ : D.edgePair.val ⟨sb.val, by omega⟩ = ⟨r0, by omega⟩ := by
            have : (⟨sb.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨r0, by omega⟩ :=
              Fin.ext (h.trans hm.symm)
            rw [this, D.edgePair.apply_apply]
          have : uv.2 = r0 := hsb.symm.trans (congrArg Fin.val happ)
          omega
        · exact absurd (Fin.ext hm) (D.edgePair.apply_ne ⟨r0, by omega⟩)
        · exact hm
      refine hput _ List.mem_cons_self
        (edgePairsNat_eq_canonPairs_of_list D _ (fun x ↦ (hcovs x).1) fun p hp ↦ ?_)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨huv1_lt, huv1_val⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by omega, by
            have : (⟨s1p, by omega⟩ : Fin 12) = ⟨sb.val, by omega⟩ := Fin.ext h.symm
            rw [this, hsb_val]⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨by omega, hr0_img⟩
          · exact hrem_match p hp
    · have hs1p_ne_sa : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ sa := fun he ↦ hs1p_ne (congrArg Fin.val he)
      have hs1p_ne_sb : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ sb := fun he ↦
        hr0_p ((congrArg Fin.val he).trans h).symm
      have hs1p_img : (D.edgePair.val ⟨s1p, by omega⟩).val = r1 := by
        have hlt := hoth' ⟨s1p, hs1p_lt⟩ hs1p_ne_sa hs1p_ne_sb
        rcases hall ⟨(D.edgePair.val ⟨s1p, by omega⟩).val, hlt⟩ with hm | hm | hm | hm
        · have happ : D.edgePair.val ⟨sa.val, by omega⟩ = ⟨s1p, by omega⟩ := by
            have : (⟨sa.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨s1p, by omega⟩ :=
              Fin.ext hm.symm
            rw [this, D.edgePair.apply_apply]
          have : uv.1 = s1p := hsa.symm.trans (congrArg Fin.val happ)
          omega
        · exact absurd (Fin.ext hm) (D.edgePair.apply_ne ⟨s1p, by omega⟩)
        · have happ : D.edgePair.val ⟨sb.val, by omega⟩ = ⟨s1p, by omega⟩ := by
            have : (⟨sb.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨s1p, by omega⟩ :=
              Fin.ext (h.trans hm.symm)
            rw [this, D.edgePair.apply_apply]
          have : uv.2 = s1p := hsb.symm.trans (congrArg Fin.val happ)
          omega
        · exact hm
      refine hput _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (edgePairsNat_eq_canonPairs_of_list D _ (fun x ↦ (hcovs x).2.2) fun p hp ↦ ?_)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨huv1_lt, huv1_val⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by omega, hs1p_img⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨by omega, by
              have : (⟨r0, by omega⟩ : Fin 12) = ⟨sb.val, by omega⟩ := Fin.ext h.symm
              rw [this, hsb_val]⟩
          · exact hrem_match p hp
    · have hs1p_ne_sa : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ sa := fun he ↦ hs1p_ne (congrArg Fin.val he)
      have hs1p_ne_sb : (⟨s1p, hs1p_lt⟩ : Fin 4) ≠ sb := fun he ↦
        hr1_p ((congrArg Fin.val he).trans h).symm
      have hs1p_img : (D.edgePair.val ⟨s1p, by omega⟩).val = r0 := by
        have hlt := hoth' ⟨s1p, hs1p_lt⟩ hs1p_ne_sa hs1p_ne_sb
        rcases hall ⟨(D.edgePair.val ⟨s1p, by omega⟩).val, hlt⟩ with hm | hm | hm | hm
        · have happ : D.edgePair.val ⟨sa.val, by omega⟩ = ⟨s1p, by omega⟩ := by
            have : (⟨sa.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨s1p, by omega⟩ :=
              Fin.ext hm.symm
            rw [this, D.edgePair.apply_apply]
          have : uv.1 = s1p := hsa.symm.trans (congrArg Fin.val happ)
          omega
        · exact absurd (Fin.ext hm) (D.edgePair.apply_ne ⟨s1p, by omega⟩)
        · exact hm
        · have happ : D.edgePair.val ⟨sb.val, by omega⟩ = ⟨s1p, by omega⟩ := by
            have : (⟨sb.val, by omega⟩ : Fin 12) = D.edgePair.val ⟨s1p, by omega⟩ :=
              Fin.ext (h.trans hm.symm)
            rw [this, D.edgePair.apply_apply]
          have : uv.2 = s1p := hsb.symm.trans (congrArg Fin.val happ)
          omega
      refine hput _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (edgePairsNat_eq_canonPairs_of_list D _ (fun x ↦ (hcovs x).2.1) fun p hp ↦ ?_)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨huv1_lt, huv1_val⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by omega, hs1p_img⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨by omega, by
              have : (⟨r1, by omega⟩ : Fin 12) = ⟨sb.val, by omega⟩ := Fin.ext h.symm
              rw [this, hsb_val]⟩
          · exact hrem_match p hp
  rcases hidx with hdir | hrev
  · exact hmem_core s1 s2 hsne (congrArg Prod.fst hdir).symm (congrArg Prod.snd hdir).symm hoth
  · exact hmem_core s2 s1 hsne.symm (congrArg Prod.fst hrev).symm (congrArg Prod.snd hrev).symm
      (fun k hk2 hk1 ↦ hoth k hk1 hk2)

private lemma n3_lift_case2 (D : PDCode 3) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs)
    (hall4 : ∀ k : Fin 4, 4 ≤ (D.edgePair.val ⟨k.val, by omega⟩).val) :
    edgePairsNat D ∈ allLiftsNat t := by
  set sp : List (ℕ × ℕ) := if t then [(0, 1), (2, 3)] else [(0, 3), (1, 2)]
  set ab0 := sp.getD 0 (0, 0)
  set ab1 := sp.getD 1 (0, 0)
  have hsp := case2_sp_spec t
  have ha01 : ab0.1 < 4 := hsp.1
  have ha02 : ab0.2 < 4 := hsp.2.1
  have ha11 : ab1.1 < 4 := hsp.2.2.1
  have ha12 : ab1.2 < 4 := hsp.2.2.2.1
  have hsm0 : slotSmoothNat t ab0.1 = ab0.2 := hsp.2.2.2.2.1
  have hsm1 : slotSmoothNat t ab1.1 = ab1.2 := hsp.2.2.2.2.2.1
  have h01 : ab0.1 ≠ ab1.1 := hsp.2.2.2.2.2.2.2.2.1
  have h02 : ab0.1 ≠ ab1.2 := hsp.2.2.2.2.2.2.2.2.2.1
  have hcov4 : ∀ x : Fin 4, x.val = ab0.1 ∨ x.val = ab0.2 ∨ x.val = ab1.1 ∨ x.val = ab1.2 :=
    hsp.2.2.2.2.2.2.2.2.2.2.2.2
  let u0 : Fin 12 := D.edgePair.val ⟨ab0.1, by omega⟩
  let v0 : Fin 12 := D.edgePair.val ⟨ab0.2, by omega⟩
  let u1 : Fin 12 := D.edgePair.val ⟨ab1.1, by omega⟩
  let v1 : Fin 12 := D.edgePair.val ⟨ab1.2, by omega⟩
  have hu0_ge : 4 ≤ u0.val := hall4 ⟨ab0.1, ha01⟩
  have hv0_ge : 4 ≤ v0.val := hall4 ⟨ab0.2, ha02⟩
  have hu1_ge : 4 ≤ u1.val := hall4 ⟨ab1.1, ha11⟩
  have hv1_ge : 4 ≤ v1.val := hall4 ⟨ab1.2, ha12⟩
  have hL0 : pairLookupNat L0Pairs (u0.val - 4) = v0.val - 4 := by
    refine l0_pair_of_crossing_once D hh ho t hres hu0_ge hv0_ge ⟨ab0.1, ha01⟩
      (D.edgePair.apply_apply _) ?_
    have : (⟨slotSmoothNat t ab0.1, by
        have := (case1_others_spec t ⟨ab0.1, ha01⟩).1; omega⟩ : Fin 12) = ⟨ab0.2, by omega⟩ :=
      Fin.ext hsm0
    rw [this]
  have hL1 : pairLookupNat L0Pairs (u1.val - 4) = v1.val - 4 := by
    refine l0_pair_of_crossing_once D hh ho t hres hu1_ge hv1_ge ⟨ab1.1, ha11⟩
      (D.edgePair.apply_apply _) ?_
    have : (⟨slotSmoothNat t ab1.1, by
        have := (case1_others_spec t ⟨ab1.1, ha11⟩).1; omega⟩ : Fin 12) = ⟨ab1.2, by omega⟩ :=
      Fin.ext hsm1
    rw [this]
  obtain ⟨i0, hi0⟩ := (L0Pairs_iff_L0Shifted u0 v0 hu0_ge hv0_ge).1 hL0
  obtain ⟨i1, hi1⟩ := (L0Pairs_iff_L0Shifted u1 v1 hu1_ge hv1_ge).1 hL1
  have hi01_ne : i0 ≠ i1 := by
    intro heq; subst heq
    have hdisj : u0 ≠ u1 ∧ u0 ≠ v1 := by
      constructor
      · intro h
        exact h01 (congrArg Fin.val (D.edgePair.val.injective h))
      · intro h
        exact h02 (congrArg Fin.val (D.edgePair.val.injective h))
    rcases hi0 with h0 | h0 <;> rcases hi1 with h1 | h1
    · exact hdisj.1 (Fin.ext (congrArg Prod.fst (h0.symm.trans h1)))
    · exact hdisj.2 (Fin.ext (congrArg Prod.fst (h0.symm.trans h1)))
    · exact hdisj.2 (Fin.ext (congrArg Prod.snd (h0.symm.trans h1)))
    · exact hdisj.1 (Fin.ext (congrArg Prod.snd (h0.symm.trans h1)))
  have hcore : ∀ (i j : Fin 4) (hij : i.val < j.val) (bswap b1 b2 : Bool),
      (D.edgePair.val ⟨(if bswap then (ab1, ab0) else (ab0, ab1)).1.1, by
        cases bswap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).val =
        (if b1 then ((L0Shifted.getD i.val (0, 0)).2, (L0Shifted.getD i.val (0, 0)).1)
          else ((L0Shifted.getD i.val (0, 0)).1, (L0Shifted.getD i.val (0, 0)).2)).1 →
      (D.edgePair.val ⟨(if bswap then (ab1, ab0) else (ab0, ab1)).1.2, by
        cases bswap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).val =
        (if b1 then ((L0Shifted.getD i.val (0, 0)).2, (L0Shifted.getD i.val (0, 0)).1)
          else ((L0Shifted.getD i.val (0, 0)).1, (L0Shifted.getD i.val (0, 0)).2)).2 →
      (D.edgePair.val ⟨(if bswap then (ab1, ab0) else (ab0, ab1)).2.1, by
        cases bswap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).val =
        (if b2 then ((L0Shifted.getD j.val (0, 0)).2, (L0Shifted.getD j.val (0, 0)).1)
          else ((L0Shifted.getD j.val (0, 0)).1, (L0Shifted.getD j.val (0, 0)).2)).1 →
      (D.edgePair.val ⟨(if bswap then (ab1, ab0) else (ab0, ab1)).2.2, by
        cases bswap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩).val =
        (if b2 then ((L0Shifted.getD j.val (0, 0)).2, (L0Shifted.getD j.val (0, 0)).1)
          else ((L0Shifted.getD j.val (0, 0)).1, (L0Shifted.getD j.val (0, 0)).2)).2 →
      edgePairsNat D ∈ allLiftsNat t := by
    intro i j hij bswap b1 b2 hp11 hp12 hp21 hp22
    set uv1 := L0Shifted.getD i.val (0, 0)
    set uv2 := L0Shifted.getD j.val (0, 0)
    set rem := (List.range 4).filterMap fun k ↦
      if k != i.val && k != j.val then some (L0Shifted.getD k (0, 0)) else none
    set xy := if bswap then (ab1, ab0) else (ab0, ab1)
    set pq1 := if b1 then (uv1.2, uv1.1) else (uv1.1, uv1.2)
    set pq2 := if b2 then (uv2.2, uv2.1) else (uv2.1, uv2.2)
    set L := (pq1.1, xy.1.1) :: (xy.1.2, pq1.2) :: (pq2.1, xy.2.1) :: (xy.2.2, pq2.2) :: rem
    obtain ⟨hij_mem, hcov, hrem⟩ := case2_lists_cov_and_rem t bswap b1 b2 i j hij
    have hxy11_lt : xy.1.1 < 12 := by
      cases bswap <;> simp only [xy, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hxy12_lt : xy.1.2 < 12 := by
      cases bswap <;> simp only [xy, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hxy21_lt : xy.2.1 < 12 := by
      cases bswap <;> simp only [xy, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hxy22_lt : xy.2.2 < 12 := by
      cases bswap <;> simp only [xy, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpq11_lt : pq1.1 < 12 := by rw [← hp11]; exact Fin.is_lt _
    have hpq21_lt : pq2.1 < 12 := by rw [← hp21]; exact Fin.is_lt _
    have hpq11_val : (D.edgePair.val ⟨pq1.1, hpq11_lt⟩).val = xy.1.1 := by
      have : (⟨pq1.1, hpq11_lt⟩ : Fin 12) = D.edgePair.val ⟨xy.1.1, hxy11_lt⟩ :=
        Fin.ext hp11.symm
      rw [this, D.edgePair.apply_apply]
    have hpq21_val : (D.edgePair.val ⟨pq2.1, hpq21_lt⟩).val = xy.2.1 := by
      have : (⟨pq2.1, hpq21_lt⟩ : Fin 12) = D.edgePair.val ⟨xy.2.1, hxy21_lt⟩ :=
        Fin.ext hp21.symm
      rw [this, D.edgePair.apply_apply]
    have hmatch : ∀ p ∈ L, ∃ hp1 : p.1 < 12, (D.edgePair.val ⟨p.1, hp1⟩).val = p.2 := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hpq11_lt, hpq11_val⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hxy12_lt, hp12⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hpq21_lt, hpq21_val⟩
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hxy22_lt, hp22⟩
            · obtain ⟨ha4, ha12, hb4, hb12, h1, h2, h3, h4, _, _, _, _, hlk⟩ := hrem p hp
              have hge : 4 ≤ (D.edgePair.val ⟨p.1, ha12⟩).val := by
                by_contra hlt; push Not at hlt
                set k : Fin 4 := ⟨(D.edgePair.val ⟨p.1, ha12⟩).val, hlt⟩
                have hback : (D.edgePair.val ⟨k.val, by omega⟩).val = p.1 :=
                  congrArg Fin.val (D.edgePair.apply_apply ⟨p.1, ha12⟩)
                have hk_in : k.val = xy.1.1 ∨ k.val = xy.1.2 ∨ k.val = xy.2.1 ∨ k.val = xy.2.2 := by
                  cases bswap <;> dsimp only [xy] <;>
                    rcases hcov4 k with h | h | h | h <;> simp [h]
                rcases hk_in with hk | hk | hk | hk
                · have hfin : (⟨k.val, by omega⟩ : Fin 12) = ⟨xy.1.1, hxy11_lt⟩ := Fin.ext hk
                  rw [hfin, hp11] at hback
                  cases b1 <;> dsimp only [pq1] at hback <;>
                    [exact h1 hback.symm; exact h2 hback.symm]
                · have hfin : (⟨k.val, by omega⟩ : Fin 12) = ⟨xy.1.2, hxy12_lt⟩ := Fin.ext hk
                  rw [hfin, hp12] at hback
                  cases b1 <;> dsimp only [pq1] at hback <;>
                    [exact h2 hback.symm; exact h1 hback.symm]
                · have hfin : (⟨k.val, by omega⟩ : Fin 12) = ⟨xy.2.1, hxy21_lt⟩ := Fin.ext hk
                  rw [hfin, hp21] at hback
                  cases b2 <;> dsimp only [pq2] at hback <;>
                    [exact h3 hback.symm; exact h4 hback.symm]
                · have hfin : (⟨k.val, by omega⟩ : Fin 12) = ⟨xy.2.2, hxy22_lt⟩ := Fin.ext hk
                  rw [hfin, hp22] at hback
                  cases b2 <;> dsimp only [pq2] at hback <;>
                    [exact h4 hback.symm; exact h3 hback.symm]
              exact ⟨ha12, direct_arc_eq_of_L0Pairs D hh t hres ha4 ha12 hb4 hb12 hlk hge⟩
    have heq := edgePairsNat_eq_canonPairs_of_list D L hcov hmatch
    rw [heq]
    exact mem_allLiftsNat_of_case2 t hij_mem
      (by cases bswap <;> dsimp only [xy] <;>
        [exact List.mem_cons_self; exact List.mem_cons_of_mem _ List.mem_cons_self])
      (by cases b1 <;> dsimp only [pq1] <;>
        [exact List.mem_cons_self; exact List.mem_cons_of_mem _ List.mem_cons_self])
      (by cases b2 <;> dsimp only [pq2] <;>
        [exact List.mem_cons_self; exact List.mem_cons_of_mem _ List.mem_cons_self])
  have hlt_or : i0.val < i1.val ∨ i1.val < i0.val := by
    have : i0.val ≠ i1.val := fun h ↦ hi01_ne (Fin.ext h)
    omega
  rcases hlt_or with hij | hji
  · rcases hi0 with h0 | h0 <;> rcases hi1 with h1 | h1
    · exact hcore i0 i1 hij false false false
        (congrArg Prod.fst h0).symm (congrArg Prod.snd h0).symm
        (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
    · exact hcore i0 i1 hij false false true
        (congrArg Prod.fst h0).symm (congrArg Prod.snd h0).symm
        (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
    · exact hcore i0 i1 hij false true false
        (congrArg Prod.snd h0).symm (congrArg Prod.fst h0).symm
        (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
    · exact hcore i0 i1 hij false true true
        (congrArg Prod.snd h0).symm (congrArg Prod.fst h0).symm
        (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
  · rcases hi0 with h0 | h0 <;> rcases hi1 with h1 | h1
    · exact hcore i1 i0 hji true false false
        (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
        (congrArg Prod.fst h0).symm (congrArg Prod.snd h0).symm
    · exact hcore i1 i0 hji true true false
        (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
        (congrArg Prod.fst h0).symm (congrArg Prod.snd h0).symm
    · exact hcore i1 i0 hji true false true
        (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
        (congrArg Prod.snd h0).symm (congrArg Prod.fst h0).symm
    · exact hcore i1 i0 hji true true true
        (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
        (congrArg Prod.snd h0).symm (congrArg Prod.fst h0).symm

private lemma n3_even_out_count (D : PDCode 3) :
    (∀ k : Fin 4, (D.edgePair.val ⟨k.val, by omega⟩).val < 4) ∨
    (∃ s1 s2 : Fin 4, s1 ≠ s2 ∧
      4 ≤ (D.edgePair.val ⟨s1.val, by omega⟩).val ∧
      4 ≤ (D.edgePair.val ⟨s2.val, by omega⟩).val ∧
      ∀ k : Fin 4, k ≠ s1 → k ≠ s2 → (D.edgePair.val ⟨k.val, by omega⟩).val < 4) ∨
    (∀ k : Fin 4, 4 ≤ (D.edgePair.val ⟨k.val, by omega⟩).val) := by
  classical
  let S : Finset (Fin 4) :=
    Finset.univ.filter (fun k : Fin 4 ↦ 4 ≤ (D.edgePair.val ⟨k.val, by omega⟩).val)
  let T : Finset (Fin 4) := Finset.univ \ S
  have hT_mem : ∀ k : Fin 4, k ∈ T ↔ (D.edgePair.val ⟨k.val, by omega⟩).val < 4 := by
    intro k; simp [T, S]
  have hT_map : ∀ k ∈ T, ∃ k' ∈ T, k' ≠ k ∧
      (D.edgePair.val ⟨k.val, by omega⟩).val = k'.val ∧
      (D.edgePair.val ⟨k'.val, by omega⟩).val = k.val := by
    intro k hk
    have hlt := (hT_mem k).1 hk
    let k' : Fin 4 := ⟨(D.edgePair.val ⟨k.val, by omega⟩).val, hlt⟩
    have hback : (D.edgePair.val ⟨k'.val, by omega⟩).val = k.val :=
      congrArg Fin.val (D.edgePair.apply_apply ⟨k.val, by omega⟩)
    refine ⟨k', (hT_mem k').2 (by omega), fun heq ↦ ?_, rfl, hback⟩
    exact D.edgePair.apply_ne ⟨k.val, by omega⟩ (Fin.ext (congrArg (Fin.val (n := 4)) heq))
  have hT_ne1 : T.card ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    obtain ⟨a', ha', hne, _, _⟩ := hT_map a (by rw [ha]; simp)
    rw [ha, Finset.mem_singleton] at ha'
    exact hne ha'
  have hT_ne3 : T.card ≠ 3 := by
    intro h3
    obtain ⟨a, b, c, hab, hac, hbc, hTabc⟩ := Finset.card_eq_three.1 h3
    obtain ⟨a', ha', hna, ha_val, ha'_val⟩ := hT_map a (by rw [hTabc]; simp)
    have ha'_bc : a' = b ∨ a' = c := by
      rw [hTabc] at ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact absurd rfl hna
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha'_bc with rfl | rfl
    · obtain ⟨c', hc', hnc, hc_val, _⟩ := hT_map c (by rw [hTabc]; simp)
      rw [hTabc] at hc'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl
      · have := congrArg (Fin.val (n := 12)) (D.edgePair.val.injective
          (Fin.ext (hc_val.trans ha'_val.symm)))
        exact hbc (Fin.ext this.symm)
      · have := congrArg (Fin.val (n := 12)) (D.edgePair.val.injective
          (Fin.ext (hc_val.trans ha_val.symm)))
        exact hac (Fin.ext this.symm)
      · exact hnc rfl
    · obtain ⟨b', hb', hnb, hb_val, _⟩ := hT_map b (by rw [hTabc]; simp)
      rw [hTabc] at hb'; simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with rfl | rfl | rfl
      · have := congrArg (Fin.val (n := 12)) (D.edgePair.val.injective
          (Fin.ext (hb_val.trans ha'_val.symm)))
        exact hbc (Fin.ext this)
      · exact hnb rfl
      · have := congrArg (Fin.val (n := 12)) (D.edgePair.val.injective
          (Fin.ext (hb_val.trans ha_val.symm)))
        exact hab (Fin.ext this.symm)
  have hsum : S.card + T.card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [T, Fintype.card_fin] using add_comm T.card S.card ▸ this
  have hS_cases : S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by omega
  rcases hS_cases with h0 | h2 | h4
  · left
    intro k
    have hk : k ∉ S := by rw [Finset.card_eq_zero.1 h0]; simp
    have hkT : k ∈ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hk⟩
    exact (hT_mem k).1 hkT
  · right; left
    obtain ⟨s1, s2, hsne, hS⟩ := Finset.card_eq_two.1 h2
    refine ⟨s1, s2, hsne, ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · have : s1 ∈ S := by rw [hS]; simp
      exact (Finset.mem_filter.1 this).2
    · have : s2 ∈ S := by rw [hS]; simp
      exact (Finset.mem_filter.1 this).2
    · have hk : k ∉ S := by rw [hS]; simp [hk1, hk2]
      exact (hT_mem k).1 (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hk⟩)
  · right; right
    intro k
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using h4)
    have : k ∈ S := by rw [hSuniv]; simp
    exact (Finset.mem_filter.1 this).2

/-- Every normalized `3`-crossing diagram whose crossing-`0` resolution at state `t` produces
`L0Pairs` has its canonical arc-pair list in `allLiftsNat t`. -/
lemma n3_edgePairsNat_mem_allLiftsNat (D : PDCode 3) (hh : D.halfEdge = 1)
    (ho : ∀ i, D.overPair i = true) (t : Bool)
    (hres : edgePairsNat (D.resolveCrossing 0 t) = L0Pairs) :
    edgePairsNat D ∈ allLiftsNat t := by
  rcases n3_even_out_count D with h0 | ⟨s1, s2, hsne, hs1, hs2, hoth⟩ | h4
  · exact n3_lift_case0 D hh t hres h0
  · exact n3_lift_case1 D hh ho t hres s1 s2 hsne hs1 hs2 hoth
  · exact n3_lift_case2 D hh ho t hres h4

end PaperLib.KhovanovHomotopy
