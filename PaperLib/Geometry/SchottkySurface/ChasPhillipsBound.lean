/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SchottkySurface.TorusOpenChain

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chas–Phillips Self-Intersection Bound on the Once-Punctured Torus

Combinatorial proof of the Chas–Phillips sharp upper bound on the self-intersection number of a
primitive closed geodesic on a once-punctured torus (`SymbolicCoding.torusOrder`), together with
the family of sharpness witnesses $a^p b^q$.

## Main declarations
`wordSelfIntersection_torusOrder_le_even`, `wordSelfIntersection_torusOrder_le_odd`,
`curveSelfIntersection_torusOrder_le_even`, `curveSelfIntersection_torusOrder_le_odd`,
`curveSelfIntersection_chas_phillips`, `torusWitnessWord`, `torusWitnessCurve`,
`wordSelfIntersection_torusWitnessWord`, `curveSelfIntersection_torusWitnessCurve`,
`exists_chas_phillips_sharp_even`, `exists_chas_phillips_sharp_odd`.
-/

@[expose] public section
namespace SymbolicCoding
open FreeGroup
open FreeGroup.SignedGen (bar bar_bar bar_fst bar_snd bar_mk bar_ne_self)

/-! ### Generator Sign-Flip Symmetries and Chas–Phillips Bound -/

section SignFlipSymmetry

private lemma getElem_fin_congr {α : Type*} (w : List α) {i j : Fin w.length} (h : i = j) :
    w[i.val] = w[j.val] := by subst h; rfl

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | exact absurd rfl h | rfl

private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x <;> first | rfl | exact absurd rfl h

private lemma liftWord_eq_shiftInt (w : List (Fin 2 × Bool)) (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (i : Fin w.length) :
    liftWord w hne hcr i = shiftInt (i.val : ℤ) (periodicBiWord w hne hcr) := rfl

private def flipGen (s : Fin 2) (x : Fin 2 × Bool) : Fin 2 × Bool :=
  if x.1 = s then bar x else x

private lemma flipGen_invol (s : Fin 2) (x : Fin 2 × Bool) : flipGen s (flipGen s x) = x := by
  by_cases h : x.1 = s <;> simp [flipGen, h]

private lemma flipGen_injective (s : Fin 2) : Function.Injective (flipGen s) :=
  Function.Involutive.injective (flipGen_invol s)

private lemma flipGen_bar (s : Fin 2) (x : Fin 2 × Bool) :
    flipGen s (bar x) = bar (flipGen s x) := by
  by_cases h : x.1 = s <;> simp [flipGen, h]

private lemma flipGen_fst (s : Fin 2) (x : Fin 2 × Bool) : (flipGen s x).1 = x.1 := by
  by_cases h : x.1 = s <;> simp [flipGen, h]

private lemma isCyclicallyReduced_map_flipGen (s : Fin 2) {w : List (Fin 2 × Bool)}
    (hcr : IsCyclicallyReduced w) : IsCyclicallyReduced (w.map (flipGen s)) := by
  rw [isCyclicallyReduced_iff_forall_fin] at hcr ⊢
  intro k
  have hk : k.val < w.length := by simpa using k.isLt
  have hfn : (finNext (⟨k.val, hk⟩ : Fin w.length)).val = (finNext k).val := by simp [finNext_val]
  simp only [List.getElem_map, ← flipGen_bar]
  exact fun heq ↦ hcr ⟨k.val, hk⟩ (by simpa [hfn] using flipGen_injective s heq)

private lemma not_isProperPower_map_flipGen (s : Fin 2) {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    ¬ Group.IsProperPower (mk (w.map (flipGen s))) := by
  have hne' : w.map (flipGen s) ≠ [] := by simpa using hne
  rw [not_isProperPower_mk_iff_minimal_period hne' (isCyclicallyReduced_map_flipGen s hcr)]
  intro d hd0 hdl hsh
  refine (not_isProperPower_mk_iff_minimal_period hne hcr).mp hprim d hd0 (by simpa using hdl)
    (BiInfiniteReducedWord.ext fun n ↦ ?_)
  have hn := congrArg (fun X : BiInfiniteReducedWord (Fin 2) ↦ X n) hsh
  simp only [shiftInt_apply, periodicBiWord_apply, List.length_map, List.getElem_map] at hn
  exact flipGen_injective s hn

private def mapInfFlip (s : Fin 2) (u : InfiniteReducedWord (Fin 2)) :
    InfiniteReducedWord (Fin 2) where
  toFun n := flipGen s (u n)
  reduced n := by rw [← flipGen_bar]; exact fun h ↦ u.reduced n (flipGen_injective s h)

private def mapBiFlip (s : Fin 2) (u : BiInfiniteReducedWord (Fin 2)) :
    BiInfiniteReducedWord (Fin 2) where
  toFun n := flipGen s (u n)
  reduced n := by rw [← flipGen_bar]; exact fun h ↦ u.reduced n (flipGen_injective s h)

private def flippedOrder (s : Fin 2) : Fin 2 × Bool ≃ Fin 4 :=
  if s = 0 then rotOrder 3 (revOrder torusOrder) else rotOrder 1 (revOrder torusOrder)

private lemma torusOrder_flipGen (s : Fin 2) (x : Fin 2 × Bool) :
    torusOrder (flipGen s x) = flippedOrder s x := by
  rcases x with ⟨a, b⟩; fin_cases s <;> fin_cases a <;> cases b <;> decide

private lemma birmanSeriesLt_mapInfFlip (s : Fin 2) (base : Fin 2 × Bool)
    (u v : InfiniteReducedWord (Fin 2)) :
    birmanSeriesLt torusOrder (flipGen s base) (mapInfFlip s u) (mapInfFlip s v) ↔
      birmanSeriesLt (flippedOrder s) base u v := by
  have hcr (b x) : cyclicRank torusOrder (flipGen s b) (flipGen s x) =
      cyclicRank (flippedOrder s) b x := by simp only [cyclicRank_def, torusOrder_flipGen]
  constructor <;> rintro ⟨k, hk_eq, hk_lt⟩ <;> refine ⟨k, ?_, ?_⟩
  · exact fun i hi ↦ flipGen_injective s (hk_eq i hi)
  · rcases k with _ | m <;> simpa [mapInfFlip, ← flipGen_bar, hcr] using hk_lt
  · exact fun i hi ↦ congrArg (flipGen s) (hk_eq i hi)
  · rcases k with _ | m <;> simpa [mapInfFlip, ← flipGen_bar, hcr] using hk_lt

private lemma isChordLinking_mapBiFlip (s : Fin 2) (u v : BiInfiniteReducedWord (Fin 2)) :
    IsChordLinking torusOrder (mapBiFlip s u) (mapBiFlip s v) ↔
      IsChordLinking torusOrder u v := by
  have hpos (x) : posRay (mapBiFlip s x) = mapInfFlip s (posRay x) :=
    InfiniteReducedWord.ext fun _ ↦ rfl
  have hneg (x) : negRay (mapBiFlip s x) = mapInfFlip s (negRay x) :=
    InfiniteReducedWord.ext fun n ↦ by
      simpa [negRay_apply, mapBiFlip, mapInfFlip] using (flipGen_bar s _).symm
  have htri (a b c) : IsCyclicThreeLt torusOrder (mapInfFlip s a) (mapInfFlip s b)
      (mapInfFlip s c) ↔ IsCyclicThreeLt (flippedOrder s) a b c := by
    rw [isCyclicThreeLt_indep_base torusOrder (flipGen s genA),
      isCyclicThreeLt_indep_base (flippedOrder s) genA]
    simp only [birmanSeriesLt_mapInfFlip]
  have ho' : IsChordLinking (flippedOrder s) u v ↔ IsChordLinking torusOrder u v := by
    fin_cases s <;> simp only [flippedOrder, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, isChordLinking_indep_rot, isChordLinking_revOrder]
  rw [← ho']; simp only [isChordLinking_def, hpos, hneg, htri]

private lemma wordSelfIntersection_map_flipGen (s : Fin 2) {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) :
    wordSelfIntersection torusOrder (w.map (flipGen s)) = wordSelfIntersection torusOrder w := by
  have hne' : w.map (flipGen s) ≠ [] := by simpa using hne
  have hcr' := isCyclicallyReduced_map_flipGen s hcr
  rw [wordSelfIntersection_eq torusOrder hne' hcr', wordSelfIntersection_eq torusOrder hne hcr]
  let e : Fin (w.map (flipGen s)).length ≃ Fin w.length := finCongr (List.length_map _)
  let mapP {n m : ℕ} (f : Fin n ≃ Fin m) (p : DistinctPair n) : DistinctPair m :=
    ⟨Sym2.map f p.val, by
      rcases p with ⟨sp, hsp⟩
      induction sp using Sym2.ind with | _ i j => simpa [Sym2.mk_isDiag_iff] using hsp⟩
  let eqP : DistinctPair (w.map (flipGen s)).length ≃ DistinctPair w.length :=
    ⟨mapP e, mapP e.symm, fun p ↦ Subtype.ext (by simp [mapP, Sym2.map_map]),
      fun p ↦ Subtype.ext (by simp [mapP, Sym2.map_map])⟩
  have hfn (i : Fin (w.map (flipGen s)).length) : e (finNext i) = finNext (e i) := by
    ext; simp [e, finNext_val]
  have hfn' (i : Fin w.length) : e.symm (finNext i) = finNext (e.symm i) :=
    e.injective (by simp [hfn])
  have hfwd (p q) (hs : pairStep (w.map (flipGen s)) p q) : pairStep w (eqP p) (eqP q) := by
    rcases hs with ⟨k, m, hkm, hval, hp, hq⟩ | ⟨k, m, hkm, hval, hp, hq⟩
    · refine Or.inl ⟨e k, e m, fun h ↦ hkm (e.injective h), ?_,
        by change Sym2.map e p.val = _; rw [hp, Sym2.map_mk],
        by change Sym2.map e q.val = _; rw [hq, Sym2.map_mk, hfn, hfn]⟩
      simp only [List.getElem_map] at hval; exact flipGen_injective s hval
    · refine Or.inr ⟨e k, e m, fun h ↦ hkm (e.injective h), ?_,
        by change Sym2.map e p.val = _; rw [hp, Sym2.map_mk, hfn],
        by change Sym2.map e q.val = _; rw [hq, Sym2.map_mk, hfn]⟩
      simp only [List.getElem_map, ← flipGen_bar] at hval; exact flipGen_injective s hval
  have hbwd (p q) (hs : pairStep w p q) :
      pairStep (w.map (flipGen s)) (eqP.symm p) (eqP.symm q) := by
    rcases hs with ⟨k, m, hkm, hval, hp, hq⟩ | ⟨k, m, hkm, hval, hp, hq⟩
    · refine Or.inl ⟨e.symm k, e.symm m, fun h ↦ hkm (e.symm.injective h), ?_,
        by change Sym2.map e.symm p.val = _; rw [hp, Sym2.map_mk],
        by change Sym2.map e.symm q.val = _; rw [hq, Sym2.map_mk, hfn', hfn']⟩
      simp only [List.getElem_map]; exact congrArg (flipGen s) hval
    · refine Or.inr ⟨e.symm k, e.symm m, fun h ↦ hkm (e.symm.injective h), ?_,
        by change Sym2.map e.symm p.val = _; rw [hp, Sym2.map_mk, hfn'],
        by change Sym2.map e.symm q.val = _; rw [hq, Sym2.map_mk, hfn']⟩
      simp only [List.getElem_map, ← flipGen_bar]; exact congrArg (flipGen s) hval
  have hlift_rel {a b : List (Fin 2 × Bool)} (g : DistinctPair a.length → DistinctPair b.length)
      (hs : ∀ p q, pairStep a p q → pairStep b (g p) (g q)) {p q} (h : pairEquiv a p q) :
      pairEquiv b (g p) (g q) := by
    induction h with
    | rel _ _ h' => exact .rel _ _ (hs _ _ h')
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact .trans _ _ _ i1 i2
  have hrel (p q) : pairEquiv (w.map (flipGen s)) p q ↔ pairEquiv w (eqP p) (eqP q) :=
    ⟨hlift_rel eqP hfwd, fun h ↦ by simpa using hlift_rel eqP.symm hbwd h⟩
  have hlift (i) : liftWord (w.map (flipGen s)) hne' hcr' i =
      mapBiFlip s (liftWord w hne hcr (e i)) :=
    BiInfiniteReducedWord.ext fun _ ↦ by
      simp [liftWord_eq_shiftInt, mapBiFlip, periodicBiWord_apply, e]
  refine Nat.card_congr (Equiv.subtypeEquiv (Quotient.congr eqP hrel) fun c ↦ ?_)
  induction c using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨sp, hsp⟩
    induction sp using Sym2.ind with
    | _ i j =>
      change IsChordLinking torusOrder (liftWord (w.map (flipGen s)) hne' hcr' i)
          (liftWord (w.map (flipGen s)) hne' hcr' j) ↔
        IsChordLinking torusOrder (liftWord w hne hcr (e i)) (liftWord w hne hcr (e j))
      rw [hlift i, hlift j, isChordLinking_mapBiFlip]

private def optFlip (b : Bool) (s : Fin 2) (w : List (Fin 2 × Bool)) : List (Fin 2 × Bool) :=
  if b then w.map (flipGen s) else w

private lemma optFlip_props (b : Bool) (s : Fin 2) {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    (optFlip b s w).length = w.length ∧ optFlip b s w ≠ [] ∧
    IsCyclicallyReduced (optFlip b s w) ∧ ¬ Group.IsProperPower (mk (optFlip b s w)) ∧
    wordSelfIntersection torusOrder (optFlip b s w) = wordSelfIntersection torusOrder w ∧
    letterCountA (optFlip b s w) = letterCountA w ∧
    letterCountB (optFlip b s w) = letterCountB w := by
  cases b
  · exact ⟨rfl, hne, hcr, hprim, rfl, rfl, rfl⟩
  · exact ⟨List.length_map _, by simpa [optFlip] using hne, isCyclicallyReduced_map_flipGen s hcr,
      not_isProperPower_map_flipGen s hne hcr hprim, wordSelfIntersection_map_flipGen s hne hcr,
      letterCountA_map_of_fst_eq (flipGen_fst s) w,
      letterCountB_map_of_fst_eq (flipGen_fst s) w⟩

private lemma optFlip_getElem (b : Bool) (s : Fin 2) (w : List (Fin 2 × Bool)) {i : ℕ}
    (hi : i < (optFlip b s w).length) :
    (optFlip b s w)[i] =
      if b then flipGen s (w[i]'(by cases b <;> simpa [optFlip] using hi))
      else w[i]'(by cases b <;> simpa [optFlip] using hi) := by
  cases b <;> simp [optFlip]

private lemma wordSelfIntersection_torusOrder_le_prod {w : List (Fin 2 × Bool)}
    (hne : w ≠ []) (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) :
    wordSelfIntersection torusOrder w ≤ (letterCountA w - 1) * (letterCountB w - 1) := by
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hne
  by_cases hsingle : letterCountA w = 0 ∨ letterCountB w = 0
  · have hsame_fst (i j : Fin w.length) : w[i.val].1 = w[j.val].1 := by
      have hall (c : Fin 2) (hz : w.countP (fun x ↦ x.1 == c) = 0) (k : Fin w.length) :
          w[k.val].1 ≠ c := fun heq ↦ by
        have hp : 0 < w.countP (fun x ↦ x.1 == c) :=
          List.countP_pos_iff.mpr ⟨w[k.val], List.getElem_mem k.isLt, by simp [heq]⟩
        omega
      rcases hsingle with hA0 | hB0
      · rw [fin2_eq_one_of_ne_zero (hall 0 (by rwa [← letterCountA_def]) i),
          fin2_eq_one_of_ne_zero (hall 0 (by rwa [← letterCountA_def]) j)]
      · rw [fin2_eq_zero_of_ne_one (hall 1 (by rwa [← letterCountB_def]) i),
          fin2_eq_zero_of_ne_one (hall 1 (by rwa [← letterCountB_def]) j)]
    have hconst (i : Fin w.length) : w[i.val] = w[0] := by
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => rfl
      | succ k ih =>
        have hk : k < w.length := by omega
        have hstep := (isCyclicallyReduced_iff_forall_fin w).mp hcr ⟨k, hk⟩
        simp only [Nat.mod_eq_of_lt hn] at hstep
        have hfst : w[k + 1].1 = w[k].1 := hsame_fst ⟨k + 1, hn⟩ ⟨k, hk⟩
        have hsnd : w[k + 1].2 = w[k].2 := by
          by_contra hns; apply hstep; exact Prod.ext (by rw [bar_fst]; exact hfst)
            (by simp only [bar_snd]; cases h1 : w[k + 1].2 <;> cases h2 : w[k].2 <;> simp_all)
        rw [Prod.ext hfst hsnd, ih hk]
    have hlen1 : w.length = 1 := by
      by_contra hne1
      refine (not_isProperPower_mk_iff_minimal_period hne hcr).mp hprim 1 (by omega) (by omega)
        (BiInfiniteReducedWord.ext fun n ↦ ?_)
      simp only [shiftInt_apply, periodicBiWord_apply]
      exact (hconst ⟨_, mod_toNat_lt hlen_pos _⟩).trans (hconst ⟨_, mod_toNat_lt hlen_pos _⟩).symm
    rw [wordSelfIntersection_eq torusOrder hne hcr]
    have : IsEmpty {c : Quotient (pairEquivSetoid w) // isLinkingClass torusOrder w hne hcr c} :=
      ⟨fun ⟨c, _⟩ ↦ by
        induction c using Quotient.inductionOn with
        | _ p =>
          rcases p with ⟨sp, hsp⟩
          induction sp using Sym2.ind with
          | _ i j => exact hsp (by simp [Fin.ext (by omega : i.val = j.val)])⟩
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  · push Not at hsingle; obtain ⟨hA_pos, hB_pos⟩ := hsingle
    have hex (c : Fin 2) (hp : w.countP (fun x ↦ x.1 == c) ≠ 0) :
        ∃ i : Fin w.length, w[i.val].1 = c := by
      obtain ⟨x, hx_mem, hxc⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hp)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_mem
      exact ⟨⟨i, hi⟩, by simpa using hxc⟩
    have htrans : ∃ r : Fin w.length, w[r.val].1 = 0 ∧ w[(finPrev r).val].1 = 1 := by
      by_contra hnone; push Not at hnone
      obtain ⟨i0, hi0⟩ := hex 0 (by rwa [← letterCountA_def])
      obtain ⟨j0, hj0⟩ := hex 1 (by rwa [← letterCountB_def])
      have hall1 (k : ℕ) : (w[(j0.val + k) % w.length]'(Nat.mod_lt _ hlen_pos)).1 = 1 := by
        induction k with
        | zero => simpa [Nat.mod_eq_of_lt j0.isLt] using hj0
        | succ m ih =>
          set r : Fin w.length := ⟨(j0.val + m + 1) % w.length, Nat.mod_lt _ hlen_pos⟩
          have hpr : finPrev r = ⟨(j0.val + m) % w.length, Nat.mod_lt _ hlen_pos⟩ := by
            have hfn : finNext (⟨(j0.val + m) % w.length, Nat.mod_lt _ hlen_pos⟩ : Fin w.length) =
                r := Fin.ext (by simp [r, finNext_val, Nat.mod_add_mod])
            simpa [hfn] using finPrev_finNext (⟨(j0.val + m) % w.length, Nat.mod_lt _ hlen_pos⟩ :
              Fin w.length)
          have h1 : w[(finPrev r).val].1 = 1 := by rw [getElem_fin_congr w hpr]; exact ih
          exact fin2_eq_one_of_ne_zero fun h0 ↦ hnone r h0 h1
      have hreach := hall1 (i0.val + w.length - j0.val)
      have hidx : (j0.val + (i0.val + w.length - j0.val)) % w.length = i0.val := by
        rw [show j0.val + (i0.val + w.length - j0.val) = i0.val + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      have h1 : w[i0.val].1 = 1 := by simpa [hidx] using hreach
      rw [hi0] at h1; exact absurd h1 (by decide)
    obtain ⟨r, hr0, hr1⟩ := htrans
    set w1 := w.rotate r.val
    have hw1_len : w1.length = w.length := List.length_rotate w r.val
    have hw1_ge2 : 2 ≤ w1.length := by have := letterCountA_add_letterCountB w; omega
    have hw1_ne : w1 ≠ [] := by simpa [w1] using hne
    have hw1_cr : IsCyclicallyReduced w1 := IsCyclicallyReduced.rotate hcr r.val
    have hw1_prim : ¬ Group.IsProperPower (mk w1) := fun hpow ↦ by
      have hconj : IsConj (mk w1) (mk w) :=
        (isConj_mk_iff_isRotated hw1_cr hcr).mpr ⟨w.length - r.val, by
          simp [w1, List.rotate_rotate, Nat.add_sub_cancel' (Nat.le_of_lt r.isLt)]⟩
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      exact hprim (by rwa [← hg, Group.isProperPower_conj_iff])
    have hw1_0 : (w1[0]'(by omega)).1 = 0 := by
      simp [w1, List.getElem_rotate, Nat.mod_eq_of_lt r.isLt, hr0]
    have hw1_last : (w1[w1.length - 1]'(by omega)).1 = 1 := by
      simp only [w1, List.getElem_rotate, List.length_rotate]
      have hidx : (w.length - 1 + r.val) % w.length = (finPrev r).val := by
        simp [finPrev_val, Nat.add_comm]
      simpa [hidx] using hr1
    set b0 := (w1[0]'(by omega)).2
    set w2 := optFlip b0 0 w1
    obtain ⟨hw2_len, hw2_ne, hw2_cr, hw2_prim, hw2_si, hw2_cA, hw2_cB⟩ :=
      optFlip_props b0 0 hw1_ne hw1_cr hw1_prim
    change w2.length = w1.length at hw2_len
    have hw2_0 : w2[0]'(by omega) = genABar := by
      rw [optFlip_getElem]; split_ifs with hb
      · simp only [flipGen, hw1_0, ↓reduceIte]
        exact Prod.ext (by simp [bar_fst, hw1_0]) (by simp [bar_snd, show w1[0].2 = true from hb])
      · exact Prod.ext hw1_0 (Bool.eq_false_iff.mpr hb)
    have hw2_last_fst : (w2[w2.length - 1]'(by omega)).1 = 1 := by
      rw [optFlip_getElem]; simp only [hw2_len]; split_ifs <;> simp [flipGen_fst, hw1_last]
    set b1 := (w2[w2.length - 1]'(by omega)).2
    set w3 := optFlip b1 1 w2
    obtain ⟨hw3_len, hw3_ne, hw3_cr, hw3_prim, hw3_si, hw3_cA, hw3_cB⟩ :=
      optFlip_props b1 1 hw2_ne hw2_cr hw2_prim
    change w3.length = w2.length at hw3_len
    have hw3_0 : w3[0]'(by omega) = genABar := by
      rw [optFlip_getElem]; split_ifs <;> simp [hw2_0, flipGen]
    have hw3_last : w3[w3.length - 1]'(by omega) = genBBar := by
      rw [optFlip_getElem]; simp only [hw3_len]; split_ifs with hb
      · simp only [flipGen, hw2_last_fst, ↓reduceIte]
        exact Prod.ext (by simp [bar_fst, hw2_last_fst])
          (by simp [bar_snd, show w2[w2.length - 1].2 = true from hb])
      · exact Prod.ext hw2_last_fst (Bool.eq_false_iff.mpr hb)
    have hcA3 : letterCountA w3 = letterCountA w := by
      rw [hw3_cA, hw2_cA]; exact letterCountA_perm (List.rotate_perm w r.val)
    have hcB3 : letterCountB w3 = letterCountB w := by
      rw [hw3_cB, hw2_cB]; exact letterCountB_perm (List.rotate_perm w r.val)
    rw [show wordSelfIntersection torusOrder w = wordSelfIntersection torusOrder w3 by
      rw [hw3_si, hw2_si, wordSelfIntersection_rotate], ← hcA3, ← hcB3]
    exact wordSelfIntersection_torusOrder_le_prod_of_ends (by omega) hw3_cr hw3_prim hw3_0 hw3_last

end SignFlipSymmetry

/-! ### Chas–Phillips Upper Bounds -/

section ChasPhillipsTheorems

private lemma nat_four_mul_add_sq_diff (a b : ℕ) :
    4 * (a * b) + (if a ≤ b then b - a else a - b) ^ 2 = (a + b) ^ 2 := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; simp [h]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h); simp [h]; ring

private lemma nat_mul_le_sq_div_four {a b n : ℕ} (hsum : a + b = n) (heven : Even n) :
    a * b ≤ n ^ 2 / 4 := by
  obtain ⟨k, rfl⟩ := heven
  have h1 := nat_four_mul_add_sq_diff a b; rw [hsum] at h1
  have hsq : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  rw [hsq] at h1 ⊢; rw [Nat.mul_div_right _ (by decide : 0 < 4)]; omega

private lemma nat_mul_le_odd_div_four {a b n : ℕ} (hsum : a + b = n) (hodd : Odd n) :
    a * b ≤ (n + 1) * (n - 1) / 4 := by
  obtain ⟨k, rfl⟩ := hodd
  set d := if a ≤ b then b - a else a - b
  have hdiff : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have h1 : 4 * (a * b) + d ^ 2 = (2 * k + 1) ^ 2 := by
    simpa [d, hsum] using nat_four_mul_add_sq_diff a b
  have h2 : 1 ≤ d ^ 2 := by simpa [sq] using Nat.mul_le_mul hdiff hdiff
  have hdiv : (2 * k + 1 + 1) * (2 * k + 1 - 1) = 4 * (k * (k + 1)) := by
    rw [Nat.add_sub_cancel]; ring
  rw [hdiv, Nat.mul_div_right _ (by decide : 0 < 4)]
  have h4 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  omega

/-- Chas–Phillips upper bound for an even-length primitive cyclically reduced word on the
once-punctured torus: `i(w, w) ≤ (|w| - 2)² / 4`. -/
theorem wordSelfIntersection_torusOrder_le_even {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) (heven : Even w.length) :
    wordSelfIntersection torusOrder w ≤ (w.length - 2) ^ 2 / 4 := by
  refine (wordSelfIntersection_torusOrder_le_prod hne hcr hprim).trans ?_
  have hsum := letterCountA_add_letterCountB w
  by_cases h0 : letterCountA w = 0 ∨ letterCountB w = 0
  · rcases h0 with h | h <;> simp [h]
  · obtain ⟨k, hk⟩ := heven; exact nat_mul_le_sq_div_four (by omega) ⟨k - 1, by omega⟩

/-- Chas–Phillips upper bound for an odd-length primitive cyclically reduced word on the
once-punctured torus: `i(w, w) ≤ (|w| - 1)(|w| - 3) / 4`. -/
theorem wordSelfIntersection_torusOrder_le_odd {w : List (Fin 2 × Bool)} (hne : w ≠ [])
    (hcr : IsCyclicallyReduced w) (hprim : ¬ Group.IsProperPower (mk w)) (hodd : Odd w.length) :
    wordSelfIntersection torusOrder w ≤ (w.length - 1) * (w.length - 3) / 4 := by
  refine (wordSelfIntersection_torusOrder_le_prod hne hcr hprim).trans ?_
  have hsum := letterCountA_add_letterCountB w
  by_cases h0 : letterCountA w = 0 ∨ letterCountB w = 0
  · rcases h0 with h | h <;> simp [h]
  · obtain ⟨k, hk⟩ := hodd
    have hge3 : 3 ≤ w.length := by omega
    have hodd2 : Odd (w.length - 2) := ⟨k - 1, by omega⟩
    have hle := nat_mul_le_odd_div_four (a := letterCountA w - 1) (b := letterCountB w - 1)
      (by omega) hodd2
    rwa [show w.length - 2 + 1 = w.length - 1 by omega,
      show w.length - 2 - 1 = w.length - 3 by omega] at hle

private lemma exists_word_of_isPrimitiveCurve {γ : UnorientedCurve (FreeGroup (Fin 2))}
    (hprim : IsPrimitiveCurve γ) :
    ∃ w : List (Fin 2 × Bool), w ≠ [] ∧ IsCyclicallyReduced w ∧ ¬ Group.IsProperPower (mk w) ∧
      w.length = combinatorialLength γ ∧
      curveSelfIntersection torusOrder γ = wordSelfIntersection torusOrder w := by
  induction γ using Quotient.inductionOn with
  | _ x =>
    change ¬ Group.IsProperPower x at hprim
    set w := reduceCyclically x.toWord
    have hcr : IsCyclicallyReduced w := reduceCyclically.isCyclicallyReduced isReduced_toWord
    have hlen : combinatorialLength (mkCurve x) = w.length := by
      rw [combinatorialLength_mkCurve, cyclicNorm_eq_length_reduceCyclically]
    have hne : w ≠ [] := List.ne_nil_of_length_pos (by
      rw [← hlen]; exact combinatorialLength_pos_of_isPrimitiveCurve (γ := mkCurve x) hprim)
    have hconj : IsConj (mk w) x := by
      have := (isConj_mk_reduceCyclically x.toWord).symm; rwa [mk_toWord] at this
    refine ⟨w, hne, hcr, fun hp ↦ ?_, hlen.symm, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    exact hprim (by rwa [← hg, Group.isProperPower_conj_iff])

/-- Chas–Phillips upper bound for an even-length primitive unoriented curve on the once-punctured
torus: `i(γ, γ) ≤ (L(γ) - 2)² / 4`. -/
theorem curveSelfIntersection_torusOrder_le_even {γ : UnorientedCurve (FreeGroup (Fin 2))}
    (hprim : IsPrimitiveCurve γ) (heven : Even (combinatorialLength γ)) :
    curveSelfIntersection torusOrder γ ≤ (combinatorialLength γ - 2) ^ 2 / 4 := by
  obtain ⟨w, hne, hcr, hpw, hlen, hsi⟩ := exists_word_of_isPrimitiveCurve hprim
  rw [hsi, ← hlen]; exact wordSelfIntersection_torusOrder_le_even hne hcr hpw (hlen.symm ▸ heven)

/-- Chas–Phillips upper bound for an odd-length primitive unoriented curve on the once-punctured
torus: `i(γ, γ) ≤ (L(γ) - 1)(L(γ) - 3) / 4`. -/
theorem curveSelfIntersection_torusOrder_le_odd {γ : UnorientedCurve (FreeGroup (Fin 2))}
    (hprim : IsPrimitiveCurve γ) (hodd : Odd (combinatorialLength γ)) :
    curveSelfIntersection torusOrder γ ≤
      (combinatorialLength γ - 1) * (combinatorialLength γ - 3) / 4 := by
  obtain ⟨w, hne, hcr, hpw, hlen, hsi⟩ := exists_word_of_isPrimitiveCurve hprim
  rw [hsi, ← hlen]; exact wordSelfIntersection_torusOrder_le_odd hne hcr hpw (hlen.symm ▸ hodd)

/-- Combined Chas–Phillips self-intersection bound on the once-punctured torus: for any primitive
unoriented curve `γ`, `i(γ, γ) ≤ (L(γ) - 2)² / 4` when `L(γ)` is even and
`i(γ, γ) ≤ (L(γ) - 1)(L(γ) - 3) / 4` when `L(γ)` is odd. -/
theorem curveSelfIntersection_chas_phillips {γ : UnorientedCurve (FreeGroup (Fin 2))}
    (hprim : IsPrimitiveCurve γ) :
    curveSelfIntersection torusOrder γ ≤
      if Even (combinatorialLength γ) then (combinatorialLength γ - 2) ^ 2 / 4
      else (combinatorialLength γ - 1) * (combinatorialLength γ - 3) / 4 := by
  split_ifs with h
  · exact curveSelfIntersection_torusOrder_le_even hprim h
  · exact curveSelfIntersection_torusOrder_le_odd hprim (Nat.not_even_iff_odd.mp h)

end ChasPhillipsTheorems

/-! ### Sharpness Witnesses `a^p b^q` -/

section SharpnessWitnesses

/-- The word $a^p b^q$ realizing maximal self-intersection $(p - 1)(q - 1)$ on the punctured
torus. -/
def torusWitnessWord (p q : ℕ) : List (Fin 2 × Bool) :=
  List.replicate p genA ++ List.replicate q genB

/-- The unoriented curve class $[a^p b^q]$ in `FreeGroup (Fin 2)`. -/
def torusWitnessCurve (p q : ℕ) : UnorientedCurve (FreeGroup (Fin 2)) :=
  mkCurve (mk (torusWitnessWord p q))

@[simp] lemma torusWitnessWord_length (p q : ℕ) :
    (torusWitnessWord p q).length = p + q := by simp [torusWitnessWord]

lemma torusWitnessWord_getElem_lt {p q i : ℕ} (hi : i < p) :
    (torusWitnessWord p q)[i]'(by simp; omega) = genA := by
  simp [torusWitnessWord, List.getElem_append_left, hi]

lemma torusWitnessWord_getElem_ge {p q i : ℕ} (hp : p ≤ i) (hi : i < p + q) :
    (torusWitnessWord p q)[i]'(by simp; omega) = genB := by
  simp [torusWitnessWord, List.getElem_append_right (show (List.replicate p genA).length ≤ i by
    simp; omega)]

lemma isCyclicallyReduced_torusWitnessWord (p q : ℕ) :
    IsCyclicallyReduced (torusWitnessWord p q) := by
  rw [isCyclicallyReduced_iff_forall_fin]; intro k
  have hlt (j : Fin (torusWitnessWord p q).length) :
      (torusWitnessWord p q)[j.val] = genA ∨ (torusWitnessWord p q)[j.val] = genB :=
    if h : j.val < p then Or.inl (torusWitnessWord_getElem_lt h)
    else Or.inr (torusWitnessWord_getElem_ge (by omega) (by simpa using j.isLt))
  have h1 := hlt (finNext k); simp only [finNext_val] at h1
  rcases h1 with h1 | h1 <;> rcases hlt k with h2 | h2 <;> rw [h1, h2] <;> decide

lemma not_isProperPower_torusWitnessWord {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ Group.IsProperPower (mk (torusWitnessWord p q)) := by
  have hlen := torusWitnessWord_length p q
  have hne : torusWitnessWord p q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcr := isCyclicallyReduced_torusWitnessWord p q
  rw [not_isProperPower_mk_iff_minimal_period hne hcr]
  intro d hd0 hdl hsh
  have heval (n : ℤ) : periodicBiWord (torusWitnessWord p q) hne hcr (n + d) =
      periodicBiWord (torusWitnessWord p q) hne hcr n :=
    congrArg (fun X : BiInfiniteReducedWord (Fin 2) ↦ X n) hsh
  have hget (t : ℕ) (ht : t < p + q) :
      periodicBiWord (torusWitnessWord p q) hne hcr t =
        (torusWitnessWord p q)[t]'(by omega) := by
    simp only [periodicBiWord_apply]
    have hlt : (t : ℤ) < ((torusWitnessWord p q).length : ℤ) := by exact_mod_cast (by omega : t < _)
    congr 1; rw [Int.emod_eq_of_lt (by omega) hlt, Int.toNat_natCast]
  have hm1 : periodicBiWord (torusWitnessWord p q) hne hcr (-1) = genB := by
    simp only [periodicBiWord_apply]
    have hmod : ((-1 : ℤ) % ((torusWitnessWord p q).length : ℤ)).toNat = p + q - 1 := by
      have hsub : (-1 : ℤ) = ((p + q - 1 : ℕ) : ℤ) + (-1 : ℤ) * (torusWitnessWord p q).length := by
        omega
      have hlt : ((p + q - 1 : ℕ) : ℤ) < (torusWitnessWord p q).length := by
        exact_mod_cast (by omega : p + q - 1 < _)
      rw [hsub, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlt, Int.toNat_natCast]
    have hidx : (⟨((-1 : ℤ) % ((torusWitnessWord p q).length : ℤ)).toNat,
        mod_toNat_lt (by omega) _⟩ : Fin (torusWitnessWord p q).length) =
        ⟨p + q - 1, by omega⟩ := Fin.ext hmod
    exact (getElem_fin_congr (torusWitnessWord p q) hidx).trans
      (torusWitnessWord_getElem_ge (p := p) (q := q) (i := p + q - 1) (by omega) (by omega))
  have hd_eq : (torusWitnessWord p q)[d]'(by omega) = genA := by
    have h0 : periodicBiWord (torusWitnessWord p q) hne hcr 0 = genA := by
      simpa using (hget 0 (by omega)).trans (torusWitnessWord_getElem_lt (by omega))
    have := heval 0; simp only [zero_add] at this
    rwa [hget d (by omega), h0] at this
  have hdm1_eq : (torusWitnessWord p q)[d - 1]'(by omega) = genB := by
    have := heval (-1)
    rwa [show (-1 : ℤ) + d = ((d - 1 : ℕ) : ℤ) by omega, hget (d - 1) (by omega), hm1] at this
  by_cases hdp : d < p
  · rw [torusWitnessWord_getElem_lt (by omega : d - 1 < p)] at hdm1_eq
    exact absurd hdm1_eq (by decide)
  · rw [torusWitnessWord_getElem_ge (by omega) (by omega)] at hd_eq
    exact absurd hd_eq (by decide)

lemma isPrimitiveCurve_torusWitnessCurve {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsPrimitiveCurve (torusWitnessCurve p q) :=
  not_isProperPower_torusWitnessWord hp hq

lemma combinatorialLength_torusWitnessCurve (p q : ℕ) :
    combinatorialLength (torusWitnessCurve p q) = p + q := by
  rw [torusWitnessCurve, combinatorialLength_mkCurve,
    cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_torusWitnessWord p q),
    torusWitnessWord_length]

/-- Exact self-intersection number of the witness word $a^p b^q$ on the once-punctured torus:
$i(a^p b^q, a^p b^q) = (p - 1)(q - 1)$ for $p, q \ge 1$. -/
theorem wordSelfIntersection_torusWitnessWord {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    wordSelfIntersection torusOrder (torusWitnessWord p q) = (p - 1) * (q - 1) := by
  set w := torusWitnessWord p q
  have hlen : w.length = p + q := torusWitnessWord_length p q
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcr : IsCyclicallyReduced w := isCyclicallyReduced_torusWitnessWord p q
  have hprim : ¬ Group.IsProperPower (mk w) := not_isProperPower_torusWitnessWord hp hq
  have hcA : letterCountA w = p := by simp [w, torusWitnessWord]
  have hcB : letterCountB w = q := by simp [w, torusWitnessWord]
  apply le_antisymm
  · simpa [hcA, hcB] using wordSelfIntersection_torusOrder_le_prod hne hcr hprim
  · rw [wordSelfIntersection_eq torusOrder hne hcr]
    let S : Finset (ℕ × ℕ) := (Finset.Ico 1 p) ×ˢ (Finset.Ico (p + 1) (p + q))
    have hcardS' : Nat.card ↥S = (p - 1) * (q - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      simp [S, Finset.card_product, Nat.card_Ico, show p + q - (p + 1) = q - 1 by omega]
    rw [← hcardS']
    let mkI (x : ↥S) : Fin w.length :=
      ⟨x.1.1, by have := x.2; simp only [S, Finset.mem_product, Finset.mem_Ico] at this; omega⟩
    let mkJ (x : ↥S) : Fin w.length :=
      ⟨x.1.2, by have := x.2; simp only [S, Finset.mem_product, Finset.mem_Ico] at this; omega⟩
    have hpair_ne (x : ↥S) : mkI x ≠ mkJ x := fun h ↦ by
      have := x.2; simp only [S, Finset.mem_product, Finset.mem_Ico] at this
      have : x.1.1 = x.1.2 := congrArg Fin.val h; omega
    have hprev (k : Fin w.length) (hk1 : 1 ≤ k.val) : (finPrev k).val = k.val - 1 := by
      simp only [finPrev_val]
      rw [show k.val + (w.length - 1) = w.length + (k.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have hends (x : ↥S) : w[(mkI x).val] = genA ∧ w[(finPrev (mkI x)).val] = genA ∧
        w[(mkJ x).val] = genB ∧ w[(finPrev (mkJ x)).val] = genB := by
      have hx := x.2; simp only [S, Finset.mem_product, Finset.mem_Ico] at hx
      have hpi : finPrev (mkI x) = ⟨x.1.1 - 1, by omega⟩ := Fin.ext (hprev (mkI x) hx.1.1)
      have hpj : finPrev (mkJ x) = ⟨x.1.2 - 1, by omega⟩ :=
        Fin.ext (hprev (mkJ x) (by dsimp [mkJ]; omega))
      exact ⟨torusWitnessWord_getElem_lt hx.1.2,
        (getElem_fin_congr w hpi).trans
          (torusWitnessWord_getElem_lt (p := p) (q := q) (i := x.1.1 - 1) (by omega)),
        torusWitnessWord_getElem_ge (by omega) hx.2.2,
        (getElem_fin_congr w hpj).trans
          (torusWitnessWord_getElem_ge (p := p) (q := q) (i := x.1.2 - 1) (by omega) (by omega))⟩
    have hisol (x : ↥S) (q' : DistinctPair w.length) :
        ¬ pairStep w (mkPair (hpair_ne x)) q' ∧ ¬ pairStep w q' (mkPair (hpair_ne x)) := by
      obtain ⟨hi_c, hi_p, hj_c, hj_p⟩ := hends x
      constructor
      · rintro (⟨k, m, _, hkm, hp, _⟩ | ⟨k, m, _, hkm, hp, _⟩) <;>
          simp only [mkPair_val, Sym2.eq_iff] at hp
        · rcases hp with ⟨hk, hm⟩ | ⟨hk, hm⟩
          · rw [getElem_fin_congr w hk.symm, getElem_fin_congr w hm.symm, hi_c, hj_c] at hkm
            exact absurd hkm (by decide)
          · rw [getElem_fin_congr w hk.symm, getElem_fin_congr w hm.symm, hj_c, hi_c] at hkm
            exact absurd hkm (by decide)
        · rcases hp with ⟨hk, hm⟩ | ⟨hk, hm⟩
          · have hm' : m = finPrev (mkJ x) := by rw [← finPrev_finNext m, ← hm]
            rw [getElem_fin_congr w hk.symm, getElem_fin_congr w hm', hi_c, hj_p] at hkm
            exact absurd hkm (by decide)
          · have hm' : m = finPrev (mkI x) := by rw [← finPrev_finNext m, ← hk]
            rw [getElem_fin_congr w hm.symm, getElem_fin_congr w hm', hj_c, hi_p] at hkm
            exact absurd hkm (by decide)
      · rintro (⟨k, m, _, hkm, _, hq'⟩ | ⟨k, m, _, hkm, _, hq'⟩) <;>
          simp only [mkPair_val, Sym2.eq_iff] at hq'
        · rcases hq' with ⟨hk, hm⟩ | ⟨hk, hm⟩
          · have hk' : k = finPrev (mkI x) := by rw [← finPrev_finNext k, ← hk]
            have hm' : m = finPrev (mkJ x) := by rw [← finPrev_finNext m, ← hm]
            rw [getElem_fin_congr w hk', getElem_fin_congr w hm', hi_p, hj_p] at hkm
            exact absurd hkm (by decide)
          · have hk' : k = finPrev (mkJ x) := by rw [← finPrev_finNext k, ← hm]
            have hm' : m = finPrev (mkI x) := by rw [← finPrev_finNext m, ← hk]
            rw [getElem_fin_congr w hk', getElem_fin_congr w hm', hj_p, hi_p] at hkm
            exact absurd hkm (by decide)
        · rcases hq' with ⟨hk, hm⟩ | ⟨hk, hm⟩
          · have hk' : k = finPrev (mkI x) := by rw [← finPrev_finNext k, ← hk]
            rw [getElem_fin_congr w hk', getElem_fin_congr w hm.symm, hi_p, hj_c] at hkm
            exact absurd hkm (by decide)
          · have hk' : k = finPrev (mkJ x) := by rw [← finPrev_finNext k, ← hm]
            rw [getElem_fin_congr w hk', getElem_fin_congr w hk.symm, hj_p, hi_c] at hkm
            exact absurd hkm (by decide)
    have heqv_eq (x : ↥S) (q' : DistinctPair w.length)
        (heqv : pairEquiv w (mkPair (hpair_ne x)) q') : q' = mkPair (hpair_ne x) := by
      have hgen {a b} (h : pairEquiv w a b) :
          (a = mkPair (hpair_ne x) → b = mkPair (hpair_ne x)) ∧
          (b = mkPair (hpair_ne x) → a = mkPair (hpair_ne x)) := by
        induction h with
        | rel u v hs =>
          exact ⟨fun h ↦ by subst h; exact absurd hs (hisol x v).1,
            fun h ↦ by subst h; exact absurd hs (hisol x u).2⟩
        | refl _ => exact ⟨id, id⟩
        | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
        | trans _ _ _ _ _ i1 i2 => exact ⟨fun h ↦ i2.1 (i1.1 h), fun h ↦ i1.2 (i2.2 h)⟩
      exact (hgen heqv).1 rfl
    have hlink (x : ↥S) : isLinkingClass torusOrder w hne hcr
        (Quotient.mk (pairEquivSetoid w) (mkPair (hpair_ne x))) := by
      rw [isLinkingClass_mk, isLinkingPair_mk]
      obtain ⟨hi_c, hi_p, hj_c, hj_p⟩ := hends x
      have hUp : posRay (liftWord w hne hcr (mkI x)) 0 = genA :=
        (liftWord_zero w hne hcr (mkI x)).trans hi_c
      have hUn : negRay (liftWord w hne hcr (mkI x)) 0 = genABar := by
        change bar (liftWord w hne hcr (mkI x) (-1)) = genABar
        rw [liftWord_neg_one, hi_p]; decide
      have hVp : posRay (liftWord w hne hcr (mkJ x)) 0 = genB :=
        (liftWord_zero w hne hcr (mkJ x)).trans hj_c
      have hVn : negRay (liftWord w hne hcr (mkJ x)) 0 = genBBar := by
        change bar (liftWord w hne hcr (mkJ x) (-1)) = genBBar
        rw [liftWord_neg_one, hj_p]; decide
      have lt0 {a b : InfiniteReducedWord (Fin 2)}
          (h : cyclicRank torusOrder genA (a 0) < cyclicRank torusOrder genA (b 0)) :
          birmanSeriesLt torusOrder genA a b :=
        ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using h⟩
      refine Or.inr ⟨Or.inr (Or.inr ⟨lt0 ?_, lt0 ?_⟩), Or.inl ⟨lt0 ?_, lt0 ?_⟩⟩
      · rw [hUp, hUn]; decide
      · rw [hUn, hVp]; decide
      · rw [hUp, hVn]; decide
      · rw [hVn, hUn]; decide
    refine Nat.card_le_card_of_injective
      (fun x : ↥S ↦ ⟨Quotient.mk (pairEquivSetoid w) (mkPair (hpair_ne x)), hlink x⟩)
      fun x y heq ↦ ?_
    have hmk := congrArg Subtype.val
      (heqv_eq x (mkPair (hpair_ne y)) (Quotient.exact (Subtype.mk.inj heq)))
    simp only [mkPair_val, Sym2.eq_iff] at hmk
    have hx := x.2; have hy := y.2; simp only [S, Finset.mem_product, Finset.mem_Ico] at hx hy
    rcases hmk with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (Prod.ext (congrArg Fin.val h1).symm (congrArg Fin.val h2).symm)
    · have : y.1.1 = x.1.2 := congrArg Fin.val h1; omega

/-- Exact self-intersection number of the curve $[a^p b^q]$ on the once-punctured torus:
$i([a^p b^q], [a^p b^q]) = (p - 1)(q - 1)$ for $p, q \ge 1$. -/
theorem curveSelfIntersection_torusWitnessCurve {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    curveSelfIntersection torusOrder (torusWitnessCurve p q) = (p - 1) * (q - 1) := by
  rw [torusWitnessCurve,
    curveSelfIntersection_mk_of_isCyclicallyReduced torusOrder
      (isCyclicallyReduced_torusWitnessWord p q)]
  exact wordSelfIntersection_torusWitnessWord hp hq

/-- Sharpness of the Chas–Phillips bound for even length $2n + 2$: realized by $[a^{n+1} b^{n+1}]$,
with length $2n + 2$ and self-intersection $n^2$. -/
theorem exists_chas_phillips_sharp_even (n : ℕ) :
    ∃ γ : UnorientedCurve (FreeGroup (Fin 2)),
      IsPrimitiveCurve γ ∧ combinatorialLength γ = 2 * n + 2 ∧
      curveSelfIntersection torusOrder γ = (combinatorialLength γ - 2) ^ 2 / 4 ∧
      curveSelfIntersection torusOrder γ = n ^ 2 := by
  refine ⟨torusWitnessCurve (n + 1) (n + 1),
    isPrimitiveCurve_torusWitnessCurve (by omega) (by omega),
    by rw [combinatorialLength_torusWitnessCurve]; omega, ?_, ?_⟩
  · rw [combinatorialLength_torusWitnessCurve,
      curveSelfIntersection_torusWitnessCurve (by omega) (by omega),
      show (n + 1 + (n + 1) - 2) ^ 2 = 4 * n ^ 2 by
        rw [show n + 1 + (n + 1) - 2 = 2 * n by omega]; ring,
      Nat.mul_div_right _ (by decide : 0 < 4)]; simp [sq]
  · rw [curveSelfIntersection_torusWitnessCurve (by omega) (by omega)]; simp [sq]

/-- Sharpness of the Chas–Phillips bound for odd length $2n + 3$: realized by $[a^{n+1} b^{n+2}]$
(and symmetrically $[a^{n+2} b^{n+1}]$), with length $2n + 3$ and self-intersection $n(n + 1)$. -/
theorem exists_chas_phillips_sharp_odd (n : ℕ) :
    ∃ γ : UnorientedCurve (FreeGroup (Fin 2)),
      IsPrimitiveCurve γ ∧ combinatorialLength γ = 2 * n + 3 ∧
      curveSelfIntersection torusOrder γ =
        (combinatorialLength γ - 1) * (combinatorialLength γ - 3) / 4 ∧
      curveSelfIntersection torusOrder γ = n ^ 2 + n := by
  refine ⟨torusWitnessCurve (n + 1) (n + 2),
    isPrimitiveCurve_torusWitnessCurve (by omega) (by omega),
    by rw [combinatorialLength_torusWitnessCurve]; omega, ?_, ?_⟩
  · rw [combinatorialLength_torusWitnessCurve,
      curveSelfIntersection_torusWitnessCurve (by omega) (by omega),
      show (n + 1 + (n + 2) - 1) * (n + 1 + (n + 2) - 3) = 4 * (n * (n + 1)) by
        rw [show n + 1 + (n + 2) - 1 = 2 * (n + 1) by omega,
          show n + 1 + (n + 2) - 3 = 2 * n by omega]; ring,
      Nat.mul_div_right _ (by decide : 0 < 4)]; simp
  · rw [curveSelfIntersection_torusWitnessCurve (by omega) (by omega)]; simp [sq]; ring

end SharpnessWitnesses

end SymbolicCoding
