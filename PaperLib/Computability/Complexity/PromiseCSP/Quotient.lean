module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Connected-Component Representatives

This module provides a self-contained polynomial-time connected-component representative table
`repList` on vertex sets `0, …, V - 1` with undirected pair lists, together with its exact
equivalence characterization via `Relation.EqvGen`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.repStep`: one relaxation step of minimum-neighbor propagation.
- `PaperLib.Computability.PCSP.repList`: connected-component representative table obtained by
  iterating `repStep` `V` times from `List.range V`.
- `PaperLib.Computability.PCSP.EdgeAdj`: symmetric adjacency relation on `0, …, V - 1` induced
  by a pair list.

## Main results

- `PaperLib.Computability.PCSP.repList_length`: `(repList V pairs).length = V`.
- `PaperLib.Computability.PCSP.repList_getD_lt`: every vertex `< V` has representative `< V`.
- `PaperLib.Computability.PCSP.repList_getD_eq_iff`: two vertices `< V` have equal
  representatives in `repList V pairs` if and only if they lie in the same connected component of
  `EdgeAdj V pairs`.
- `PaperLib.Computability.PCSP.computableInPolyTime_repList`: `repList` is computable in
  polynomial time.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- One relaxation step of connected-component representatives on vertices `0, …, V - 1` along
undirected `pairs`. -/
def repStep (V : ℕ) (pairs : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  (List.range V).map fun u =>
    min (rep.getD u V)
      (pairs.foldl (fun acc e =>
        if e.1 == u then min acc (rep.getD e.2 V)
        else if e.2 == u then min acc (rep.getD e.1 V)
        else acc) V)

/-- Connected-component representative table on vertices `0, …, V - 1` computed by iterating
`repStep` `V` times from `List.range V`. -/
def repList (V : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (repStep V pairs)^[V] (List.range V)

/-- Symmetric adjacency relation on `0, …, V - 1` induced by `pairs`. -/
@[expose]
def EdgeAdj (V : ℕ) (pairs : List (ℕ × ℕ)) (u w : ℕ) : Prop :=
  u < V ∧ w < V ∧ ((u, w) ∈ pairs ∨ (w, u) ∈ pairs)

private def foldMin (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ)) (init : ℕ) : ℕ :=
  pairs.foldl (fun acc e =>
    if e.1 == u then min acc (rep.getD e.2 V)
    else if e.2 == u then min acc (rep.getD e.1 V)
    else acc) init

private theorem foldMin_le_init (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ)) (init : ℕ) :
    foldMin V rep u pairs init ≤ init := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs <;> simp

private theorem foldMin_le_of_mem (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ))
    (init : ℕ) {w : ℕ} (hw : (u, w) ∈ pairs ∨ (w, u) ∈ pairs) :
    foldMin V rep u pairs init ≤ rep.getD w V := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => simp at hw
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hmem : ((u, w) = e ∨ (w, u) = e) ∨ ((u, w) ∈ es ∨ (w, u) ∈ es) := by
      rcases hw with h | h <;> simp only [List.mem_cons] at h <;> tauto
    rcases hmem with (h1 | h2) | htail
    · subst h1
      refine (foldMin_le_init V rep u es _).trans ?_
      simp
    · subst h2
      refine (foldMin_le_init V rep u es _).trans ?_
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu]
    · exact ih _ htail

private theorem foldMin_eq_or_exists (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ))
    (init : ℕ) :
    foldMin V rep u pairs init = init ∨
      ∃ w : ℕ, ((u, w) ∈ pairs ∨ (w, u) ∈ pairs) ∧ foldMin V rep u pairs init = rep.getD w V := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    let next :=
      if e.1 == u then min init (rep.getD e.2 V)
      else if e.2 == u then min init (rep.getD e.1 V)
      else init
    rcases ih next with h | ⟨w, hw, hEq⟩
    · dsimp [next] at h
      by_cases h1 : e.1 = u
      · simp only [h1, beq_self_eq_true, ↓reduceIte] at h ⊢
        rcases min_choice init (rep.getD e.2 V) with hm | hm
        · exact Or.inl (h.trans hm)
        · refine Or.inr ⟨e.2, Or.inl ?_, h.trans hm⟩
          rw [← h1]; exact List.mem_cons_self
      · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : e.2 = u
        · simp only [h2, beq_self_eq_true, ↓reduceIte] at h ⊢
          rcases min_choice init (rep.getD e.1 V) with hm | hm
          · exact Or.inl (h.trans hm)
          · refine Or.inr ⟨e.1, Or.inr ?_, h.trans hm⟩
            rw [← h2]; exact List.mem_cons_self
        · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact Or.inl h
    · exact Or.inr ⟨w, hw.imp (List.mem_cons_of_mem e) (List.mem_cons_of_mem e), hEq⟩

private theorem repStep_length (V : ℕ) (pairs : List (ℕ × ℕ)) (rep : List ℕ) :
    (repStep V pairs rep).length = V := by
  simp [repStep]

@[simp] theorem repList_length (V : ℕ) (pairs : List (ℕ × ℕ)) :
    (repList V pairs).length = V := by
  unfold repList
  cases V with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact repStep_length _ _ _

private theorem repStep_getD {V : ℕ} {pairs : List (ℕ × ℕ)} {rep : List ℕ} {u : ℕ} (hu : u < V) :
    (repStep V pairs rep).getD u V = min (rep.getD u V) (foldMin V rep u pairs V) := by
  unfold repStep foldMin
  rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]

private theorem repIter_length (V : ℕ) (pairs : List (ℕ × ℕ)) (t : ℕ) :
    ((repStep V pairs)^[t] (List.range V)).length = V := by
  induction t with
  | zero => simp
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact repStep_length _ _ _

private theorem repIter_getD_le_self (V : ℕ) (pairs : List (ℕ × ℕ)) (t : ℕ) {u : ℕ} (hu : u < V) :
    ((repStep V pairs)^[t] (List.range V)).getD u V ≤ u := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_range]
  | succ t ih =>
    rw [Function.iterate_succ_apply', repStep_getD hu]
    exact (min_le_left _ _).trans ih

theorem repList_getD_lt {V : ℕ} {pairs : List (ℕ × ℕ)} {u : ℕ} (hu : u < V) :
    (repList V pairs).getD u V < V :=
  (repIter_getD_le_self V pairs V hu).trans_lt hu

theorem repList_getD_eqvGen {V : ℕ} {pairs : List (ℕ × ℕ)} {u : ℕ} (hu : u < V) :
    Relation.EqvGen (EdgeAdj V pairs) u ((repList V pairs).getD u V) := by
  suffices h : ∀ t : ℕ, ∀ {u : ℕ}, u < V →
      Relation.EqvGen (EdgeAdj V pairs) u (((repStep V pairs)^[t] (List.range V)).getD u V) from
    h V hu
  intro t
  induction t with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero, id_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_range]
    exact Relation.EqvGen.refl u
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply', repStep_getD hu]
    rcases min_choice (((repStep V pairs)^[t] (List.range V)).getD u V)
        (foldMin V ((repStep V pairs)^[t] (List.range V)) u pairs V) with hm | hm
    · rw [hm]; exact ih hu
    · rw [hm]
      rcases foldMin_eq_or_exists V ((repStep V pairs)^[t] (List.range V)) u pairs V with
          hV | ⟨w, hw, hEq⟩
      · exfalso
        have hle : min (((repStep V pairs)^[t] (List.range V)).getD u V) V ≤ u :=
          (min_le_left _ _).trans (repIter_getD_le_self V pairs t hu)
        omega
      · rw [hEq]
        by_cases hwV : w < V
        · exact Relation.EqvGen.trans u w _ (Relation.EqvGen.rel u w ⟨hu, hwV, hw⟩) (ih hwV)
        · exfalso
          have hget : ((repStep V pairs)^[t] (List.range V)).getD w V = V := by
            apply List.getD_eq_default
            rw [repIter_length]
            omega
          have hle : min (((repStep V pairs)^[t] (List.range V)).getD u V) V ≤ u :=
            (min_le_left _ _).trans (repIter_getD_le_self V pairs t hu)
          rw [hget] at hEq
          omega

private inductive ReachIn (V : ℕ) (pairs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | zero {u : ℕ} (hu : u < V) : ReachIn V pairs 0 u u
  | succ {d u z w : ℕ} (hadj : EdgeAdj V pairs u z) (h : ReachIn V pairs d z w) :
      ReachIn V pairs (d + 1) u w

private theorem reachIn_lt_right {V : ℕ} {pairs : List (ℕ × ℕ)} {d u w : ℕ}
    (h : ReachIn V pairs d u w) : w < V := by
  induction h with
  | zero hu => exact hu
  | succ _ _ ih => exact ih

private theorem reachIn_trans {V : ℕ} {pairs : List (ℕ × ℕ)} {d₁ d₂ u z w : ℕ}
    (h1 : ReachIn V pairs d₁ u z) (h2 : ReachIn V pairs d₂ z w) :
    ReachIn V pairs (d₁ + d₂) u w := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hadj _ ih =>
    simpa [Nat.succ_add] using ReachIn.succ hadj (ih h2)

private theorem reachIn_of_eqvGen {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ}
    (h : Relation.EqvGen (EdgeAdj V pairs) u w) :
    (u < V → ∃ d, ReachIn V pairs d u w) ∧ (w < V → ∃ d, ReachIn V pairs d w u) := by
  induction h with
  | rel x y hxy =>
    exact ⟨fun _ => ⟨1, ReachIn.succ hxy (ReachIn.zero hxy.2.1)⟩,
      fun _ => ⟨1, ReachIn.succ ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩ (ReachIn.zero hxy.1)⟩⟩
  | refl x => exact ⟨fun hx => ⟨0, ReachIn.zero hx⟩, fun hx => ⟨0, ReachIn.zero hx⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨fun hx => ?_, fun hz => ?_⟩
    · rcases ih1.1 hx with ⟨d1, hd1⟩
      rcases ih2.1 (reachIn_lt_right hd1) with ⟨d2, hd2⟩
      exact ⟨d1 + d2, reachIn_trans hd1 hd2⟩
    · rcases ih2.2 hz with ⟨d2, hd2⟩
      rcases ih1.2 (reachIn_lt_right hd2) with ⟨d1, hd1⟩
      exact ⟨d2 + d1, reachIn_trans hd2 hd1⟩

private theorem reachIn_to_path {V : ℕ} {pairs : List (ℕ × ℕ)} {d u w : ℕ}
    (h : ReachIn V pairs d u w) :
    ∃ p : Fin (d + 1) → Fin V,
      (p 0).val = u ∧ (p ⟨d, Nat.lt_succ_self d⟩).val = w ∧
      ∀ i : Fin d, EdgeAdj V pairs (p i.castSucc).val (p i.succ).val := by
  induction h with
  | zero hu =>
    exact ⟨fun _ => ⟨_, hu⟩, rfl, rfl, fun i => Fin.elim0 i⟩
  | @succ d u z w hadj _ ih =>
    rcases ih with ⟨p, hp0, hplast, hstep⟩
    refine ⟨Fin.cons ⟨u, hadj.1⟩ p, rfl, ?_, fun i => ?_⟩
    · have hlast : (⟨d + 1, Nat.lt_succ_self (d + 1)⟩ : Fin (d + 2)) =
          Fin.succ ⟨d, Nat.lt_succ_self d⟩ := rfl
      rw [hlast, Fin.cons_succ]; exact hplast
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one]
        rw [hp0]; exact hadj
      · simpa using hstep j

private theorem reachIn_of_path {V : ℕ} {pairs : List (ℕ × ℕ)} {d : ℕ}
    (p : Fin (d + 1) → Fin V)
    (hstep : ∀ i : Fin d, EdgeAdj V pairs (p i.castSucc).val (p i.succ).val) :
    ReachIn V pairs d (p 0).val (p ⟨d, Nat.lt_succ_self d⟩).val := by
  induction d with
  | zero => exact ReachIn.zero (p 0).isLt
  | succ d ih =>
    have h0 : EdgeAdj V pairs (p 0).val (p 1).val := by
      simpa using hstep 0
    have htail := ih (fun j => p j.succ) (fun j => by simpa using hstep j.succ)
    exact ReachIn.succ h0 htail

private theorem exists_short_reachIn {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ}
    (h : ∃ d, ReachIn V pairs d u w) : ∃ d ≤ V, ReachIn V pairs d u w := by
  classical
  let d := Nat.find h
  have hd : ReachIn V pairs d u w := Nat.find_spec h
  by_cases hle : d ≤ V
  · exact ⟨d, hle, hd⟩
  · exfalso
    rcases reachIn_to_path hd with ⟨p, hp0, hplast, hstep⟩
    have hcard : Fintype.card (Fin V) < Fintype.card (Fin (d + 1)) := by
      simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt p hcard with ⟨i, j, hne, hpij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let d' : ℕ := i.val + (d - j.val)
    have hd'_lt : d' < d := by omega
    let q : Fin (d' + 1) → Fin V := fun k =>
      if hk : k.val ≤ i.val then p ⟨k.val, by omega⟩
      else p ⟨j.val + (k.val - i.val), by omega⟩
    have hqstep : ∀ k : Fin d', EdgeAdj V pairs (q k.castSucc).val (q k.succ).val := fun k => by
      dsimp [q]
      by_cases hk : k.val < i.val
      · have h1 : k.val ≤ i.val := by omega
        have h2 : k.val + 1 ≤ i.val := by omega
        simp only [h1, h2, dite_true]
        exact hstep ⟨k.val, by omega⟩
      · by_cases hkeq : k.val = i.val
        · have h1 : k.val ≤ i.val := by omega
          have h2 : ¬ (k.val + 1 ≤ i.val) := by omega
          simp only [h1, h2, dite_true, dite_false]
          have hpi : (⟨k.val, by omega⟩ : Fin (d + 1)) = i := Fin.ext hkeq
          rw [hpi, hpij]
          have hj1 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
          rw [hj1]
          exact hstep ⟨j.val, by omega⟩
        · have h1 : ¬ (k.val ≤ i.val) := by omega
          have h2 : ¬ (k.val + 1 ≤ i.val) := by omega
          simp only [h1, h2, dite_false]
          have hj0 : (⟨j.val + (k.val - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).castSucc := rfl
          have hj1 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
          rw [hj0, hj1]
          exact hstep ⟨j.val + (k.val - i.val), by omega⟩
    have hreach := reachIn_of_path q hqstep
    have hq0 : (q 0).val = u := by
      dsimp [q]; simp [hp0]
    have hqlast : (q ⟨d', Nat.lt_succ_self d'⟩).val = w := by
      dsimp [q]
      by_cases h1 : d' ≤ i.val
      · have hji : j.val = d := by omega
        have hjf : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hji
        have hid : (⟨d', by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp [d']; omega)
        simp only [h1, dite_true, hid, hpij, hjf, hplast]
      · simp only [h1, dite_false]
        have hjd : (⟨j.val + (d' - i.val), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
          Fin.ext (by dsimp [d']; omega)
        rw [hjd, hplast]
    rw [hq0, hqlast] at hreach
    exact Nat.find_min h hd'_lt hreach

private theorem repIter_le_of_reachIn {V : ℕ} {pairs : List (ℕ × ℕ)} {d t u w : ℕ}
    (h : ReachIn V pairs d u w) :
    ((repStep V pairs)^[t + d] (List.range V)).getD u V ≤
      ((repStep V pairs)^[t] (List.range V)).getD w V := by
  induction h generalizing t with
  | zero _ => simp
  | @succ d u z w hadj _ ih =>
    have h1 : ((repStep V pairs)^[t + (d + 1)] (List.range V)).getD u V ≤
        ((repStep V pairs)^[t + d] (List.range V)).getD z V := by
      rw [show t + (d + 1) = (t + d) + 1 by omega, Function.iterate_succ_apply',
        repStep_getD hadj.1]
      exact (min_le_right _ _).trans (foldMin_le_of_mem V _ u pairs V hadj.2.2)
    exact h1.trans (ih (t := t))

theorem repList_getD_eq_iff {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ} (hu : u < V) (hw : w < V) :
    (repList V pairs).getD u V = (repList V pairs).getD w V ↔
      Relation.EqvGen (EdgeAdj V pairs) u w := by
  constructor
  · intro h
    have h1 := repList_getD_eqvGen (V := V) (pairs := pairs) hu
    have h2 := repList_getD_eqvGen (V := V) (pairs := pairs) hw
    rw [h] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro h
    have hle : ∀ x y : ℕ, x < V → y < V → Relation.EqvGen (EdgeAdj V pairs) x y →
        (repList V pairs).getD x V ≤ (repList V pairs).getD y V := fun x y hx hy hxy => by
      let r := (repList V pairs).getD y V
      have hr_lt : r < V := repList_getD_lt hy
      have hr_eqv : Relation.EqvGen (EdgeAdj V pairs) x r :=
        Relation.EqvGen.trans x y r hxy (repList_getD_eqvGen hy)
      rcases exists_short_reachIn ((reachIn_of_eqvGen hr_eqv).1 hx) with ⟨d, hdV, hreach⟩
      have hstep := repIter_le_of_reachIn (t := V - d) hreach
      rw [show V - d + d = V by omega] at hstep
      have hbase : ((repStep V pairs)^[V - d] (List.range V)).getD r V ≤ r :=
        repIter_getD_le_self V pairs (V - d) hr_lt
      exact hstep.trans hbase
    exact le_antisymm (hle u w hu hw h) (hle w u hw hu (Relation.EqvGen.symm _ _ h))

/-- Helper rewriting `l.getD i d` with a computed fallback `d` into a branch with fixed fallback
`0`, enabling polynomial-time certificates. -/
theorem getD_nat_eq_ite (l : List ℕ) (i d : ℕ) :
    l.getD i d = if decide (i < l.length) then l.getD i 0 else d := by
  by_cases h : i < l.length <;> simp [h]

/-- `repList` is computable in polynomial time. -/
theorem computableInPolyTime_repList :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => repList p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary) := by
  let encP : ℕ × List (ℕ × ℕ) ↪ List Bool :=
    encPair encUnary (encList (encPair encUnary encUnary))
  let encS : List ℕ ↪ List Bool := encList encUnary
  let encPar : ℕ × List ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encS encUnary)
  let encStepIn : (ℕ × List (ℕ × ℕ)) × List ℕ ↪ List Bool := encPair encP encS
  have hgetD : ∀ {α : Type} {encIn : α ↪ List Bool} {l : α → List ℕ} {i d : α → ℕ},
      ComputableInPolyTime l encIn encS →
      ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime d encIn encUnary →
      ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encUnary := by
    intro α encIn l i d hl hi hd
    have heq : (fun x => (l x).getD (i x) (d x)) =
        fun x => if decide (i x < (l x).length) then (l x).getD (i x) 0 else d x :=
      funext fun x => getD_nat_eq_ite (l x) (i x) (d x)
    rw [heq]
    refine ite' (unary_lt.comp (hi.prod ((length_list encUnary).comp hl))) ?_ hd
    exact listGetDWithInput hl hi 0
  have hstep : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List ℕ =>
      repStep q.1.1 q.1.2 q.2) encStepIn encS := by
    unfold repStep
    refine mapWithInput (unary_range' ((fst encP encS).fst')) ?_
    have hfold : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
          foldMin r.1.1.1 r.1.2 r.2 r.1.1.2 r.1.1.1)
        (encPair encStepIn encUnary) encUnary := by
      refine (foldlWith_spec (encA := encPair encUnary encUnary)
        (par := fun r : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => (r.1.1.1, (r.1.2, r.2)))
        (list := fun r => r.1.1.2) (init := fun r => r.1.1.1)
        (step := fun (p : ℕ × List ℕ × ℕ) (acc : ℕ) (e : ℕ × ℕ) =>
          if e.1 == p.2.2 then min acc (p.2.1.getD e.2 p.1)
          else if e.2 == p.2.2 then min acc (p.2.1.getD e.1 p.1)
          else acc)
        (by fun_prop) (by fun_prop) (by fun_prop) ?_
        (fun r _ acc => acc ≤ r.1.1.1) (fun _ => le_rfl) ?_
        (size := fun r => (encPair encStepIn encUnary r).length) PolyBounded.self ?_).1
      · refine ite' (by fun_prop)
          (unary_min' (by fun_prop) (hgetD (by fun_prop) (by fun_prop) (by fun_prop))) ?_
        exact ite' (by fun_prop)
          (unary_min' (by fun_prop) (hgetD (by fun_prop) (by fun_prop) (by fun_prop)))
          (by fun_prop)
      · intro r _ acc e _ hacc
        split_ifs
        · exact (min_le_left _ _).trans hacc
        · exact (min_le_left _ _).trans hacc
        · exact hacc
      · intro r _ acc _ hacc
        simp only [encUnary_apply, List.length_replicate]
        exact hacc.trans (by
          simp only [length_encPair, encStepIn, encP, encUnary_apply, List.length_replicate]
          omega)
    exact unary_min' (hgetD (by fun_prop) (by fun_prop) (by fun_prop)) hfold
  unfold repList
  refine (iterateWith_spec (par := id) (count := fun x => x.1)
    (init := fun x => List.range x.1) (step := fun x state => repStep x.1 x.2 state)
    id' (by fun_prop) (by fun_prop) hstep
    (fun x _ state => state.length = x.1 ∧ ∀ y ∈ state, y ≤ x.1)
    (fun x => ⟨by simp, fun y hy => Nat.le_of_lt (List.mem_range.mp hy)⟩)
    ?_
    (size := fun x => (encP x).length * (2 * (encP x).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)))
    ?_).1
  · intro x _ state _ ⟨hlen, hle⟩
    refine ⟨repStep_length x.1 x.2 state, fun y hy => ?_⟩
    rcases List.mem_iff_getElem.mp hy with ⟨u, hu, rfl⟩
    have huV : u < x.1 := by simpa [repStep_length] using hu
    rw [← List.getD_eq_getElem _ x.1 hu]
    dsimp only [id_eq]
    rw [repStep_getD huV]
    refine (min_le_left _ _).trans ?_
    by_cases hus : u < state.length
    · rw [List.getD_eq_getElem _ _ hus]; exact hle _ (List.getElem_mem hus)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hus)]
  · intro x _ state _ ⟨hlen, hle⟩
    have hx : x.1 ≤ (encP x).length := by
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate]; omega
    refine (length_encList_le encUnary state (b := x.1) fun y hy => by
      simpa [encUnary_apply] using hle y hy).trans ?_
    rw [hlen]
    exact Nat.mul_le_mul hx (by omega)

end PCSP

end Computability

end PaperLib
