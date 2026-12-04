module

public import CslibFrontier.Computability.Complexity.FineGrained.ThreeOccurrenceReduction
public import PaperLib.Computability.Complexity.ChordDiagram

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Dominating Set on Circle Graphs is NP-Complete

Textbook NP-completeness of **Dominating Set** restricted to circle graphs (`ChordDominatingSet` and
`CircleDominatingSet`), due to J. M. Keil (1993), formalized under standard Lean axioms.

We reduce `SAT` (`CNF ℕ`) in polynomial time via bounded-occurrence variable splitting
(`Cslib.Complexity.toThreeOccurrenceDense`) to obtain an equisatisfiable formula `ψ` on variables
`0, …, n - 1` in which every variable occurs between `1` and `3` times. Assembling the isolated
subdiagrams `chordForcedUnit` (for pure-polarity variables and a global exiting-chord dominator),
`chordChoiceUnit` (for `(1, 1)` variables), and `chordPathCoupledUnit` (for `(2, 1)` and `(1, 2)`
variables) from `PaperLib.Computability.Complexity.ChordDiagram` opposite pairwise disjoint clause
chords yields a valid chord diagram whose minimum dominating set size attains the prescribed budget
if and only if `ψ` is satisfiable.

## Main definitions

* `PaperLib.Computability.satToChordDominatingSet`: polynomial-time reduction from `SAT` to
  `ChordDominatingSet`.
* `PaperLib.Computability.chordToCircleDominatingSet`: polynomial-time reduction from
  `ChordDominatingSet` to `CircleDominatingSet`.

## Main results

* `PaperLib.Computability.satToChordDominatingSet_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_satToChordDominatingSet`,
  `PaperLib.Computability.polyTimeReducible_sat_chordDominatingSet`: correctness and polynomial
  running time of `satToChordDominatingSet`.
* `PaperLib.Computability.chordDominatingSet_npHard`,
  `PaperLib.Computability.chordDominatingSet_npComplete`: `ChordDominatingSet` is NP-complete.
* `PaperLib.Computability.circleDominatingSet_npHard`,
  `PaperLib.Computability.circleDominatingSet_npComplete`: **Keil's Theorem (1993)** — Dominating
  Set on circle graphs is NP-complete.

## References

* J. M. Keil, *The complexity of domination problems in circle graphs*, Discrete Appl. Math. 42
  (1993), no. 1, 51–63, doi:10.1016/0166-218X(93)90178-Q.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Occurrence-bounded chord-diagram reduction from `SAT` -/

private def occRight (n stride j r : ℕ) : ℕ := 100 * n + 20 + j * stride + 2 * (r + 1)

private def clauseChord (n stride j : ℕ) : ℕ × ℕ :=
  (100 * n + 20 + j * stride, 100 * n + 20 + j * stride + stride - 1)

private def varOccRights (ψ : CNF ℕ) (n stride v : ℕ) (pol : Bool) : List ℕ :=
  ψ.zipIdx.flatMap fun cj ↦
    (cj.1.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == pol)).map fun lr ↦
      occRight n stride cj.2 lr.2

private def forcedPair (v : ℕ) (rk : ℕ × ℕ) : List (ℕ × ℕ) :=
  chordForcedUnit (100 * v + 10 * rk.2) rk.1

private def varChords (v : ℕ) (posR negR : List ℕ) : List (ℕ × ℕ) :=
  match posR, negR with
  | _, [] => posR.zipIdx.flatMap (forcedPair v)
  | [], _ => negR.zipIdx.flatMap (forcedPair v)
  | [Rp], [Rm] => chordChoiceUnit (100 * v) Rp Rm
  | [Rp₁, Rp₂], [Rm] => chordPathCoupledUnit (100 * v) Rp₁ Rp₂ Rm
  | [Rp], [Rm₁, Rm₂] => chordPathCoupledUnit (100 * v) Rm₁ Rm₂ Rp
  | _, _ => []

private def varBudget (posR negR : List ℕ) : ℕ :=
  match posR, negR with
  | _, [] => posR.length | [], _ => negR.length | [_], [_] => 1
  | [_, _], [_] => 3 | [_], [_, _] => 3 | _, _ => 0

private def denseOcc3Main (ψ : CNF ℕ) : ChordDominatingSetInstance :=
  let n := ψ.numVars; let m := ψ.length; let stride := 2 * (ψ.vars.length + 2)
  ⟨⟨((List.range n).flatMap fun v ↦
        varChords v (varOccRights ψ n stride v true) (varOccRights ψ n stride v false)) ++
      chordForcedUnit (100 * n) (100 * n + 20 + m * stride + 4) ++
      ((List.range m).map fun j ↦ clauseChord n stride j)⟩,
    1 + ((List.range n).map fun v ↦
      varBudget (varOccRights ψ n stride v true) (varOccRights ψ n stride v false)).sum⟩

/-- Construct the chord-diagram dominating-set instance for a dense occurrence-`≤ 3` CNF `ψ`. -/
private def denseOcc3ToChordDS (ψ : CNF ℕ) : ChordDominatingSetInstance :=
  if ψ.isEmpty then chordDSYes else if ψ.any List.isEmpty then chordDSNo else denseOcc3Main ψ

/-- Polynomial-time reduction from `SAT` (`CNF ℕ`) to `ChordDominatingSet`. -/
def satToChordDominatingSet (φ : CNF ℕ) : ChordDominatingSetInstance :=
  denseOcc3ToChordDS (toThreeOccurrenceDense φ)

/-! ### 5. Full correctness of `denseOcc3ToChordDS` and `satToChordDominatingSet` -/

private lemma varOccRights_length_add (ψ : CNF ℕ) (n stride v : ℕ) :
    (varOccRights ψ n stride v true).length + (varOccRights ψ n stride v false).length =
      ψ.vars.count v := by
  have hcl (cl : Clause ℕ) :
      ((cl.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == true)).length +
       (cl.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == false)).length) =
      (cl.map Prod.fst).count v := by
    suffices ∀ (L : Clause ℕ) (k : ℕ),
        ((L.zipIdx k).filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == true)).length +
        ((L.zipIdx k).filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == false)).length =
        (L.map Prod.fst).count v from this cl 0
    intro L; induction L with
    | nil => simp
    | cons l tl ih =>
        intro k; rcases l with ⟨w, b⟩
        by_cases hw : w = v
        · subst hw; have := ih (k + 1)
          cases b <;>
            simp only [List.zipIdx_cons, List.filter_cons, decide_true, Bool.true_and,
              List.map_cons, List.count_cons_self, beq_self_eq_true,
              show (false == true) = false from rfl, show (true == false) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · simp only [List.zipIdx_cons, List.filter_cons, decide_eq_false hw, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons_of_ne hw]
          exact ih (k + 1)
  suffices ∀ (F : CNF ℕ) (j0 : ℕ),
      ((F.zipIdx j0).flatMap fun cj ↦
        (cj.1.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == true)).map fun lr ↦
          occRight n stride cj.2 lr.2).length +
      ((F.zipIdx j0).flatMap fun cj ↦
        (cj.1.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == false)).map fun lr ↦
          occRight n stride cj.2 lr.2).length = (CNF.vars F).count v from this ψ 0
  intro F; induction F with
  | nil => simp [CNF.vars]
  | cons cl tl ih =>
      intro j0; have := hcl cl; have := ih (j0 + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
        show CNF.vars (cl :: tl) = cl.map Prod.fst ++ CNF.vars tl by simp [CNF.vars],
        List.count_append]; omega

private lemma mem_varOccRights {ψ : CNF ℕ} {n stride v : ℕ} {pol : Bool} {R : ℕ} :
    R ∈ varOccRights ψ n stride v pol ↔
      ∃ (cl : Clause ℕ) (j : ℕ) (r : ℕ),
        ψ[j]? = some cl ∧ cl[r]? = some (v, pol) ∧ R = occRight n stride j r := by
  simp only [varOccRights, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨cl, j, hj, w, b, r, ⟨hr, hw, hb⟩, hR⟩
    subst hw; subst hb; exact ⟨cl, j, r, hj, hr, hR.symm⟩
  · rintro ⟨cl, j, r, hj, hr, rfl⟩; exact ⟨cl, j, hj, v, pol, r, ⟨hr, rfl, rfl⟩, rfl⟩

private lemma occRight_inj {n stride j₁ r₁ j₂ r₂ : ℕ} (hr₁ : 2 * (r₁ + 1) < stride)
    (hr₂ : 2 * (r₂ + 1) < stride) (heq : occRight n stride j₁ r₁ = occRight n stride j₂ r₂) :
    j₁ = j₂ ∧ r₁ = r₂ := by
  dsimp [occRight] at heq
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := Nat.mul_le_mul_right stride hlt; rw [Nat.add_one_mul] at this; omega
    · rfl
    · have := Nat.mul_le_mul_right stride hgt; rw [Nat.add_one_mul] at this; omega
  subst hj; exact ⟨rfl, by omega⟩

private lemma clause_length_le_vars (ψ : CNF ℕ) {cl : Clause ℕ} (hcl : cl ∈ ψ) :
    cl.length ≤ ψ.vars.length :=
  CNF.length_vars ψ ▸ List.le_sum_of_mem (List.mem_map_of_mem hcl)

private lemma nodup_varOccRights (ψ : CNF ℕ) (n : ℕ) {stride : ℕ}
    (hstride : stride = 2 * (ψ.vars.length + 2)) (v : ℕ) (pol : Bool) :
    (varOccRights ψ n stride v pol).Nodup := by
  have hcl (cl : Clause ℕ) (hcl : cl ∈ ψ) (j : ℕ) :
      ((cl.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == pol)).map fun lr ↦
        occRight n stride j lr.2).Nodup := by
    have hnd : (cl.zipIdx.filter fun lr ↦ decide (lr.1.1 = v) && (lr.1.2 == pol)).Nodup :=
      (List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
        simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at h; exact Fin.ext h.2).filter _
    rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy heq
    simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?] at hx hy
    have hxl : x.2 < cl.length := (List.getElem?_eq_some_iff.mp hx.1).1
    have hyl : y.2 < cl.length := (List.getElem?_eq_some_iff.mp hy.1).1
    have hclL := clause_length_le_vars ψ hcl
    have hr := (occRight_inj (by omega) (by omega) heq).2
    have hfst : x.1 = y.1 := Option.some.inj (hx.1.symm.trans (hr ▸ hy.1))
    exact Prod.ext hfst hr
  have hndZ : ψ.zipIdx.Nodup :=
    List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at h; exact Fin.ext h.2
  refine List.nodup_flatMap.mpr ⟨fun cj hcj ↦ ?_, hndZ.imp_of_mem fun {c₁ c₂} h1 h2 hne ↦ ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?] at hcj
    exact hcl cj.1 (List.mem_of_getElem? hcj) cj.2
  · refine List.disjoint_left.mpr fun R hR1 hR2 ↦ ?_
    rw [List.mem_zipIdx_iff_getElem?] at h1 h2
    simp only [List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?] at hR1 hR2
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hR1; obtain ⟨y, ⟨hy, _⟩, heq⟩ := hR2
    have := (List.getElem?_eq_some_iff.mp hx).1; have := (List.getElem?_eq_some_iff.mp hy).1
    have := clause_length_le_vars ψ (List.mem_of_getElem? h1)
    have := clause_length_le_vars ψ (List.mem_of_getElem? h2)
    have hj := (occRight_inj (by omega) (by omega) heq.symm).1
    exact hne (Prod.ext (Option.some.inj (h1.symm.trans (hj ▸ h2))) hj)

private lemma varOccRights_disjoint (ψ : CNF ℕ) (n : ℕ) {stride : ℕ}
    (hstride : stride = 2 * (ψ.vars.length + 2)) {v₁ v₂ : ℕ} {p₁ p₂ : Bool}
    (hne : (v₁, p₁) ≠ (v₂, p₂)) {R : ℕ}
    (h1 : R ∈ varOccRights ψ n stride v₁ p₁) (h2 : R ∈ varOccRights ψ n stride v₂ p₂) :
    False := by
  obtain ⟨cl₁, j₁, r₁, hj₁, hr₁, rfl⟩ := mem_varOccRights.mp h1
  obtain ⟨cl₂, j₂, r₂, hj₂, hr₂, heq⟩ := mem_varOccRights.mp h2
  have := clause_length_le_vars ψ (List.mem_of_getElem? hj₁)
  have := clause_length_le_vars ψ (List.mem_of_getElem? hj₂)
  have := (List.getElem?_eq_some_iff.mp hr₁).1; have := (List.getElem?_eq_some_iff.mp hr₂).1
  obtain ⟨rfl, rfl⟩ := occRight_inj (by omega) (by omega) heq.symm
  obtain rfl := Option.some.inj (hj₁.symm.trans hj₂)
  exact hne (Option.some.inj (hr₁.symm.trans hr₂))

private lemma forcedList_spec (v : ℕ) (L : List ℕ) (hL3 : L.length ≤ 3) (hLnd : L.Nodup)
    (hLbd : ∀ R ∈ L, 100 * v + 100 ≤ R) :
    let ch := L.zipIdx.flatMap fun rk ↦ chordForcedUnit (100 * v + 10 * rk.2) rk.1
    (∀ c ∈ ch, c.1 < c.2 ∧ 100 * v < c.1 ∧ c.1 < 100 * v + 100 ∧
      (c.2 < 100 * v + 100 ∨ c.2 ∈ L)) ∧
    (ch.flatMap fun c ↦ [c.1, c.2]).Nodup ∧
    ch.length = 3 * L.length ∧
    (∀ k : Fin L.length, ∀ t : Fin 3,
      ch[3 * k.1 + t.1]'(by
        have hfl (b R : ℕ) : (chordForcedUnit b R).length = 3 := rfl
        have : ch.length = 3 * L.length := by
          dsimp [ch]; rw [List.length_flatMap]; simp [hfl, Nat.mul_comm]
        omega) = (chordForcedUnit (100 * v + 10 * k.1) L[k.1])[t.1]) ∧
    ∀ (D : ChordDiagram) (off : ℕ) (hoff : off + ch.length ≤ D.chords.length)
      (_ : ∀ t : Fin ch.length, D.chords[off + t.1]'(by omega) = ch[t.1])
      (_ : ∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + ch.length) →
        (D.chords[k.1]).2 ≤ 100 * v ∨ 100 * v + 100 ≤ (D.chords[k.1]).1 ∨
          ((D.chords[k.1]).1 ≤ 100 * v ∧ 100 * v + 100 ≤ (D.chords[k.1]).2)),
      let g : Fin ch.length → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
      let blk : Finset (Fin D.chords.length) := Finset.univ.image g
      (∀ S : Finset (Fin D.chords.length),
        D.toSimpleGraph.IsDominatingSet (S : Set _) → L.length ≤ (S ∩ blk).card) ∧
      (∃ W : Finset (Fin D.chords.length), W ⊆ blk ∧ W.card = L.length ∧
        (∀ t : Fin ch.length, (ch[t.1]).2 < 100 * v + 100 →
          g t ∈ W ∨ ∃ s ∈ W, D.toSimpleGraph.Adj (g t) s) ∧
        (∀ R ∈ L, ∃ t : Fin ch.length, g t ∈ W ∧ (ch[t.1]).2 = R)) := by
    classical
    intro ch
    have hfl (b R : ℕ) : (chordForcedUnit b R).length = 3 := rfl
    have hfu (b R : ℕ) : chordForcedUnit b R = [(b + 1, b + 7), (b + 2, b + 6), (b + 4, R)] := rfl
    have hlen : ch.length = 3 * L.length := by
      dsimp [ch]; rw [List.length_flatMap]; simp [hfl, Nat.mul_comm]
    have hidx (k : Fin L.length) (t : Fin 3) :
        ch[3 * k.1 + t.1]'(by omega) = (chordForcedUnit (100 * v + 10 * k.1) L[k.1])[t.1] := by
      have hgen : ∀ (M : List ℕ) (s : ℕ) (i : ℕ) (hi : i < M.length) (t : Fin 3),
          ((M.zipIdx s).flatMap fun rk ↦ chordForcedUnit (100 * v + 10 * rk.2) rk.1)[3 * i +
            t.1]'(by
            rw [List.length_flatMap]; simp [hfl]; omega) =
          (chordForcedUnit (100 * v + 10 * (s + i)) M[i])[t.1] := by
        intro M; induction M with
        | nil => intro _ _ hi; simp at hi
        | cons a tl ih =>
            intro s i hi t
            rcases i with _ | i'
            · fin_cases t <;> rfl
            · have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
              have hpos : 3 * (i' + 1) + t.1 = 3 + (3 * i' + t.1) := by omega
              have hss : s + (i' + 1) = (s + 1) + i' := by omega
              simp only [List.zipIdx_cons, List.flatMap_cons]
              rw [List.getElem_append_right (by rw [hfl]; omega)]
              simpa [hfl, hss, show 3 * (i' + 1) + t.1 - 3 = 3 * i' + t.1 by omega]
                using ih (s + 1) i' hi' t
      simpa using hgen L 0 k.1 k.2 t
    have hgeom : ∀ c ∈ ch, c.1 < c.2 ∧ 100 * v < c.1 ∧ c.1 < 100 * v + 100 ∧
        (c.2 < 100 * v + 100 ∨ c.2 ∈ L) := by
      intro c hc
      obtain ⟨idx, hidx', rfl⟩ := List.getElem_of_mem hc
      let k : Fin L.length := ⟨idx / 3, by omega⟩
      let t : Fin 3 := ⟨idx % 3, by omega⟩
      have heq : idx = 3 * k.1 + t.1 := by dsimp [k, t]; omega
      simp only [heq, hidx k t]
      have hRk : 100 * v + 100 ≤ L[k.1] := hLbd _ (List.getElem_mem k.2)
      have hmem := (chordForcedUnit_props (b := 100 * v + 10 * k.1) (R := L[k.1]) (by omega)).1
        _ (List.getElem_mem t.2)
      have hk3 : k.1 < 3 := by omega
      refine ⟨hmem.1, by omega, by omega, ?_⟩
      rcases hmem.2.2.2 with hlt | hrfl
      · exact .inl (by omega)
      · exact .inr (hrfl.symm ▸ List.getElem_mem k.2)
    have hnd : (ch.flatMap fun c ↦ [c.1, c.2]).Nodup := by
      have hfl : (ch.flatMap fun c ↦ [c.1, c.2]) = L.zipIdx.flatMap fun rk ↦
          (chordForcedUnit (100 * v + 10 * rk.2) rk.1).flatMap fun c ↦ [c.1, c.2] := by
        dsimp [ch]; induction L.zipIdx with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, List.flatMap_append, ih]
      have hndZ : L.zipIdx.Nodup :=
        List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
          simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at h; exact Fin.ext h.2
      rw [hfl]; refine List.nodup_flatMap.mpr ⟨fun rk hrk ↦ ?_,
        hndZ.imp_of_mem fun {r₁ r₂} h1 h2 hne ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?] at hrk
        have := (List.getElem?_eq_some_iff.mp hrk).1; have := hLbd _ (List.mem_of_getElem? hrk)
        exact (chordForcedUnit_props (by omega)).2
      · rw [List.mem_zipIdx_iff_getElem?] at h1 h2
        have := (List.getElem?_eq_some_iff.mp h1).1; have := (List.getElem?_eq_some_iff.mp h2).1
        have hk : r₁.2 ≠ r₂.2 := fun hk ↦
          hne (Prod.ext (Option.some.inj (h1.symm.trans (hk ▸ h2))) hk)
        have := hLbd _ (List.mem_of_getElem? h1); have := hLbd _ (List.mem_of_getElem? h2)
        have : r₁.1 ≠ r₂.1 := fun hr ↦ by
          obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp h1
          obtain ⟨_, e2⟩ := List.getElem?_eq_some_iff.mp h2
          exact hk ((List.Nodup.getElem_inj_iff hLnd).mp (e1.trans (hr.trans e2.symm)))
        dsimp only at hx1 hx2; rw [hfu] at hx1 hx2
        simp only [List.flatMap_cons, List.flatMap_nil, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hx1 hx2; omega
    refine ⟨hgeom, hnd, hlen, hidx, fun D off hoff hslice hiso ↦ ?_⟩
    intro g blk
    have hunit (k : Fin L.length) :=
      chordForcedUnit_domination (D := D) (b := 100 * v + 10 * k.1) (R := L[k.1])
        (off := off + 3 * k.1) (by have := hLbd _ (List.getElem_mem k.2); have := k.2; omega)
        (by have := k.2; omega) (fun t ↦ by
          simpa [Nat.add_assoc, hidx k t] using hslice ⟨3 * k.1 + t.1, by have := k.2; omega⟩)
        (fun q hq ↦ by
          by_cases hqAll : off ≤ q.1 ∧ q.1 < off + ch.length
          · let idx := q.1 - off; have hidx_lt : idx < ch.length := by omega
            let k' : Fin L.length := ⟨idx / 3, by omega⟩; let t' : Fin 3 := ⟨idx % 3, by omega⟩
            have hkk : k' ≠ k := fun h ↦ by subst h; dsimp [k', idx] at hq; omega
            have hqe : D.chords[q.1] = (chordForcedUnit (100 * v + 10 * k'.1) L[k'.1])[t'.1] := by
              have hq_eq : D.chords[q.1] = D.chords[off + idx]'(by omega) := by congr 1; omega
              have hch_eq : ch[idx] = ch[3 * k'.1 + t'.1]'(by have := k'.2; omega) := by
                congr 1; dsimp [k', t']; omega
              exact hq_eq.trans ((hslice ⟨idx, hidx_lt⟩).trans (hch_eq.trans (hidx k' t')))
            have := hLbd _ (List.getElem_mem k'.2); have : k.1 < 3 := by omega
            have : k'.1 < 3 := by omega
            rw [hqe]; have hcf := (chordForcedUnit_props (b := 100 * v + 10 * k'.1) (R := L[k'.1])
              (by omega)).1 _ (List.getElem_mem t'.2)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk) with hlt | hgt
            · rcases hcf.2.2.2 with h1 | h2 <;> [left; (right; right)] <;> omega
            · right; left; omega
          · have hk1 : k.1 < 3 := by omega
            rcases hiso q hqAll with h | h | ⟨h1, h2⟩ <;> omega)
    refine ⟨fun S hS ↦ ?_, ?_⟩
    · let sub (k : Fin L.length) : Finset (Fin D.chords.length) :=
        S ∩ Finset.univ.image (fun t : Fin 3 ↦ (⟨off + 3 * k.1 + t.1, by have := k.2; omega⟩))
      have hdisj : ∀ k₁ k₂ : Fin L.length, k₁ ≠ k₂ → Disjoint (sub k₁) (sub k₂) :=
        fun k₁ k₂ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
          obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx2).2
          have hv := congrArg Fin.val heq; dsimp at hv
          exact hne (Fin.ext (by omega))
      have hsubU : (Finset.univ : Finset (Fin L.length)).biUnion sub ⊆ S ∩ blk := fun x hx ↦ by
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hxS, t, _, rfl⟩ :=
          (Finset.mem_inter.mp hxk).imp_right Finset.mem_image.mp
        exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr
          ⟨⟨3 * k.1 + t.1, by have := k.2; omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [g]; omega)⟩⟩
      calc L.length = ∑ _k : Fin L.length, 1 := by simp
        _ ≤ ∑ k : Fin L.length, (sub k).card := Finset.sum_le_sum fun k _ ↦ (hunit k).1 S hS |>.1
        _ = ((Finset.univ : Finset (Fin L.length)).biUnion sub).card :=
            (Finset.card_biUnion fun a _ b _ h ↦ hdisj a b h).symm
        _ ≤ (S ∩ blk).card := Finset.card_le_card hsubU
    · let f : Fin L.length → Fin D.chords.length :=
        fun k ↦ g ⟨3 * k.1 + 2, by have := k.2; omega⟩
      have hfinj : Function.Injective f := fun a b h ↦ by
        have := congrArg Fin.val h; dsimp [f, g] at this; exact Fin.ext (by omega)
      let W := (Finset.univ : Finset (Fin L.length)).image f
      refine ⟨W, fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image_of_mem g (Finset.mem_univ _),
        by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin],
        fun t ht ↦ ?_, fun R hR ↦ ?_⟩
      · let k : Fin L.length := ⟨t.1 / 3, by omega⟩
        have hmemW : f k ∈ W := Finset.mem_image_of_mem f (Finset.mem_univ k)
        have hmod : t.1 % 3 = 0 ∨ t.1 % 3 = 1 ∨ t.1 % 3 = 2 := by omega
        rcases hmod with hr0 | hr1 | hr2
        · have hgt : g t = ⟨off + 3 * k.1 + 0, by have := k.2; omega⟩ :=
            Fin.ext (by dsimp [g, k]; omega)
          rw [hgt]; exact .inr ⟨f k, hmemW, by simpa [f, g, Nat.add_assoc] using (hunit k).2.1⟩
        · have hgt : g t = ⟨off + 3 * k.1 + 1, by have := k.2; omega⟩ :=
            Fin.ext (by dsimp [g, k]; omega)
          rw [hgt]; exact .inr ⟨f k, hmemW, by simpa [f, g, Nat.add_assoc] using (hunit k).2.2⟩
        · have hce : ch[t.1] = ch[3 * k.1 + (2 : Fin 3).1]'(by have := k.2; omega) := by
            congr 1; dsimp [k]; omega
          have h2eq : (ch[t.1]).2 = L[k.1] := (congrArg Prod.snd (hce.trans (hidx k 2)))
          have := hLbd _ (List.getElem_mem k.2); omega
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
        refine ⟨⟨3 * i + 2, by omega⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩, ?_⟩
        exact congrArg Prod.snd (hidx ⟨i, hi⟩ 2)

private lemma pathCoupled_varSpec (v R₁ R₂ Rm : ℕ)
    (h1 : 100 * v + 100 ≤ R₁) (h2 : 100 * v + 100 ≤ R₂) (hm : 100 * v + 100 ≤ Rm)
    (h12 : R₁ ≠ R₂) (h1m : R₁ ≠ Rm) (h2m : R₂ ≠ Rm) :
    let ch := chordPathCoupledUnit (100 * v) R₁ R₂ Rm
    (∀ c ∈ ch, c.1 < c.2 ∧ 100 * v < c.1 ∧ c.1 < 100 * v + 100 ∧
      (c.2 < 100 * v + 100 ∨ c.2 ∈ [R₁, R₂] ∨ c.2 ∈ [Rm])) ∧
    (ch.flatMap fun c ↦ [c.1, c.2]).Nodup ∧
    (∀ R ∈ [R₁, R₂], ∃ t : Fin ch.length, (ch[t.1]).2 = R) ∧
    (∀ R ∈ [Rm], ∃ t : Fin ch.length, (ch[t.1]).2 = R) ∧
    (∀ (D : ChordDiagram) (off : ℕ) (hoff : off + ch.length ≤ D.chords.length),
      (∀ t : Fin ch.length, D.chords[off + t.1]'(by omega) = ch[t.1]) →
      (∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + ch.length) →
        (D.chords[k.1]).2 ≤ 100 * v ∨ 100 * v + 100 ≤ (D.chords[k.1]).1 ∨
          ((D.chords[k.1]).1 ≤ 100 * v ∧ 100 * v + 100 ≤ (D.chords[k.1]).2)) →
      let g : Fin ch.length → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
      let blk : Finset (Fin D.chords.length) := Finset.univ.image g
      (∀ S : Finset (Fin D.chords.length),
        D.toSimpleGraph.IsDominatingSet (S : Set _) →
        3 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = 3 →
          ¬ ((∃ t : Fin ch.length, g t ∈ S ∧ (ch[t.1]).2 ∈ [R₁, R₂]) ∧
             (∃ t : Fin ch.length, g t ∈ S ∧ (ch[t.1]).2 ∈ [Rm])))) ∧
      (∀ maj : Bool, ∃ W : Finset (Fin D.chords.length),
        W ⊆ blk ∧ W.card = 3 ∧
        (∀ t : Fin ch.length, (ch[t.1]).2 < 100 * v + 100 →
          g t ∈ W ∨ ∃ s ∈ W, D.toSimpleGraph.Adj (g t) s) ∧
        (∀ R ∈ (if maj then [R₁, R₂] else [Rm]),
          ∃ t : Fin ch.length, g t ∈ W ∧ (ch[t.1]).2 = R))) := by
    classical
    obtain ⟨hgeom, hnd⟩ := chordPathCoupledUnit_props (b := 100 * v)
      (by omega) (by omega) (by omega) h12 h1m h2m
    have hclen : (chordPathCoupledUnit (100 * v) R₁ R₂ Rm).length = 12 := rfl
    refine ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hgeom c hc; ⟨a, b, by omega,
        d.elim (fun h ↦ .inl (by omega)) fun h ↦
          h.elim (fun r ↦ .inr (.inl (by simp [r]))) fun h ↦
            h.elim (fun r ↦ .inr (.inl (by simp [r]))) (fun r ↦ .inr (.inr (by simp [r])))⟩,
      hnd,
      fun R hR ↦ by
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact ⟨⟨3, by omega⟩, rfl⟩
        · obtain rfl := List.mem_singleton.mp hR'; exact ⟨⟨10, by omega⟩, rfl⟩,
      fun R hR ↦ by obtain rfl := List.mem_singleton.mp hR; exact ⟨⟨11, by omega⟩, rfl⟩,
      fun D off hoff hsl hiso ↦ ?_⟩
    have hoff12 : off + 12 ≤ D.chords.length := hoff
    have hgad := chordPathCoupledUnit_domination (D := D) (b := 100 * v) (R₁ := R₁) (R₂ := R₂)
      (Rm := Rm) (off := off) (by omega) (by omega) (by omega) hoff12 hsl
      (fun k hk ↦ by rcases hiso k hk with h | h | ⟨ha, hb⟩ <;> omega)
    let g : Fin 12 → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    have hginj : Function.Injective g := fun a c h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hsub3 (a b c : Fin 12) : ({g a, g b, g c} : Finset _) ⊆ blk := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    have hcard3 (s : Finset (Fin 12)) (hs : s.card = 3) : (s.image g).card = 3 := by
      rw [Finset.card_image_of_injective _ hginj, hs]
    have hpc : chordPathCoupledUnit (100 * v) R₁ R₂ Rm =
        [(100 * v + 2, 100 * v + 26), (100 * v + 4, 100 * v + 24), (100 * v + 12, 100 * v + 30),
         (100 * v + 16, R₁), (100 * v + 28, 100 * v + 36), (100 * v + 34, 100 * v + 42),
         (100 * v + 40, 100 * v + 48), (100 * v + 46, 100 * v + 58), (100 * v + 50, 100 * v + 74),
         (100 * v + 52, 100 * v + 72), (100 * v + 56, R₂), (100 * v + 66, Rm)] := rfl
    have hloc (t : Fin 12)
        (ht : ((chordPathCoupledUnit (100 * v) R₁ R₂ Rm)[t.1]'(by omega)).2 < 100 * v + 100) :
        t.1 ≠ 3 ∧ t.1 ≠ 10 ∧ t.1 ≠ 11 := by
      simp only [hpc] at ht; fin_cases t <;>
        (simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ht; dsimp; omega)
    have h11_of (kf : Fin 12) (hf : ((chordPathCoupledUnit (100 * v) R₁ R₂ Rm)[kf.1]).2 = Rm) :
        kf = 11 := by
      simp only [hpc] at hf; fin_cases kf <;>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf <;> first | rfl | omega
    have h3_10_of (kf : Fin 12)
        (hf : ((chordPathCoupledUnit (100 * v) R₁ R₂ Rm)[kf.1]).2 = R₁ ∨
          ((chordPathCoupledUnit (100 * v) R₁ R₂ Rm)[kf.1]).2 = R₂) : kf = 3 ∨ kf = 10 := by
      simp only [hpc] at hf; fin_cases kf <;>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf <;>
        rcases hf with h | h <;> first | exact .inl rfl | exact .inr rfl | omega
    refine ⟨fun S hS ↦ ⟨(hgad.1 S hS).1, fun hc3 ⟨⟨t12, h12S, h12M⟩, ⟨tm, htmS, htmM⟩⟩ ↦ ?_⟩,
      fun maj ↦ ?_⟩
    · have htm11 := h11_of ⟨tm.1, tm.2⟩ (List.mem_singleton.mp htmM)
      obtain ⟨hn3, hn10⟩ := (hgad.1 S hS).2 hc3 (by rw [← htm11]; exact htmS)
      rcases h3_10_of ⟨t12.1, t12.2⟩ (by simpa using h12M) with he | he
      · exact hn3 (by rw [← he]; exact h12S)
      · exact hn10 (by rw [← he]; exact h12S)
    · cases maj
      · exact ⟨{g 2, g 6, g 11}, hsub3 2 6 11, by simpa using hcard3 {2, 6, 11} (by decide),
          fun t ht ↦ hgad.2.2 t (hloc t ht),
          fun R hR ↦ by
            obtain rfl := List.mem_singleton.mp hR; exact ⟨⟨11, by omega⟩, by simp [g], rfl⟩⟩
      · exact ⟨{g 3, g 5, g 10}, hsub3 3 5 10, by simpa using hcard3 {3, 5, 10} (by decide),
          fun t ht ↦ hgad.2.1 t (hloc t ht),
          fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact ⟨⟨3, by omega⟩, by simp [g], rfl⟩
            · obtain rfl := List.mem_singleton.mp hR'; exact ⟨⟨10, by omega⟩, by simp [g], rfl⟩⟩

private def VarSpec (v : ℕ) (posR negR : List ℕ) (ch : List (ℕ × ℕ)) (bv : ℕ) : Prop :=
  (∀ c ∈ ch, c.1 < c.2 ∧ 100 * v < c.1 ∧ c.1 < 100 * v + 100 ∧
    (c.2 < 100 * v + 100 ∨ c.2 ∈ posR ∨ c.2 ∈ negR)) ∧
  (ch.flatMap fun c ↦ [c.1, c.2]).Nodup ∧
  (∀ R ∈ posR, ∃ t : Fin ch.length, (ch[t.1]).2 = R) ∧
  (∀ R ∈ negR, ∃ t : Fin ch.length, (ch[t.1]).2 = R) ∧ bv ≤ ch.length ∧
  ∀ (D : ChordDiagram) (off : ℕ) (hoff : off + ch.length ≤ D.chords.length)
    (_ : ∀ t : Fin ch.length, D.chords[off + t.1]'(by omega) = ch[t.1])
    (_ : ∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + ch.length) →
      (D.chords[k.1]).2 ≤ 100 * v ∨ 100 * v + 100 ≤ (D.chords[k.1]).1 ∨
        ((D.chords[k.1]).1 ≤ 100 * v ∧ 100 * v + 100 ≤ (D.chords[k.1]).2)),
    let g : Fin ch.length → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    (∀ S : Finset (Fin D.chords.length), D.toSimpleGraph.IsDominatingSet (S : Set _) →
      bv ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = bv →
        ¬ ((∃ t : Fin ch.length, g t ∈ S ∧ (ch[t.1]).2 ∈ posR) ∧
           (∃ t : Fin ch.length, g t ∈ S ∧ (ch[t.1]).2 ∈ negR)))) ∧
    (∀ val : Bool, ∃ W : Finset (Fin D.chords.length), W ⊆ blk ∧ W.card = bv ∧
      (∀ t : Fin ch.length, (ch[t.1]).2 < 100 * v + 100 →
        g t ∈ W ∨ ∃ s ∈ W, D.toSimpleGraph.Adj (g t) s) ∧
      (∀ R ∈ (if val then posR else negR), ∃ t : Fin ch.length, g t ∈ W ∧ (ch[t.1]).2 = R))

private lemma varChords_spec {v : ℕ} {posR negR : List ℕ}
    (hcnt1 : 1 ≤ posR.length + negR.length) (hcnt3 : posR.length + negR.length ≤ 3)
    (hndP : posR.Nodup) (hndN : negR.Nodup) (hdisjPN : ∀ R ∈ posR, R ∉ negR)
    (hbdP : ∀ R ∈ posR, 100 * v + 100 ≤ R) (hbdN : ∀ R ∈ negR, 100 * v + 100 ≤ R) :
    VarSpec v posR negR (varChords v posR negR) (varBudget posR negR) := by
  classical
  have _ := hcnt1
  rcases negR with _ | ⟨Rm₁, tailN⟩
  · obtain ⟨hgeom, hnd, hlen, hidx, hdom⟩ :=
      forcedList_spec v posR (by simpa using hcnt3) hndP hbdP
    have hch : varChords v posR [] =
        posR.zipIdx.flatMap fun rk ↦ chordForcedUnit (100 * v + 10 * rk.2) rk.1 := by
      cases posR <;> rfl
    have hbv : varBudget posR [] = posR.length := by cases posR <;> rfl
    rw [hch, hbv]
    refine ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hgeom c hc; ⟨a, b, c', d.imp_right Or.inl⟩,
      hnd, fun R hR ↦ let ⟨i, hi, he⟩ := List.getElem_of_mem hR;
        ⟨⟨3 * i + 2, by rw [hlen]; omega⟩, (congrArg Prod.snd (hidx ⟨i, hi⟩ 2)).trans he⟩,
      by simp, by rw [hlen]; omega, fun D off hoff hsl hiso ↦ ?_⟩
    obtain ⟨hlb, W, hWsub, hWcard, hWloc, hWcov⟩ := hdom D off hoff hsl hiso
    exact ⟨fun S hS ↦ ⟨hlb S hS, fun _ ⟨_, _, _, hm⟩ ↦ by simp at hm⟩, fun val ↦
      ⟨W, hWsub, hWcard, hWloc, fun R hR ↦ by cases val; exacts [by simp at hR, hWcov R hR]⟩⟩
  · rcases posR with _ | ⟨Rp₁, tailP⟩
    · obtain ⟨hgeom, hnd, hlen, hidx, hdom⟩ :=
        forcedList_spec v (Rm₁ :: tailN) (by simpa using hcnt3) hndN hbdN
      change VarSpec v [] (Rm₁ :: tailN) ((Rm₁ :: tailN).zipIdx.flatMap fun rk ↦
        chordForcedUnit (100 * v + 10 * rk.2) rk.1) (Rm₁ :: tailN).length
      refine ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hgeom c hc; ⟨a, b, c', d.imp_right Or.inr⟩,
        hnd, by simp, fun R hR ↦ let ⟨i, hi, he⟩ := List.getElem_of_mem hR;
          ⟨⟨3 * i + 2, by rw [hlen]; omega⟩, (congrArg Prod.snd (hidx ⟨i, hi⟩ 2)).trans he⟩,
        by rw [hlen]; omega, fun D off hoff hsl hiso ↦ ?_⟩
      obtain ⟨hlb, W, hWsub, hWcard, hWloc, hWcov⟩ := hdom D off hoff hsl hiso
      exact ⟨fun S hS ↦ ⟨hlb S hS, fun _ ⟨⟨_, _, hm⟩, _⟩ ↦ by simp at hm⟩, fun val ↦
        ⟨W, hWsub, hWcard, hWloc, fun R hR ↦ by cases val; exacts [hWcov R hR, by simp at hR]⟩⟩
    · rcases tailN with _ | ⟨Rm₂, _ | _⟩
      · rcases tailP with _ | ⟨Rp₂, _ | _⟩
        · have hRp := hbdP Rp₁ List.mem_cons_self; have hRm := hbdN Rm₁ List.mem_cons_self
          have hne : Rp₁ ≠ Rm₁ := fun h ↦ hdisjPN Rp₁ List.mem_cons_self (h ▸ List.mem_cons_self)
          obtain ⟨hgeom, hnd⟩ := chordChoiceUnit_props (b := 100 * v) (by omega) (by omega) hne
          have hclen : (chordChoiceUnit (100 * v) Rp₁ Rm₁).length = 4 := rfl
          change VarSpec v [Rp₁] [Rm₁] (chordChoiceUnit (100 * v) Rp₁ Rm₁) 1
          refine ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hgeom c hc; ⟨a, b, by omega,
              d.elim (fun h ↦ .inl (by omega)) fun h ↦
                h.elim (fun r ↦ .inr (.inl (by simp [r]))) (fun r ↦ .inr (.inr (by simp [r])))⟩,
            hnd,
            fun R hR ↦ by obtain rfl :=
              List.mem_singleton.mp hR; exact ⟨⟨2, by rw [hclen]; omega⟩, rfl⟩,
            fun R hR ↦ by obtain rfl :=
              List.mem_singleton.mp hR; exact ⟨⟨3, by rw [hclen]; omega⟩, rfl⟩,
            by rw [hclen]; omega, fun D off hoff hsl hiso ↦ ?_⟩
          have hgad := chordChoiceUnit_domination (D := D) (b := 100 * v) (Rp := Rp₁) (Rm := Rm₁)
            (off := off) (by omega) (by omega) hoff hsl
            (fun k hk ↦ by rcases hiso k hk with h | h | ⟨h1, h2⟩ <;> omega)
          let g : Fin 4 → Fin D.chords.length := fun t ↦ ⟨off + t.1, by rw [hclen] at hoff; omega⟩
          have hcu : chordChoiceUnit (100 * v) Rp₁ Rm₁ =
              [(100 * v + 2, 100 * v + 22), (100 * v + 4, 100 * v + 20),
               (100 * v + 10, Rp₁), (100 * v + 14, Rm₁)] := rfl
          have h2_of (kf : Fin 4) (hf : ((chordChoiceUnit (100 * v) Rp₁ Rm₁)[kf.1]).2 = Rp₁) :
              kf = 2 := by
            simp only [hcu] at hf; fin_cases kf <;>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf <;>
              first | rfl | omega
          have h3_of (kf : Fin 4) (hf : ((chordChoiceUnit (100 * v) Rp₁ Rm₁)[kf.1]).2 = Rm₁) :
              kf = 3 := by
            simp only [hcu] at hf; fin_cases kf <;>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf <;>
              first | rfl | omega
          have h01_of (kf : Fin 4)
              (hf : ((chordChoiceUnit (100 * v) Rp₁ Rm₁)[kf.1]).2 < 100 * v + 100) :
              kf.1 = 0 ∨ kf.1 = 1 := by
            simp only [hcu] at hf; fin_cases kf <;>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf <;>
              first | exact .inl rfl | exact .inr rfl | omega
          refine ⟨fun S hS ↦ ⟨(hgad.1 S hS).1, fun hc1 ⟨⟨tp, htpS, htpM⟩, ⟨tn, htnS, htnM⟩⟩ ↦
            (hgad.1 S hS).2 hc1
              (by have := h3_of ⟨tn.1, tn.2⟩ (List.mem_singleton.mp htnM); rw [← this]; exact htnS)
              (by have := h2_of ⟨tp.1,
                tp.2⟩ (List.mem_singleton.mp htpM); rw [← this]; exact htpS)⟩, fun val ↦ ?_⟩
          have hsub1 (a : Fin 4) : ({g a} : Finset _) ⊆ Finset.univ.image g :=
            Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem g (Finset.mem_univ a))
          have hdom1 (a : Fin 4) (h0 : D.toSimpleGraph.Adj (g 0) (g a))
              (h1 : D.toSimpleGraph.Adj (g 1) (g a))
              (t : Fin (chordChoiceUnit (100 * v) Rp₁ Rm₁).length)
              (ht : ((chordChoiceUnit (100 * v) Rp₁ Rm₁)[t.1]).2 < 100 * v + 100) :
              let gt : Fin D.chords.length := ⟨off + t.1, by have := t.2; omega⟩
              gt ∈ ({g a} : Finset _) ∨ ∃ s ∈ ({g a} : Finset _), D.toSimpleGraph.Adj gt s := by
            intro gt; rcases h01_of ⟨t.1, t.2⟩ ht with he | he <;> dsimp at he
            · exact .inr ⟨g a, by simp, (show g 0 = gt from Fin.ext (by dsimp [gt, g]; omega)) ▸ h0⟩
            · exact .inr ⟨g a, by simp, (show g 1 = gt from Fin.ext (by dsimp [gt, g]; omega)) ▸ h1⟩
          cases val
          · exact ⟨{g 3}, hsub1 3, Finset.card_singleton _, hdom1 3 hgad.2.2.1 hgad.2.2.2,
              fun R hR ↦ by obtain rfl := List.mem_singleton.mp hR; exact
                ⟨⟨3, by rw [hclen]; omega⟩, by simp [g], rfl⟩⟩
          · exact ⟨{g 2}, hsub1 2, Finset.card_singleton _, hdom1 2 hgad.2.1.1 hgad.2.1.2,
              fun R hR ↦ by obtain rfl := List.mem_singleton.mp hR; exact
                ⟨⟨2, by rw [hclen]; omega⟩, by simp [g], rfl⟩⟩
        · obtain ⟨hg, hnd, hc12, hcm, hd⟩ := pathCoupled_varSpec v Rp₁ Rp₂ Rm₁
            (hbdP _ (by simp)) (hbdP _ (by simp)) (hbdN _ (by simp)) (by simpa using hndP)
            (fun h ↦ hdisjPN Rp₁ (by simp) (by simp [h]))
            (fun h ↦ hdisjPN Rp₂ (by simp) (by simp [h]))
          exact ⟨hg, hnd, hc12, hcm, show 3 ≤ 12 by omega, hd⟩
        · simp only [List.length_cons] at hcnt3; omega
      · rcases tailP with _ | _
        · obtain ⟨hg, hnd, hc12, hcm, hd⟩ := pathCoupled_varSpec v Rm₁ Rm₂ Rp₁
            (hbdN _ (by simp)) (hbdN _ (by simp)) (hbdP _ (by simp)) (by simpa using hndN)
            (fun h ↦ hdisjPN Rp₁ (by simp) (by simp [h]))
            (fun h ↦ hdisjPN Rp₁ (by simp) (by simp [h]))
          refine ⟨fun c hc ↦ let ⟨a, b, c', d⟩ := hg c hc; ⟨a, b, c', d.imp_right Or.symm⟩,
            hnd, hcm, hc12, show 3 ≤ 12 by omega, fun D off hoff hsl hiso ↦ ?_⟩
          obtain ⟨hlb, hch'⟩ := hd D off hoff hsl hiso
          exact ⟨fun S hS ↦ ⟨(hlb S hS).1, fun h3 hboth ↦ (hlb S hS).2 h3 hboth.symm⟩,
            fun val ↦ by cases val; exacts [hch' true, hch' false]⟩
        · simp only [List.length_cons] at hcnt3; omega
      · simp only [List.length_cons] at hcnt3; omega

private lemma list_range_split_at (n : ℕ) (v : Fin n) :
    List.range n = List.range v.1 ++ (v.1 :: ((List.range (n - v.1 - 1)).map (v.1 + 1 + ·))) := by
  apply List.ext_getElem; · simp; omega
  · intro i h1 _; rw [List.getElem_range]
    by_cases hiv : i < v.1
    · rw [List.getElem_append_left (by simp [hiv]), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hiv) with rfl | hgt
      · simp
      · have hiL : i < n := by simpa using h1
        obtain ⟨k, hk⟩ : ∃ k, i - v.1 = k + 1 := ⟨i - v.1 - 1, by omega⟩
        simp only [List.length_range, hk, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]; omega

private lemma flatMap_range_slice {α : Type*} (f : ℕ → List α) (n : ℕ) (v : Fin n) :
    let pre := ((List.range v.1).map fun i ↦ (f i).length).sum
    pre + (f v.1).length ≤ ((List.range n).flatMap f).length ∧ ∀ t : Fin (f v.1).length,
      ((List.range n).flatMap f)[pre + t.1]'(by
        rw [list_range_split_at n v, List.flatMap_append, List.flatMap_cons, List.length_append,
          List.length_append, List.length_flatMap]; omega) = (f v.1)[t.1] := by
  have hsp := list_range_split_at n v; intro pre
  have hpre : ((List.range v.1).flatMap f).length = pre := List.length_flatMap
  refine ⟨by rw [hsp, List.flatMap_append, List.flatMap_cons, List.length_append,
      List.length_append, hpre]; omega, fun t ↦ ?_⟩
  conv_lhs => arg 1; rw [hsp, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem_append_right (by rw [hpre]; omega)]
  simpa only [hpre, Nat.add_sub_cancel_left] using List.getElem_append_left t.2

private lemma flatMap_range_index {α : Type*} (f : ℕ → List α) (n : ℕ)
    (k : Fin ((List.range n).flatMap f).length) :
    ∃ (v : Fin n) (t : Fin (f v.1).length),
      k.1 = ((List.range v.1).map fun i ↦ (f i).length).sum + t.1 ∧
      ((List.range n).flatMap f)[k.1] = (f v.1)[t.1] := by
  induction n with
  | zero => simp at k; exact k.elim0
  | succ n ih =>
      have : ((List.range (n + 1)).flatMap f).length =
          ((List.range n).flatMap f).length + (f n).length := by
        rw [List.range_succ, List.flatMap_append, List.length_append]; simp
      by_cases hk : k.1 < ((List.range n).flatMap f).length
      · obtain ⟨v, t, hkeq, hval⟩ := ih ⟨k.1, hk⟩
        refine ⟨⟨v.1, by omega⟩, t, hkeq, ?_⟩
        conv_lhs => arg 1; rw [List.range_succ, List.flatMap_append]
        rwa [List.getElem_append_left hk]
      · let t : Fin (f n).length := ⟨k.1 - ((List.range n).flatMap f).length, by omega⟩
        refine ⟨⟨n, by omega⟩, t, by rw [← List.length_flatMap]; dsimp [t]; omega, ?_⟩
        conv_lhs => arg 1; rw [List.range_succ, List.flatMap_append]
        rw [List.getElem_append_right (by omega)]; simp [t]

private lemma denseOcc3_isValid (ψ : CNF ℕ) (n m stride : ℕ) (hm : m = ψ.length)
    (hstr : stride = 2 * (ψ.vars.length + 2))
    (hocc_bd : ∀ j r, j < m → ∀ {cl}, ψ[j]? = some cl → r < cl.length →
      (clauseChord n stride j).1 < occRight n stride j r ∧
      occRight n stride j r < (clauseChord n stride j).2 ∧
      100 * n + 20 < occRight n stride j r ∧ occRight n stride j r < 100 * n + 20 + m * stride)
    (hvG : ∀ v < n, (∀ c ∈ varChords v (varOccRights ψ n stride v true)
        (varOccRights ψ n stride v false), c.1 < c.2 ∧ 100 * v < c.1 ∧ c.1 < 100 * v + 100 ∧
        (c.2 < 100 * v + 100 ∨ c.2 ∈ varOccRights ψ n stride v true ∨
          c.2 ∈ varOccRights ψ n stride v false)) ∧
      ((varChords v (varOccRights ψ n stride v true)
        (varOccRights ψ n stride v false)).flatMap fun c ↦ [c.1, c.2]).Nodup) :
    (ChordDiagram.mk (((List.range n).flatMap fun v ↦
        varChords v (varOccRights ψ n stride v true) (varOccRights ψ n stride v false)) ++
      chordForcedUnit (100 * n) (100 * n + 20 + m * stride + 4) ++
      ((List.range m).map fun j ↦ clauseChord n stride j))).WellFormed := by
  let posR (v : ℕ) := varOccRights ψ n stride v true
  let negR (v : ℕ) := varOccRights ψ n stride v false
  let fV (v : ℕ) := varChords v (posR v) (negR v)
  let vList := (List.range n).flatMap fV; let rDom := 100 * n + 20 + m * stride + 4
  let cList := (List.range m).map fun j ↦ clauseChord n stride j
  have hR_info {v x : ℕ} (hR : x ∈ posR v ∨ x ∈ negR v) :
      ∃ j < m, (clauseChord n stride j).1 < x ∧ x < (clauseChord n stride j).2 ∧
        100 * n + 20 < x ∧ x < 100 * n + 20 + m * stride ∧
        (x - (100 * n + 20 + j * stride)) % 2 = 0 := by
    rcases hR with h | h <;> obtain ⟨cl, j, r, hj, hr, rfl⟩ := mem_varOccRights.mp h <;>
      have hjL : j < m := hm ▸ (List.getElem?_eq_some_iff.mp hj).1 <;>
      have hb := hocc_bd j r hjL hj (List.getElem?_eq_some_iff.mp hr).1 <;>
      exact ⟨j, hjL, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, by dsimp [occRight]; omega⟩
  have hndV : (vList.flatMap fun c ↦ [c.1, c.2]).Nodup := by
    have hfl : (vList.flatMap fun c ↦ [c.1, c.2]) =
        (List.range n).flatMap fun v ↦ (fV v).flatMap fun c ↦ [c.1, c.2] := by
      dsimp [vList]; induction (List.range n) with
      | nil => rfl
      | cons _ _ ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [hfl]
    refine List.nodup_flatMap.mpr ⟨fun v hv ↦ (hvG v (List.mem_range.mp hv)).2,
      List.nodup_range.imp_of_mem fun {v₁ v₂} hv1 hv2 hne ↦
        List.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
    obtain ⟨c₁, hc₁, hxc1⟩ := List.mem_flatMap.mp hx1
    obtain ⟨c₂, hc₂, hxc2⟩ := List.mem_flatMap.mp hx2
    have hg1 := (hvG v₁ (List.mem_range.mp hv1)).1 c₁ hc₁
    have hg2 := (hvG v₂ (List.mem_range.mp hv2)).1 c₂ hc₂
    have hb {w y} (h : y ∈ posR w ∨ y ∈ negR w) : 100 * n + 20 < y := by
      obtain ⟨_, _, _, _, hl, _, _⟩ := hR_info h; exact hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc1 hxc2
    have := List.mem_range.mp hv1; have := List.mem_range.mp hv2
    rcases hxc1 with rfl | rfl <;> rcases hxc2 with h | h
    · omega
    · rcases hg2.2.2.2 with _ | hR <;> [omega; (have := hb hR; omega)]
    · rcases hg1.2.2.2 with _ | hR <;> [omega; (have := hb hR; omega)]
    · rcases hg1.2.2.2 with _ | hR1 | hR1 <;> rcases hg2.2.2.2 with _ | hR2 | hR2
      · omega
      · have := hb (.inl hR2); omega
      · have := hb (.inr hR2); omega
      · have := hb (.inl hR1); omega
      · exact varOccRights_disjoint ψ n hstr (fun q ↦ hne (Prod.mk.inj q).1) hR1 (h ▸ hR2)
      · exact varOccRights_disjoint ψ n hstr (by simp) hR1 (h ▸ hR2)
      · have := hb (.inr hR1); omega
      · exact varOccRights_disjoint ψ n hstr (by simp) hR1 (h ▸ hR2)
      · exact varOccRights_disjoint ψ n hstr (fun q ↦ hne (Prod.mk.inj q).1) hR1 (h ▸ hR2)
  have hgp := chordForcedUnit_props (b := 100 * n) (R := rDom) (by dsimp [rDom]; omega)
  have hndC : (cList.flatMap fun c ↦ [c.1, c.2]).Nodup := by
    dsimp [cList]; rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun j _ ↦ by simp [clauseChord]; omega,
      List.nodup_range.imp fun {j₁ j₂} hne ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, clauseChord] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [have := Nat.mul_le_mul_right stride hlt; have := Nat.mul_le_mul_right stride hgt] <;>
      rw [Nat.add_one_mul] at this <;> omega
  have hVvals (x : ℕ) (hx : x ∈ vList.flatMap fun c ↦ [c.1, c.2]) :
      x < 100 * n ∨ (∃ v < n, x ∈ posR v ∨ x ∈ negR v) := by
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
    dsimp [vList] at hc; obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
    have hvl := List.mem_range.mp hv; have hg := (hvG v hvl).1 c hcv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
    rcases hxc with rfl | rfl
    · exact .inl (by omega)
    · exact hg.2.2.2.elim (fun _ ↦ .inl (by omega)) (fun h ↦ .inr ⟨v, hvl, h⟩)
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · simp only [List.mem_append] at hc; rcases hc with (hcV | hcG) | hcC
    · obtain ⟨v, hv, hcv⟩ :=
      List.mem_flatMap.mp hcV; exact ((hvG v (List.mem_range.mp hv)).1 c hcv).1
    · exact (hgp.1 c hcG).1
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcC; dsimp [clauseChord]; omega
  · have hg_eq : chordForcedUnit (100 * n) rDom =
        [(100 * n + 1, 100 * n + 7), (100 * n + 2, 100 * n + 6), (100 * n + 4, rDom)] := rfl
    change ((vList ++ chordForcedUnit (100 * n) rDom ++ cList).flatMap fun c ↦ [c.1, c.2]).Nodup
    rw [List.flatMap_append, List.flatMap_append]
    refine (hndV.append hgp.2 fun x hxV hxG ↦ ?_).append hndC fun x hxVG hxC ↦ ?_
    · rw [hg_eq] at hxG
      simp only [List.flatMap_cons, List.flatMap_nil, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hxG
      rcases hVvals x hxV with _ | ⟨_, _, hR⟩
      · dsimp [rDom] at hxG; omega
      · obtain ⟨_, _, _, _, _, hh, _⟩ := hR_info hR; dsimp [rDom] at hxG; omega
    · obtain ⟨c, hcC, hxc⟩ := List.mem_flatMap.mp hxC
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcC
      simp only [List.mem_cons, List.not_mem_nil, or_false, clauseChord] at hxc
      have hjm := Nat.mul_le_mul_right stride (List.mem_range.mp hj); rw [Nat.add_one_mul] at hjm
      rcases List.mem_append.mp hxVG with hxV | hxG
      · rcases hVvals x hxV with _ | ⟨_, _, hR⟩
        · omega
        · obtain ⟨j', _, h1, h2, _, _, hev⟩ := hR_info hR; dsimp [clauseChord] at h1 h2
          rcases lt_trichotomy j' j with hlt | rfl | hgt
          · have := Nat.mul_le_mul_right stride hlt; rw [Nat.add_one_mul] at this; omega
          · omega
          · have := Nat.mul_le_mul_right stride hgt; rw [Nat.add_one_mul] at this; omega
      · rw [hg_eq] at hxG
        simp only [List.flatMap_cons, List.flatMap_nil, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hxG; dsimp [rDom] at hxG; omega

private lemma sum_map_le_sum_map {f g : ℕ → ℕ} :
    ∀ L : List ℕ, (∀ v ∈ L, f v ≤ g v) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | a :: tl, h => by
      simpa using Nat.add_le_add (h a List.mem_cons_self)
        (sum_map_le_sum_map tl fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma sum_range_add_le (f : ℕ → ℕ) {a b : ℕ} (h : a < b) :
    ((List.range a).map f).sum + f a ≤ ((List.range b).map f).sum := by
  induction b, h using Nat.le_induction with
  | base => simp [List.range_succ]
  | succ k _ ih => rw [List.range_succ, List.map_append, List.sum_append]; omega

private lemma sum_fin_eq_map_range (f : ℕ → ℕ) :
    ∀ k : ℕ, ∑ v : Fin k, f v.1 = ((List.range k).map f).sum
  | 0 => by simp
  | k + 1 => by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_eq_map_range f k, List.range_succ, List.map_append, List.sum_append]; simp

private lemma denseOcc3_sat_iff {ψ : CNF ℕ} {D : ChordDiagram} {n m stride : ℕ}
    {fV : ℕ → List (ℕ × ℕ)} {bV : ℕ → ℕ} {offV : Fin n → ℕ} {offG : ℕ}
    {cVert : Fin m → Fin D.chords.length}
    (hdense : ψ.vars.toFinset = Finset.range n) (hm : m = ψ.length)
    (hV_lt : ∀ (v : Fin n) (t : Fin (fV v.1).length), offV v + t.1 < offG)
    (hoffG : offG + 3 ≤ D.chords.length)
    (hoff_lt : ∀ {v₁ v₂ : Fin n}, v₁ < v₂ → offV v₁ + (fV v₁.1).length ≤ offV v₂)
    (hc_ge : ∀ j : Fin m, offG + 3 ≤ (cVert j).1)
    (hstr : stride = 2 * (ψ.vars.length + 2))
    (hV_ep : ∀ (v : Fin n) (t : Fin (fV v.1).length),
      ((fV v.1)[t.1]).2 < 100 * v.1 + 100 ∨
        ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 true ∨
        ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 false)
    (hV_dom : ∀ v : Fin n,
      let blk := Finset.univ.image fun t : Fin (fV v.1).length ↦
        (⟨offV v + t.1, by have := hV_lt v t; omega⟩ : Fin D.chords.length)
      (∀ S : Finset (Fin D.chords.length), D.toSimpleGraph.IsDominatingSet (S : Set _) →
        bV v.1 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = bV v.1 →
          ¬ ((∃ t : Fin (fV v.1).length, ⟨offV v + t.1, by have := hV_lt v t; omega⟩ ∈ S ∧
                ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 true) ∧
             (∃ t : Fin (fV v.1).length, ⟨offV v + t.1, by have := hV_lt v t; omega⟩ ∈ S ∧
                ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 false)))) ∧
      (∀ val : Bool, ∃ W : Finset (Fin D.chords.length), W ⊆ blk ∧ W.card = bV v.1 ∧
        (∀ t : Fin (fV v.1).length, ((fV v.1)[t.1]).2 < 100 * v.1 + 100 →
          (⟨offV v + t.1, by have := hV_lt v t; omega⟩ : Fin D.chords.length) ∈ W ∨
            ∃ s ∈ W, D.toSimpleGraph.Adj ⟨offV v + t.1, by have := hV_lt v t; omega⟩ s) ∧
        (∀ R ∈ varOccRights ψ n stride v.1 val, ∃ t : Fin (fV v.1).length,
          ⟨offV v + t.1, by have := hV_lt v t; omega⟩ ∈ W ∧ ((fV v.1)[t.1]).2 = R)))
    (hG_lb : ∀ S : Finset (Fin D.chords.length), D.toSimpleGraph.IsDominatingSet (S : Set _) →
      1 ≤ (S ∩ Finset.univ.image fun t : Fin 3 ↦ (⟨offG + t.1, by omega⟩ : Fin _)).card)
    (hG_adj : D.toSimpleGraph.Adj ⟨offG, by omega⟩ ⟨offG + 2, by omega⟩ ∧
      D.toSimpleGraph.Adj ⟨offG + 1, by omega⟩ ⟨offG + 2, by omega⟩)
    (hd0_cross : ∀ (v : Fin n) (t : Fin (fV v.1).length),
      ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 true ∨
        ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 false →
      D.toSimpleGraph.Adj ⟨offV v + t.1, by have := hV_lt v t; omega⟩ ⟨offG + 2, by omega⟩)
    (hclass : ∀ k : Fin D.chords.length,
      (∃ (v : Fin n) (t : Fin (fV v.1).length), k.1 = offV v + t.1) ∨
      (∃ t : Fin 3, k.1 = offG + t.1) ∨ (∃ j : Fin m, k = cVert j))
    (hadj_cl : ∀ (j : Fin m) (k : Fin D.chords.length), D.toSimpleGraph.Adj (cVert j) k ↔
      ∃ (v : Fin n) (t : Fin (fV v.1).length) (cl : Clause ℕ) (r : ℕ),
        k.1 = offV v + t.1 ∧ ψ[j.1]? = some cl ∧
        ((fV v.1)[t.1]).2 = occRight n stride j.1 r ∧ r < cl.length) :
    (∃ S : Finset (Fin D.chords.length), D.toSimpleGraph.IsDominatingSet (S : Set _) ∧
      S.card ≤ 1 + ((List.range n).map bV).sum) ↔ ψ.Satisfiable := by
  classical
  let blkV (v : Fin n) : Finset (Fin D.chords.length) :=
    Finset.univ.image fun t : Fin (fV v.1).length ↦ ⟨offV v + t.1, by have := hV_lt v t; omega⟩
  let blkG : Finset (Fin D.chords.length) :=
    Finset.univ.image fun t : Fin 3 ↦ ⟨offG + t.1, by omega⟩
  have hdisjVV {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) : Disjoint (blkV v₁) (blkV v₂) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hx2
      have hv := congrArg Fin.val heq; dsimp at hv
      have := t₁.2; have := t₂.2
      rcases lt_or_gt_of_ne hne with h | h <;> [have := hoff_lt h; have := hoff_lt h] <;> omega
  have hblkV_lt (v : Fin n) {x} (hx : x ∈ blkV v) : x.1 < offG := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hV_lt v t
  have hdisjVG (v : Fin n) : Disjoint (blkV v) blkG :=
    Finset.disjoint_left.mpr fun x hxV hxG ↦ by
      have := hblkV_lt v hxV; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxG; dsimp at *; omega
  have hsum_bV : ∑ v : Fin n, bV v.1 = ((List.range n).map bV).sum := sum_fin_eq_map_range bV n
  constructor
  · rintro ⟨S, hSdom, hScard⟩
    let allV := (Finset.univ : Finset (Fin n)).biUnion fun v ↦ S ∩ blkV v
    let allG := S ∩ blkG
    have hdVG : Disjoint allV allG := Finset.disjoint_left.mpr fun x hxV hxG ↦ by
      obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp hxV
      exact Finset.disjoint_left.mp (hdisjVG v)
        (Finset.mem_inter.mp hxv).2 (Finset.mem_inter.mp hxG).2
    have hsubS : allV ∪ allG ⊆ S := Finset.union_subset
      (fun x hx ↦ by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp h).1)
      Finset.inter_subset_left
    have hcardAllV : allV.card = ∑ v : Fin n, (S ∩ blkV v).card :=
      Finset.card_biUnion fun a _ b _ h ↦
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisjVV h)
    have hlbG : 1 ≤ allG.card := hG_lb S hSdom
    have hlbV (v : Fin n) : bV v.1 ≤ (S ∩ blkV v).card := ((hV_dom v).1 S hSdom).1
    have hsumLb : ∑ v : Fin n, bV v.1 ≤ ∑ v : Fin n, (S ∩ blkV v).card :=
      Finset.sum_le_sum fun v _ ↦ hlbV v
    have htot : allV.card + allG.card ≤ 1 + ∑ v : Fin n, bV v.1 := by
      rw [← Finset.card_union_of_disjoint hdVG,
        hsum_bV]; exact (Finset.card_le_card hsubS).trans hScard
    have hSeq : S = allV ∪ allG := (Finset.eq_of_subset_of_card_le hsubS
      (by rw [Finset.card_union_of_disjoint hdVG]; rw [← hsum_bV] at hScard; omega)).symm
    have heqV (v : Fin n) : (S ∩ blkV v).card = bV v.1 := by
      by_contra hne
      have := Finset.sum_lt_sum (fun u _ ↦ hlbV u) ⟨v, Finset.mem_univ v, by have := hlbV v; omega⟩
      omega
    let σ (w : ℕ) : Bool := if hw : w < n then decide (∃ t : Fin (fV w).length,
      (⟨offV ⟨w, hw⟩ + t.1, by have := hV_lt ⟨w, hw⟩ t; omega⟩ : Fin _) ∈ S ∧
        ((fV w)[t.1]).2 ∈ varOccRights ψ n stride w true) else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ ψ).mpr fun cl hcl ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl; let jF : Fin m := ⟨j, hm ▸ hj⟩
    rcases SimpleGraph.isDominatingSet_iff.mp hSdom (cVert jF) with hmem | ⟨k, hkS, hadj⟩
    · exfalso; have hcj := hc_ge jF; have hmS := Finset.mem_coe.mp hmem
      rw [hSeq, Finset.mem_union] at hmS; rcases hmS with hV | hG
      · obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp hV
        have := hblkV_lt v (Finset.mem_inter.mp hxv).2; omega
      · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hG).2
        have := congrArg Fin.val heq; dsimp at this; omega
    · obtain ⟨v, t, cl', r, hkeq, hj', hrEq, _⟩ := (hadj_cl jF k).mp hadj
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hj')
      have hkM : (⟨offV v + t.1, by have := hV_lt v t; omega⟩ : Fin _) ∈ S :=
        (show k = ⟨offV v + t.1, by have := hV_lt v t; omega⟩ from Fin.ext hkeq) ▸
          Finset.mem_coe.mp hkS
      have hlit_of {b : Bool} (hRb : ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 b) :
          (v.1, b) ∈ ψ[j] := by
        obtain ⟨cl₂, j₂, r₂, hj₂, hr₂, hrEq2⟩ := mem_varOccRights.mp hRb
        have := clause_length_le_vars ψ (List.getElem_mem hj)
        have := clause_length_le_vars ψ (List.mem_of_getElem? hj₂)
        have := (List.getElem?_eq_some_iff.mp hr₂).1
        obtain ⟨hje, rfl⟩ := occRight_inj (by omega) (by omega) (hrEq.symm.trans hrEq2)
        dsimp [jF] at hje; subst hje
        obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hj₂)
        exact List.mem_of_getElem? hr₂
      rw [Clause.eval_eq_true_iff]; rcases hV_ep v t with hlt | hRp | hRn
      · have := Nat.mul_le_mul_left 100 v.2; dsimp [occRight, jF] at hrEq; omega
      · exact ⟨(v.1, true), hlit_of hRp, by
          have hv := v.2; simp only [σ, hv, ↓reduceDIte]; exact decide_eq_true ⟨t, hkM, hRp⟩⟩
      · exact ⟨(v.1, false), hlit_of hRn, by
          have hv := v.2; simp only [σ, hv, ↓reduceDIte]; exact decide_eq_false fun hexP ↦
            ((hV_dom v).1 S hSdom).2 (heqV v) ⟨hexP, ⟨t, hkM, hRn⟩⟩⟩
  · rintro ⟨σ, hσ⟩
    choose W hWsub hWcard hWloc hWcov using fun v : Fin n ↦ (hV_dom v).2 (σ v.1)
    let d0 : Fin D.chords.length := ⟨offG + 2, by omega⟩
    let S : Finset (Fin D.chords.length) := insert d0 (Finset.univ.biUnion W)
    have hdS : d0 ∈ (S : Set _) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    have hmemS (v : Fin n) {x} (hx : x ∈ W v) : x ∈ (S : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
        hx⟩))
    refine ⟨S, SimpleGraph.isDominatingSet_iff.mpr fun k ↦ ?_,
      (Finset.card_insert_le _ _).trans <| by
      rw [Finset.card_biUnion fun a _ b _ h ↦ Disjoint.mono (hWsub a) (hWsub b) (hdisjVV h),
        Finset.sum_congr rfl fun v _ ↦ hWcard v, hsum_bV, Nat.add_comm]⟩
    rcases hclass k with ⟨v, t, hkeq⟩ | ⟨t, hkeq⟩ | ⟨j, rfl⟩
    · rw [show k = ⟨offV v + t.1, by have := hV_lt v t; omega⟩ from Fin.ext hkeq]
      rcases hV_ep v t with hlt | hRp | hRn
      · exact (hWloc v t hlt).imp (hmemS v) fun ⟨s, hsW, hadj⟩ ↦ ⟨s, hmemS v hsW, hadj⟩
      · exact .inr ⟨d0, hdS, hd0_cross v t (.inl hRp)⟩
      · exact .inr ⟨d0, hdS, hd0_cross v t (.inr hRn)⟩
    · rw [show k = ⟨offG + t.1, by omega⟩ from Fin.ext hkeq]; fin_cases t
      exacts [.inr ⟨d0, hdS, hG_adj.1⟩, .inr ⟨d0, hdS, hG_adj.2⟩, .inl hdS]
    · have hj : j.1 < ψ.length := hm ▸ j.2
      obtain ⟨⟨w, pol⟩, hlit, hsat⟩ := (Clause.eval_eq_true_iff σ ψ[j.1]).mp
        ((CNF.eval_eq_true_iff σ ψ).mp hσ ψ[j.1] (List.getElem_mem hj))
      have hw_lt : w < n := Finset.mem_range.mp <| hdense ▸ List.mem_toFinset.mpr
        (CNF.mem_vars.mpr ⟨ψ[j.1], List.getElem_mem hj, pol, hlit⟩)
      obtain ⟨r, hr, hrlit⟩ := List.getElem_of_mem hlit
      have hR : occRight n stride j.1 r ∈ varOccRights ψ n stride w (σ w) := by
        have hp : σ w = pol := by simpa using hsat
        exact hp ▸ mem_varOccRights.mpr ⟨ψ[j.1], j.1, r, List.getElem?_eq_getElem hj,
          (List.getElem?_eq_getElem hr).trans (congrArg some hrlit), rfl⟩
      let wF : Fin n := ⟨w, hw_lt⟩; obtain ⟨t, htW, htR⟩ := hWcov wF _ hR
      exact .inr ⟨⟨offV wF + t.1, by have := hV_lt wF t; omega⟩, hmemS wF htW,
        (hadj_cl j _).mpr ⟨wF, t, ψ[j.1], r, rfl, List.getElem?_eq_getElem hj, htR, hr⟩⟩

/-- Exact correctness of `denseOcc3ToChordDS` on every dense occurrence-`≤ 3` formula `ψ`. -/
private lemma denseOcc3ToChordDS_mem_iff {ψ : CNF ℕ}
    (hdense : ψ.vars.toFinset = Finset.range ψ.numVars)
    (hocc : ∀ v, ψ.vars.count v ≤ 3) :
    denseOcc3ToChordDS ψ ∈ ChordDominatingSet ↔ ψ.Satisfiable := by
  classical
  by_cases hemp : ψ.isEmpty = true
  · rcases List.isEmpty_iff.mp hemp with rfl
    simp [denseOcc3ToChordDS, chordDSYes_mem, CNF.Satisfiable, CNF.eval_nil]
  · by_cases hany : ψ.any List.isEmpty = true
    · simp only [denseOcc3ToChordDS, hemp, hany, Bool.false_eq_true, ↓reduceIte,
        chordDSNo_not_mem, false_iff]
      rintro ⟨σ, hσ⟩; obtain ⟨cl, hcl, hcle⟩ := List.any_eq_true.mp hany
      rcases List.isEmpty_iff.mp hcle with rfl
      simpa [Clause.eval_nil] using (CNF.eval_eq_true_iff σ ψ).mp hσ [] hcl
    · set n := ψ.numVars; set m := ψ.length
      set stride := 2 * (ψ.vars.length + 2); set rDom := 100 * n + 20 + m * stride + 4
      let posR (v : ℕ) := varOccRights ψ n stride v true
      let negR (v : ℕ) := varOccRights ψ n stride v false
      let fV (v : ℕ) := varChords v (posR v) (negR v)
      let bV (v : ℕ) := varBudget (posR v) (negR v)
      let vList := (List.range n).flatMap fV; let gList := chordForcedUnit (100 * n) rDom
      let cList := (List.range m).map fun j ↦ clauseChord n stride j
      let D : ChordDiagram := ⟨vList ++ gList ++ cList⟩
      let budget := 1 + ((List.range n).map bV).sum
      have hred : denseOcc3ToChordDS ψ = ⟨D, budget⟩ := by
        simp only [denseOcc3ToChordDS, hemp, hany, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hred, mem_chordDominatingSet_iff]
      have : 1 ≤ m := by cases hψ : ψ <;> simp [m, hψ] at hemp ⊢
      have hocc_bd (j r : ℕ) (hj : j < m) {cl : Clause ℕ} (hj' : ψ[j]? = some cl)
          (hr : r < cl.length) :
          (clauseChord n stride j).1 < occRight n stride j r ∧
          occRight n stride j r < (clauseChord n stride j).2 ∧
          100 * n + 20 < occRight n stride j r ∧
          occRight n stride j r < 100 * n + 20 + m * stride := by
        have hclL := clause_length_le_vars ψ (List.mem_of_getElem? hj')
        have hmj : (j + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride hj
        rw [Nat.add_one_mul] at hmj
        dsimp [clauseChord, occRight]; omega
      have hR_bounds {v R : ℕ} (hR : R ∈ posR v ∨ R ∈ negR v) :
          100 * n + 20 < R ∧ R < 100 * n + 20 + m * stride := by
        rcases hR with h | h <;> obtain ⟨cl, j, r, hj, hr, rfl⟩ := mem_varOccRights.mp h <;>
          exact (hocc_bd j r (List.getElem?_eq_some_iff.mp hj).1 hj
            (List.getElem?_eq_some_iff.mp hr).1).2.2
      have hvSpec (v : ℕ) (hv : v < n) := by
        have hpos_cnt : 1 ≤ ψ.vars.count v :=
          List.count_pos_iff.mpr (List.mem_toFinset.mp (hdense ▸ Finset.mem_range.mpr hv))
        have hsum := varOccRights_length_add ψ n stride v
        have h3 := hocc v; have hvn : 100 * (v + 1) ≤ 100 * n := Nat.mul_le_mul_left 100 hv
        exact varChords_spec (v := v) (posR := posR v) (negR := negR v)
          (by dsimp [posR, negR]; omega) (by dsimp [posR, negR]; omega)
          (nodup_varOccRights ψ n rfl v true) (nodup_varOccRights ψ n rfl v false)
          (fun R h1 h2 ↦ varOccRights_disjoint ψ n rfl (by simp) h1 h2)
          (fun R hR ↦ by have := hR_bounds (.inl hR); omega)
          (fun R hR ↦ by have := hR_bounds (.inr hR); omega)
      have hvalid : D.WellFormed := denseOcc3_isValid ψ n m stride rfl rfl
        (fun j r hj _ hj' hr ↦ hocc_bd j r hj hj' hr)
        (fun v hv ↦ ⟨(hvSpec v hv).1, (hvSpec v hv).2.1⟩)
      have hgl : gList.length = 3 := rfl
      have hg_eq : gList = [(100 * n + 1, 100 * n + 7), (100 * n + 2, 100 * n + 6),
          (100 * n + 4, rDom)] := rfl
      have hbud_le : budget ≤ D.chords.length := by
        have hsum_le : ((List.range n).map bV).sum ≤ vList.length := by
          dsimp [vList]; rw [List.length_flatMap]
          exact sum_map_le_sum_map _ fun v hv ↦ (hvSpec v (List.mem_range.mp hv)).2.2.2.2.1
        simp only [D, List.length_append, hgl, budget]; omega
      simp only [hvalid, hbud_le, true_and]
      have hDlen : D.chords.length = vList.length + 3 + m := by
        change (vList ++ gList ++ cList).length = vList.length + 3 + m
        simp only [List.length_append, List.length_map, List.length_range, hgl, cList, m]
      let offV (v : Fin n) : ℕ := ((List.range v.1).map fun i ↦ (fV i).length).sum
      let offG : ℕ := vList.length
      let offC : ℕ := vList.length + 3
      have hV_lt (v : Fin n) (t : Fin (fV v.1).length) : offV v + t.1 < vList.length := by
        have h1 : offV v + (fV v.1).length ≤ vList.length := (flatMap_range_slice fV n v).1
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) h1
      have hV_slice (v : Fin n) : offV v + (fV v.1).length ≤ D.chords.length ∧
          ∀ t : Fin (fV v.1).length, D.chords[offV v + t.1]'(by
            have := hV_lt v t; omega) = (fV v.1)[t.1] := by
        have hsl := flatMap_range_slice fV n v
        have h1 : offV v + (fV v.1).length ≤ vList.length := hsl.1
        refine ⟨by omega, fun t ↦ ?_⟩
        have := hV_lt v t
        change ((vList ++ gList) ++ cList)[offV v + t.1]'_ = (fV v.1)[t.1]
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega)]
        exact hsl.2 t
      have hG_slice (t : Fin 3) : D.chords[offG + t.1]'(by omega) = gList[t.1] := by
        change ((vList ++ gList) ++ cList)[vList.length + t.1]'_ = gList[t.1]
        rw [List.getElem_append_left (by rw [List.length_append, hgl]; omega),
          List.getElem_append_right (by omega)]; congr 1; omega
      have hC_slice (j : Fin m) : D.chords[offC + j.1]'(by omega) = clauseChord n stride j.1 := by
        change ((vList ++ gList) ++ cList)[vList.length + 3 + j.1]'_ = clauseChord n stride j.1
        have hvl : (vList ++ gList).length = vList.length + 3 := by simp [hgl]
        rw [List.getElem_append_right (by omega)]; simp [hvl, cList]
      have hclassify (k : Fin D.chords.length) :
          (∃ (v : Fin n) (t : Fin (fV v.1).length),
            k.1 = offV v + t.1 ∧ D.chords[k.1] = (fV v.1)[t.1]) ∨
          (∃ t : Fin 3, k.1 = offG + t.1 ∧ D.chords[k.1] = gList[t.1]) ∨
          (∃ j : Fin m, k.1 = offC + j.1 ∧ D.chords[k.1] = clauseChord n stride j.1) := by
        by_cases h1 : k.1 < vList.length
        · obtain ⟨v, t, hkeq, _⟩ := flatMap_range_index fV n ⟨k.1, h1⟩
          have he : D.chords[k.1] = D.chords[offV v + t.1]'(by have := hV_lt v t; omega) := by
            congr 1
          exact .inl ⟨v, t, hkeq, he.trans ((hV_slice v).2 t)⟩
        · by_cases h2 : k.1 < vList.length + 3
          · let t : Fin 3 := ⟨k.1 - vList.length, by omega⟩
            have hkeq : k.1 = offG + t.1 := by dsimp [offG, t]; omega
            have he : D.chords[k.1] = D.chords[offG + t.1]'(by omega) := by congr 1
            exact .inr (.inl ⟨t, hkeq, he.trans (hG_slice t)⟩)
          · let j : Fin m := ⟨k.1 - (vList.length + 3), by omega⟩
            have hkeq : k.1 = offC + j.1 := by dsimp [offC, j]; omega
            have he : D.chords[k.1] = D.chords[offC + j.1]'(by omega) := by congr 1
            exact .inr (.inr ⟨j, hkeq, he.trans (hC_slice j)⟩)
      have hV_dom (v : Fin n) := (hvSpec v.1 v.2).2.2.2.2.2 D (offV v) (hV_slice v).1 (hV_slice v).2
        fun k hk ↦ by
          have hvn : 100 * (v.1 + 1) ≤ 100 * n := Nat.mul_le_mul_left 100 v.2
          rcases hclassify k with ⟨v', t', hkeq, hce⟩ | ⟨t', _, hce⟩ | ⟨j', _, hce⟩
          · have hvv : v' ≠ v := fun h ↦ by
              subst h; have ht : t'.1 < (fV v'.1).length :=
                t'.2; change ¬ _ at hk; dsimp [fV] at ht; omega
            have hg' := (hvSpec v'.1 v'.2).1 _ (List.getElem_mem t'.2); rw [hce]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvv) with hlt | hgt
            · have := Nat.mul_le_mul_left 100 hlt
              rcases hg'.2.2.2 with _ | hR | hR
              · left; omega
              · right; right; have := hR_bounds (.inl hR); omega
              · right; right; have := hR_bounds (.inr hR); omega
            · have := Nat.mul_le_mul_left 100 hgt; right; left; omega
          · rw [hce]; have := (chordForcedUnit_props (b := 100 * n) (R := rDom)
              (by dsimp [rDom]; omega)).1 gList[t'.1] (List.getElem_mem t'.2); right; left; omega
          · rw [hce]; dsimp [clauseChord]; right; left; omega
      have hG_dom := chordForcedUnit_domination (D := D) (b := 100 * n) (R := rDom) (off := offG)
        (by dsimp [rDom]; omega) (by omega) hG_slice fun k hk ↦ by
          rcases hclassify k with ⟨v', t', _, hce⟩ | ⟨t', hkeq, _⟩ | ⟨j', _, hce⟩
          · have := Nat.mul_le_mul_left 100 v'.2
            have hg' := (hvSpec v'.1 v'.2).1 _ (List.getElem_mem t'.2); rw [hce]
            rcases hg'.2.2.2 with _ | hR | hR
            · left; omega
            · right; right; have := hR_bounds (.inl hR); omega
            · right; right; have := hR_bounds (.inr hR); omega
          · omega
          · rw [hce]; dsimp [clauseChord]; right; left; omega
      let cVert (j : Fin m) : Fin D.chords.length := ⟨offC + j.1, by omega⟩
      have hadj_clause (j : Fin m) (k : Fin D.chords.length) :
          D.toSimpleGraph.Adj (cVert j) k ↔
            ∃ (v : Fin n) (t : Fin (fV v.1).length) (cl : Clause ℕ) (r : ℕ),
              k.1 = offV v + t.1 ∧ ψ[j.1]? = some cl ∧
              ((fV v.1)[t.1]).2 = occRight n stride j.1 r ∧ r < cl.length := by
        change chordsCross D.chords[(cVert j).1] D.chords[k.1] = true ↔ _
        rw [hC_slice j]; have hs4 : 4 ≤ stride := by dsimp [stride]; omega
        constructor
        · intro hx; rcases hclassify k with ⟨v, t, hkeq, hce⟩ | ⟨t, _, hce⟩ | ⟨j', _, hce⟩
          · rw [hce] at hx; have hg := (hvSpec v.1 v.2).1 _ (List.getElem_mem t.2)
            have hvn := Nat.mul_le_mul_left 100 v.2
            have hocc_eq {b : Bool} (hR : ((fV v.1)[t.1]).2 ∈ varOccRights ψ n stride v.1 b) :
                ∃ (cl : Clause ℕ) (r : ℕ), ψ[j.1]? = some cl ∧
                  ((fV v.1)[t.1]).2 = occRight n stride j.1 r ∧ r < cl.length := by
              obtain ⟨cl, j', r, hj', hr, hrEq⟩ := mem_varOccRights.mp hR
              have hb := hocc_bd j' r (List.getElem?_eq_some_iff.mp hj').1 hj'
                (List.getElem?_eq_some_iff.mp hr).1
              have hjj : j' = j.1 := by
                rw [chordsCross_eq_true_iff, hrEq] at hx; dsimp [clauseChord] at hx hb
                rcases lt_trichotomy j' j.1 with h | rfl | h
                · have := Nat.mul_le_mul_right stride h; rw [Nat.add_one_mul] at this; omega
                · rfl
                · have := Nat.mul_le_mul_right stride h; rw [Nat.add_one_mul] at this; omega
              subst hjj; exact ⟨cl, r, hj', hrEq, (List.getElem?_eq_some_iff.mp hr).1⟩
            rcases hg.2.2.2 with _ | hR | hR
            · rw [chordsCross_eq_true_iff] at hx; dsimp [clauseChord] at hx; omega
            · obtain ⟨cl, r, hj', e, l⟩ := hocc_eq hR; exact ⟨v, t, cl, r, hkeq, hj', e, l⟩
            · obtain ⟨cl, r, hj', e, l⟩ := hocc_eq hR; exact ⟨v, t, cl, r, hkeq, hj', e, l⟩
          · rw [hce, chordsCross_eq_true_iff] at hx
            have hjm := Nat.mul_le_mul_right stride j.2; rw [Nat.add_one_mul] at hjm
            simp only [hg_eq] at hx
            fin_cases t <;> simp only [clauseChord, rDom,
              List.getElem_cons_succ, List.getElem_cons_zero] at hx <;> omega
          · rw [hce, chordsCross_eq_true_iff] at hx; dsimp [clauseChord] at hx
            rcases lt_trichotomy j.1 j'.1 with h | heq | h
            · have := Nat.mul_le_mul_right stride h; rw [Nat.add_one_mul] at this; omega
            · rw [heq] at hx; omega
            · have := Nat.mul_le_mul_right stride h; rw [Nat.add_one_mul] at this; omega
        · rintro ⟨v, t, cl, r, hkeq, hj', hrEq, hrL⟩
          have hke : D.chords[k.1] = D.chords[offV v + t.1]'(by omega) := by congr 1
          rw [hke, (hV_slice v).2 t, chordsCross_eq_true_iff, hrEq]
          have := (hvSpec v.1 v.2).1 _ (List.getElem_mem t.2)
          have := Nat.mul_le_mul_left 100 v.2; have hb := hocc_bd j.1 r j.2 hj' hrL
          exact .inr ⟨by dsimp [clauseChord]; omega, hb.1, hb.2.1⟩
      exact denseOcc3_sat_iff hdense rfl hV_lt (by omega)
        (fun hlt ↦ sum_range_add_le (fun i ↦ (fV i).length) hlt) (fun _ ↦ le_add_right le_rfl) rfl
        (fun v t ↦ ((hvSpec v.1 v.2).1 _ (List.getElem_mem t.2)).2.2.2)
        (fun v ↦ ⟨(hV_dom v).1, fun val ↦ by
          obtain ⟨W, h1, h2, h3, h4⟩ := (hV_dom v).2 val
          exact ⟨W, h1, h2, h3, fun R hR ↦ h4 R (by cases val <;> exact hR)⟩⟩)
        (fun S hS ↦ (hG_dom.1 S hS).1) hG_dom.2
        (fun v t hR ↦ by
          have hlt := hV_lt v t
          change chordsCross (D.chords[offV v + t.1]'(by omega))
            (D.chords[offG + (2 : Fin 3).1]'(by omega)) = true
          rw [(hV_slice v).2 t, hG_slice 2]
          change chordsCross ((fV v.1)[t.1]) (100 * n + 4, rDom) = true
          rw [chordsCross_eq_true_iff]
          have := (hvSpec v.1 v.2).1 _ (List.getElem_mem t.2)
          have := Nat.mul_le_mul_left 100 v.2; have := hR_bounds hR
          dsimp [rDom]; left; omega)
        (fun k ↦ match hclassify k with
          | .inl ⟨v, t, h, _⟩ => .inl ⟨v, t, h⟩
          | .inr (.inl ⟨t, h, _⟩) => .inr (.inl ⟨t, h⟩)
          | .inr (.inr ⟨j, h, _⟩) => .inr (.inr ⟨j, Fin.ext h⟩))
        hadj_clause

/-- Exact correctness of `satToChordDominatingSet`:
`satToChordDominatingSet φ ∈ ChordDominatingSet ↔ φ ∈ SAT`. -/
theorem satToChordDominatingSet_mem_iff (φ : CNF ℕ) :
    satToChordDominatingSet φ ∈ ChordDominatingSet ↔ φ ∈ SAT :=
  (denseOcc3ToChordDS_mem_iff (vars_toThreeOccurrenceDense_eq_range_numVars φ)
    (count_vars_toThreeOccurrenceDense_le φ)).trans (satisfiable_toThreeOccurrenceDense φ)

/-! ### 6. Polynomial-time certificate and Keil's NP-completeness theorem -/

private lemma computableInPolyTime_occRight :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ occRight q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
  binary_add' (binary_add' (binary_add'
    (binary_mul' (const 100) (unary_to_binary.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
    (const 20))
    (unary_to_binary.comp (unary_mul' ((snd _ _).comp (fst _ _))
      ((snd _ _).comp ((fst _ _).comp (fst _ _))))))
    (unary_to_binary.comp (unary_mul' (const 2) (unary_add' (snd _ _) (const 1))))

private lemma computableInPolyTime_varOccRights :
    ComputableInPolyTime
      (fun q : (((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool ↦
        varOccRights q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encBool)
      (encList encNat) := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  let encQ := encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encBool
  let encCJ := encPair encCl encUnary
  let encLR := encPair encLit encUnary
  let encQC := encPair encQ encCJ
  let encX := encPair encQC encLR
  have hψ : ComputableInPolyTime (fun q : (((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool ↦ q.1.1.1.1.zipIdx)
      encQ (encList encCJ) :=
    (ComputableInPolyTime.zipIdx encCl).comp (by fun_prop)
  have hcl : ComputableInPolyTime
      (fun p : ((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ) ↦ p.2.1.zipIdx)
      encQC (encList encLR) :=
    (ComputableInPolyTime.zipIdx encLit).comp ((fst encCl encUnary).comp (snd encQ encCJ))
  have hflt : ComputableInPolyTime
      (fun p : ((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ) ↦
        p.2.1.zipIdx.filter fun lr ↦ decide (lr.1.1 = p.1.1.2) && (lr.1.2 == p.1.2))
      encQC (encList encLR) :=
    filterWithInput hcl <| by
      have hv1 : ComputableInPolyTime
          (fun x : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ)) × (Literal ℕ × ℕ) ↦
            x.2.1.1) encX encNat := by fun_prop
      have hv2 : ComputableInPolyTime
          (fun x : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ)) × (Literal ℕ × ℕ) ↦
            x.1.1.1.2) encX encNat := unary_to_binary.comp (by fun_prop)
      have hveq := decide_eq' hv1 hv2
      fun_prop
  have hoccX : ComputableInPolyTime
      (fun x : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ)) × (Literal ℕ × ℕ) ↦
        occRight x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.2.2 x.2.2)
      encX encNat :=
    computableInPolyTime_occRight.comp (show ComputableInPolyTime
      (fun x : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × Bool) × (Clause ℕ × ℕ)) × (Literal ℕ × ℕ) ↦
        (((x.1.1.1.1.1.2, x.1.1.1.1.2), x.1.2.2), x.2.2))
      encX (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) by fun_prop)
  exact flatMapWithInput hψ (mapWithInput hflt hoccX)

private lemma computableInPolyTime_forcedStep :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ℕ × ℕ) ↦ (100 * x.1.1 + 10 * x.2.2, x.2.1))
      (encPair (encPair encUnary (encList encNat)) (encPair encNat encUnary))
      (encPair encNat encNat) := by
  let encP := encPair encUnary (encList encNat); let encNU := encPair encNat encUnary
  have ha := unary_mul' (const 100) ((fst encUnary (encList encNat)).comp' (fst encP encNU))
  have hb := unary_mul' (const 10) ((snd encNat encUnary).comp' (snd encP encNU))
  have h1 := unary_to_binary.comp' (unary_add' ha hb)
  exact h1.prod ((fst encNat encUnary).comp' (snd encP encNU))

private lemma computableInPolyTime_forcedElem :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × (ℕ × ℕ) ↦ forcedPair x.1.1 x.2)
      (encPair (encPair encUnary (encList encNat)) (encPair encNat encUnary))
      (encList (encPair encNat encNat)) := by
  have h := computableInPolyTime_chordForcedUnit.comp' computableInPolyTime_forcedStep; exact h

private lemma computableInPolyTime_zipSnd :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.zipIdx)
      (encPair encUnary (encList encNat)) (encList (encPair encNat encUnary)) :=
  (ComputableInPolyTime.zipIdx encNat).comp' (snd encUnary (encList encNat))

private lemma computableInPolyTime_forcedList :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.zipIdx.flatMap (forcedPair p.1))
      (encPair encUnary (encList encNat)) encChordList :=
  @flatMapWithInput (ℕ × ℕ) (ℕ × ℕ) (ℕ × List ℕ)
    (encPair encNat encUnary) (encPair encNat encNat) (encPair encUnary (encList encNat))
    (fun p rk ↦ forcedPair p.1 rk) (fun p ↦ p.2.zipIdx)
    computableInPolyTime_zipSnd computableInPolyTime_forcedElem

private lemma computableInPolyTime_varChords :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ varChords q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encNat)) (encList encNat)) encChordList := by
  let encLN := encList encNat; let encQ := encPair (encPair encUnary encLN) encLN
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.1) encQ encUnary :=
    (fst encUnary encLN).comp (fst _ encLN)
  have hp : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.2) encQ encLN :=
    (snd encUnary encLN).comp (fst _ encLN)
  have hng : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.2) encQ encLN := snd _ encLN
  have hb : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ 100 * q.1.1) encQ encNat :=
    binary_mul' (const 100) (unary_to_binary.comp hv)
  have hpL : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.2.length) encQ encUnary :=
    (length_list encNat).comp hp
  have hnL : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.2.length) encQ encUnary :=
    (length_list encNat).comp hng
  have hpPure := computableInPolyTime_forcedList.comp (hv.prod hp)
  have hnPure := computableInPolyTime_forcedList.comp (hv.prod hng)
  have hp0 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.2.getD 0 0) encQ encNat := by
    fun_prop
  have hp1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.2.getD 1 0) encQ encNat := by
    fun_prop
  have hn0 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.2.getD 0 0) encQ encNat := by
    fun_prop
  have hn1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ ↦ q.2.getD 1 0) encQ encNat := by
    fun_prop
  have h11 := computableInPolyTime_chordChoiceUnit.comp ((hb.prod hp0).prod hn0)
  have h21 := computableInPolyTime_chordPathCoupledUnit.comp (((hb.prod hp0).prod hp1).prod hn0)
  have h12 := computableInPolyTime_chordPathCoupledUnit.comp (((hb.prod hn0).prod hn1).prod hp0)
  have hlenEq (a b : ℕ) : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List ℕ ↦ q.1.2.length == a && q.2.length == b) encQ encBool := by
    have := unary_beq hpL (const a); have := unary_beq hnL (const b); fun_prop
  have heq : (fun q : (ℕ × List ℕ) × List ℕ ↦ varChords q.1.1 q.1.2 q.2) = fun q ↦
      if q.2.length == 0 then q.1.2.zipIdx.flatMap (forcedPair q.1.1)
      else if q.1.2.length == 0 then q.2.zipIdx.flatMap (forcedPair q.1.1)
      else if q.1.2.length == 1 && q.2.length == 1 then
        chordChoiceUnit (100 * q.1.1) (q.1.2.getD 0 0) (q.2.getD 0 0)
      else if q.1.2.length == 2 && q.2.length == 1 then
        chordPathCoupledUnit (100 * q.1.1) (q.1.2.getD 0 0) (q.1.2.getD 1 0) (q.2.getD 0 0)
      else if q.1.2.length == 1 && q.2.length == 2 then
        chordPathCoupledUnit (100 * q.1.1) (q.2.getD 0 0) (q.2.getD 1 0) (q.1.2.getD 0 0)
      else [] := by
    funext ⟨⟨v, p⟩, ng⟩
    rcases ng with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases p with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  rw [heq]
  exact ite' (unary_beq hnL (const 0)) hpPure <| ite' (unary_beq hpL (const 0)) hnPure <|
    ite' (hlenEq 1 1) h11 <| ite' (hlenEq 2 1) h21 <| ite' (hlenEq 1 2) h12 (const [])

private lemma computableInPolyTime_varBudget :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ varBudget p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encUnary := by
  let encP := encPair (encList encNat) (encList encNat)
  have hpL : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.1.length) encP encUnary :=
    (length_list encNat).comp (fst _ _)
  have hnL : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.2.length) encP encUnary :=
    (length_list encNat).comp (snd _ _)
  have h11 : ComputableInPolyTime
      (fun p : List ℕ × List ℕ ↦ p.1.length == 1 && p.2.length == 1) encP encBool := by
    have := unary_beq hpL (const 1); have := unary_beq hnL (const 1); fun_prop
  have h3c : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦
      (p.1.length == 2 && p.2.length == 1) || (p.1.length == 1 && p.2.length == 2))
      encP encBool := by
    have := unary_beq hpL (const 1); have := unary_beq hpL (const 2)
    have := unary_beq hnL (const 1); have := unary_beq hnL (const 2); fun_prop
  have heq : (fun p : List ℕ × List ℕ ↦ varBudget p.1 p.2) = fun p ↦
      if p.2.length == 0 then p.1.length
      else if p.1.length == 0 then p.2.length
      else if p.1.length == 1 && p.2.length == 1 then 1
      else if (p.1.length == 2 && p.2.length == 1) || (p.1.length == 1 && p.2.length == 2) then 3
      else 0 := by
    funext ⟨p, ng⟩
    rcases ng with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases p with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  rw [heq]
  exact ite' (unary_beq hnL (const 0)) hpL <| ite' (unary_beq hpL (const 0)) hnL <|
    ite' h11 (const 1) <| ite' h3c (const 3) (const 0)

private lemma computableInPolyTime_clauseChord :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ clauseChord q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hl : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ 100 * q.1.1 + 20 + q.2 * q.1.2)
      encQ encNat := binary_add'
    (binary_add' (binary_mul' (const 100) (unary_to_binary.comp ((fst _ _).comp (fst _ _))))
      (const 20))
    (unary_to_binary.comp (unary_mul' (snd _ _) ((snd _ _).comp (fst _ _))))
  have hr : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ 100 * q.1.1 + 20 + q.2 * q.1.2 + q.1.2 - 1) encQ encNat :=
    binary_sub' (binary_add' hl (unary_to_binary.comp ((snd _ _).comp (fst _ _)))) (const 1)
  exact hl.prod hr

private lemma computableInPolyTime_denseOcc3Main :
    ComputableInPolyTime denseOcc3Main encCNF encChordDominatingSet := by
  let encCU := encPair encCNF encUnary
  have hn : ComputableInPolyTime CNF.numVars encCNF encUnary := SAT.computableInPolyTime_numVars
  have hm : ComputableInPolyTime (fun ψ : CNF ℕ ↦ ψ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length id'
  have hstr : ComputableInPolyTime (fun ψ : CNF ℕ ↦ 2 * (ψ.vars.length + 2)) encCNF encUnary :=
    unary_mul' (const 2) (unary_add' (SAT.computableInPolyTime_vars_length id') (const 2))
  have hbN : ComputableInPolyTime (fun ψ : CNF ℕ ↦ 100 * ψ.numVars) encCNF encNat :=
    binary_mul' (const 100) (unary_to_binary.comp hn)
  have hrDom : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ 100 * ψ.numVars + 20 + ψ.length * (2 * (ψ.vars.length + 2)) + 4)
      encCNF encNat :=
    binary_add' (binary_add' (binary_add' hbN (const 20))
      (unary_to_binary.comp (unary_mul' hm hstr))) (const 4)
  have hbase : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (((p.1, p.1.numVars), 2 * (p.1.vars.length + 2)), p.2))
      encCU (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) :=
    (((fst encCNF encUnary).prod (hn.comp (fst encCNF encUnary))).prod
      (hstr.comp (fst encCNF encUnary))).prod (snd encCNF encUnary)
  have hpos := computableInPolyTime_varOccRights.comp' (hbase.prod (const true))
  have hneg := computableInPolyTime_varOccRights.comp' (hbase.prod (const false))
  let encC := encPair encNat encNat
  have hvInner0 :=
    computableInPolyTime_varChords.comp' (((snd encCNF encUnary).prod hpos).prod hneg)
  have hvInner : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ varChords p.2
        (varOccRights p.1 p.1.numVars (2 * (p.1.vars.length + 2)) p.2 true)
        (varOccRights p.1 p.1.numVars (2 * (p.1.vars.length + 2)) p.2 false))
      encCU (encList encC) := hvInner0
  have hcInner0 := computableInPolyTime_clauseChord.comp'
    (((hn.comp' (fst encCNF encUnary)).prod (hstr.comp' (fst encCNF encUnary))).prod
      (snd encCNF encUnary))
  have hcInner : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ clauseChord p.1.numVars (2 * (p.1.vars.length + 2)) p.2)
      encCU encC := hcInner0
  have hbInner0 := unary_to_binary.comp' (computableInPolyTime_varBudget.comp' (hpos.prod hneg))
  have hbInner : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ varBudget
        (varOccRights p.1 p.1.numVars (2 * (p.1.vars.length + 2)) p.2 true)
        (varOccRights p.1 p.1.numVars (2 * (p.1.vars.length + 2)) p.2 false))
      encCU encNat := hbInner0
  have hgList0 := computableInPolyTime_chordForcedUnit.comp' (hbN.prod hrDom)
  have hgList : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ chordForcedUnit (100 * ψ.numVars)
        (100 * ψ.numVars + 20 + ψ.length * (2 * (ψ.vars.length + 2)) + 4))
      encCNF (encList encC) := hgList0
  have hrn := range.comp' hn; have hrm := range.comp' hm
  have hvList := flatMapWithInput
    (f := fun ψ v ↦ varChords v (varOccRights ψ ψ.numVars (2 * (ψ.vars.length + 2)) v true)
      (varOccRights ψ ψ.numVars (2 * (ψ.vars.length + 2)) v false)) hrn hvInner
  have hcList := mapWithInput
    (f := fun ψ j ↦ clauseChord ψ.numVars (2 * (ψ.vars.length + 2)) j) hrm hcInner
  have hbList := mapWithInput
    (f := fun ψ v ↦ varBudget (varOccRights ψ ψ.numVars (2 * (ψ.vars.length + 2)) v true)
      (varOccRights ψ ψ.numVars (2 * (ψ.vars.length + 2)) v false)) hrn hbInner
  have hall0 := listAppend' (listAppend' hvList hgList) hcList
  have hres := encChordDominatingSet_mk_polyTime (encChordDiagram_mk_polyTime hall0)
    (binary_add' (const 1) (binary_sum.comp' hbList))
  exact hres

private lemma computableInPolyTime_denseOcc3ToChordDS :
    ComputableInPolyTime denseOcc3ToChordDS encCNF encChordDominatingSet := by
  have hemp : ComputableInPolyTime (fun ψ : CNF ℕ ↦ ψ.isEmpty) encCNF encBool := by fun_prop
  have hany : ComputableInPolyTime (fun ψ : CNF ℕ ↦ ψ.any List.isEmpty) encCNF encBool :=
    anyWithInput id' (show ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.isEmpty)
      (encPair encCNF (encList (encPair encNat encBool))) encBool by fun_prop)
  exact ite' hemp (const chordDSYes)
    (ite' hany (const chordDSNo) computableInPolyTime_denseOcc3Main)

/-- `satToChordDominatingSet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_satToChordDominatingSet :
    ComputableInPolyTime satToChordDominatingSet encCNF encChordDominatingSet :=
  computableInPolyTime_denseOcc3ToChordDS.comp computableInPolyTime_toThreeOccurrenceDense

/-- `SAT` is polynomial-time many-one reducible to `ChordDominatingSet`. -/
theorem polyTimeReducible_sat_chordDominatingSet :
    PolyTimeReducible encCNF encChordDominatingSet SAT ChordDominatingSet :=
  ⟨satToChordDominatingSet, computableInPolyTime_satToChordDominatingSet,
    fun φ ↦ (satToChordDominatingSet_mem_iff φ).symm⟩

/-- `ChordDominatingSet` is `NP`-hard. -/
theorem chordDominatingSet_npHard : NPHard encChordDominatingSet ChordDominatingSet :=
  CookLevin.SAT_npHard.trans polyTimeReducible_sat_chordDominatingSet

/-- `ChordDominatingSet` is `NP`-complete. -/
theorem chordDominatingSet_npComplete : NPComplete encChordDominatingSet ChordDominatingSet :=
  ⟨chordDominatingSet_mem_NP, chordDominatingSet_npHard⟩

/-- Poly-time projection from `ChordDominatingSetInstance` to `CircleDominatingSetInstance`. -/
def chordToCircleDominatingSet (I : ChordDominatingSetInstance) : CircleDominatingSetInstance :=
  if h : I.diagram.isValidBool = true then
    ⟨⟨I.diagram.toGraph, I.bound⟩,
      ((ChordDiagram.isValidBool_eq_true_iff _).mp h).isCircleGraph_induced⟩
  else ⟨⟨⟨[0], []⟩, 0⟩, by
    rw [show (⟨[0], []⟩ : Graph).induced =
      ⊥ by ext; simp [Graph.induced_adj, Graph.toSimpleGraph_adj]]
    exact isCircleGraph_bot⟩

/-- Exact correctness of `chordToCircleDominatingSet`. -/
theorem chordToCircleDominatingSet_mem_iff (I : ChordDominatingSetInstance) :
    chordToCircleDominatingSet I ∈ CircleDominatingSet ↔ I ∈ ChordDominatingSet := by
  change (chordToCircleDominatingSet I).base ∈ DominatingSet ↔
    (I.diagram.WellFormed ∧ (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet)
  unfold chordToCircleDominatingSet
  by_cases h : I.diagram.isValidBool = true
  · simp [h, (ChordDiagram.isValidBool_eq_true_iff I.diagram).mp h]
  · have hnv : ¬ I.diagram.WellFormed := fun v ↦ h ((ChordDiagram.isValidBool_eq_true_iff _).mpr v)
    simp only [h, hnv, false_and, iff_false]
    intro hmem; obtain ⟨S, _, hdom, hcard⟩ := mem_DominatingSet_iff.mp hmem
    have h0 : S = ∅ := Finset.card_eq_zero.mp hcard
    rw [h0] at hdom; simpa [Graph.toSimpleGraph_adj] using hdom 0 (by simp)

/-- `chordToCircleDominatingSet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chordToCircleDominatingSet :
    ComputableInPolyTime chordToCircleDominatingSet encChordDominatingSet
      encCircleDominatingSet := by
  suffices hf : ComputableInPolyTime (fun I ↦ (chordToCircleDominatingSet I).base)
      encChordDominatingSet encDominatingSet by
    rcases hf with ⟨tm, time, poly, hout⟩; exact ⟨tm, time, poly, hout⟩
  have heq : (fun I ↦ (chordToCircleDominatingSet I).base) = fun I : ChordDominatingSetInstance ↦
      if I.diagram.isValidBool then ⟨I.diagram.toGraph, I.bound⟩ else ⟨⟨[0], []⟩, 0⟩ := by
    funext I; unfold chordToCircleDominatingSet
    by_cases h : I.diagram.isValidBool = true <;> simp [h]
  rw [heq]; exact ite' (by fun_prop) (encDominatingSet_mk_polyTime (by fun_prop) (by fun_prop))
    (const (⟨⟨[0], []⟩, 0⟩ : DominatingSetInstance))

/-- `ChordDominatingSet` reduces in polynomial time to `CircleDominatingSet`. -/
theorem polyTimeReducible_chord_circleDominatingSet :
    PolyTimeReducible encChordDominatingSet encCircleDominatingSet
      ChordDominatingSet CircleDominatingSet :=
  ⟨chordToCircleDominatingSet, computableInPolyTime_chordToCircleDominatingSet,
    fun I ↦ (chordToCircleDominatingSet_mem_iff I).symm⟩

/-- `CircleDominatingSet` is `NP`-hard (Keil 1993). -/
theorem circleDominatingSet_npHard : NPHard encCircleDominatingSet CircleDominatingSet :=
  chordDominatingSet_npHard.trans polyTimeReducible_chord_circleDominatingSet

/-- **Keil's Theorem (1993)**: Dominating Set restricted to circle graphs is `NP`-complete. -/
theorem circleDominatingSet_npComplete : NPComplete encCircleDominatingSet CircleDominatingSet :=
  ⟨circleDominatingSet_mem_NP, circleDominatingSet_npHard⟩

end PaperLib.Computability
