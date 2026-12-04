module

public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Chord Diagrams, Circle Graphs, and Local Domination Subdiagrams

Finite chord diagrams on a linearized circle, their crossing graphs and polynomial-time recognition,
the general circle-graph predicate `IsCircleGraph` on `SimpleGraph V` (alternating real chord
placements), the `NP` decision problems `ChordDominatingSet` and `CircleDominatingSet`, and isolated
local domination subdiagrams (`chordForcedUnit`, `chordChoiceUnit`, `chordPathCoupledUnit`) for
circle-graph domination reductions, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.chordsCross`, `PaperLib.Computability.ChordDiagram`,
  `PaperLib.Computability.ChordDiagram.WellFormed`,
  `PaperLib.Computability.ChordDiagram.isValidBool`,
  `PaperLib.Computability.ChordDiagram.toSimpleGraph`,
  `PaperLib.Computability.ChordDiagram.toGraph`: finite chord diagrams and their crossing graphs.
* `PaperLib.Computability.IsCircleGraph`: circle graphs on arbitrary vertex types.
* `PaperLib.Computability.ChordDominatingSetInstance`,
  `PaperLib.Computability.encChordDominatingSet`, `PaperLib.Computability.ChordDominatingSet`:
  Dominating Set on explicit valid chord diagrams.
* `PaperLib.Computability.CircleDominatingSetInstance`,
  `PaperLib.Computability.encCircleDominatingSet`, `PaperLib.Computability.CircleDominatingSet`:
  Dominating Set restricted to circle graphs.
* `PaperLib.Computability.chordForcedUnit`, `PaperLib.Computability.chordChoiceUnit`,
  `PaperLib.Computability.chordPathCoupledUnit`: isolated `3`-, `4`-, and `12`-chord domination
  subdiagrams with `1`, `2`, and `3` exiting chords respectively.

## Main results

* `PaperLib.Computability.ChordDiagram.computableInPolyTime_isValidBool`,
  `PaperLib.Computability.ChordDiagram.computableInPolyTime_toGraph`: polynomial-time validity
  checking and crossing-graph construction for chord diagrams.
* `PaperLib.Computability.ChordDiagram.WellFormed.isCircleGraph_toSimpleGraph`,
  `PaperLib.Computability.ChordDiagram.WellFormed.isCircleGraph_induced`: every valid chord diagram
  realizes a circle graph.
* `PaperLib.Computability.chordDominatingSet_mem_NP`,
  `PaperLib.Computability.circleDominatingSet_mem_NP`: membership in `NP`.
* `PaperLib.Computability.chordsCross_eq_false_of_isolated`,
  `PaperLib.Computability.chordForcedUnit_domination`,
  `PaperLib.Computability.chordChoiceUnit_domination`,
  `PaperLib.Computability.chordPathCoupledUnit_domination`: chord isolation and tight local
  dominating-set bounds for embedded subdiagrams.

## References

* F. Gavril, *Algorithms for a maximum clique and a maximum independent set of a circle graph*,
  Networks 3 (1973), no. 3, 261–273, doi:10.1002/net.3230030305.
* J. M. Keil, *The complexity of domination problems in circle graphs*, Discrete Appl. Math. 42
  (1993), no. 1, 51–63, doi:10.1016/0166-218X(93)90178-Q.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Chord diagrams and circle graphs -/

/-- Named abbreviation for lists of binary-encoded chords `(l, r) ∈ ℕ × ℕ`. -/
abbrev encChordList : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

/-- Boolean crossing test for two chords `a = (l₁, r₁)` and `b = (l₂, r₂)` on a linearized circle:
`l₁ < l₂ < r₁ < r₂` or `l₂ < l₁ < r₂ < r₁`. -/
def chordsCross (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2))

/-- Logical characterization of `chordsCross`. -/
theorem chordsCross_eq_true_iff {a b : ℕ × ℕ} :
    chordsCross a b = true ↔
      (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2) :=
  decide_eq_true_iff

/-- Symmetry of `chordsCross`. -/
theorem chordsCross_comm (a b : ℕ × ℕ) : chordsCross a b = chordsCross b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [chordsCross_eq_true_iff]
  exact Or.comm

/-- Irreflexivity of `chordsCross`. -/
@[simp]
theorem chordsCross_self (a : ℕ × ℕ) : chordsCross a a = false := by
  rw [Bool.eq_false_iff, ne_eq, chordsCross_eq_true_iff]
  omega

/-- `chordsCross` is computable in polynomial time on binary chord pairs. -/
@[fun_prop]
theorem computableInPolyTime_chordsCross :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ chordsCross p.1 p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  have heq : (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ chordsCross p.1 p.2) =
      fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
        ((decide (p.1.1 < p.2.1) && decide (p.2.1 < p.1.2)) && decide (p.1.2 < p.2.2)) ||
        ((decide (p.2.1 < p.1.1) && decide (p.1.1 < p.2.2)) && decide (p.2.2 < p.1.2)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [chordsCross_eq_true_iff, and_assoc]
  rw [heq]
  fun_prop

/-- A finite chord diagram given by a list of endpoint pairs `(l_i, r_i) ∈ ℕ × ℕ`. -/
@[ext]
structure ChordDiagram where
  /-- Ordered list of chords `(l, r)` along a linearized circle. -/
  chords : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ChordDiagram`. -/
enc_structure encChordDiagram : ChordDiagram where
  chords : encChordList

attribute [fun_prop] encChordDiagram_chords_polyTime encChordDiagram_mk_polyTime

/-- All `2 * |D|` chord endpoints of `D` in flat order `[l_0, r_0, l_1, r_1, …]`. -/
@[expose] def ChordDiagram.endpoints (D : ChordDiagram) : List ℕ :=
  D.chords.flatMap fun c ↦ [c.1, c.2]

/-- A `ChordDiagram` is *valid* if every chord satisfies `l < r` and all `2 * |D|` endpoints are
pairwise distinct. -/
@[expose] def ChordDiagram.WellFormed (D : ChordDiagram) : Prop :=
  (∀ c ∈ D.chords, c.1 < c.2) ∧ D.endpoints.Nodup

/-- Computable Boolean validity check for `ChordDiagram`. -/
def ChordDiagram.isValidBool (D : ChordDiagram) : Bool :=
  (D.chords.all fun c ↦ decide (c.1 < c.2)) &&
    (D.endpoints.zipIdx.all fun p ↦
      D.endpoints.zipIdx.all fun q ↦ decide (p.2 = q.2) || !decide (p.1 = q.1))

/-- Exact equivalence between `ChordDiagram.isValidBool` and `ChordDiagram.WellFormed`. -/
theorem ChordDiagram.isValidBool_eq_true_iff (D : ChordDiagram) :
    D.isValidBool = true ↔ D.WellFormed := by
  simp only [ChordDiagram.isValidBool, ChordDiagram.WellFormed, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.mem_zipIdx_iff_getElem?,
    Prod.forall]
  refine and_congr_right fun _ ↦ ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    have := h D.endpoints[i] i (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)
      D.endpoints[j] j (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩)
    exact Fin.ext (this.resolve_right (by simpa using heq))
  · intro hinj a i hi b j hj
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    by_cases h : D.endpoints[i] = D.endpoints[j]
    · exact .inl (congrArg Fin.val (@hinj ⟨i, hi'⟩ ⟨j, hj'⟩ h))
    · exact .inr (by simpa using h)

/-- `ChordDiagram.isValidBool` is computable in polynomial time. -/
@[fun_prop]
theorem ChordDiagram.computableInPolyTime_isValidBool :
    ComputableInPolyTime ChordDiagram.isValidBool encChordDiagram encBool := by
  unfold ChordDiagram.isValidBool ChordDiagram.endpoints
  have hc : ComputableInPolyTime ChordDiagram.chords encChordDiagram encChordList :=
    encChordDiagram_chords_polyTime id'
  have h1 : ComputableInPolyTime
      (fun D : ChordDiagram ↦ D.chords.all fun c ↦ decide (c.1 < c.2))
      encChordDiagram encBool :=
    allWithInput hc (show ComputableInPolyTime
      (fun p : ChordDiagram × (ℕ × ℕ) ↦ decide (p.2.1 < p.2.2))
      (encPair encChordDiagram (encPair encNat encNat)) encBool by fun_prop)
  have hends : ComputableInPolyTime
      (fun D : ChordDiagram ↦ D.chords.flatMap fun c ↦ [c.1, c.2])
      encChordDiagram (encList encNat) :=
    flatMapWithInput hc (by fun_prop)
  let encEU := encPair encNat encUnary
  have hz : ComputableInPolyTime
      (fun D : ChordDiagram ↦ (D.chords.flatMap fun c ↦ [c.1, c.2]).zipIdx)
      encChordDiagram (encList encEU) :=
    (ComputableInPolyTime.zipIdx encNat).comp hends
  have hz1 : ComputableInPolyTime
      (fun p : ChordDiagram × (ℕ × ℕ) ↦ (p.1.chords.flatMap fun c ↦ [c.1, c.2]).zipIdx)
      (encPair encChordDiagram encEU) (encList encEU) :=
    hz.comp (fst _ _)
  have h2 : ComputableInPolyTime
      (fun D : ChordDiagram ↦
        (D.chords.flatMap fun c ↦ [c.1, c.2]).zipIdx.all fun p ↦
          (D.chords.flatMap fun c ↦ [c.1, c.2]).zipIdx.all fun q ↦
            decide (p.2 = q.2) || !decide (p.1 = q.1))
      encChordDiagram encBool :=
    allWithInput hz <| allWithInput hz1 <| by
      let encX := encPair (encPair encChordDiagram encEU) encEU
      have heq1 : ComputableInPolyTime
          (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (x.1.2.2 = x.2.2))
          encX encBool :=
        decide_eq'
          (show ComputableInPolyTime (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ x.1.2.2)
            encX encUnary by fun_prop)
          (show ComputableInPolyTime (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ x.2.2)
            encX encUnary by fun_prop)
      have heq2 : ComputableInPolyTime
          (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (x.1.2.1 = x.2.1))
          encX encBool :=
        decide_eq'
          (show ComputableInPolyTime (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ x.1.2.1)
            encX encNat by fun_prop)
          (show ComputableInPolyTime (fun x : (ChordDiagram × (ℕ × ℕ)) × (ℕ × ℕ) ↦ x.2.1)
            encX encNat by fun_prop)
      fun_prop
  fun_prop

/-- Criterion for `ChordDiagram.WellFormed` from pairwise distinct endpoint maps on
`Fin D.chords.length`. -/
theorem ChordDiagram.isValid_of_inj {D : ChordDiagram}
    (hlt : ∀ i : Fin D.chords.length, (D.chords[i.1]).1 < (D.chords[i.1]).2)
    (hll : ∀ i j : Fin D.chords.length, (D.chords[i.1]).1 = (D.chords[j.1]).1 → i = j)
    (hrr : ∀ i j : Fin D.chords.length, (D.chords[i.1]).2 = (D.chords[j.1]).2 → i = j)
    (hlr : ∀ i j : Fin D.chords.length, (D.chords[i.1]).1 ≠ (D.chords[j.1]).2) :
    D.WellFormed := by
  have hget : ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < (L.flatMap fun c ↦ [c.1, c.2]).length),
      ∃ hq : k / 2 < L.length,
        (L.flatMap fun c ↦ [c.1, c.2])[k] =
          if k % 2 = 0 then (L[k / 2]'hq).1 else (L[k / 2]'hq).2 := by
    intro L; induction L with
    | nil => intro k hk; simp at hk
    | cons c tl ih =>
        intro k hk
        rcases k with _ | _ | k
        · exact ⟨by simp, rfl⟩
        · exact ⟨by simp, rfl⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.length_cons] at hk
          obtain ⟨hq, heq⟩ := ih k (by omega)
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          have hmod : (k + 2) % 2 = k % 2 := by omega
          refine ⟨by simp [hdiv, hq], ?_⟩
          simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            List.getElem_cons_succ, hmod, heq, hdiv]
  refine ⟨fun c hc ↦ ?_, List.nodup_iff_injective_getElem.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc; exact hlt ⟨i, hi⟩
  · dsimp [ChordDiagram.endpoints] at ha hb
    have heq' : (D.chords.flatMap fun c ↦ [c.1, c.2])[a] =
        (D.chords.flatMap fun c ↦ [c.1, c.2])[b] := heq
    obtain ⟨hqa, hea⟩ := hget D.chords a ha
    obtain ⟨hqb, heb⟩ := hget D.chords b hb
    rw [hea, heb] at heq'
    apply Fin.ext
    by_cases hma : a % 2 = 0 <;> by_cases hmb : b % 2 = 0 <;>
      simp only [hma, hmb, ↓reduceIte] at heq'
    · have hq := congrArg Fin.val (hll ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq')
      change a / 2 = b / 2 at hq; change a = b; omega
    · exact (hlr ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq').elim
    · exact (hlr ⟨b / 2, hqb⟩ ⟨a / 2, hqa⟩ heq'.symm).elim
    · have hq := congrArg Fin.val (hrr ⟨a / 2, hqa⟩ ⟨b / 2, hqb⟩ heq')
      change a / 2 = b / 2 at hq; change a = b; omega

/-- Crossing simple graph of a `ChordDiagram` on `Fin D.chords.length`. -/
@[expose] def ChordDiagram.toSimpleGraph (D : ChordDiagram)
  : SimpleGraph (Fin D.chords.length) where
  Adj i j := chordsCross D.chords[i.1] D.chords[j.1] = true
  symm := ⟨fun _ _ h ↦ by rwa [chordsCross_comm]⟩
  loopless := ⟨fun i h ↦ by simp at h⟩

/-- Computable decidability of adjacency in `D.toSimpleGraph`. -/
instance ChordDiagram.instDecidableRelAdj (D : ChordDiagram) :
    DecidableRel D.toSimpleGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (chordsCross D.chords[i.1] D.chords[j.1] = true))

/-- Explicit `Cslib.Complexity.Graph` representation of a `ChordDiagram` on vertices
`0, …, |D| - 1`. -/
@[expose] def ChordDiagram.toGraph (D : ChordDiagram) : Graph where
  vertices := List.range D.chords.length
  edges := (List.range D.chords.length).flatMap fun i ↦
    ((List.range D.chords.length).filter fun j ↦
      chordsCross (D.chords.getD i (0, 0)) (D.chords.getD j (0, 0))).map fun j ↦ (i, j)

/-- `ChordDiagram.toGraph` is computable in polynomial time. -/
@[fun_prop]
theorem ChordDiagram.computableInPolyTime_toGraph :
    ComputableInPolyTime ChordDiagram.toGraph encChordDiagram encGraph := by
  have hc : ComputableInPolyTime ChordDiagram.chords encChordDiagram encChordList :=
    encChordDiagram_chords_polyTime id'
  have hn : ComputableInPolyTime (fun D : ChordDiagram ↦ D.chords.length)
      encChordDiagram encUnary := (length_list _).comp hc
  have hr : ComputableInPolyTime (fun D : ChordDiagram ↦ List.range D.chords.length)
      encChordDiagram (encList encUnary) := range.comp hn
  have hV : ComputableInPolyTime (fun D : ChordDiagram ↦ List.range D.chords.length)
      encChordDiagram (encList encNat) := by
    have hm : ComputableInPolyTime
        (fun D : ChordDiagram ↦ (List.range D.chords.length).map fun i ↦ i)
        encChordDiagram (encList encNat) :=
      mapWithInput hr (show ComputableInPolyTime (fun p : ChordDiagram × ℕ ↦ p.2)
        (encPair encChordDiagram encUnary) encNat from unary_to_binary.comp (snd _ _))
    simpa using hm
  have hE : ComputableInPolyTime (fun D : ChordDiagram ↦ (ChordDiagram.toGraph D).edges)
      encChordDiagram (encList (encPair encNat encNat)) := by
    dsimp [ChordDiagram.toGraph]
    let encDU := encPair encChordDiagram encUnary
    let encDUU := encPair encDU encUnary
    have hr1 : ComputableInPolyTime (fun p : ChordDiagram × ℕ ↦ List.range p.1.chords.length)
        encDU (encList encUnary) := hr.comp (fst _ _)
    refine flatMapWithInput hr ?_
    refine mapWithInput (filterWithInput hr1 ?_) ?_
    · have hc1 : ComputableInPolyTime
          (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.1.1.chords) encDUU encChordList :=
        hc.comp ((fst _ _).comp (fst _ _))
      have hg1 : ComputableInPolyTime
          (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.1.1.chords.getD x.1.2 (0, 0))
          encDUU (encPair encNat encNat) := by
        have hi : ComputableInPolyTime (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.1.2)
            encDUU encUnary := (snd _ _).comp (fst _ _)
        fun_prop
      have hg2 : ComputableInPolyTime
          (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.1.1.chords.getD x.2 (0, 0))
          encDUU (encPair encNat encNat) := by
        have hj : ComputableInPolyTime (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.2)
            encDUU encUnary := snd _ _
        fun_prop
      exact computableInPolyTime_chordsCross.comp (hg1.prod hg2)
    · exact (show ComputableInPolyTime (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.1.2) encDUU encNat from
          unary_to_binary.comp (by fun_prop)).prod
        (show ComputableInPolyTime (fun x : (ChordDiagram × ℕ) × ℕ ↦ x.2) encDUU encNat from
          unary_to_binary.comp (snd _ _))
  exact encGraph_mk_polyTime hV hE

/-- Adjacency characterization of `(D.toGraph).toSimpleGraph` on `i, j < D.chords.length`. -/
theorem ChordDiagram.toGraph_adj_iff (D : ChordDiagram) {i j : ℕ}
    (hi : i < D.chords.length) (hj : j < D.chords.length) :
    D.toGraph.toSimpleGraph.Adj i j ↔ chordsCross D.chords[i] D.chords[j] = true := by
  have hmem {a b : ℕ} : (a, b) ∈ D.toGraph.edges ↔
      a < D.chords.length ∧ b < D.chords.length ∧
        chordsCross (D.chords.getD a (0, 0)) (D.chords.getD b (0, 0)) = true := by
    simp only [ChordDiagram.toGraph, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨_, ha, _, ⟨hb, hx⟩, rfl, rfl⟩ ↦ ⟨ha, hb, hx⟩,
      fun ⟨ha, hb, hx⟩ ↦ ⟨a, ha, b, ⟨hb, hx⟩, rfl, rfl⟩⟩
  have hgi : D.chords.getD i (0, 0) = D.chords[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hgj : D.chords.getD j (0, 0) = D.chords[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [Graph.toSimpleGraph_adj, hmem, hmem, hgi, hgj, chordsCross_comm D.chords[j]]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ h'.2.2) (fun h' ↦ h'.2.2),
    fun hx ↦ ⟨fun heq ↦ by subst heq; simp at hx, .inl ⟨hi, hj, hx⟩⟩⟩

/-- Canonical graph isomorphism `D.toGraph.induced ≃g D.toSimpleGraph`. -/
@[expose] def ChordDiagram.inducedIso (D : ChordDiagram) :
    D.toGraph.induced ≃g D.toSimpleGraph where
  toEquiv :=
    { toFun := fun v ↦ ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun i ↦ ⟨i.1, List.mem_range.mpr i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    have hu := List.mem_range.mp u.2
    have hv := List.mem_range.mp v.2
    change chordsCross (D.chords[u.1]'hu) (D.chords[v.1]'hv) = true ↔
      D.toGraph.toSimpleGraph.Adj u.1 v.1
    exact (D.toGraph_adj_iff hu hv).symm

/-- A simple graph `G` is a *circle graph* if its vertices admit real chord endpoints `l, r : V → ℝ`
with `l u < r u`, pairwise distinct endpoints (`Function.Injective (Sum.elim l r)`), and adjacency
characterized by strict endpoint alternation `(l u < l v ∧ l v < r u ∧ r u < r v)` or symmetric. -/
def IsCircleGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, (∀ u : V, l u < r u) ∧ Function.Injective (Sum.elim l r) ∧
    ∀ u v : V, u ≠ v →
      (G.Adj u v ↔ (l u < l v ∧ l v < r u ∧ r u < r v) ∨ (l v < l u ∧ l u < r v ∧ r v < r u))

/-- Logical characterization of `IsCircleGraph`. -/
theorem isCircleGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCircleGraph G ↔
      ∃ l r : V → ℝ, (∀ u : V, l u < r u) ∧ Function.Injective (Sum.elim l r) ∧
        ∀ u v : V, u ≠ v →
          (G.Adj u v ↔
            (l u < l v ∧ l v < r u ∧ r u < r v) ∨ (l v < l u ∧ l u < r v ∧ r v < r u)) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsCircleGraph`. -/
theorem isCircleGraph_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (hG : IsCircleGraph G) : IsCircleGraph H := by
  obtain ⟨l, r, hlt, hinj, hadj⟩ := hG
  refine ⟨l ∘ e, r ∘ e, fun u ↦ hlt (e u), ?_, fun u v huv ↦ ?_⟩
  · rintro (u | u) (v | v) h
    · have heq : Sum.elim l r (.inl (e u)) = Sum.elim l r (.inl (e v)) := h
      exact congrArg Sum.inl (e.injective (Sum.inl.inj (hinj heq)))
    · have heq : Sum.elim l r (.inl (e u)) = Sum.elim l r (.inr (e v)) := h
      exact nomatch hinj heq
    · have heq : Sum.elim l r (.inr (e u)) = Sum.elim l r (.inl (e v)) := h
      exact nomatch hinj heq
    · have heq : Sum.elim l r (.inr (e u)) = Sum.elim l r (.inr (e v)) := h
      exact congrArg Sum.inr (e.injective (Sum.inr.inj (hinj heq)))
  · rw [← e.map_adj_iff, hadj (e u) (e v) (e.injective.ne huv)]; rfl

/-- Every valid `ChordDiagram` represents a circle graph. -/
theorem ChordDiagram.WellFormed.isCircleGraph_toSimpleGraph {D : ChordDiagram} (hD : D.WellFormed) :
    IsCircleGraph D.toSimpleGraph := by
  obtain ⟨hlt, hnd⟩ := hD
  have hlenE : D.endpoints.length = 2 * D.chords.length := by
    have : ∀ L : List (ℕ × ℕ), (L.flatMap fun c ↦ [c.1, c.2]).length = 2 * L.length := by
      intro L; induction L with
      | nil => rfl
      | cons _ tl ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
          omega
    exact this D.chords
  have hget2 (i : Fin D.chords.length) :
      D.endpoints[2 * i.1]'(by omega) = (D.chords[i.1]).1 ∧
      D.endpoints[2 * i.1 + 1]'(by omega) = (D.chords[i.1]).2 := by
    rcases i with ⟨idx, hidx⟩
    have haux : ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length)
        (h0 : 2 * k < (L.flatMap fun c ↦ [c.1, c.2]).length)
        (h1 : 2 * k + 1 < (L.flatMap fun c ↦ [c.1, c.2]).length),
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k]'h0 = (L[k]'hk).1 ∧
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k + 1]'h1 = (L[k]'hk).2 := by
      intro L; induction L with
      | nil => intro k hk; simp at hk
      | cons c tl ih =>
          intro k hk h0 h1
          rcases k with _ | k'
          · exact ⟨rfl, rfl⟩
          · have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
            have he0 : 2 * (k' + 1) = (2 * k') + 2 := by omega
            have he1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.length_cons] at h0 h1
            have := ih k' hk' (by omega) (by omega)
            refine ⟨?_, ?_⟩
            · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, he0,
                List.getElem_cons_succ] using this.1
            · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, he1,
                List.getElem_cons_succ] using this.2
    exact haux D.chords idx hidx
      (by change 2 * idx < D.endpoints.length; omega)
      (by change 2 * idx + 1 < D.endpoints.length; omega)
  have hinjE := List.nodup_iff_injective_getElem.mp hnd
  refine ⟨fun i ↦ ((D.chords[i.1]).1 : ℝ), fun i ↦ ((D.chords[i.1]).2 : ℝ),
    fun i ↦ Nat.cast_lt.mpr (hlt _ (List.getElem_mem i.2)), ?_, fun i j _ ↦ ?_⟩
  · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_inj] at h
    · rw [← (hget2 i).1, ← (hget2 j).1] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ h); dsimp at this
      exact congrArg Sum.inl (Fin.ext (by omega))
    · rw [← (hget2 i).1, ← (hget2 j).2] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ h)
      dsimp at this; omega
    · rw [← (hget2 i).2, ← (hget2 j).1] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ h)
      dsimp at this; omega
    · rw [← (hget2 i).2, ← (hget2 j).2] at h
      have := congrArg Fin.val (@hinjE ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ h)
      dsimp at this
      exact congrArg Sum.inr (Fin.ext (by omega))
  · change chordsCross D.chords[i.1] D.chords[j.1] = true ↔ _
    rw [chordsCross_eq_true_iff]
    simp only [Nat.cast_lt]

/-- Every valid `ChordDiagram` yields an induced `Cslib.Complexity.Graph` that is a circle graph. -/
theorem ChordDiagram.WellFormed.isCircleGraph_induced {D : ChordDiagram} (hD : D.WellFormed) :
    IsCircleGraph D.toGraph.induced :=
  isCircleGraph_of_iso D.inducedIso hD.isCircleGraph_toSimpleGraph

/-- Every edgeless finite graph is a circle graph. -/
theorem isCircleGraph_bot {V : Type*} [Finite V] : IsCircleGraph (⊥ : SimpleGraph V) := by
  let e := Finite.equivFin V
  refine ⟨fun v ↦ (2 * (e v).1 : ℝ), fun v ↦ (2 * (e v).1 + 1 : ℝ),
    fun v ↦ by linarith, ?_, fun u v _ ↦ ?_⟩
  · rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have : (2 * (e u).1 : ℕ) = 2 * (e v).1 := by exact_mod_cast h
      exact congrArg Sum.inl (e.injective (Fin.ext (by omega)))
    · have : (2 * (e u).1 : ℕ) = 2 * (e v).1 + 1 := by exact_mod_cast h
      omega
    · have : (2 * (e u).1 + 1 : ℕ) = 2 * (e v).1 := by exact_mod_cast h
      omega
    · have : (2 * (e u).1 + 1 : ℕ) = 2 * (e v).1 + 1 := by exact_mod_cast h
      exact congrArg Sum.inr (e.injective (Fin.ext (by omega)))
  · simp only [SimpleGraph.bot_adj, false_iff, not_or, not_and]
    have h1 : ∀ a b : ℕ, ¬ ((2 * a : ℝ) < 2 * b ∧ (2 * b : ℝ) < 2 * a + 1) := by
      intro a b ⟨ha, hb⟩
      have ha' : 2 * a < 2 * b := by exact_mod_cast ha
      have hb' : 2 * b < 2 * a + 1 := by exact_mod_cast hb
      omega
    exact ⟨fun ha hb _ ↦ h1 (e u).1 (e v).1 ⟨ha, hb⟩,
      fun ha hb _ ↦ h1 (e v).1 (e u).1 ⟨ha, hb⟩⟩

/-! ### 2. Decision problems: `ChordDominatingSet` and `CircleDominatingSet` -/

/-- Instance `(diagram, bound)` of Dominating Set on explicit chord diagrams. -/
@[ext]
structure ChordDominatingSetInstance where
  /-- Input circle chord diagram. -/
  diagram : ChordDiagram
  /-- Dominating-set cardinality bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ChordDominatingSetInstance`. -/
enc_structure encChordDominatingSet : ChordDominatingSetInstance where
  diagram : encChordDiagram,
  bound : encNat

attribute [fun_prop] encChordDominatingSet_diagram_polyTime
  encChordDominatingSet_bound_polyTime encChordDominatingSet_mk_polyTime

/-- **Dominating Set on explicit chord diagrams**: valid diagrams `D` and budget `k` such that
`(D.toGraph, k) ∈ DominatingSet`. -/
@[expose] def ChordDominatingSet : Set ChordDominatingSetInstance :=
  { I | I.diagram.WellFormed ∧
    (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet }

/-- Characterization of `ChordDominatingSet` in terms of `Finset (Fin |D|)` dominating sets of
cardinality at most `I.bound`. -/
theorem mem_chordDominatingSet_iff {I : ChordDominatingSetInstance} :
    I ∈ ChordDominatingSet ↔
      I.diagram.WellFormed ∧ I.bound ≤ I.diagram.chords.length ∧
        ∃ S : Finset (Fin I.diagram.chords.length),
          I.diagram.toSimpleGraph.IsDominatingSet (S : Set (Fin I.diagram.chords.length)) ∧
          S.card ≤ I.bound := by
  classical
  set D := I.diagram
  set n := D.chords.length
  have hcard : D.toGraph.vertices.toFinset.card = n := by
    dsimp [ChordDiagram.toGraph]
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  change (D.WellFormed ∧ (⟨D.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet) ↔ _
  rw [mem_DominatingSet_iff_exists_card_le, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S, hsub, hdom, hle⟩
    let S' : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 ∈ S
    have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
    have himg : S'.image Fin.val = S := by
      ext v; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hv ↦ ?_⟩
      have hlt : v < n := List.mem_range.mp (hsub v hv)
      exact ⟨⟨v, hlt⟩, hv, rfl⟩
    refine ⟨S', SimpleGraph.isDominatingSet_iff.mpr fun i ↦ ?_,
      by rw [← Finset.card_image_of_injective S' hinj, himg]; exact hle⟩
    rcases hdom i.1 (List.mem_range.mpr i.2) with hiS | ⟨s, hsS, hadj⟩
    · exact .inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩))
    · have hslt : s < n := List.mem_range.mp (hsub s hsS)
      exact .inr ⟨⟨s, hslt⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩),
        (D.toGraph_adj_iff i.2 hslt).mp hadj⟩
  · rintro ⟨S', hdom, hle⟩
    let S : Finset ℕ := S'.image Fin.val
    refine ⟨S, fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact List.mem_range.mpr i.2,
      fun v hv ↦ ?_, Finset.card_image_le.trans hle⟩
    have hvlt : v < n := List.mem_range.mp hv
    rcases SimpleGraph.isDominatingSet_iff.mp hdom ⟨v, hvlt⟩ with hvS | ⟨s, hsS, hadj⟩
    · exact .inl (Finset.mem_image.mpr ⟨⟨v, hvlt⟩, Finset.mem_coe.mp hvS, rfl⟩)
    · exact .inr ⟨s.1, Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hsS, rfl⟩,
        (D.toGraph_adj_iff hvlt s.2).mpr hadj⟩

/-- `ChordDominatingSet` belongs to `NP`. -/
theorem chordDominatingSet_mem_NP : ChordDominatingSet ∈ NP encChordDominatingSet := by
  have hset : ChordDominatingSet = {I | ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ I.diagram.toGraph.vertices) ∧
      (I.diagram.isValidBool = true ∧ S.card = I.bound ∧
        ∀ v ∈ I.diagram.toGraph.vertices,
          v ∈ S ∨ ∃ s ∈ S, I.diagram.toGraph.toSimpleGraph.Adj v s)} := by
    ext I
    change (I.diagram.WellFormed ∧
        (⟨I.diagram.toGraph, I.bound⟩ : DominatingSetInstance) ∈ DominatingSet) ↔ _
    rw [← ChordDiagram.isValidBool_eq_true_iff, mem_DominatingSet_iff]
    exact ⟨fun ⟨hv, S, hSV, hdom, hc⟩ ↦ ⟨S, hSV, hv, hc, hdom⟩,
      fun ⟨S, hSV, hv, hc, hdom⟩ ↦ ⟨hv, S, hSV, hdom, hc⟩⟩
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun I : ChordDominatingSetInstance ↦ I.diagram.toGraph.vertices)
    (check := fun y ↦ (y.1.diagram.isValidBool && decide (y.2.length = y.1.bound)) &&
      DominatingSet.isDominating y.1.diagram.toGraph y.2)
    (by fun_prop) (by fun_prop) fun I l hl _ ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, DominatingSet.isDominating_eq_true_iff,
    List.mem_toFinset, List.toFinset_card_of_nodup hl, and_assoc]

/-- Instance carrier for Dominating Set restricted to circle graphs. -/
@[ext]
structure CircleDominatingSetInstance where
  /-- Underlying Dominating Set instance `(G, k)`. -/
  base : DominatingSetInstance
  /-- Proof that the induced simple graph of `G` is a circle graph. -/
  isCircle : IsCircleGraph base.graph.induced

/-- Binary encoding of `CircleDominatingSetInstance` inherited from `encDominatingSet`. -/
@[expose] def encCircleDominatingSet : CircleDominatingSetInstance ↪ List Bool where
  toFun I := encDominatingSet I.base
  inj' _ _ h := CircleDominatingSetInstance.ext (encDominatingSet.injective h)

/-- **Dominating Set restricted to circle graphs**. -/
@[expose] def CircleDominatingSet : Set CircleDominatingSetInstance :=
  { I | I.base ∈ DominatingSet }

/-- `CircleDominatingSet` belongs to `NP`. -/
theorem circleDominatingSet_mem_NP : CircleDominatingSet ∈ NP encCircleDominatingSet := by
  have hval :
      ComputableInPolyTime CircleDominatingSetInstance.base
        encCircleDominatingSet encDominatingSet :=
    of_eq fun _ ↦ rfl
  exact PolyTimeReducible.mem_NP
    ⟨CircleDominatingSetInstance.base, hval, fun _ ↦ Iff.rfl⟩ DominatingSet.mem_NP

/-- Canonical valid chord yes-instance (`D = ∅`, `k = 0`). -/
def chordDSYes : ChordDominatingSetInstance := ⟨⟨[]⟩, 0⟩

/-- Canonical valid chord no-instance (`D = [(0, 1)]`, `k = 0`). -/
def chordDSNo : ChordDominatingSetInstance := ⟨⟨[(0, 1)]⟩, 0⟩

/-- `chordDSYes` belongs to `ChordDominatingSet`. -/
theorem chordDSYes_mem : chordDSYes ∈ ChordDominatingSet :=
  mem_chordDominatingSet_iff.mpr ⟨⟨by simp [chordDSYes], by simp [chordDSYes,
    ChordDiagram.endpoints]⟩,
    le_rfl, ∅, SimpleGraph.isDominatingSet_iff.mpr fun i ↦ Fin.elim0 i, le_rfl⟩

/-- `chordDSNo` does not belong to `ChordDominatingSet`. -/
theorem chordDSNo_not_mem : chordDSNo ∉ ChordDominatingSet := by
  rw [mem_chordDominatingSet_iff]
  rintro ⟨_, _, S, hdom, hle⟩
  have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  subst hemp
  rcases SimpleGraph.isDominatingSet_iff.mp hdom ⟨0, by decide⟩ with h | ⟨_, h, _⟩ <;> simp at h


/-! ### 3. Isolated local domination subdiagrams -/

/-- The 3-chord forced-selection unit at base offset `b` with long chord reaching `R > b + 9`:
`[(b + 1, b + 7), (b + 2, b + 6), (b + 4, R)]` (index `2` is the long chord). -/
@[expose] def chordForcedUnit (b R : ℕ) : List (ℕ × ℕ) :=
  [(b + 1, b + 7), (b + 2, b + 6), (b + 4, R)]

/-- The 4-chord `(1, 1)` twin-choice unit at base offset `b` with positive long chord `Rp` and
negative long chord `Rm` (`Rp, Rm > b + 30`):
`[(b + 2, b + 22), (b + 4, b + 20), (b + 10, Rp), (b + 14, Rm)]`
(index `2` is `L⁺`, index `3` is `L⁻`). -/
@[expose] def chordChoiceUnit (b Rp Rm : ℕ) : List (ℕ × ℕ) :=
  [(b + 2, b + 22), (b + 4, b + 20), (b + 10, Rp), (b + 14, Rm)]

/-- The 12-chord `(2, 1)` variable gadget at base offset `b` with two majority long chords
`R₁, R₂` (indices `3` and `10`) and one minority long chord `Rm` (index `11`), all `> b + 80`:
`[u₂, u₁, y₁, L₁, z₁, z₂, z₃, z₄, v₂, v₁, L₂, M]`, minimum private domination budget `3`. -/
@[expose] def chordPathCoupledUnit (b R₁ R₂ Rm : ℕ) : List (ℕ × ℕ) :=
  [(b + 2, b + 26), (b + 4, b + 24), (b + 12, b + 30), (b + 16, R₁),
   (b + 28, b + 36), (b + 34, b + 42), (b + 40, b + 48), (b + 46, b + 58),
   (b + 50, b + 74), (b + 52, b + 72), (b + 56, R₂), (b + 66, Rm)]


/-- Endpoint bounds and duplicate-freeness of `chordForcedUnit`. -/
theorem chordForcedUnit_props {b R : ℕ} (hR : b + 10 ≤ R) :
    (∀ c ∈ chordForcedUnit b R, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 10 ∧
      (c.2 < b + 10 ∨ c.2 = R)) ∧
    ((chordForcedUnit b R).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordForcedUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  · simp only [chordForcedUnit, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp, List.nodup_nil⟩ <;> omega

/-- Endpoint bounds and duplicate-freeness of `chordChoiceUnit`. -/
theorem chordChoiceUnit_props {b Rp Rm : ℕ} (hp : b + 30 ≤ Rp) (hm : b + 30 ≤ Rm)
    (hne : Rp ≠ Rm) :
    (∀ c ∈ chordChoiceUnit b Rp Rm, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 30 ∧
      (c.2 < b + 30 ∨ c.2 = Rp ∨ c.2 = Rm)) ∧
    ((chordChoiceUnit b Rp Rm).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordChoiceUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · simp only [chordChoiceUnit, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, List.nodup_nil⟩ <;> omega

/-- Endpoint bounds and duplicate-freeness of `chordPathCoupledUnit`. -/
theorem chordPathCoupledUnit_props {b R₁ R₂ Rm : ℕ}
    (h1 : b + 80 ≤ R₁) (h2 : b + 80 ≤ R₂) (hm : b + 80 ≤ Rm)
    (h12 : R₁ ≠ R₂) (h1m : R₁ ≠ Rm) (h2m : R₂ ≠ Rm) :
    (∀ c ∈ chordPathCoupledUnit b R₁ R₂ Rm, c.1 < c.2 ∧ b < c.1 ∧ c.1 < b + 80 ∧
      (c.2 < b + 80 ∨ c.2 = R₁ ∨ c.2 = R₂ ∨ c.2 = Rm)) ∧
    ((chordPathCoupledUnit b R₁ R₂ Rm).flatMap fun c ↦ [c.1, c.2]).Nodup := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [chordPathCoupledUnit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · let tags : List (Bool × ℕ) :=
      [(false, 2), (false, 26), (false, 4), (false, 24), (false, 12), (false, 30),
       (false, 16), (true, 0), (false, 28), (false, 36), (false, 34), (false, 42),
       (false, 40), (false, 48), (false, 46), (false, 58), (false, 50), (false, 74),
       (false, 52), (false, 72), (false, 56), (true, 1), (false, 66), (true, 2)]
    let evalTag : Bool × ℕ → ℕ
      | (false, d) => b + d
      | (true, 0) => R₁
      | (true, 1) => R₂
      | (true, _) => Rm
    have heqL : ((chordPathCoupledUnit b R₁ R₂ Rm).flatMap fun c ↦ [c.1, c.2]) =
        tags.map evalTag := rfl
    have hndT : tags.Nodup := by decide
    have hbdT : ∀ p ∈ tags, (p.1 = false → p.2 < 80) ∧ (p.1 = true → p.2 < 3) := by decide
    rw [heqL, List.nodup_map_iff_inj_on hndT]
    rintro ⟨b₁, d₁⟩ hp₁ ⟨b₂, d₂⟩ hp₂ heq
    have h₁ := hbdT _ hp₁
    have h₂ := hbdT _ hp₂
    cases b₁ <;> cases b₂
    · have : d₁ = d₂ := by dsimp [evalTag] at heq; omega
      exact congrArg (false, ·) this
    · have hd₁ : d₁ < 80 := h₁.1 rfl
      rcases d₂ with _ | _ | d₂'
      · change b + d₁ = R₁ at heq; omega
      · change b + d₁ = R₂ at heq; omega
      · change b + d₁ = Rm at heq; omega
    · have hd₂ : d₂ < 80 := h₂.1 rfl
      rcases d₁ with _ | _ | d₁'
      · change R₁ = b + d₂ at heq; omega
      · change R₂ = b + d₂ at heq; omega
      · change Rm = b + d₂ at heq; omega
    · have hd₁ : d₁ < 3 := h₁.2 rfl
      have hd₂ : d₂ < 3 := h₂.2 rfl
      have heq_d : d₁ = d₂ := by
        rcases d₁ with _ | _ | _ | d₁'
        · rcases d₂ with _ | _ | _ | d₂'
          · rfl
          · exact (h12 heq).elim
          · exact (h1m heq).elim
          · omega
        · rcases d₂ with _ | _ | _ | d₂'
          · exact (h12 heq.symm).elim
          · rfl
          · exact (h2m heq).elim
          · omega
        · rcases d₂ with _ | _ | _ | d₂'
          · exact (h1m heq.symm).elim
          · exact (h2m heq.symm).elim
          · rfl
          · omega
        · omega
      exact congrArg (true, ·) heq_d

/-- Outside chord isolation: a local chord `p = (lp, rp)` lying strictly inside `(lo, hi)` crosses
no external chord `q = (lq, rq)` that is either disjoint from `[lo, hi]` or strictly encloses
`[lo, hi]` (`lq ≤ lo` and `hi ≤ rq`). -/
theorem chordsCross_eq_false_of_isolated {lo hi : ℕ} {p q : ℕ × ℕ}
    (hp : lo < p.1 ∧ p.1 < p.2 ∧ p.2 < hi)
    (hq : q.2 ≤ lo ∨ hi ≤ q.1 ∨ (q.1 ≤ lo ∧ hi ≤ q.2)) :
    chordsCross p q = false := by
  rw [Bool.eq_false_iff, ne_eq, chordsCross_eq_true_iff]
  omega

/-- Domination lemma for `chordPathCoupledUnit b R₁ R₂ Rm` embedded at offset `off` inside a chord
diagram `D`:
1. Any dominating set `S` satisfies `3 ≤ |S ∩ [off, off + 12)|`.
2. If `|S ∩ [off, off + 12)| = 3` and `off + 11 ∈ S` (`M ∈ S`), then `off + 3 ∉ S` and
   `off + 10 ∉ S` (`L₁, L₂ ∉ S`).
3. Both `{off + 3, off + 5, off + 10}` (`{L₁, z₂, L₂}`, size `3`) and
   `{off + 2, off + 6, off + 11}` (`{y₁, z₃, M}`, size `3`) dominate all `9` local chords
   `{0, 1, 2, 4, 5, 6, 7, 8, 9}`. -/
theorem chordPathCoupledUnit_domination {D : ChordDiagram} {b R₁ R₂ Rm off : ℕ}
    (h1 : b + 80 ≤ R₁) (h2 : b + 80 ≤ R₂) (hm : b + 80 ≤ Rm)
    (hoff : off + 12 ≤ D.chords.length)
    (hslice : ∀ t : Fin 12, D.chords[off + t.1]'(by omega) = (chordPathCoupledUnit b R₁ R₂ Rm)[t.1])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + 12) →
      (D.chords[k.1]).2 ≤ b ∨ b + 80 ≤ (D.chords[k.1]).1 ∨
        ((D.chords[k.1]).1 ≤ b ∧ b + 80 ≤ (D.chords[k.1]).2)) :
    let g : Fin 12 → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    let isLocal : Fin 12 → Prop := fun t ↦ t.1 ≠ 3 ∧ t.1 ≠ 10 ∧ t.1 ≠ 11
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      3 ≤ (S ∩ blk).card ∧
        ((S ∩ blk).card = 3 → g 11 ∈ S → g 3 ∉ S ∧ g 10 ∉ S)) ∧
    (∀ t : Fin 12, isLocal t →
      g t ∈ ({g 3, g 5, g 10} : Finset _) ∨
        ∃ s ∈ ({g 3, g 5, g 10} : Finset _), D.toSimpleGraph.Adj (g t) s) ∧
    (∀ t : Fin 12, isLocal t →
      g t ∈ ({g 2, g 6, g 11} : Finset _) ∨
        ∃ s ∈ ({g 2, g 6, g 11} : Finset _), D.toSimpleGraph.Adj (g t) s) := by
  intro g blk isLocal
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have hlocal_bd (t : Fin 12) (ht : isLocal t) :
      b < (D.chords[(g t).1]).1 ∧ (D.chords[(g t).1]).1 < (D.chords[(g t).1]).2 ∧
        (D.chords[(g t).1]).2 < b + 80 := by
    dsimp [g, isLocal] at ht ⊢
    rw [hslice t]
    fin_cases t <;> simp [chordPathCoupledUnit] at ht ⊢
  have hdom_in_blk {S : Finset (Fin D.chords.length)}
      (hS : D.toSimpleGraph.IsDominatingSet (S : Set _)) (t : Fin 12) (ht : isLocal t) :
      ∃ s : Fin 12, g s ∈ S ∧ (s = t ∨
        chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.1])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]) = true) := by
    rcases SimpleGraph.isDominatingSet_iff.mp hS (g t) with hmem | ⟨k, hkS, hadj⟩
    · exact ⟨t, Finset.mem_coe.mp hmem, .inl rfl⟩
    · by_cases hk : off ≤ k.1 ∧ k.1 < off + 12
      · let s : Fin 12 := ⟨k.1 - off, by omega⟩
        have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
        rw [hks] at hkS hadj
        refine ⟨s, Finset.mem_coe.mp hkS, .inr ?_⟩
        change chordsCross D.chords[(g t).1] D.chords[(g s).1] = true at hadj
        rwa [hslice t, hslice s] at hadj
      · change chordsCross D.chords[(g t).1] D.chords[k.1] = true at hadj
        rw [chordsCross_eq_false_of_isolated (hlocal_bd t ht) (hiso k hk)] at hadj
        exact Bool.noConfusion hadj
  have hlenU : (chordPathCoupledUnit b R₁ R₂ Rm).length = 12 := rfl
  have hN1 (s : Fin 12) :
      s = 1 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[1]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]'(by omega)) = true →
      s ∈ ({1, 2, 3} : Finset (Fin 12)) := by
    fin_cases s <;> simp [chordPathCoupledUnit, chordsCross_eq_true_iff]
  have hN5 (s : Fin 12) :
      s = 5 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[5]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]'(by omega)) = true →
      s ∈ ({4, 5, 6} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN9 (s : Fin 12) :
      s = 9 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[9]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]'(by omega)) = true →
      s ∈ ({7, 9, 10, 11} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN7 (s : Fin 12) :
      s = 7 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[7]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]'(by omega)) = true →
      s ∈ ({6, 7, 8, 9, 10} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  have hN4 (s : Fin 12) :
      s = 4 ∨ chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[4]'(by omega))
        ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]'(by omega)) = true →
      s ∈ ({2, 4, 5} : Finset (Fin 12)) := by
    fin_cases s <;> first
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; done)
      | (simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)
  refine ⟨fun S hS ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let T : Finset (Fin 12) := Finset.univ.filter fun s ↦ g s ∈ S
    have hTcard : (S ∩ blk).card = T.card := by
      have himg : T.image g = S ∩ blk := by
        ext x; simp only [T, blk, Finset.mem_image, Finset.mem_filter, Finset.mem_inter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨hx ▸ hs, s, hx⟩, fun ⟨hxS, s, hx⟩ ↦ ⟨s, hx.symm ▸ hxS, hx⟩⟩
      rw [← himg, Finset.card_image_of_injective T hginj]
    let A1 : Finset (Fin 12) := T ∩ {1, 2, 3}
    let A5 : Finset (Fin 12) := T ∩ {4, 5, 6}
    let A9 : Finset (Fin 12) := T ∩ {7, 8, 9, 10, 11}
    obtain ⟨s1, hs1S, hs1N⟩ := hdom_in_blk hS 1 (by decide)
    obtain ⟨s5, hs5S, hs5N⟩ := hdom_in_blk hS 5 (by decide)
    obtain ⟨s9, hs9S, hs9N⟩ := hdom_in_blk hS 9 (by decide)
    have h1pos : 1 ≤ A1.card := Finset.one_le_card.mpr
      ⟨s1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1S⟩, hN1 s1 hs1N⟩⟩
    have h5pos : 1 ≤ A5.card := Finset.one_le_card.mpr
      ⟨s5, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs5S⟩, hN5 s5 hs5N⟩⟩
    have h9pos : 1 ≤ A9.card := by
      have hm9 : s9 ∈ ({7, 8, 9, 10, 11} : Finset (Fin 12)) :=
        (by decide : ({7, 9, 10, 11} : Finset (Fin 12)) ⊆ {7, 8, 9, 10, 11}) (hN9 s9 hs9N)
      exact Finset.one_le_card.mpr
        ⟨s9, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs9S⟩, hm9⟩⟩
    have hd15 : Disjoint A1 A5 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd19 : Disjoint A1 A9 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd59 : Disjoint A5 A9 :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    have hd15_9 : Disjoint (A1 ∪ A5) A9 := Finset.disjoint_union_left.mpr ⟨hd19, hd59⟩
    have hsub : A1 ∪ A5 ∪ A9 ⊆ T :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left
    have hcardU : (A1 ∪ A5 ∪ A9).card = A1.card + A5.card + A9.card := by
      rw [Finset.card_union_of_disjoint hd15_9, Finset.card_union_of_disjoint hd15]
    have hleT := Finset.card_le_card hsub
    refine ⟨by omega, fun h3 h11S ↦ ?_⟩
    have hc1 : A1.card = 1 := by omega
    have hc5 : A5.card = 1 := by omega
    have hc9 : A9.card = 1 := by omega
    have h11_mem : (11 : Fin 12) ∈ A9 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11S⟩, by decide⟩
    have hA9_eq : A9 = {11} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h11_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc9.le hx h11_mem⟩
    have hnot9 : ∀ x ∈ ({7, 8, 9, 10} : Finset (Fin 12)), g x ∉ S := fun x hx hxS ↦ by
      have hx9 : x ∈ A9 := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
        (by decide : ({7, 8, 9, 10} : Finset (Fin 12)) ⊆ {7, 8, 9, 10, 11}) hx⟩
      rw [hA9_eq, Finset.mem_singleton] at hx9
      subst hx9; exact absurd hx (by decide)
    obtain ⟨s7, hs7S, hs7N⟩ := hdom_in_blk hS 7 (by decide)
    have hs7_eq : s7 = 6 := by
      have hm7 := hN7 s7 hs7N
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm7
      rcases hm7 with rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals exact (hnot9 _ (by decide) hs7S).elim
    subst hs7_eq
    have h6_mem : (6 : Fin 12) ∈ A5 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs7S⟩, by decide⟩
    have hA5_eq : A5 = {6} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h6_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc5.le hx h6_mem⟩
    have hnot5 : ∀ x ∈ ({4, 5} : Finset (Fin 12)), g x ∉ S := fun x hx hxS ↦ by
      have hx5 : x ∈ A5 := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
        (by decide : ({4, 5} : Finset (Fin 12)) ⊆ {4, 5, 6}) hx⟩
      rw [hA5_eq, Finset.mem_singleton] at hx5
      subst hx5; exact absurd hx (by decide)
    obtain ⟨s4, hs4S, hs4N⟩ := hdom_in_blk hS 4 (by decide)
    have hs4_eq : s4 = 2 := by
      have hm4 := hN4 s4 hs4N
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
      rcases hm4 with rfl | rfl | rfl
      · rfl
      all_goals exact (hnot5 _ (by decide) hs4S).elim
    subst hs4_eq
    have h2_mem : (2 : Fin 12) ∈ A1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs4S⟩, by decide⟩
    have hA1_eq : A1 = {2} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h2_mem, fun x hx ↦
        Finset.card_le_one_iff.mp hc1.le hx h2_mem⟩
    refine ⟨fun h3S ↦ ?_, hnot9 10 (by decide)⟩
    have h3_mem : (3 : Fin 12) ∈ A1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3S⟩, by decide⟩
    rw [hA1_eq] at h3_mem; simp at h3_mem
  · have hadj_of (t s : Fin 12)
        (hc : chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.1])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]) = true) :
        D.toSimpleGraph.Adj (g t) (g s) := by
      change chordsCross D.chords[(g t).1] D.chords[(g s).1] = true
      rwa [hslice t, hslice s]
    fin_cases t
    · exact .inr ⟨g 3, by simp,
        hadj_of 0 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 3, by simp,
        hadj_of 1 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 3, by simp,
        hadj_of 2 3 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.1 rfl).elim
    · exact .inr ⟨g 5, by simp,
        hadj_of 4 5 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact .inr ⟨g 5, by simp,
        hadj_of 6 5 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 7 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 8 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 10, by simp,
        hadj_of 9 10 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.2.1 rfl).elim
    · exact (ht.2.2 rfl).elim
  · have hadj_of (t s : Fin 12)
        (hc : chordsCross ((chordPathCoupledUnit b R₁ R₂ Rm)[t.1])
          ((chordPathCoupledUnit b R₁ R₂ Rm)[s.1]) = true) :
        D.toSimpleGraph.Adj (g t) (g s) := by
      change chordsCross D.chords[(g t).1] D.chords[(g s).1] = true
      rwa [hslice t, hslice s]
    fin_cases t
    · exact .inr ⟨g 2, by simp,
        hadj_of 0 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 2, by simp,
        hadj_of 1 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact (ht.1 rfl).elim
    · exact .inr ⟨g 2, by simp,
        hadj_of 4 2 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 6, by simp,
        hadj_of 5 6 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inl (by simp)
    · exact .inr ⟨g 6, by simp,
        hadj_of 7 6 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff])⟩
    · exact .inr ⟨g 11, by simp,
        hadj_of 8 11 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact .inr ⟨g 11, by simp,
        hadj_of 9 11 (by simp [chordPathCoupledUnit, chordsCross_eq_true_iff]; omega)⟩
    · exact (ht.2.1 rfl).elim
    · exact (ht.2.2 rfl).elim

/-- Domination lemma for `chordForcedUnit b R` embedded at offset `off`: forces at least `1`
vertex in `[off, off + 3)`, if size `1` then it must be `off + 2`, and `{off + 2}` dominates
`0, 1`. -/
theorem chordForcedUnit_domination {D : ChordDiagram} {b R off : ℕ}
    (hR : b + 10 ≤ R) (hoff : off + 3 ≤ D.chords.length)
    (hslice : ∀ t : Fin 3, D.chords[off + t.1]'(by omega) = (chordForcedUnit b R)[t.1])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + 3) →
      (D.chords[k.1]).2 ≤ b ∨ b + 10 ≤ (D.chords[k.1]).1 ∨
        ((D.chords[k.1]).1 ≤ b ∧ b + 10 ≤ (D.chords[k.1]).2)) :
    let g : Fin 3 → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      1 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = 1 → g 2 ∈ S)) ∧
    D.toSimpleGraph.Adj (g 0) (g 2) ∧ D.toSimpleGraph.Adj (g 1) (g 2) := by
  intro g blk
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have hdom (S : Finset (Fin D.chords.length)) (hS : D.toSimpleGraph.IsDominatingSet (S : Set _))
      (t : Fin 3) (ht : t = 0 ∨ t = 1) : g t ∈ S ∨ g 2 ∈ S := by
    have hbd : b < (D.chords[(g t).1]).1 ∧ (D.chords[(g t).1]).1 < (D.chords[(g t).1]).2 ∧
        (D.chords[(g t).1]).2 < b + 10 := by
      dsimp [g]; rw [hslice t]; rcases ht with rfl | rfl <;> simp [chordForcedUnit]
    rcases SimpleGraph.isDominatingSet_iff.mp hS (g t) with hmem | ⟨k, hkS, hadj⟩
    · exact .inl (Finset.mem_coe.mp hmem)
    · by_cases hk : off ≤ k.1 ∧ k.1 < off + 3
      · let s : Fin 3 := ⟨k.1 - off, by omega⟩
        have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
        rw [hks] at hkS hadj
        have hcross : chordsCross ((chordForcedUnit b R)[t.1])
            ((chordForcedUnit b R)[s.1]) = true := by
          change chordsCross D.chords[(g t).1] D.chords[(g s).1] = true at hadj
          rwa [hslice t, hslice s] at hadj
        have hfor : ∀ a c : Fin 3, a = 0 ∨ a = 1 →
            chordsCross ((chordForcedUnit b R)[a.1]) ((chordForcedUnit b R)[c.1]) = true →
            c = 2 := by
          intro a c ha hc
          rcases ha with rfl | rfl <;> fin_cases c <;>
            simp [chordForcedUnit, chordsCross_eq_true_iff] at hc ⊢
        exact .inr (hfor t s ht hcross ▸ Finset.mem_coe.mp hkS)
      · change chordsCross D.chords[(g t).1] D.chords[k.1] = true at hadj
        rw [chordsCross_eq_false_of_isolated hbd (hiso k hk)] at hadj
        exact Bool.noConfusion hadj
  refine ⟨fun S hS ↦ ?_, ?_, ?_⟩
  · have h0 := hdom S hS 0 (.inl rfl)
    have h1 := hdom S hS 1 (.inr rfl)
    have hpos : 1 ≤ (S ∩ blk).card := by
      rcases h0 with h | h
      · exact Finset.one_le_card.mpr ⟨g 0, Finset.mem_inter.mpr ⟨h,
        Finset.mem_image_of_mem g (by simp)⟩⟩
      · exact Finset.one_le_card.mpr ⟨g 2, Finset.mem_inter.mpr ⟨h,
        Finset.mem_image_of_mem g (by simp)⟩⟩
    refine ⟨hpos, fun hc1 ↦ ?_⟩
    by_contra h2
    have hg0 : g 0 ∈ S ∩ blk :=
      Finset.mem_inter.mpr ⟨h0.resolve_right h2, Finset.mem_image_of_mem g (by simp)⟩
    have hg1 : g 1 ∈ S ∩ blk :=
      Finset.mem_inter.mpr ⟨h1.resolve_right h2, Finset.mem_image_of_mem g (by simp)⟩
    have heq := Finset.card_le_one_iff.mp hc1.le hg0 hg1
    exact absurd (hginj heq) (by decide)
  · change chordsCross D.chords[(g 0).1] D.chords[(g 2).1] = true
    rw [hslice 0, hslice 2]; simp [chordForcedUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).1] D.chords[(g 2).1] = true
    rw [hslice 1, hslice 2]; simp [chordForcedUnit, chordsCross_eq_true_iff]; omega

/-- Domination lemma for `chordChoiceUnit b Rp Rm` embedded at offset `off`: forces at least `1`
vertex in `[off, off + 4)`, excludes containing both `off + 2` and `off + 3` when size is `1`, and
each of `off + 2`, `off + 3` dominates both `off + 0` and `off + 1`. -/
theorem chordChoiceUnit_domination {D : ChordDiagram} {b Rp Rm off : ℕ}
    (hp : b + 30 ≤ Rp) (hm : b + 30 ≤ Rm) (hoff : off + 4 ≤ D.chords.length)
    (hslice : ∀ t : Fin 4, D.chords[off + t.1]'(by omega) = (chordChoiceUnit b Rp Rm)[t.1])
    (hiso : ∀ k : Fin D.chords.length, ¬ (off ≤ k.1 ∧ k.1 < off + 4) →
      (D.chords[k.1]).2 ≤ b ∨ b + 30 ≤ (D.chords[k.1]).1 ∨
        ((D.chords[k.1]).1 ≤ b ∧ b + 30 ≤ (D.chords[k.1]).2)) :
    let g : Fin 4 → Fin D.chords.length := fun t ↦ ⟨off + t.1, by omega⟩
    let blk : Finset (Fin D.chords.length) := Finset.univ.image g
    (∀ S : Finset (Fin D.chords.length),
      D.toSimpleGraph.IsDominatingSet (S : Set _) →
      1 ≤ (S ∩ blk).card ∧ ((S ∩ blk).card = 1 → g 3 ∈ S → g 2 ∉ S)) ∧
    (D.toSimpleGraph.Adj (g 0) (g 2) ∧ D.toSimpleGraph.Adj (g 1) (g 2)) ∧
    (D.toSimpleGraph.Adj (g 0) (g 3) ∧ D.toSimpleGraph.Adj (g 1) (g 3)) := by
  intro g blk
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  refine ⟨fun S hS ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hpos : 1 ≤ (S ∩ blk).card := by
      have hbd : b < (D.chords[(g 0).1]).1 ∧ (D.chords[(g 0).1]).1 < (D.chords[(g 0).1]).2 ∧
          (D.chords[(g 0).1]).2 < b + 30 := by
        change b < (D.chords[off + (0 : Fin 4).1]).1 ∧
          (D.chords[off + (0 : Fin 4).1]).1 < (D.chords[off + (0 : Fin 4).1]).2 ∧
          (D.chords[off + (0 : Fin 4).1]).2 < b + 30
        rw [hslice 0]; simp [chordChoiceUnit]
      rcases SimpleGraph.isDominatingSet_iff.mp hS (g 0) with hmem | ⟨k, hkS, hadj⟩
      · exact Finset.one_le_card.mpr
          ⟨g 0, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hmem, Finset.mem_image_of_mem g (by simp)⟩⟩
      · by_cases hk : off ≤ k.1 ∧ k.1 < off + 4
        · let s : Fin 4 := ⟨k.1 - off, by omega⟩
          have hks : k = g s := Fin.ext (by dsimp [g, s]; omega)
          exact Finset.one_le_card.mpr ⟨k, Finset.mem_inter.mpr
            ⟨Finset.mem_coe.mp hkS, hks ▸ Finset.mem_image_of_mem g (by simp)⟩⟩
        · change chordsCross D.chords[(g 0).1] D.chords[k.1] = true at hadj
          rw [chordsCross_eq_false_of_isolated hbd (hiso k hk)] at hadj
          exact Bool.noConfusion hadj
    refine ⟨hpos, fun hc1 h3 h2 ↦ ?_⟩
    have hm3 : g 3 ∈ S ∩ blk := Finset.mem_inter.mpr ⟨h3, Finset.mem_image_of_mem g (by simp)⟩
    have hm2 : g 2 ∈ S ∩ blk := Finset.mem_inter.mpr ⟨h2, Finset.mem_image_of_mem g (by simp)⟩
    exact absurd (hginj (Finset.card_le_one_iff.mp hc1.le hm3 hm2)) (by decide)
  · change chordsCross D.chords[(g 0).1] D.chords[(g 2).1] = true
    rw [hslice 0, hslice 2]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).1] D.chords[(g 2).1] = true
    rw [hslice 1, hslice 2]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 0).1] D.chords[(g 3).1] = true
    rw [hslice 0, hslice 3]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega
  · change chordsCross D.chords[(g 1).1] D.chords[(g 3).1] = true
    rw [hslice 1, hslice 3]; simp [chordChoiceUnit, chordsCross_eq_true_iff]; omega


/-- `chordForcedUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordForcedUnit :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ chordForcedUnit p.1 p.2)
      (encPair encNat encNat) encChordList := by
  unfold chordForcedUnit; fun_prop

/-- `chordChoiceUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordChoiceUnit :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ chordChoiceUnit p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encChordList := by
  unfold chordChoiceUnit; fun_prop

/-- `chordPathCoupledUnit` is computable in polynomial time. -/
theorem computableInPolyTime_chordPathCoupledUnit :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ chordPathCoupledUnit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encChordList := by
  unfold chordPathCoupledUnit; fun_prop

end PaperLib.Computability
