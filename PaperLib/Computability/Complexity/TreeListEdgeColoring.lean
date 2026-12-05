module

public import CslibFrontier.Computability.Complexity.Classes.P
public import PaperLib.Computability.Complexity.TreeListEdgeColoring.Decider

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.FinCases

/-!
# Marcotte–Seymour Theorem: List Edge Coloring of Trees in Polynomial Time

This module formalizes the algorithmic Marcotte–Seymour theorem under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on the combinatorial characterization,
reduction, and four-stage decider in
`PaperLib.Computability.Complexity.TreeListEdgeColoring.FeasibleSets` and
`PaperLib.Computability.Complexity.TreeListEdgeColoring.Decider`:

* `PaperLib.Complexity.computableInPolyTime_decideTreeListEdgeCol`: deterministic polynomial-time
  computability certificate for `PaperLib.Complexity.decideTreeListEdgeCol` under
  `PaperLib.Complexity.encTreeListEdgeCol`.
* `PaperLib.Complexity.marcotteSeymour_treeListEdgeCol_mem_P`:
  `PaperLib.Complexity.TreeListEdgeCol ∈ P encTreeListEdgeCol`.
* Positive, negative, and non-tree / disconnected concrete witness instances
  (`path3TlecInstance`, `star3TlecInstance`, `cycle3TlecInstance`, `disc4TlecInstance`).

## Main results

* `PaperLib.Complexity.computableInPolyTime_decideTreeListEdgeCol`: polynomial-time decider
  certificate.
* `PaperLib.Complexity.marcotteSeymour_treeListEdgeCol_mem_P`: Marcotte–Seymour theorem
  (`TreeListEdgeCol ∈ P encTreeListEdgeCol`).

## References

* O. Marcotte and P. D. Seymour, *Extending an edge-coloring*,
  J. Graph Theory **14** (1990), no. 5, 565–573, doi:10.1002/jgt.3190140508.
* D. Marx, *The complexity of tree multicolorings*,
  Inform. Process. Lett. **89** (2004), no. 6, 307–311, doi:10.1016/j.ipl.2003.12.005.
-/

public section

namespace PaperLib.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.SimpleGraph

private lemma list_getD_eq_getElem_of_lt' {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

attribute [local irreducible] encTreeListEdgeCol encListColoredEdge encUnary encNat in
private theorem computableInPolyTime_tlecPreWellFormedBool :
    ComputableInPolyTime tlecPreWellFormedBool encTreeListEdgeCol encBool := by
  have hnU : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encUnary := by fun_prop
  have hnB : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encNat := unary_to_binary.comp hnU
  have hedges : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.edges)
      encTreeListEdgeCol encListColoredEdgeList := by fun_prop
  have h1 : ComputableInPolyTime (fun x : TreeListEdgeColInstance => decide (1 ≤ x.numVertices))
      encTreeListEdgeCol encBool := unary_le' (const 1) hnU
  have hlen : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => x.edges.length == x.numVertices - 1)
      encTreeListEdgeCol encBool :=
    unary_beq (length_list encListColoredEdge |>.comp hedges) (unary_sub' hnU (const 1))
  have hall : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => x.edges.all fun e =>
        decide (e.u < x.numVertices) && decide (e.v < x.numVertices) && decide (e.u != e.v))
      encTreeListEdgeCol encBool := by
    have htest : ComputableInPolyTime
        (fun p : ℕ × ListColoredEdge =>
          decide (p.2.u < p.1) && decide (p.2.v < p.1) && decide (p.2.u != p.2.v))
        (encPair encNat encListColoredEdge) encBool := by fun_prop
    exact ComputableInPolyTime.allWith htest hnB hedges
  have hkeys : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => x.edges.map ListColoredEdge.pairKey)
      encTreeListEdgeCol (encList (encPair encNat encNat)) := by
    have hk : ComputableInPolyTime ListColoredEdge.pairKey
        encListColoredEdge (encPair encNat encNat) := by
      have hite : ComputableInPolyTime
          (fun e : ListColoredEdge => if decide (e.u ≤ e.v) then (e.u, e.v) else (e.v, e.u))
          encListColoredEdge (encPair encNat encNat) := by fun_prop
      exact hite.of_enc_eq fun e => by
        congr 1
        simp only [ListColoredEdge.pairKey_eq]
        split_ifs with h
        · rw [decide_eq_true_eq] at h
          rw [min_eq_left h, max_eq_right h]
        · rw [decide_eq_true_eq] at h
          rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    exact (ComputableInPolyTime.map hk).comp hedges
  have hnd : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => decide (x.edges.map ListColoredEdge.pairKey).Nodup)
      encTreeListEdgeCol encBool :=
    ComputableInPolyTime.decide_nodup hkeys
  have hres : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        decide (1 ≤ x.numVertices) &&
          (x.edges.length == x.numVertices - 1) &&
          (x.edges.all fun e =>
            decide (e.u < x.numVertices) && decide (e.v < x.numVertices) && decide (e.u != e.v)) &&
          decide (x.edges.map ListColoredEdge.pairKey).Nodup)
      encTreeListEdgeCol encBool := by fun_prop
  exact hres.of_enc_eq fun x => by rw [tlecPreWellFormedBool_eq]

private lemma length_encBfsEntry_le (e : BfsEntry) (dB pB : ℕ)
    (hd : e.depth ≤ dB) (hp : e.parent ≤ pB) :
    (encBfsEntry e).length ≤ 2 * dB + 2 * pB + 16 := by
  simp only [encBfsEntry_apply, encBfsEntryFields, length_encPair, encBool_apply,
    List.length_singleton, encUnary_apply, List.length_replicate]
  omega

private lemma length_encBfsState_le {n i : ℕ} {st : BfsState} (hi : i ≤ n)
    (hinv : BfsSizeInv n i st) :
    (encBfsState st).length ≤ (n + 1) * (8 * n + 40) := by
  rcases hinv with ⟨hr, hlen, hent⟩
  have h1 : st.round ≤ n := hr.trans hi
  have hentry_le : ∀ e ∈ st.entries, (encBfsEntry e).length ≤ 4 * n + 16 := fun e he => by
    have hle := length_encBfsEntry_le e n n ((hent e he).1.trans hi) (hent e he).2
    omega
  have hlist_le : (encBfsEntryList st.entries).length ≤ n * (2 * (4 * n + 16) + 1) := by
    have hsz := length_encList_le encBfsEntry st.entries hentry_le
    rwa [hlen] at hsz
  simp only [encBfsState_apply, encBfsStateFields, length_encPair, encUnary_apply,
    List.length_replicate]
  nlinarith

attribute [local irreducible] encTreeListEdgeCol encListColoredEdge encBfsEntry encBfsState
  encUnary encNat in
private theorem computableInPolyTime_bfsRun :
    ComputableInPolyTime bfsRun encTreeListEdgeCol encBfsState := by
  have hn : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encUnary := by fun_prop
  have hinit : ComputableInPolyTime bfsInit encTreeListEdgeCol encBfsState := by
    have hrange : ComputableInPolyTime
        (fun x : TreeListEdgeColInstance => List.range x.numVertices)
        encTreeListEdgeCol (encList encUnary) := range.comp hn
    have hmap : ComputableInPolyTime
        (fun v : ℕ => (⟨v == 0, 0, 0⟩ : BfsEntry)) encUnary encBfsEntry :=
      encBfsEntry_mk_polyTime (unary_beq id' (const 0)) (const 0) (const 0)
    have hent : ComputableInPolyTime
        (fun x : TreeListEdgeColInstance =>
          (List.range x.numVertices).map fun v => (⟨v == 0, 0, 0⟩ : BfsEntry))
        encTreeListEdgeCol encBfsEntryList :=
      (ComputableInPolyTime.map hmap).comp hrange
    exact encBfsState_mk_polyTime (const 0) hent
  have hstep : ComputableInPolyTime
      (fun p : TreeListEdgeColInstance × BfsState => bfsStep p.1 p.2)
      (encPair encTreeListEdgeCol encBfsState) encBfsState := by
    let encP := encPair encTreeListEdgeCol encBfsState
    have hx : ComputableInPolyTime (fun p : TreeListEdgeColInstance × BfsState => p.1)
        encP encTreeListEdgeCol := by fun_prop
    have hst : ComputableInPolyTime (fun p : TreeListEdgeColInstance × BfsState => p.2)
        encP encBfsState := by fun_prop
    have hn' : ComputableInPolyTime (fun p : TreeListEdgeColInstance × BfsState => p.1.numVertices)
        encP encUnary := encTreeListEdgeCol_numVertices_polyTime hx
    have hedges' : ComputableInPolyTime (fun p : TreeListEdgeColInstance × BfsState => p.1.edges)
        encP encListColoredEdgeList := encTreeListEdgeCol_edges_polyTime hx
    have ht : ComputableInPolyTime (fun p : TreeListEdgeColInstance × BfsState => p.2.round)
        encP encUnary := encBfsState_round_polyTime hst
    have hent_list : ComputableInPolyTime
        (fun p : TreeListEdgeColInstance × BfsState => p.2.entries)
        encP encBfsEntryList := encBfsState_entries_polyTime hst
    let encPV := encPair encP encUnary
    have hpv_p : ComputableInPolyTime (fun q : (TreeListEdgeColInstance × BfsState) × ℕ => q.1)
        encPV encP := by fun_prop
    have hv : ComputableInPolyTime (fun q : (TreeListEdgeColInstance × BfsState) × ℕ => q.2)
        encPV encUnary := by fun_prop
    have hcur : ComputableInPolyTime
        (fun q : (TreeListEdgeColInstance × BfsState) × ℕ =>
          q.1.2.entries.getD q.2 ⟨false, 0, 0⟩)
        encPV encBfsEntry :=
      listGetDWithInput (hent_list.comp hpv_p) hv ⟨false, 0, 0⟩
    have hedge? : ComputableInPolyTime
        (fun q : (TreeListEdgeColInstance × BfsState) × ℕ =>
          q.1.1.edges.find? fun e =>
            let u := min q.1.1.numVertices e.u
            let w := min q.1.1.numVertices e.v
            (u == q.2 && (q.1.2.entries.getD w ⟨false, 0, 0⟩).visited) ||
              (w == q.2 && (q.1.2.entries.getD u ⟨false, 0, 0⟩).visited))
        encPV (encOption encListColoredEdge) := by
      let encPVE := encPair encPV encListColoredEdge
      have hq : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge => r.1)
          encPVE encPV := by fun_prop
      have he : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge => r.2)
          encPVE encListColoredEdge := by fun_prop
      have hn'' : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            r.1.1.1.numVertices)
          encPVE encUnary := (hn'.comp hpv_p).comp hq
      have hu : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            min r.1.1.1.numVertices r.2.u)
          encPVE encUnary :=
        binary_min_unary' hn'' (encListColoredEdge_u_polyTime he)
      have hw : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            min r.1.1.1.numVertices r.2.v)
          encPVE encUnary :=
        binary_min_unary' hn'' (encListColoredEdge_v_polyTime he)
      have hv'' : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge => r.1.2)
          encPVE encUnary := hv.comp hq
      have hent'' : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            r.1.1.2.entries)
          encPVE encBfsEntryList := (hent_list.comp hpv_p).comp hq
      have hvisW := encBfsEntry_visited_polyTime (listGetDWithInput hent'' hw ⟨false, 0, 0⟩)
      have hvisU := encBfsEntry_visited_polyTime (listGetDWithInput hent'' hu ⟨false, 0, 0⟩)
      have htest : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            (min r.1.1.1.numVertices r.2.u == r.1.2 &&
              (r.1.1.2.entries.getD (min r.1.1.1.numVertices r.2.v) ⟨false, 0, 0⟩).visited) ||
            (min r.1.1.1.numVertices r.2.v == r.1.2 &&
              (r.1.1.2.entries.getD (min r.1.1.1.numVertices r.2.u) ⟨false, 0, 0⟩).visited))
          encPVE encBool :=
        bool_or' (bool_and' (unary_beq hu hv'') hvisW) (bool_and' (unary_beq hw hv'') hvisU)
      exact findWithInput (hedges'.comp hpv_p) htest
    have helim : ComputableInPolyTime
        (fun q : (TreeListEdgeColInstance × BfsState) × ℕ =>
          (q.1.1.edges.find? fun e =>
            let u := min q.1.1.numVertices e.u
            let w := min q.1.1.numVertices e.v
            (u == q.2 && (q.1.2.entries.getD w ⟨false, 0, 0⟩).visited) ||
              (w == q.2 && (q.1.2.entries.getD u ⟨false, 0, 0⟩).visited)).elim
            ⟨false, 0, 0⟩ fun e =>
              let u := min q.1.1.numVertices e.u
              let w := min q.1.1.numVertices e.v
              let z := if u == q.2 then w else u
              ⟨true, q.1.2.round + 1, z⟩)
        encPV encBfsEntry := by
      let encPVE := encPair encPV encListColoredEdge
      have hq : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge => r.1)
          encPVE encPV := by fun_prop
      have he : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge => r.2)
          encPVE encListColoredEdge := by fun_prop
      have hn'' : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            r.1.1.1.numVertices)
          encPVE encUnary := (hn'.comp hpv_p).comp hq
      have hu : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            min r.1.1.1.numVertices r.2.u)
          encPVE encUnary :=
        binary_min_unary' hn'' (encListColoredEdge_u_polyTime he)
      have hw : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            min r.1.1.1.numVertices r.2.v)
          encPVE encUnary :=
        binary_min_unary' hn'' (encListColoredEdge_v_polyTime he)
      have hz : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            if min r.1.1.1.numVertices r.2.u == r.1.2 then
              min r.1.1.1.numVertices r.2.v
            else min r.1.1.1.numVertices r.2.u)
          encPVE encUnary :=
        ite' (unary_beq hu (hv.comp hq)) hw hu
      have hd : ComputableInPolyTime
          (fun r : ((TreeListEdgeColInstance × BfsState) × ℕ) × ListColoredEdge =>
            r.1.1.2.round + 1)
          encPVE encUnary :=
        unary_add' ((ht.comp hpv_p).comp hq) (const 1)
      have hbody := encBfsEntry_mk_polyTime (const true) hd hz
      exact optionElimWithInput hedge? (const (⟨false, 0, 0⟩ : BfsEntry)) hbody
    let bfsStepCell : (TreeListEdgeColInstance × BfsState) → ℕ → BfsEntry := fun p v =>
      if (p.2.entries.getD v ⟨false, 0, 0⟩).visited then p.2.entries.getD v ⟨false, 0, 0⟩
      else
        (p.1.edges.find? fun e =>
          let u := min p.1.numVertices e.u
          let w := min p.1.numVertices e.v
          (u == v && (p.2.entries.getD w ⟨false, 0, 0⟩).visited) ||
            (w == v && (p.2.entries.getD u ⟨false, 0, 0⟩).visited)).elim
          ⟨false, 0, 0⟩ fun e =>
            let u := min p.1.numVertices e.u
            let w := min p.1.numVertices e.v
            let z := if u == v then w else u
            ⟨true, p.2.round + 1, z⟩
    have hrow : ComputableInPolyTime (fun q => bfsStepCell q.1 q.2)
        (encPair encP encUnary) encBfsEntry :=
      ite' (encBfsEntry_visited_polyTime hcur) hcur helim
    have hent' : ComputableInPolyTime
        (fun p : TreeListEdgeColInstance × BfsState => (bfsStep p.1 p.2).entries)
        encP encBfsEntryList :=
      (mapWithInput (f := bfsStepCell) (range.comp hn') hrow).of_enc_eq fun p => by
        rw [bfsStep_entries]; dsimp only [bfsStepCell]; rfl
    exact encBfsState_mk_polyTime (unary_add' ht (const 1)) hent'
  let bound : TreeListEdgeColInstance → ℕ := fun x => (x.numVertices + 1) * (8 * x.numVertices + 40)
  have hbound : PolyBounded (fun x => (encTreeListEdgeCol x).length) bound :=
    (hn.polyBounded.add (.const 1)).mul (((PolyBounded.const 8).mul hn.polyBounded).add (.const 40))
  refine iterateWith (step := fun x st => bfsStep x st) id' hn hinit hstep
    (bound := bound) hbound (fun x i hi => ?_)
  exact length_encBfsState_le hi (bfsSizeInv_iter x i)

attribute [local irreducible] encTreeListEdgeCol encListColoredEdge encUnary encNat in
private theorem computableInPolyTime_distinctColors :
    ComputableInPolyTime distinctColors encTreeListEdgeCol encNatList := by
  have hedges : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.edges)
      encTreeListEdgeCol encListColoredEdgeList := by fun_prop
  have hflat : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => x.edges.flatMap ListColoredEdge.colors)
      encTreeListEdgeCol encNatList :=
    (ComputableInPolyTime.flatten encNat).comp
      ((ComputableInPolyTime.map (encListColoredEdge_colors_polyTime id')).comp hedges)
  have hbeq : ComputableInPolyTime
      (fun p : (TreeListEdgeColInstance × ℕ) × ℕ => decide (p.1.2 = p.2))
      (encPair (encPair encTreeListEdgeCol encNat) encNat) encBool :=
    (snd encTreeListEdgeCol encNat |>.comp (fst _ _)).decide_eq'
      (snd (encPair encTreeListEdgeCol encNat) encNat)
  exact (eraseDupsByWithInput (r := fun _ a b => decide (a = b)) hflat hbeq).of_enc_eq fun x => by
    rw [distinctColors_eq]

attribute [local irreducible] encTreeListEdgeCol encListColoredEdge encBfsEntry encBfsState
  encBits encUnary encNat in
private theorem computableInPolyTime_vertexEdgeColors :
    ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        vertexEdgeColors x (distinctColors x) (bfsRun x).entries)
      encTreeListEdgeCol encBitsList := by
  have hn : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encUnary := by fun_prop
  have hedges : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.edges)
      encTreeListEdgeCol encListColoredEdgeList := by fun_prop
  have hcolors := computableInPolyTime_distinctColors
  have hK : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (distinctColors x).length)
      encTreeListEdgeCol encUnary := (length_list encNat).comp hcolors
  have hbfs : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (bfsRun x).entries)
      encTreeListEdgeCol encBfsEntryList := encBfsState_entries_polyTime computableInPolyTime_bfsRun
  let encXV := encPair encTreeListEdgeCol encUnary
  have hx : ComputableInPolyTime (fun q : TreeListEdgeColInstance × ℕ => q.1)
      encXV encTreeListEdgeCol := by fun_prop
  have hv : ComputableInPolyTime (fun q : TreeListEdgeColInstance × ℕ => q.2)
      encXV encUnary := by fun_prop
  have hpv : ComputableInPolyTime
      (fun q : TreeListEdgeColInstance × ℕ => ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent)
      encXV encUnary :=
    encBfsEntry_parent_polyTime (listGetDWithInput (hbfs.comp hx) hv ⟨false, 0, 0⟩)
  have hedge? : ComputableInPolyTime
      (fun q : TreeListEdgeColInstance × ℕ =>
        q.1.edges.find? fun e =>
          let u := min q.1.numVertices e.u
          let w := min q.1.numVertices e.v
          (u == q.2 && w == ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent) ||
            (w == q.2 && u == ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent))
      encXV (encOption encListColoredEdge) := by
    let encXVE := encPair encXV encListColoredEdge
    have hq : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge => r.1)
        encXVE encXV := by fun_prop
    have he : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge => r.2)
        encXVE encListColoredEdge := by fun_prop
    have hn'' : ComputableInPolyTime
        (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge => r.1.1.numVertices)
        encXVE encUnary := (hn.comp hx).comp hq
    have hu := binary_min_unary' hn'' (encListColoredEdge_u_polyTime he)
    have hw := binary_min_unary' hn'' (encListColoredEdge_v_polyTime he)
    have hv'' := hv.comp hq
    have hpv'' := hpv.comp hq
    have htest := bool_or' (bool_and' (unary_beq hu hv'') (unary_beq hw hpv''))
      (bool_and' (unary_beq hw hv'') (unary_beq hu hpv''))
    exact findWithInput (hedges.comp hx) htest
  have hrep : ComputableInPolyTime
      (fun q : TreeListEdgeColInstance × ℕ => List.replicate (distinctColors q.1).length false)
      encXV encBits :=
    (bits_encList_polyTime encBool).2.comp (replicate (hK.comp hx) (const false))
  have helim : ComputableInPolyTime
      (fun q : (TreeListEdgeColInstance × ℕ) =>
        (q.1.edges.find? fun e =>
          let u := min q.1.numVertices e.u
          let w := min q.1.numVertices e.v
          (u == q.2 && w == ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent) ||
            (w == q.2 && u == ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent)).elim
          (List.replicate (distinctColors q.1).length false) fun e =>
            (distinctColors q.1).map fun c => e.colors.contains c)
      encXV encBits := by
    let encXVE := encPair encXV encListColoredEdge
    have hq : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge => r.1)
        encXVE encXV := by fun_prop
    have he : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge => r.2)
        encXVE encListColoredEdge := by fun_prop
    have hcols_r := (hcolors.comp hx).comp hq
    have hecols_r := encListColoredEdge_colors_polyTime he
    have hbody_list : ComputableInPolyTime
        (fun r : (TreeListEdgeColInstance × ℕ) × ListColoredEdge =>
          (distinctColors r.1.1).map fun c => r.2.colors.contains c)
        encXVE (encList encBool) := by
      let encXVEC := encPair encXVE encNat
      have hr : ComputableInPolyTime
          (fun s : ((TreeListEdgeColInstance × ℕ) × ListColoredEdge) × ℕ => s.1)
          encXVEC encXVE := by fun_prop
      have hc : ComputableInPolyTime
          (fun s : ((TreeListEdgeColInstance × ℕ) × ListColoredEdge) × ℕ => s.2)
          encXVEC encNat := by fun_prop
      exact mapWithInput hcols_r (contains (hecols_r.comp hr) hc)
    have hbody := (bits_encList_polyTime encBool).2.comp hbody_list
    exact optionElimWithInput hedge? hrep hbody
  let vecCell : TreeListEdgeColInstance → ℕ → List Bool := fun x v =>
    if v == 0 then List.replicate (distinctColors x).length false
    else
      ((x.edges.find? fun e =>
        let u := min x.numVertices e.u
        let w := min x.numVertices e.v
        (u == v && w == ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).parent) ||
          (w == v && u == ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).parent)).elim
        (List.replicate (distinctColors x).length false) fun e =>
          (distinctColors x).map fun c => e.colors.contains c)
  have hrow : ComputableInPolyTime (fun q => vecCell q.1 q.2)
      (encPair encTreeListEdgeCol encUnary) encBits :=
    ite' (unary_beq hv (const 0)) hrep helim
  exact (mapWithInput (f := vecCell) (range.comp hn) hrow).of_enc_eq fun x => by
    rw [vertexEdgeColors_eq]; simp only [vecCell]; rfl

private lemma length_encDpState_le (par : DpPar) {k : ℕ} {st : DpState}
    (hinv : DpSizeInv par k st) :
    (encDpState st).length ≤ par.numVertices * (2 * par.numColors + 3) + 10 := by
  rcases hinv with ⟨hd, hlen, hrow⟩
  have hdk : st.depth ≤ par.numVertices := hd ▸ Nat.sub_le _ _
  have hrow_le : ∀ row ∈ st.table, (encBits row).length ≤ par.numColors := by
    intro row hmem
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hv' : v < par.numVertices := hlen ▸ hv
    have hget : st.table[v] = st.table.getD v [] := (list_getD_eq_getElem_of_lt' _ _ hv).symm
    rw [encBits_apply, hget]
    exact (hrow v hv').le
  have hlist_le : (encBitsList st.table).length ≤ par.numVertices * (2 * par.numColors + 1) := by
    have hsz := length_encList_le encBits st.table hrow_le
    rwa [hlen] at hsz
  simp only [encDpState_apply, encDpStateFields, length_encPair, encUnary_apply,
    List.length_replicate]
  nlinarith

attribute [local irreducible] encDpPar encDpState encBfsEntry encBits encUnary encNat in
private theorem computableInPolyTime_dpStep :
    ComputableInPolyTime (fun p : DpPar × DpState => dpStep p.1 p.2)
      (encPair encDpPar encDpState) encDpState := by
  let encPS := encPair encDpPar encDpState
  have hpar : ComputableInPolyTime (fun p : DpPar × DpState => p.1) encPS encDpPar := by fun_prop
  have hst : ComputableInPolyTime (fun p : DpPar × DpState => p.2) encPS encDpState := by fun_prop
  have hn := encDpPar_numVertices_polyTime hpar
  have hK := encDpPar_numColors_polyTime hpar
  have hbfs := encDpPar_bfs_polyTime hpar
  have hmask := encDpPar_listMask_polyTime hpar
  have hd := encDpState_depth_polyTime hst
  have htbl := encDpState_table_polyTime hst
  have hd' := unary_sub' hd (const 1)
  let encPSV := encPair encPS encUnary
  have hp_psv : ComputableInPolyTime (fun q : (DpPar × DpState) × ℕ => q.1) encPSV encPS :=
    by fun_prop
  have hv : ComputableInPolyTime (fun q : (DpPar × DpState) × ℕ => q.2) encPSV encUnary :=
    by fun_prop
  have hcur : ComputableInPolyTime (fun q : (DpPar × DpState) × ℕ => q.1.2.table.getD q.2 [])
      encPSV encBits :=
    listGetDWithInput (htbl.comp hp_psv) hv []
  have hdepV : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ => (q.1.1.bfs.getD q.2 ⟨false, 0, 0⟩).depth)
      encPSV encUnary :=
    encBfsEntry_depth_polyTime (listGetDWithInput (hbfs.comp hp_psv) hv ⟨false, 0, 0⟩)
  have hcond : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ =>
        q.2 == 0 || ((q.1.1.bfs.getD q.2 ⟨false, 0, 0⟩).depth != q.1.2.depth - 1))
      encPSV encBool :=
    bool_or' (unary_beq hv (const 0)) (bne hdepV (hd'.comp hp_psv))
  have hchildren : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ =>
        (List.range q.1.1.numVertices).filter fun w =>
          w != 0 && ((q.1.1.bfs.getD w ⟨false, 0, 0⟩).parent == q.2))
      encPSV (encList encUnary) := by
    let encPSVW := encPair encPSV encUnary
    have hq : ComputableInPolyTime (fun r : ((DpPar × DpState) × ℕ) × ℕ => r.1)
        encPSVW encPSV := by fun_prop
    have hw : ComputableInPolyTime (fun r : ((DpPar × DpState) × ℕ) × ℕ => r.2)
        encPSVW encUnary := by fun_prop
    have hpar_w := encBfsEntry_parent_polyTime
      (listGetDWithInput ((hbfs.comp hp_psv).comp hq) hw ⟨false, 0, 0⟩)
    have htest := bool_and' (bne hw (const 0)) (unary_beq hpar_w (hv.comp hq))
    exact filterWithInput (range.comp (hn.comp hp_psv)) htest
  have hr : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ =>
        ((List.range q.1.1.numVertices).filter fun w =>
          w != 0 && ((q.1.1.bfs.getD w ⟨false, 0, 0⟩).parent == q.2)).length)
      encPSV encUnary :=
    (length_list encUnary).comp hchildren
  have hmaskV : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ => q.1.1.listMask.getD q.2 [])
      encPSV encBits :=
    listGetDWithInput (hmask.comp hp_psv) hv []
  have hnewRow : ComputableInPolyTime
      (fun q : (DpPar × DpState) × ℕ =>
        let children := (List.range q.1.1.numVertices).filter fun w =>
          w != 0 && ((q.1.1.bfs.getD w ⟨false, 0, 0⟩).parent == q.2)
        let r := children.length
        let maskV := q.1.1.listMask.getD q.2 []
        (List.range q.1.1.numColors).map fun α =>
          if !(maskV.getD α false) then false
          else
            let rows := children.map fun w =>
              let rowW := q.1.2.table.getD w []
              (List.range q.1.1.numColors).map fun β => (β != α) && rowW.getD β false
            Edmonds.decideMaxWeightMatching (bipartiteMatchingInstance r q.1.1.numColors rows))
      encPSV encBits := by
    let encPSVA := encPair encPSV encUnary
    have hq : ComputableInPolyTime (fun r : ((DpPar × DpState) × ℕ) × ℕ => r.1)
        encPSVA encPSV := by fun_prop
    have hα : ComputableInPolyTime (fun r : ((DpPar × DpState) × ℕ) × ℕ => r.2)
        encPSVA encUnary := by fun_prop
    have hmask_bit := bitsGetDWithInput (hmaskV.comp hq) hα false
    have hrows : ComputableInPolyTime
        (fun s : (((DpPar × DpState) × ℕ) × ℕ) =>
          let children := (List.range s.1.1.1.numVertices).filter fun w =>
            w != 0 && ((s.1.1.1.bfs.getD w ⟨false, 0, 0⟩).parent == s.1.2)
          children.map fun w =>
            let rowW := s.1.1.2.table.getD w []
            (List.range s.1.1.1.numColors).map fun β => (β != s.2) && rowW.getD β false)
        encPSVA encBitsList := by
      let encPSVAW := encPair encPSVA encUnary
      have hs : ComputableInPolyTime (fun t : (((DpPar × DpState) × ℕ) × ℕ) × ℕ => t.1)
          encPSVAW encPSVA := by fun_prop
      have hw : ComputableInPolyTime (fun t : (((DpPar × DpState) × ℕ) × ℕ) × ℕ => t.2)
          encPSVAW encUnary := by fun_prop
      have hrowW : ComputableInPolyTime
          (fun t : (((DpPar × DpState) × ℕ) × ℕ) × ℕ => t.1.1.1.2.table.getD t.2 [])
          encPSVAW encBits :=
        listGetDWithInput (((htbl.comp hp_psv).comp hq).comp hs) hw []
      have hrow_list : ComputableInPolyTime
          (fun t : (((DpPar × DpState) × ℕ) × ℕ) × ℕ =>
            (List.range t.1.1.1.1.numColors).map fun β =>
              (β != t.1.2) && (t.1.1.1.2.table.getD t.2 []).getD β false)
          encPSVAW (encList encBool) := by
        let encPSVAWB := encPair encPSVAW encUnary
        have ht' : ComputableInPolyTime
            (fun u : ((((DpPar × DpState) × ℕ) × ℕ) × ℕ) × ℕ => u.1)
            encPSVAWB encPSVAW := by fun_prop
        have hβ : ComputableInPolyTime
            (fun u : ((((DpPar × DpState) × ℕ) × ℕ) × ℕ) × ℕ => u.2)
            encPSVAWB encUnary := by fun_prop
        have hbit := bool_and' (bne hβ ((hα.comp hs).comp ht'))
          (bitsGetDWithInput (hrowW.comp ht') hβ false)
        exact mapWithInput (range.comp (((hK.comp hp_psv).comp hq).comp hs)) hbit
      exact mapWithInput (hchildren.comp hq) ((bits_encList_polyTime encBool).2.comp hrow_list)
    have hmatch := computableInPolyTime_decideBipartiteMatching.comp
      (((hr.comp hq).prod ((hK.comp hp_psv).comp hq)).prod hrows)
    have hbit := ite' (bool_not.comp hmask_bit) (const false) hmatch
    exact (bits_encList_polyTime encBool).2.comp
      (mapWithInput (range.comp (hK.comp hp_psv)) hbit)
  let dpStepCell : (DpPar × DpState) → ℕ → List Bool := fun p v =>
    if (v == 0 || ((p.1.bfs.getD v ⟨false, 0, 0⟩).depth != p.2.depth - 1)) then
      p.2.table.getD v []
    else
      let children := (List.range p.1.numVertices).filter fun w =>
        w != 0 && ((p.1.bfs.getD w ⟨false, 0, 0⟩).parent == v)
      let r := children.length
      let maskV := p.1.listMask.getD v []
      (List.range p.1.numColors).map fun α =>
        if !(maskV.getD α false) then false
        else
          let rows := children.map fun w =>
            let rowW := p.2.table.getD w []
            (List.range p.1.numColors).map fun β => (β != α) && rowW.getD β false
          Edmonds.decideMaxWeightMatching (bipartiteMatchingInstance r p.1.numColors rows)
  have hrow : ComputableInPolyTime (fun q => dpStepCell q.1 q.2)
      (encPair encPS encUnary) encBits :=
    ite' hcond hcur hnewRow
  have htbl' : ComputableInPolyTime
      (fun p : DpPar × DpState => (dpStep p.1 p.2).table) encPS encBitsList :=
    (mapWithInput (f := dpStepCell) (range.comp hn) hrow).of_enc_eq fun p => by
      rw [dpStep_table]; simp only [dpStepCell]; rfl
  exact encDpState_mk_polyTime hd' htbl'

attribute [local irreducible] encTreeListEdgeCol encDpPar encDpState encBfsEntry encBfsState
  encBits encUnary encNat in
private theorem computableInPolyTime_dpRun :
    ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        let colors := distinctColors x
        let bfs := (bfsRun x).entries
        dpRun ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩)
      encTreeListEdgeCol encDpState := by
  let mkPar : TreeListEdgeColInstance → DpPar := fun x =>
    let colors := distinctColors x
    let bfs := (bfsRun x).entries
    ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩
  have hn : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (distinctColors x).length)
      encTreeListEdgeCol encUnary := (length_list encNat).comp computableInPolyTime_distinctColors
  have hbfs : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (bfsRun x).entries)
      encTreeListEdgeCol encBfsEntryList := encBfsState_entries_polyTime computableInPolyTime_bfsRun
  have hmask := computableInPolyTime_vertexEdgeColors
  have hpar : ComputableInPolyTime mkPar encTreeListEdgeCol encDpPar :=
    encDpPar_mk_polyTime hn hK hbfs hmask
  have hcount : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices - 1)
      encTreeListEdgeCol encUnary := unary_sub' hn (const 1)
  have hinit : ComputableInPolyTime (fun x : TreeListEdgeColInstance => dpInit (mkPar x))
      encTreeListEdgeCol encDpState := by
    have hrow : ComputableInPolyTime
        (fun x : TreeListEdgeColInstance => List.replicate (mkPar x).numColors false)
        encTreeListEdgeCol encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate hK (const false))
    exact encDpState_mk_polyTime hn (replicate hn hrow)
  let bound : TreeListEdgeColInstance → ℕ := fun x =>
    x.numVertices * (2 * (distinctColors x).length + 3) + 10
  have hbound : PolyBounded (fun x => (encTreeListEdgeCol x).length) bound :=
    (hn.polyBounded.mul (((PolyBounded.const 2).mul hK.polyBounded).add (.const 3))).add
      (.const 10)
  refine (iterateWith (step := dpStep) hpar hcount hinit computableInPolyTime_dpStep
    (bound := bound) hbound (fun x i _ => ?_)).of_enc_eq fun _ => rfl
  exact length_encDpState_le (mkPar x) (dpSizeInv_iter (mkPar x) i)

attribute [local irreducible] encTreeListEdgeCol encDpPar encDpState encBfsEntry encBfsState
  encBits encUnary encNat in
/-- `decideTreeListEdgeCol` is uniformly computable in deterministic polynomial time under
`encTreeListEdgeCol`. -/
theorem computableInPolyTime_decideTreeListEdgeCol :
    ComputableInPolyTime decideTreeListEdgeCol encTreeListEdgeCol encBool := by
  let mkPar : TreeListEdgeColInstance → DpPar := fun x =>
    let colors := distinctColors x
    let bfs := (bfsRun x).entries
    ⟨x.numVertices, colors.length, bfs, vertexEdgeColors x colors bfs⟩
  have hn : ComputableInPolyTime (fun x : TreeListEdgeColInstance => x.numVertices)
      encTreeListEdgeCol encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (distinctColors x).length)
      encTreeListEdgeCol encUnary := (length_list encNat).comp computableInPolyTime_distinctColors
  have hbfs : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (bfsRun x).entries)
      encTreeListEdgeCol encBfsEntryList := encBfsState_entries_polyTime computableInPolyTime_bfsRun
  have hpar : ComputableInPolyTime mkPar encTreeListEdgeCol encDpPar :=
    encDpPar_mk_polyTime hn hK hbfs computableInPolyTime_vertexEdgeColors
  have hdp_tbl : ComputableInPolyTime (fun x : TreeListEdgeColInstance => (dpRun (mkPar x)).table)
      encTreeListEdgeCol encBitsList :=
    encDpState_table_polyTime computableInPolyTime_dpRun
  have hvis_all : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        (List.range x.numVertices).all fun v => ((bfsRun x).entries.getD v ⟨false, 0, 0⟩).visited)
      encTreeListEdgeCol encBool := by
    have htest : ComputableInPolyTime
        (fun q : TreeListEdgeColInstance × ℕ =>
          ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).visited)
        (encPair encTreeListEdgeCol encUnary) encBool :=
      encBfsEntry_visited_polyTime
        (listGetDWithInput (hbfs.comp (fst encTreeListEdgeCol encUnary))
          (snd encTreeListEdgeCol encUnary) ⟨false, 0, 0⟩)
    exact allWith htest id' (range.comp hn)
  have hch0 : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        (List.range x.numVertices).filter fun w =>
          w != 0 && (((bfsRun x).entries.getD w ⟨false, 0, 0⟩).parent == 0))
      encTreeListEdgeCol (encList encUnary) := by
    have hpw : ComputableInPolyTime
        (fun q : TreeListEdgeColInstance × ℕ =>
          ((bfsRun q.1).entries.getD q.2 ⟨false, 0, 0⟩).parent)
        (encPair encTreeListEdgeCol encUnary) encUnary :=
      encBfsEntry_parent_polyTime
        (listGetDWithInput (hbfs.comp (fst encTreeListEdgeCol encUnary))
          (snd encTreeListEdgeCol encUnary) ⟨false, 0, 0⟩)
    have htest := bool_and' (bne (snd encTreeListEdgeCol encUnary) (const 0))
      (unary_beq hpw (const 0))
    exact filterWithInput (range.comp hn) htest
  have hrows0 : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance =>
        let children0 := (List.range x.numVertices).filter fun w =>
          w != 0 && (((bfsRun x).entries.getD w ⟨false, 0, 0⟩).parent == 0)
        children0.map fun w =>
          let rowW := (dpRun (mkPar x)).table.getD w []
          (List.range (distinctColors x).length).map fun β => rowW.getD β false)
      encTreeListEdgeCol encBitsList := by
    let encXW := encPair encTreeListEdgeCol encUnary
    have hx : ComputableInPolyTime (fun q : TreeListEdgeColInstance × ℕ => q.1)
        encXW encTreeListEdgeCol := by fun_prop
    have hw : ComputableInPolyTime (fun q : TreeListEdgeColInstance × ℕ => q.2)
        encXW encUnary := by fun_prop
    have hrowW : ComputableInPolyTime
        (fun q : TreeListEdgeColInstance × ℕ => (dpRun (mkPar q.1)).table.getD q.2 [])
        encXW encBits :=
      listGetDWithInput (hdp_tbl.comp hx) hw []
    have hrow_list : ComputableInPolyTime
        (fun q : TreeListEdgeColInstance × ℕ =>
          (List.range (distinctColors q.1).length).map fun β =>
            ((dpRun (mkPar q.1)).table.getD q.2 []).getD β false)
        encXW (encList encBool) := by
      let encXWB := encPair encXW encUnary
      have hq : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ℕ => r.1)
          encXWB encXW := by fun_prop
      have hβ : ComputableInPolyTime (fun r : (TreeListEdgeColInstance × ℕ) × ℕ => r.2)
          encXWB encUnary := by fun_prop
      exact mapWithInput (range.comp (hK.comp hx))
        (bitsGetDWithInput (hrowW.comp hq) hβ false)
    exact mapWithInput hch0 ((bits_encList_polyTime encBool).2.comp hrow_list)
  have hroot : ComputableInPolyTime
      (fun x : TreeListEdgeColInstance => rootDecision (mkPar x) (dpRun (mkPar x)).table)
      encTreeListEdgeCol encBool :=
    (computableInPolyTime_decideBipartiteMatching.comp
      ((((length_list encUnary).comp hch0).prod hK).prod hrows0)).of_enc_eq fun x => by
        rw [rootDecision_eq]; simp [mkPar]
  exact (ite' (bool_not.comp computableInPolyTime_tlecPreWellFormedBool) (const false)
    (ite' (bool_not.comp hvis_all) (const false) hroot)).of_enc_eq fun x => by
      rw [decideTreeListEdgeCol_eq]
      dsimp only [Function.comp_apply, mkPar]

/-- **Marcotte–Seymour Theorem**: deciding whether a finite tree admits a proper `L`-list edge
coloring belongs to `P` under `encTreeListEdgeCol`. -/
theorem marcotteSeymour_treeListEdgeCol_mem_P :
    TreeListEdgeCol ∈ P encTreeListEdgeCol :=
  ⟨decideTreeListEdgeCol, computableInPolyTime_decideTreeListEdgeCol,
    fun x => (decideTreeListEdgeCol_eq_true_iff x).symm⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive 3-vertex path instance `(3, [(0, 1, [0, 1]), (1, 2, [0])])`. -/
@[expose]
def path3TlecInstance : TreeListEdgeColInstance :=
  ⟨3, [⟨0, 1, [0, 1]⟩, ⟨1, 2, [0]⟩]⟩

/-- Negative 4-vertex star instance `(4, [(0, 1, [0, 1]), (0, 2, [0, 1]), (0, 3, [0, 1])])`. -/
@[expose]
def star3TlecInstance : TreeListEdgeColInstance :=
  ⟨4, [⟨0, 1, [0, 1]⟩, ⟨0, 2, [0, 1]⟩, ⟨0, 3, [0, 1]⟩]⟩

/-- Non-tree triangle instance `(3, [(0, 1, [0, 1, 2]), (1, 2, [0, 1, 2]), (0, 2, [0, 1, 2])])`. -/
@[expose]
def cycle3TlecInstance : TreeListEdgeColInstance :=
  ⟨3, [⟨0, 1, [0, 1, 2]⟩, ⟨1, 2, [0, 1, 2]⟩, ⟨0, 2, [0, 1, 2]⟩]⟩

/-- Disconnected 4-vertex instance
`(4, [(0, 1, [0, 1, 2]), (1, 2, [0, 1, 2]), (0, 2, [0, 1, 2])])`. -/
@[expose]
def disc4TlecInstance : TreeListEdgeColInstance :=
  ⟨4, [⟨0, 1, [0, 1, 2]⟩, ⟨1, 2, [0, 1, 2]⟩, ⟨0, 2, [0, 1, 2]⟩]⟩

theorem path3TlecInstance_mem : path3TlecInstance ∈ TreeListEdgeCol := by
  let v0 : Fin path3TlecInstance.numVertices := ⟨0, by decide⟩
  let v1 : Fin path3TlecInstance.numVertices := ⟨1, by decide⟩
  let v2 : Fin path3TlecInstance.numVertices := ⟨2, by decide⟩
  have hed01 : ⟨0, 1, [0, 1]⟩ ∈ path3TlecInstance.edges := by simp [path3TlecInstance]
  have hed12 : ⟨1, 2, [0]⟩ ∈ path3TlecInstance.edges := by simp [path3TlecInstance]
  have hadj01 : path3TlecInstance.toSimpleGraph.Adj v0 v1 :=
    (toSimpleGraph_adj_iff _).mpr ⟨by decide, ⟨0, 1, [0, 1]⟩, hed01, rfl⟩
  have hadj12 : path3TlecInstance.toSimpleGraph.Adj v1 v2 :=
    (toSimpleGraph_adj_iff _).mpr ⟨by decide, ⟨1, 2, [0]⟩, hed12, rfl⟩
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
  · have : Nonempty (Fin path3TlecInstance.numVertices) := ⟨v0⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    fin_cases a <;> fin_cases b
    · exact .refl _
    · exact Walk.reachable (.cons hadj01 .nil)
    · exact Walk.reachable (.cons hadj01 (.cons hadj12 .nil))
    · exact Walk.reachable (.cons hadj01.symm .nil)
    · exact .refl _
    · exact Walk.reachable (.cons hadj12 .nil)
    · exact Walk.reachable (.cons hadj12.symm (.cons hadj01.symm .nil))
    · exact Walk.reachable (.cons hadj12.symm .nil)
    · exact .refl _
  · have he_cases : ∀ e : path3TlecInstance.toSimpleGraph.edgeSet,
        e.1 = s(v0, v1) ∨ e.1 = s(v1, v2) := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨_, ed, hed, hsym⟩ := (toSimpleGraph_adj_iff _).mp he
        simp only [path3TlecInstance, List.mem_cons, List.not_mem_nil, or_false] at hed
        simp only [Sym2.eq_iff] at hsym ⊢
        rcases hed with rfl | rfl
        · left
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
          · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
        · right
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
          · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
    refine ⟨fun e => if v0 ∈ e.1 then 1 else 0, ?_, ?_⟩
    · intro e
      rcases he_cases e with h | h
      · have hcol : path3TlecInstance.toEdgeColors e = ([0, 1] : List ℕ).toFinset := by
          have : e = ⟨s(v0, v1), hadj01⟩ := Subtype.ext h
          rw [this]
          exact toEdgeColors_eq_of_mem (by decide) hed01 hadj01 rfl
        dsimp only
        rw [hcol, h]
        decide
      · have hcol : path3TlecInstance.toEdgeColors e = ([0] : List ℕ).toFinset := by
          have : e = ⟨s(v1, v2), hadj12⟩ := Subtype.ext h
          rw [this]
          exact toEdgeColors_eq_of_mem (by decide) hed12 hadj12 rfl
        dsimp only
        rw [hcol, h]
        decide
    · intro e₁ e₂ hadj
      have hne : e₁ ≠ e₂ := hadj.ne
      rcases he_cases e₁ with h₁ | h₁ <;> rcases he_cases e₂ with h₂ | h₂
      · exact absurd (Subtype.ext (h₁.trans h₂.symm)) hne
      · dsimp only; rw [h₁, h₂]; decide
      · dsimp only; rw [h₁, h₂]; decide
      · exact absurd (Subtype.ext (h₁.trans h₂.symm)) hne

theorem star3TlecInstance_notMem : star3TlecInstance ∉ TreeListEdgeCol := by
  rintro ⟨_, c, hc_mem, hc_prop⟩
  have hed1 : ⟨0, 1, [0, 1]⟩ ∈ star3TlecInstance.edges := by simp [star3TlecInstance]
  have hed2 : ⟨0, 2, [0, 1]⟩ ∈ star3TlecInstance.edges := by simp [star3TlecInstance]
  have hed3 : ⟨0, 3, [0, 1]⟩ ∈ star3TlecInstance.edges := by simp [star3TlecInstance]
  have h1 : star3TlecInstance.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    (toSimpleGraph_adj_iff _).mpr ⟨by decide, ⟨0, 1, [0, 1]⟩, hed1, rfl⟩
  have h2 : star3TlecInstance.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (toSimpleGraph_adj_iff _).mpr ⟨by decide, ⟨0, 2, [0, 1]⟩, hed2, rfl⟩
  have h3 : star3TlecInstance.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    (toSimpleGraph_adj_iff _).mpr ⟨by decide, ⟨0, 3, [0, 1]⟩, hed3, rfl⟩
  let e₁ : star3TlecInstance.toSimpleGraph.edgeSet := ⟨s(⟨0, by decide⟩, ⟨1, by decide⟩), h1⟩
  let e₂ : star3TlecInstance.toSimpleGraph.edgeSet := ⟨s(⟨0, by decide⟩, ⟨2, by decide⟩), h2⟩
  let e₃ : star3TlecInstance.toSimpleGraph.edgeSet := ⟨s(⟨0, by decide⟩, ⟨3, by decide⟩), h3⟩
  have hc1 : c e₁ ∈ ([0, 1] : List ℕ).toFinset := by
    have := hc_mem e₁
    rwa [toEdgeColors_eq_of_mem (by decide) hed1 h1 rfl] at this
  have hc2 : c e₂ ∈ ([0, 1] : List ℕ).toFinset := by
    have := hc_mem e₂
    rwa [toEdgeColors_eq_of_mem (by decide) hed2 h2 rfl] at this
  have hc3 : c e₃ ∈ ([0, 1] : List ℕ).toFinset := by
    have := hc_mem e₃
    rwa [toEdgeColors_eq_of_mem (by decide) hed3 h3 rfl] at this
  have hne12 : e₁ ≠ e₂ := by
    intro h
    have hv := congrArg (fun z : star3TlecInstance.toSimpleGraph.edgeSet =>
      Sym2.map Fin.val z.1) h
    simp [e₁, e₂] at hv
  have hne13 : e₁ ≠ e₃ := by
    intro h
    have hv := congrArg (fun z : star3TlecInstance.toSimpleGraph.edgeSet =>
      Sym2.map Fin.val z.1) h
    simp [e₁, e₃] at hv
  have hne23 : e₂ ≠ e₃ := by
    intro h
    have hv := congrArg (fun z : star3TlecInstance.toSimpleGraph.edgeSet =>
      Sym2.map Fin.val z.1) h
    simp [e₂, e₃] at hv
  have h12 : c e₁ ≠ c e₂ := hc_prop (SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne12, ⟨0, by decide⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
  have h13 : c e₁ ≠ c e₃ := hc_prop (SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne13, ⟨0, by decide⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
  have h23 : c e₂ ≠ c e₃ := hc_prop (SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hne23, ⟨0, by decide⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
    Finset.mem_singleton] at hc1 hc2 hc3
  omega

theorem cycle3TlecInstance_notMem : cycle3TlecInstance ∉ TreeListEdgeCol := by
  rintro ⟨hwell, _⟩
  have hlen := hwell.1.2.1
  simp [cycle3TlecInstance] at hlen

theorem disc4TlecInstance_notMem : disc4TlecInstance ∉ TreeListEdgeCol := by
  rintro ⟨⟨_, hconn⟩, _⟩
  obtain ⟨w⟩ := hconn ⟨0, by decide⟩ ⟨3, by decide⟩
  have hex : ∀ {u v : Fin 4}, disc4TlecInstance.toSimpleGraph.Walk u v → u ≠ v →
      ∃ b, disc4TlecInstance.toSimpleGraph.Adj b v := by
    intro u v wr hne
    induction wr with
    | nil => exact absurd rfl hne
    | @cons a b c hadj _ ih =>
      by_cases hbc : b = c
      · subst hbc; exact ⟨a, hadj⟩
      · exact ih hbc
  have h03 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨b, hb⟩ := hex w h03
  obtain ⟨_, e, he, hsym⟩ := (toSimpleGraph_adj_iff _).mp hb
  rw [Sym2.eq_iff] at hsym
  simp only [disc4TlecInstance, List.mem_cons, List.not_mem_nil, or_false] at he
  fin_cases b <;> rcases he with rfl | rfl | rfl <;> simp at hsym

end PaperLib.Complexity
