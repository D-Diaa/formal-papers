module

public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
public import PaperLib.Computability.Complexity.PromiseCSP.PathGadget
public import PaperLib.Computability.Complexity.PromiseCSP.Quotient
public import PaperLib.Computability.Complexity.PromiseCSP.Leveling
public import PaperLib.Computability.Complexity.PromiseCSP.PathSolver
public import PaperLib.Computability.Complexity.PromiseCSP.DigraphGadget
public import PaperLib.Computability.Complexity.PromiseCSP.DigraphForward
public import PaperLib.Computability.Complexity.PromiseCSP.DigraphBackward
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Polynomial-Time Equivalence Between Finite-Template Relational PCSPs and Digraph PCSPs

This module proves soundness and polynomial-time computability of the backward reduction
`bwdReduce` and combines `fwdReduce` and `bwdReduce` (along with the degenerate `PromiseP`
templates) to establish the full polynomial-time Karp equivalence of Barto, Bulín, Krokhin, and
Opršal: every finite-template relational PCSP is polynomial-time Karp equivalent to a finite
digraph PCSP whose target is loopless whenever the original problem has a no-instance.

## Main results

- `PaperLib.Computability.PCSP.bwdReduce_sound`: soundness of `bwdReduce`.
- `PaperLib.Computability.PCSP.computableInPolyTime_bwdReduce`: polynomial-time computability of
  `bwdReduce`.
- `PaperLib.Computability.PCSP.exists_digraph_polyTimeEquiv`: every finite-template relational PCSP
  is polynomial-time Karp equivalent to a finite digraph PCSP (with loopless target whenever the
  original problem has a no-instance).

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint satisfaction*,
  Proc. STOC 2019, 602–613, doi:10.1145/3313276.3316300.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Cslib.Logic Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local instance] digraphVertexStruct

/-! ### Soundness of `bwdReduce` -/

/-- **Soundness of `bwdReduce`**: if `bwdReduce v a_no G` admits a homomorphism into `B` (and `a_no`
does not), then `G` admits a homomorphism into `D'(B)`. -/
theorem bwdReduce_sound {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {B : Type} [L.Structure B] (hPosB : Nonempty (PosRel v B))
    {a_no : EncodedStructure} (ha_no : let := v.decode a_no; IsEmpty (Fin a_no.1 →[L] B))
    {G : EncodedStructure} (hwf : digraphVocab.WellFormed G)
    (hf : let := v.decode (bwdReduce v a_no G);
      Nonempty (Fin (bwdReduce v a_no G).1 →[L] B)) :
    let := digraphVocab.decode G;
    Nonempty (Fin G.1 →[digraphLang] DigraphVertex v B) := by
  let V := G.1
  let edges := extractDigraphEdges G
  let N := numPairs v
  let VU := (2 * N + 2) * V
  have hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V := fun e he => extractDigraphEdges_lt he
  have hshape : digraphVocab.checkShape G = true :=
    (digraphVocab.checkShape_eq_true_iff G).mpr hwf
  have hck : checkLeveling V edges = true := by
    by_contra hfl
    have hfl' : checkLeveling V edges = false := Bool.eq_false_iff.mpr hfl
    have hred : bwdReduce v a_no G = a_no := by
      change (if !digraphVocab.checkShape G || !checkLeveling G.1 (extractDigraphEdges G) then a_no
        else _) = a_no
      dsimp only [V, edges] at hshape hfl'; rw [hshape, hfl']; rfl
    rw [hred] at hf; exact ha_no.elim hf.some
  let lvls := (List.range V).map fun u => canonLevel V edges u
  let hts := (List.range V).map fun u => compHeight V edges u
  let intEdges := bwdIntEdges edges lvls hts
  let intRep := repList V intEdges
  let accs := bwdAccs v V edges lvls hts intRep
  let vPairs := bwdVPairs V edges lvls hts intRep
  let repV := repList (2 * V) vPairs
  let forcedRels := (List.range (2 * V)).map fun cV =>
    bwdForcedRelAt v V lvls hts intRep repV accs cV
  let uPairs := bwdUPairs v V edges lvls hts intRep repV accs
  let repU := repList VU uPairs
  have hvalid : bwdValid v V lvls hts intRep repV forcedRels accs = true := by
    by_contra hfl
    have hfl' : bwdValid v V lvls hts intRep repV forcedRels accs = false :=
      Bool.eq_false_iff.mpr hfl
    have hred : bwdReduce v a_no G = a_no := by
      change (if !digraphVocab.checkShape G || !checkLeveling V edges then a_no
        else if !bwdValid v V lvls hts intRep repV forcedRels accs then a_no else _) = a_no
      rw [hshape, hck, hfl']; rfl
    rw [hred] at hf; exact ha_no.elim hf.some
  have hred : bwdReduce v a_no G =
      (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU)) := by
    change (if !digraphVocab.checkShape G || !checkLeveling V edges then a_no
      else if !bwdValid v V lvls hts intRep repV forcedRels accs then a_no
      else (VU, (List.finRange v.count).map (bwdRelTable v V forcedRels repU))) = _
    rw [hshape, hck, hvalid]; rfl
  rw [hred] at hf
  rcases hf with ⟨f⟩
  have hspec := canonLevel_spec hedges hck
  have hlvls_get : ∀ u < V, lvls.getD u 0 = canonLevel V edges u := fun u hu => by
    dsimp [lvls]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  have hhts_get : ∀ u < V, hts.getD u 0 = compHeight V edges u := fun u hu => by
    dsimp [hts]; rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  rcases intEdges_prop hedges hck with ⟨hint_mem, hint_rep_is⟩
  have hrepU_lt : ∀ (i : Fin v.count) (cV : ℕ), cV < 2 * V → ∀ j : Fin (v.arity i),
      repU.getD (V + cV * N + (pairIndex v i j).val) VU < VU := fun i cV hcV j => by
    have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV
    have hlt : V + cV * N + (pairIndex v i j).val < VU := by
      have := (pairIndex v i j).isLt; dsimp [VU]; nlinarith
    exact repList_getD_lt hlt
  let rB_of (cV : ℕ) : PosRel v B :=
    if hcV : cV < 2 * V then
      if hfr : forcedRels.getD cV v.count < v.count then
        let i : Fin v.count := ⟨forcedRels.getD cV v.count, hfr⟩
        if hpos : 1 ≤ v.arity i then
          ⟨i, ⟨fun j => f ⟨repU.getD (V + cV * N + (pairIndex v i j).val) VU,
            hrepU_lt i cV hcV j⟩, hpos, by
            have hrelX : (v.decode (VU, (List.finRange v.count).map
                (bwdRelTable v V forcedRels repU))).RelMap (v.symbol i).2
                (fun j => ⟨repU.getD (V + cV * N + (pairIndex v i j).val) VU,
                  hrepU_lt i cV hcV j⟩) :=
              (relMap_decode_bwdReduce v V forcedRels repU hrepU_lt i _).mpr
                ⟨hpos, cV, hcV, rfl, fun _ => rfl⟩
            let _ : L.Structure (Fin (VU, (List.finRange v.count).map
                (bwdRelTable v V forcedRels repU)).1) := v.decode _
            exact f.map_rel (v.symbol i).2 _ hrelX⟩⟩
        else hPosB.some
      else hPosB.some
    else hPosB.some
  have hvalid_unpack :
      (∀ r < V, bwdIsIntRep V lvls hts intRep r = true → 1 ≤ (accs.getD r []).length) ∧
      (∀ r < V, bwdIsIntRep V lvls hts intRep r = true → (accs.getD r []).length = 1 →
        forcedRels.getD (repV.getD (V + r) (2 * V)) v.count =
          bwdRelOfPair v ((accs.getD r []).headD 0)) := by
    have hvalid' : ((List.range V).all (fun r =>
        !bwdIsIntRep V lvls hts intRep r || decide (1 ≤ (accs.getD r []).length)) &&
      (List.range V).all (fun r =>
        !bwdIsIntRep V lvls hts intRep r || !decide ((accs.getD r []).length = 1) ||
        decide (forcedRels.getD (repV.getD (V + r) (2 * V)) v.count =
          bwdRelOfPair v ((accs.getD r []).headD 0)))) = true := hvalid
    clear hvalid; rename' hvalid' => hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hvalid
    refine ⟨fun r hr his => ?_, fun r hr his hlen1 => ?_⟩
    · rcases hvalid.1 r hr with hfl | hge
      · rw [his] at hfl; simp at hfl
      · exact hge
    · rcases hvalid.2 r hr with (hfl | hne1) | hEq
      · rw [his] at hfl; simp at hfl
      · exact (hne1 hlen1).elim
      · exact hEq
  have hacc_eq_at : ∀ r < V, bwdIsIntRep V lvls hts intRep r = true →
      accs.getD r [] = bwdAcc v V edges (bwdKindVec V edges lvls hts intRep r) := by
    intro r hr his
    change ((List.range V).map fun r => if bwdIsIntRep V lvls hts intRep r then
      bwdAcc v V edges (bwdKindVec V edges lvls hts intRep r) else []).getD r [] = _
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
    simp [his]
  have hVU_eq : VU = V + 2 * V * N + V := by dsimp [VU]; ring
  have hcomp_map : ∀ r (hr : r < V) (his : bwdIsIntRep V lvls hts intRep r = true),
      let cV := repV.getD (V + r) (2 * V)
      let kind := bwdKindVec V edges lvls hts intRep r
      ∃ g : ℕ → DigraphVertex v B,
        (∀ u (hu : u < V), kind.getD u 6 = 0 →
          g u = .dom (f ⟨repU.getD u VU, repList_getD_lt (by omega)⟩)) ∧
        (∀ u < V, kind.getD u 6 = 5 → g u = .rel (rB_of cV)) ∧
        (∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 →
          DigraphEdge (g e.1) (g e.2)) := by
    intro r hr his cV kind
    have hkp := bwdKind_props hedges hck r
    have hacc_eq := hacc_eq_at r hr his
    have hlen_pos := hvalid_unpack.1 r hr his
    have hcV_lt : cV < 2 * V := repList_getD_lt (by omega)
    by_cases hlen1 : (accs.getD r []).length = 1
    · cases hlist : accs.getD r [] with
      | nil => rw [hlist] at hlen1; simp at hlen1
      | cons c t =>
        rw [hlist] at hlen1
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
        subst ht
        have hc_mem : c ∈ bwdAcc v V edges kind := by
          rw [← hacc_eq, hlist]; exact List.mem_cons_self
        rcases (mem_bwdAcc_iff v V edges kind c).mp hc_mem with ⟨hc_lt, hacc_c⟩
        rcases pairIndex_surjective v ⟨c, hc_lt⟩ with ⟨i, j, hpi⟩
        have hc_eq : c = (pairIndex v i j).val := congrArg Fin.val hpi.symm
        have hpos_i : 1 ≤ v.arity i := by have := j.isLt; omega
        have hfcV : forcedRels.getD cV v.count = i.val := by
          have hv2 := hvalid_unpack.2 r hr his (by rw [hlist]; rfl)
          rw [hlist] at hv2; simp only [List.headD] at hv2
          rw [hv2, hc_eq, bwdRelOfPair_pairIndex]
        have hfr_lt : forcedRels.getD cV v.count < v.count := by rw [hfcV]; exact i.isLt
        have hi_eq : (⟨forcedRels.getD cV v.count, hfr_lt⟩ : Fin v.count) = i := Fin.ext hfcV
        have hpos_fr : 1 ≤ v.arity ⟨forcedRels.getD cV v.count, hfr_lt⟩ := by
          rw [hi_eq]; exact hpos_i
        have hrB_eq : (rB_of cV).1 = i := by
          simp only [rB_of, hcV_lt, hfr_lt, hpos_fr, ↓reduceDIte]; exact hi_eq
        let j' : Fin (v.arity (rB_of cV).1) := Fin.cast (congrArg v.arity hrB_eq.symm) j
        have hrB_coord : (rB_of cV).2.1 j' =
            f ⟨repU.getD (V + cV * N + c) VU, by
              have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV_lt
              exact repList_getD_lt (by dsimp [VU]; nlinarith)⟩ := by
          have hcast_fn : ∀ (rB : PosRel v B) (i₁ : Fin v.count) (hi₁ : i₁ = i)
              (h1 : 1 ≤ v.arity i₁)
              (h2 : ∀ j0, repU.getD (V + cV * N + (pairIndex v i₁ j0).val) VU < VU)
              (hrel : RelMap (v.symbol i₁).2
                (fun j0 => f ⟨repU.getD (V + cV * N + (pairIndex v i₁ j0).val) VU, h2 j0⟩))
              (hrB_eq' : rB.1 = i)
              (heq : rB = ⟨i₁, ⟨fun j0 =>
                f ⟨repU.getD (V + cV * N + (pairIndex v i₁ j0).val) VU, h2 j0⟩, h1, hrel⟩⟩),
              rB.2.1 (Fin.cast (congrArg v.arity hrB_eq'.symm) j) =
              f ⟨repU.getD (V + cV * N + c) VU, by
                have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV_lt
                exact repList_getD_lt (by dsimp [VU]; nlinarith)⟩ := by
            rintro _ _ rfl h1 h2 _ _ rfl; dsimp; congr 1; apply Fin.ext; dsimp; rw [hc_eq]
          have hrel0 : (v.decode (VU, (List.finRange v.count).map
                (bwdRelTable v V forcedRels repU))).RelMap
              (v.symbol ⟨forcedRels.getD cV v.count, hfr_lt⟩).2
              (fun j0 => ⟨repU.getD (V + cV * N +
                (pairIndex v ⟨forcedRels.getD cV v.count, hfr_lt⟩ j0).val) VU,
                hrepU_lt _ cV hcV_lt j0⟩) :=
            (relMap_decode_bwdReduce v V forcedRels repU hrepU_lt _ _).mpr
              ⟨hpos_fr, cV, hcV_lt, rfl, fun _ => rfl⟩
          let _ : L.Structure (Fin (VU, (List.finRange v.count).map
              (bwdRelTable v V forcedRels repU)).1) := v.decode _
          exact hcast_fn (rB_of cV) ⟨forcedRels.getD cV v.count, hfr_lt⟩ hi_eq hpos_fr
            (hrepU_lt _ cV hcV_lt) (f.map_rel _ _ hrel0) hrB_eq (by
              unfold rB_of; simp only [hcV_lt, hfr_lt, hpos_fr, ↓reduceDIte])
        have hps := pathAccepts_sound hedges hkp.2.1 hacc_c
        let hPath := pathHomFun (gadgetPath N ⟨c, hc_lt⟩) V edges kind
        refine ⟨fun u => pVert (rB_of cV) j' (hPath u), fun u hu hk0 => ?_,
          fun u hu hk5 => ?_, fun e he hk1 hk2 => ?_⟩
        · dsimp only [hPath, N, kind, intRep, intEdges, lvls, hts]
          rw [hps.2.1 u hu hk0, pVert_zero, hrB_coord]
          have hne : kind.getD u 6 ≠ 6 := by omega
          have hl0 : canonLevel V edges u = 0 := by rw [← (hkp.1 u hu hne).1, hk0]
          rcases (hkp.2.2.1 u hu hne).2.1 hl0 with ⟨e, he, rfl, hir⟩
          have hht5 := (hkp.1 e.1 hu hne).2
          have hl1 : canonLevel V edges e.2 = 1 := by have := hspec.2.1 e he; omega
          have he_mem : (e.1, V + cV * N + c) ∈ uPairs := by
            refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by
              simp only [decide_eq_true_eq]
              rw [hhts_get e.1 hu, hlvls_get e.1 hu, hlvls_get e.2 (hedges e he).2]
              exact ⟨hht5, hl0, hl1⟩⟩, ?_⟩
            dsimp only; rw [hir, hlist]
            rfl
          have hrep_eq := (repList_getD_eq_iff (V := VU) (pairs := uPairs)
            (by omega) (by
              have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV_lt
              dsimp [VU]; nlinarith)).mpr
            (Relation.EqvGen.rel _ _ ⟨by omega, by
              have hmul : (cV + 1) * N ≤ 2 * V * N := Nat.mul_le_mul_right N hcV_lt
              dsimp [VU]; nlinarith, Or.inl he_mem⟩)
          congr 2; apply Fin.ext; exact hrep_eq.symm
        · dsimp only [hPath, N, kind, intRep, intEdges, lvls, hts]
          rw [hps.2.2.1 u hu hk5, gadgetPath_len, pVert_last]
        · have hpedge := hps.2.2.2 e he hk1 hk2
          have hle1 : hPath e.1 ≤ 10 * N + 17 := by
            rw [← gadgetPath_len N ⟨c, hc_lt⟩]; exact (hps.1 e.1 (hedges e he).1 hk1).1
          have hle2 : hPath e.2 ≤ 10 * N + 17 := by
            rw [← gadgetPath_len N ⟨c, hc_lt⟩]; exact (hps.1 e.2 (hedges e he).2 hk2).1
          have hpeq : pairIndex v (rB_of cV).1 j' = ⟨c, hc_lt⟩ := by
            have : ∀ (i₁ : Fin v.count) (hi₁ : i₁ = i),
                pairIndex v i₁ (Fin.cast (congrArg v.arity hi₁.symm) j) = ⟨c, hc_lt⟩ := by
              rintro _ rfl; exact hpi
            exact this _ hrB_eq
          exact Or.inl ⟨rB_of cV, j', hPath e.1, hPath e.2, hle1, hle2, by rw [hpeq]; exact hpedge,
            rfl, rfl⟩
    · cases hlist : accs.getD r [] with
      | nil => rw [hlist] at hlen_pos; simp at hlen_pos
      | cons c₁ rest =>
        cases rest with
        | nil => rw [hlist] at hlen1; simp at hlen1
        | cons c₂ t =>
          have hpw := bwdAcc_pairwise v V edges kind
          rw [← hacc_eq, hlist] at hpw
          have hlt12 : c₁ < c₂ := (List.pairwise_cons.mp hpw).1 c₂ List.mem_cons_self
          have hm1 : c₁ ∈ bwdAcc v V edges kind := by
            rw [← hacc_eq, hlist]; exact List.mem_cons_self
          have hm2 : c₂ ∈ bwdAcc v V edges kind := by
            rw [← hacc_eq, hlist]; exact List.mem_cons_of_mem _ List.mem_cons_self
          rcases (mem_bwdAcc_iff v V edges kind c₁).mp hm1 with ⟨hc1, hacc1⟩
          rcases (mem_bwdAcc_iff v V edges kind c₂).mp hm2 with ⟨hc2, hacc2⟩
          let q : QPair v := ⟨⟨c₁, hc1⟩, ⟨c₂, hc2⟩, hlt12⟩
          have hps1 := pathAccepts_sound hedges hkp.2.1 hacc1
          have hps2 := pathAccepts_sound hedges hkp.2.1 hacc2
          let h1 := pathHomFun (gadgetPath N ⟨c₁, hc1⟩) V edges kind
          let h2 := pathHomFun (gadgetPath N ⟨c₂, hc2⟩) V edges kind
          let aB_r : B := f ⟨repU.getD (V + 2 * V * N + r) VU,
            repList_getD_lt (by omega)⟩
          have hh1_le : ∀ u < V, kind.getD u 6 ≠ 6 → h1 u ≤ 10 * N + 17 := fun u hu hku => by
            rw [← gadgetPath_len N ⟨c₁, hc1⟩]; exact (hps1.1 u hu hku).1
          have hh2_le : ∀ u < V, kind.getD u 6 ≠ 6 → h2 u ≤ 10 * N + 17 := fun u hu hku => by
            rw [← gadgetPath_len N ⟨c₂, hc2⟩]; exact (hps2.1 u hu hku).1
          have hhlvl : ∀ u < V, kind.getD u 6 ≠ 6 →
              (gadgetPath N q.fst).lvl (h1 u) = (gadgetPath N q.snd).lvl (h2 u) :=
            fun u hu hku => (hps1.1 u hu hku).2.trans (hps2.1 u hu hku).2.symm
          refine ⟨fun u => if hu : u < V then
              if hku : kind.getD u 6 ≠ 6 then
                qVert aB_r (rB_of cV) q (h1 u) (h2 u) (hh1_le u hu hku) (hh2_le u hu hku)
                  (hhlvl u hu hku)
              else .dom aB_r else .dom aB_r,
            fun u hu hk0 => ?_, fun u hu hk5 => ?_, fun e he hk1 hk2 => ?_⟩
          · have hku : kind.getD u 6 ≠ 6 := by rw [hk0]; decide
            simp only [hu, eq_true hku, ↓reduceDIte]
            have hh0 : h1 u = 0 := hps1.2.1 u hu hk0
            simp only [hh0, qVert_zero]
            have hl0 : canonLevel V edges u = 0 := by rw [← (hkp.1 u hu hku).1, hk0]
            rcases (hkp.2.2.1 u hu hku).2.1 hl0 with ⟨e, he, rfl, hir⟩
            have hht5 := (hkp.1 e.1 hu hku).2
            have hl1 : canonLevel V edges e.2 = 1 := by have := hspec.2.1 e he; omega
            have he_mem : (e.1, V + 2 * V * N + r) ∈ uPairs := by
              refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by
                simp only [decide_eq_true_eq]
                rw [hhts_get e.1 hu, hlvls_get e.1 hu, hlvls_get e.2 (hedges e he).2]
                exact ⟨hht5, hl0, hl1⟩⟩, ?_⟩
              have hne1 : ¬ (t.length + 1 + 1 = 1) := by omega
              dsimp only; rw [hir, hlist]
              simp only [List.length_cons, hne1, ↓reduceIte]
              rfl
            have hrep_eq := (repList_getD_eq_iff (V := VU) (pairs := uPairs)
              (by omega) (by omega)).mpr
              (Relation.EqvGen.rel _ _ ⟨by omega, by omega, Or.inl he_mem⟩)
            dsimp [aB_r]; congr 2; apply Fin.ext; exact hrep_eq.symm
          · have hku : kind.getD u 6 ≠ 6 := by rw [hk5]; decide
            simp only [hu, eq_true hku, ↓reduceDIte]
            have hhL : h1 u = 10 * numPairs v + 17 :=
              (hps1.2.2.1 u hu hk5).trans (gadgetPath_len _ _)
            simp only [hhL, qVert_last]
          · simp only [(hedges e he).1, (hedges e he).2, eq_true hk1, eq_true hk2, ↓reduceDIte]
            exact Or.inr (Or.inl ⟨aB_r, rB_of cV, q, h1 e.1, h1 e.2, h2 e.1, h2 e.2,
              hh1_le e.1 (hedges e he).1 hk1, hh1_le e.2 (hedges e he).2 hk2,
              hh2_le e.1 (hedges e he).1 hk1, hh2_le e.2 (hedges e he).2 hk2,
              hhlvl e.1 (hedges e he).1 hk1, hhlvl e.2 (hedges e he).2 hk2,
              hps1.2.2.2 e he hk1 hk2, hps2.2.2.2 e he hk1 hk2, rfl, rfl⟩)
  let compG (r : ℕ) : ℕ → DigraphVertex v B :=
    if h : r < V ∧ bwdIsIntRep V lvls hts intRep r = true then
      Classical.choose (hcomp_map r h.1 h.2)
    else fun _ => .rel hPosB.some
  have hcompG_spec : ∀ r (hr : r < V) (his : bwdIsIntRep V lvls hts intRep r = true),
      (∀ u (hu : u < V), (bwdKindVec V edges lvls hts intRep r).getD u 6 = 0 →
        compG r u = .dom (f ⟨repU.getD u VU, repList_getD_lt (by omega)⟩)) ∧
      (∀ u < V, (bwdKindVec V edges lvls hts intRep r).getD u 6 = 5 →
        compG r u = .rel (rB_of (repV.getD (V + r) (2 * V)))) ∧
      (∀ e ∈ edges, (bwdKindVec V edges lvls hts intRep r).getD e.1 6 ≠ 6 →
        (bwdKindVec V edges lvls hts intRep r).getD e.2 6 ≠ 6 →
        DigraphEdge (compG r e.1) (compG r e.2)) := fun r hr his => by
    simp only [compG, hr, his, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hcomp_map r hr his)
  let hFun (u : Fin V) : DigraphVertex v B :=
    if h5 : compHeight V edges u.val = 5 then
      if hl0 : canonLevel V edges u.val = 0 then
        .dom (f ⟨repU.getD u.val VU, repList_getD_lt (by omega)⟩)
      else if hl5 : canonLevel V edges u.val = 5 then
        .rel (rB_of (repV.getD u.val (2 * V)))
      else compG (intRep.getD u.val V) u.val
    else .p4 ⟨canonLevel V edges u.val, by
      have h1 := hspec.2.2.1 u.val u.isLt; have h2 := hspec.2.2.2.1 u.val u.isLt; omega⟩
  let _ : digraphLang.Structure (Fin G.1) := digraphVocab.decode G
  refine ⟨⟨hFun, fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩⟩
  cases n with
  | zero => exact PEmpty.elim r
  | succ n =>
    cases n with
    | zero => exact PEmpty.elim r
    | succ n =>
      cases n with
      | succ n => exact PEmpty.elim r
      | zero =>
        cases r
        have he : ((x 0).val, (x 1).val) ∈ edges := (mem_extractDigraphEdges_iff x).mpr hrel
        have hstep := hspec.2.1 _ he
        have hht_eq := hspec.2.2.2.2.1 (x 0).val (x 1).val (x 0).isLt (x 1).isLt
          (Relation.EqvGen.rel _ _ ⟨(x 0).isLt, (x 1).isLt, Or.inl he⟩)
        dsimp only at hstep
        change DigraphEdge (hFun (x 0)) (hFun (x 1))
        by_cases h5 : compHeight V edges (x 0).val = 5
        · have h5' : compHeight V edges (x 1).val = 5 := hht_eq.symm.trans h5
          by_cases hl0 : canonLevel V edges (x 0).val = 0
          · have hl1 : canonLevel V edges (x 1).val = 1 := by omega
            let r0 := intRep.getD (x 1).val V
            have hr0_lt : r0 < V := repList_getD_lt (x 1).isLt
            have hr0_is : bwdIsIntRep V lvls hts intRep r0 = true :=
              hint_rep_is (x 1).val (x 1).isLt h5' (by omega) (by omega)
            have hkp := bwdKind_props hedges hck r0
            have hk0 : (bwdKindVec V edges lvls hts intRep r0).getD (x 0).val 6 = 0 :=
              hkp.2.2.2.2.1 _ he h5 hl0 rfl
            have hk1 : (bwdKindVec V edges lvls hts intRep r0).getD (x 1).val 6 = 1 :=
              (hkp.2.2.2.1 (x 1).val (x 1).isLt h5' (by omega) (by omega) rfl).trans hl1
            have hsp := hcompG_spec r0 hr0_lt hr0_is
            have hl1_0 : canonLevel V edges (x 1).val ≠ 0 := by omega
            have hl1_5 : canonLevel V edges (x 1).val ≠ 5 := by omega
            have hx0 : hFun (x 0) = compG r0 (x 0).val := by
              rw [hsp.1 (x 0).val (x 0).isLt hk0]; simp only [hFun, h5, hl0, ↓reduceDIte]
            have hx1 : hFun (x 1) = compG r0 (x 1).val := by
              simp only [hFun, h5', hl1_0, hl1_5, ↓reduceDIte, r0]
            rw [hx0, hx1]; exact hsp.2.2 _ he (by rw [hk0]; decide) (by rw [hk1]; decide)
          · by_cases hl4 : canonLevel V edges (x 0).val = 4
            · have hl5 : canonLevel V edges (x 1).val = 5 := by omega
              let r0 := intRep.getD (x 0).val V
              have hr0_lt : r0 < V := repList_getD_lt (x 0).isLt
              have hr0_is : bwdIsIntRep V lvls hts intRep r0 = true :=
                hint_rep_is (x 0).val (x 0).isLt h5 (by omega) (by omega)
              have hkp := bwdKind_props hedges hck r0
              have hk0 : (bwdKindVec V edges lvls hts intRep r0).getD (x 0).val 6 = 4 :=
                (hkp.2.2.2.1 (x 0).val (x 0).isLt h5 (by omega) (by omega) rfl).trans hl4
              have hk1 : (bwdKindVec V edges lvls hts intRep r0).getD (x 1).val 6 = 5 :=
                hkp.2.2.2.2.2 _ he h5 hl5 rfl
              have hsp := hcompG_spec r0 hr0_lt hr0_is
              have hv_mem : (V + r0, (x 1).val) ∈ vPairs := by
                exact List.mem_map.mpr ⟨((x 0).val, (x 1).val), List.mem_filter.mpr ⟨he, by
                  simp only [decide_eq_true_eq]
                  rw [hhts_get _ (x 0).isLt, hlvls_get _ (x 0).isLt, hlvls_get _ (x 1).isLt]
                  exact ⟨h5, hl4, hl5⟩⟩, rfl⟩
              have hrepV_eq : repV.getD (x 1).val (2 * V) = repV.getD (V + r0) (2 * V) :=
                (repList_getD_eq_iff (V := 2 * V) (pairs := vPairs) (by omega) (by omega)).mpr
                  (Relation.EqvGen.rel _ _ ⟨by omega, by omega, Or.inr hv_mem⟩)
              have hl0_5 : canonLevel V edges (x 0).val ≠ 5 := by omega
              have hl1_0 : canonLevel V edges (x 1).val ≠ 0 := by omega
              have hx0 : hFun (x 0) = compG r0 (x 0).val := by
                simp only [hFun, h5, hl0, hl0_5, ↓reduceDIte, r0]
              have hx1 : hFun (x 1) = compG r0 (x 1).val := by
                have hFun1 : hFun (x 1) = .rel (rB_of (repV.getD (x 1).val (2 * V))) := by
                  dsimp only [hFun]
                  simp only [h5', hl5, show ¬ (5 = 0) by omega, ↓reduceDIte]
                rw [hFun1, hsp.2.1 (x 1).val (x 1).isLt hk1, hrepV_eq]
              rw [hx0, hx1]; exact hsp.2.2 _ he (by rw [hk0]; decide) (by rw [hk1]; decide)
            · have hl_mid0 : 1 ≤ canonLevel V edges (x 0).val ∧
                  canonLevel V edges (x 0).val ≤ 3 := by
                have := hspec.1 (x 1).val (x 1).isLt; omega
              have hl_mid1 : 1 ≤ canonLevel V edges (x 1).val ∧
                  canonLevel V edges (x 1).val ≤ 4 := by omega
              have he_int : ((x 0).val, (x 1).val) ∈ intEdges := by
                refine List.mem_filter.mpr ⟨he, by
                  simp only [decide_eq_true_eq]
                  rw [hhts_get _ (x 0).isLt, hlvls_get _ (x 0).isLt, hlvls_get _ (x 1).isLt]
                  omega⟩
              have hir_eq : intRep.getD (x 0).val V = intRep.getD (x 1).val V :=
                (repList_getD_eq_iff (x 0).isLt (x 1).isLt).mpr
                  (Relation.EqvGen.rel _ _ ⟨(x 0).isLt, (x 1).isLt, Or.inl he_int⟩)
              let r0 := intRep.getD (x 0).val V
              have hr0_lt : r0 < V := repList_getD_lt (x 0).isLt
              have hr0_is : bwdIsIntRep V lvls hts intRep r0 = true :=
                hint_rep_is (x 0).val (x 0).isLt h5 (by omega) (by omega)
              have hkp := bwdKind_props hedges hck r0
              have hk0 : (bwdKindVec V edges lvls hts intRep r0).getD (x 0).val 6 =
                  canonLevel V edges (x 0).val :=
                hkp.2.2.2.1 (x 0).val (x 0).isLt h5 (by omega) (by omega) rfl
              have hk1 : (bwdKindVec V edges lvls hts intRep r0).getD (x 1).val 6 =
                  canonLevel V edges (x 1).val :=
                hkp.2.2.2.1 (x 1).val (x 1).isLt h5' (by omega) (by omega) hir_eq.symm
              have hsp := hcompG_spec r0 hr0_lt hr0_is
              have hl0_5 : canonLevel V edges (x 0).val ≠ 5 := by omega
              have hl1_0 : canonLevel V edges (x 1).val ≠ 0 := by omega
              have hl1_5 : canonLevel V edges (x 1).val ≠ 5 := by omega
              have hx0 : hFun (x 0) = compG r0 (x 0).val := by
                simp only [hFun, h5, hl0, hl0_5, ↓reduceDIte, r0]
              have hx1 : hFun (x 1) = compG r0 (x 1).val := by
                simp only [hFun, h5', hl1_0, hl1_5, ↓reduceDIte, r0, ← hir_eq]
              rw [hx0, hx1]; exact hsp.2.2 _ he (by rw [hk0]; omega) (by rw [hk1]; omega)
        · have h5' : compHeight V edges (x 1).val ≠ 5 := fun h => h5 (hht_eq.trans h)
          simp only [hFun, h5, h5', ↓reduceDIte]
          have hl0_lt : canonLevel V edges (x 0).val < 4 := by
            have := hspec.2.2.1 (x 1).val (x 1).isLt
            have := hspec.2.2.2.1 (x 1).val (x 1).isLt; omega
          exact Or.inr (Or.inr ⟨⟨canonLevel V edges (x 0).val, hl0_lt⟩, rfl,
            by congr 1; apply Fin.ext; dsimp [Fin.succ]; omega⟩)

/-! ### Polynomial-time computability of `bwdReduce` -/

private theorem poly_nat_le {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
  (unary_lt.comp (hf.prod (unary_add' hg (const 1)))).of_enc_eq fun _ => by simp

private theorem poly_nat_eq {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  (bool_and' (poly_nat_le hf hg) (poly_nat_le hg hf)).of_enc_eq fun x => by
    by_cases h : f x = g x
    · simp [h]
    · simp [h]; omega

private theorem poly_getD_var {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {i d : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encUnary :=
  (ite' (unary_lt.comp (hi.prod ((length_list encUnary).comp hl)))
    (listGetDWithInput hl hi 0) hd).of_enc_eq fun _ =>
      congrArg encUnary (getD_nat_eq_ite _ _ _)

private theorem poly_sumConst {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → ℕ}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encUnary) :
    ComputableInPolyTime (fun x => (l.map (f x)).sum) encIn encUnary := by
  induction l with
  | nil => exact (const 0).of_enc_eq fun _ => rfl
  | cons a t ih =>
    have ha := hf a List.mem_cons_self
    have ht := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact (unary_add' ha ht).of_enc_eq fun _ => by simp

private theorem computableInPolyTime_bwdRelOfPair {L : FirstOrder.Language.{0, 0}}
    (v : Vocabulary L) :
    ComputableInPolyTime (bwdRelOfPair v) encUnary encUnary := by
  have hmap : ComputableInPolyTime (fun c : ℕ =>
      ((List.finRange v.count).map fun i =>
        if pairOffset v i.val ≤ c ∧ c < pairOffset v i.val + v.arity i then [i.val] else []
      ).flatten) encUnary (encList encUnary) :=
    (flatten encUnary).comp (mapConst (List.finRange v.count) fun i _ =>
      (ite' (bool_and' (poly_nat_le (const (pairOffset v i.val)) id')
        (unary_lt.comp (id'.prod (const (pairOffset v i.val + v.arity i)))))
        (const (encOut := encList encUnary) [i.val])
        (const (encOut := encList encUnary) [])).of_enc_eq fun _ => by
          simp [decide_eq_true_eq])
  exact ((headD (encA := encUnary) v.count).comp hmap).of_enc_eq fun _ => by
    rfl

private theorem computableInPolyTime_bwdAcc {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => bwdAcc v p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
      (encList encUnary) := by
  exact ((flatten encUnary).comp (mapConst (List.finRange (numPairs v)) fun c _ =>
    ite' (computableInPolyTime_pathAccepts (gadgetPath (numPairs v) c))
      (const [c.val]) (const []))).of_enc_eq fun _ => rfl

private theorem poly_bwdIsIntRep :
    ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
        bwdIsIntRep q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encList encUnary))) encUnary)
      encBool := by
  let encL := encList encUnary
  let encP := encPair (encPair encUnary encL) (encPair encL encL)
  have hV : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.1.1.1)
      (encPair encP encUnary) encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.1.1.2)
      (encPair encP encUnary) encL := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hH : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.1.2.1)
      (encPair encP encUnary) encL := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hR : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.1.2.2)
      (encPair encP encUnary) encL := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hX : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => q.2)
      (encPair encP encUnary) encUnary := snd _ _
  exact (bool_and' (bool_and' (bool_and'
      (poly_nat_eq (listGetDWithInput hH hX 0) (const 5))
      (poly_nat_le (const 1) (listGetDWithInput hL hX 0)))
      (poly_nat_le (listGetDWithInput hL hX 0) (const 4)))
    (poly_nat_eq (poly_getD_var hR hX hV) hX)).of_enc_eq fun _ => by
      congr 1; change decide _ = _; simp [Bool.decide_and, Bool.and_assoc]

private theorem poly_bwdIntEdges :
    ComputableInPolyTime
      (fun s : List (ℕ × ℕ) × (List ℕ × List ℕ) => bwdIntEdges s.1 s.2.1 s.2.2)
      (encPair (encList (encPair encUnary encUnary))
        (encPair (encList encUnary) (encList encUnary)))
      (encList (encPair encUnary encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  let encL := encList encUnary
  let encP := encPair encE (encPair encL encL)
  have hE : ComputableInPolyTime (fun s : List (ℕ × ℕ) × (List ℕ × List ℕ) => s.1) encP encE :=
    fst _ _
  have hL : ComputableInPolyTime (fun s : List (ℕ × ℕ) × (List ℕ × List ℕ) => s.2.1) encP encL :=
    (fst _ _).comp (snd _ _)
  have hH : ComputableInPolyTime (fun s : List (ℕ × ℕ) × (List ℕ × List ℕ) => s.2.2) encP encL :=
    (snd _ _).comp (snd _ _)
  have hpred := bool_and'
    (bool_and'
      (poly_nat_eq (listGetDWithInput (hH.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0) (const 5))
      (poly_nat_le (const 1) (listGetDWithInput (hL.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0)))
    (poly_nat_le (listGetDWithInput (hL.comp (fst _ _)) ((snd _ _).comp (snd _ _)) 0) (const 4))
  exact (filterWith hpred id' hE).of_enc_eq fun _ => by
    congr 1; change List.filter _ _ = List.filter _ _
    congr 1; funext _; simp [Bool.decide_and, Bool.and_assoc]

private theorem poly_bwdKindVec :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × ((List ℕ × List ℕ) × List ℕ)) × ℕ =>
        bwdKindVec q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary))) encUnary)
      (encList encUnary) := by
  let encE := encList (encPair encUnary encUnary)
  let encL := encList encUnary
  let encQ := encPair (encPair (encPair encUnary encE) (encPair (encPair encL encL) encL)) encUnary
  let encQW := encPair encQ encUnary
  have hV : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.1) encQW encUnary :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hE : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.2) encQW encE :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hL : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2.1.1) encQW encL :=
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hH : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2.1.2) encQW encL :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hR : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.2.2) encQW encL :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hRad : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encQW encUnary :=
    (snd _ _).comp (fst _ _)
  have hW : ComputableInPolyTime (fun p : _ × ℕ => p.2) encQW encUnary := snd _ _
  have hLw := listGetDWithInput hL hW 0
  have hHw := listGetDWithInput hH hW 0
  have hRw := poly_getD_var hR hW hV
  have hany0 := anyWith (bool_and'
      (poly_nat_eq ((fst _ _).comp (snd _ _)) (hW.comp (fst _ _)))
      (poly_nat_eq (poly_getD_var (hR.comp (fst _ _)) ((snd _ _).comp (snd _ _))
        (hV.comp (fst _ _))) (hRad.comp (fst _ _)))) id' hE
  have hany5 := anyWith (bool_and'
      (poly_nat_eq ((snd _ _).comp (snd _ _)) (hW.comp (fst _ _)))
      (poly_nat_eq (poly_getD_var (hR.comp (fst _ _)) ((fst _ _).comp (snd _ _))
        (hV.comp (fst _ _))) (hRad.comp (fst _ _)))) id' hE
  have hbody := (ite' (poly_nat_eq hHw (const 5))
    (ite' (bool_and' (poly_nat_le (const 1) hLw) (poly_nat_le hLw (const 4)))
      (ite' (poly_nat_eq hRw hRad) hLw (const 6))
      (ite' (poly_nat_eq hLw (const 0)) (ite' hany0 (const 0) (const 6))
        (ite' hany5 (const 5) (const 6))))
    (const 6))
  have hV0 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encQ encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  exact (mapWith hbody id' (unary_range' hV0)).of_enc_eq fun q => congrArg (encList encUnary) <|
    List.map_congr_left fun w _ => by
      dsimp only [Function.comp_def]
      have h0 : (q.1.1.2.any fun e => decide (e.1 = w ∧ q.1.2.2.getD e.2 q.1.1.1 = q.2)) =
          (q.1.1.2.any fun a => decide (a.1 = w) && decide (q.1.2.2.getD a.2 q.1.1.1 = q.2)) := by
        congr 1
      have h5 : (q.1.1.2.any fun e => decide (e.2 = w ∧ q.1.2.2.getD e.1 q.1.1.1 = q.2)) =
          (q.1.1.2.any fun a => decide (a.2 = w) && decide (q.1.2.2.getD a.1 q.1.1.1 = q.2)) := by
        congr 1
      rw [h0, h5]; simp

private theorem poly_bwdAccs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun s : (ℕ × List (ℕ × ℕ)) × ((List ℕ × List ℕ) × List ℕ) =>
        bwdAccs v s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary)))
      (encList (encList encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  let encL := encList encUnary
  let encS := encPair (encPair encUnary encE) (encPair (encPair encL encL) encL)
  have hV : ComputableInPolyTime (fun s : _ × _ => s.1.1) encS encUnary := (fst _ _).comp (fst _ _)
  have hE : ComputableInPolyTime (fun s : _ × _ => s.1.2) encS encE := (snd _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun s : _ × _ => s.2.1.1) encS encL :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hH : ComputableInPolyTime (fun s : _ × _ => s.2.1.2) encS encL :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hR : ComputableInPolyTime (fun s : _ × _ => s.2.2) encS encL := (snd _ _).comp (snd _ _)
  have his := poly_bwdIsIntRep.comp
    ((((hV.comp (fst _ _)).prod (hL.comp (fst _ _))).prod
      ((hH.comp (fst _ _)).prod (hR.comp (fst _ _)))).prod (snd _ _))
  have hbody := ite' his
    ((computableInPolyTime_bwdAcc v).comp
      (((hV.comp (fst _ _)).prod (hE.comp (fst _ _))).prod poly_bwdKindVec))
    (const [])
  exact (mapWith hbody id' (unary_range' hV)).of_enc_eq fun _ => rfl

private theorem poly_bwdVPairs :
    ComputableInPolyTime
      (fun s : (ℕ × List (ℕ × ℕ)) × ((List ℕ × List ℕ) × List ℕ) =>
        bwdVPairs s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary)))
      (encList (encPair encUnary encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  let encL := encList encUnary
  let encS := encPair (encPair encUnary encE) (encPair (encPair encL encL) encL)
  have hV : ComputableInPolyTime (fun s : _ × _ => s.1.1) encS encUnary := (fst _ _).comp (fst _ _)
  have hE : ComputableInPolyTime (fun s : _ × _ => s.1.2) encS encE := (snd _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun s : _ × _ => s.2.1.1) encS encL :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hH : ComputableInPolyTime (fun s : _ × _ => s.2.1.2) encS encL :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hR : ComputableInPolyTime (fun s : _ × _ => s.2.2) encS encL := (snd _ _).comp (snd _ _)
  have hvPred := bool_and'
    (bool_and'
      (poly_nat_eq (listGetDWithInput (hH.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0) (const 5))
      (poly_nat_eq (listGetDWithInput (hL.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0) (const 4)))
    (poly_nat_eq (listGetDWithInput (hL.comp (fst _ _)) ((snd _ _).comp (snd _ _)) 0) (const 5))
  let encP := encPair encUnary encUnary
  have hfilt := filterWith hvPred id' hE
  have hmap := (unary_add' (hV.comp (fst encS encP))
    (poly_getD_var (hR.comp (fst encS encP)) ((fst encUnary encUnary).comp (snd encS encP))
      (hV.comp (fst encS encP)))).prod ((snd encUnary encUnary).comp (snd encS encP))
  exact (mapWith hmap id' hfilt).of_enc_eq fun _ => by
    congr 1; change List.map _ (List.filter _ _) = List.map _ (List.filter _ _)
    congr 2; funext _; simp [Bool.decide_and, Bool.and_assoc]

private theorem poly_bwdForcedRelAt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List (List ℕ))) × ℕ =>
        bwdForcedRelAt v q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encUnary) (encList (encList encUnary)))) encUnary)
      encUnary := by
  let encL := encList encUnary
  let encS := encPair (encPair (encPair encUnary encL) (encPair encL encL))
    (encPair encL (encList encL))
  let encQ := encPair encS encUnary
  have hP : ComputableInPolyTime (fun q : _ × ℕ => q.1.1) encQ
      (encPair (encPair encUnary encL) (encPair encL encL)) := (fst _ _).comp (fst _ _)
  have hV : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.1) encQ encUnary :=
    (fst _ _).comp ((fst _ _).comp hP)
  have hRV : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.1) encQ encL :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hAccs : ComputableInPolyTime (fun q : _ × ℕ => q.1.2.2) encQ (encList encL) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hCV : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encUnary := snd _ _
  have hhitPred := bool_and'
    (bool_and'
      (poly_bwdIsIntRep.comp ((hP.comp (fst _ _)).prod (snd _ _)))
      (poly_nat_eq
        (poly_getD_var (hRV.comp (fst _ _)) (unary_add' (hV.comp (fst _ _)) (snd _ _))
          (unary_mul' (const 2) (hV.comp (fst _ _))))
        (hCV.comp (fst _ _))))
    (poly_nat_eq
      ((length_list encUnary).comp (listGetDWithInput (hAccs.comp (fst _ _)) (snd _ _) []))
      (const 1))
  have hhits := filterWith hhitPred id' (unary_range' hV)
  exact (ite' ((listIsEmpty' encUnary).comp hhits) (const v.count)
    ((computableInPolyTime_bwdRelOfPair v).comp
      (listHeadDWithInput (listGetDWithInput hAccs (listHeadDWithInput hhits (const 0)) [])
        (const 0)))).of_enc_eq fun _ => rfl

private theorem poly_bwdValid {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun s : (((ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List (List ℕ))) × List ℕ =>
        bwdValid v s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2.1 s.2 s.1.2.2)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encUnary) (encList (encList encUnary)))) (encList encUnary))
      encBool := by
  let encL := encList encUnary
  let encB := encPair (encPair encUnary encL) (encPair encL encL)
  let encS := encPair (encPair encB (encPair encL (encList encL))) encL
  have hP : ComputableInPolyTime (fun s : _ × List ℕ => s.1.1) encS encB :=
    (fst _ _).comp (fst _ _)
  have hV : ComputableInPolyTime (fun s : _ × List ℕ => s.1.1.1.1) encS encUnary :=
    (fst _ _).comp ((fst _ _).comp hP)
  have hRV : ComputableInPolyTime (fun s : _ × List ℕ => s.1.2.1) encS encL :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hAccs : ComputableInPolyTime (fun s : _ × List ℕ => s.1.2.2) encS (encList encL) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hFR : ComputableInPolyTime (fun s : _ × List ℕ => s.2) encS encL := snd _ _
  have hall1 := allWith
    (bool_or' (bool_not.comp (poly_bwdIsIntRep.comp ((hP.comp (fst _ _)).prod (snd _ _))))
      (poly_nat_le (const 1)
        ((length_list encUnary).comp (listGetDWithInput (hAccs.comp (fst _ _)) (snd _ _) []))))
    id' (unary_range' hV)
  have hall2 := allWith (bool_or'
      (bool_or' (bool_not.comp (poly_bwdIsIntRep.comp ((hP.comp (fst _ _)).prod (snd _ _))))
        (bool_not.comp (poly_nat_eq
          ((length_list encUnary).comp (listGetDWithInput (hAccs.comp (fst _ _)) (snd _ _) []))
          (const 1))))
      (poly_nat_eq
        (listGetDWithInput (hFR.comp (fst _ _))
          (poly_getD_var (hRV.comp (fst _ _)) (unary_add' (hV.comp (fst _ _)) (snd _ _))
            (unary_mul' (const 2) (hV.comp (fst _ _)))) v.count)
        ((computableInPolyTime_bwdRelOfPair v).comp
          (listHeadDWithInput (listGetDWithInput (hAccs.comp (fst _ _)) (snd _ _) []) (const 0)))))
    id' (unary_range' hV)
  exact (bool_and' hall1 hall2).of_enc_eq fun _ => rfl

private theorem poly_bwdUPairs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun s : ((ℕ × List (ℕ × ℕ)) × ((List ℕ × List ℕ) × List ℕ)) ×
          (List ℕ × List (List ℕ)) =>
        bwdUPairs v s.1.1.1 s.1.1.2 s.1.2.1.1 s.1.2.1.2 s.1.2.2 s.2.1 s.2.2)
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary)))
        (encPair (encList encUnary) (encList (encList encUnary))))
      (encList (encPair encUnary encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  let encL := encList encUnary
  let encS := encPair (encPair (encPair encUnary encE) (encPair (encPair encL encL) encL))
    (encPair encL (encList encL))
  have hV : ComputableInPolyTime (fun s : _ × _ => s.1.1.1) encS encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hE : ComputableInPolyTime (fun s : _ × _ => s.1.1.2) encS encE :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime (fun s : _ × _ => s.1.2.1.1) encS encL :=
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hH : ComputableInPolyTime (fun s : _ × _ => s.1.2.1.2) encS encL :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hR : ComputableInPolyTime (fun s : _ × _ => s.1.2.2) encS encL :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hRV : ComputableInPolyTime (fun s : _ × _ => s.2.1) encS encL := (fst _ _).comp (snd _ _)
  have hAccs : ComputableInPolyTime (fun s : _ × _ => s.2.2) encS (encList encL) :=
    (snd _ _).comp (snd _ _)
  have huPred := bool_and'
    (bool_and'
      (poly_nat_eq (listGetDWithInput (hH.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0) (const 5))
      (poly_nat_eq (listGetDWithInput (hL.comp (fst _ _)) ((fst _ _).comp (snd _ _)) 0) (const 0)))
    (poly_nat_eq (listGetDWithInput (hL.comp (fst _ _)) ((snd _ _).comp (snd _ _)) 0) (const 1))
  let encP := encPair encUnary encUnary
  have hfilt := filterWith huPred id' hE
  have hr := poly_getD_var (hR.comp (fst encS encP)) ((snd encUnary encUnary).comp (snd encS encP))
    (hV.comp (fst encS encP))
  have hacc := listGetDWithInput (hAccs.comp (fst encS encP)) hr []
  have hVp := hV.comp (fst encS encP)
  have huMap := ite' (poly_nat_eq ((length_list encUnary).comp hacc) (const 1))
    (((fst encUnary encUnary).comp (snd encS encP)).prod
      (unary_add' (unary_add' hVp
        (unary_mul' (poly_getD_var (hRV.comp (fst encS encP)) (unary_add' hVp hr)
          (unary_mul' (const 2) hVp))
          (const (numPairs v))))
        (listHeadDWithInput hacc (const 0))))
    (((fst encUnary encUnary).comp (snd encS encP)).prod
      (unary_add' (unary_add' hVp (unary_mul' (unary_mul' (const 2) hVp) (const (numPairs v)))) hr))
  exact (mapWith huMap id' hfilt).of_enc_eq fun _ => by
    congr 1; change List.map _ (List.filter _ _) = List.map _ (List.filter _ _)
    congr 1; · funext _; simp
    · congr 1; funext _; simp [Bool.decide_and, Bool.and_assoc]

private theorem poly_bwdRelTable {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (i : Fin v.count) :
    ComputableInPolyTime
      (fun s : ℕ × (List ℕ × List ℕ) => bwdRelTable v s.1 s.2.1 s.2.2 i)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encBits := by
  let encL := encList encUnary
  let encS := encPair encUnary (encPair encL encL)
  by_cases h0 : v.arity i = 0
  · exact (const (encOut := encBits) [false]).of_enc_eq fun _ => by
      change encBits (if v.arity i = 0 then [false] else _) = _; simp [h0]
  · have hV : ComputableInPolyTime (fun s : ℕ × (List ℕ × List ℕ) => s.1) encS encUnary := fst _ _
    have hFR : ComputableInPolyTime (fun s : ℕ × (List ℕ × List ℕ) => s.2.1) encS encL :=
      (fst _ _).comp (snd _ _)
    have hRU : ComputableInPolyTime (fun s : ℕ × (List ℕ × List ℕ) => s.2.2) encS encL :=
      (snd _ _).comp (snd _ _)
    have hVU := unary_mul' (const (2 * numPairs v + 2)) hV
    have hti : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ)) × ℕ =>
        bwdTupleIdx v q.1.1 q.1.2.2 q.2 i) (encPair encS encUnary) encUnary := by
      have hV' := hV.comp (fst encS encUnary)
      have hRU' := hRU.comp (fst encS encUnary)
      have hVU' := unary_mul' (const (2 * numPairs v + 2)) hV'
      exact (poly_sumConst (List.finRange (v.arity i)) fun j _ =>
        unary_mul'
          (poly_getD_var hRU'
            (unary_add' (unary_add' hV' (unary_mul' (snd encS encUnary) (const (numPairs v))))
              (const (pairIndex v i j).val))
            hVU')
          ((computableInPolyTime_unary_pow j.val).comp hVU')).of_enc_eq fun _ => by
        rfl
    have hany := anyWith (bool_and'
        (poly_nat_eq
          (listGetDWithInput (hFR.comp ((fst encS encUnary).comp (fst _ _))) (snd _ _) v.count)
          (const i.val))
        (poly_nat_eq (hti.comp (((fst encS encUnary).comp (fst _ _)).prod (snd _ _)))
          ((snd encS encUnary).comp (fst _ _))))
      id' (unary_range' (unary_mul' (const 2) (hV.comp (fst encS encUnary))))
    exact ((bits_encList_polyTime encBool).2.comp
      (mapWith hany id'
        (unary_range' ((computableInPolyTime_unary_pow (v.arity i)).comp hVU)))).of_enc_eq
      fun _ => by congr 1; change (if v.arity i = 0 then [false] else _) = _; simp [h0]

private def bwdStepL (G : EncodedStructure) : List ℕ :=
  (List.range G.1).map (canonLevel G.1 (extractDigraphEdges G))

private def bwdStepH (G : EncodedStructure) : List ℕ :=
  (List.range G.1).map (compHeight G.1 (extractDigraphEdges G))

private def bwdStepR (G : EncodedStructure) : List ℕ :=
  repList G.1 (bwdIntEdges (extractDigraphEdges G) (bwdStepL G) (bwdStepH G))

private def bwdStepAccs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (G : EncodedStructure) : List (List ℕ) :=
  bwdAccs v G.1 (extractDigraphEdges G) (bwdStepL G) (bwdStepH G) (bwdStepR G)

private def bwdStepRV (G : EncodedStructure) : List ℕ :=
  repList (2 * G.1) (bwdVPairs G.1 (extractDigraphEdges G) (bwdStepL G) (bwdStepH G) (bwdStepR G))

private def bwdStepFR {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (G : EncodedStructure) : List ℕ :=
  (List.range (2 * G.1)).map
    (bwdForcedRelAt v G.1 (bwdStepL G) (bwdStepH G) (bwdStepR G) (bwdStepRV G) (bwdStepAccs v G))

private def bwdStepValid {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (G : EncodedStructure) : Bool :=
  bwdValid v G.1 (bwdStepL G) (bwdStepH G) (bwdStepR G) (bwdStepRV G) (bwdStepFR v G)
    (bwdStepAccs v G)

private def bwdStepRU {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (G : EncodedStructure) : List ℕ :=
  repList ((2 * numPairs v + 2) * G.1)
    (bwdUPairs v G.1 (extractDigraphEdges G) (bwdStepL G) (bwdStepH G) (bwdStepR G)
      (bwdStepRV G) (bwdStepAccs v G))

/-- Polynomial-time computability of `bwdReduce`. -/
theorem computableInPolyTime_bwdReduce {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (a_no : EncodedStructure) :
    ComputableInPolyTime (bwdReduce v a_no) encStructure encStructure := by
  have hV : ComputableInPolyTime (fun G : EncodedStructure => G.1) encStructure encUnary :=
    fst encUnary (encList encBits)
  have hE : ComputableInPolyTime extractDigraphEdges encStructure
      (encList (encPair encUnary encUnary)) := computableInPolyTime_extractDigraphEdges
  have hVE := hV.prod hE
  have hL : ComputableInPolyTime bwdStepL encStructure (encList encUnary) :=
    ((mapWith computableInPolyTime_canonLevel id' (unary_range' (fst _ _))).comp hVE).of_enc_eq
      fun _ => rfl
  have hH : ComputableInPolyTime bwdStepH encStructure (encList encUnary) :=
    ((mapWith computableInPolyTime_compHeight id' (unary_range' (fst _ _))).comp hVE).of_enc_eq
      fun _ => rfl
  have hR : ComputableInPolyTime bwdStepR encStructure (encList encUnary) :=
    (computableInPolyTime_repList.comp
      (hV.prod (poly_bwdIntEdges.comp (hE.prod (hL.prod hH))))).of_enc_eq fun _ => rfl
  have hAccs : ComputableInPolyTime (bwdStepAccs v) encStructure (encList (encList encUnary)) :=
    ((poly_bwdAccs v).comp (hVE.prod ((hL.prod hH).prod hR))).of_enc_eq fun _ => rfl
  have hRV : ComputableInPolyTime bwdStepRV encStructure (encList encUnary) :=
    (computableInPolyTime_repList.comp
      ((unary_mul' (const 2) hV).prod (poly_bwdVPairs.comp (hVE.prod ((hL.prod hH).prod hR))))
    ).of_enc_eq fun _ => rfl
  have hFR : ComputableInPolyTime (bwdStepFR v) encStructure (encList encUnary) :=
    (mapWith (poly_bwdForcedRelAt v)
      (((hV.prod hL).prod (hH.prod hR)).prod (hRV.prod hAccs))
      (unary_range' (unary_mul' (const 2) hV))).of_enc_eq fun _ => rfl
  have hValid : ComputableInPolyTime (bwdStepValid v) encStructure encBool :=
    ((poly_bwdValid v).comp ((((hV.prod hL).prod (hH.prod hR)).prod (hRV.prod hAccs)).prod hFR)
    ).of_enc_eq fun _ => rfl
  have hRU : ComputableInPolyTime (bwdStepRU v) encStructure (encList encUnary) :=
    (computableInPolyTime_repList.comp
      ((unary_mul' (const (2 * numPairs v + 2)) hV).prod
        ((poly_bwdUPairs v).comp ((hVE.prod ((hL.prod hH).prod hR)).prod (hRV.prod hAccs))))
    ).of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun G : EncodedStructure =>
      ((2 * numPairs v + 2) * G.1,
        (List.finRange v.count).map (bwdRelTable v G.1 (bwdStepFR v G) (bwdStepRU v G))))
      encStructure encStructure :=
    (unary_mul' (const (2 * numPairs v + 2)) hV).prod
      (mapConst (List.finRange v.count) fun i _ =>
        (poly_bwdRelTable v i).comp (hV.prod (hFR.prod hRU)))
  have hcond1 : ComputableInPolyTime (fun G : EncodedStructure =>
      !digraphVocab.checkShape G || !checkLeveling G.1 (extractDigraphEdges G))
      encStructure encBool :=
    bool_or' (bool_not.comp digraphVocab.computableInPolyTime_checkShape)
      (bool_not.comp (computableInPolyTime_checkLeveling.comp hVE))
  exact (ite' hcond1 (const a_no) (ite' (bool_not.comp hValid) (const a_no) hout)).of_enc_eq
    fun G => by
      dsimp only [bwdStepValid, bwdStepFR, bwdStepRU, bwdStepRV, bwdStepAccs, bwdStepR,
        bwdStepL, bwdStepH, Function.comp_def]
      rfl

/-! ### Degenerate `PromiseP` cases and main equivalence theorem -/

private theorem polyTimeEquiv_of_mem_promiseP {P Q : PromiseProblem EncodedStructure}
    (hP : P ∈ PromiseP encStructure) (hQ : Q ∈ PromiseP encStructure)
    (hP_y : P.yes.Nonempty) (hP_n : P.no.Nonempty)
    (hQ_y : Q.yes.Nonempty) (hQ_n : Q.no.Nonempty) :
    PolyTimeEquiv encStructure encStructure P Q := by
  rw [mem_PromiseP_iff] at hP hQ
  rcases hP with ⟨fP, hfP, hsolP⟩
  rcases hQ with ⟨fQ, hfQ, hsolQ⟩
  rcases hP_y with ⟨py, hpy⟩; rcases hP_n with ⟨pn, hpn⟩
  rcases hQ_y with ⟨qy, hqy⟩; rcases hQ_n with ⟨qn, hqn⟩
  refine ⟨⟨fun x => if fP x then qy else qn, ite' hfP (const qy) (const qn),
    fun x hx => by simp [hsolP.1 x hx, hqy], fun x hx => by simp [hsolP.2 x hx, hqn]⟩,
    ⟨fun x => if fQ x then py else pn, ite' hfQ (const py) (const pn),
    fun x hx => by simp [hsolQ.1 x hx, hpy], fun x hx => by simp [hsolQ.2 x hx, hpn]⟩⟩

private theorem relMap_of_symbol_eq_dr {L : FirstOrder.Language.{0, 0}} {S : Type} [L.Structure S]
    {n : ℕ} {r : L.Relations n} {s : Σ k, L.Relations k} (hs : s = ⟨n, r⟩)
    {x : Fin s.1 → S} {y : Fin n → S} (hrel : RelMap s.2 x)
    (hxy : ∀ j : Fin n, y j = x (Fin.cast (congrArg Sigma.fst hs).symm j)) :
    RelMap r y := by
  rcases s with ⟨k, r'⟩; cases hs
  have hEq : y = x := funext hxy
  rwa [hEq]

private theorem badNull_mem_promiseP {L : FirstOrder.Language.{0, 0}}
    (v : Vocabulary L) (A : Type) [L.Structure A] :
    ∃ badNull : List Bool,
      (∀ (i : Fin v.count) (h : v.arity i = 0),
        badNull.getD i.val false = true ↔
          ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → A)) := by
  classical
  refine ⟨(List.finRange v.count).map fun i =>
    if h : v.arity i = 0 then
      decide (¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → A))
    else false, fun i h => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta, h, ↓reduceDIte, decide_eq_true_eq]

private theorem false_of_nullary_hom {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L)
    {A : Type} [L.Structure A] {badNull : List Bool}
    (hbad : ∀ (i : Fin v.count) (h : v.arity i = 0),
      badNull.getD i.val false = true ↔
        ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → A))
    (X : EncodedStructure) (g : let := v.decode X; Fin X.1 →[L] A)
    (i : Fin v.count) (h0 : v.arity i = 0) (hb : badNull.getD i.val false = true)
    (hact : (X.2.getD i.val []).getD 0 false = true) : False := by
  let _ : L.Structure (Fin X.1) := v.decode X
  have hrelX : (v.decode X).RelMap (v.symbol i).2
      (Fin.elim0 ∘ Fin.cast h0 : Fin (v.symbol i).1 → Fin X.1) := by
    change (v.table X (v.symbol i)).getD (tupleIndex _) false = true
    have hti : tupleIndex (Fin.elim0 ∘ Fin.cast h0 : Fin (v.symbol i).1 → Fin X.1) = 0 := by
      simp [tupleIndex_apply, show (v.symbol i).1 = 0 from h0]
    have hidx : v.index (v.symbol i) = i.val := by
      dsimp [Vocabulary.index, Vocabulary.symbol]; simp
    rw [hti]; dsimp [Vocabulary.table]; rw [hidx]; exact hact
  have hrelA := g.map_rel (v.symbol i).2 _ hrelX
  have heq_f : g ∘ (Fin.elim0 ∘ Fin.cast h0 : Fin (v.symbol i).1 → Fin X.1) =
      (Fin.elim0 ∘ Fin.cast h0 : Fin (v.arity i) → A) :=
    funext fun j => Fin.elim0 (Fin.cast h0 j)
  rw [heq_f] at hrelA
  exact ((hbad i h0).mp hb) hrelA

private theorem relMap_nullary_of_check {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L)
    {A : Type} [L.Structure A] {badNull : List Bool}
    (hbad : ∀ (i : Fin v.count) (h : v.arity i = 0),
      badNull.getD i.val false = true ↔
        ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → A))
    (X : EncodedStructure)
    (hno : ∀ i ∈ List.finRange v.count,
      ¬ ((v.arity i = 0 ∧ badNull.getD i.val false = true) ∧
        (X.2.getD i.val []).getD 0 false = true))
    (r : L.Relations 0) (x : Fin 0 → Fin X.1) (hrel : (v.decode X).RelMap r x) :
    RelMap r (Fin.elim0 : Fin 0 → A) := by
  let i := v.symbol.symm ⟨0, r⟩
  have hsym : v.symbol i = ⟨0, r⟩ := v.symbol.apply_symm_apply _
  have h0 : v.arity i = 0 := congrArg Sigma.fst hsym
  have hact : (X.2.getD i.val []).getD 0 false = true := by
    rw [v.relMap_decode] at hrel
    have hti : tupleIndex x = 0 := by have := tupleIndex_lt x; rw [pow_zero] at this; omega
    rw [hti] at hrel; dsimp [Vocabulary.table] at hrel
    have hidx : v.index ⟨0, r⟩ = i.val := rfl
    rwa [hidx] at hrel
  have hnb : badNull.getD i.val false = false := by
    have := hno i (List.mem_finRange i)
    simp only [h0, hact, true_and, and_true] at this
    exact Bool.eq_false_iff.mpr this
  have hrelA : RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h0 : Fin (v.arity i) → A) := by
    by_contra hnr; have := (hbad i h0).mpr hnr; rw [hnb] at this; simp at this
  exact relMap_of_symbol_eq_dr hsym hrelA fun j => Fin.elim0 j

private theorem pcspProblem_mem_promiseP_of_isEmpty {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] (v : Vocabulary L) {A B : Type} [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) (hEA : IsEmpty A) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rcases badNull_mem_promiseP v A with ⟨badNull, hbad⟩
  rw [mem_PromiseP_iff]
  let f (X : EncodedStructure) : Bool :=
    v.checkShape X && decide (X.1 = 0) &&
      !(List.finRange v.count).any fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false
  refine ⟨f, ?_, fun X hX => ?_, fun X hX => ?_⟩
  · exact bool_and' (bool_and' v.computableInPolyTime_checkShape
      (poly_nat_eq (fst _ _) (const 0)))
      (bool_not.comp (anyConst (List.finRange v.count) fun i _ =>
        bool_and' (const (decide (v.arity i = 0) && badNull.getD i.val false))
          (bitsGetDWithInput (listGetDWithInput (snd _ _) (const i.val) []) (const 0) false)))
  · rw [mem_yes_pcspProblem] at hX; rcases hX with ⟨hwf, ⟨g⟩⟩
    let _ : L.Structure (Fin X.1) := v.decode X
    have hX0 : X.1 = 0 := by
      by_contra hne; exact hEA.elim (g ⟨0, Nat.pos_of_ne_zero hne⟩)
    simp only [f, (v.checkShape_eq_true_iff X).mpr hwf, hX0, decide_true, Bool.true_and,
      Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    intro i _ ⟨⟨h0, hb⟩, hact⟩
    exact false_of_nullary_hom v hbad X g i h0 hb hact
  · rw [mem_no_pcspProblem] at hX; rcases hX with ⟨hwf, hno⟩
    let _ : L.Structure (Fin X.1) := v.decode X
    by_contra htrue
    have htrue' : f X = true := by cases hf : f X <;> simp_all
    simp only [f, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false] at htrue'
    have hX0 : X.1 = 0 := htrue'.1.2
    refine hno.elim ⟨fun u => Fin.elim0 (hX0 ▸ u), fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩
    have hn0 : n = 0 := by
      by_contra hne; exact Fin.elim0 (hX0 ▸ x ⟨0, Nat.pos_of_ne_zero hne⟩)
    subst hn0
    have hrelA' := relMap_nullary_of_check v hbad X htrue'.2 r x hrel
    have hfun : hAB.some ∘ (Fin.elim0 : Fin 0 → A) = (fun u => Fin.elim0 (hX0 ▸ u)) ∘ x :=
      funext fun j => Fin.elim0 j
    rw [← hfun]
    exact hAB.some.map_rel r _ hrelA'

private theorem pcspProblem_mem_promiseP_of_isEmpty_pos {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] (v : Vocabulary L) {A B : Type} [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) (hA : Nonempty A) (hEP : IsEmpty (PosRel v A)) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rcases badNull_mem_promiseP v A with ⟨badNull, hbad⟩
  rw [mem_PromiseP_iff]
  have hcheck_null : ComputableInPolyTime (fun X : EncodedStructure =>
      !(List.finRange v.count).any fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false)
      encStructure encBool :=
    bool_not.comp (anyConst (List.finRange v.count) fun i _ =>
      bool_and' (const (decide (v.arity i = 0) && badNull.getD i.val false))
        (bitsGetDWithInput (listGetDWithInput (snd _ _) (const i.val) []) (const 0) false))
  have hnull_ok : ∀ X : EncodedStructure,
      ((List.finRange v.count).any fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false &&
          (X.2.getD i.val []).getD 0 false) = false →
      ∀ (r : L.Relations 0) (x : Fin 0 → Fin X.1),
        (v.decode X).RelMap r x → RelMap r (Fin.elim0 : Fin 0 → A) := by
    intro X hno r x hrel
    refine relMap_nullary_of_check v hbad X (fun i hi => ?_) r x hrel
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.any_eq_false.mp hno i hi
  have hnull_yes : ∀ (X : EncodedStructure) (g : let := v.decode X; Fin X.1 →[L] A),
      ((List.finRange v.count).any fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false &&
          (X.2.getD i.val []).getD 0 false) = false := by
    intro X g
    let _ : L.Structure (Fin X.1) := v.decode X
    rw [List.any_eq_false]; intro i _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro ⟨h0, hb⟩ hact
    exact false_of_nullary_hom v hbad X g i h0 hb hact
  let f (X : EncodedStructure) : Bool :=
    v.checkShape X &&
      !(List.finRange v.count).any (fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false) &&
      !(List.finRange v.count).any (fun i =>
        decide (1 ≤ v.arity i) &&
        (List.range (X.1 ^ v.arity i)).any fun idx => (X.2.getD i.val []).getD idx false)
  refine ⟨f, ?_, fun X hX => ?_, fun X hX => ?_⟩
  · exact bool_and' (bool_and' v.computableInPolyTime_checkShape hcheck_null)
      (bool_not.comp (anyConst (List.finRange v.count) fun i _ =>
        bool_and' (const (decide (1 ≤ v.arity i)))
          (anyWithInput (unary_range' ((computableInPolyTime_unary_pow (v.arity i)).comp (fst _ _)))
            (bitsGetDWithInput (listGetDWithInput ((snd _ _).comp (fst _ _)) (const i.val) [])
              (snd _ _) false))))
  · rw [mem_yes_pcspProblem] at hX; rcases hX with ⟨hwf, ⟨g⟩⟩
    let _ : L.Structure (Fin X.1) := v.decode X
    simp only [f, (v.checkShape_eq_true_iff X).mpr hwf, hnull_yes X g, Bool.not_false,
      Bool.true_and, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
      decide_eq_true_eq]
    intro i _ ⟨hpos, hact_any⟩
    rw [List.any_eq_true] at hact_any
    rcases hact_any with ⟨idx, hidx_mem, hact⟩
    have hidx : idx < X.1 ^ v.arity i := List.mem_range.mp hidx_mem
    let t : Fin (v.arity i) → Fin X.1 := (tupleEquiv (Equiv.refl _)).symm ⟨idx, hidx⟩
    have hrelX : (v.decode X).RelMap (v.symbol i).2 t := by
      change (v.table X (v.symbol i)).getD (tupleIndex t) false = true
      have hti : tupleIndex t = idx := by
        have := tupleEquiv_apply_val (Equiv.refl (Fin (v.arity i))) t
        simp only [t, Equiv.apply_symm_apply, Equiv.refl_symm] at this
        exact this.symm
      have hidx' : v.index (v.symbol i) = i.val := by
        dsimp [Vocabulary.index, Vocabulary.symbol]; simp
      rw [hti]; dsimp [Vocabulary.table]; rw [hidx']; exact hact
    exact hEP.elim ⟨i, ⟨g ∘ t, hpos, g.map_rel (v.symbol i).2 t hrelX⟩⟩
  · rw [mem_no_pcspProblem] at hX; rcases hX with ⟨hwf, hno⟩
    let _ : L.Structure (Fin X.1) := v.decode X
    by_contra htrue
    have htrue' : f X = true := by cases hf : f X <;> simp_all
    simp only [f, Bool.and_eq_true, Bool.not_eq_true'] at htrue'
    refine hno.elim (hAB.some.comp
      ⟨fun _ => hA.some, fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩)
    cases n with
    | zero =>
      have hr0 := hnull_ok X htrue'.1.2 r x hrel
      exact relMap_of_symbol_eq_dr (s := ⟨0, r⟩) rfl hr0 fun j => Fin.elim0 j
    | succ n =>
      exfalso
      let i := v.symbol.symm ⟨n + 1, r⟩
      have hsym : v.symbol i = ⟨n + 1, r⟩ := v.symbol.apply_symm_apply _
      have har : v.arity i = n + 1 := congrArg Sigma.fst hsym
      rw [v.relMap_decode] at hrel
      have hti : tupleIndex x < X.1 ^ v.arity i := by rw [har]; exact tupleIndex_lt x
      have hact : (X.2.getD i.val []).getD (tupleIndex x) false = true := by
        dsimp [Vocabulary.table] at hrel
        have hidx : v.index ⟨n + 1, r⟩ = i.val := rfl
        rwa [hidx] at hrel
      have hfl := List.any_eq_false.mp htrue'.2 i (List.mem_finRange i)
      simp only [show decide (1 ≤ v.arity i) = true by simp [har], Bool.true_and] at hfl
      exact hfl (List.any_eq_true.mpr ⟨tupleIndex x, List.mem_range.mpr hti, hact⟩)

private theorem pcspProblem_mem_promiseP_of_trivial_pos {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] (v : Vocabulary L) {A B : Type} [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) (hA : Nonempty A)
    (htriv : IsEmpty (PosRel v A) ∨ numPairs v ≤ 1) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rcases htriv with hEP | hN1
  · exact pcspProblem_mem_promiseP_of_isEmpty_pos v hAB hA hEP
  · by_cases hPosA : Nonempty (PosRel v A)
    · rcases badNull_mem_promiseP v A with ⟨badNull, hbad⟩
      rw [mem_PromiseP_iff]
      have hcheck_null : ComputableInPolyTime (fun X : EncodedStructure =>
          !(List.finRange v.count).any fun i =>
            decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false)
          encStructure encBool :=
        bool_not.comp (anyConst (List.finRange v.count) fun i _ =>
          bool_and' (const (decide (v.arity i = 0) && badNull.getD i.val false))
            (bitsGetDWithInput (listGetDWithInput (snd _ _) (const i.val) []) (const 0) false))
      have hnull_ok : ∀ X : EncodedStructure,
          ((List.finRange v.count).any fun i =>
            decide (v.arity i = 0) && badNull.getD i.val false &&
              (X.2.getD i.val []).getD 0 false) = false →
          ∀ (r : L.Relations 0) (x : Fin 0 → Fin X.1),
            (v.decode X).RelMap r x → RelMap r (Fin.elim0 : Fin 0 → A) := by
        intro X hno r x hrel
        refine relMap_nullary_of_check v hbad X (fun i hi => ?_) r x hrel
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.any_eq_false.mp hno i hi
      have hnull_yes : ∀ (X : EncodedStructure) (g : let := v.decode X; Fin X.1 →[L] A),
          ((List.finRange v.count).any fun i =>
            decide (v.arity i = 0) && badNull.getD i.val false &&
              (X.2.getD i.val []).getD 0 false) = false := by
        intro X g
        let _ : L.Structure (Fin X.1) := v.decode X
        rw [List.any_eq_false]; intro i _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro ⟨h0, hb⟩ hact
        exact false_of_nullary_hom v hbad X g i h0 hb hact
      rcases hPosA with ⟨⟨i₀, t₀, hpos0, hrel0⟩⟩
      let ha₀ : A := t₀ ⟨0, by omega⟩
      have huniq : ∀ (i : Fin v.count), 1 ≤ v.arity i → i = i₀ ∧ v.arity i = 1 := by
        intro i hi
        have hsum_le : v.arity i ≤ numPairs v := by
          have h1 : pairOffset v i.val + v.arity i ≤ numPairs v := by
            have := (pairIndex v i ⟨v.arity i - 1, by omega⟩).isLt
            simp only [pairIndex_val] at this; omega
          omega
        have har1 : v.arity i = 1 := by omega
        have hi0 : i = i₀ := by
          by_contra hne
          have hne_p : pairIndex v i ⟨0, by omega⟩ ≠ pairIndex v i₀ ⟨0, by omega⟩ := fun h =>
            hne (pairIndex_injective v h).1
          have h1 := (pairIndex v i ⟨0, by omega⟩).isLt
          have h2 := (pairIndex v i₀ ⟨0, by omega⟩).isLt
          have : (pairIndex v i ⟨0, by omega⟩).val ≠ (pairIndex v i₀ ⟨0, by omega⟩).val :=
            fun h => hne_p (Fin.ext h)
          omega
        exact ⟨hi0, har1⟩
      let f (X : EncodedStructure) : Bool :=
        v.checkShape X &&
          !(List.finRange v.count).any fun i =>
            decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false
      refine ⟨f, bool_and' v.computableInPolyTime_checkShape hcheck_null, fun X hX => ?_,
        fun X hX => ?_⟩
      · rw [mem_yes_pcspProblem] at hX; rcases hX with ⟨hwf, ⟨g⟩⟩
        simp only [f, (v.checkShape_eq_true_iff X).mpr hwf, hnull_yes X g, Bool.not_false,
          Bool.and_self]
      · rw [mem_no_pcspProblem] at hX; rcases hX with ⟨hwf, hno⟩
        let _ : L.Structure (Fin X.1) := v.decode X
        by_contra htrue
        have htrue' : f X = true := by cases hf : f X <;> simp_all
        simp only [f, Bool.and_eq_true, Bool.not_eq_true'] at htrue'
        refine hno.elim (hAB.some.comp
          ⟨fun _ => ha₀, fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩)
        cases n with
        | zero =>
          have hr0 := hnull_ok X htrue'.2 r x hrel
          exact relMap_of_symbol_eq_dr (s := ⟨0, r⟩) rfl hr0 fun j => Fin.elim0 j
        | succ n =>
          let i := v.symbol.symm ⟨n + 1, r⟩
          have hsym : v.symbol i = ⟨n + 1, r⟩ := v.symbol.apply_symm_apply _
          have har : v.arity i = n + 1 := congrArg Sigma.fst hsym
          rcases huniq i (by omega) with ⟨rfl, har1⟩
          exact relMap_of_symbol_eq_dr hsym hrel0 fun j => by
            dsimp [ha₀]; congr 1; apply Fin.ext
            have h1 := j.isLt; omega
    · exact pcspProblem_mem_promiseP_of_isEmpty_pos v hAB hA ⟨fun p => hPosA ⟨p⟩⟩

/-- Every finite-template relational PCSP is polynomial-time Karp equivalent to a finite digraph
PCSP, whose target digraph is loopless whenever the original problem has a no-instance. -/
theorem exists_digraph_polyTimeEquiv {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Finite A] [Finite B] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) :
    ∃ (D₁ D₂ : Type) (_ : Fintype D₁) (_ : Fintype D₂)
      (_ : digraphLang.Structure D₁) (_ : digraphLang.Structure D₂)
      (hD : Nonempty (D₁ →[digraphLang] D₂)),
      PolyTimeEquiv encStructure encStructure
        (pcspProblem v A B hAB) (pcspProblem digraphVocab D₁ D₂ hD) ∧
      ((pcspProblem v A B hAB).no.Nonempty → IsLoopless D₂) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  by_cases hno : (pcspProblem v A B hAB).no.Nonempty
  · -- Check whether any degenerate condition puts `pcspProblem v A B hAB ∈ PromiseP`
    by_cases hdeg : IsEmpty A ∨ IsEmpty (PosRel v A) ∨ numPairs v ≤ 1
    · -- Case B: loopless single-vertex digraph template `D₁ = D₂ = Unit`, `E = False`
      let sUnit : digraphLang.Structure Unit := mkDigraphStruct Unit (fun _ _ => False)
      have hD : Nonempty (@Hom digraphLang Unit Unit sUnit sUnit) :=
        ⟨@Hom.id digraphLang Unit sUnit⟩
      have hloop : @IsLoopless Unit sUnit := fun u h =>
        (relMap_mkDigraphStruct Unit (fun _ _ => False) (fun _ => u)).mp h
      refine ⟨Unit, Unit, inferInstance, inferInstance, sUnit, sUnit, hD, ?_, fun _ => hloop⟩
      have hP : pcspProblem v A B hAB ∈ PromiseP encStructure := by
        rcases hdeg with hEA | hEP | hN1
        · exact pcspProblem_mem_promiseP_of_isEmpty v hAB hEA
        · by_cases hEA : IsEmpty A
          · exact pcspProblem_mem_promiseP_of_isEmpty v hAB hEA
          · exact pcspProblem_mem_promiseP_of_trivial_pos v hAB (not_isEmpty_iff.mp hEA)
              (Or.inl hEP)
        · by_cases hEA : IsEmpty A
          · exact pcspProblem_mem_promiseP_of_isEmpty v hAB hEA
          · exact pcspProblem_mem_promiseP_of_trivial_pos v hAB (not_isEmpty_iff.mp hEA)
              (Or.inr hN1)
      have hQ : @pcspProblem digraphLang _ digraphVocab Unit Unit sUnit sUnit hD ∈
          PromiseP encStructure := by
        rw [mem_PromiseP_iff]
        refine ⟨fun G => digraphVocab.checkShape G && (extractDigraphEdges G).isEmpty,
          bool_and' digraphVocab.computableInPolyTime_checkShape
            ((listIsEmpty' _).comp computableInPolyTime_extractDigraphEdges),
          fun G hG => ?_, fun G hG => ?_⟩
        · rw [mem_yes_pcspProblem] at hG; rcases hG with ⟨hwf, ⟨g⟩⟩
          let _ : digraphLang.Structure (Fin G.1) := digraphVocab.decode G
          simp only [(digraphVocab.checkShape_eq_true_iff G).mpr hwf, Bool.true_and,
            List.isEmpty_iff]
          cases hedges : extractDigraphEdges G with
          | nil => rfl
          | cons e rest =>
            exfalso
            have hm : e ∈ extractDigraphEdges G := by rw [hedges]; exact List.mem_cons_self
            have hlt := extractDigraphEdges_lt hm
            have hrel : (digraphVocab.decode G).RelMap digraphEdge
                (fun k : Fin 2 => if k.val = 0 then ⟨e.1, hlt.1⟩ else ⟨e.2, hlt.2⟩) :=
              (mem_extractDigraphEdges_iff _).mp (by simpa using hm)
            exact (relMap_mkDigraphStruct Unit (fun _ _ => False) _).mp
              (g.map_rel digraphEdge _ hrel)
        · rw [mem_no_pcspProblem] at hG; rcases hG with ⟨hwf, hnoG⟩
          let _ : digraphLang.Structure (Fin G.1) := digraphVocab.decode G
          by_contra htrue
          have htrue' : (digraphVocab.checkShape G && (extractDigraphEdges G).isEmpty) = true := by
            cases hb : (digraphVocab.checkShape G && (extractDigraphEdges G).isEmpty) <;> simp_all
          simp only [Bool.and_eq_true, List.isEmpty_iff] at htrue'
          refine hnoG.elim ⟨fun _ => (), fun f _ => isEmptyElim f, fun {n} r x hrel => ?_⟩
          cases n with
          | zero => exact PEmpty.elim r
          | succ n =>
            cases n with
            | zero => exact PEmpty.elim r
            | succ n =>
              cases n with
              | succ n => exact PEmpty.elim r
              | zero =>
                cases r
                have hm := (mem_extractDigraphEdges_iff x).mpr hrel
                rw [htrue'.2] at hm; simp at hm
      exact polyTimeEquiv_of_mem_promiseP hP hQ
        ⟨emptyStruct v, emptyStruct_mem_yes v hAB⟩ hno
        ⟨emptyDigraph, @emptyDigraph_mem_yes Unit Unit sUnit sUnit hD⟩
        ⟨loopDigraph, @loopDigraph_mem_no_of_isLoopless Unit Unit sUnit sUnit hD hloop⟩
    · -- Non-degenerate Case: `D₁ = D'(A)`, `D₂ = D'(B)`
      have hA : Nonempty A := not_isEmpty_iff.mp fun h => hdeg (Or.inl h)
      have hPosA : Nonempty (PosRel v A) := not_isEmpty_iff.mp fun h => hdeg (Or.inr (Or.inl h))
      have hB : Nonempty B := ⟨hAB.some hA.some⟩
      have hPosB : Nonempty (PosRel v B) :=
        ⟨⟨hPosA.some.1, ⟨hAB.some ∘ hPosA.some.2.1, hPosA.some.2.2.1,
          hAB.some.map_rel _ _ hPosA.some.2.2.2⟩⟩⟩
      rcases hno with ⟨a_no, ha_no⟩
      rcases badNull_mem_promiseP v B with ⟨badNull, hbad⟩
      let sA := digraphVertexStruct v A
      let sB := digraphVertexStruct v B
      have hD : Nonempty (@Hom digraphLang (DigraphVertex v A) (DigraphVertex v B) sA sB) :=
        ⟨digraphVertexMap v hAB.some⟩
      refine ⟨DigraphVertex v A, DigraphVertex v B, digraphVertexFintype v A,
        digraphVertexFintype v B, sA, sB, hD, ⟨?_, ?_⟩, fun _ => digraphVertex_isLoopless v B⟩
      · -- Forward reduction `PCSP(A, B) ≤_p PCSP(D'(A), D'(B))`
        refine ⟨fwdReduce v badNull, computableInPolyTime_fwdReduce v badNull,
          fun X hX => fwdReduce_yes v hAB badNull hbad hX, fun X hX => ?_⟩
        rw [mem_no_pcspProblem] at hX ⊢
        rcases hX with ⟨hwf, hnoX⟩
        refine ⟨fwdReduce_wellFormed v badNull X, ⟨fun g => hnoX.elim
          (@fwdReduce_sound L _ v B _ hB badNull hbad X hwf ⟨g⟩).some⟩⟩
      · -- Backward reduction `PCSP(D'(A), D'(B)) ≤_p PCSP(A, B)`
        rw [mem_no_pcspProblem] at ha_no
        refine ⟨bwdReduce v a_no, computableInPolyTime_bwdReduce v a_no,
          fun G hG => ?_, fun G hG => ?_⟩
        · rw [mem_yes_pcspProblem] at hG ⊢
          rcases hG with ⟨hwf, hh⟩
          exact ⟨bwdReduce_wellFormed v a_no ha_no.1 G,
            bwdReduce_yes v hA a_no hwf hh⟩
        · rw [mem_no_pcspProblem] at hG ⊢
          rcases hG with ⟨hwf, hnoG⟩
          refine ⟨bwdReduce_wellFormed v a_no ha_no.1 G, ⟨fun f => hnoG.elim
            (bwdReduce_sound v hPosB ha_no.2 hwf ⟨f⟩).some⟩⟩
  · -- Case A: `no = ∅`; single looped vertex `D₁ = D₂ = Unit`, `E = True`
    let sLoop : digraphLang.Structure Unit := mkDigraphStruct Unit (fun _ _ => True)
    have hD : Nonempty (@Hom digraphLang Unit Unit sLoop sLoop) := ⟨@Hom.id digraphLang Unit sLoop⟩
    refine ⟨Unit, Unit, inferInstance, inferInstance, sLoop, sLoop, hD, ⟨?_, ?_⟩,
      fun h => (hno h).elim⟩
    · refine ⟨fun _ => emptyDigraph, const emptyDigraph,
        fun _ _ => @emptyDigraph_mem_yes Unit Unit sLoop sLoop hD, fun x hx => (hno ⟨x, hx⟩).elim⟩
    · refine ⟨fun _ => emptyStruct v, const (emptyStruct v),
        fun _ _ => emptyStruct_mem_yes v hAB, fun G hG => ?_⟩
      exfalso
      rw [mem_no_pcspProblem] at hG
      let _ : digraphLang.Structure (Fin G.1) := digraphVocab.decode G
      exact hG.2.elim ⟨fun _ => (), fun f _ => isEmptyElim f, fun {n} r x _ => by
        cases n with
        | zero => exact PEmpty.elim r
        | succ n =>
          cases n with
          | zero => exact PEmpty.elim r
          | succ n =>
            cases n with
            | succ n => exact PEmpty.elim r
            | zero =>
              cases r
              exact (relMap_mkDigraphStruct Unit (fun _ _ => True) _).mpr trivial⟩

end PCSP

end Computability

end PaperLib
