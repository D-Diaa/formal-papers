module

public import CslibFrontier.Computability.Complexity.Classes.Space
public import PaperLib.Computability.Automata.DFAIntersection.Basic
public import PaperLib.Computability.Automata.DFAIntersection.History
public import PaperLib.Computability.Automata.DFAIntersection.Membership
public import PaperLib.Computability.Automata.DFAIntersection.Reduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Automata.DFAIntersection.BlockCheckers
import PaperLib.Computability.Automata.DFAIntersection.StepCheckers

/-!
# $\mathrm{PSPACE}$-Completeness of DFA Intersection Non-Emptiness

Proves correctness of Kozen's 1977 polynomial-time many-one reduction
(`mem_dfaIntersection_reductionInstance_iff`), $\mathrm{PSPACE}$-hardness
(`pspaceHard_dfaIntersection`), and $\mathrm{PSPACE}$-completeness
(`pspaceComplete_dfaIntersection`) of `dfaIntersection` with respect to `encDFAIntersection`.

## Main results

* `PaperLib.mem_dfaIntersection_reductionInstance_iff`: equivalence between Turing-machine
  acceptance on `x` (within space `reductionSpace C d x.length`) and membership of
  `reductionInstance M C d x` in `dfaIntersection`.
* `PaperLib.pspaceHard_dfaIntersection`: `PSPACEHard encDFAIntersection dfaIntersection`.
* `PaperLib.pspaceComplete_dfaIntersection`: `PSPACEComplete encDFAIntersection dfaIntersection`.

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
-/

public section

namespace PaperLib

open Cslib Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3. Reduction correctness, `PSPACE`-hardness, and `PSPACE`-completeness -/

/-- Exact reduction equivalence between Turing-machine acceptance of `[true]` (under the space bound
`reductionSpace C d x.length`) and membership of `reductionInstance M C d x` in
`dfaIntersection`. -/
theorem mem_dfaIntersection_reductionInstance_iff {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (x : List Bool)
    (hr : M.RunsInSpace x (reductionSpace C d x.length)) :
    reductionInstance M C d x ∈ dfaIntersection ↔ M.Computes x [true] := by
  set S := reductionSpace C d x.length
  have hS : 1 ≤ S := one_le_reductionSpace C d x.length
  rw [mem_dfaIntersection_iff_accepts, reductionInstance_alphabetSize, reductionInstance_dfas]
  constructor
  · rintro ⟨_, w, hw⟩
    have hfmtAcc : (dfaFmt k Q x.length S).Accepts (Fintype.card (HistSym k Q)) w :=
      hw _ (dfaFmt_mem_reductionDFAs M x S)
    rcases (accepts_dfaFmt_iff x.length S w).mp hfmtAcc with ⟨blocks, hne, hwf, hdec⟩
    have hw_eq : encodeWord k Q (blocksWord blocks) = w := by
      rw [← hdec, encodeWord_decodeWord]
    have hAccD : ∀ D ∈ reductionDFAs M x S,
        D.Accepts (Fintype.card (HistSym k Q)) (encodeWord k Q (blocksWord blocks)) :=
      fun D hD => hw_eq ▸ hw D hD
    have hlen_pos : 0 < blocks.length := List.length_pos_iff_ne_nil.mpr hne
    have hinit : blocks[0] = HistBlock.ofCfg S (M.initCfg x) := by
      have h0 := hAccD (dfaInit M x S) (dfaInit_mem_reductionDFAs M x S)
      rcases List.exists_cons_of_ne_nil hne with ⟨b₀, rest, hbr⟩
      have hb₀wf : b₀.WellFormed x.length S := hwf b₀ (by rw [hbr]; exact List.mem_cons_self)
      rw [hbr] at h0
      have htoList := (accepts_dfaInit_iff M x S b₀ rest hb₀wf).mp h0
      rw [← HistBlock.ofCfg_toList S (M.initCfg x)] at htoList
      have heq := HistBlock.eq_of_toList_eq hb₀wf
        (HistBlock.ofCfg_wellFormed S (M.initCfg x) fun _ => by simp) htoList
      simpa [hbr] using heq
    have hacc : (blocks.getLast hne).hdr.state = none ∧
        (blocks.getLast hne).hdr.outSumm = .oneTrue :=
      (accepts_dfaAcc_iff blocks hne).mp (hAccD (dfaAcc k Q) (dfaAcc_mem_reductionDFAs M x S))
    have hhdrIn : ∀ b ∈ blocks, ∀ j < x.length + 2,
        b.inBits.getD j false = true → b.hdr.inSym = inputAt x j :=
      (accepts_dfaHdrIn_iff x S blocks hwf).mp
        (hAccD (dfaHdrIn k Q x) (dfaHdrIn_mem_reductionDFAs M x S))
    have hhdrWork : ∀ (i : Fin k), ∀ b ∈ blocks, ∀ u < 2 * S + 1,
        (b.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2 = true →
          (b.workCells.getD (i.val * (2 * S + 1) + u) (none, false)).1 = b.hdr.workSyms i :=
      fun i => (accepts_dfaHdrWork_iff i x.length S blocks hwf).mp
        (hAccD (dfaHdrWork k Q i x.length S) (dfaHdrWork_mem_reductionDFAs M x S i))
    have hhdrStep : ∀ t (ht : t + 1 < blocks.length),
        (blocks[t + 1].hdr.state, blocks[t + 1].hdr.outSumm) =
          nextHdrStateOut M blocks[t].hdr :=
      (accepts_dfaHdrStep_iff M x.length S blocks hne hwf).mp
        ⟨hAccD (dfaHdrStep M false) (dfaHdrStep_mem_reductionDFAs M x S false),
         hAccD (dfaHdrStep M true) (dfaHdrStep_mem_reductionDFAs M x S true)⟩
    have hIn : ∀ j < x.length + 2, ∀ t (ht : t + 1 < blocks.length),
        blocks[t + 1].inBits.getD j false =
          nextInputBit x.length j (moveInputDir M blocks[t].hdr)
            (if j = 0 then false else blocks[t].inBits.getD (j - 1) false)
            (blocks[t].inBits.getD j false)
            (if j = x.length + 1 then false else blocks[t].inBits.getD (j + 1) false) :=
      fun j hj => (accepts_dfaIn_iff M x.length j S hj blocks hne hwf).mp
        ⟨hAccD (dfaIn M x.length j false) (dfaIn_mem_reductionDFAs M x S j hj false),
         hAccD (dfaIn M x.length j true) (dfaIn_mem_reductionDFAs M x S j hj true)⟩
    have hWork : ∀ (i : Fin k) (u : ℕ), u < 2 * S + 1 → ∀ t (ht : t + 1 < blocks.length),
        blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + u) (none, false) =
          nextWorkCell (workLocalAction M i blocks[t].hdr)
            (blocks[t].workCells.getD (i.val * (2 * S + 1) + u) (none, false)).1
            (if u = 0 then false
              else (blocks[t].workCells.getD (i.val * (2 * S + 1) + (u - 1)) (none, false)).2)
            (blocks[t].workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2
            (if u + 1 = 2 * S + 1 then false
              else (blocks[t].workCells.getD (i.val * (2 * S + 1) + (u + 1)) (none, false)).2) :=
      fun i u hu => (accepts_dfaWork_iff M i x.length S u hu blocks hne hwf).mp
        ⟨hAccD (dfaWork M i x.length S u false) (dfaWork_mem_reductionDFAs M x S i u hu false),
         hAccD (dfaWork M i x.length S u true) (dfaWork_mem_reductionDFAs M x S i u hu true)⟩
    have hInv : ∀ t (ht : t < blocks.length),
        blocks[t] = HistBlock.ofCfg S (M.runFrom (M.initCfg x) t) ∧
        (∀ i : Fin k, |(M.runFrom (M.initCfg x) t).workTapePos i| ≤ (S : ℤ)) ∧
        (∀ i : Fin k, ∀ z : ℤ, (S : ℤ) < |z| →
          (M.runFrom (M.initCfg x) t).workTapes i z = none) := by
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨hinit, fun _ => by change |(0 : ℤ)| ≤ _; simp, fun _ _ _ => rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨ih_blk, ih_pos, ih_blank⟩ := ih (by omega)
        set ct := M.runFrom (M.initCfg x) t
        set ct1 := M.runFrom (M.initCfg x) (t + 1)
        have hct1_eq : ct1 = M.step ct :=
          Function.iterate_succ_apply' M.step t (M.initCfg x)
        have hwf1 : blocks[t + 1].WellFormed x.length S := hwf blocks[t + 1] (List.getElem_mem ht)
        have hbt : blocks[t] = HistBlock.ofCfg S ct := ih_blk
        have hh_st : (blocks[t + 1].hdr.state, blocks[t + 1].hdr.outSumm) =
            (ct1.state, OutputSummary.summ ct1.output) := by
          rw [hhdrStep t ht, hbt]
          exact hct1_eq ▸ nextHdrStateOut_step M ct
        have hinBits_get : ∀ j < x.length + 2,
            blocks[t + 1].inBits.getD j false = decide (ct1.inputPos.val = j) := by
          intro j hj
          rw [hIn j hj t ht, hbt]
          have h0 : (if j = 0 then false else (HistBlock.ofCfg S ct).inBits.getD (j - 1) false) =
              (if j = 0 then false else decide (ct.inputPos.val = j - 1)) := by
            split_ifs with h
            · rfl
            · rw [HistBlock.ofCfg_getD_inBits S ct (by omega)]
          have h1 : (HistBlock.ofCfg S ct).inBits.getD j false = decide (ct.inputPos.val = j) :=
            HistBlock.ofCfg_getD_inBits S ct hj
          have h2 : (if j = x.length + 1 then false
              else (HistBlock.ofCfg S ct).inBits.getD (j + 1) false) =
              (if j = x.length + 1 then false else decide (ct.inputPos.val = j + 1)) := by
            split_ifs with h
            · rfl
            · rw [HistBlock.ofCfg_getD_inBits S ct (by omega)]
          rw [h0, h1, h2]
          exact hct1_eq ▸ nextInputBit_step M ct (by omega)
        have hwc_get : ∀ (i : Fin k) (u : ℕ), u < 2 * S + 1 →
            blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + u) (none, false) =
              (ct1.workTapes i ((u : ℤ) - S), decide (ct1.workTapePos i = (u : ℤ) - S)) := by
          intro i u hu
          rw [hWork i u hu t ht, hbt]
          have h0 := HistBlock.ofCfg_getD_workCells S ct i hu
          have hp : (if u = 0 then false
              else ((HistBlock.ofCfg S ct).workCells.getD (i.val * (2 * S + 1) + (u - 1))
                (none, false)).2) =
              (if u = 0 then false else decide (ct.workTapePos i = ((u - 1 : ℕ) : ℤ) - S)) := by
            split_ifs with h
            · rfl
            · rw [HistBlock.ofCfg_getD_workCells S ct i (by omega)]
          have hn : (if u + 1 = 2 * S + 1 then false
              else ((HistBlock.ofCfg S ct).workCells.getD (i.val * (2 * S + 1) + (u + 1))
                (none, false)).2) =
              (if u + 1 = 2 * S + 1 then false
                else decide (ct.workTapePos i = ((u + 1 : ℕ) : ℤ) - S)) := by
            split_ifs with h
            · rfl
            · rw [HistBlock.ofCfg_getD_workCells S ct i (by omega)]
          rw [h0, hp, hn]
          exact hct1_eq ▸ nextWorkCell_step M ct S i (ih_pos i) hu
        have hpos_v : ∀ i : Fin k, ∃ v < 2 * S + 1,
            (blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + v) (none, false)).2 = true ∧
              ct1.workTapePos i = (v : ℤ) - S := by
          intro i
          let row := (List.range (2 * S + 1)).map fun u =>
            (blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + u) (none, false)).2
          have hcnt : row.count true = 1 := hwf1.2.2.2 i
          rcases (count_true_eq_one_iff row).mp hcnt with ⟨v, hv_len, hv_eq⟩
          have hv : v < 2 * S + 1 := by simpa [row] using hv_len
          have htrue : (blocks[t + 1].workCells.getD (i.val * (2 * S + 1) + v)
              (none, false)).2 = true := by
            have hv0 := hv_eq v hv_len
            simp only [decide_true, row, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hv, Option.map_some, Option.getD_some] at hv0
            exact hv0
          have hveq : ct1.workTapePos i = (v : ℤ) - S := by
            have := htrue
            rw [hwc_get i v hv] at this
            simpa using this
          exact ⟨v, hv, htrue, hveq⟩
        have hct1_pos : ∀ i : Fin k, |ct1.workTapePos i| ≤ (S : ℤ) := by
          intro i
          rcases hpos_v i with ⟨v, hv, _, hveq⟩
          rw [hveq, abs_le]
          omega
        have hct1_blank : ∀ i : Fin k, ∀ z : ℤ, (S : ℤ) < |z| → ct1.workTapes i z = none := by
          intro i z hz
          rw [hct1_eq]
          cases hq : ct.state with
          | none => rw [M.step_of_halt hq]; exact ih_blank i z hz
          | some q =>
            rw [M.step_workTapes_of_state hq i]
            cases ((M.tr q ct.inputSymbol ct.workTapeSymbols).workTapes i).1 with
            | none => exact ih_blank i z hz
            | some s =>
              have hne_pos : z ≠ ct.workTapePos i := by
                have := ih_pos i
                intro heq; rw [heq] at hz; omega
              dsimp only
              rw [Function.update_of_ne hne_pos]
              exact ih_blank i z hz
        have hinSym : blocks[t + 1].hdr.inSym = ct1.inputSymbol := by
          have htrue := hinBits_get ct1.inputPos.val ct1.inputPos.isLt
          simp only [decide_true] at htrue
          rw [hhdrIn blocks[t + 1] (List.getElem_mem ht) ct1.inputPos.val ct1.inputPos.isLt htrue]
          exact (inputSymbol_eq_inputAt ct1).symm
        have hworkSyms : blocks[t + 1].hdr.workSyms = ct1.workTapeSymbols := by
          funext i
          rcases hpos_v i with ⟨v, hv, htrue, hveq⟩
          have hw := (hhdrWork i blocks[t + 1] (List.getElem_mem ht) v hv htrue).symm
          rw [hwc_get i v hv] at hw
          dsimp only at hw
          rw [hw, ← hveq]
          rfl
        have hhdr_eq : blocks[t + 1].hdr = cfgHeader ct1 :=
          Header.ext (Prod.ext_iff.mp hh_st).1 hinSym hworkSyms (Prod.ext_iff.mp hh_st).2
        have hinBits_eq : blocks[t + 1].inBits = (HistBlock.ofCfg S ct1).inBits := by
          have hwfOf := HistBlock.ofCfg_wellFormed S ct1 hct1_pos
          refine List.ext_getElem (by rw [hwf1.1, hwfOf.1]) fun j hj1 hj2 => ?_
          have hj_lt : j < x.length + 2 := by rw [hwf1.1] at hj1; exact hj1
          have h1 := hinBits_get j hj_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some] at h1
          have h2 := HistBlock.ofCfg_getD_inBits S ct1 hj_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at h2
          exact h1.trans h2.symm
        have hworkCells_eq : blocks[t + 1].workCells = (HistBlock.ofCfg S ct1).workCells := by
          have hwfOf := HistBlock.ofCfg_wellFormed S ct1 hct1_pos
          refine List.ext_getElem (by rw [hwf1.2.2.1, hwfOf.2.2.1]) fun idx hidx1 hidx2 => ?_
          have hidx_lt : idx < k * (2 * S + 1) := by rw [hwf1.2.2.1] at hidx1; exact hidx1
          let i : Fin k := ⟨idx / (2 * S + 1),
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx_lt)⟩
          let u := idx % (2 * S + 1)
          have hu : u < 2 * S + 1 := Nat.mod_lt _ (by omega)
          have hid : i.val * (2 * S + 1) + u = idx := by
            dsimp [i, u]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have h1 := hwc_get i u hu
          rw [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1,
            Option.getD_some] at h1
          have hgd := HistBlock.ofCfg_getD_workCells S ct1 i hu
          rw [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2,
            Option.getD_some] at hgd
          exact h1.trans hgd.symm
        exact ⟨HistBlock.ext hhdr_eq hinBits_eq hworkCells_eq, hct1_pos, hct1_blank⟩
    have hlast : blocks.getLast hne =
        HistBlock.ofCfg S (M.runFrom (M.initCfg x) (blocks.length - 1)) := by
      have hpos_len : 0 < blocks.length := List.length_pos_iff_ne_nil.mpr hne
      rw [List.getLast_eq_getElem hne]
      exact (hInv (blocks.length - 1) (by omega)).1
    rw [hlast] at hacc
    exact ⟨blocks.length - 1, hacc.1, (OutputSummary.summ_eq_oneTrue_iff _).mp hacc.2⟩
  · rintro ⟨m, hmHalt, hmOut⟩
    let blocks : List (HistBlock k Q) :=
      (List.range (m + 1)).map fun t => HistBlock.ofCfg S (M.runFrom (M.initCfg x) t)
    have hne : blocks ≠ [] := by simp [blocks]
    have hwf : ∀ b ∈ blocks, b.WellFormed x.length S := by
      intro b hb
      simp only [blocks, List.mem_map, List.mem_range] at hb
      rcases hb with ⟨t, _, rfl⟩
      exact HistBlock.ofCfg_wellFormed S (M.runFrom (M.initCfg x) t) fun i =>
        le_of_lt (workTapePos_abs_lt_of_runsInSpace M hS hr t i)
    refine ⟨reductionInstance_wellFormed M C d x, encodeWord k Q (blocksWord blocks), ?_⟩
    refine forall_mem_reductionDFAs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (accepts_dfaFmt_iff x.length S _).mpr
        ⟨blocks, hne, hwf, decodeWord_encodeWord k Q _⟩
    · rcases List.exists_cons_of_ne_nil hne with ⟨b₀, rest, hbr⟩
      have hb₀_eq : b₀ = HistBlock.ofCfg S (M.initCfg x) := by
        have hlen : 0 < blocks.length := List.length_pos_iff_ne_nil.mpr hne
        have h0 : blocks[0] = HistBlock.ofCfg S (M.initCfg x) := by
          simp only [blocks, List.getElem_map, List.getElem_range]
          rfl
        simpa [hbr] using h0
      rw [hbr]
      exact (accepts_dfaInit_iff M x S b₀ rest
        (hwf b₀ (by rw [hbr]; exact List.mem_cons_self))).mpr
        (by rw [hb₀_eq, HistBlock.ofCfg_toList])
    · refine (accepts_dfaAcc_iff blocks hne).mpr ?_
      have hlast : blocks.getLast hne = HistBlock.ofCfg S (M.runFrom (M.initCfg x) m) := by
        rw [List.getLast_eq_getElem hne]
        simp [blocks]
      rw [hlast]
      exact ⟨hmHalt, (OutputSummary.summ_eq_oneTrue_iff _).mpr hmOut⟩
    · refine (accepts_dfaHdrIn_iff x S blocks hwf).mpr ?_
      intro b hb j hj hbit
      rcases List.mem_map.mp hb with ⟨t, _, rfl⟩
      rw [HistBlock.ofCfg_getD_inBits S _ hj, decide_eq_true_eq] at hbit
      rw [HistBlock.ofCfg_hdr, cfgHeader_inSym, ← hbit]
      exact inputSymbol_eq_inputAt (M.runFrom (M.initCfg x) t)
    · intro isOdd
      have hstep := (accepts_dfaHdrStep_iff M x.length S blocks hne hwf).mpr fun t ht => by
        have ht' : t + 1 < m + 1 := by simpa [blocks] using ht
        simp only [blocks, List.getElem_map, List.getElem_range]
        have hstep : M.runFrom (M.initCfg x) (t + 1) = M.step (M.runFrom (M.initCfg x) t) :=
          Function.iterate_succ_apply' M.step t (M.initCfg x)
        rw [HistBlock.ofCfg_hdr, HistBlock.ofCfg_hdr, hstep]
        exact (nextHdrStateOut_step M (M.runFrom (M.initCfg x) t)).symm
      cases isOdd <;> [exact hstep.1; exact hstep.2]
    · intro i
      refine (accepts_dfaHdrWork_iff i x.length S blocks hwf).mpr ?_
      intro b hb u hu hbit
      rcases List.mem_map.mp hb with ⟨t, _, rfl⟩
      rw [HistBlock.ofCfg_getD_workCells S _ i hu] at hbit ⊢
      dsimp only at hbit ⊢
      have heq_pos : (M.runFrom (M.initCfg x) t).workTapePos i = (u : ℤ) - S :=
        of_decide_eq_true hbit
      rw [HistBlock.ofCfg_hdr, cfgHeader_workSyms, ← heq_pos]
      rfl
    · intro j hj isOdd
      have hin := (accepts_dfaIn_iff M x.length j S hj blocks hne hwf).mpr fun t ht => by
        have ht' : t + 1 < m + 1 := by simpa [blocks] using ht
        simp only [blocks, List.getElem_map, List.getElem_range]
        set ct := M.runFrom (M.initCfg x) t
        have hstep : M.runFrom (M.initCfg x) (t + 1) = M.step ct :=
          Function.iterate_succ_apply' M.step t (M.initCfg x)
        have h0 : (if j = 0 then false else (HistBlock.ofCfg S ct).inBits.getD (j - 1) false) =
            (if j = 0 then false else decide (ct.inputPos.val = j - 1)) := by
          split_ifs with h
          · rfl
          · rw [HistBlock.ofCfg_getD_inBits S ct (by omega)]
        have h1 : (HistBlock.ofCfg S ct).inBits.getD j false = decide (ct.inputPos.val = j) :=
          HistBlock.ofCfg_getD_inBits S ct hj
        have h2 : (if j = x.length + 1 then false
            else (HistBlock.ofCfg S ct).inBits.getD (j + 1) false) =
            (if j = x.length + 1 then false else decide (ct.inputPos.val = j + 1)) := by
          split_ifs with h
          · rfl
          · rw [HistBlock.ofCfg_getD_inBits S ct (by omega)]
        rw [h0, h1, h2, HistBlock.ofCfg_getD_inBits S (M.runFrom (M.initCfg x) (t + 1)) hj, hstep]
        exact (nextInputBit_step M ct (by omega : j ≤ x.length + 1)).symm
      cases isOdd <;> [exact hin.1; exact hin.2]
    · intro i u hu isOdd
      have hwk := (accepts_dfaWork_iff M i x.length S u hu blocks hne hwf).mpr fun t ht => by
        have ht' : t + 1 < m + 1 := by simpa [blocks] using ht
        simp only [blocks, List.getElem_map, List.getElem_range]
        set ct := M.runFrom (M.initCfg x) t
        have hstep : M.runFrom (M.initCfg x) (t + 1) = M.step ct :=
          Function.iterate_succ_apply' M.step t (M.initCfg x)
        have hp : (if u = 0 then false
            else ((HistBlock.ofCfg S ct).workCells.getD (i.val * (2 * S + 1) + (u - 1))
              (none, false)).2) =
            (if u = 0 then false else decide (ct.workTapePos i = ((u - 1 : ℕ) : ℤ) - S)) := by
          split_ifs with h
          · rfl
          · rw [HistBlock.ofCfg_getD_workCells S ct i (by omega)]
        have hn : (if u + 1 = 2 * S + 1 then false
            else ((HistBlock.ofCfg S ct).workCells.getD (i.val * (2 * S + 1) + (u + 1))
              (none, false)).2) =
            (if u + 1 = 2 * S + 1 then false
              else decide (ct.workTapePos i = ((u + 1 : ℕ) : ℤ) - S)) := by
          split_ifs with h
          · rfl
          · rw [HistBlock.ofCfg_getD_workCells S ct i (by omega)]
        rw [HistBlock.ofCfg_getD_workCells S (M.runFrom (M.initCfg x) (t + 1)) i hu,
          HistBlock.ofCfg_getD_workCells S ct i hu, hp, hn, hstep]
        exact (nextWorkCell_step M ct S i
          (le_of_lt (workTapePos_abs_lt_of_runsInSpace M hS hr t i)) hu).symm
      cases isOdd <;> [exact hwk.1; exact hwk.2]

private lemma computes_bool_eq_of_computes {k : ℕ} {State : Type*}
    (M : MultiTapeTM k Bool State) {x : List Bool} {b : Bool}
    (hb : M.Computes x [b]) :
    M.Computes x [true] ↔ b = true := by
  constructor
  · rintro ⟨u, huH, huO⟩
    rcases hb with ⟨v, hvH, hvO⟩
    have hmax := M.runFrom_eq_of_halt (M.initCfg x) (le_max_left u v) huH
    have hmax' := M.runFrom_eq_of_halt (M.initCfg x) (le_max_right u v) hvH
    have heq : (M.runFrom (M.initCfg x) u).output = (M.runFrom (M.initCfg x) v).output :=
      congrArg Cfg.output (hmax.symm.trans hmax')
    rw [huO, hvO] at heq
    simpa using heq.symm
  · rintro rfl
    exact hb

/-- **Theorem (`PSPACE`-Hardness)**: `dfaIntersection` is `PSPACE`-hard under polynomial-time
many-one reductions with respect to `encDFAIntersection`. -/
theorem pspaceHard_dfaIntersection :
    PSPACEHard encDFAIntersection dfaIntersection := by
  intro α enc A hA
  rcases hA with ⟨f, ⟨t, s, hs, hcomp, _⟩, hfA⟩
  rcases Cslib.polynomiallyBounded_iff_le.mp hs with ⟨C, d, hCd⟩
  rcases hcomp with ⟨k, State, hFin, M, hruns⟩
  have : Fintype State := Fintype.ofFinite State
  classical
  refine ⟨fun a => reductionInstance M C d (enc a), ?_, fun a => ?_⟩
  · exact (computableInPolyTime_reductionInstance M C d).comp
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := enc)))
  · have ha := hruns a
    have hr_le : s (enc a).length ≤ reductionSpace C d (enc a).length :=
      le_trans (hCd (enc a).length) (le_max_right 1 _)
    have hr : M.RunsInSpace (enc a) (reductionSpace C d (enc a).length) :=
      ha.2.2.mono hr_le
    rw [mem_dfaIntersection_reductionInstance_iff M C d (enc a) hr]
    have hcomp_b : M.Computes (enc a) [f a] := ha.1
    rw [computes_bool_eq_of_computes M hcomp_b]
    exact hfA a

/-- **Theorem (`PSPACE`-Completeness)**: `dfaIntersection` is `PSPACE`-complete under
polynomial-time many-one reductions with respect to `encDFAIntersection`. -/
theorem pspaceComplete_dfaIntersection :
    PSPACEComplete encDFAIntersection dfaIntersection :=
  ⟨mem_PSPACE_dfaIntersection, pspaceHard_dfaIntersection⟩

end PaperLib
