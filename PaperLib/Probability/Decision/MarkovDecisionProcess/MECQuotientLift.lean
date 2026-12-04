module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponent
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponentLimit
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponentReachability
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.MECQuotient
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Forward Scheduler Correspondence and Witnesses for the MEC Quotient

Establishes the forward terminal reachability and end-component trapping correspondence across all
history-dependent randomized schedulers from a finite MDP `M` with pairwise disjoint action sets
to its trap-state maximal end component quotient `M.mecQuotient hdisj` (de Alfaro 1997;
Baier–Piribauer–Ziemek, LICS 2018), together with concrete non-degenerate witnesses under standard
Lean axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.isEntryHist_of_compressHistory_eq_state`,
  `ProbabilityTheory.EnabledFiniteMDP.entryPrefix_unique_of_inMECWith`,
  `ProbabilityTheory.EnabledFiniteMDP.entryProb_snoc_act_decomp`,
  `ProbabilityTheory.EnabledFiniteMDP.staysInSomeECEvent_eq_of_terminal_eq`: compressed-history
  entry-prefix factorization, step-wise entry decomposition, and trap-mass conservation helpers.
- `ProbabilityTheory.EnabledFiniteMDP.exists_mecQuotient_scheduler_terminal_eq`: forward
  preservation of
  terminal-state reachability probabilities and end-component trapping mass from `M` to
  `M.mecQuotient hdisj`.
- `ProbabilityTheory.exampleDisjointMECMDP`,
  `ProbabilityTheory.exampleDisjointMECMDP_pairwiseDisjointActions`,
  `ProbabilityTheory.exampleDisjointMECMDP_mecQuotient_hasNoEndComponents`,
  `ProbabilityTheory.exampleDisjointMECMDP_mecQuotient_eventProbInit_terminal`: concrete
  non-degenerate witnesses for the trap-state MEC quotient and scheduler correspondence.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

universe u v

namespace ProbabilityTheory

namespace EnabledFiniteMDP

/-! ### Forward scheduler construction: `M` to `M.mecQuotient hdisj` -/

section ForwardCorrespondence

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- A valid initial path whose compressed quotient history equals `hQ` and whose final state
is a non-MEC state `s` is an entry history for `hQ`. -/
theorem isEntryHist_of_compressHistory_eq_state (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (s : {s : S // ¬ M.inSomeMEC s}) (h : FiniteHistory S A)
    (hp : M.IsMDPPath h) (hh : h.head = M.init) (hcomp : M.compressHistory h = hQ)
    (hlast : h.histLast = s.1) : M.IsEntryHist hQ h := by
  refine (M.isEntryHist_iff hQ h).mpr ⟨hp, hh, hcomp, ?_⟩
  cases h1 : h using FiniteHistory.induction_snoc with
  | hsingle s₀ => exact Or.inl (FiniteHistory.steps_histSingleton s₀)
  | hsnoc pref a t' =>
    right
    have hlast' : t' = s.1 := by simpa [h1] using hlast
    have hp' := hp
    rw [h1, EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp'
    have hout : ¬ M.isInternalMECStep pref.histLast a := by
      intro hin
      rcases (M.isInternalMECStep_iff).mp hin with ⟨E, _, hmem⟩
      exact s.2 ((M.inSomeMEC_iff).mpr
        ⟨E.1, E.2, hlast' ▸ E.2.isEndComponent.ec_closed hmem hp'.2⟩)
    refine ⟨pref, a, t', rfl, fun hEq ↦ ?_⟩
    have hc : M.compressHistory (pref.histSnoc a t') = M.compressHistory h := by rw [h1]
    rw [M.compressHistory_snoc_of_not_internal pref t' hout, hcomp, hEq] at hc
    have hlen := congrArg FiniteHistory.histLength hc
    rw [FiniteHistory.histLength_histSnoc] at hlen
    exact Nat.succ_ne_self _ hlen

/-- Every history in `M` compressing to `hQ` and ending in `ecStates E.1` factors uniquely into
an entry history prefix for `hQ` followed by internal steps remaining in `E`. -/
theorem entryPrefix_unique_of_inMECWith (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (E : {E : Set (S × A) // M.IsMEC E}) (hlastQ : hQ.histLast = .mec E)
    (h : FiniteHistory S A) (hIn : M.InMECWith hQ E h) :
    ∃! h₀ : {h₀ : FiniteHistory S A // M.IsEntryHist hQ h₀}, ∃ l : List (A × S),
      h = ⟨h₀.1.head, h₀.1.steps ++ l⟩ ∧
      (∀ i ≤ l.length, M.InMECWith hQ E ⟨h₀.1.head, h₀.1.steps ++ l.take i⟩) := by
  let H_ent := {h₀ : FiniteHistory S A // M.IsEntryHist hQ h₀}
  rcases (M.inMECWith_iff hQ E h).mp hIn with ⟨hp, hhead, hcomp, hlast⟩
  have hex : ∃ (h₀ : H_ent) (l : List (A × S)),
      h = ⟨h₀.1.head, h₀.1.steps ++ l⟩ ∧
      (∀ i ≤ l.length, M.InMECWith hQ E ⟨h₀.1.head, h₀.1.steps ++ l.take i⟩) := by
    induction h using FiniteHistory.induction_snoc with
    | hsingle s =>
      have hEq0 : (⟨(FiniteHistory.histSingleton s : FiniteHistory S A).head,
          (FiniteHistory.histSingleton s : FiniteHistory S A).steps ++ []⟩ :
          FiniteHistory S A) = FiniteHistory.histSingleton s := by
        ext <;> simp [FiniteHistory.histSingleton_def]
      refine ⟨⟨FiniteHistory.histSingleton s, (M.isEntryHist_iff hQ _).mpr
        ⟨hp, hhead, hcomp, Or.inl (FiniteHistory.steps_histSingleton s)⟩⟩, [], hEq0.symm, ?_⟩
      intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [List.take_zero, hEq0]
      exact (M.inMECWith_iff hQ E _).mpr ⟨hp, hhead, hcomp, hlast⟩
    | hsnoc pref a t ih =>
      rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp
      by_cases hcompPref : M.compressHistory pref = hQ
      · have hlastPref : pref.histLast ∈ ecStates E.1 := by
          have hproj : M.mecQuotientProj pref.histLast = .mec E := by
            rw [← M.compressHistory_last_of_isPath hp.1, hcompPref, hlastQ]
          exact (M.mecQuotientProj_eq_mec_iff pref.histLast E).mp hproj
        have hprefIn : M.InMECWith hQ E pref :=
          (M.inMECWith_iff hQ E pref).mpr ⟨hp.1, by simpa using hhead, hcompPref, hlastPref⟩
        obtain ⟨h₀, l, hprefEq, hprefInv⟩ :=
          ih hprefIn hp.1 (by simpa using hhead) hcompPref hlastPref
        refine ⟨h₀, l ++ [(a, t)], ?_, ?_⟩
        · rw [FiniteHistory.histSnoc_def, hprefEq, List.append_assoc]
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · have hEq : (⟨h₀.1.head, h₀.1.steps ++ (l ++ [(a, t)]).take (l.length + 1)⟩ :
                FiniteHistory S A) = pref.histSnoc a t := by
              rw [List.take_of_length_le (by simp), ← List.append_assoc]
              refine FiniteHistory.ext (by simp [hprefEq]) ?_
              rw [FiniteHistory.steps_histSnoc, hprefEq]
            rw [hEq]
            exact (M.inMECWith_iff hQ E _).mpr
              ⟨(M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp, hlast⟩
          · have hile : i ≤ l.length := Nat.lt_succ_iff.mp hlt
            rw [List.take_append_of_le_length hile]
            exact hprefInv i hile
      · have hEq0 : pref.histSnoc a t =
            ⟨(pref.histSnoc a t).head, (pref.histSnoc a t).steps ++ []⟩ := by
          ext <;> simp
        refine ⟨⟨pref.histSnoc a t, (M.isEntryHist_iff hQ _).mpr
          ⟨(M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp,
            Or.inr ⟨pref, a, t, rfl, hcompPref⟩⟩⟩, [], hEq0, ?_⟩
        intro i hi
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        rw [List.take_zero, ← hEq0]
        exact (M.inMECWith_iff hQ E _).mpr
          ⟨(M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp, hlast⟩
  rcases hex with ⟨h₀, l, hEq, hInv⟩
  refine ⟨h₀, ⟨l, hEq, hInv⟩, ?_⟩
  rintro h₁ ⟨l₁, hEq₁, hInv₁⟩
  have huniq : ∀ (x y : H_ent) (lx ly : List (A × S)),
      (⟨x.1.head, x.1.steps ++ lx⟩ : FiniteHistory S A) = ⟨y.1.head, y.1.steps ++ ly⟩ →
      (∀ i ≤ ly.length, M.InMECWith hQ E ⟨y.1.head, y.1.steps ++ ly.take i⟩) →
      y.1.steps.length ≤ x.1.steps.length →
      x = y := by
    intro x y lx ly hxy hyInv hyx
    have hxEnt := (M.isEntryHist_iff hQ x.1).mp x.2
    have hyEnt := (M.isEntryHist_iff hQ y.1).mp y.2
    rcases hxEnt.2.2.2 with hnil | ⟨pref, a, t, hsnoc, hne⟩
    · have hyl : y.1.steps.length = 0 := by rw [hnil, List.length_nil] at hyx; omega
      exact Subtype.ext (FiniteHistory.ext (hxEnt.2.1.trans hyEnt.2.1.symm)
        (hnil.trans (List.length_eq_zero_iff.mp hyl).symm))
    · by_cases hlt : y.1.steps.length < x.1.steps.length
      · have hlePref : y.1.steps.length ≤ pref.steps.length := by
          rw [hsnoc, FiniteHistory.steps_histSnoc, List.length_append, List.length_singleton] at hlt
          omega
        let d := pref.steps.length - y.1.steps.length
        have hlenSteps : x.1.steps.length + lx.length = y.1.steps.length + ly.length := by
          have := congrArg (fun z : FiniteHistory S A ↦ z.steps.length) hxy
          simpa using this
        have hprefLt : pref.steps.length < x.1.steps.length := by
          rw [hsnoc, FiniteHistory.steps_histSnoc, List.length_append, List.length_singleton]; omega
        have hdLe : d ≤ ly.length := by omega
        have hyInvD := (M.inMECWith_iff hQ E _).mp (hyInv d hdLe)
        have hprefEq : pref = ⟨y.1.head, y.1.steps ++ ly.take d⟩ := by
          have hstepsXY : x.1.steps ++ lx = y.1.steps ++ ly :=
            congrArg FiniteHistory.steps hxy
          have htakeXY := congrArg (List.take pref.steps.length) hstepsXY
          have hleft : (x.1.steps ++ lx).take pref.steps.length = pref.steps := by
            rw [hsnoc, FiniteHistory.steps_histSnoc, List.append_assoc,
              List.take_append_of_le_length le_rfl, List.take_length]
          have hright : (y.1.steps ++ ly).take pref.steps.length =
              y.1.steps ++ ly.take d := by
            rw [List.take_append, List.take_of_length_le hlePref]
          have hpHead : pref.head = y.1.head := by
            have hhx := hxEnt.2.1
            rw [hsnoc, FiniteHistory.head_histSnoc] at hhx
            exact hhx.trans hyEnt.2.1.symm
          exact FiniteHistory.ext hpHead (hleft.symm.trans (htakeXY.trans hright))
        rw [← hprefEq] at hyInvD
        exact absurd hyInvD.2.2.1 hne
      · have hEqLen : y.1.steps.length = x.1.steps.length := by omega
        have hstepsXY := congrArg (List.take x.1.steps.length) (congrArg FiniteHistory.steps hxy)
        rw [List.take_left, ← hEqLen, List.take_left] at hstepsXY
        exact Subtype.ext (FiniteHistory.ext (hxEnt.2.1.trans hyEnt.2.1.symm) hstepsXY)
  rcases le_total h₁.1.steps.length h₀.1.steps.length with hle | hle
  · exact (huniq h₀ h₁ l l₁ (hEq.symm.trans hEq₁) hInv₁ hle).symm
  · exact huniq h₁ h₀ l₁ l (hEq₁.symm.trans hEq) hInv hle

private noncomputable def forwardQuotientPMFAux (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (q : MECQuotientState M) (hlast : hQ.histLast = q) :
    PMF (MECQuotientAction A) := by
  classical
  cases q with
  | bot => exact PMF.pure .tau
  | state s =>
    by_cases hnt : ¬ M.IsMDPTerminal s.1
    · let H_s := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
        M.compressHistory h = hQ ∧ h.histLast = s.1}
      let w : H_s → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (M.pathProb σ h.1)
      let W : ℝ≥0∞ := ∑' h : H_s, w h
      by_cases hpos : 0 < W
      · have hWneTop : W ≠ ⊤ := by
          let H_ent := {h : FiniteHistory S A // M.IsEntryHist hQ h}
          let hsub : H_s → H_ent := fun h ↦
            ⟨h.1, isEntryHist_of_compressHistory_eq_state M hQ s h.1
              h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
          have hinj : Function.Injective hsub := by
            rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
            cases hxy
            rfl
          have hle : W ≤ M.entryProb σ hQ := by
            rw [entryProb_def]
            convert tsum_comp_le_tsum_of_injective hinj
              (fun h : H_ent ↦ ENNReal.ofReal (M.pathProb σ h.1))
          have hEntLe1 : M.entryProb σ hQ ≤ 1 := M.entryProb_le_one σ hQ
          exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hEntLe1) hle
        let f : MECQuotientAction A → ℝ≥0∞
          | .act a => (∑' h : H_s, w h * σ.choose h.1 a) / W
          | .tau => 0
        have hsum : ∑ α : MECQuotientAction A, f α = 1 := by
          have hsumA : ∑ a : A, f (.act a) = 1 := by
            simp only [f]
            rw [← ENNReal.sum_div, ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
            have hone : ∀ h : H_s, (∑ a : A, w h * σ.choose h.1 a) = w h := fun h ↦ by
              rw [← Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional A),
                PMF.tsum_coe, mul_one]
            simp_rw [hone]
            exact ENNReal.div_self hpos.ne' hWneTop
          have htot : (∑ α : MECQuotientAction A, f α) =
              f .tau + ∑ a : A, f (.act a) := by
            let e : (Unit ⊕ A) ≃ MECQuotientAction A :=
              { toFun := fun | Sum.inl () => .tau | Sum.inr a => .act a
                invFun := fun | .tau => Sum.inl () | .act a => Sum.inr a
                left_inv := fun x ↦ by rcases x with ⟨⟩ | a <;> rfl
                right_inv := fun α ↦ by cases α <;> rfl }
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
            rfl
          rw [htot, hsumA]; simp [f]
        exact PMF.ofFintype f hsum
      · exact PMF.pure (.act (M.not_isMDPTerminal_iff_nonempty.mp hnt).some)
    · exact PMF.pure .tau
  | mec E =>
    let H_E := {h : FiniteHistory S A // M.InMECWith hQ E h}
    let w : H_E → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (M.pathProb σ h.1)
    let OutA : Finset A := Finset.univ.filter (fun a ↦ M.IsMECOutgoingAction E.1 a)
    let exitMass : ℝ≥0∞ := ∑' h : H_E, w h * ∑ a ∈ OutA, σ.choose h.1 a
    let ent := M.entryProb σ hQ
    by_cases hpos : 0 < ent
    · have hentNeTop : ent ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (M.entryProb_le_one σ hQ)
      have hexitLe : exitMass ≤ ent := M.entryProb_inMEC_le hdisj σ hQ E hlast
      let f : MECQuotientAction A → ℝ≥0∞
        | .act a => if a ∈ OutA then (∑' h : H_E, w h * σ.choose h.1 a) / ent else 0
        | .tau => (ent - exitMass) / ent
      have hsum : ∑ α : MECQuotientAction A, f α = 1 := by
        have hsumAct : (∑ a : A, f (.act a)) = exitMass / ent := by
          simp only [f, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← ENNReal.sum_div, ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
          refine congrArg (· / ent) (tsum_congr fun h ↦ (Finset.mul_sum OutA _ _).symm)
        have htot : (∑ α : MECQuotientAction A, f α) = f .tau + ∑ a : A, f (.act a) := by
          let e : (Unit ⊕ A) ≃ MECQuotientAction A :=
            { toFun := fun | Sum.inl () => .tau | Sum.inr a => .act a
              invFun := fun | .tau => Sum.inl () | .act a => Sum.inr a
              left_inv := fun x ↦ by rcases x with ⟨⟩ | a <;> rfl
              right_inv := fun α ↦ by cases α <;> rfl }
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
          rfl
        rw [htot, hsumAct]
        dsimp only [f]
        rw [ENNReal.div_add_div_same, tsub_add_cancel_of_le hexitLe,
          ENNReal.div_self hpos.ne' hentNeTop]
      exact PMF.ofFintype f hsum
    · exact PMF.pure .tau

private noncomputable def forwardQuotientPMF (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A)) :
    PMF (MECQuotientAction A) :=
  forwardQuotientPMFAux M hdisj σ hQ hQ.histLast rfl

private theorem forwardQuotientPMFAux_congr (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    {q₁ q₂ : MECQuotientState M} (h₁ : hQ.histLast = q₁) (h₂ : hQ.histLast = q₂) (hq : q₁ = q₂) :
    forwardQuotientPMFAux M hdisj σ hQ q₁ h₁ = forwardQuotientPMFAux M hdisj σ hQ q₂ h₂ := by
  subst hq
  rfl

private noncomputable def forwardQuotientScheduler (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M) :
    MDPScheduler (M.mecQuotient hdisj) where
  choose hQ := forwardQuotientPMF M hdisj σ hQ
  choose_support hQ hnt α hpos := by
    classical
    change 0 < (forwardQuotientPMFAux M hdisj σ hQ hQ.histLast rfl) α at hpos
    cases hq : hQ.histLast with
    | bot =>
      rw [hq] at hnt
      exact absurd (M.mecQuotient_isTerminal_bot hdisj) hnt
    | state s =>
      rw [hq] at hnt
      rw [forwardQuotientPMFAux_congr M hdisj σ hQ rfl hq hq] at hpos
      have hnts : ¬ M.IsMDPTerminal s.1 :=
        mt (M.mecQuotient_isTerminal_state_iff hdisj s).mpr hnt
      dsimp only [forwardQuotientPMFAux] at hpos
      split_ifs at hpos
      · cases α with
        | tau => simp [PMF.ofFintype_apply] at hpos
        | act a =>
          simp only [PMF.ofFintype_apply, ENNReal.div_pos_iff] at hpos
          rw [M.mecQuotient_enabled_state_iff hdisj s (.act a)]
          refine ⟨a, rfl, ?_⟩
          by_contra haNot
          have hz : ∀ h : {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
              M.compressHistory h = hQ ∧ h.histLast = s.1},
              ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a = 0 := by
            intro h
            have hc0 : σ.choose h.1 a = 0 := by
              by_contra hc
              exact haNot (h.2.2.2.2 ▸ σ.choose_support h.1 (h.2.2.2.2.symm ▸ hnts) a
                (pos_iff_ne_zero.mpr hc))
            rw [hc0, mul_zero]
          simp [hz] at hpos
      · have hEq : α = .act (M.not_isMDPTerminal_iff_nonempty.mp hnts).some := by
          by_contra hne; simp [PMF.pure_apply, hne] at hpos
        rw [hEq, M.mecQuotient_enabled_state_iff hdisj s]
        exact ⟨_, rfl, (M.not_isMDPTerminal_iff_nonempty.mp hnts).some_mem⟩
    | mec E =>
      rw [forwardQuotientPMFAux_congr M hdisj σ hQ rfl hq hq] at hpos
      dsimp only [forwardQuotientPMFAux] at hpos
      split_ifs at hpos with hent
      · cases α with
        | tau =>
          rw [M.mecQuotient_enabled_mec_iff hdisj E .tau]
          exact Or.inl rfl
        | act a =>
          simp only [PMF.ofFintype_apply] at hpos
          split_ifs at hpos with haOut
          · rw [M.mecQuotient_enabled_mec_iff hdisj E (.act a)]
            exact Or.inr ⟨a, rfl, (Finset.mem_filter.mp haOut).2⟩
          · simp at hpos
      · have _ := hent
        have hEq : α = .tau := by by_contra hne; simp [PMF.pure_apply, hne] at hpos
        rw [hEq, M.mecQuotient_enabled_mec_iff hdisj E .tau]
        exact Or.inl rfl

/-- Step-wise entry-probability decomposition along a non-trap action extension
`prefQ.histSnoc (.act a) q'`. -/
theorem entryProb_snoc_act_decomp (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (prefQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (a : A) (q' : MECQuotientState M) :
    M.entryProb σ (prefQ.histSnoc (.act a) q') =
      ∑' (h : {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
        M.compressHistory h = prefQ ∧ ¬ M.isInternalMECStep h.histLast a}),
        ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
          ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) := by
  classical
  let H_ent2 := {h : FiniteHistory S A // M.IsEntryHist (prefQ.histSnoc (.act a) q') h}
  let H_pre := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
    M.compressHistory h = prefQ ∧ ¬ M.isInternalMECStep h.histLast a}
  have hstepEq : ∀ h : H_pre,
      ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
        ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) =
      ∑ t : {t : S // M.mecQuotientProj t = q'},
        ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a t.1)) := by
    intro h
    have hneTopS : σ.choose h.1 a ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have htermT : ∀ t : S,
        ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a t)) =
          ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
            ENNReal.ofReal (M.trans h.1.histLast a t) := fun t ↦ by
      rw [EnabledFiniteMDP.pathProb_snoc,
        ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ h.1) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (M.pathProb_nonneg σ h.1), ENNReal.ofReal_toReal hneTopS]
    rw [M.transSet_eq_sum_filter,
      ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ M.trans_nonneg h.1.histLast a t),
      Finset.mul_sum]
    let f1 : S → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
        ENNReal.ofReal (M.trans h.1.histLast a t)
    let f2 : S → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a t))
    have hfEq : ∀ t : S, f1 t = f2 t := fun t ↦ (htermT t).symm
    change (∑ t ∈ Finset.univ.filter (fun t : S ↦ M.mecQuotientProj t = q'), f1 t) =
      ∑ t : {t : S // M.mecQuotientProj t = q'}, f2 t.1
    simp_rw [hfEq]
    exact Finset.sum_subtype (Finset.univ.filter fun t : S ↦ M.mecQuotientProj t = q')
      (fun t ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f2
  have hexSnoc : ∀ h : FiniteHistory S A, M.IsEntryHist (prefQ.histSnoc (.act a) q') h →
      ∃ (pref : FiniteHistory S A) (a' : A) (t : S),
        h = pref.histSnoc a' t ∧ M.compressHistory pref ≠ prefQ.histSnoc (.act a) q' := by
    intro h hEnt
    rcases (M.isEntryHist_iff _ _).mp hEnt with
      ⟨_, _, hcomp, hnil | ⟨pref, a', t, hEq, hne⟩⟩
    · exfalso
      have h0 : h = FiniteHistory.histSingleton h.head :=
        FiniteHistory.ext (FiniteHistory.head_histSingleton h.head).symm
          (hnil.trans (FiniteHistory.steps_histSingleton h.head).symm)
      rw [h0, M.compressHistory_singleton] at hcomp
      have hlen := congrArg FiniteHistory.histLength hcomp
      simp at hlen
    · exact ⟨pref, a', t, hEq, hne⟩
  let eInv : H_ent2 →
      (Σ h : H_pre, {t : S // M.mecQuotientProj t = q' ∧ 0 < M.trans h.1.histLast a t}) :=
    fun ⟨h, hEnt⟩ ↦
      let pref := Classical.choose (hexSnoc h hEnt)
      let a' := Classical.choose (Classical.choose_spec (hexSnoc h hEnt))
      let t := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (hexSnoc h hEnt)))
      have hSpec : h = pref.histSnoc a' t ∧
          M.compressHistory pref ≠ prefQ.histSnoc (.act a) q' :=
        Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hexSnoc h hEnt)))
      have hEnt' := (M.isEntryHist_iff _ _).mp hEnt
      have hp : M.IsMDPPath (pref.histSnoc a' t) := hSpec.1 ▸ hEnt'.1
      have hp' := (M.isMDPPath_histSnoc_iff pref a' t).mp hp
      have hout : ¬ M.isInternalMECStep pref.histLast a' := by
        intro hin
        have hcomp := hEnt'.2.2.1
        rw [hSpec.1, M.compressHistory_snoc_of_internal pref t hin] at hcomp
        exact hSpec.2 hcomp
      have hcomp : M.compressHistory (pref.histSnoc a' t) = prefQ.histSnoc (.act a) q' :=
        hSpec.1 ▸ hEnt'.2.2.1
      have hsnocQ := FiniteHistory.histSnoc_inj.mp
        ((M.compressHistory_snoc_of_not_internal pref t hout).symm.trans hcomp)
      have haEq : a' = a := MECQuotientAction.act.inj hsnocQ.2.1
      have hh : pref.head = M.init := by
        have hh0 := hEnt'.2.1
        rw [hSpec.1, FiniteHistory.head_histSnoc] at hh0
        exact hh0
      ⟨⟨pref, hp'.1, hh, hsnocQ.1, haEq ▸ hout⟩,
        ⟨t, hsnocQ.2.2, Eq.subst (motive := fun x ↦ 0 < M.trans pref.histLast x t) haEq hp'.2⟩⟩
  let eTo : (Σ h : H_pre, {t : S // M.mecQuotientProj t = q' ∧ 0 < M.trans h.1.histLast a t}) →
      H_ent2 :=
    fun ⟨⟨h, hp, hh, hcomp, hout⟩, ⟨t, htq, hpos⟩⟩ ↦
      ⟨h.histSnoc a t, (M.isEntryHist_iff _ _).mpr
        ⟨(M.isMDPPath_histSnoc_iff h a t).mpr ⟨hp, hpos⟩, by simpa using hh,
          by rw [M.compressHistory_snoc_of_not_internal h t hout, hcomp, htq],
          Or.inr ⟨h, a, t, rfl, fun hEq ↦ by
            rw [hcomp] at hEq
            have hlen := congrArg FiniteHistory.histLength hEq
            simp at hlen⟩⟩⟩
  have heLeft : ∀ x, eInv (eTo x) = x := by
    rintro ⟨⟨h, hp, hh, hcomp, hout⟩, ⟨t, htq, hpos⟩⟩
    have hSpec := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hexSnoc (eTo ⟨⟨h, hp, hh, hcomp, hout⟩,
        ⟨t, htq, hpos⟩⟩).1 (eTo ⟨⟨h, hp, hh, hcomp, hout⟩, ⟨t, htq, hpos⟩⟩).2)))
    obtain ⟨hEq1, _, hEq3⟩ := FiniteHistory.histSnoc_inj.mp hSpec.1
    have h1 : (eInv (eTo ⟨⟨h, hp, hh, hcomp, hout⟩, ⟨t, htq, hpos⟩⟩)).1 =
        ⟨h, hp, hh, hcomp, hout⟩ :=
      Subtype.ext hEq1.symm
    have h2 : (eInv (eTo ⟨⟨h, hp, hh, hcomp, hout⟩, ⟨t, htq, hpos⟩⟩)).2 ≍
        (⟨t, htq, hpos⟩ : {u : S // M.mecQuotientProj u = q' ∧
          0 < M.trans h.histLast a u}) := by
      have hP : ∀ (x : H_pre)
          (y : {u : S // M.mecQuotientProj u = q' ∧ 0 < M.trans x.1.histLast a u}),
          x = ⟨h, hp, hh, hcomp, hout⟩ → y.1 = t →
          y ≍ (⟨t, htq, hpos⟩ :
            {u : S // M.mecQuotientProj u = q' ∧ 0 < M.trans h.histLast a u}) := by
        rintro x ⟨y, hy1, hy2⟩ rfl rfl
        exact HEq.rfl
      exact hP _ _ h1 hEq3.symm
    exact Sigma.ext h1 h2
  have heRight : ∀ y, eTo (eInv y) = y := by
    rintro ⟨h, hEnt⟩
    have hSpec := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hexSnoc h hEnt)))
    let pref0 := Classical.choose (hexSnoc h hEnt)
    let a0 := Classical.choose (Classical.choose_spec (hexSnoc h hEnt))
    let t0 := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hexSnoc h hEnt)))
    have ha' : a0 = a := by
      have hEnt' := (M.isEntryHist_iff _ _).mp hEnt
      have hout : ¬ M.isInternalMECStep pref0.histLast a0 := by
        intro hin
        have hcomp := hEnt'.2.2.1
        rw [hSpec.1, M.compressHistory_snoc_of_internal _ _ hin] at hcomp
        exact hSpec.2 hcomp
      have hcomp : M.compressHistory (pref0.histSnoc a0 t0) = prefQ.histSnoc (.act a) q' :=
        hSpec.1 ▸ hEnt'.2.2.1
      have hsnocQ := FiniteHistory.histSnoc_inj.mp
        ((M.compressHistory_snoc_of_not_internal _ _ hout).symm.trans hcomp)
      exact MECQuotientAction.act.inj hsnocQ.2.1
    refine Subtype.ext ?_
    have h3 : pref0.histSnoc a t0 = pref0.histSnoc a0 t0 :=
      congrArg (fun x ↦ pref0.histSnoc x t0) ha'.symm
    exact h3.trans hSpec.1.symm
  let e : (Σ h : H_pre, {t : S // M.mecQuotientProj t = q' ∧ 0 < M.trans h.1.histLast a t}) ≃
      H_ent2 :=
    { toFun := eTo
      invFun := eInv
      left_inv := heLeft
      right_inv := heRight }
  rw [entryProb_def, ← Equiv.tsum_eq e, tsum_sigma']
  refine tsum_congr fun h ↦ ?_
  rw [hstepEq h, tsum_fintype (L := SummationFilter.unconditional _)]
  let fT : S → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a t))
  have hzeroT : ∀ t : S, M.mecQuotientProj t = q' → ¬ 0 < M.trans h.1.histLast a t →
      fT t = 0 := fun t _ hnt ↦ by
    have hle0 : M.trans h.1.histLast a t ≤ 0 := not_lt.mp hnt
    have heq0 : M.trans h.1.histLast a t = 0 := le_antisymm hle0 (M.trans_nonneg h.1.histLast a t)
    simp [fT, EnabledFiniteMDP.pathProb_snoc, heq0]
  let S1 := Finset.univ.filter fun t : S ↦ M.mecQuotientProj t = q' ∧
    0 < M.trans h.1.histLast a t
  let S2 := Finset.univ.filter fun t : S ↦ M.mecQuotientProj t = q'
  have hS1 : (∑ b : {t : S // M.mecQuotientProj t = q' ∧
    0 < M.trans h.1.histLast a t}, fT b.1) =
      ∑ t ∈ S1, fT t :=
    (Finset.sum_subtype S1 (fun _ ↦ by simp [S1]) fT).symm
  have hS2 : (∑ t : {t : S // M.mecQuotientProj t = q'}, fT t.1) = ∑ t ∈ S2, fT t :=
    (Finset.sum_subtype S2 (fun _ ↦ by simp [S2]) fT).symm
  change (∑ b : {t : S // M.mecQuotientProj t = q' ∧ 0 < M.trans h.1.histLast a t}, fT b.1) =
    ∑ t : {t : S // M.mecQuotientProj t = q'}, fT t.1
  rw [hS1, hS2]
  refine Finset.sum_subset (fun t ht ↦ ?_) fun t ht hnot ↦ ?_
  · simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.1
  · simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ht hnot
    exact hzeroT t ht (hnot ht)

private theorem entryProb_forwardQuotientScheduler_eq (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (hhead : hQ.head = (M.mecQuotient hdisj).init) (hneBot : hQ.histLast ≠ .bot) :
    ENNReal.ofReal ((M.mecQuotient hdisj).pathProb (forwardQuotientScheduler M hdisj σ) hQ) =
      M.entryProb σ hQ := by
  classical
  let τ := forwardQuotientScheduler M hdisj σ
  let Q := M.mecQuotient hdisj
  induction hQ using FiniteHistory.induction_snoc with
  | hsingle q =>
    rw [FiniteHistory.head_histSingleton, M.mecQuotient_init] at hhead
    rw [EnabledFiniteMDP.pathProb_singleton, ENNReal.ofReal_one]
    have hqInit : q = M.mecQuotientProj M.init := hhead
    subst hqInit
    let h0 : {h : FiniteHistory S A //
        M.IsEntryHist (FiniteHistory.histSingleton (M.mecQuotientProj M.init)) h} :=
      ⟨FiniteHistory.histSingleton M.init, (M.isEntryHist_iff _ _).mpr
        ⟨M.isMDPPath_histSingleton M.init, FiniteHistory.head_histSingleton M.init,
          M.compressHistory_singleton M.init, Or.inl (FiniteHistory.steps_histSingleton M.init)⟩⟩
    rw [entryProb_def, tsum_eq_single h0]
    · simp [h0]
    · rintro ⟨h, hEnt⟩ hne
      rcases (M.isEntryHist_iff _ _).mp hEnt with
        ⟨_, hheadH, hcomp, hnil | ⟨pref, a, t, rfl, hnePref⟩⟩
      · exfalso; apply hne
        exact Subtype.ext (FiniteHistory.ext
          (hheadH.trans (FiniteHistory.head_histSingleton M.init).symm)
          (hnil.trans (FiniteHistory.steps_histSingleton M.init).symm))
      · exfalso
        by_cases hin : M.isInternalMECStep pref.histLast a
        · rw [M.compressHistory_snoc_of_internal pref t hin] at hcomp
          exact hnePref hcomp
        · rw [M.compressHistory_snoc_of_not_internal pref t hin] at hcomp
          have hlen := congrArg FiniteHistory.histLength hcomp
          simp at hlen
  | hsnoc prefQ α q' ih =>
    rw [FiniteHistory.head_histSnoc] at hhead
    rw [FiniteHistory.histLast_histSnoc] at hneBot
    have hnotBotPrev : ∀ (pQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
        (β : MECQuotientAction A) (q2 : MECQuotientState M),
        pQ.histLast = .bot → Q.pathProb τ (pQ.histSnoc β q2) = 0 := by
      intro pQ β q2 hpBot
      rw [EnabledFiniteMDP.pathProb_snoc, hpBot, M.mecQuotient_trans_bot, mul_zero]
    by_cases hprefNeBot : prefQ.histLast ≠ .bot
    · have ihPref := ih hhead hprefNeBot
      have hneTopPref : ENNReal.ofReal (Q.pathProb τ prefQ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hneTopChoose : τ.choose prefQ α ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
      have hpathSnoc : ENNReal.ofReal (Q.pathProb τ (prefQ.histSnoc α q')) =
          ENNReal.ofReal (Q.pathProb τ prefQ) * τ.choose prefQ α *
            ENNReal.ofReal (Q.trans prefQ.histLast α q') := by
        rw [EnabledFiniteMDP.pathProb_snoc,
          ENNReal.ofReal_mul (mul_nonneg (Q.pathProb_nonneg τ prefQ) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (Q.pathProb_nonneg τ prefQ), ENNReal.ofReal_toReal hneTopChoose]
      rw [hpathSnoc, ihPref]
      cases α with
      | tau =>
        have htr0 : Q.trans prefQ.histLast .tau q' = 0 := by
          cases hpl : prefQ.histLast with
          | state s => exact M.mecQuotient_trans_state_tau hdisj s q'
          | mec E =>
            rw [M.mecQuotient_trans_mec_tau hdisj E q']
            exact ite_eq_right_iff.mpr fun hbot ↦ absurd hbot hneBot
          | bot => exact absurd hpl hprefNeBot
        rw [htr0, ENNReal.ofReal_zero, mul_zero]
        symm
        rw [entryProb_def]
        refine tsum_eq_zero_iff.mpr fun ⟨h, hEnt⟩ ↦ ?_
        exfalso
        rcases (M.isEntryHist_iff _ _).mp hEnt with ⟨_, _, hcomp, _⟩
        have hnotTau : ∀ h0 : FiniteHistory S A,
            (.tau, q') ∉ (M.compressHistory h0).steps := by
          intro h0
          induction h0 using FiniteHistory.induction_snoc with
          | hsingle s₀ => simp
          | hsnoc p0 a0 t0 ih0 =>
            by_cases hin : M.isInternalMECStep p0.histLast a0
            · rw [M.compressHistory_snoc_of_internal p0 t0 hin]; exact ih0
            · rw [M.compressHistory_snoc_of_not_internal p0 t0 hin, FiniteHistory.steps_histSnoc,
                List.mem_append, List.mem_singleton]
              rintro (hmem0 | hEq)
              · exact ih0 hmem0
              · cases hEq
        have hmem : (.tau, q') ∈ (M.compressHistory h).steps := by
          rw [hcomp, FiniteHistory.steps_histSnoc]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        exact hnotTau h hmem
      | act a =>
        rw [entryProb_snoc_act_decomp M σ prefQ a q']
        cases hpl : prefQ.histLast with
        | bot => exact absurd hpl hprefNeBot
        | state s =>
          rw [M.mecQuotient_trans_state_act hdisj s a q']
          let H_s := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
            M.compressHistory h = prefQ ∧ h.histLast = s.1}
          let H_pre := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
            M.compressHistory h = prefQ ∧ ¬ M.isInternalMECStep h.histLast a}
          have hLastEq : ∀ h : FiniteHistory S A, M.IsMDPPath h → M.compressHistory h = prefQ →
              h.histLast = s.1 := fun h hp hcomp ↦ by
            have hl := M.compressHistory_last_of_isPath hp
            rw [hcomp, hpl] at hl
            exact (M.mecQuotientProj_eq_state_iff h.histLast s).mp hl.symm
          have houtOfS : ∀ h : H_s, ¬ M.isInternalMECStep h.1.histLast a := by
            rintro ⟨h, _, _, _, hlastS⟩ hin
            rcases (M.isInternalMECStep_iff).mp hin with ⟨E, hsE, _⟩
            rw [ecStates_def] at hsE
            change h.histLast ∈ Prod.fst '' E.1 at hsE
            rw [hlastS] at hsE
            exact s.2 ((M.inSomeMEC_iff).mpr ⟨E.1, E.2, hsE⟩)
          let ePre : H_s ≃ H_pre :=
            { toFun := fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, houtOfS h⟩
              invFun := fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hLastEq h.1 h.2.1 h.2.2.2.1⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext rfl }
          rw [← Equiv.tsum_eq ePre]
          have hcongrPre : (∑' h : H_s,
              ENNReal.ofReal (M.pathProb σ (ePre h).1) * σ.choose (ePre h).1 a *
                ENNReal.ofReal (M.transSet (ePre h).1.histLast a {t : S | M.mecQuotientProj t =
                  q'})) =
              (∑' h : H_s, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a) *
                ENNReal.ofReal (M.transSet s.1 a {t : S | M.mecQuotientProj t = q'}) := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun h ↦ by
              change ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                  ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) = _
              rw [h.2.2.2.2]
          rw [hcongrPre]
          by_cases hnt : ¬ M.IsMDPTerminal s.1
          · let w : H_s → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (M.pathProb σ h.1)
            let W : ℝ≥0∞ := ∑' h : H_s, w h
            have hW_eq : M.entryProb σ prefQ = W := by
              let H_ent := {h : FiniteHistory S A // M.IsEntryHist prefQ h}
              let eW : H_s ≃ H_ent :=
                { toFun := fun h ↦
                    ⟨h.1, isEntryHist_of_compressHistory_eq_state M prefQ s h.1
                      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
                  invFun := fun h ↦
                    have hEnt' := (M.isEntryHist_iff prefQ h.1).mp h.2
                    ⟨h.1, hEnt'.1, hEnt'.2.1, hEnt'.2.2.1,
                      hLastEq h.1 hEnt'.1 hEnt'.2.2.1⟩
                  left_inv := fun _ ↦ Subtype.ext rfl
                  right_inv := fun _ ↦ Subtype.ext rfl }
              rw [entryProb_def]
              exact (Equiv.tsum_eq eW (fun h : H_ent ↦ ENNReal.ofReal (M.pathProb σ h.1))).symm
            by_cases hpos : 0 < W
            · have hWneTop : W ≠ ⊤ := by
                rw [← hW_eq]
                exact ne_top_of_le_ne_top ENNReal.one_ne_top (M.entryProb_le_one σ prefQ)
              have hchoose : τ.choose prefQ (.act a) = (∑' h : H_s, w h * σ.choose h.1 a) / W := by
                change (forwardQuotientPMFAux M hdisj σ prefQ prefQ.histLast rfl) (.act a) = _
                rw [forwardQuotientPMFAux_congr M hdisj σ prefQ rfl hpl hpl]
                dsimp only [forwardQuotientPMFAux]
                split_ifs
                rfl
              rw [hW_eq, hchoose, ENNReal.mul_div_cancel hpos.ne' hWneTop]
            · have hW0 : W = 0 := le_antisymm (not_lt.mp hpos) bot_le
              have hw0 : ∀ h : H_s, w h = 0 := fun h ↦ by
                by_contra hne
                have hlt : 0 < W := lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (le_tsum w h)
                exact hpos hlt
              have hsum0 : (∑' h : H_s, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a) =
                0 := by
                refine tsum_eq_zero_iff.mpr fun h ↦ ?_
                have hwh0 : ENNReal.ofReal (M.pathProb σ h.1) = 0 := hw0 h
                rw [hwh0, zero_mul]
              rw [hW_eq, hW0, hsum0, zero_mul, zero_mul]
          · have htS : M.IsMDPTerminal s.1 := not_not.mp hnt
            have htr0 : M.transSet s.1 a {t : S | M.mecQuotientProj t = q'} = 0 := by
              rw [M.transSet_eq_sum_filter]
              exact Finset.sum_eq_zero fun t _ ↦ M.trans_eq_zero_of_isMDPTerminal htS a t
            rw [htr0, ENNReal.ofReal_zero, mul_zero, mul_zero]
        | mec E =>
          let H_E := {h : FiniteHistory S A // M.InMECWith prefQ E h}
          let H_pre := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
            M.compressHistory h = prefQ ∧ ¬ M.isInternalMECStep h.histLast a}
          let OutA : Finset A := Finset.univ.filter (fun a ↦ M.IsMECOutgoingAction E.1 a)
          by_cases haOut : a ∈ OutA
          · have houtProp : M.IsMECOutgoingAction E.1 a := (Finset.mem_filter.mp haOut).2
            rcases (M.isMECOutgoingAction_iff).mp houtProp with ⟨u, huE, haEn, houtE⟩
            rw [M.mecQuotient_trans_mec_act_of_mem hdisj E huE haEn houtE q']
            have hLastE : ∀ h : FiniteHistory S A, M.IsMDPPath h → M.compressHistory h = prefQ →
                h.histLast ∈ ecStates E.1 := fun h hp hcomp ↦ by
              have hl := M.compressHistory_last_of_isPath hp
              rw [hcomp, hpl] at hl
              exact (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
            have houtOfE : ∀ h : H_E, ¬ M.isInternalMECStep h.1.histLast a := by
              rintro ⟨h, hIn⟩ hin
              have hIn' := (M.inMECWith_iff prefQ E h).mp hIn
              rcases (M.isInternalMECStep_iff).mp hin with ⟨E', _, hmemE'⟩
              have hlastEn : a ∈ M.enabled h.histLast := E'.2.isEndComponent.enabled_of_mem hmemE'
              have huEq : u = h.histLast := IsMECOutgoingAction.unique_state hdisj haEn hlastEn
              subst huEq
              have hEE' : E.1 = E'.1 := E.2.eq_of_state_mem E'.2
                (by rw [← ecStates_def]; exact hIn'.2.2.2) ⟨(h.histLast, a), hmemE', rfl⟩
              exact houtE (hEE' ▸ hmemE')
            let ePre : H_E ≃ H_pre :=
              { toFun := fun h ↦
                  let hIn := (M.inMECWith_iff prefQ E h.1).mp h.2
                  ⟨h.1, hIn.1, hIn.2.1, hIn.2.2.1, houtOfE h⟩
                invFun := fun h ↦
                  ⟨h.1, (M.inMECWith_iff prefQ E h.1).mpr
                    ⟨h.2.1, h.2.2.1, h.2.2.2.1, hLastE h.1 h.2.1 h.2.2.2.1⟩⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ Subtype.ext rfl }
            rw [← Equiv.tsum_eq ePre]
            have htermEq : ∀ h : H_E,
                ENNReal.ofReal (M.pathProb σ (ePre h).1) * σ.choose (ePre h).1 a *
                  ENNReal.ofReal (M.transSet (ePre h).1.histLast a {t : S | M.mecQuotientProj t =
                    q'}) =
                ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                  ENNReal.ofReal (M.transSet u a {t : S | M.mecQuotientProj t = q'}) := by
              intro h
              change ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                  ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) = _
              by_cases hlastU : h.1.histLast = u
              · rw [hlastU]
              · have hIn := (M.inMECWith_iff prefQ E h.1).mp h.2
                have hnt : ¬ M.IsMDPTerminal h.1.histLast :=
                  E.2.isEndComponent.ec_not_isMDPTerminal
                    (by rw [← ecStates_def]; exact hIn.2.2.2)
                have haNot : a ∉ M.enabled h.1.histLast := fun haEn' ↦
                  hlastU (IsMECOutgoingAction.unique_state hdisj haEn' haEn)
                have hc0 : σ.choose h.1 a = 0 := by
                  by_contra hne
                  exact haNot (σ.choose_support h.1 hnt a (pos_iff_ne_zero.mpr hne))
                rw [hc0, mul_zero, zero_mul, zero_mul]
            simp_rw [htermEq]
            rw [ENNReal.tsum_mul_right]
            by_cases hpos : 0 < M.entryProb σ prefQ
            · have hentNeTop : M.entryProb σ prefQ ≠ ⊤ :=
                ne_top_of_le_ne_top ENNReal.one_ne_top (M.entryProb_le_one σ prefQ)
              have hchoose : τ.choose prefQ (.act a) =
                  (∑' h : H_E, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a) /
                    M.entryProb σ prefQ := by
                change (forwardQuotientPMFAux M hdisj σ prefQ prefQ.histLast rfl) (.act a) = _
                rw [forwardQuotientPMFAux_congr M hdisj σ prefQ rfl hpl hpl]
                dsimp only [forwardQuotientPMFAux]
                split_ifs
                · simp only [PMF.ofFintype_apply]
                  split_ifs
                  · rfl
                  · contradiction
              rw [hchoose, ENNReal.mul_div_cancel hpos.ne' hentNeTop]
            · have hent0 : M.entryProb σ prefQ = 0 := le_antisymm (not_lt.mp hpos) bot_le
              rw [hent0, zero_mul, zero_mul]
              symm
              have hsum0 : (∑' h : H_E, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a) =
                0 := by
                have hle : (∑' h : H_E, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a) ≤
                    M.entryProb σ prefQ := by
                  calc (∑' h : H_E, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a)
                      ≤ ∑' h : H_E, ENNReal.ofReal (M.pathProb σ h.1) *
                          ∑ b ∈ OutA, σ.choose h.1 b :=
                        tsum_le_tsum fun h ↦ mul_le_mul_of_nonneg_left
                          (Finset.single_le_sum (fun _ _ ↦ bot_le) haOut) bot_le
                    _ ≤ M.entryProb σ prefQ := M.entryProb_inMEC_le hdisj σ prefQ E hpl
                rw [hent0] at hle
                exact le_antisymm hle bot_le
              rw [hsum0, zero_mul]
          · have hnotOut : ¬ M.IsMECOutgoingAction E.1 a := fun ha ↦
              haOut (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
            have htr0 : Q.trans (.mec E) (.act a) q' = 0 :=
              M.mecQuotient_trans_mec_act_of_not hdisj E hnotOut q'
            rw [htr0, ENNReal.ofReal_zero, mul_zero]
            symm
            refine tsum_eq_zero_iff.mpr fun ⟨h, hp, _, hcomp, hout⟩ ↦ ?_
            have hl := M.compressHistory_last_of_isPath hp
            rw [hcomp, hpl] at hl
            have hlastE : h.histLast ∈ ecStates E.1 :=
              (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
            by_cases haEn : a ∈ M.enabled h.histLast
            · exfalso
              apply hnotOut
              exact (M.isMECOutgoingAction_iff).mpr ⟨h.histLast, hlastE, haEn, fun hmemE ↦
                hout ((M.isInternalMECStep_iff).mpr ⟨E, hlastE, hmemE⟩)⟩
            · have hnt : ¬ M.IsMDPTerminal h.histLast :=
                E.2.isEndComponent.ec_not_isMDPTerminal (by rw [← ecStates_def]; exact hlastE)
              have hc0 : σ.choose h a = 0 := by
                by_contra hne
                exact haEn (σ.choose_support h hnt a (pos_iff_ne_zero.mpr hne))
              rw [hc0, mul_zero, zero_mul]
    · have hprefBot : prefQ.histLast = .bot := not_ne_iff.mp hprefNeBot
      have hp0 : Q.pathProb τ (prefQ.histSnoc α q') = 0 := hnotBotPrev prefQ α q' hprefBot
      rw [hp0, ENNReal.ofReal_zero]
      symm
      rw [entryProb_def]
      refine tsum_eq_zero_iff.mpr fun ⟨h, hEnt⟩ ↦ ?_
      exfalso
      rcases (M.isEntryHist_iff _ _).mp hEnt with ⟨hp, _, hcomp, _⟩
      have hnotBotIn : ∀ h0 : FiniteHistory S A, M.IsMDPPath h0 →
          ∀ p ∈ (M.compressHistory h0).steps, p.2 ≠ .bot := by
        intro h0 hp0
        induction h0 using FiniteHistory.induction_snoc with
        | hsingle s₀ => simp
        | hsnoc p0 a0 t0 ih0 =>
          rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp0
          by_cases hin : M.isInternalMECStep p0.histLast a0
          · rw [M.compressHistory_snoc_of_internal p0 t0 hin]
            exact ih0 hp0.1
          · rw [M.compressHistory_snoc_of_not_internal p0 t0 hin, FiniteHistory.steps_histSnoc]
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact ih0 hp0.1 q hq
            · rw [List.mem_singleton] at hq
              subst hq
              exact M.mecQuotientProj_ne_bot t0
      have hlastSteps : ∃ p ∈ (M.compressHistory h).steps, p.2 = prefQ.histLast := by
        cases hs : prefQ.steps using List.reverseRecOn with
        | nil =>
          have hprefLast : prefQ.histLast = prefQ.head := by
            rw [FiniteHistory.histLast_def, hs, List.getLast?_nil]
          have hprefHead : prefQ.head = M.mecQuotientProj M.init := by
            rw [hhead, M.mecQuotient_init]
          exact absurd (hprefHead.symm.trans (hprefLast.symm.trans hprefBot))
            (M.mecQuotientProj_ne_bot M.init)
        | append_singleton l p =>
          have hprefLast : prefQ.histLast = p.2 := by
            rw [FiniteHistory.histLast_def, hs,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton]
          refine ⟨p, ?_, hprefLast.symm⟩
          rw [hcomp, FiniteHistory.steps_histSnoc, hs]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      rcases hlastSteps with ⟨p, hpMem, hpLast⟩
      exact hnotBotIn h hp p hpMem (hpLast.trans hprefBot)

/-- Under any scheduler `σ` on `M` and `τ` on `M.mecQuotient hdisj` whose terminal reachability
probabilities match, the end-component trapping probability of `σ` equals the trap-state
reachability probability of `τ`. -/
theorem staysInSomeECEvent_eq_of_terminal_eq (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (τ : MDPScheduler (M.mecQuotient hdisj))
    (hterm : ∀ t : S, M.IsMDPTerminal t →
      M.eventProbInit σ (eventuallyEvent {t}) =
        (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t})) :
    M.eventProbInit σ M.staysInSomeECEvent =
      (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {.bot}) := by
  classical
  let Q := M.mecQuotient hdisj
  have hpartM := M.sum_eventProb_terminal_add_staysInSomeEC_eq_one σ M.init
  have hpartQ := Q.sum_eventProb_terminal_add_staysInSomeEC_eq_one τ Q.init
  have hnoECQ : Q.HasNoEndComponents := M.mecQuotient_hasNoEndComponents hdisj
  have hstayQ0 : Q.eventProbInit τ Q.staysInSomeECEvent = 0 := by
    rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.mdpEventProb_def]
    have hnull : Q.mdpPathMeasure τ Q.init Q.staysInSomeECEvent = 0 := by
      rw [← nonpos_iff_eq_zero, ← measure_empty (μ := Q.mdpPathMeasure τ Q.init)]
      refine measure_mono_ae ?_
      filter_upwards [Q.pathMeasure_ae_prefix_chain τ Q.init] with ω _ hstay
      rcases (Q.mem_staysInSomeECEvent_iff).mp hstay with ⟨F, hF, _⟩
      exact (Q.hasNoEndComponents_iff).mp hnoECQ F hF
    rw [hnull, ENNReal.toReal_zero]
  simp_rw [← EnabledFiniteMDP.eventProbInit_def] at hpartM hpartQ
  rw [hstayQ0, add_zero] at hpartQ
  have hsumQ : (∑ q : MECQuotientState M,
      if Q.IsMDPTerminal q then Q.eventProbInit τ (eventuallyEvent {q}) else 0) =
      Q.eventProbInit τ (eventuallyEvent {.bot}) +
        ∑ t : S, if M.IsMDPTerminal t then M.eventProbInit σ (eventuallyEvent {t}) else 0 := by
    let eQ : ({s : S // ¬ M.inSomeMEC s} ⊕ {E : Set (S × A) // M.IsMEC E} ⊕ Unit) ≃
        MECQuotientState M :=
      { toFun := fun
          | Sum.inl s => .state s
          | Sum.inr (Sum.inl E) => .mec E
          | Sum.inr (Sum.inr ()) => .bot
        invFun := fun
          | .state s => Sum.inl s
          | .mec E => Sum.inr (Sum.inl E)
          | .bot => Sum.inr (Sum.inr ())
        left_inv := fun x ↦ by rcases x with s | (E | ⟨⟩) <;> rfl
        right_inv := fun q ↦ by cases q <;> rfl }
    have hbotTerm : (if Q.IsMDPTerminal (.bot : MECQuotientState M)
        then Q.eventProbInit τ (eventuallyEvent {(.bot : MECQuotientState M)}) else 0) =
        Q.eventProbInit τ (eventuallyEvent {.bot}) :=
      ite_eq_left_iff.mpr fun hnt ↦ absurd (M.mecQuotient_isTerminal_bot hdisj) hnt
    have hmec0 : (∑ E : {E : Set (S × A) // M.IsMEC E},
        if Q.IsMDPTerminal (.mec E) then Q.eventProbInit τ (eventuallyEvent {.mec E}) else 0) = 0 :=
      Finset.sum_eq_zero fun E _ ↦
        ite_eq_right_iff.mpr fun ht ↦ absurd ht (M.mecQuotient_not_isTerminal_mec hdisj E)
    have hstateEq : (∑ s : {s : S // ¬ M.inSomeMEC s},
        if Q.IsMDPTerminal (.state s) then Q.eventProbInit τ (eventuallyEvent {.state s}) else 0) =
        ∑ t : S, if M.IsMDPTerminal t then M.eventProbInit σ (eventuallyEvent {t}) else 0 := by
      let fS : S → ℝ := fun t ↦
        if M.IsMDPTerminal t then M.eventProbInit σ (eventuallyEvent {t}) else 0
      have hsub1 : (∑ s : {s : S // ¬ M.inSomeMEC s},
          if Q.IsMDPTerminal (.state s) then
            Q.eventProbInit τ (eventuallyEvent {.state s})
          else 0) =
          ∑ s : {s : S // ¬ M.inSomeMEC s}, fS s.1 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [fS]
        by_cases ht : M.IsMDPTerminal s.1
        · have htQ : Q.IsMDPTerminal (.state s) :=
          (M.mecQuotient_isTerminal_state_iff hdisj s).mpr ht
          rw [ite_eq_left_iff.mpr (fun hnt ↦ absurd htQ hnt),
            ite_eq_left_iff.mpr (fun hnt ↦ absurd ht hnt),
            ← M.mecQuotientProj_of_not_inSomeMEC s.2, ← hterm s.1 ht]
        · have hntQ : ¬ Q.IsMDPTerminal (.state s) :=
            mt (M.mecQuotient_isTerminal_state_iff hdisj s).mp ht
          rw [ite_eq_right_iff.mpr (fun htQ ↦ absurd htQ hntQ),
            ite_eq_right_iff.mpr (fun ht' ↦ absurd ht' ht)]
      rw [hsub1]
      let eSub : {s : S // ¬ M.inSomeMEC s} ≃
          ↑(Finset.univ.filter fun t : S ↦ ¬ M.inSomeMEC t) :=
        { toFun := fun s ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Equiv.sum_comp eSub.symm]
      have hsub2 : (∑ i : ↑(Finset.univ.filter fun t : S ↦ ¬ M.inSomeMEC t),
          fS (eSub.symm i).1) =
          ∑ i : ↑(Finset.univ.filter fun t : S ↦ ¬ M.inSomeMEC t), fS i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsub2, Finset.sum_coe_sort (Finset.univ.filter fun t : S ↦ ¬ M.inSomeMEC t)]
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ htNot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at htNot
      exact ite_eq_right_iff.mpr fun ht ↦ absurd htNot (M.not_inSomeMEC_of_isTerminal ht)
    rw [← Equiv.sum_comp eQ]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    change (∑ s : {s : S // ¬ M.inSomeMEC s},
        if Q.IsMDPTerminal (.state s) then Q.eventProbInit τ (eventuallyEvent {.state s}) else 0) +
        ((∑ E : {E : Set (S × A) // M.IsMEC E},
          if Q.IsMDPTerminal (.mec E) then Q.eventProbInit τ (eventuallyEvent {.mec E}) else 0) +
        (if Q.IsMDPTerminal (.bot : MECQuotientState M)
          then Q.eventProbInit τ (eventuallyEvent {(.bot : MECQuotientState M)}) else 0)) = _
    rw [hbotTerm, hmec0, hstateEq]
    ring
  rw [hsumQ] at hpartQ
  change M.eventProbInit σ M.staysInSomeECEvent = Q.eventProbInit τ (eventuallyEvent {.bot})
  linarith

/-- **Forward Scheduler Correspondence for the MEC Quotient**: for every history-dependent
randomized scheduler `σ` on a finite MDP `M` with pairwise disjoint action sets, there exists a
history-dependent randomized scheduler `τ` on `M.mecQuotient hdisj` matching `σ` on all terminal
reachability probabilities and mapping total end-component trapping mass to `.bot`. -/
theorem exists_mecQuotient_scheduler_terminal_eq (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M) :
    ∃ τ : MDPScheduler (M.mecQuotient hdisj),
      (∀ t : S, M.IsMDPTerminal t →
        (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t}) =
          M.eventProbInit σ (eventuallyEvent {t})) ∧
      (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {.bot}) =
        M.eventProbInit σ M.staysInSomeECEvent := by
  classical
  let τ := forwardQuotientScheduler M hdisj σ
  have hterm : ∀ t : S, M.IsMDPTerminal t →
      (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t}) =
        M.eventProbInit σ (eventuallyEvent {t}) :=
    M.eventProbInit_eventually_terminal_eq_of_entryProb_eq hdisj σ τ
      (entryProb_forwardQuotientScheduler_eq M hdisj σ)
  exact ⟨τ, hterm, (staysInSomeECEvent_eq_of_terminal_eq M hdisj σ τ
    (fun t ht ↦ (hterm t ht).symm)).symm⟩

end ForwardCorrespondence

end EnabledFiniteMDP

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- An explicit 3-state, 3-action finite MDP with pairwise disjoint action sets: states `0` and `1`
form a maximal end component under internal actions `(0, 0)` and `(1, 2)`, action `1` at state `0`
branches with probability `1/2` into the MEC and `1/2` to terminal state `2`, and state `2` is
terminal. -/
@[expose] noncomputable def exampleDisjointMECMDP : EnabledFiniteMDP (Fin 3) (Fin 3) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => 1
    | 0, 1, 0 => (1 : ℝ) / 2
    | 0, 1, 2 => (1 : ℝ) / 2
    | 1, 2, 0 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three]; norm_num

private theorem exampleDisjointMECMDP_enabled_iff (s a : Fin 3) :
    a ∈ exampleDisjointMECMDP.enabled s ↔
      (s = 0 ∧ (a = 0 ∨ a = 1)) ∨ (s = 1 ∧ a = 2) := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  fin_cases s <;> fin_cases a <;>
    simp [exampleDisjointMECMDP, Fin.sum_univ_three]; norm_num

/-- `exampleDisjointMECMDP` satisfies pairwise disjointness of enabled action sets across all
states. -/
theorem exampleDisjointMECMDP_pairwiseDisjointActions :
    exampleDisjointMECMDP.PairwiseDisjointActions := by
  rw [EnabledFiniteMDP.pairwiseDisjointActions_iff]
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  intro a ha₁ ha₂
  rw [exampleDisjointMECMDP_enabled_iff] at ha₁ ha₂
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all

/-- The trap-state MEC quotient of `exampleDisjointMECMDP` has no end components. -/
theorem exampleDisjointMECMDP_mecQuotient_hasNoEndComponents :
    (exampleDisjointMECMDP.mecQuotient
      exampleDisjointMECMDP_pairwiseDisjointActions).HasNoEndComponents :=
  exampleDisjointMECMDP.mecQuotient_hasNoEndComponents
    exampleDisjointMECMDP_pairwiseDisjointActions

/-- Non-degenerate witness instantiating `exists_mecQuotient_scheduler_terminal_eq` on
`exampleDisjointMECMDP` with terminal state `2`. -/
theorem exampleDisjointMECMDP_mecQuotient_eventProbInit_terminal :
    ∀ σ : MDPScheduler exampleDisjointMECMDP,
      ∃ τ : MDPScheduler
          (exampleDisjointMECMDP.mecQuotient exampleDisjointMECMDP_pairwiseDisjointActions),
        (exampleDisjointMECMDP.mecQuotient
          exampleDisjointMECMDP_pairwiseDisjointActions).eventProbInit τ
            (EnabledFiniteMDP.eventuallyEvent {exampleDisjointMECMDP.mecQuotientProj 2}) =
          exampleDisjointMECMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {2}) ∧
        (exampleDisjointMECMDP.mecQuotient
          exampleDisjointMECMDP_pairwiseDisjointActions).eventProbInit τ
            (EnabledFiniteMDP.eventuallyEvent {.bot}) =
          exampleDisjointMECMDP.eventProbInit σ exampleDisjointMECMDP.staysInSomeECEvent := by
  intro σ
  obtain ⟨τ, hterm, hstay⟩ := exampleDisjointMECMDP.exists_mecQuotient_scheduler_terminal_eq
    exampleDisjointMECMDP_pairwiseDisjointActions σ
  have ht2 : exampleDisjointMECMDP.IsMDPTerminal 2 := by
    rw [EnabledFiniteMDP.isMDPTerminal_iff]
    ext a
    simp [exampleDisjointMECMDP_enabled_iff]
  exact ⟨τ, hterm 2 ht2, hstay⟩

end Witnesses

end ProbabilityTheory
