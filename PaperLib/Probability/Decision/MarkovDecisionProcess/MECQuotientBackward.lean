module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponent
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponentLimit
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponentReachability
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.MECQuotient
public import PaperLib.Probability.Decision.MarkovDecisionProcess.MECQuotientLift
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Backward Scheduler Correspondence for the MEC Quotient of Finite MDPs

Establishes the backward terminal reachability and end-component trapping correspondence across all
history-dependent randomized schedulers from the trap-state maximal end component quotient
`M.mecQuotient hdisj` to `M` (de Alfaro 1997; Baier–Piribauer–Ziemek, LICS 2018) under standard
Lean axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.exists_scheduler_of_mecQuotient_terminal_eq`: backward
  preservation
  of terminal-state reachability probabilities and trap-state reachability from
  `M.mecQuotient hdisj` to `M`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

universe u v

namespace ProbabilityTheory

namespace EnabledFiniteMDP

section BackwardCorrespondence

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

private theorem entryProb_snoc_eq_zero_of_last_eq_bot (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (prefQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (α : MECQuotientAction A) (q' : MECQuotientState M)
    (hhead : prefQ.head = (M.mecQuotient hdisj).init) (hbot : prefQ.histLast = .bot) :
    M.entryProb σ (prefQ.histSnoc α q') = 0 := by
  classical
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
      have hlast0 : prefQ.histLast = prefQ.head := by
        rw [FiniteHistory.histLast_def, hs, List.getLast?_nil]
      have hhead0 : prefQ.head = M.mecQuotientProj M.init := by
        rw [hhead, M.mecQuotient_init]
      exact absurd (hhead0.symm.trans (hlast0.symm.trans hbot))
        (M.mecQuotientProj_ne_bot M.init)
    | append_singleton l p =>
      have hlast0 : prefQ.histLast = p.2 := by
        rw [FiniteHistory.histLast_def, hs,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      refine ⟨p, ?_, hlast0.symm⟩
      rw [hcomp, FiniteHistory.steps_histSnoc, hs]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  rcases hlastSteps with ⟨p, hpMem, hpLast⟩
  exact hnotBotIn h hp p hpMem (hpLast.trans hbot)

private noncomputable def mixScheduler {ι : Type*} [Fintype ι]
    (M : EnabledFiniteMDP S A) (π : ι → MDPScheduler M) (i₀ : ι) (w : ι → ℝ≥0∞)
    (hw : ∑ i : ι, w i = 1) :
    MDPScheduler M where
  choose ζ :=
    let W := ∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ)
    if hpos : 0 < W then
      have hWneTop : W ≠ ⊤ := by
        have hle : W ≤ ∑ i : ι, w i * 1 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.mpr (M.pathProb_le_one (π i) ζ)) bot_le
        have h1 : (∑ i : ι, w i * (1 : ℝ≥0∞)) = 1 := by
          simp_rw [mul_one]
          exact hw
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq h1)
      PMF.ofFintype
        (fun a : A ↦ (∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ) * (π i).choose ζ a) / W)
        (by
          rw [← ENNReal.sum_div, Finset.sum_comm]
          have hone : ∀ i : ι,
              (∑ a : A, w i * ENNReal.ofReal (M.pathProb (π i) ζ) * (π i).choose ζ a) =
                w i * ENNReal.ofReal (M.pathProb (π i) ζ) := fun i ↦ by
            rw [← Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional A),
              PMF.tsum_coe, mul_one]
          simp_rw [hone]
          exact ENNReal.div_self hpos.ne' hWneTop)
    else (π i₀).choose ζ
  choose_support ζ hnt a ha := by
    dsimp only at ha
    by_cases hpos : 0 < ∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ)
    · rw [dite_eq_left hpos, PMF.ofFintype_apply, ENNReal.div_pos_iff] at ha
      by_contra haNot
      have hz : ∀ i : ι,
          w i * ENNReal.ofReal (M.pathProb (π i) ζ) * (π i).choose ζ a = 0 := fun i ↦ by
        have hc0 : (π i).choose ζ a = 0 := by
          by_contra hc
          exact haNot ((π i).choose_support ζ hnt a (pos_iff_ne_zero.mpr hc))
        rw [hc0, mul_zero]
      simp [hz] at ha
    · rw [dite_eq_right hpos] at ha
      exact (π i₀).choose_support ζ hnt a ha

private theorem pathProb_mixScheduler_eq {ι : Type*} [Fintype ι]
    (M : EnabledFiniteMDP S A) (π : ι → MDPScheduler M) (i₀ : ι) (w : ι → ℝ≥0∞)
    (hw : ∑ i : ι, w i = 1) (ζ : FiniteHistory S A) :
    ENNReal.ofReal (M.pathProb (mixScheduler M π i₀ w hw) ζ) =
      ∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ) := by
  induction ζ using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp [EnabledFiniteMDP.pathProb_singleton, hw]
  | hsnoc ζ a t ih =>
    let W := ∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ)
    have hWneTop : W ≠ ⊤ := by
      have hle : W ≤ ∑ i : ι, w i * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.mpr (M.pathProb_le_one (π i) ζ)) bot_le
      have h1 : (∑ i : ι, w i * (1 : ℝ≥0∞)) = 1 := by
        simp_rw [mul_one]
        exact hw
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq h1)
    have hneTopMix : (mixScheduler M π i₀ w hw).choose ζ a ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    rw [EnabledFiniteMDP.pathProb_snoc,
      ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg _ ζ) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (M.pathProb_nonneg _ ζ), ENNReal.ofReal_toReal hneTopMix, ih]
    change W * (mixScheduler M π i₀ w hw).choose ζ a * ENNReal.ofReal (M.trans ζ.histLast a t) = _
    by_cases hpos : 0 < W
    · have hc : (mixScheduler M π i₀ w hw).choose ζ a =
          (∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ) * (π i).choose ζ a) / W := by
        change (if hpos' : 0 < W then
          PMF.ofFintype (fun a' : A ↦
            (∑ i : ι, w i * ENNReal.ofReal (M.pathProb (π i) ζ) * (π i).choose ζ a') / W) _
          else (π i₀).choose ζ) a = _
        rw [dite_eq_left hpos, PMF.ofFintype_apply]
      rw [hc, ENNReal.mul_div_cancel hpos.ne' hWneTop, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hneTopI : (π i).choose ζ a ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
      rw [EnabledFiniteMDP.pathProb_snoc,
        ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg (π i) ζ) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (M.pathProb_nonneg (π i) ζ), ENNReal.ofReal_toReal hneTopI]
      ring
    · have hW0 : W = 0 := le_antisymm (not_lt.mp hpos) bot_le
      rw [hW0, zero_mul, zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : w i * ENNReal.ofReal (M.pathProb (π i) ζ) = 0 := by
        have hle : w i * ENNReal.ofReal (M.pathProb (π i) ζ) ≤ W :=
          Finset.single_le_sum (f := fun j ↦ w j * ENNReal.ofReal (M.pathProb (π j) ζ))
            (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        rw [hW0] at hle
        exact le_antisymm hle bot_le
      rw [EnabledFiniteMDP.pathProb_snoc,
        ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg (π i) ζ) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (M.pathProb_nonneg (π i) ζ), ← mul_assoc, ← mul_assoc, hi0,
        zero_mul, zero_mul]

private noncomputable def exitMDScheduler (M : EnabledFiniteMDP S A)
    (u : S) {a : A} (haEn : a ∈ M.enabled u) (ρ : MDScheduler M) [DecidableEq S] :
    MDScheduler M where
  act s := if s = u then a else ρ.act s
  act_mem s hnt := by
    split_ifs with hsu
    · exact hsu ▸ haEn
    · exact ρ.act_mem s hnt

private theorem exitMDScheduler_tsum_minimal_eq_one (M : EnabledFiniteMDP S A)
    (E : Set (S × A)) (u : S) (a : A) (haEn : a ∈ M.enabled u)
    (ρ : MDScheduler M) [DecidableEq S]
    (hreach : ∀ v ∈ ecStates E, M.mdpEventProb ρ.toScheduler v (eventuallyEvent {u}) = 1)
    (v : S) (hv : v ∈ ecStates E) :
    (∑' (ζ : {ζ : FiniteHistory S A //
        ζ.head = v ∧ ζ.histLast = u ∧ (∀ j < ζ.histLength, (ζ.histTake j).histLast ≠ u)}),
      ENNReal.ofReal (M.pathProb (exitMDScheduler M u haEn ρ).toScheduler ζ.1)) = 1 := by
  let σexit := exitMDScheduler M u haEn ρ
  let H_min := {ζ : FiniteHistory S A //
    ζ.head = v ∧ ζ.histLast = u ∧ (∀ j < ζ.histLength, (ζ.histTake j).histLast ≠ u)}
  let V : Set (ℕ → FiniteHistory S A) :=
    {ω | ∀ n m : ℕ, n ≤ m → (ω m).histLength = m → ω n = (ω m).histTake n}
  have hVm : MeasurableSet V := by
    have hEq : V = ⋂ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        (fun ω : ℕ → FiniteHistory S A ↦ (ω n, ω m)) ⁻¹'
          {p : FiniteHistory S A × FiniteHistory S A |
            p.2.histLength = m → p.1 = p.2.histTake n} := by
      ext ω; simp [V]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_pi_apply n).prodMk (measurable_pi_apply m)) MeasurableSet.of_discrete
  have hVae : ∀ (σ' : MDPScheduler M), ∀ᵐ ω ∂(M.mdpPathMeasure σ' v), ω ∈ V := fun σ' ↦ by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ' v] with ω ⟨h0, hstep⟩ n m hnm hlen
    have haux : ∀ k : ℕ, (ω k).histLength = k → ∀ j ≤ k, ω j = (ω k).histTake j := by
      intro k
      induction k with
      | zero =>
        intro _ j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        rw [FiniteHistory.histTake_zero, h0, FiniteHistory.head_histSingleton]
      | succ k ih =>
        intro hk j hj
        have hle_k : ∀ r : ℕ, (ω r).histLength ≤ r := by
          intro r; induction r with
          | zero => rw [h0, FiniteHistory.histLength_histSingleton]
          | succ r ihr =>
            rcases hstep r with ⟨_, heq⟩ | ⟨_, _, _, heq, _⟩
            · rw [heq]; omega
            · rw [heq, FiniteHistory.histLength_histSnoc]; omega
        rcases hstep k with ⟨_, heq⟩ | ⟨a', t', _, heq, _⟩
        · have := hle_k k; rw [heq] at hk; omega
        · have hk' : (ω k).histLength = k := by
            rw [heq, FiniteHistory.histLength_histSnoc] at hk; omega
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · conv_rhs => arg 2; rw [← hk]
            exact (FiniteHistory.histTake_histLength (ω (k + 1))).symm
          · rw [heq, FiniteHistory.histTake_histSnoc_of_le _ _ _ (by omega)]
            exact ih hk' j (Nat.lt_succ_iff.mp hlt)
    exact haux m hlen n hnm
  have hpathEq : ∀ ζ : H_min, M.pathProb σexit.toScheduler ζ.1 = M.pathProb ρ.toScheduler ζ.1 := by
    rintro ⟨ζ, _, _, hmin⟩
    have haux : ∀ k ≤ ζ.histLength,
        M.pathProb σexit.toScheduler (ζ.histTake k) =
          M.pathProb ρ.toScheduler (ζ.histTake k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hklt : k < ζ.histLength := Nat.lt_of_succ_le hk
        have hkSteps : k < ζ.steps.length := by rw [← FiniteHistory.histLength_def]; exact hklt
        have hneU : (ζ.histTake k).histLast ≠ u := hmin k hklt
        let p := ζ.steps[k]'hkSteps
        have htakeSucc : ζ.histTake (k + 1) = (ζ.histTake k).histSnoc p.1 p.2 := by
          refine FiniteHistory.ext (by simp) ?_
          rw [FiniteHistory.steps_histTake, FiniteHistory.steps_histSnoc,
            FiniteHistory.steps_histTake,
            List.take_add_one, List.getElem?_eq_getElem hkSteps, Option.toList_some]
        rw [htakeSucc, EnabledFiniteMDP.pathProb_snoc, EnabledFiniteMDP.pathProb_snoc,
          ih (Nat.le_of_lt hklt)]
        have hchoose : σexit.toScheduler.choose (ζ.histTake k) p.1 =
            ρ.toScheduler.choose (ζ.histTake k) p.1 := by
          simp only [MDScheduler.toScheduler_choose, σexit, exitMDScheduler, hneU, ↓reduceIte]
        rw [hchoose]
    have hres := haux ζ.histLength le_rfl
    rwa [FiniteHistory.histTake_histLength] at hres
  have hdisjCyl : Pairwise (Function.onFun Disjoint fun ζ : H_min ↦ mdpCylinderEvent ζ.1 ∩ V) := by
    intro ζ₁ ζ₂ hne
    change Disjoint (mdpCylinderEvent ζ₁.1 ∩ V) (mdpCylinderEvent ζ₂.1 ∩ V)
    rw [Set.disjoint_left]
    rintro ω ⟨hω1, hV⟩ ⟨hω2, _⟩
    rw [mem_mdpCylinderEvent_iff] at hω1 hω2
    have hEq_of_le : ∀ x y : H_min, x.1.histLength ≤ y.1.histLength →
        ω x.1.histLength = x.1 → ω y.1.histLength = y.1 → x = y := by
      intro x y hle hx hy
      have hyLen : (ω y.1.histLength).histLength = y.1.histLength := by rw [hy]
      have htake : x.1 = y.1.histTake x.1.histLength := by
        calc
          x.1 = ω x.1.histLength := hx.symm
          _ = (ω y.1.histLength).histTake x.1.histLength :=
            hV x.1.histLength y.1.histLength hle hyLen
          _ = y.1.histTake x.1.histLength := by rw [hy]
      rcases eq_or_lt_of_le hle with hEqLen | hlt
      · rw [hEqLen, FiniteHistory.histTake_histLength] at htake
        exact Subtype.ext htake
      · have hneU := y.2.2.2 x.1.histLength hlt
        rw [← htake, x.2.2.1] at hneU
        exact absurd rfl hneU
    rcases le_total ζ₁.1.histLength ζ₂.1.histLength with hle | hle
    · exact hne (hEq_of_le ζ₁ ζ₂ hle hω1 hω2)
    · exact hne (hEq_of_le ζ₂ ζ₁ hle hω2 hω1).symm
  have hterm : ∀ ζ : H_min,
      ENNReal.ofReal (M.pathProb ρ.toScheduler ζ.1) =
        M.mdpPathMeasure ρ.toScheduler v (mdpCylinderEvent ζ.1 ∩ V) := by
    intro ζ
    have hae : (mdpCylinderEvent ζ.1 ∩ V : Set _) =ᵐ[M.mdpPathMeasure ρ.toScheduler v]
        mdpCylinderEvent ζ.1 := by
      filter_upwards [hVae ρ.toScheduler] with ω hVω
      exact ⟨And.left, fun hc ↦ ⟨hc, hVω⟩⟩
    rw [measure_congr hae]
    have hcyl := M.mdpPathMeasure_mdpCylinderEvent ρ.toScheduler ζ.1
    rw [ζ.2.1] at hcyl
    exact hcyl.symm
  have hrew : (∑' ζ : H_min, ENNReal.ofReal (M.pathProb σexit.toScheduler ζ.1)) =
      ∑' ζ : H_min, M.mdpPathMeasure ρ.toScheduler v (mdpCylinderEvent ζ.1 ∩ V) :=
    tsum_congr fun ζ ↦ by rw [hpathEq ζ, hterm ζ]
  rw [hrew, ← measure_iUnion hdisjCyl (fun ζ ↦ (measurableSet_mdpCylinderEvent _).inter hVm)]
  have haeReach : (⋃ ζ : H_min, mdpCylinderEvent ζ.1 ∩ V) =ᵐ[M.mdpPathMeasure ρ.toScheduler v]
      eventuallyEvent {u} := by
    filter_upwards [hVae ρ.toScheduler,
      M.pathMeasure_ae_prefix_chain ρ.toScheduler v] with ω hVω ⟨h0, hstep⟩
    have hheadW : ∀ n : ℕ, (ω n).head = v := fun n ↦ by
      induction n with
      | zero => rw [h0, FiniteHistory.head_histSingleton]
      | succ n ihn =>
        rcases hstep n with ⟨_, heq⟩ | ⟨_, _, _, heq, _⟩
        · rw [heq, ihn]
        · rw [heq, FiniteHistory.head_histSnoc, ihn]
    have hstutW : ∀ {n m : ℕ}, M.IsMDPTerminal (ω n).histLast → n ≤ m → ω m = ω n := by
      intro n m htn hnm
      induction m, hnm using Nat.le_induction with
      | base => rfl
      | succ m _ ih =>
        have htm : M.IsMDPTerminal (ω m).histLast := ih ▸ htn
        rcases hstep m with ⟨_, heq⟩ | ⟨_, _, hntm, _, _⟩
        · rw [heq, ih]
        · exact absurd htm hntm
    constructor
    · rintro ⟨_, ⟨ζ, rfl⟩, hcyl, _⟩
      rw [mem_mdpCylinderEvent_iff] at hcyl
      exact (mem_eventuallyEvent_iff).mpr ⟨ζ.1.histLength, by rw [hcyl, ζ.2.2.1]; exact rfl⟩
    · intro hmem
      have hex : ∃ j : ℕ, (ω j).histLast = u := (mem_eventuallyEvent_iff).mp hmem
      let k : ℕ := Nat.find hex
      have hk : (ω k).histLast = u := Nat.find_spec hex
      have hmin : ∀ j < k, (ω j).histLast ≠ u := fun j hj ↦ Nat.find_min hex hj
      have hlen : (ω k).histLength = k := by
        have haux : ∀ m ≤ k, (ω m).histLength = m := by
          intro m; induction m with
          | zero => intro _; rw [h0, FiniteHistory.histLength_histSingleton]
          | succ m ih =>
            intro hm; rcases hstep m with ⟨htm, _⟩ | ⟨_, _, _, hsnoc, _⟩
            · have hstut : ω k = ω m := hstutW htm (Nat.le_of_lt hm)
              exact absurd (by rw [← hstut]; exact hk) (hmin m hm)
            · rw [hsnoc, FiniteHistory.histLength_histSnoc, ih (Nat.le_of_lt hm)]
        exact haux k le_rfl
      have hminZ : ∀ j < (ω k).histLength, ((ω k).histTake j).histLast ≠ u := by
        intro j hj
        rw [hlen] at hj
        rw [← hVω j k (Nat.le_of_lt hj) hlen]
        exact hmin j hj
      let ζ : H_min := ⟨ω k, hheadW k, hk, hminZ⟩
      exact Set.mem_iUnion.mpr ⟨ζ, ⟨by rw [mem_mdpCylinderEvent_iff, hlen], hVω⟩⟩
  rw [measure_congr haeReach]
  have hr := hreach v hv
  rw [EnabledFiniteMDP.mdpEventProb_def] at hr
  exact (ENNReal.toReal_eq_one_iff _).mp hr

/-- **Backward Scheduler Correspondence for the MEC Quotient**: for every history-dependent
randomized scheduler `τ` on `M.mecQuotient hdisj` over a nonempty action alphabet `A`, there
exists a history-dependent randomized scheduler `σ` on `M` matching `τ` on all terminal
reachability probabilities and mapping end-component trapping mass to `.bot`. -/
theorem exists_scheduler_of_mecQuotient_terminal_eq (M : EnabledFiniteMDP S A)
    [Nonempty A] (hdisj : M.PairwiseDisjointActions)
    (τ : MDPScheduler (M.mecQuotient hdisj)) :
    ∃ σ : MDPScheduler M,
      (∀ t : S, M.IsMDPTerminal t →
        M.eventProbInit σ (eventuallyEvent {t}) =
          (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t})) ∧
      M.eventProbInit σ M.staysInSomeECEvent =
        (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {.bot}) := by
  classical
  obtain ⟨aDef⟩ := ‹Nonempty A›
  let Q := M.mecQuotient hdisj
  have hstayEx : ∀ E : {E : Set (S × A) // M.IsMEC E},
      ∃ η : MDScheduler M, ∀ s ∈ ecStates E.1, (s, η.act s) ∈ E.1 := fun E ↦ by
    obtain ⟨η, hη⟩ := E.2.isEndComponent.exists_mdScheduler_stay
    exact ⟨η, fun s hs ↦ hη s (by rwa [← ecStates_def])⟩
  choose staySched hstaySpec using hstayEx
  have hexitEx : ∀ (E : {E : Set (S × A) // M.IsMEC E}) (a : A),
      M.IsMECOutgoingAction E.1 a →
      ∃ (u : S) (haEn : a ∈ M.enabled u) (ρ : MDScheduler M),
        u ∈ ecStates E.1 ∧ (u, a) ∉ E.1 ∧
        (∀ s ∈ ecStates E.1, (s, ρ.act s) ∈ E.1) ∧
        ∀ v ∈ ecStates E.1, M.mdpEventProb ρ.toScheduler v (eventuallyEvent {u}) = 1 := by
    intro E a haOut
    rcases (M.isMECOutgoingAction_iff).mp haOut with ⟨u, huE, haEn, houtE⟩
    obtain ⟨ρ, hstay, hreach⟩ := E.2.isEndComponent.exists_mdScheduler_reach_eq_one huE
    exact ⟨u, haEn, ρ, huE, houtE, hstay, hreach⟩
  let exitSched (E : {E : Set (S × A) // M.IsMEC E}) (α : MECQuotientAction A) :
      MDScheduler M :=
    match α with
    | .tau => staySched E
    | .act a =>
      if h : M.IsMECOutgoingAction E.1 a then
        let u := Classical.choose (hexitEx E a h)
        let haEn := Classical.choose (Classical.choose_spec (hexitEx E a h))
        let ρ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hexitEx E a h)))
        exitMDScheduler M u haEn ρ
      else staySched E
  let fallbackPMF (s : S) : PMF A :=
    if hnt : ¬ M.IsMDPTerminal s then
      PMF.pure (M.not_isMDPTerminal_iff_nonempty.mp hnt).some
    else
      PMF.pure aDef
  have hfallback_supp : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, 0 < fallbackPMF s a →
      a ∈ M.enabled s := by
    intro s hnt a ha
    dsimp only [fallbackPMF] at ha
    rw [dite_eq_left hnt] at ha
    have haEq : a = (M.not_isMDPTerminal_iff_nonempty.mp hnt).some := by
      by_contra hne; simp [PMF.pure_apply, hne] at ha
    rw [haEq]
    exact (M.not_isMDPTerminal_iff_nonempty.mp hnt).some_mem
  let σPMFAux (h : FiniteHistory S A) (hp : M.IsMDPPath h ∧ h.head = M.init)
      (q : MECQuotientState M) (hlast : (M.compressHistory h).histLast = q) : PMF A :=
    let hQ := M.compressHistory h
    match q with
    | .bot => fallbackPMF h.histLast
    | .state s =>
      if hnt : ¬ M.IsMDPTerminal s.1 then
        have hntQ' : ¬ Q.IsMDPTerminal hQ.histLast := by
          rw [hlast]
          exact mt (M.mecQuotient_isTerminal_state_iff hdisj s).mp hnt
        PMF.ofFintype (fun a : A ↦ τ.choose hQ (.act a)) (by
          have htot : (∑ α : MECQuotientAction A, τ.choose hQ α) =
              τ.choose hQ .tau + ∑ a : A, τ.choose hQ (.act a) := by
            let e : (Unit ⊕ A) ≃ MECQuotientAction A :=
              { toFun := fun | Sum.inl () => .tau | Sum.inr a => .act a
                invFun := fun | .tau => Sum.inl () | .act a => Sum.inr a
                left_inv := fun x ↦ by rcases x with ⟨⟩ | a <;> rfl
                right_inv := fun α ↦ by cases α <;> rfl }
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
            rfl
          have htau0 : τ.choose hQ .tau = 0 := by
            by_contra hne
            have hen := τ.choose_support hQ hntQ' .tau (pos_iff_ne_zero.mpr hne)
            rw [hlast, M.mecQuotient_enabled_state_iff hdisj s .tau] at hen
            rcases hen with ⟨_, hEq, _⟩
            cases hEq
          have hsum1 : ∑ α : MECQuotientAction A, τ.choose hQ α = 1 := by
            rw [← tsum_fintype (L := SummationFilter.unconditional _)]
            exact PMF.tsum_coe _
          rw [htot, htau0, zero_add] at hsum1
          exact hsum1)
      else fallbackPMF h.histLast
    | .mec E =>
      have hlastE : h.histLast ∈ ecStates E.1 := by
        have hl := M.compressHistory_last_of_isPath hp.1
        rw [hlast] at hl
        exact (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
      have hIn : M.InMECWith hQ E h := (M.inMECWith_iff hQ E h).mpr ⟨hp.1, hp.2, rfl, hlastE⟩
      let h₀ := Classical.choose (entryPrefix_unique_of_inMECWith M hQ E hlast h hIn)
      let ζ : FiniteHistory S A := ⟨h₀.1.histLast, h.steps.drop h₀.1.steps.length⟩
      let w : MECQuotientAction A → ℝ≥0∞ := fun α ↦ τ.choose hQ α
      have hw : ∑ α : MECQuotientAction A, w α = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact PMF.tsum_coe _
      (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau w hw).choose ζ
  have hσPMFAux_congr : ∀ {h : FiniteHistory S A} {hp₁ hp₂ : M.IsMDPPath h ∧ h.head = M.init}
      {q₁ q₂ : MECQuotientState M} {h₁ : (M.compressHistory h).histLast = q₁}
      {h₂ : (M.compressHistory h).histLast = q₂}, q₁ = q₂ →
      σPMFAux h hp₁ q₁ h₁ = σPMFAux h hp₂ q₂ h₂ := by
    rintro h hp₁ hp₂ q₁ q₂ h₁ h₂ rfl
    rfl
  let σPMF (h : FiniteHistory S A) : PMF A :=
    if hp : M.IsMDPPath h ∧ h.head = M.init then
      σPMFAux h hp (M.compressHistory h).histLast rfl
    else fallbackPMF h.histLast
  have hσPMF_pos : ∀ (h : FiniteHistory S A) (hp : M.IsMDPPath h ∧ h.head = M.init)
      (q : MECQuotientState M) (hlast : (M.compressHistory h).histLast = q),
      σPMF h = σPMFAux h hp q hlast := by
    intro h hp q hlast
    dsimp only [σPMF]
    by_cases hp' : M.IsMDPPath h ∧ h.head = M.init
    · rw [dite_eq_left hp']
      exact hσPMFAux_congr (hp₁ := hp') (hp₂ := hp) hlast
    · exact absurd hp hp'
  have hσPMF_neg : ∀ (h : FiniteHistory S A), ¬ (M.IsMDPPath h ∧ h.head = M.init) →
      σPMF h = fallbackPMF h.histLast := by
    intro h hnp
    dsimp only [σPMF]
    exact dite_eq_right hnp
  let σ : MDPScheduler M :=
    { choose := σPMF
      choose_support := fun h hnt a ha ↦ by
        by_cases hp : M.IsMDPPath h ∧ h.head = M.init
        · cases hlast : (M.compressHistory h).histLast with
          | bot =>
            rw [hσPMF_pos h hp .bot hlast] at ha
            exact hfallback_supp h.histLast hnt a ha
          | state s =>
            rw [hσPMF_pos h hp (.state s) hlast] at ha
            dsimp only [σPMFAux] at ha
            have hsEq : h.histLast = s.1 := by
              have hl := M.compressHistory_last_of_isPath hp.1
              rw [hlast] at hl
              exact (M.mecQuotientProj_eq_state_iff h.histLast s).mp hl.symm
            have hnts : ¬ M.IsMDPTerminal s.1 := hsEq ▸ hnt
            rw [dite_eq_left hnts, PMF.ofFintype_apply] at ha
            have hntQ' : ¬ Q.IsMDPTerminal (M.compressHistory h).histLast := by
              rw [hlast]
              exact mt (M.mecQuotient_isTerminal_state_iff hdisj s).mp hnts
            have hen := τ.choose_support (M.compressHistory h) hntQ' (.act a) ha
            rw [hlast, M.mecQuotient_enabled_state_iff hdisj s (.act a)] at hen
            rcases hen with ⟨a', haEq, haEn⟩
            cases haEq
            exact hsEq ▸ haEn
          | mec E =>
            rw [hσPMF_pos h hp (.mec E) hlast] at ha
            dsimp only [σPMFAux] at ha
            have hlastE : h.histLast ∈ ecStates E.1 := by
              have hl := M.compressHistory_last_of_isPath hp.1
              rw [hlast] at hl
              exact (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
            have hIn : M.InMECWith (M.compressHistory h) E h :=
              (M.inMECWith_iff (M.compressHistory h) E h).mpr ⟨hp.1, hp.2, rfl, hlastE⟩
            let hex := entryPrefix_unique_of_inMECWith M (M.compressHistory h) E hlast h hIn
            let h₀ := Classical.choose hex
            let ζ : FiniteHistory S A := ⟨h₀.1.histLast, h.steps.drop h₀.1.steps.length⟩
            have hζlast : ζ.histLast = h.histLast := by
              obtain ⟨l, hEq, _⟩ := (Classical.choose_spec hex).1
              have hsteps : h.steps.drop h₀.1.steps.length = l := by
                have hs := congrArg FiniteHistory.steps hEq
                change h.steps = h₀.1.steps ++ l at hs
                rw [hs, List.drop_left]
              have hApp : h₀.1.histAppend ζ = h := by
                rw [FiniteHistory.histAppend_def]
                change (⟨h₀.1.head, h₀.1.steps ++ h.steps.drop h₀.1.steps.length⟩ :
                  FiniteHistory S A) = h
                rw [hsteps]
                exact hEq.symm
              rw [← FiniteHistory.histLast_histAppend_eq h₀.1 ζ rfl, hApp]
            have hwSumH : (∑ α : MECQuotientAction A, τ.choose (M.compressHistory h) α) = 1 := by
              rw [← tsum_fintype (L := SummationFilter.unconditional _)]
              exact PMF.tsum_coe _
            let mixS := mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
              (fun α ↦ τ.choose (M.compressHistory h) α) hwSumH
            have hsupp := mixS.choose_support ζ (by rwa [hζlast]) a ha
            rwa [hζlast] at hsupp
        · rw [hσPMF_neg h hp] at ha
          exact hfallback_supp h.histLast hnt a ha }
  have hbridge : ∀ hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A),
      hQ.head = (M.mecQuotient hdisj).init → hQ.histLast ≠ .bot →
      ENNReal.ofReal ((M.mecQuotient hdisj).pathProb τ hQ) = M.entryProb σ hQ := by
    intro hQ hhead hneBot
    induction hQ using FiniteHistory.induction_snoc with
    | hsingle q =>
      rw [FiniteHistory.head_histSingleton, M.mecQuotient_init] at hhead
      rw [EnabledFiniteMDP.pathProb_singleton, ENNReal.ofReal_one]
      subst hhead
      let h0 : {h : FiniteHistory S A //
          M.IsEntryHist (FiniteHistory.histSingleton (M.mecQuotientProj M.init)) h} :=
        ⟨FiniteHistory.histSingleton M.init, (M.isEntryHist_iff _ _).mpr
          ⟨M.isMDPPath_histSingleton M.init, FiniteHistory.head_histSingleton M.init,
            M.compressHistory_singleton M.init, Or.inl (FiniteHistory.steps_histSingleton M.init)⟩⟩
      symm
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
      by_cases hprefNeBot : prefQ.histLast ≠ .bot
      · have ihPref := ih hhead hprefNeBot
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
            by_cases hnt : ¬ M.IsMDPTerminal s.1
            · have hchoose : ∀ h : H_s, σ.choose h.1 a = τ.choose prefQ (.act a) := fun h ↦ by
                change σPMF h.1 a = _
                have hp : M.IsMDPPath h.1 ∧ h.1.head = M.init := ⟨h.2.1, h.2.2.1⟩
                have hcompLast : (M.compressHistory h.1).histLast = .state s := by
                  rw [h.2.2.2.1, hpl]
                rw [hσPMF_pos h.1 hp (.state s) hcompLast]
                dsimp only [σPMFAux]
                rw [dite_eq_left hnt, PMF.ofFintype_apply, h.2.2.2.1]
              have hterm : ∀ h : H_s,
                  ENNReal.ofReal (M.pathProb σ (ePre h).1) * σ.choose (ePre h).1 a *
                    ENNReal.ofReal (M.transSet (ePre h).1.histLast a
                      {t : S | M.mecQuotientProj t = q'}) =
                  ENNReal.ofReal (M.pathProb σ h.1) *
                    (τ.choose prefQ (.act a) *
                      ENNReal.ofReal (M.transSet s.1 a {t : S | M.mecQuotientProj t = q'})) := by
                intro h
                change ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                    ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) =
                      _
                rw [hchoose h, h.2.2.2.2, mul_assoc]
              simp_rw [hterm, ENNReal.tsum_mul_right]
              rw [mul_assoc]
              congr 1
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
            · have htS : M.IsMDPTerminal s.1 := not_not.mp hnt
              have htr0 : M.transSet s.1 a {t : S | M.mecQuotientProj t = q'} = 0 := by
                rw [M.transSet_eq_sum_filter]
                exact Finset.sum_eq_zero fun t _ ↦ M.trans_eq_zero_of_isMDPTerminal htS a t
              rw [htr0, ENNReal.ofReal_zero, mul_zero]
              symm
              refine tsum_eq_zero_iff.mpr fun h ↦ ?_
              change ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                  ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'}) = 0
              rw [h.2.2.2.2, htr0, ENNReal.ofReal_zero, mul_zero]
          | mec E =>
            have hwSum : ∀ q0 : FiniteHistory (MECQuotientState M) (MECQuotientAction A),
                ∑ α : MECQuotientAction A, τ.choose q0 α = 1 := fun q0 ↦ by
              rw [← tsum_fintype (L := SummationFilter.unconditional _)]
              exact PMF.tsum_coe _
            have hσMEC : ∀ (h : FiniteHistory S A) (hp : M.IsMDPPath h ∧ h.head = M.init)
                (hc : M.compressHistory h = prefQ) (hlastE : h.histLast ∈ ecStates E.1),
                σ.choose h =
                  (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                    (fun α ↦ τ.choose prefQ α) (hwSum prefQ)).choose
                    ⟨(Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl h
                      ((M.inMECWith_iff prefQ E h).mpr ⟨hp.1, hp.2, hc, hlastE⟩))).1.histLast,
                      h.steps.drop (Classical.choose
                        (entryPrefix_unique_of_inMECWith M prefQ E hpl h
                          ((M.inMECWith_iff prefQ E h).mpr
                            ⟨hp.1, hp.2, hc, hlastE⟩))).1.steps.length⟩ := by
              intro h hp hc hlastE
              subst hc
              change σPMF h = _
              exact hσPMF_pos h hp (.mec E) hpl
            by_cases haOut : M.IsMECOutgoingAction E.1 a
            · let u := Classical.choose (hexitEx E a haOut)
              let haEn : a ∈ M.enabled u :=
                Classical.choose (Classical.choose_spec (hexitEx E a haOut))
              let ρ := Classical.choose
                (Classical.choose_spec (Classical.choose_spec (hexitEx E a haOut)))
              have hspecEx := Classical.choose_spec
                (Classical.choose_spec (Classical.choose_spec (hexitEx E a haOut)))
              have huE : u ∈ ecStates E.1 := hspecEx.1
              have houtE : (u, a) ∉ E.1 := hspecEx.2.1
              have hstay : ∀ s ∈ ecStates E.1, (s, ρ.act s) ∈ E.1 := hspecEx.2.2.1
              have hreach : ∀ v ∈ ecStates E.1,
                  M.mdpEventProb ρ.toScheduler v (eventuallyEvent {u}) = 1 := hspecEx.2.2.2
              have hexitEq : exitSched E (.act a) = exitMDScheduler M u haEn ρ := by
                simp only [exitSched, haOut, ↓reduceDIte]
                rfl
              rw [M.mecQuotient_trans_mec_act_of_mem hdisj E huE haEn houtE q']
              let H_ent := {h₀ : FiniteHistory S A // M.IsEntryHist prefQ h₀}
              let H_pre := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧
                M.compressHistory h = prefQ ∧ ¬ M.isInternalMECStep h.histLast a}
              let H_min (v : S) := {ζ : FiniteHistory S A //
                ζ.head = v ∧ ζ.histLast = u ∧ (∀ j < ζ.histLength, (ζ.histTake j).histLast ≠ u)}
              have houtOfE : ∀ {h : FiniteHistory S A}, M.InMECWith prefQ E h →
                  ¬ M.isInternalMECStep h.histLast a := by
                intro h hIn hin
                have hIn' := (M.inMECWith_iff prefQ E h).mp hIn
                rcases (M.isInternalMECStep_iff).mp hin with ⟨E', _, hmemE'⟩
                have hlastEn : a ∈ M.enabled h.histLast := E'.2.isEndComponent.enabled_of_mem hmemE'
                have huEq : h.histLast = u :=
                  (IsMECOutgoingAction.unique_state hdisj haEn hlastEn).symm
                have hEE' : E.1 = E'.1 := E.2.eq_of_state_mem E'.2
                  (by rw [← ecStates_def]; exact hIn'.2.2.2) ⟨(h.histLast, a), hmemE', rfl⟩
                exact houtE (huEq ▸ hEE' ▸ hmemE')
              have hEntryE : ∀ h₀ : H_ent, M.InMECWith prefQ E h₀.1 := by
                intro h₀
                rcases (M.isEntryHist_iff prefQ h₀.1).mp h₀.2 with ⟨hp0, hh0, hc0, _⟩
                have hl := M.compressHistory_last_of_isPath hp0
                rw [hc0, hpl] at hl
                exact (M.inMECWith_iff prefQ E h₀.1).mpr
                  ⟨hp0, hh0, hc0, (M.mecQuotientProj_eq_mec_iff h₀.1.histLast E).mp hl.symm⟩
              have hminInMEC : ∀ (h₀ : H_ent) (ζ : H_min h₀.1.histLast),
                  0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1 →
                  M.InMECWith prefQ E (h₀.1.histAppend ζ.1) ∧
                  ∀ i ≤ ζ.1.histLength,
                    M.InMECWith prefQ E (h₀.1.histAppend (ζ.1.histTake i)) := by
                intro h₀ ζ
                rw [hexitEq]
                have haux : ∀ i ≤ ζ.1.histLength,
                    (0 < M.pathProb (exitMDScheduler M u haEn ρ).toScheduler (ζ.1.histTake i) →
                      M.InMECWith prefQ E (h₀.1.histAppend (ζ.1.histTake i))) := by
                  intro i hi
                  induction i with
                  | zero =>
                    have hEq : h₀.1.histAppend (ζ.1.histTake 0) = h₀.1 := by
                      rw [FiniteHistory.histTake_zero, ζ.2.1,
                        FiniteHistory.histAppend_histSingleton]
                    rw [hEq]
                    exact fun _ ↦ hEntryE h₀
                  | succ i ih =>
                    intro hposSucc
                    have hilt : i < ζ.1.histLength := Nat.lt_of_succ_le hi
                    have hiSteps : i < ζ.1.steps.length := by
                      rw [← FiniteHistory.histLength_def]; exact hilt
                    let p := ζ.1.steps[i]'hiSteps
                    have htakeSucc : ζ.1.histTake (i + 1) = (ζ.1.histTake i).histSnoc p.1 p.2 := by
                      refine FiniteHistory.ext (by simp) ?_
                      rw [FiniteHistory.steps_histTake, FiniteHistory.steps_histSnoc,
                        FiniteHistory.steps_histTake, List.take_add_one,
                        List.getElem?_eq_getElem hiSteps, Option.toList_some]
                    rw [htakeSucc, EnabledFiniteMDP.pathProb_snoc] at hposSucc
                    have hposPrev : 0 < M.pathProb (exitMDScheduler M u haEn ρ).toScheduler
                        (ζ.1.histTake i) := by
                      by_contra hle
                      have h0 :
                          M.pathProb (exitMDScheduler M u haEn ρ).toScheduler (ζ.1.histTake i) =
                            0 :=
                        le_antisymm (not_lt.mp hle) (M.pathProb_nonneg _ _)
                      simp [h0] at hposSucc
                    have hprev := (M.inMECWith_iff prefQ E _).mp
                      (ih (Nat.le_of_lt hilt) hposPrev)
                    have hnotU : (ζ.1.histTake i).histLast ≠ u := ζ.2.2.2 i hilt
                    have hlastPrev : (h₀.1.histAppend (ζ.1.histTake i)).histLast =
                      (ζ.1.histTake i).histLast :=
                      FiniteHistory.histLast_histAppend_eq h₀.1 (ζ.1.histTake i)
                        (by rw [FiniteHistory.head_histTake, ζ.2.1])
                    have hmemPrevE : (h₀.1.histAppend (ζ.1.histTake i)).histLast ∈ ecStates E.1 :=
                      hprev.2.2.2
                    have hp1Eq : p.1 = ρ.act (ζ.1.histTake i).histLast := by
                      by_contra hneAct
                      have hch0 : (exitMDScheduler M u haEn ρ).toScheduler.choose
                          (ζ.1.histTake i) p.1 = 0 := by
                        simp [MDScheduler.toScheduler_choose, exitMDScheduler, hnotU,
                          PMF.pure_apply, hneAct]
                      rw [hch0] at hposSucc
                      simp at hposSucc
                    have hinE : ((ζ.1.histTake i).histLast, p.1) ∈ E.1 := by
                      rw [hp1Eq]
                      exact hstay _ (hlastPrev ▸ hmemPrevE)
                    have htrPos : 0 < M.trans (ζ.1.histTake i).histLast p.1 p.2 := by
                      by_contra hle
                      have h0 : M.trans (ζ.1.histTake i).histLast p.1 p.2 = 0 :=
                        le_antisymm (not_lt.mp hle) (M.trans_nonneg _ _ _)
                      simp [h0] at hposSucc
                    have hp2E : p.2 ∈ ecStates E.1 := by
                      rw [ecStates_def]
                      exact E.2.isEndComponent.ec_closed hinE htrPos
                    have hinInt :
                        M.isInternalMECStep (h₀.1.histAppend (ζ.1.histTake i)).histLast p.1 :=
                      (M.isInternalMECStep_iff).mpr ⟨E, hmemPrevE, hlastPrev ▸ hinE⟩
                    rw [htakeSucc, FiniteHistory.histAppend_histSnoc]
                    refine (M.inMECWith_iff prefQ E _).mpr
                      ⟨(M.isMDPPath_histSnoc_iff _ _ _).mpr ⟨hprev.1, hlastPrev ▸ htrPos⟩,
                        by simpa using hprev.2.1, ?_, by simp [hp2E]⟩
                    rw [M.compressHistory_snoc_of_internal _ _ hinInt, hprev.2.2.1]
                refine fun hpos ↦ ⟨?_, fun i hi ↦ ?_⟩
                · have hres := haux ζ.1.histLength le_rfl (by simpa using hpos)
                  rwa [FiniteHistory.histTake_histLength] at hres
                · refine haux i hi (by
                    by_contra hle
                    have h0 : M.pathProb (exitMDScheduler M u haEn ρ).toScheduler (ζ.1.histTake i) =
                        0 :=
                      le_antisymm (not_lt.mp hle) (M.pathProb_nonneg _ _)
                    have hsplit := M.pathProb_append (exitMDScheduler M u haEn ρ).toScheduler
                      (h₁ := ζ.1.histTake i) (h₂ :=
                        ⟨(ζ.1.histTake i).histLast, ζ.1.steps.drop i⟩) rfl
                    have happ : (ζ.1.histTake i).histAppend ⟨(ζ.1.histTake i).histLast,
                      ζ.1.steps.drop i⟩ =
                        ζ.1 := by
                      refine FiniteHistory.ext (by simp) ?_
                      rw [FiniteHistory.steps_histAppend, FiniteHistory.steps_histTake,
                        List.take_append_drop]
                    rw [happ, h0, zero_mul] at hsplit
                    linarith)
              let ExitPair := Σ h₀ : H_ent, H_min h₀.1.histLast
              let ExitPos := {p : ExitPair //
                0 < M.pathProb (exitSched E (.act a)).toScheduler p.2.1}
              have hBridgeExit :
                  (∑' h : H_pre, ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                    ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'})) =
                  M.entryProb σ prefQ * τ.choose prefQ (.act a) *
                    ENNReal.ofReal (M.transSet u a {t : S | M.mecQuotientProj t = q'}) := by
                have hσAtIn : ∀ (h₀ : H_ent) (ζ : FiniteHistory S A)
                    (hIn : ∀ i ≤ ζ.histLength, M.InMECWith prefQ E (h₀.1.histAppend (ζ.histTake i)))
                    (hPref : ∀ (i : ℕ) (hi : i ≤ ζ.histLength),
                      Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                        (h₀.1.histAppend (ζ.histTake i)) (hIn i hi)) = h₀)
                    (hHead : ζ.head = h₀.1.histLast) (i : ℕ) (hi : i ≤ ζ.histLength),
                    σ.choose (h₀.1.histAppend (ζ.histTake i)) =
                    (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                      (fun α ↦ τ.choose prefQ α) (hwSum prefQ)).choose (ζ.histTake i) := by
                  intro h₀ ζ hIn hPref hHead i hi
                  have hInK := (M.inMECWith_iff prefQ E _).mp (hIn i hi)
                  rw [hσMEC (h₀.1.histAppend (ζ.histTake i)) ⟨hInK.1,
                    hInK.2.1⟩ hInK.2.2.1 hInK.2.2.2]
                  have hEq0 : Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                      (h₀.1.histAppend (ζ.histTake i)) (hIn i hi)) = h₀ := hPref i hi
                  have hζEq : (⟨(Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                      (h₀.1.histAppend (ζ.histTake i)) (hIn i hi))).1.histLast,
                      (h₀.1.histAppend (ζ.histTake i)).steps.drop
                        (Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                          (h₀.1.histAppend (ζ.histTake i)) (hIn i hi))).1.steps.length⟩ :
                      FiniteHistory S A) = ζ.histTake i := by
                    refine FiniteHistory.ext
                      (by rw [hEq0, FiniteHistory.head_histTake]; exact hHead.symm) ?_
                    rw [hEq0, FiniteHistory.steps_histAppend]
                    change (h₀.1.steps ++ (ζ.histTake i).steps).drop h₀.1.steps.length =
                      (ζ.histTake i).steps
                    rw [List.drop_left]
                  rw [hζEq]
                have hResOfInMEC : ∀ (h₀ : H_ent) (ζ : FiniteHistory S A)
                    (hIn : ∀ i ≤ ζ.histLength, M.InMECWith prefQ E (h₀.1.histAppend (ζ.histTake i)))
                    (hPref : ∀ (i : ℕ) (hi : i ≤ ζ.histLength),
                      Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                        (h₀.1.histAppend (ζ.histTake i)) (hIn i hi)) = h₀)
                    (hHead : ζ.head = h₀.1.histLast),
                    M.pathProb (σ.schedResidual h₀.1) ζ =
                    M.pathProb (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                      (fun α ↦ τ.choose prefQ α) (hwSum prefQ)) ζ := by
                  intro h₀ ζ hIn hPref hHead
                  have haux : ∀ k ≤ ζ.histLength,
                      M.pathProb (σ.schedResidual h₀.1) (ζ.histTake k) =
                      M.pathProb (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                        (fun α ↦ τ.choose prefQ α) (hwSum prefQ)) (ζ.histTake k) := by
                    intro k hk
                    induction k with
                    | zero => simp
                    | succ k ihk =>
                      have hklt : k < ζ.histLength := Nat.lt_of_succ_le hk
                      have hkSteps : k < ζ.steps.length := by
                        rw [← FiniteHistory.histLength_def]; exact hklt
                      let st := ζ.steps[k]'hkSteps
                      have htakeSucc : ζ.histTake (k + 1) = (ζ.histTake k).histSnoc st.1 st.2 := by
                        refine FiniteHistory.ext (by simp) ?_
                        rw [FiniteHistory.steps_histTake, FiniteHistory.steps_histSnoc,
                          FiniteHistory.steps_histTake, List.take_add_one,
                          List.getElem?_eq_getElem hkSteps, Option.toList_some]
                      rw [htakeSucc, EnabledFiniteMDP.pathProb_snoc, EnabledFiniteMDP.pathProb_snoc,
                        ihk (Nat.le_of_lt hklt)]
                      have hch : (σ.schedResidual h₀.1).choose (ζ.histTake k) =
                          (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                            (fun α ↦ τ.choose prefQ α) (hwSum prefQ)).choose (ζ.histTake k) := by
                        rw [σ.schedResidual_choose_of_head_eq h₀.1 (ζ.histTake k) (by simp [hHead])]
                        exact hσAtIn h₀ ζ hIn hPref hHead k (Nat.le_of_lt hklt)
                      rw [hch]
                  have hres := haux ζ.histLength le_rfl
                  rwa [FiniteHistory.histTake_histLength] at hres
                have hStepAtU : ∀ (ξ : FiniteHistory S A), ξ.histLast = u →
                    ENNReal.ofReal (M.pathProb
                      (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                        (fun β ↦ τ.choose prefQ β) (hwSum prefQ)) ξ) *
                    (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                      (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ξ a =
                    τ.choose prefQ (.act a) *
                      ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler ξ) := by
                  intro ξ hξU
                  rw [pathProb_mixScheduler_eq]
                  let W := ∑ β : MECQuotientAction A, τ.choose prefQ β *
                    ENNReal.ofReal (M.pathProb (exitSched E β).toScheduler ξ)
                  by_cases hpos : 0 < W
                  · have hWneTop : W ≠ ⊤ := by
                      have hle : W ≤ ∑ β : MECQuotientAction A, τ.choose prefQ β * 1 :=
                        Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_left
                          (ENNReal.ofReal_le_one.mpr (M.pathProb_le_one _ ξ)) bot_le
                      have h1 : (∑ β : MECQuotientAction A, τ.choose prefQ β * (1 : ℝ≥0∞)) = 1 := by
                        simp_rw [mul_one]
                        exact hwSum prefQ
                      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq h1)
                    have hc : (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                        (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ξ a =
                        (∑ β : MECQuotientAction A, τ.choose prefQ β *
                          ENNReal.ofReal (M.pathProb (exitSched E β).toScheduler ξ) *
                          (exitSched E β).toScheduler.choose ξ a) / W := by
                      rw [show (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                        (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ξ a =
                        (∑ β : MECQuotientAction A, τ.choose prefQ β *
                          ENNReal.ofReal (M.pathProb (exitSched E β).toScheduler ξ) *
                          (exitSched E β).toScheduler.choose ξ a) / W from by
                        dsimp only [mixScheduler]
                        rw [dite_eq_left hpos, PMF.ofFintype_apply]]
                    change W * (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                      (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ξ a = _
                    rw [hc, ENNReal.mul_div_cancel hpos.ne' hWneTop]
                    rw [Finset.sum_eq_single (.act a)]
                    · have hch1 : (exitSched E (.act a)).toScheduler.choose ξ a = 1 := by
                        rw [hexitEq]
                        simp only [MDScheduler.toScheduler_choose, exitMDScheduler, hξU,
                          ↓reduceIte, PMF.pure_apply]
                      rw [hch1, mul_one]
                    · intro β _ hne
                      by_cases hch0 : (exitSched E β).toScheduler.choose ξ a = 0
                      · rw [hch0, mul_zero]
                      · exfalso
                        have hActEq : (exitSched E β).act ξ.histLast = a := by
                          by_contra hneAct
                          exact hch0 (by
                            simp [MDScheduler.toScheduler_choose, PMF.pure_apply,
                              Ne.symm hneAct])
                        cases β with
                        | tau =>
                          exact houtE ((hξU ▸ hActEq) ▸ hstaySpec E u huE)
                        | act b =>
                          have hba : b ≠ a := fun hEq ↦ hne (congrArg MECQuotientAction.act hEq)
                          by_cases hbOut : M.IsMECOutgoingAction E.1 b
                          · let ub := Classical.choose (hexitEx E b hbOut)
                            let haEnb :=
                              Classical.choose (Classical.choose_spec (hexitEx E b hbOut))
                            let ρb := Classical.choose
                              (Classical.choose_spec (Classical.choose_spec (hexitEx E b hbOut)))
                            have hstayB := (Classical.choose_spec
                              (Classical.choose_spec (Classical.choose_spec
                                (hexitEx E b hbOut)))).2.2.1
                            have hexitB : exitSched E (.act b) = exitMDScheduler M ub haEnb ρb := by
                              simp only [exitSched, hbOut, ↓reduceDIte]
                              rfl
                            by_cases hub : u = ub
                            · have hactB : (exitSched E (.act b)).act u = b := by
                                rw [hexitB]
                                simp [exitMDScheduler, hub]
                              exact hba (hactB.symm.trans (hξU ▸ hActEq))
                            · have hactB : (exitSched E (.act b)).act u = ρb.act u := by
                                rw [hexitB]
                                simp [exitMDScheduler, hub]
                              exact houtE ((hactB.symm.trans (hξU ▸ hActEq)) ▸ hstayB u huE)
                          · have hactT : (exitSched E (.act b)).act u = (staySched E).act u := by
                              simp [exitSched, hbOut]
                            exact houtE ((hactT.symm.trans (hξU ▸ hActEq)) ▸ hstaySpec E u huE)
                    · intro hmem; exact absurd (Finset.mem_univ _) hmem
                  · have hW0 : W = 0 := le_antisymm (not_lt.mp hpos) bot_le
                    have hleA : τ.choose prefQ (.act a) *
                        ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler ξ) ≤ W :=
                      Finset.single_le_sum (f := fun β : MECQuotientAction A ↦ τ.choose prefQ β *
                        ENNReal.ofReal (M.pathProb (exitSched E β).toScheduler ξ))
                        (fun _ _ ↦ bot_le) (Finset.mem_univ (MECQuotientAction.act a))
                    rw [hW0] at hleA
                    change W * (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                      (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ξ a = _
                    rw [hW0, zero_mul, le_antisymm hleA bot_le]
                have hZeroNotPair : ∀ h : H_pre,
                    (¬ ∃ p : ExitPos, p.1.1.1.histAppend p.1.2.1 = h.1) →
                    ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a = 0 := by
                  intro ⟨h, hp, hh, hc, hout⟩ hnot
                  by_cases hlastU : h.histLast = u
                  · have hl := M.compressHistory_last_of_isPath hp
                    rw [hc, hpl] at hl
                    have hlastE : h.histLast ∈ ecStates E.1 :=
                      (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
                    have hIn : M.InMECWith prefQ E h :=
                      (M.inMECWith_iff prefQ E h).mpr ⟨hp, hh, hc, hlastE⟩
                    let hex := entryPrefix_unique_of_inMECWith M prefQ E hpl h hIn
                    obtain ⟨l, hEq, hInv⟩ := (Classical.choose_spec hex).1
                    let h₀ := Classical.choose hex
                    let ζ : FiniteHistory S A := ⟨h₀.1.histLast, l⟩
                    have hζhead : ζ.head = h₀.1.histLast := rfl
                    have hApp : h₀.1.histAppend ζ = h := by
                      refine FiniteHistory.ext ?_ ?_
                      · rw [FiniteHistory.head_histAppend]
                        exact (congrArg FiniteHistory.head hEq).symm
                      · rw [FiniteHistory.steps_histAppend]
                        exact (congrArg FiniteHistory.steps hEq).symm
                    have hζlast : ζ.histLast = u := by
                      rw [← FiniteHistory.histLast_histAppend_eq h₀.1 ζ hζhead.symm, hApp, hlastU]
                    have hInAll : ∀ i ≤ ζ.histLength,
                        M.InMECWith prefQ E (h₀.1.histAppend (ζ.histTake i)) := fun i hi ↦ by
                      have hi' : i ≤ l.length := by simpa [ζ, FiniteHistory.histLength_def] using hi
                      have hEqTake : (⟨h₀.1.head, h₀.1.steps ++ l.take i⟩ :
                          FiniteHistory S A) = h₀.1.histAppend (ζ.histTake i) := by
                        rw [FiniteHistory.histAppend_def, FiniteHistory.steps_histTake]
                      exact hEqTake ▸ hInv i hi'
                    have hPrefAll : ∀ (i : ℕ) (hi : i ≤ ζ.histLength),
                        Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                          (h₀.1.histAppend (ζ.histTake i)) (hInAll i hi)) = h₀ := fun i hi ↦ by
                      refine (Classical.choose_spec
                        (entryPrefix_unique_of_inMECWith M prefQ E hpl
                          (h₀.1.histAppend (ζ.histTake i)) (hInAll i hi))).2 h₀
                        ⟨l.take i, by rw [FiniteHistory.histAppend_def,
                          FiniteHistory.steps_histTake],
                          fun j hj ↦ ?_⟩ |>.symm
                      have hi' : i ≤ l.length := by simpa [ζ, FiniteHistory.histLength_def] using hi
                      have hj' : j ≤ i := by
                        rw [List.length_take] at hj
                        exact hj.trans (min_le_left _ _)
                      rw [List.take_take, Nat.min_eq_left hj']
                      exact hInv j (hj'.trans hi')
                    have hResEq := hResOfInMEC h₀ ζ hInAll hPrefAll hζhead
                    have hAppProb : M.pathProb σ h =
                        M.pathProb σ h₀.1 * M.pathProb (σ.schedResidual h₀.1) ζ := by
                      rw [← hApp]
                      exact M.pathProb_append σ hζhead.symm
                    have hσLast := hσAtIn h₀ ζ hInAll hPrefAll hζhead ζ.histLength le_rfl
                    rw [FiniteHistory.histTake_histLength, hApp] at hσLast
                    by_cases hmin : ∀ j < ζ.histLength, (ζ.histTake j).histLast ≠ u
                    · have hpos0 : ¬ 0 < M.pathProb (exitSched E (.act a)).toScheduler ζ :=
                        fun hpos ↦ hnot ⟨⟨⟨h₀, ⟨ζ, hζhead, hζlast, hmin⟩⟩, hpos⟩, hApp⟩
                      have hp0 : M.pathProb (exitSched E (.act a)).toScheduler ζ = 0 :=
                        le_antisymm (not_lt.mp hpos0) (M.pathProb_nonneg _ _)
                      rw [hAppProb, ENNReal.ofReal_mul (M.pathProb_nonneg _ _), hResEq, mul_assoc,
                        hσLast, hStepAtU ζ hζlast, hp0, ENNReal.ofReal_zero, mul_zero, mul_zero]
                    · push Not at hmin
                      obtain ⟨j, hj, hjU⟩ := hmin
                      have hjlt : j < ζ.steps.length := by
                        rw [← FiniteHistory.histLength_def]; exact hj
                      let st := ζ.steps[j]'hjlt
                      have htakeSucc : ζ.histTake (j + 1) = (ζ.histTake j).histSnoc st.1 st.2 := by
                        refine FiniteHistory.ext (by simp) ?_
                        rw [FiniteHistory.steps_histTake, FiniteHistory.steps_histSnoc,
                          FiniteHistory.steps_histTake, List.take_add_one,
                          List.getElem?_eq_getElem hjlt, Option.toList_some]
                      have hInSucc := (M.inMECWith_iff prefQ E _).mp
                        (hInAll (j + 1) (Nat.succ_le_of_lt hj))
                      have hInPrev := (M.inMECWith_iff prefQ E _).mp
                        (hInAll j (Nat.le_of_lt hj))
                      have hneA : st.1 ≠ a := by
                        intro hstA
                        rw [htakeSucc, FiniteHistory.histAppend_histSnoc] at hInSucc
                        have hlastJ : (h₀.1.histAppend (ζ.histTake j)).histLast = u := by
                          rw [FiniteHistory.histLast_histAppend_eq h₀.1 (ζ.histTake j)
                            (by simp [hζhead]), hjU]
                        have houtJ :
                            ¬ M.isInternalMECStep (h₀.1.histAppend (ζ.histTake j)).histLast
                              st.1 := by
                          rw [hlastJ, hstA]
                          exact fun hin ↦ False.elim (by
                            rcases (M.isInternalMECStep_iff).mp hin with ⟨E', _, hmemE'⟩
                            have hEE' : E.1 = E'.1 := E.2.eq_of_state_mem E'.2
                              (by rw [← ecStates_def]; exact huE) ⟨(u, a), hmemE', rfl⟩
                            exact houtE (hEE' ▸ hmemE'))
                        have hcompSucc := hInSucc.2.2.1
                        rw [M.compressHistory_snoc_of_not_internal _ _ houtJ,
                          hInPrev.2.2.1] at hcompSucc
                        have hlen := congrArg FiniteHistory.histLength hcompSucc
                        rw [FiniteHistory.histLength_histSnoc] at hlen
                        exact Nat.succ_ne_self _ hlen
                      have hpTake0 : M.pathProb (exitSched E (.act a)).toScheduler
                          (ζ.histTake (j + 1)) = 0 := by
                        rw [htakeSucc, EnabledFiniteMDP.pathProb_snoc, hexitEq]
                        have hch0 : (exitMDScheduler M u haEn ρ).toScheduler.choose
                            (ζ.histTake j) st.1 = 0 := by
                          simp [MDScheduler.toScheduler_choose, exitMDScheduler, hjU,
                            PMF.pure_apply, hneA]
                        rw [hch0]
                        simp
                      have hp0 : M.pathProb (exitSched E (.act a)).toScheduler ζ = 0 := by
                        have hsplit := M.pathProb_append (exitSched E (.act a)).toScheduler
                          (h₁ := ζ.histTake (j + 1)) (h₂ := ⟨(ζ.histTake (j + 1)).histLast,
                            ζ.steps.drop (j + 1)⟩) rfl
                        have happ : (ζ.histTake (j + 1)).histAppend
                            ⟨(ζ.histTake (j + 1)).histLast, ζ.steps.drop (j + 1)⟩ = ζ := by
                          refine FiniteHistory.ext (by simp) ?_
                          rw [FiniteHistory.steps_histAppend, FiniteHistory.steps_histTake,
                            List.take_append_drop]
                        rw [happ, hpTake0, zero_mul] at hsplit
                        exact hsplit
                      rw [hAppProb, ENNReal.ofReal_mul (M.pathProb_nonneg _ _), hResEq, mul_assoc,
                        hσLast, hStepAtU ζ hζlast, hp0, ENNReal.ofReal_zero, mul_zero, mul_zero]
                  · have hl := M.compressHistory_last_of_isPath hp
                    rw [hc, hpl] at hl
                    have hlastE : h.histLast ∈ ecStates E.1 :=
                      (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
                    have hnt : ¬ M.IsMDPTerminal h.histLast :=
                      E.2.isEndComponent.ec_not_isMDPTerminal
                        (by rw [← ecStates_def]; exact hlastE)
                    have haNot : a ∉ M.enabled h.histLast := fun haEn' ↦
                      hlastU (IsMECOutgoingAction.unique_state hdisj haEn' haEn)
                    have hc0 : σ.choose h a = 0 := by
                      by_contra hne
                      exact haNot (σ.choose_support h hnt a (pos_iff_ne_zero.mpr hne))
                    rw [hc0, mul_zero]
                let fPre : H_pre → ℝ≥0∞ := fun h ↦
                  ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a *
                    ENNReal.ofReal (M.transSet h.1.histLast a {t : S | M.mecQuotientProj t = q'})
                have hPairToPre : ∀ p : ExitPos,
                    M.IsMDPPath (p.1.1.1.histAppend p.1.2.1) ∧
                      (p.1.1.1.histAppend p.1.2.1).head = M.init ∧
                    M.compressHistory (p.1.1.1.histAppend p.1.2.1) = prefQ ∧
                    ¬ M.isInternalMECStep (p.1.1.1.histAppend p.1.2.1).histLast a := fun p ↦ by
                  have hIn := (M.inMECWith_iff prefQ E _).mp (hminInMEC p.1.1 p.1.2 p.2).1
                  exact ⟨hIn.1, hIn.2.1, hIn.2.2.1, houtOfE (hminInMEC p.1.1 p.1.2 p.2).1⟩
                let gMap : ExitPos → H_pre := fun p ↦
                  ⟨p.1.1.1.histAppend p.1.2.1, hPairToPre p⟩
                have hgInj : Function.Injective gMap := by
                  rintro ⟨⟨h₁, ζ₁⟩, hp1⟩ ⟨⟨h₂, ζ₂⟩, hp2⟩ hEq
                  have hEqH : h₁.1.histAppend ζ₁.1 = h₂.1.histAppend ζ₂.1 :=
                    congrArg Subtype.val hEq
                  have hUniq1 := (Classical.choose_spec
                    (entryPrefix_unique_of_inMECWith M prefQ E hpl
                      (h₁.1.histAppend ζ₁.1) (hminInMEC h₁ ζ₁ hp1).1)).2
                  have hh1 : h₁ = Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                      (h₁.1.histAppend ζ₁.1) (hminInMEC h₁ ζ₁ hp1).1) :=
                    hUniq1 h₁ ⟨ζ₁.1.steps, FiniteHistory.histAppend_def h₁.1 ζ₁.1, fun i hi ↦ by
                      have hi' : i ≤ ζ₁.1.histLength := by
                        simpa [FiniteHistory.histLength_def] using hi
                      have hEqTake : (⟨h₁.1.head, h₁.1.steps ++ ζ₁.1.steps.take i⟩ :
                          FiniteHistory S A) = h₁.1.histAppend (ζ₁.1.histTake i) := by
                        rw [FiniteHistory.histAppend_def, FiniteHistory.steps_histTake]
                      exact hEqTake ▸ (hminInMEC h₁ ζ₁ hp1).2 i hi'⟩
                  have hh2 : h₂ = Classical.choose
                      (entryPrefix_unique_of_inMECWith M prefQ E hpl
                        (h₁.1.histAppend ζ₁.1) (hminInMEC h₁ ζ₁ hp1).1) :=
                    hUniq1 h₂
                      ⟨ζ₂.1.steps, hEqH.trans (FiniteHistory.histAppend_def h₂.1 ζ₂.1),
                        fun i hi ↦ by
                          have hi' : i ≤ ζ₂.1.histLength := by
                            simpa [FiniteHistory.histLength_def] using hi
                          have hsub := (hminInMEC h₂ ζ₂ hp2).2 i hi'
                          have hEqTake : (⟨h₂.1.head, h₂.1.steps ++ ζ₂.1.steps.take i⟩ :
                              FiniteHistory S A) = h₂.1.histAppend (ζ₂.1.histTake i) := by
                            rw [FiniteHistory.histAppend_def, FiniteHistory.steps_histTake]
                          exact hEqTake ▸ hsub⟩
                  obtain rfl : h₁ = h₂ := hh1.trans hh2.symm
                  have hstepsZ : ζ₁.1.steps = ζ₂.1.steps := by
                    have hs := congrArg FiniteHistory.steps hEqH
                    rw [FiniteHistory.steps_histAppend, FiniteHistory.steps_histAppend,
                      List.append_right_inj] at hs
                    exact hs
                  have hζEq : ζ₁ = ζ₂ :=
                    Subtype.ext (FiniteHistory.ext (ζ₁.2.1.trans ζ₂.2.1.symm) hstepsZ)
                  subst hζEq
                  rfl
                have hzeroNotImg : ∀ h : H_pre, h ∉ Set.range gMap → fPre h = 0 := by
                  intro h hnot
                  have hnot' : ¬ ∃ p : ExitPos, p.1.1.1.histAppend p.1.2.1 = h.1 := by
                    rintro ⟨p, hp⟩
                    exact hnot ⟨p, Subtype.ext hp⟩
                  dsimp only [fPre]
                  rw [hZeroNotPair h hnot', zero_mul]
                have htsumEq : (∑' h : H_pre, fPre h) = ∑' p : ExitPos, fPre (gMap p) :=
                  (hgInj.tsum_eq (fun h hmem ↦ by
                    by_contra h0
                    exact hmem (hzeroNotImg h h0))).symm
                have hPairTerm : ∀ p : ExitPos,
                    fPre (gMap p) =
                      ENNReal.ofReal (M.pathProb σ p.1.1.1) *
                        (τ.choose prefQ (.act a) *
                          ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler p.1.2.1)) *
                        ENNReal.ofReal (M.transSet u a {t : S | M.mecQuotientProj t = q'}) := by
                  rintro ⟨⟨h₀, ζ⟩, hpos⟩
                  dsimp only [fPre, gMap]
                  have hlastApp : (h₀.1.histAppend ζ.1).histLast = u := by
                    rw [FiniteHistory.histLast_histAppend_eq h₀.1 ζ.1 ζ.2.1.symm, ζ.2.2.1]
                  have hAppProb : M.pathProb σ (h₀.1.histAppend ζ.1) =
                      M.pathProb σ h₀.1 * M.pathProb (σ.schedResidual h₀.1) ζ.1 :=
                    M.pathProb_append σ ζ.2.1.symm
                  have hInAll : ∀ i ≤ ζ.1.histLength,
                      M.InMECWith prefQ E (h₀.1.histAppend (ζ.1.histTake i)) :=
                    (hminInMEC h₀ ζ hpos).2
                  have hPrefAll : ∀ (i : ℕ) (hi : i ≤ ζ.1.histLength),
                      Classical.choose (entryPrefix_unique_of_inMECWith M prefQ E hpl
                        (h₀.1.histAppend (ζ.1.histTake i)) (hInAll i hi)) = h₀ := fun i hi ↦ by
                    refine (Classical.choose_spec
                      (entryPrefix_unique_of_inMECWith M prefQ E hpl
                        (h₀.1.histAppend (ζ.1.histTake i)) (hInAll i hi))).2 h₀
                      ⟨ζ.1.steps.take i,
                        by rw [FiniteHistory.histAppend_def, FiniteHistory.steps_histTake],
                        fun j hj ↦ ?_⟩ |>.symm
                    have hi' : i ≤ ζ.1.histLength := hi
                    have hj' : j ≤ i := by
                      rw [List.length_take] at hj
                      exact hj.trans (min_le_left _ _)
                    have hsub := hInAll j (hj'.trans hi')
                    have hEqTake : (⟨h₀.1.head, h₀.1.steps ++ (ζ.1.steps.take i).take j⟩ :
                        FiniteHistory S A) = h₀.1.histAppend (ζ.1.histTake j) := by
                      rw [FiniteHistory.histAppend_def, FiniteHistory.steps_histTake,
                        List.take_take, Nat.min_eq_left hj']
                    exact hEqTake ▸ hsub
                  have hResEq := hResOfInMEC h₀ ζ.1 hInAll hPrefAll ζ.2.1
                  have hσLast := hσAtIn h₀ ζ.1 hInAll hPrefAll ζ.2.1 ζ.1.histLength le_rfl
                  rw [FiniteHistory.histTake_histLength] at hσLast
                  rw [hlastApp, hAppProb, ENNReal.ofReal_mul (M.pathProb_nonneg _ _), hResEq,
                    hσLast]
                  have hStep := hStepAtU ζ.1 ζ.2.2.1
                  rw [mul_assoc (ENNReal.ofReal (M.pathProb σ h₀.1)), hStep, mul_assoc]
                rw [htsumEq]
                simp_rw [hPairTerm, ENNReal.tsum_mul_right]
                congr 1
                let ePos : ExitPos ≃
                    (Σ h₀ : H_ent, {ζ : H_min h₀.1.histLast //
                      0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1}) :=
                  { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
                    invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                rw [← Equiv.tsum_eq ePos.symm, tsum_sigma', entryProb_def, ← ENNReal.tsum_mul_right]
                refine tsum_congr fun h₀ ↦ ?_
                have hmin1 : (∑' ζ : {ζ : H_min h₀.1.histLast //
                    0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1},
                    τ.choose prefQ (.act a) *
                      ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler ζ.1.1)) =
                    τ.choose prefQ (.act a) := by
                  rw [ENNReal.tsum_mul_left]
                  have hAll1 : (∑' ζ : H_min h₀.1.histLast,
                      ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler ζ.1)) = 1 := by
                    rw [hexitEq]
                    exact exitMDScheduler_tsum_minimal_eq_one M E.1 u a haEn ρ hreach
                      h₀.1.histLast ((M.inMECWith_iff prefQ E h₀.1).mp (hEntryE h₀)).2.2.2
                  have htsumZ : (∑' ζ : {ζ : H_min h₀.1.histLast //
                      0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1},
                      ENNReal.ofReal
                        (M.pathProb (exitSched E (.act a)).toScheduler ζ.1.1)) = 1 := by
                    let fZ : H_min h₀.1.histLast → ℝ≥0∞ := fun ζ ↦
                      ENNReal.ofReal (M.pathProb (exitSched E (.act a)).toScheduler ζ.1)
                    change (∑' ζ : {ζ : H_min h₀.1.histLast //
                        0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1}, fZ ζ.1) = 1
                    rw [Function.Injective.tsum_eq (f := fZ) Subtype.val_injective (fun ζ hmem ↦ by
                      by_contra h0
                      have hpos : 0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1 := by
                        by_contra hle
                        have hz : M.pathProb (exitSched E (.act a)).toScheduler ζ.1 = 0 :=
                          le_antisymm (not_lt.mp hle) (M.pathProb_nonneg _ _)
                        exact hmem (by simp [fZ, hz])
                      exact h0 ⟨⟨ζ, hpos⟩, rfl⟩)]
                    exact hAll1
                  rw [htsumZ, mul_one]
                have hinner : (∑' j : {ζ : H_min h₀.1.histLast //
                    0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1},
                    ENNReal.ofReal (M.pathProb σ (ePos.symm ⟨h₀, j⟩).1.1.1) *
                      (τ.choose prefQ (.act a) *
                        ENNReal.ofReal
                          (M.pathProb (exitSched E (.act a)).toScheduler
                            (ePos.symm ⟨h₀, j⟩).1.2.1))) =
                    ENNReal.ofReal (M.pathProb σ h₀.1) *
                      (∑' ζ : {ζ : H_min h₀.1.histLast //
                        0 < M.pathProb (exitSched E (.act a)).toScheduler ζ.1},
                        τ.choose prefQ (.act a) *
                          ENNReal.ofReal
                            (M.pathProb (exitSched E (.act a)).toScheduler ζ.1.1)) := by
                  rw [← ENNReal.tsum_mul_left]
                  rfl
                rw [hinner, hmin1]
              exact hBridgeExit.symm
            · have htr0 : Q.trans (.mec E) (.act a) q' = 0 :=
                M.mecQuotient_trans_mec_act_of_not hdisj E haOut q'
              rw [htr0, ENNReal.ofReal_zero, mul_zero]
              symm
              refine tsum_eq_zero_iff.mpr fun ⟨h, hp, hh, hc, hout⟩ ↦ ?_
              have hl := M.compressHistory_last_of_isPath hp
              rw [hc, hpl] at hl
              have hlastE : h.histLast ∈ ecStates E.1 :=
                (M.mecQuotientProj_eq_mec_iff h.histLast E).mp hl.symm
              have hIn : M.InMECWith prefQ E h :=
                (M.inMECWith_iff prefQ E h).mpr ⟨hp, hh, hc, hlastE⟩
              let hex := entryPrefix_unique_of_inMECWith M prefQ E hpl h hIn
              let h₀ := Classical.choose hex
              let ζ : FiniteHistory S A := ⟨h₀.1.histLast, h.steps.drop h₀.1.steps.length⟩
              have hσEq : σ.choose h =
                  (mixScheduler M (fun β ↦ (exitSched E β).toScheduler) .tau
                    (fun β ↦ τ.choose prefQ β) (hwSum prefQ)).choose ζ :=
                hσMEC h ⟨hp, hh⟩ hc hlastE
              have hExitBeta0 : ∀ β : MECQuotientAction A,
                  (exitSched E β).toScheduler.choose ζ a = 0 := by
                intro β
                by_cases hch0 : (exitSched E β).toScheduler.choose ζ a = 0
                · exact hch0
                · exfalso
                  have hActEq : (exitSched E β).act ζ.histLast = a := by
                    by_contra hneAct
                    exact hch0 (by
                      simp [MDScheduler.toScheduler_choose, PMF.pure_apply, Ne.symm hneAct])
                  have hζlast : ζ.histLast = h.histLast := by
                    obtain ⟨l, hEq, _⟩ := (Classical.choose_spec hex).1
                    have hsteps : h.steps.drop h₀.1.steps.length = l := by
                      have hs := congrArg FiniteHistory.steps hEq
                      change h.steps = h₀.1.steps ++ l at hs
                      rw [hs, List.drop_left]
                    have hApp : h₀.1.histAppend ζ = h := by
                      rw [FiniteHistory.histAppend_def]
                      change (⟨h₀.1.head, h₀.1.steps ++ h.steps.drop h₀.1.steps.length⟩ :
                        FiniteHistory S A) = h
                      rw [hsteps]
                      exact hEq.symm
                    rw [← FiniteHistory.histLast_histAppend_eq h₀.1 ζ rfl, hApp]
                  have hActH : (exitSched E β).act h.histLast = a := hζlast ▸ hActEq
                  have hnt : ¬ M.IsMDPTerminal h.histLast :=
                    E.2.isEndComponent.ec_not_isMDPTerminal
                      (by rw [← ecStates_def]; exact hlastE)
                  have haEn : a ∈ M.enabled h.histLast :=
                    hActH ▸ (exitSched E β).act_mem h.histLast hnt
                  exact haOut ((M.isMECOutgoingAction_iff).mpr ⟨h.histLast, hlastE, haEn,
                    fun hmemE ↦
                    hout ((M.isInternalMECStep_iff).mpr ⟨E, hlastE, hmemE⟩)⟩)
              have hc0 : σ.choose h a = 0 := by
                rw [hσEq]
                dsimp only [mixScheduler]
                split_ifs
                · rw [PMF.ofFintype_apply]
                  have hsum0 : (∑ i : MECQuotientAction A, τ.choose prefQ i *
                      ENNReal.ofReal (M.pathProb (exitSched E i).toScheduler ζ) *
                      (exitSched E i).toScheduler.choose ζ a) = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ by rw [hExitBeta0 i, mul_zero]
                  rw [hsum0, ENNReal.zero_div]
                · exact hExitBeta0 .tau
              rw [hc0, mul_zero, zero_mul]
      · have hprefBot : prefQ.histLast = .bot := not_ne_iff.mp hprefNeBot
        have hp0 : Q.pathProb τ (prefQ.histSnoc α q') = 0 := by
          rw [EnabledFiniteMDP.pathProb_snoc]
          cases α with
          | act a => rw [hprefBot, M.mecQuotient_trans_bot, mul_zero]
          | tau => rw [hprefBot, M.mecQuotient_trans_bot, mul_zero]
        rw [hp0, ENNReal.ofReal_zero]
        symm
        exact entryProb_snoc_eq_zero_of_last_eq_bot M hdisj σ prefQ α q' hhead hprefBot
  have hterm : ∀ t : S, M.IsMDPTerminal t →
      M.eventProbInit σ (eventuallyEvent {t}) =
        (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t}) :=
    fun t ht ↦
      (M.eventProbInit_eventually_terminal_eq_of_entryProb_eq hdisj σ τ hbridge t ht).symm
  exact ⟨σ, hterm, staysInSomeECEvent_eq_of_terminal_eq M hdisj σ τ hterm⟩

end BackwardCorrespondence

end EnabledFiniteMDP

end ProbabilityTheory
