/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.NeutralCoordination.Dynamics
public import PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.SimpleGraph.RandomGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform Erdős–Rényi Threshold Bounds and Open Conjectures for Neutral Coordination

This module defines the uniform $m$-edge Erdős–Rényi neutral coordination observables
(indecomposability probability and expected consensus basin probability), formalizes the open
threshold and cycle-impossibility conjectures of McAlister and Fefferman (2024), and proves
unconditional dense-regime and empty-graph exact bounds alongside conditional threshold-ordering
implications under standard Lean axioms:

1. **Uniform $m$-edge Erdős–Rényi observables**:
   `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb` and
   `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin`, together with cardinality evaluation
   $\binom{\binom{n}{2}}{m}$ for graphs with $m$ edges, $[0, 1]$-bounds, exact dense
   indecomposability ($m \ge \binom{n}{2} - 1$ for $n \ge 3$), and exact empty-graph formulas
   ($m = 0$).
2. **Canonical open conjectures (`Prop` definitions)**:
   `PaperLib.SimpleGraph.IsIndecomposabilityThresholdFn`,
   `PaperLib.SimpleGraph.IndecomposabilityThresholdConjecture`,
   `PaperLib.SimpleGraph.IsConsensusBasinThresholdFn`,
   `PaperLib.SimpleGraph.ConsensusBasinThresholdConjecture`, and
   `PaperLib.SimpleGraph.StrictCycleImpossibilityConjecture` (together with its disproof
   `PaperLib.SimpleGraph.not_strictCycleImpossibilityConjecture` on infinite locally finite graphs).
3. **Conditional threshold-ordering implications**:
   `PaperLib.SimpleGraph.tendsto_consensusBasin_one_of_isBigO`,
   `PaperLib.SimpleGraph.tendsto_indecomp_zero_of_isBigO`, and
   `PaperLib.SimpleGraph.exists_intermediate_regime_of_isLittleO` showing that whenever
   $B(n) = o(A(n))$ and $A(n) = o(\binom{n}{2})$, intermediate edge sequences
   $B(n) \ll N(n) \ll A(n)$ exhibit asymptotically almost sure decomposability together with
   almost sure consensus convergence.

## Main definitions

- `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb`: uniform $m$-edge Erdős–Rényi
  indecomposability probability $P_{\mathrm{id}}(n, m)$.
- `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin`: expected consensus basin probability
  over uniform $m$-edge simple graphs on `Fin n`.
- `PaperLib.SimpleGraph.IsIndecomposabilityThresholdFn`,
  `PaperLib.SimpleGraph.IndecomposabilityThresholdConjecture`: sharp threshold predicate and open
  conjecture for graph indecomposability.
- `PaperLib.SimpleGraph.IsConsensusBasinThresholdFn`,
  `PaperLib.SimpleGraph.ConsensusBasinThresholdConjecture`: sharp threshold predicate and open
  conjecture for consensus basin convergence.
- `PaperLib.SimpleGraph.StrictCycleImpossibilityConjecture`: unrestricted locally finite strict
  best-response cycle impossibility statement.

## Main results

- `PaperLib.SimpleGraph.natCard_hasEdgeSet_eq_choose`
- `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb_def`,
  `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb_nonneg`,
  `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb_le_one`,
  `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb_eq_one_of_choose_two_sub_one_le`,
  `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb_zero`
- `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin_def`,
  `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin_nonneg`,
  `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin_le_one`,
  `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin_zero`
- `PaperLib.SimpleGraph.indecomposabilityThresholdConjecture_def`,
  `PaperLib.SimpleGraph.indecomposabilityThresholdConjecture_iff`
- `PaperLib.SimpleGraph.consensusBasinThresholdConjecture_def`,
  `PaperLib.SimpleGraph.consensusBasinThresholdConjecture_iff`
- `PaperLib.SimpleGraph.strictCycleImpossibilityConjecture_def`,
  `PaperLib.SimpleGraph.strictCycleImpossibilityConjecture_iff`,
  `PaperLib.SimpleGraph.not_strictCycleImpossibilityConjecture`
- `PaperLib.SimpleGraph.tendsto_consensusBasin_one_of_isBigO`,
  `PaperLib.SimpleGraph.tendsto_indecomp_zero_of_isBigO`,
  `PaperLib.SimpleGraph.tendsto_indecomp_and_consensusBasin_of_isLittleO`,
  `PaperLib.SimpleGraph.exists_intermediate_regime_of_isLittleO`

## References

- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press, Cambridge, 2001,
  doi:10.1017/cbo9780511814068.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley, New York, 2000,
  doi:10.1002/9781118032718.
- E. Goles and J. Olivos, *Periodic behaviour of generalized threshold functions*, Discrete
  Mathematics 30 (1980), no. 2, 187–189, doi:10.1016/0012-365x(80)90121-1.
- H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), no. 1, 57–84,
  doi:10.2307/2951778.
- McAlister and Fefferman, *Dynamic Games and Applications* (2024) (open threshold and
  cycle-impossibility conjectures for neutral coordination games on Erdős–Rényi random graphs).

## Tags

coordination game, random graph, sharp threshold, consensus basin, simple graph
-/

public section

open SimpleGraph Asymptotics Filter Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Uniform Erdős–Rényi Neutral Coordination Observables -/

section UniformErdosRenyi

/-- The number of labeled simple graphs on `Fin n` with exactly `m` edges equals
`Nat.choose (n.choose 2) m`. -/
theorem natCard_hasEdgeSet_eq_choose (n m : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m} = (n.choose 2).choose m := by
  classical
  let EdgeIdx := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  have hcardIdx : Fintype.card EdgeIdx = n.choose 2 := by
    have htop := (card_edgeFinset_top_eq_card_choose_two (V := Fin n))
    have htop_eq : (⊤ : SimpleGraph (Fin n)).edgeFinset =
        Finset.univ.filter (fun e : Sym2 (Fin n) ↦ ¬ e.IsDiag) := by
      ext e
      rcases e with ⟨u, v⟩
      simp
    rw [htop_eq, Fintype.card_fin] at htop
    simpa [EdgeIdx, Fintype.card_subtype] using htop
  have hcard_edge : ∀ G : SimpleGraph (Fin n),
      Nat.card G.edgeSet = #(Finset.univ.filter (fun e : EdgeIdx ↦ e.1 ∈ G.edgeSet)) := by
    intro G
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ ⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩)
      ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact e.2
    · intro e₁ _ e₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e.1, he⟩, Finset.mem_univ _, rfl⟩
  have hsymm_iff : ∀ (H : SimpleGraph (Fin n)) (e : EdgeIdx),
      (edgeBoolEquiv (Fin n)).symm H e = true ↔ e.1 ∈ H.edgeSet :=
    fun H e ↦ edgeBoolEquiv_symm_apply_eq_true (Fin n) H e
  let φ : {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m} ≃
      {s : Finset EdgeIdx // s.card = m} :=
    { toFun := fun G ↦
        ⟨Finset.univ.filter (fun e : EdgeIdx ↦ e.1 ∈ G.1.edgeSet),
          by rw [← hcard_edge G.1, G.2]⟩
      invFun := fun s ↦
        ⟨edgeBoolEquiv (Fin n) (fun e : EdgeIdx ↦ decide (e ∈ s.1)), by
          rw [hcard_edge]
          have hset :
              Finset.univ.filter
                (fun e : EdgeIdx ↦
                  e.1 ∈ (edgeBoolEquiv (Fin n) (fun e' : EdgeIdx ↦ decide (e' ∈ s.1))).edgeSet) =
                s.1 := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsymm_iff,
              (edgeBoolEquiv (Fin n)).symm_apply_apply, decide_eq_true_eq]
          rw [hset, s.2]⟩
      left_inv := fun G ↦ by
        apply Subtype.ext
        dsimp only
        have hfn :
            (fun e : EdgeIdx ↦ decide
              (e ∈ Finset.univ.filter (fun e' : EdgeIdx ↦ e'.1 ∈ G.1.edgeSet))) =
              (edgeBoolEquiv (Fin n)).symm G.1 := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsymm_iff,
            Bool.decide_eq_true]
        rw [hfn, (edgeBoolEquiv (Fin n)).apply_symm_apply]
      right_inv := fun s ↦ by
        apply Subtype.ext
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsymm_iff,
          (edgeBoolEquiv (Fin n)).symm_apply_apply, decide_eq_true_eq] }
  have hpow : Finset.univ.filter (fun s : Finset EdgeIdx ↦ #s = m) =
      Finset.powersetCard m Finset.univ := by
    ext s
    simp
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_subtype, hpow,
    Finset.card_powersetCard, Finset.card_univ, hcardIdx]

/-- The uniform $m$-edge Erdős–Rényi indecomposability probability
`P_id(n, m) = |{G ∈ G_{n, m} : G is indecomposable}| / |G_{n, m}|`. -/
noncomputable def erdosRenyiUniformIndecompProb (n m : ℕ) : ℝ :=
  (labeledGraphCount
      (fun G ↦ Nat.card G.edgeSet = m ∧
        @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n : ℝ) /
    (labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb`. -/
lemma erdosRenyiUniformIndecompProb_def (n m : ℕ) :
    erdosRenyiUniformIndecompProb n m =
      (labeledGraphCount
          (fun G ↦ Nat.card G.edgeSet = m ∧
            @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n : ℝ) /
        (labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n : ℝ) := by
  unfold erdosRenyiUniformIndecompProb; rfl

/-- `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb` is nonnegative. -/
theorem erdosRenyiUniformIndecompProb_nonneg (n m : ℕ) :
    0 ≤ erdosRenyiUniformIndecompProb n m := by
  rw [erdosRenyiUniformIndecompProb_def]
  positivity

/-- `PaperLib.SimpleGraph.erdosRenyiUniformIndecompProb` is at most `1`. -/
theorem erdosRenyiUniformIndecompProb_le_one (n m : ℕ) :
    erdosRenyiUniformIndecompProb n m ≤ 1 := by
  rw [erdosRenyiUniformIndecompProb_def]
  have hle :
      labeledGraphCount
          (fun G ↦ Nat.card G.edgeSet = m ∧
            @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n ≤
        labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n :=
    labeledGraphCount_mono fun _ h ↦ h.1
  rcases Nat.eq_zero_or_pos (labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n) with
    h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr hle

/-- Every $m$-edge graph on $n \ge 3$ vertices with $m \ge \binom{n}{2} - 1$ is indecomposable,
so $P_{\mathrm{id}}(n, m) = 1$. -/
theorem erdosRenyiUniformIndecompProb_eq_one_of_choose_two_sub_one_le {n m : ℕ}
    (hn : 3 ≤ n) (hm_lo : n.choose 2 - 1 ≤ m) (hm_hi : m ≤ n.choose 2) :
    erdosRenyiUniformIndecompProb n m = 1 := by
  classical
  rw [erdosRenyiUniformIndecompProb_def]
  have hcongr :
      labeledGraphCount
          (fun G ↦ Nat.card G.edgeSet = m ∧
            @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n =
        labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n := by
    refine labeledGraphCount_congr fun G ↦ ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, ?_⟩⟩
    have hedge : (Fintype.card (Fin n)).choose 2 - 1 ≤ #G.edgeFinset := by
      have hcard : #G.edgeFinset = Nat.card G.edgeSet := by
        rw [Nat.card_eq_fintype_card, _root_.SimpleGraph.edgeFinset, Set.toFinset_card]
      rw [Fintype.card_fin]
      omega
    have hind :=
      isIndecomposable_of_choose_two_sub_one_le_card_edgeFinset (G := G) (by simpa using hn) hedge
    convert hind
  have hden :
      labeledGraphCount (fun G ↦ Nat.card G.edgeSet = m) n = (n.choose 2).choose m := by
    rw [labeledGraphCount_def, natCard_hasEdgeSet_eq_choose]
  have hpos : 0 < (n.choose 2).choose m := Nat.choose_pos hm_hi
  rw [hcongr, hden, div_self (Nat.cast_ne_zero.mpr hpos.ne')]

private lemma simpleGraph_eq_bot_of_natCard_edgeSet_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    (h0 : Nat.card G.edgeSet = 0) : G = ⊥ := by
  classical
  have hemp : G.edgeSet = ∅ := by
    rw [← Set.toFinset_eq_empty]
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h0
    exact Finset.card_eq_zero.mp h0
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hmem : s(u, v) ∈ G.edgeSet := hadj
  rw [hemp] at hmem
  exact Set.notMem_empty _ hmem

/-- For $n \ge 2$, the empty $0$-edge graph on `Fin n` is disconnected and decomposable, so
$P_{\mathrm{id}}(n, 0) = 0$. -/
theorem erdosRenyiUniformIndecompProb_zero {n : ℕ} (hn : 2 ≤ n) :
    erdosRenyiUniformIndecompProb n 0 = 0 := by
  rw [erdosRenyiUniformIndecompProb_def]
  have hnum :
      labeledGraphCount
          (fun G ↦ Nat.card G.edgeSet = 0 ∧
            @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n = 0 := by
    have hcongr :
        labeledGraphCount
            (fun G ↦ Nat.card G.edgeSet = 0 ∧
              @IsIndecomposable _ _ _ G (Classical.decRel G.Adj)) n =
          labeledGraphCount (fun _ ↦ False) n := by
      refine labeledGraphCount_congr fun G ↦ ⟨?_, False.elim⟩
      rintro ⟨h0, hind⟩
      have hbot : G = ⊥ := simpleGraph_eq_bot_of_natCard_edgeSet_eq_zero h0
      subst hbot
      have hnotconn : ¬ (⊥ : SimpleGraph (Fin n)).Connected := by
        intro hconn
        obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
        cases w with
        | @cons _ y _ hadj _ => simp at hadj
      have hnontriv : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      exact not_isIndecomposable_of_not_connected hnotconn (by convert hind)
    rw [hcongr, labeledGraphCount_false]
  rw [hnum]
  simp

/-- Expected consensus basin probability `E[φ(Q^0_{Γ_{n, m}}, C)]` over uniform $m$-edge simple
graphs on `Fin n`. -/
noncomputable def erdosRenyiUniformConsensusBasin (n m : ℕ) (C : Type*)
    [Fintype C] [DecidableEq C] : ℝ :=
  (∑ G : {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m},
      @consensusBasinProb (Fin n) G.1 _ _ (Classical.decRel G.1.Adj) C _ _) /
    (Nat.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m} : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin`. -/
lemma erdosRenyiUniformConsensusBasin_def (n m : ℕ) (C : Type*) [Fintype C] [DecidableEq C] :
    erdosRenyiUniformConsensusBasin n m C =
      (∑ G : {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m},
          @consensusBasinProb (Fin n) G.1 _ _ (Classical.decRel G.1.Adj) C _ _) /
        (Nat.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m} : ℝ) := by
  unfold erdosRenyiUniformConsensusBasin; rfl

/-- `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin` is nonnegative. -/
theorem erdosRenyiUniformConsensusBasin_nonneg (n m : ℕ) (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] :
    0 ≤ erdosRenyiUniformConsensusBasin n m C := by
  rw [erdosRenyiUniformConsensusBasin_def]
  refine div_nonneg (Finset.sum_nonneg fun G _ ↦ ?_) (Nat.cast_nonneg _)
  exact @consensusBasinProb_nonneg (Fin n) G.1 _ _ (Classical.decRel G.1.Adj) C _ _ _

/-- `PaperLib.SimpleGraph.erdosRenyiUniformConsensusBasin` is at most `1`. -/
theorem erdosRenyiUniformConsensusBasin_le_one (n m : ℕ) (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] :
    erdosRenyiUniformConsensusBasin n m C ≤ 1 := by
  rw [erdosRenyiUniformConsensusBasin_def]
  rcases Nat.eq_zero_or_pos (Nat.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m}) with
    h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_one (Nat.cast_pos.mpr hpos), Nat.card_eq_fintype_card]
    calc ∑ G : {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m},
            @consensusBasinProb (Fin n) G.1 _ _ (Classical.decRel G.1.Adj) C _ _
        ≤ ∑ _G : {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m}, (1 : ℝ) :=
          Finset.sum_le_sum fun G _ ↦
            @consensusBasinProb_le_one (Fin n) G.1 _ _
              (Classical.decRel G.1.Adj) C _ _ _
      _ = (Fintype.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m} : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma bot_consensusBasinProb_eq (n : ℕ) (hn : 1 ≤ n) (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] [DecidableRel (⊥ : SimpleGraph (Fin n)).Adj] :
    consensusBasinProb (⊥ : SimpleGraph (Fin n)) C = ((Fintype.card C : ℝ) ^ (n - 1))⁻¹ := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : consensusBasinProb (⊥ : SimpleGraph (Fin n)) C ≤
      ((Fintype.card C : ℝ) ^ (n - 1))⁻¹ := by
    have hiso : ∀ v ∈ (Finset.univ : Finset (Fin n)), (⊥ : SimpleGraph (Fin n)).degree v = 0 := by
      intro v _
      simp
    have hbound :=
      consensusBasinProb_le_of_isolated_set (G := (⊥ : SimpleGraph (Fin n))) C
        Finset.univ_nonempty hiso
    simpa using hbound
  have hge : ((Fintype.card C : ℝ) ^ (n - 1))⁻¹ ≤
      consensusBasinProb (⊥ : SimpleGraph (Fin n)) C := by
    have h0 : ∀ (t : ℕ) (c : C),
        coordStepProbIter (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c) (fun _ ↦ c) = 1 := by
      intro t c
      rw [coordStepProbIter_eq_ite_of_isConsensusProfile (G := (⊥ : SimpleGraph (Fin n)))
        (isConsensusProfile_const c) t (fun _ ↦ c)]
      simp
    have hpsi : ∀ (c : C) (t : ℕ),
        1 ≤ probConsensusAt (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c) := by
      intro c t
      rw [probConsensusAt_def]
      calc (1 : ℝ)
          = if IsConsensusProfile (fun _ : Fin n ↦ c) then
              coordStepProbIter (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c) (fun _ ↦ c) else 0 := by
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd (isConsensusProfile_const c) hn, h0 t c]
        _ ≤ ∑ u' : Fin n → C,
              if IsConsensusProfile u' then
                coordStepProbIter (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c) u' else 0 :=
            Finset.single_le_sum
              (f := fun u' : Fin n → C ↦
                if IsConsensusProfile u' then
                  coordStepProbIter (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c) u' else 0)
              (fun u' _ ↦ by
                split_ifs
                · exact coordStepProbIter_nonneg (⊥ : SimpleGraph (Fin n)) t _ u'
                · exact le_rfl)
              (Finset.mem_univ (fun _ : Fin n ↦ c))
    have hlim : ∀ c : C, 1 ≤ limConsensusProb (⊥ : SimpleGraph (Fin n)) (fun _ ↦ c) := by
      intro c
      have hle_sup := le_ciSup
        (f := fun t ↦ probConsensusAt (⊥ : SimpleGraph (Fin n)) t (fun _ ↦ c))
        ⟨1, by rintro _ ⟨t, rfl⟩; exact probConsensusAt_le_one (⊥ : SimpleGraph (Fin n)) t _⟩ 0
      rw [limConsensusProb_def]
      linarith [hpsi c 0]
    rw [consensusBasinProb_def, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    let S_cons : Finset (Fin n → C) :=
      Finset.univ.image (fun c : C ↦ (fun _ : Fin n ↦ c))
    have hinj : Function.Injective (fun c : C ↦ (fun _ : Fin n ↦ c)) :=
      fun _ _ h ↦ congrFun h ⟨0, hn⟩
    have hsum_ge :
        (Fintype.card C : ℝ) ≤
          ∑ u₀ : Fin n → C, limConsensusProb (⊥ : SimpleGraph (Fin n)) u₀ := by
      calc (Fintype.card C : ℝ)
          = ∑ _u₀ ∈ S_cons, (1 : ℝ) := by
            simp [S_cons, Finset.card_image_of_injective _ hinj]
        _ ≤ ∑ u₀ ∈ S_cons, limConsensusProb (⊥ : SimpleGraph (Fin n)) u₀ := by
            refine Finset.sum_le_sum fun u₀ hu₀ ↦ ?_
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu₀
            exact hlim c
        _ ≤ ∑ u₀ : Fin n → C, limConsensusProb (⊥ : SimpleGraph (Fin n)) u₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun u₀ _ _ ↦ limConsensusProb_nonneg (⊥ : SimpleGraph (Fin n)) u₀
    have hcard_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_eq : (Fintype.card C : ℝ) ^ n =
        (Fintype.card C : ℝ) * (Fintype.card C : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [le_div_iff₀ (pow_pos hcard_pos _), hpow_eq, ← mul_assoc, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ hcard_pos.ne'), one_mul]
    exact hsum_ge
  exact le_antisymm hle hge

/-- On the $0$-edge empty graph ($m = 0$, $n \ge 1$), every vertex is isolated, so the expected
consensus basin equals `(|C| ^ (n - 1))⁻¹`. -/
theorem erdosRenyiUniformConsensusBasin_zero {n : ℕ} (hn : 1 ≤ n) (C : Type*)
    [Fintype C] [DecidableEq C] [Nonempty C] :
    erdosRenyiUniformConsensusBasin n 0 C = ((Fintype.card C : ℝ) ^ (n - 1))⁻¹ := by
  rw [erdosRenyiUniformConsensusBasin_def]
  have huniq : Unique {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = 0} :=
    { default := ⟨⊥, by simp⟩
      uniq := by
        rintro ⟨G, h0⟩
        exact Subtype.ext (simpleGraph_eq_bot_of_natCard_edgeSet_eq_zero h0) }
  have hcard1 : Nat.card {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = 0} = 1 :=
    Nat.card_unique
  rw [Fintype.sum_unique, hcard1, Nat.cast_one, div_one,
    simpleGraph_eq_bot_of_natCard_edgeSet_eq_zero huniq.default.2]
  convert bot_consensusBasinProb_eq n hn C

end UniformErdosRenyi

/-! ### 2. Open Conjectures of McAlister and Fefferman (2024) -/

section OpenConjectures

universe u v

/-- Threshold function witness for indecomposability in uniform $m$-edge Erdős–Rényi random
graphs $\Gamma_{n, N(n)}$ (McAlister and Fefferman, Dynamic Games and Applications, 2024). -/
@[expose] def IsIndecomposabilityThresholdFn (A : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < A n) ∧ Monotone A ∧ Tendsto A atTop atTop ∧
    ∀ N : ℕ → ℕ, (∀ᶠ n in atTop, N n ≤ n.choose 2) →
      (Tendsto (fun n ↦ (N n : ℝ) / A n) atTop (nhds 0) →
        Tendsto (fun n ↦ erdosRenyiUniformIndecompProb n (N n)) atTop (nhds 0)) ∧
      (Tendsto (fun n ↦ (N n : ℝ) / A n) atTop atTop →
        Tendsto (fun n ↦ erdosRenyiUniformIndecompProb n (N n)) atTop (nhds 1))

/-- **McAlister–Fefferman Indecomposability Threshold Conjecture** (McAlister and Fefferman,
Dynamic Games and Applications, 2024): there exists a monotone divergent threshold function
$A(n)$ around which $P_{\mathrm{id}}(n, N(n))$ of $\Gamma_{n, N(n)}$ exhibits a sharp
$0$--$1$ transition. -/
@[expose] def IndecomposabilityThresholdConjecture : Prop :=
  ∃ A : ℕ → ℝ, IsIndecomposabilityThresholdFn A

/-- Definitional expansion of `PaperLib.SimpleGraph.IndecomposabilityThresholdConjecture`. -/
lemma indecomposabilityThresholdConjecture_def :
    IndecomposabilityThresholdConjecture = ∃ A : ℕ → ℝ, IsIndecomposabilityThresholdFn A :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IndecomposabilityThresholdConjecture`. -/
@[grind =]
theorem indecomposabilityThresholdConjecture_iff :
    IndecomposabilityThresholdConjecture ↔ ∃ A : ℕ → ℝ, IsIndecomposabilityThresholdFn A :=
  Iff.rfl

/-- Threshold function witness for consensus-basin convergence in uniform $m$-edge Erdős–Rényi
random graphs $\Gamma_{n, N(n)}$ (McAlister and Fefferman, Dynamic Games and Applications,
2024). -/
@[expose] def IsConsensusBasinThresholdFn (C : Type u) [Fintype C] [DecidableEq C] (B : ℕ → ℝ) :
    Prop :=
  (∀ n : ℕ, 0 < B n) ∧ Monotone B ∧ Tendsto B atTop atTop ∧
    ∀ N : ℕ → ℕ, (∀ᶠ n in atTop, N n ≤ n.choose 2) →
      (Tendsto (fun n ↦ (N n : ℝ) / B n) atTop (nhds 0) →
        Tendsto (fun n ↦ erdosRenyiUniformConsensusBasin n (N n) C) atTop (nhds 0)) ∧
      (Tendsto (fun n ↦ (N n : ℝ) / B n) atTop atTop →
        Tendsto (fun n ↦ erdosRenyiUniformConsensusBasin n (N n) C) atTop (nhds 1))

/-- **McAlister–Fefferman Consensus-Basin Threshold Conjecture** (McAlister and Fefferman,
Dynamic Games and Applications, 2024): for every finite strategy set $C$ with $|C| \ge 2$,
there exists a monotone divergent threshold function $B(n)$ around which
$\mathbb{E}[\phi(Q^0_{\Gamma_{n, N(n)}}, C)]$ exhibits a sharp $0$--$1$ transition. -/
@[expose] def ConsensusBasinThresholdConjecture : Prop :=
  ∀ (C : Type u) [Fintype C] [DecidableEq C], 2 ≤ Fintype.card C →
    ∃ B : ℕ → ℝ, IsConsensusBasinThresholdFn C B

/-- Definitional expansion of `PaperLib.SimpleGraph.ConsensusBasinThresholdConjecture`. -/
lemma consensusBasinThresholdConjecture_def :
    ConsensusBasinThresholdConjecture.{u} =
      ∀ (C : Type u) [Fintype C] [DecidableEq C], 2 ≤ Fintype.card C →
        ∃ B : ℕ → ℝ, IsConsensusBasinThresholdFn C B :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.ConsensusBasinThresholdConjecture`. -/
@[grind =]
theorem consensusBasinThresholdConjecture_iff :
    ConsensusBasinThresholdConjecture.{u} ↔
      ∀ (C : Type u) [Fintype C] [DecidableEq C], 2 ≤ Fintype.card C →
        ∃ B : ℕ → ℝ, IsConsensusBasinThresholdFn C B :=
  Iff.rfl

/-- Unrestricted statement of **McAlister–Fefferman Strict Cycle Impossibility** (McAlister and
Fefferman, Dynamic Games and Applications, 2024): no locally finite simple graph $G$ admits a
strict unique-best-response cycle of length $n > 2$. (Holds for all finite graphs by
`PaperLib.SimpleGraph.not_isStrictBestResponseCycle_of_fintype`, but fails on infinite locally
finite graphs by `PaperLib.SimpleGraph.isStrictBestResponseCycle_infShiftGraph`.) -/
@[expose] def StrictCycleImpossibilityConjecture : Prop :=
  ∀ (V : Type u) (C : Type v) [DecidableEq C] (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]
    (n : ℕ) (u : Fin n → V → C), ¬ IsStrictBestResponseCycle G n u

/-- Definitional expansion of `PaperLib.SimpleGraph.StrictCycleImpossibilityConjecture`. -/
lemma strictCycleImpossibilityConjecture_def :
    StrictCycleImpossibilityConjecture.{u, v} =
      ∀ (V : Type u) (C : Type v) [DecidableEq C] (G : SimpleGraph V)
        [∀ x, Fintype (G.neighborSet x)] (n : ℕ) (u : Fin n → V → C),
        ¬ IsStrictBestResponseCycle G n u :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.StrictCycleImpossibilityConjecture`. -/
@[grind =]
theorem strictCycleImpossibilityConjecture_iff :
    StrictCycleImpossibilityConjecture.{u, v} ↔
      ∀ (V : Type u) (C : Type v) [DecidableEq C] (G : SimpleGraph V)
        [∀ x, Fintype (G.neighborSet x)] (n : ℕ) (u : Fin n → V → C),
        ¬ IsStrictBestResponseCycle G n u :=
  Iff.rfl

/-- The unrestricted statement of Conjecture 3 over arbitrary locally finite simple graphs is
false in every universe level `(u, v)`, as witnessed by lifting `PaperLib.SimpleGraph.infShiftCycle`
on `PaperLib.SimpleGraph.infShiftGraph`. -/
theorem not_strictCycleImpossibilityConjecture :
    ¬ StrictCycleImpossibilityConjecture.{u, v} := by
  intro h
  let G' : SimpleGraph (ULift.{u} (ℤ × ℕ)) := infShiftGraph.comap ULift.down
  let _ : ∀ x : ULift.{u} (ℤ × ℕ), Fintype (G'.neighborSet x) := fun x ↦
    Fintype.ofEquiv (infShiftGraph.neighborSet x.down)
      { toFun := fun y ↦ ⟨ULift.up y.1, y.2⟩
        invFun := fun y ↦ ⟨y.1.down, y.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  let e : G' ≃g infShiftGraph :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let u' : Fin 3 → ULift.{u} (ℤ × ℕ) → ULift.{v} (Fin 3) :=
    fun t x ↦ ULift.up (infShiftCycle t x.down)
  have hinj : Function.Injective u' := by
    intro t₁ t₂ ht
    apply isStrictBestResponseCycle_infShiftGraph.2.1
    funext x
    exact congrArg ULift.down (congrFun ht (ULift.up x))
  refine h (ULift.{u} (ℤ × ℕ)) (ULift.{v} (Fin 3)) G' 3 u' ⟨by decide, hinj, fun t x ↦ ?_⟩
  ext d
  have hpay : ∀ c : ULift.{v} (Fin 3),
      coordPayoff G' (u' t) x c =
        coordPayoff infShiftGraph (infShiftCycle t) x.down c.down := by
    intro c
    change coordPayoff G' (ULift.up ∘ (infShiftCycle t ∘ e.symm.symm)) x (ULift.up c.down) = _
    rw [coordPayoff_comp_injective (fun _ _ h ↦ ULift.up.inj h)]
    exact Iso.coordPayoff_apply e.symm (infShiftCycle t) x.down c.down
  simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff]
  have hbr_inf := isStrictBestResponseCycle_infShiftGraph.2.2 t x.down
  constructor
  · intro hbr
    have hbr' : d.down ∈ bestResponseSet infShiftGraph (infShiftCycle t) x.down := by
      rw [mem_bestResponseSet_iff]
      intro c'
      have hc := hbr (ULift.up c')
      rwa [hpay d, hpay (ULift.up c')] at hc
    rw [hbr_inf, Set.mem_singleton_iff] at hbr'
    exact ULift.down_injective hbr'
  · rintro rfl c'
    rw [hpay, hpay]
    have hmem : infShiftCycle ⟨(t.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ x.down ∈
        bestResponseSet infShiftGraph (infShiftCycle t) x.down := by
      rw [hbr_inf]
      exact Set.mem_singleton _
    exact (mem_bestResponseSet_iff _ _ _ _).mp hmem c'.down

end OpenConjectures

/-! ### 3. Conditional Threshold-Ordering Implications -/

section ThresholdOrdering

/-- Under Conjectures 1 and 2, if `B =O[atTop] A`, then any edge sequence `N(n)` above the
indecomposability threshold (`N(n) / A(n) → ∞`) also converges to consensus almost surely
(`E[φ(Q^0_{Γ_{n, N(n)}}, C)] → 1`). -/
theorem tendsto_consensusBasin_one_of_isBigO {C : Type*} [Fintype C] [DecidableEq C]
    {A B : ℕ → ℝ} (hA : IsIndecomposabilityThresholdFn A)
    (hB : IsConsensusBasinThresholdFn C B) (hBA : B =O[atTop] A)
    {N : ℕ → ℕ} (hN_le : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    (hN_top : Tendsto (fun n ↦ (N n : ℝ) / A n) atTop atTop) :
    Tendsto (fun n ↦ erdosRenyiUniformConsensusBasin n (N n) C) atTop (nhds 1) := by
  refine (hB.2.2.2 N hN_le).2 ?_
  rw [isBigO_iff] at hBA
  obtain ⟨c, hc⟩ := hBA
  have hc_pos : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  rw [tendsto_atTop] at hN_top ⊢
  intro M
  filter_upwards [hc, hN_top (M * max c 1)] with n hle hNA
  have hAn : 0 < A n := hA.1 n
  have hBn : 0 < B n := hB.1 n
  rw [Real.norm_of_nonneg hBn.le, Real.norm_of_nonneg hAn.le] at hle
  have hB_le : B n ≤ max c 1 * A n := by
    nlinarith [le_max_left c 1]
  rw [le_div_iff₀ hBn]
  rw [le_div_iff₀ hAn] at hNA
  nlinarith

/-- Under Conjectures 1 and 2, if `B =O[atTop] A`, then any edge sequence `N(n)` below the
consensus-basin threshold (`N(n) / B(n) → 0`) also has vanishing indecomposability probability
(`P_id(n, N(n)) → 0`). -/
theorem tendsto_indecomp_zero_of_isBigO {C : Type*} [Fintype C] [DecidableEq C]
    {A B : ℕ → ℝ} (hA : IsIndecomposabilityThresholdFn A)
    (hB : IsConsensusBasinThresholdFn C B) (hBA : B =O[atTop] A)
    {N : ℕ → ℕ} (hN_le : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    (hN_zero : Tendsto (fun n ↦ (N n : ℝ) / B n) atTop (nhds 0)) :
    Tendsto (fun n ↦ erdosRenyiUniformIndecompProb n (N n)) atTop (nhds 0) := by
  refine (hA.2.2.2 N hN_le).1 ?_
  rw [isBigO_iff] at hBA
  obtain ⟨c, hc⟩ := hBA
  have hmul : Tendsto (fun n ↦ max c 1 * ((N n : ℝ) / B n)) atTop (nhds 0) := by
    simpa using hN_zero.const_mul (max c 1)
  refine squeeze_zero_norm' ?_ hmul
  filter_upwards [hc] with n hle
  have hAn : 0 < A n := hA.1 n
  have hBn : 0 < B n := hB.1 n
  rw [Real.norm_of_nonneg hBn.le, Real.norm_of_nonneg hAn.le] at hle
  rw [Real.norm_of_nonneg (by positivity)]
  have hB_le : B n ≤ max c 1 * A n := by nlinarith [le_max_left c 1]
  rw [div_le_iff₀ hAn]
  calc (N n : ℝ)
      = ((N n : ℝ) / B n) * B n := (div_mul_cancel₀ _ hBn.ne').symm
    _ ≤ ((N n : ℝ) / B n) * (max c 1 * A n) := mul_le_mul_of_nonneg_left hB_le (by positivity)
    _ = (max c 1 * ((N n : ℝ) / B n)) * A n := by ring

/-- Under Conjectures 1 and 2, whenever `B =o[atTop] A` and `A(n) = o(n.choose 2)`, the explicit
intermediate edge-count sequence `N(n) := min (n.choose 2) ⌊Real.sqrt (A n * B n)⌋₊` satisfies
`N(n) ≤ n.choose 2` everywhere, `P_id(n, N(n)) → 0`, and `E[φ(Q^0_{Γ_{n, N(n)}}, C)] → 1`. -/
theorem tendsto_indecomp_and_consensusBasin_of_isLittleO {C : Type*} [Fintype C] [DecidableEq C]
    {A B : ℕ → ℝ} (hA : IsIndecomposabilityThresholdFn A)
    (hB : IsConsensusBasinThresholdFn C B) (hBA : B =o[atTop] A)
    (hA_sub : A =o[atTop] fun n ↦ (n.choose 2 : ℝ)) :
    let N : ℕ → ℕ := fun n ↦ min (n.choose 2) ⌊Real.sqrt (A n * B n)⌋₊
    (∀ᶠ n in atTop, N n ≤ n.choose 2) ∧
      Tendsto (fun n ↦ erdosRenyiUniformIndecompProb n (N n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ erdosRenyiUniformConsensusBasin n (N n) C) atTop (nhds 1) := by
  intro N
  have hN_le : ∀ᶠ n in atTop, N n ≤ n.choose 2 :=
    Eventually.of_forall fun _ ↦ min_le_left _ _
  have hsqrt_le : ∀ᶠ n in atTop, Real.sqrt (A n * B n) ≤ (n.choose 2 : ℝ) := by
    have hBA_bound := hBA.bound zero_lt_one
    have hA_bound := hA_sub.bound zero_lt_one
    filter_upwards [hBA_bound, hA_bound] with n h1 h2
    have hAn : 0 < A n := hA.1 n
    have hBn : 0 < B n := hB.1 n
    rw [Real.norm_of_nonneg hBn.le, Real.norm_of_nonneg hAn.le, one_mul] at h1
    rw [Real.norm_of_nonneg hAn.le, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at h2
    calc Real.sqrt (A n * B n)
        ≤ Real.sqrt ((n.choose 2 : ℝ) * (n.choose 2 : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul h2 (h1.trans h2) hBn.le (Nat.cast_nonneg _))
      _ = (n.choose 2 : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
  have hN_eq : ∀ᶠ n in atTop, (N n : ℝ) = (⌊Real.sqrt (A n * B n)⌋₊ : ℝ) := by
    filter_upwards [hsqrt_le] with n hle
    have hfl : ⌊Real.sqrt (A n * B n)⌋₊ ≤ n.choose 2 := Nat.floor_le_of_le hle
    simp [N, min_eq_right hfl]
  have hratio_zero : Tendsto (fun n ↦ B n / A n) atTop (nhds 0) := by
    rw [isLittleO_iff_tendsto'] at hBA
    · exact hBA
    · filter_upwards with n hn
      exact absurd hn (hA.1 n).ne'
  have hN_div_A : Tendsto (fun n ↦ (N n : ℝ) / A n) atTop (nhds 0) := by
    have hsqrt_div : Tendsto (fun n ↦ Real.sqrt (B n / A n)) atTop (nhds 0) := by
      have hcomp : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ (fun n ↦ B n / A n))
          atTop (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hratio_zero
      rwa [Real.sqrt_zero] at hcomp
    refine squeeze_zero_norm' ?_ hsqrt_div
    filter_upwards [hN_eq] with n hn
    have hAn : 0 < A n := hA.1 n
    have hBn : 0 < B n := hB.1 n
    rw [Real.norm_of_nonneg (by positivity), hn]
    have hfl_le : (⌊Real.sqrt (A n * B n)⌋₊ : ℝ) ≤ Real.sqrt (A n * B n) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsqrt_eq : Real.sqrt (A n * B n) / A n = Real.sqrt (B n / A n) := by
      rw [Real.sqrt_mul hAn.le, Real.sqrt_div' _ hAn.le]
      field_simp
      rw [Real.sq_sqrt hAn.le]
    calc (⌊Real.sqrt (A n * B n)⌋₊ : ℝ) / A n
        ≤ Real.sqrt (A n * B n) / A n := div_le_div_of_nonneg_right hfl_le hAn.le
      _ = Real.sqrt (B n / A n) := hsqrt_eq
  have hN_div_B : Tendsto (fun n ↦ (N n : ℝ) / B n) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    have hMpos : 0 < max M 1 + 1 := by linarith [le_max_right M 1]
    have hinv_sq : 0 < (max M 1 + 1)⁻¹ ^ 2 := by positivity
    rw [tendsto_nhds] at hratio_zero
    have hev := hratio_zero (Set.Iio ((max M 1 + 1)⁻¹ ^ 2)) isOpen_Iio hinv_sq
    have hB_ge_one : ∀ᶠ n in atTop, 1 ≤ B n := (tendsto_atTop.mp hB.2.2.1) 1
    filter_upwards [hev, hN_eq, hB_ge_one] with n hlt hn hBn1
    have hAn : 0 < A n := hA.1 n
    have hBn : 0 < B n := hB.1 n
    have hBA_lt : B n / A n < (max M 1 + 1)⁻¹ ^ 2 := hlt
    have hAB_gt : (max M 1 + 1) ^ 2 * B n ≤ A n := by
      rw [div_lt_iff₀ hAn, inv_pow] at hBA_lt
      have hpos_sq : 0 < (max M 1 + 1) ^ 2 := by positivity
      have hmul_lt := mul_lt_mul_of_pos_left hBA_lt hpos_sq
      rw [mul_inv_cancel_left₀ hpos_sq.ne'] at hmul_lt
      exact hmul_lt.le
    have hsqrt_ge : (max M 1 + 1) * B n ≤ Real.sqrt (A n * B n) := by
      calc (max M 1 + 1) * B n
          = Real.sqrt (((max M 1 + 1) * B n) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hMpos.le hBn.le)).symm
        _ ≤ Real.sqrt (A n * B n) := Real.sqrt_le_sqrt (by nlinarith)
    have hfl_gt : Real.sqrt (A n * B n) - 1 < (⌊Real.sqrt (A n * B n)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    rw [hn, le_div_iff₀ hBn]
    have hM_le : M ≤ max M 1 := le_max_left M 1
    nlinarith
  exact ⟨hN_le, (hA.2.2.2 N hN_le).1 hN_div_A, (hB.2.2.2 N hN_le).2 hN_div_B⟩

/-- Under Conjectures 1 and 2, whenever `B =o[atTop] A` and `A(n) = o(n.choose 2)`, there exists an
intermediate edge-count sequence `N(n) ≤ n.choose 2` such that `Γ_{n, N(n)}` is asymptotically
almost surely decomposable (`P_id(n, N(n)) → 0`) while simultaneously converging to consensus
almost surely (`E[φ(Q^0_{Γ_{n, N(n)}}, C)] → 1`). -/
theorem exists_intermediate_regime_of_isLittleO {C : Type*} [Fintype C] [DecidableEq C]
    {A B : ℕ → ℝ} (hA : IsIndecomposabilityThresholdFn A)
    (hB : IsConsensusBasinThresholdFn C B) (hBA : B =o[atTop] A)
    (hA_sub : A =o[atTop] fun n ↦ (n.choose 2 : ℝ)) :
    ∃ N : ℕ → ℕ, (∀ᶠ n in atTop, N n ≤ n.choose 2) ∧
      Tendsto (fun n ↦ erdosRenyiUniformIndecompProb n (N n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ erdosRenyiUniformConsensusBasin n (N n) C) atTop (nhds 1) :=
  ⟨_, tendsto_indecomp_and_consensusBasin_of_isLittleO hA hB hBA hA_sub⟩

end ThresholdOrdering

end PaperLib.SimpleGraph
