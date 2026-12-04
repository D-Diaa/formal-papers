module

public import PaperLib.Probability.StatisticalMechanics.HardCoreGlauber
public import PaperLib.Probability.StatisticalMechanics.WeightedGraphEncoding

/-!
# Randomized Real-RAM Multivariate Hard-Core Glauber Sampler

This module constructs a structured randomized Real-RAM program simulating single-site heat-bath
Glauber dynamics for the multivariate hard-core model on finite simple graphs and proves its exact
output distribution under `unifStreamMeasure`:

- **Structured randomized Real-RAM Glauber sampler**: We define
  `PaperLib.Probability.StatisticalMechanics.encodeGlauberPrefixInput`,
  `PaperLib.Probability.StatisticalMechanics.encodeGlauberInput`,
  `PaperLib.Probability.StatisticalMechanics.glauberSamplerProg`, and
  `PaperLib.Probability.StatisticalMechanics.decodeIndepSet`, establish exact
  random-stream consumption, step and frame bounds, prove its exact $T$-step Glauber law under
  `unifStreamMeasure`, and deduce `PaperLib.Computability.Complexity.RealRAM.IsDistApprox` from
  `Matrix.mixingTime`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators NNReal ENNReal Matrix
open Finset ProbabilityTheory MeasureTheory SimpleGraph
  PaperLib.Computability.Complexity.RealRAM

namespace PaperLib.Probability.StatisticalMechanics

/-! ### 1. Structured Randomized Real-RAM Glauber Sampler and Exact Law -/

section RealRAMSampler

/-- Input memory encoding for running `glauberSamplerProg` for `T` steps on the `k`-vertex prefix
of `(G, w)` with adjacency-matrix stride `n` (`imem 0 = n`, `imem 1 = T`, `imem 2 = k`). -/
def encodeGlauberPrefixInput (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) : RandMem :=
  { encodeWeightedGraph n G w ε with
    imem := fun r ↦
      if r = 0 then (n : ℤ) else if r = 1 then (T : ℤ) else if r = 2 then (k : ℤ) else 0 }

/-- Unfolding identity for `encodeGlauberPrefixInput`. -/
theorem encodeGlauberPrefixInput_def (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    encodeGlauberPrefixInput n k G w ε T =
      { encodeWeightedGraph n G w ε with
        imem := fun r ↦
          if r = 0 then (n : ℤ) else if r = 1 then (T : ℤ) else if r = 2 then (k : ℤ) else 0 } :=
  by rfl

/-- Integer register `0` of `encodeGlauberPrefixInput` stores the row stride `n`. -/
@[simp] theorem encodeGlauberPrefixInput_imem_zero (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).imem 0 = (n : ℤ) := by rfl

/-- Integer register `1` of `encodeGlauberPrefixInput` stores the step count `T`. -/
@[simp] theorem encodeGlauberPrefixInput_imem_one (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).imem 1 = (T : ℤ) := by rfl

/-- Integer register `2` of `encodeGlauberPrefixInput` stores the active prefix size `k`. -/
@[simp] theorem encodeGlauberPrefixInput_imem_two (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).imem 2 = (k : ℤ) := by rfl

/-- Real register `0` of `encodeGlauberPrefixInput` stores the accuracy parameter `ε`. -/
@[simp] theorem encodeGlauberPrefixInput_rmem_zero (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).rmem 0 = ε := by simp [encodeGlauberPrefixInput_def]

/-- Initial random-stream index of `encodeGlauberPrefixInput` is `0`. -/
@[simp] theorem encodeGlauberPrefixInput_randIdx (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).randIdx = 0 := by simp [encodeGlauberPrefixInput_def]

/-- Initial step counter of `encodeGlauberPrefixInput` is `0`. -/
@[simp] theorem encodeGlauberPrefixInput_steps (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).steps = 0 := by simp [encodeGlauberPrefixInput_def]

/-- Integer arrays of `encodeGlauberPrefixInput` agree with `encodeWeightedGraph`. -/
@[simp] theorem encodeGlauberPrefixInput_iarr (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).iarr = (encodeWeightedGraph n G w ε).iarr := by rfl

/-- Real arrays of `encodeGlauberPrefixInput` agree with `encodeWeightedGraph`. -/
@[simp] theorem encodeGlauberPrefixInput_rarr (n k : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    (encodeGlauberPrefixInput n k G w ε T).rarr = (encodeWeightedGraph n G w ε).rarr := by rfl

/-- Input memory encoding for running `glauberSamplerProg` for `T` steps on the full graph `(G, w)`
(`imem 0 = n`, `imem 1 = T`, `imem 2 = n`). -/
def encodeGlauberInput (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) : RandMem := encodeGlauberPrefixInput n n G w ε T

/-- Unfolding identity for `encodeGlauberInput`. -/
theorem encodeGlauberInput_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ) :
    encodeGlauberInput n G w ε T = encodeGlauberPrefixInput n n G w ε T := by rfl

private def glauberInitStmt : RandStmt := .forLoop 3 (.var 2) (.setArrI 1 (.var 3) (.const 0))

private def glauberScanBody : RandStmt :=
  .ite (.and (.iEq (.arr 0 (.add (.mul (.var 4) (.var 0)) (.var 5))) (.const 1))
    (.iEq (.arr 1 (.var 5)) (.const 1))) (.setI 6 (.const 1)) .skip

private def glauberPickVertexStmt : RandStmt :=
  .seq (.sampleUnif 1 (.qConst 0) (.qConst 1))
    (.seq (.setIFloor 4 (.mul (.ofInt (.var 2)) (.var 1)))
      (.ite (.and (.not (.iLt (.var 4) (.const 0))) (.iLt (.var 4) (.var 2)))
        .skip (.setI 4 (.const 0))))

private def glauberScanStmt : RandStmt :=
  .seq (.setI 6 (.const 0)) (.forLoop 5 (.var 2) glauberScanBody)

private def glauberUpdateStmt : RandStmt :=
  .seq (.sampleUnif 2 (.qConst 0) (.qConst 1))
    (.ite (.and (.iEq (.var 6) (.const 0))
      (.rLt (.var 2) (.div (.arr 0 (.var 4)) (.add (.qConst 1) (.arr 0 (.var 4))))))
      (.setArrI 1 (.var 4) (.const 1)) (.setArrI 1 (.var 4) (.const 0)))

private def glauberStepBody : RandStmt :=
  .seq glauberPickVertexStmt (.seq glauberScanStmt glauberUpdateStmt)

/-- Structured randomized Real-RAM program simulating `T = imem 1` steps of single-site heat-bath
Glauber dynamics on the active prefix `0 .. (imem 2) - 1` of the graph encoded in `iarr 0` (with
row stride `imem 0`) and vertex weights `rarr 0`, starting from the empty independent set in
`iarr 1`. Uses scratch integer registers `3, 4, 5, 6` and scratch real registers `1, 2`. -/
def glauberSamplerProg : RandStmt := .seq glauberInitStmt (.forLoop 3 (.var 1) glauberStepBody)

/-- Unfolding identity for `glauberSamplerProg`. -/
theorem glauberSamplerProg_def :
    glauberSamplerProg =
      .seq (.forLoop 3 (.var 2) (.setArrI 1 (.var 3) (.const 0)))
        (.forLoop 3 (.var 1)
          (.seq (.seq (.sampleUnif 1 (.qConst 0) (.qConst 1))
              (.seq (.setIFloor 4 (.mul (.ofInt (.var 2)) (.var 1)))
                (.ite (.and (.not (.iLt (.var 4) (.const 0))) (.iLt (.var 4) (.var 2)))
                  .skip (.setI 4 (.const 0)))))
            (.seq (.seq (.setI 6 (.const 0)) (.forLoop 5 (.var 2)
                (.ite (.and (.iEq (.arr 0 (.add (.mul (.var 4) (.var 0)) (.var 5))) (.const 1))
                  (.iEq (.arr 1 (.var 5)) (.const 1))) (.setI 6 (.const 1)) .skip)))
              (.seq (.sampleUnif 2 (.qConst 0) (.qConst 1))
                (.ite (.and (.iEq (.var 6) (.const 0))
                  (.rLt (.var 2) (.div (.arr 0 (.var 4)) (.add (.qConst 1) (.arr 0 (.var 4))))))
                  (.setArrI 1 (.var 4) (.const 1)) (.setArrI 1 (.var 4) (.const 0))))))) := by rfl

/-- Decode the indicator vector `iarr 1 0 .. n - 1` of a Real-RAM memory state as an independent
set of `G` (falling back to `IndepSet.empty G` if the indicator set is not independent). -/
def decodeIndepSet (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : RandMem) :
    G.IndepSet :=
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m.iarr 1 (i : ℤ) = 1
  if h : G.IsIndepSet (s : Set (Fin n)) then ⟨s, h⟩ else IndepSet.empty G

/-- Unfolding identity for `decodeIndepSet`. -/
theorem decodeIndepSet_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : RandMem) :
    decodeIndepSet n G m =
      let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m.iarr 1 (i : ℤ) = 1
      if h : G.IsIndepSet (s : Set (Fin n)) then ⟨s, h⟩ else IndepSet.empty G := by rfl

/-- If `iarr 1` stores the indicator of an independent set `I`, then `decodeIndepSet` recovers
`I`. -/
theorem decodeIndepSet_of_indep {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : RandMem} {I : G.IndepSet}
    (hI : ∀ i : Fin n, m.iarr 1 (i : ℤ) = if i ∈ I.val then 1 else 0) :
    decodeIndepSet n G m = I := by
  have hs : (Finset.univ.filter fun i : Fin n ↦ m.iarr 1 (i : ℤ) = 1) = I.val := by
    ext i; simp [hI i]
  rw [decodeIndepSet_def]; dsimp only; rw [hs, dite_eq_left I.property]

/-- Measurability of `decodeIndepSet` composed with any measurable Real-RAM memory family. -/
theorem measurable_decodeIndepSet {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {f : Ω → RandMem} (hf : MeasurableMem f) :
    Measurable (fun ω ↦ decodeIndepSet n G (f ω)) := by
  have henc : Measurable (fun ω (i : Fin n) ↦ (f ω).iarr 1 (i : ℤ)) :=
    measurable_pi_iff.mpr fun i ↦ (measurableMem_iff.mp hf).2.2.1 1 (i : ℤ)
  exact (measurable_of_countable fun a : Fin n → ℤ ↦
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i = 1
    if h : G.IsIndepSet (s : Set (Fin n)) then ⟨s, h⟩ else IndepSet.empty G).comp henc

/-! #### Deterministic operational invariants of `glauberSamplerProg` -/

private noncomputable def pickVertex {k : ℕ} (hk : 1 ≤ k) (u₁ : ℝ) : Fin k :=
  ⟨if 0 ≤ ⌊(k : ℝ) * u₁⌋ ∧ ⌊(k : ℝ) * u₁⌋ < (k : ℤ) then ⌊(k : ℝ) * u₁⌋.toNat else 0,
    by split_ifs with h <;> omega⟩

private noncomputable def glauberDetStep {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (I : G.IndepSet) (u₁ u₂ : ℝ) : G.IndepSet :=
  let v := pickVertex hk u₁
  if u₂ < (w v : ℝ) / (1 + (w v : ℝ)) then I.occupy v else I.erase v

private noncomputable def glauberDetRun {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) : ℕ → G.IndepSet → ℕ → (ℕ → ℝ) → G.IndepSet
  | 0, I, _, _ => I
  | t + 1, I, r, ω =>
    glauberDetRun hk G w t (glauberDetStep hk G w I (ω r) (ω (r + 1))) (r + 2) ω

private lemma execForLoop_init (m : RandMem) (ω : ℕ → ℝ) (k : ℕ) :
    let m' := execForLoop (fun m₁ ↦ execStmt (.setArrI 1 (.var 3) (.const 0)) m₁ ω) 3 k 0 m
    (∀ j < k, m'.iarr 1 (j : ℤ) = 0) ∧ (∀ a ≠ 1, m'.iarr a = m.iarr a) ∧
    (∀ r ≠ 3, m'.imem r = m.imem r) ∧ m'.rmem = m.rmem ∧ m'.rarr = m.rarr ∧
    m'.randIdx = m.randIdx ∧ m'.steps = m.steps + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hzero, hiarr, himem, hrmem, hrarr, hrand, hsteps⟩
    rw [execForLoop_succ_right]
    set m0 := execForLoop (fun m₁ ↦ execStmt (.setArrI 1 (.var 3) (.const 0)) m₁ ω) 3 k 0 m
    dsimp only; rw [execStmt_setArrI]; simp only [evalInt_var, evalInt_const, Function.update_self]
    refine ⟨fun j hj ↦ ?_, fun a ha ↦ by simp [Function.update, ha, hiarr a ha],
      fun r hr ↦ by simp [Function.update, hr, himem r hr], hrmem, hrarr, hrand, by omega⟩
    by_cases hjk : j = k
    · subst hjk; simp [Function.update]
    · simp [Function.update, show (j : ℤ) ≠ (k : ℤ) by omega, hzero j (by omega)]

private lemma execForLoop_scan (m : RandMem) (ω : ℕ → ℝ) (k : ℕ) :
    let m' := execForLoop (fun m₁ ↦ execStmt glauberScanBody m₁ ω) 5 k 0 m
    (m'.imem 6 = if m.imem 6 = 1 ∨ ∃ j : Fin k,
        m.iarr 0 (m.imem 4 * m.imem 0 + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1
      then 1 else m.imem 6) ∧
    (∀ r, r ≠ 5 → r ≠ 6 → m'.imem r = m.imem r) ∧ m'.rmem = m.rmem ∧ m'.iarr = m.iarr ∧
    m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx ∧ m'.steps ≤ m.steps + 3 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hflag, himem, hrmem, hiarr, hrarr, hrand, hsteps⟩
    rw [execForLoop_succ_right]
    set m0 := execForLoop (fun m₁ ↦ execStmt glauberScanBody m₁ ω) 5 k 0 m
    dsimp only; rw [glauberScanBody, execStmt_ite]
    simp only [evalBool_and, evalBool_iEq, evalInt_arr, evalInt_add, evalInt_mul, evalInt_var,
      evalInt_const, Function.update_self]
    rw [show Function.update m0.imem 5 (k : ℤ) 0 = m.imem 0 by
        simp [Function.update, himem 0 (by decide) (by decide)],
      show Function.update m0.imem 5 (k : ℤ) 4 = m.imem 4 by
        simp [Function.update, himem 4 (by decide) (by decide)], hiarr]
    by_cases hcond : (decide (m.iarr 0 (m.imem 4 * m.imem 0 + (k : ℤ)) = 1) &&
        decide (m.iarr 1 (k : ℤ) = 1)) = true
    · simp only [hcond, ↓reduceIte, execStmt_setI]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      have hex : ∃ j : Fin (k + 1),
          m.iarr 0 (m.imem 4 * m.imem 0 + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1 :=
        ⟨⟨k, Nat.lt_succ_self k⟩, hcond⟩
      exact ⟨by simp [Function.update, hex],
        fun r hr5 hr6 ↦ by simp [Function.update, hr5, hr6, himem r hr5 hr6],
        hrmem, trivial, hrarr, hrand, by omega⟩
    · rw [Bool.eq_false_iff.mpr hcond]; simp only [Bool.false_eq_true, ↓reduceIte, execStmt_skip]
      have hnot : ¬ (m.iarr 0 (m.imem 4 * m.imem 0 + (k : ℤ)) = 1 ∧ m.iarr 1 (k : ℤ) = 1) :=
        fun h ↦ hcond (by simp [h])
      refine ⟨?_, fun r hr5 hr6 ↦ by simp [Function.update, hr5, himem r hr5 hr6],
        hrmem, trivial, hrarr, hrand, by omega⟩
      simp only [Function.update_of_ne (by decide : (6 : ℕ) ≠ 5), hflag]
      have hiff : (m.imem 6 = 1 ∨ ∃ j : Fin k,
          m.iarr 0 (m.imem 4 * m.imem 0 + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1) ↔
          (m.imem 6 = 1 ∨ ∃ j : Fin (k + 1),
          m.iarr 0 (m.imem 4 * m.imem 0 + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1) :=
        ⟨fun h ↦ h.imp id fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩, fun h ↦ h.elim Or.inl fun ⟨j, hj⟩ ↦
          if hjk : j.val = k then absurd (by simpa [hjk] using hj) hnot
          else Or.inr ⟨⟨j.val, by omega⟩, hj⟩⟩
      simp only [hiff]

private lemma execStmt_pickVertex (m : RandMem) (ω : ℕ → ℝ) :
    let m' := execStmt glauberPickVertexStmt m ω
    m'.imem 4 = (if 0 ≤ ⌊(m.imem 2 : ℝ) * ω m.randIdx⌋ ∧
        ⌊(m.imem 2 : ℝ) * ω m.randIdx⌋ < m.imem 2
      then ⌊(m.imem 2 : ℝ) * ω m.randIdx⌋ else 0) ∧
    (∀ r ≠ 4, m'.imem r = m.imem r) ∧ (∀ r ≠ 1, m'.rmem r = m.rmem r) ∧
    m'.iarr = m.iarr ∧ m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx + 1 ∧
    m'.steps ≤ m.steps + 4 := by
  dsimp only [glauberPickVertexStmt]
  simp only [execStmt_seq, execStmt_sampleUnif, execStmt_setIFloor, execStmt_ite, execStmt_skip,
    execStmt_setI, evalReal_qConst, evalReal_mul, evalReal_ofInt, evalReal_var, evalInt_var,
    evalInt_const, evalBool_and, evalBool_not, evalBool_iLt, Rat.cast_zero, Rat.cast_one,
    sub_zero, zero_add, one_mul, Function.update_self, Function.update_of_ne (by decide : 2 ≠ 4)]
  set v : ℤ := ⌊(m.imem 2 : ℝ) * ω m.randIdx⌋
  by_cases hcond : (!decide (v < 0) && decide (v < m.imem 2)) = true
  · simp only [hcond, ↓reduceIte]
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      not_lt] at hcond
    exact ⟨by simp [Function.update, hcond], fun r hr ↦ by simp [Function.update, hr],
      fun r hr ↦ by simp [Function.update, hr], trivial, trivial, trivial, by omega⟩
  · rw [Bool.eq_false_iff.mpr hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (0 ≤ v ∧ v < m.imem 2) := fun h ↦ hcond (by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
      exact h)
    exact ⟨by simp [Function.update, hnot], fun r hr ↦ by simp [Function.update, hr],
      fun r hr ↦ by simp [Function.update, hr], trivial, trivial, trivial, by omega⟩

private lemma execStmt_scanStmt (m : RandMem) (ω : ℕ → ℝ) :
    let m' := execStmt glauberScanStmt m ω
    m'.imem 6 = (if ∃ j : Fin (m.imem 2).toNat,
        m.iarr 0 (m.imem 4 * m.imem 0 + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1 then 1 else 0) ∧
    (∀ r, r ≠ 5 → r ≠ 6 → m'.imem r = m.imem r) ∧ m'.rmem = m.rmem ∧ m'.iarr = m.iarr ∧
    m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx ∧ m'.steps ≤ m.steps + 2 + 3 * (m.imem 2).toNat := by
  dsimp only [glauberScanStmt]; rw [execStmt_seq, execStmt_setI, execStmt_forLoop]
  simp only [evalInt_const, evalInt_var, Function.update_of_ne (by decide : (2 : ℕ) ≠ 6)]
  rcases execForLoop_scan { { m with imem := Function.update m.imem 6 0, steps := m.steps + 1 }
    with steps := m.steps + 1 + 1 } ω (m.imem 2).toNat
    with ⟨hflag, himem, hrmem, hiarr, hrarr, hrand, hsteps⟩
  exact ⟨by simpa [Function.update] using hflag,
    fun r hr5 hr6 ↦ by rw [himem r hr5 hr6]; simp [Function.update, hr6],
    hrmem, hiarr, hrarr, hrand, by dsimp only at hsteps ⊢; omega⟩

private lemma execStmt_updateStmt (m : RandMem) (ω : ℕ → ℝ) :
    let m' := execStmt glauberUpdateStmt m ω
    (∀ j : ℤ, m'.iarr 1 j = if j = m.imem 4 then
      if m.imem 6 = 0 ∧ ω m.randIdx < m.rarr 0 (m.imem 4) / (1 + m.rarr 0 (m.imem 4))
      then 1 else 0 else m.iarr 1 j) ∧
    m'.imem = m.imem ∧ (∀ r ≠ 2, m'.rmem r = m.rmem r) ∧ (∀ a ≠ 1, m'.iarr a = m.iarr a) ∧
    m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx + 1 ∧ m'.steps = m.steps + 3 := by
  dsimp only [glauberUpdateStmt]; rw [execStmt_seq, execStmt_sampleUnif, execStmt_ite]
  simp only [evalReal_qConst, evalBool_and, evalBool_iEq, evalBool_rLt, evalInt_var, evalInt_const,
    evalReal_var, evalReal_div, evalReal_arr, evalReal_add, Rat.cast_zero, Rat.cast_one,
    sub_zero, zero_add, one_mul, Function.update_self]
  by_cases hcond : (decide (m.imem 6 = 0) &&
      @decide (ω m.randIdx < m.rarr 0 (m.imem 4) / (1 + m.rarr 0 (m.imem 4)))
        (Classical.propDecidable _)) = true
  · simp only [hcond, ↓reduceIte, execStmt_setArrI, evalInt_var, evalInt_const]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
    exact ⟨fun j ↦ by by_cases hj : j = m.imem 4 <;> simp [Function.update, hj, hcond],
      trivial, fun r hr ↦ by simp [Function.update, hr], fun a ha ↦ by simp [Function.update, ha],
      trivial, trivial, trivial⟩
  · rw [Bool.eq_false_iff.mpr hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, execStmt_setArrI, evalInt_var, evalInt_const]
    have hnot : ¬ (m.imem 6 = 0 ∧
        ω m.randIdx < m.rarr 0 (m.imem 4) / (1 + m.rarr 0 (m.imem 4))) :=
      fun h ↦ hcond (by simp [h])
    exact ⟨fun j ↦ by by_cases hj : j = m.imem 4 <;> simp [Function.update, hj, hnot],
      trivial, fun r hr ↦ by simp [Function.update, hr], fun a ha ↦ by simp [Function.update, ha],
      trivial, trivial, trivial⟩

private lemma execStmt_glauberStepBody_basic (m : RandMem) (ω : ℕ → ℝ) :
    let m' := execStmt glauberStepBody m ω
    (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → m'.imem r = m.imem r) ∧
    (∀ r, r ≠ 1 → r ≠ 2 → m'.rmem r = m.rmem r) ∧ (∀ a ≠ 1, m'.iarr a = m.iarr a) ∧
    m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx + 2 ∧
    m'.steps ≤ m.steps + 9 + 3 * (m.imem 2).toNat := by
  rw [glauberStepBody, execStmt_seq, execStmt_seq]
  set m1 := execStmt glauberPickVertexStmt m ω; set m2 := execStmt glauberScanStmt m1 ω
  have h1 := execStmt_pickVertex m ω; have h2 := execStmt_scanStmt m1 ω
  have h3 := execStmt_updateStmt m2 ω
  refine ⟨fun r h4 h5 h6 ↦ by rw [h3.2.1, h2.2.1 r h5 h6, h1.2.1 r h4],
    fun r hr1 hr2 ↦ by rw [h3.2.2.1 r hr2, h2.2.2.1, h1.2.2.1 r hr1],
    fun a ha ↦ by rw [h3.2.2.2.1 a ha, h2.2.2.2.1, h1.2.2.2.1],
    by rw [h3.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.2.2.1],
    by rw [h3.2.2.2.2.2.1, h2.2.2.2.2.2.1, h1.2.2.2.2.2.1], ?_⟩
  have hs1 : m1.steps ≤ m.steps + 4 := h1.2.2.2.2.2.2
  have hs2 : m2.steps ≤ m1.steps + 2 + 3 * (m1.imem 2).toNat := h2.2.2.2.2.2.2
  have hs3 : (execStmt glauberUpdateStmt m2 ω).steps = m2.steps + 3 := h3.2.2.2.2.2.2
  rw [h1.2.1 2 (by decide)] at hs2; omega

private lemma execForLoop_glauber_basic (m : RandMem) (ω : ℕ → ℝ) (T : ℕ) :
    let m' := execForLoop (fun m₁ ↦ execStmt glauberStepBody m₁ ω) 3 T 0 m
    (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → m'.imem r = m.imem r) ∧
    (∀ r, r ≠ 1 → r ≠ 2 → m'.rmem r = m.rmem r) ∧ (∀ a ≠ 1, m'.iarr a = m.iarr a) ∧
    m'.rarr = m.rarr ∧ m'.randIdx = m.randIdx + 2 * T ∧
    m'.steps ≤ m.steps + T * (10 + 3 * (m.imem 2).toNat) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rcases ih with ⟨himem, hrmem, hiarr, hrarr, hrand, hsteps⟩
    rw [execForLoop_succ_right]
    set m0 := execForLoop (fun m₁ ↦ execStmt glauberStepBody m₁ ω) 3 T 0 m
    set m1 : RandMem :=
      { m0 with imem := Function.update m0.imem 3 (T : ℤ), steps := m0.steps + 1 }
    rcases execStmt_glauberStepBody_basic m1 ω with
      ⟨hb_imem, hb_rmem, hb_iarr, hb_rarr, hb_rand, hb_steps⟩
    have hm1_2 : m1.imem 2 = m.imem 2 := by
      simp [m1, Function.update, himem 2 (by decide) (by decide) (by decide) (by decide)]
    have hm1_r : m1.randIdx = m0.randIdx := rfl
    have hm1_s : m1.steps = m0.steps + 1 := rfl
    rw [hm1_2] at hb_steps
    refine ⟨fun r h3 h4 h5 h6 ↦ (hb_imem r h4 h5 h6).trans
        (by simp [m1, Function.update, h3, himem r h3 h4 h5 h6]),
      fun r hr1 hr2 ↦ (hb_rmem r hr1 hr2).trans (hrmem r hr1 hr2),
      fun a ha ↦ (hb_iarr a ha).trans (hiarr a ha), hb_rarr.trans hrarr,
      by change (execStmt glauberStepBody m1 ω).randIdx = _; omega, ?_⟩
    change (execStmt glauberStepBody m1 ω).steps ≤ _
    have : (T + 1) * (10 + 3 * (m.imem 2).toNat) =
        T * (10 + 3 * (m.imem 2).toNat) + (10 + 3 * (m.imem 2).toNat) := by ring
    omega

private lemma execStmt_glauberSamplerProg_basic (m : RandMem) (ω : ℕ → ℝ) :
    let m' := execStmt glauberSamplerProg m ω
    m'.randIdx = m.randIdx + 2 * (m.imem 1).toNat ∧
    m'.steps ≤ m.steps + 10 * ((m.imem 1).toNat + 1) * ((m.imem 2).toNat + 1) ∧
    (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → m'.imem r = m.imem r) ∧
    (∀ r, r ≠ 1 → r ≠ 2 → m'.rmem r = m.rmem r) ∧ (∀ a ≠ 1, m'.iarr a = m.iarr a) ∧
    m'.rarr = m.rarr := by
  dsimp only; rw [glauberSamplerProg, execStmt_seq, glauberInitStmt, execStmt_forLoop,
    execStmt_forLoop, evalInt_var, evalInt_var]
  set mInit := execForLoop (fun m₁ ↦ execStmt (.setArrI 1 (.var 3) (.const 0)) m₁ ω) 3
    (m.imem 2).toNat 0 { m with steps := m.steps + 1 }
  have hinit := execForLoop_init { m with steps := m.steps + 1 } ω (m.imem 2).toNat
  change (∀ j < (m.imem 2).toNat, mInit.iarr 1 (j : ℤ) = 0) ∧
    (∀ a ≠ 1, mInit.iarr a = m.iarr a) ∧ (∀ r ≠ 3, mInit.imem r = m.imem r) ∧
    mInit.rmem = m.rmem ∧ mInit.rarr = m.rarr ∧ mInit.randIdx = m.randIdx ∧
    mInit.steps = m.steps + 1 + 2 * (m.imem 2).toNat at hinit
  rw [hinit.2.2.1 1 (by decide)]
  have hloop :=
    execForLoop_glauber_basic { mInit with steps := mInit.steps + 1 } ω (m.imem 1).toNat
  refine ⟨by rw [hloop.2.2.2.2.1, hinit.2.2.2.2.2.1], ?_,
    fun r h3 h4 h5 h6 ↦ (hloop.1 r h3 h4 h5 h6).trans (hinit.2.2.1 r h3),
    fun r hr1 hr2 ↦ (hloop.2.1 r hr1 hr2).trans (congrFun hinit.2.2.2.1 r),
    fun a ha ↦ (hloop.2.2.1 a ha).trans (hinit.2.1 a ha), hloop.2.2.2.1.trans hinit.2.2.2.2.1⟩
  have hs := hloop.2.2.2.2.2; dsimp only at hs; rw [hinit.2.2.1 2 (by decide)] at hs
  set T := (m.imem 1).toNat; set k := (m.imem 2).toNat
  have : 2 + 2 * k + T * (10 + 3 * k) ≤ 10 * (T + 1) * (k + 1) := by nlinarith
  omega

/-- Exact deterministic random-stream consumption of `glauberSamplerProg`: it always consumes
exactly `2 * (m.imem 1).toNat` uniform draws. -/
theorem glauberSamplerProg_randIdx_eq (m : RandMem) (ω : ℕ → ℝ) :
    (execStmt glauberSamplerProg m ω).randIdx = m.randIdx + 2 * (m.imem 1).toNat :=
  (execStmt_glauberSamplerProg_basic m ω).1

/-- Explicit step-count upper bound for `glauberSamplerProg`. -/
theorem glauberSamplerProg_steps_le (m : RandMem) (ω : ℕ → ℝ) :
    (execStmt glauberSamplerProg m ω).steps ≤
      m.steps + 10 * ((m.imem 1).toNat + 1) * ((m.imem 2).toNat + 1) :=
  (execStmt_glauberSamplerProg_basic m ω).2.1

/-- Frame invariance of `glauberSamplerProg`: it preserves all integer registers outside
`{3, 4, 5, 6}`, all real registers outside `{1, 2}`, all integer arrays other than `1`, and all
real arrays. -/
theorem glauberSamplerProg_preserves (m : RandMem) (ω : ℕ → ℝ) :
    (∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 →
      (execStmt glauberSamplerProg m ω).imem r = m.imem r) ∧
    (∀ r, r ≠ 1 → r ≠ 2 → (execStmt glauberSamplerProg m ω).rmem r = m.rmem r) ∧
    (∀ a ≠ 1, (execStmt glauberSamplerProg m ω).iarr a = m.iarr a) ∧
    (execStmt glauberSamplerProg m ω).rarr = m.rarr :=
  (execStmt_glauberSamplerProg_basic m ω).2.2

private lemma execStmt_glauberStepBody_state {k : ℕ} (hk1 : 1 ≤ k) (stride : ℕ)
    (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj] (w' : Fin k → ℝ≥0)
    (m : RandMem) (ω : ℕ → ℝ) (I : G'.IndepSet) (h0 : m.imem 0 = (stride : ℤ))
    (h2 : m.imem 2 = (k : ℤ))
    (hadj : ∀ u v : Fin k, m.iarr 0 ((u : ℤ) * (stride : ℤ) + (v : ℤ)) =
      if G'.Adj u v then 1 else 0)
    (hw : ∀ u : Fin k, m.rarr 0 (u : ℤ) = (w' u : ℝ))
    (hI : ∀ j : Fin k, m.iarr 1 (j : ℤ) = if j ∈ I.val then 1 else 0) :
    ∀ j : Fin k, (execStmt glauberStepBody m ω).iarr 1 (j : ℤ) =
      if j ∈ (glauberDetStep hk1 G' w' I (ω m.randIdx) (ω (m.randIdx + 1))).val
      then 1 else 0 := by
  rw [glauberStepBody, execStmt_seq, execStmt_seq]
  set m1 := execStmt glauberPickVertexStmt m ω; set m2 := execStmt glauberScanStmt m1 ω
  have h1 := execStmt_pickVertex m ω; have h2s := execStmt_scanStmt m1 ω
  have h3 := execStmt_updateStmt m2 ω; set v : Fin k := pickVertex hk1 (ω m.randIdx)
  have hm1_4 : m1.imem 4 = (v : ℤ) := by
    have h4 := h1.1; rw [h2, Int.cast_natCast] at h4; dsimp only [v, pickVertex]; rw [h4]
    split_ifs with h
    · exact (Int.toNat_of_nonneg h.1).symm
    · rfl
  have hm1_0 : m1.imem 0 = (stride : ℤ) := (h1.2.1 0 (by decide)).trans h0
  have hm1_2 : m1.imem 2 = (k : ℤ) := (h1.2.1 2 (by decide)).trans h2
  have hm2_flag : m2.imem 6 = 0 ↔ G'.IsIndepSet (↑(insert v I.val) : Set (Fin k)) := by
    have hf := h2s.1; rw [hm1_0, hm1_4, h1.2.2.2.1] at hf
    have htoNat : (m1.imem 2).toNat = k := by rw [hm1_2]; exact Int.toNat_natCast k
    have hex_iff : (∃ j : Fin (m1.imem 2).toNat,
        m.iarr 0 ((v : ℤ) * (stride : ℤ) + (j : ℤ)) = 1 ∧ m.iarr 1 (j : ℤ) = 1) ↔
        ∃ j ∈ I.val, G'.Adj v j := by
      refine ⟨fun ⟨j, ha, hb⟩ ↦ ?_, fun ⟨j, hjI, ha⟩ ↦ ⟨⟨j.val, htoNat.symm ▸ j.isLt⟩,
        by simp [hadj v j, ha], by simp [hI j, hjI]⟩⟩
      let j' : Fin k := ⟨j.val, htoNat ▸ j.isLt⟩
      have ha' : (if G'.Adj v j' then (1 : ℤ) else 0) = 1 := by simpa [j', hadj v j'] using ha
      have hb' : (if j' ∈ I.val then (1 : ℤ) else 0) = 1 := by simpa [j', hI j'] using hb
      refine ⟨j', ?_, ?_⟩ <;> [by_contra h; by_contra h] <;> simp [h] at ha' hb'
    have hind_iff : G'.IsIndepSet (↑(insert v I.val) : Set (Fin k)) ↔
        ¬ ∃ j ∈ I.val, G'.Adj v j := by
      refine ⟨fun hind ⟨j, hjI, ha⟩ ↦ hind (by simp) (by simp [hjI]) (G'.ne_of_adj ha) ha,
        fun hnot x hx y hy hxy ha ↦ ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact hxy rfl
      · exact hnot ⟨y, hyI, ha⟩
      · exact hnot ⟨x, hxI, ha.symm⟩
      · exact I.property hxI hyI hxy ha
    rw [hf, hind_iff]; split_ifs with h <;> [simp [hex_iff.mp h]; simp [mt hex_iff.mpr h]]
  intro j
  rw [h3.1 (j : ℤ), (h2s.2.1 4 (by decide) (by decide)).trans hm1_4,
    h2s.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2s.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2s.2.2.2.1.trans h1.2.2.2.1, hw v, hI j]
  dsimp only [glauberDetStep]
  change (if (j : ℤ) = (v : ℤ) then
      if m2.imem 6 = 0 ∧ ω (m.randIdx + 1) < (w' v : ℝ) / (1 + (w' v : ℝ)) then 1 else 0
    else if j ∈ I.val then 1 else 0) =
    if j ∈ (if ω (m.randIdx + 1) < (w' v : ℝ) / (1 + (w' v : ℝ))
      then I.occupy v else I.erase v).val then 1 else 0
  by_cases hjv : j = v
  · subst hjv; simp only [↓reduceIte, hm2_flag]
    by_cases hlt : ω (m.randIdx + 1) < (w' v : ℝ) / (1 + (w' v : ℝ))
    · simp only [hlt, and_true, ↓reduceIte]
      by_cases hind : G'.IsIndepSet (↑(insert v I.val) : Set (Fin k))
      · rw [IndepSet.occupy_val_of_indep I v hind]
        simp only [hind, ↓reduceIte, Finset.mem_insert_self]
      · rw [IndepSet.occupy_of_not_indep I v hind]
        simp only [hind, ↓reduceIte, IndepSet.erase_val, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and]
    · simp [hlt]
  · simp only [show (j : ℤ) ≠ (v : ℤ) from fun h ↦ hjv (Fin.ext (Int.ofNat.inj h)), ↓reduceIte]
    by_cases hlt : ω (m.randIdx + 1) < (w' v : ℝ) / (1 + (w' v : ℝ))
    · simp only [hlt, ↓reduceIte]
      by_cases hind : G'.IsIndepSet (↑(insert v I.val) : Set (Fin k))
      · rw [IndepSet.occupy_val_of_indep I v hind]; simp [hjv]
      · rw [IndepSet.occupy_of_not_indep I v hind]; simp [hjv]
    · simp [hlt, hjv]

private lemma decodeIndepSet_glauberSamplerProg_eq_detRun {k : ℕ} (hk1 : 1 ≤ k) (stride : ℕ)
    (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj] (w' : Fin k → ℝ≥0) (m : RandMem) (T : ℕ)
    (h0 : m.imem 0 = (stride : ℤ)) (h1 : m.imem 1 = (T : ℤ)) (h2 : m.imem 2 = (k : ℤ))
    (hadj : ∀ u v : Fin k, m.iarr 0 ((u : ℤ) * (stride : ℤ) + (v : ℤ)) =
      if G'.Adj u v then 1 else 0)
    (hw : ∀ u : Fin k, m.rarr 0 (u : ℤ) = (w' u : ℝ)) (ω : ℕ → ℝ) :
    decodeIndepSet k G' (execStmt glauberSamplerProg m ω) =
      glauberDetRun hk1 G' w' T (IndepSet.empty G') m.randIdx ω := by
  have hloop : ∀ (t : ℕ) (m₀ : RandMem) (I₀ : G'.IndepSet) (cur : ℕ),
      m₀.imem 0 = (stride : ℤ) → m₀.imem 2 = (k : ℤ) →
      (∀ u v : Fin k, m₀.iarr 0 ((u : ℤ) * (stride : ℤ) + (v : ℤ)) =
        if G'.Adj u v then 1 else 0) →
      (∀ u : Fin k, m₀.rarr 0 (u : ℤ) = (w' u : ℝ)) →
      (∀ j : Fin k, m₀.iarr 1 (j : ℤ) = if j ∈ I₀.val then 1 else 0) →
      ∀ j : Fin k,
        (execForLoop (fun m₁ ↦ execStmt glauberStepBody m₁ ω) 3 t cur m₀).iarr 1 (j : ℤ) =
          if j ∈ (glauberDetRun hk1 G' w' t I₀ m₀.randIdx ω).val then 1 else 0 := by
    intro t; induction t with
    | zero => intro m₀ I₀ _ _ _ _ _ hI₀ j; rw [execForLoop_zero]; exact hI₀ j
    | succ t ih =>
      intro m₀ I₀ cur hm0 hm2 hma hmw hI₀ j; rw [execForLoop_succ]
      let m₁ : RandMem :=
        { m₀ with imem := Function.update m₀.imem 3 (cur : ℤ), steps := m₀.steps + 1 }
      have hb := execStmt_glauberStepBody_basic m₁ ω
      have hm1_0 : m₁.imem 0 = (stride : ℤ) := by simp [m₁, Function.update, hm0]
      have hm1_2 : m₁.imem 2 = (k : ℤ) := by simp [m₁, Function.update, hm2]
      have hres := ih (execStmt glauberStepBody m₁ ω)
        (glauberDetStep hk1 G' w' I₀ (ω m₀.randIdx) (ω (m₀.randIdx + 1))) (cur + 1)
        ((hb.1 0 (by decide) (by decide) (by decide)).trans hm1_0)
        ((hb.1 2 (by decide) (by decide) (by decide)).trans hm1_2)
        (fun u v ↦ by rw [hb.2.2.1 0 (by decide)]; exact hma u v)
        (fun u ↦ by rw [hb.2.2.2.1]; exact hmw u)
        (execStmt_glauberStepBody_state hk1 stride G' w' m₁ ω I₀ hm1_0 hm1_2 hma hmw hI₀) j
      rw [hb.2.2.2.2.1] at hres; exact hres
  rw [glauberSamplerProg, execStmt_seq, glauberInitStmt, execStmt_forLoop, execStmt_forLoop]
  simp only [evalInt_var, h2, Int.toNat_natCast]
  have hinit := execForLoop_init { m with steps := m.steps + 1 } ω k
  set mInit := execForLoop (fun m₁ ↦ execStmt (.setArrI 1 (.var 3) (.const 0)) m₁ ω) 3 k 0
    { m with steps := m.steps + 1 }
  rw [(hinit.2.2.1 1 (by decide)).trans h1, Int.toNat_natCast]
  refine decodeIndepSet_of_indep ?_
  simpa [hinit.2.2.2.2.2.1] using hloop T { mInit with steps := mInit.steps + 1 }
    (IndepSet.empty G') 0 ((hinit.2.2.1 0 (by decide)).trans h0)
    ((hinit.2.2.1 2 (by decide)).trans h2)
    (fun u v ↦ by dsimp only; rw [hinit.2.1 0 (by decide)]; exact hadj u v)
    (fun u ↦ by dsimp only; rw [hinit.2.2.2.2.1]; exact hw u)
    (fun j ↦ by simp [hinit.1 j.val j.isLt])

/-! #### Exact probability law of `glauberDetRun` under `unifStreamMeasure` -/

private def cons2Stream (p : (ℝ × ℝ) × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1.1
  | 1 => p.1.2
  | m + 2 => p.2 m

private lemma measurable_cons2Stream : Measurable cons2Stream :=
  measurable_pi_iff.mpr fun n ↦ match n with
    | 0 => measurable_fst.comp measurable_fst
    | 1 => measurable_snd.comp measurable_fst
    | m + 2 => (measurable_pi_apply m).comp measurable_snd

private lemma measurePreserving_cons2Stream :
    MeasurePreserving cons2Stream
      ((unifUnitMeasure.prod unifUnitMeasure).prod unifStreamMeasure) unifStreamMeasure := by
  refine ⟨measurable_cons2Stream, ?_⟩
  rw [unifStreamMeasure_def]; apply Measure.eq_infinitePi; intro s t ht
  rw [Measure.map_apply measurable_cons2Stream
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let A₀ : Set ℝ := if 0 ∈ s then t 0 else Set.univ
  let A₁ : Set ℝ := if 1 ∈ s then t 1 else Set.univ
  let s' : Finset ℕ := (s.filter (2 ≤ ·)).image (· - 2)
  have hpre : cons2Stream ⁻¹' Set.pi (↑s) t =
      (A₀ ×ˢ A₁) ×ˢ Set.pi (↑s') (fun m ↦ t (m + 2)) := by
    ext ⟨⟨u₁, u₂⟩, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A₀, A₁, s',
      Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨⟨by split_ifs with h0 <;> [exact h 0 h0; trivial],
        by split_ifs with h1 <;> [exact h 1 h1; trivial]⟩, ?_⟩
      rintro m ⟨i, ⟨his, hi2⟩, rfl⟩
      have hhi := h i his
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [Nat.add_sub_cancel]; exact hhi
    · rintro ⟨⟨h0, h1⟩, htail⟩ i his
      match i with
      | 0 => simpa [his, cons2Stream] using h0
      | 1 => simpa [his, cons2Stream] using h1
      | m + 2 => exact htail m ⟨m + 2, ⟨his, by omega⟩, by omega⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi (μ := fun _ ↦ unifUnitMeasure) (fun m _ ↦ ht (m + 2))]
  have hprod_tail : ∏ m ∈ s', unifUnitMeasure (t (m + 2)) =
      ∏ i ∈ s.filter (2 ≤ ·), unifUnitMeasure (t i) := by
    rw [Finset.prod_image (fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega)]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Nat.sub_add_cancel (Finset.mem_filter.mp hi).2]
  rw [hprod_tail]
  have hsplit : s = (s.filter (· < 2)) ∪ (s.filter (2 ≤ ·)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hi ↦ if h : i < 2 then Or.inl ⟨hi, h⟩ else Or.inr ⟨hi, by omega⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (s.filter (· < 2)) (s.filter (2 ≤ ·)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  conv_rhs => rw [hsplit, Finset.prod_union hdisj]
  congr 1
  have hfilt : s.filter (· < 2) = ({0, 1} : Finset ℕ).filter (· ∈ s) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hs, hlt⟩ ↦ ⟨by omega, hs⟩, fun ⟨h01, hs⟩ ↦ ⟨hs, by omega⟩⟩
  rw [hfilt, Finset.prod_filter, Finset.prod_pair (by decide)]
  simp only [A₀, A₁]; split_ifs <;> simp

private lemma unifStreamMeasure_split_head2 {A : Set (ℝ × ℝ)} {B : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    unifStreamMeasure {ω : ℕ → ℝ | (ω 0, ω 1) ∈ A ∧ (fun m ↦ ω (m + 2)) ∈ B} =
      (unifUnitMeasure.prod unifUnitMeasure) A * unifStreamMeasure B := by
  have hmp := measurePreserving_cons2Stream
  have hmeas : MeasurableSet {ω : ℕ → ℝ | (ω 0, ω 1) ∈ A ∧ (fun m ↦ ω (m + 2)) ∈ B} :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1) hA).inter
      ((measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 2)) hB)
  have hpre : cons2Stream ⁻¹' {ω : ℕ → ℝ | (ω 0, ω 1) ∈ A ∧ (fun m ↦ ω (m + 2)) ∈ B} =
      A ×ˢ B := by ext ⟨⟨u₁, u₂⟩, ω⟩; rfl
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_apply hmp.measurable hmeas, hpre, Measure.prod_prod]

private lemma measurable_glauberDetStep {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (I : G.IndepSet) :
    Measurable (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I p.1 p.2) := by
  intro S _
  have hpre : (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I p.1 p.2) ⁻¹' S =
      ⋃ v : Fin k,
        ({u₁ : ℝ | pickVertex hk u₁ = v} ×ˢ
          ({u₂ : ℝ | u₂ < (w v : ℝ) / (1 + (w v : ℝ)) ∧ I.occupy v ∈ S} ∪
           {u₂ : ℝ | ¬ (u₂ < (w v : ℝ) / (1 + (w v : ℝ))) ∧ I.erase v ∈ S})) := by
    ext ⟨u₁, u₂⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ⟨pickVertex hk u₁, rfl, ?_⟩, ?_⟩
    · dsimp only [glauberDetStep] at h
      by_cases hlt : u₂ < (w (pickVertex hk u₁) : ℝ) / (1 + (w (pickVertex hk u₁) : ℝ))
      · left; exact ⟨hlt, by simpa [hlt] using h⟩
      · right; exact ⟨hlt, by simpa [hlt] using h⟩
    · rintro ⟨v, hv, (⟨hlt, hS⟩ | ⟨hlt, hS⟩)⟩ <;>
      · dsimp only [glauberDetStep]; simpa [hv, hlt] using hS
  rw [hpre]
  refine MeasurableSet.iUnion fun v ↦ MeasurableSet.prod ?_ (MeasurableSet.union ?_ ?_)
  · have hfl : Measurable (Int.floor : ℝ → ℤ) := fun B _ ↦ by
      have hB : (Int.floor : ℝ → ℤ) ⁻¹' B =
          ⋃ z : ℤ, ⋃ (_ : z ∈ B), Set.Ico (z : ℝ) (z + 1 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
        exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
          fun ⟨z, hz, h1, h2⟩ ↦ (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm ▸ hz⟩
      rw [hB]
      exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
    have hpick : Measurable (pickVertex hk) :=
      (measurable_of_countable fun z : ℤ ↦
        (⟨if 0 ≤ z ∧ z < (k : ℤ) then z.toNat else 0, by split_ifs <;> omega⟩ : Fin k)).comp
        (hfl.comp (measurable_const_mul (k : ℝ)))
    exact hpick (measurableSet_singleton v)
  · by_cases hS : I.occupy v ∈ S
    · simp only [hS, and_true]; exact measurableSet_Iio
    · simp only [hS, and_false, Set.ofPred_false, MeasurableSet.empty]
  · by_cases hS : I.erase v ∈ S
    · simp only [hS, and_true, not_lt]; exact measurableSet_Ici
    · simp only [hS, and_false, Set.ofPred_false, MeasurableSet.empty]

private lemma measurable_glauberDetRun {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (t : ℕ) (I : G.IndepSet) (r : ℕ) :
    Measurable (glauberDetRun hk G w t I r) := by
  induction t generalizing I r with
  | zero => exact measurable_const
  | succ t ih =>
    have hstep : Measurable (fun ω : ℕ → ℝ ↦ glauberDetStep hk G w I (ω r) (ω (r + 1))) :=
      (measurable_glauberDetStep hk G w I).comp
        (show Measurable (fun ω : ℕ → ℝ ↦ (ω r, ω (r + 1))) from
          (measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1)))
    intro S hS
    have hpre : glauberDetRun hk G w (t + 1) I r ⁻¹' S =
        ⋃ K : G.IndepSet,
          ({ω | glauberDetStep hk G w I (ω r) (ω (r + 1)) = K} ∩
            (glauberDetRun hk G w t K (r + 2) ⁻¹' S)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        glauberDetRun]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨K, hK, h⟩ ↦ hK ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun K ↦
      (hstep (measurableSet_singleton K)).inter (ih K (r + 2) hS)

private lemma single_step_measure_glauberDetStep {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (I J : G.IndepSet) :
    (unifUnitMeasure.prod unifUnitMeasure) {p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} =
      ENNReal.ofReal (G.mvGlauberMatrix w I J) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let cell : Fin k → Set ℝ := fun v ↦
    Set.Ico ((v.val : ℝ) / (k : ℝ)) (((v.val : ℝ) + 1) / (k : ℝ))
  let B : Fin k → Set ℝ := fun v ↦
    {u₂ : ℝ | (if u₂ < (w v : ℝ) / (1 + (w v : ℝ)) then I.occupy v else I.erase v) = J}
  have hcell_sub : ∀ v : Fin k, cell v ⊆ Set.Ico (0 : ℝ) 1 := fun v x hx ↦ by
    simp only [cell, Set.mem_Ico] at hx ⊢
    exact ⟨le_trans (by positivity) hx.1,
      lt_of_lt_of_le hx.2 ((div_le_one hk_pos).mpr (by exact_mod_cast v.isLt))⟩
  have hcell_pick : ∀ (v : Fin k) {u₁ : ℝ}, u₁ ∈ cell v → pickVertex hk u₁ = v := by
    intro v u₁ hu₁; simp only [cell, Set.mem_Ico] at hu₁
    have hfl : ⌊(k : ℝ) * u₁⌋ = (v.val : ℤ) := Int.floor_eq_iff.mpr
      ⟨by simpa [mul_comm] using (div_le_iff₀ hk_pos).mp hu₁.1,
        by simpa [mul_comm, Int.cast_natCast] using (lt_div_iff₀ hk_pos).mp hu₁.2⟩
    ext; simp [pickVertex, hfl, v.isLt]
  have hpart : Set.Ico (0 : ℝ) 1 = ⋃ v : Fin k, cell v := by
    ext u₁; simp only [Set.mem_Ico, Set.mem_iUnion, cell]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hcell_sub v hv⟩
    have hfl0 : 0 ≤ ⌊(k : ℝ) * u₁⌋ := Int.floor_nonneg.mpr (by positivity)
    have hflk : ⌊(k : ℝ) * u₁⌋ < (k : ℤ) :=
      Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left h1 hk_pos)
    have hcast : ((⌊(k : ℝ) * u₁⌋.toNat : ℕ) : ℝ) = (⌊(k : ℝ) * u₁⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    refine ⟨⟨⌊(k : ℝ) * u₁⌋.toNat, by omega⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hk_pos, hcast, mul_comm]; exact Int.floor_le _
    · rw [lt_div_iff₀ hk_pos, hcast, mul_comm]; exact Int.lt_floor_add_one _
  have hdisj : Pairwise (fun u v : Fin k ↦ Disjoint (cell u ×ˢ B u) (cell v ×ˢ B v)) :=
    fun u v huv ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hu, _⟩ ⟨hv, _⟩ ↦
      huv ((hcell_pick u hu).symm.trans (hcell_pick v hv))
  have hB_meas : ∀ v : Fin k, MeasurableSet (B v) := fun v ↦ by
    set p : ℝ := (w v : ℝ) / (1 + (w v : ℝ))
    have hEq : B v = (if I.occupy v = J then Set.Iio p else ∅) ∪
        (if I.erase v = J then Set.Ici p else ∅) := by
      ext u₂; simp only [B, Set.mem_ofPred_eq, Set.mem_union]
      by_cases hlt : u₂ < p
      · by_cases ho : I.occupy v = J <;> by_cases he : I.erase v = J <;>
          simp [p, hlt, ho, he, not_le.mpr hlt]
      · have hle : p ≤ u₂ := not_lt.mp hlt
        by_cases ho : I.occupy v = J <;> by_cases he : I.erase v = J <;>
          simp [p, hlt, hle, ho, he]
    rw [hEq]
    exact MeasurableSet.union (by split_ifs <;> simp [measurableSet_Iio])
      (by split_ifs <;> simp [measurableSet_Ici])
  have hset_eq :
      ({p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)) =
      ⋃ v : Fin k, (cell v ×ˢ B v) := by
    ext ⟨u₁, u₂⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_iUnion, B]
    refine ⟨fun ⟨hstep, hu₁⟩ ↦ ?_, fun ⟨v, hv, hB⟩ ↦
      ⟨by simpa [glauberDetStep, hcell_pick v hv] using hB, hcell_sub v hv⟩⟩
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hpart ▸ hu₁)
    exact ⟨v, hv, by simpa [glauberDetStep, hcell_pick v hv] using hstep⟩
  have hfull : (unifUnitMeasure.prod unifUnitMeasure)
      {p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} =
      (unifUnitMeasure.prod unifUnitMeasure)
        ({p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)) := by
    have hcompl :
        (unifUnitMeasure.prod unifUnitMeasure) ((Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)ᶜ) = 0 := by
      have hce :
          (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))ᶜ = (Set.Ico (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp
      rw [hce, Measure.prod_prod, unifUnitMeasure_def,
        Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty,
        zero_mul]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : {p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} ⊆
        ({p : ℝ × ℝ | glauberDetStep hk G w I p.1 p.2 = J} ∩ (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)) ∪
          (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)ᶜ := fun p hp ↦
      if h : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.univ then Or.inl ⟨hp, h⟩ else Or.inr h
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))
  rw [hfull, hset_eq, measure_iUnion hdisj (fun v ↦ measurableSet_Ico.prod (hB_meas v)),
    tsum_fintype]
  have hcell_vol : ∀ v : Fin k, unifUnitMeasure (cell v) = ENNReal.ofReal (k : ℝ)⁻¹ := fun v ↦ by
    rw [unifUnitMeasure_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (hcell_sub v), Real.volume_Ico]
    congr 1; field_simp [hk_pos.ne']; ring
  have hB_vol : ∀ v : Fin k, unifUnitMeasure (B v) =
      ENNReal.ofReal ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
        (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) := fun v ↦ by
    set p : ℝ := (w v : ℝ) / (1 + (w v : ℝ))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p < 1 := by
      dsimp only [p]; rw [div_lt_one (by positivity)]; linarith [(w v).coe_nonneg]
    have h1p : 1 - p = 1 / (1 + (w v : ℝ)) := by
      have hden : (1 + (w v : ℝ)) ≠ 0 := by positivity
      dsimp only [p]; field_simp [hden]; ring
    have hEq : B v ∩ Set.Ico (0 : ℝ) 1 =
        (if I.occupy v = J then Set.Ico (0 : ℝ) p else ∅) ∪
        (if I.erase v = J then Set.Ico p 1 else ∅) := by
      ext u₂
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union]
      constructor
      · rintro ⟨hstep, h0, h1⟩
        by_cases hlt : u₂ < p
        · left
          have ho : I.occupy v = J := by simpa [p, hlt] using hstep
          simp only [ho, ↓reduceIte, Set.mem_Ico]; exact ⟨h0, hlt⟩
        · right
          have he : I.erase v = J := by simpa [p, hlt] using hstep
          simp only [he, ↓reduceIte, Set.mem_Ico]; exact ⟨not_lt.mp hlt, h1⟩
      · rintro (hL | hR)
        · split_ifs at hL with ho
          · rcases hL with ⟨h0, hlt⟩
            exact ⟨by simp [p, hlt, ho], h0, hlt.trans hp1⟩
          · exact False.elim hL
        · split_ifs at hR with he
          · rcases hR with ⟨hle, h1⟩
            exact ⟨by simp [p, not_lt.mpr hle, he], hp0.trans hle, h1⟩
          · exact False.elim hR
    have hdisjB : Disjoint (if I.occupy v = J then Set.Ico (0 : ℝ) p else ∅)
        (if I.erase v = J then Set.Ico p 1 else ∅) := by
      by_cases ho : I.occupy v = J <;> by_cases he : I.erase v = J <;> simp [ho, he]
    rw [unifUnitMeasure_def, Measure.restrict_apply (hB_meas v), hEq,
      measure_union hdisjB (by split_ifs <;> simp [measurableSet_Ico]),
      ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
    congr 1
    · split_ifs <;> simp [Real.volume_Ico]
    · split_ifs <;> simp [Real.volume_Ico, h1p]
  simp_rw [Measure.prod_prod, hcell_vol, hB_vol, ← Finset.mul_sum, mvGlauberMatrix_apply,
    Fintype.card_fin]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg]
  exact fun v _ ↦ add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

private lemma glauberDetRun_shift {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (t : ℕ) (I : G.IndepSet) (r : ℕ) (ω : ℕ → ℝ) :
    glauberDetRun hk G w t I r ω = glauberDetRun hk G w t I 0 (fun m ↦ ω (r + m)) := by
  induction t generalizing I r ω with
  | zero => rfl
  | succ t ih =>
    simp only [glauberDetRun, Nat.add_zero, zero_add]
    rw [ih _ (r + 2) ω, ih _ 2 (fun m ↦ ω (r + m))]
    congr 1; funext m; congr 1; omega

private lemma law_glauberDetRun {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] (w : Fin k → ℝ≥0) (T : ℕ) (I₀ J : G.IndepSet) (r : ℕ) :
    unifStreamMeasure {ω : ℕ → ℝ | glauberDetRun hk G w T I₀ r ω = J} =
      ENNReal.ofReal (((G.mvGlauberMatrix w) ^ T) I₀ J) := by
  have hshift : unifStreamMeasure {ω : ℕ → ℝ | glauberDetRun hk G w T I₀ r ω = J} =
      unifStreamMeasure {ω : ℕ → ℝ | glauberDetRun hk G w T I₀ 0 ω = J} := by
    have hmp := measurePreserving_shift_unifStreamMeasure r
    have hmeas := (measurable_glauberDetRun hk G w T I₀ 0) (measurableSet_singleton J)
    have hpre : (fun ω : ℕ → ℝ ↦ fun m ↦ ω (r + m)) ⁻¹'
        (glauberDetRun hk G w T I₀ 0 ⁻¹' {J}) =
        {ω | glauberDetRun hk G w T I₀ r ω = J} := by
      ext ω; simp [glauberDetRun_shift]
    rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]; rfl
  rw [hshift]; clear hshift; induction T generalizing I₀ with
  | zero =>
    by_cases hIJ : I₀ = J
    · subst hIJ
      simp [show {ω : ℕ → ℝ | glauberDetRun hk G w 0 I₀ 0 ω = I₀} = Set.univ by
        ext; simp [glauberDetRun]]
    · simp [show {ω : ℕ → ℝ | glauberDetRun hk G w 0 I₀ 0 ω = J} = ∅ by
        ext; simp [glauberDetRun, hIJ], hIJ]
  | succ T ih =>
    have hpart : {ω : ℕ → ℝ | glauberDetRun hk G w (T + 1) I₀ 0 ω = J} =
        ⋃ K : G.IndepSet,
          {ω : ℕ → ℝ |
            (ω 0, ω 1) ∈ (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K} ∧
            (fun m ↦ ω (m + 2)) ∈ glauberDetRun hk G w T K 0 ⁻¹' {J}} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        glauberDetRun]
      have hsh : ∀ K, glauberDetRun hk G w T K 2 ω =
          glauberDetRun hk G w T K 0 (fun m ↦ ω (m + 2)) := fun K ↦ by
        rw [glauberDetRun_shift]; congr 1; funext m; congr 1; omega
      exact ⟨fun h ↦ ⟨_, rfl, by simpa [hsh] using h⟩,
        fun ⟨K, hK, hT⟩ ↦ by simpa [hK, hsh] using hT⟩
    have hdisj : Pairwise fun K₁ K₂ : G.IndepSet ↦ Disjoint
        {ω : ℕ → ℝ |
          (ω 0, ω 1) ∈ (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K₁} ∧
          (fun m ↦ ω (m + 2)) ∈ glauberDetRun hk G w T K₁ 0 ⁻¹' {J}}
        {ω : ℕ → ℝ |
          (ω 0, ω 1) ∈ (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K₂} ∧
          (fun m ↦ ω (m + 2)) ∈ glauberDetRun hk G w T K₂ 0 ⁻¹' {J}} :=
      fun K₁ K₂ hne ↦ Set.disjoint_left.mpr fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦
        hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hmeas_piece : ∀ K : G.IndepSet, MeasurableSet
        {ω : ℕ → ℝ |
          (ω 0, ω 1) ∈ (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K} ∧
          (fun m ↦ ω (m + 2)) ∈ glauberDetRun hk G w T K 0 ⁻¹' {J}} := fun K ↦ by
      change MeasurableSet (((fun ω : ℕ → ℝ ↦ (ω 0, ω 1)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K})) ∩
        ((fun ω : ℕ → ℝ ↦ fun m ↦ ω (m + 2)) ⁻¹' (glauberDetRun hk G w T K 0 ⁻¹' {J})))
      exact ((show Measurable (fun ω : ℕ → ℝ ↦ (ω 0, ω 1)) from
          (measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
          ((measurable_glauberDetStep hk G w I₀) (measurableSet_singleton K))).inter
        ((measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 2))
          ((measurable_glauberDetRun hk G w T K 0) (measurableSet_singleton J)))
    rw [hpart, measure_iUnion hdisj hmeas_piece, tsum_fintype]
    have hterm : ∀ K : G.IndepSet,
        unifStreamMeasure
          {ω : ℕ → ℝ |
            (ω 0, ω 1) ∈ (fun p : ℝ × ℝ ↦ glauberDetStep hk G w I₀ p.1 p.2) ⁻¹' {K} ∧
            (fun m ↦ ω (m + 2)) ∈ glauberDetRun hk G w T K 0 ⁻¹' {J}} =
        ENNReal.ofReal (G.mvGlauberMatrix w I₀ K * ((G.mvGlauberMatrix w) ^ T) K J) :=
      fun K ↦ by
        rw [unifStreamMeasure_split_head2
          ((measurable_glauberDetStep hk G w I₀) (measurableSet_singleton K))
          ((measurable_glauberDetRun hk G w T K 0) (measurableSet_singleton J)),
          ENNReal.ofReal_mul (G.mvGlauberMatrix_nonneg w I₀ K)]
        congr 1
        · exact single_step_measure_glauberDetStep hk G w I₀ K
        · exact ih K
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ ↦
        mul_nonneg (G.mvGlauberMatrix_nonneg w I₀ K)
          (((G.isStochasticMatrix_mvGlauberMatrix w).pow T).nonneg K J),
      pow_succ', Matrix.mul_apply]

/-- Exact pushforward law of `glauberSamplerProg` on any memory state encoding a `k`-vertex graph
`(G', w')` with adjacency row stride `stride` and arbitrary starting stream index `m.randIdx`. -/
theorem glauberSamplerProg_law_eq_of_mem {k : ℕ} (hk1 : 1 ≤ k) (stride : ℕ)
    (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj] (w' : Fin k → ℝ≥0) (m : RandMem) (T : ℕ)
    (h0 : m.imem 0 = (stride : ℤ)) (h1 : m.imem 1 = (T : ℤ)) (h2 : m.imem 2 = (k : ℤ))
    (hadj : ∀ u v : Fin k, m.iarr 0 ((u : ℤ) * (stride : ℤ) + (v : ℤ)) =
      if G'.Adj u v then 1 else 0)
    (hw : ∀ u : Fin k, m.rarr 0 (u : ℤ) = (w' u : ℝ)) (I : G'.IndepSet) :
    (unifStreamMeasure.map fun ω ↦ decodeIndepSet k G' (execStmt glauberSamplerProg m ω)) {I} =
      ENNReal.ofReal
        (((Pi.single (IndepSet.empty G') (1 : ℝ)) ᵥ* (G'.mvGlauberMatrix w') ^ T) I) := by
  have hmeas : Measurable (fun ω ↦ decodeIndepSet k G' (execStmt glauberSamplerProg m ω)) :=
    measurable_decodeIndepSet k G'
      (measurableMem_execStmt glauberSamplerProg (measurableMem_const m))
  rw [Measure.map_apply hmeas (measurableSet_singleton I)]
  have hpre : (fun ω ↦ decodeIndepSet k G' (execStmt glauberSamplerProg m ω)) ⁻¹' {I} =
      {ω : ℕ → ℝ | glauberDetRun hk1 G' w' T (IndepSet.empty G') m.randIdx ω = I} := by
    ext ω
    simp [decodeIndepSet_glauberSamplerProg_eq_detRun hk1 stride G' w' m T h0 h1 h2 hadj hw ω]
  rw [hpre, law_glauberDetRun hk1 G' w' T _ I m.randIdx]; congr 1; simp

/-- Exact output distribution of `glauberSamplerProg` on `encodeGlauberPrefixInput`: after `T`
iterations on the `k`-vertex prefix (`1 ≤ k ≤ n`), the decoded independent set follows the exact
`T`-step Glauber distribution starting from `IndepSet.empty`. -/
theorem glauberSamplerProg_law_eq {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ≥0) (ε : ℝ) (T : ℕ)
    (I : (G.prefixSubgraph k hk).IndepSet) :
    (unifStreamMeasure.map fun ω ↦
        decodeIndepSet k (G.prefixSubgraph k hk)
          (execStmt glauberSamplerProg (encodeGlauberPrefixInput n k G w ε T) ω)) {I} =
      ENNReal.ofReal
        (((Pi.single (IndepSet.empty (G.prefixSubgraph k hk)) (1 : ℝ)) ᵥ*
          ((G.prefixSubgraph k hk).mvGlauberMatrix (prefixWeight w k hk)) ^ T) I) := by
  refine glauberSamplerProg_law_eq_of_mem hk1 n (G.prefixSubgraph k hk) (prefixWeight w k hk)
    (encodeGlauberPrefixInput n k G w ε T) T rfl rfl rfl (fun u v ↦ ?_) (fun u ↦ ?_) I
  · simpa [encodeGlauberPrefixInput_iarr, prefixSubgraph_adj] using
      encodeWeightedGraph_iarr_zero_fin n G w ε
        ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ ⟨v.val, lt_of_lt_of_le v.isLt hk⟩
  · simpa [encodeGlauberPrefixInput_rarr, prefixWeight_apply] using
      encodeWeightedGraph_rarr_zero_fin n G w ε ⟨u.val, lt_of_lt_of_le u.isLt hk⟩

/-- Distributional accuracy of `glauberSamplerProg`: whenever `T` is at least the `ε`-mixing time
of `G.mvGlauberMatrix w` (`ε > 0`, `1 ≤ n`), the output distribution of `glauberSamplerProg` is
`ε`-close in total variation distance to `G.mvHardCorePMF w`. -/
theorem glauberSamplerProg_isDistApprox {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : Matrix.mixingTime (G.mvGlauberMatrix w) (G.mvHardCoreGibbs w) ε ≤ T) :
    IsDistApprox ε (G.mvHardCorePMF w).toMeasure
      (unifStreamMeasure.map fun ω ↦
        decodeIndepSet n G (execStmt glauberSamplerProg (encodeGlauberInput n G w ε T) ω)) := by
  set P := G.mvGlauberMatrix w
  set π := G.mvHardCoreGibbs w
  set μ : G.IndepSet → ℝ := Pi.single (IndepSet.empty G) (1 : ℝ) ᵥ* P ^ T
  have hP_st := G.isStochasticMatrix_mvGlauberMatrix w
  have hπ_prob := G.isProbDist_mvHardCoreGibbs w
  have hμ_prob : ProbabilityTheory.IsProbDist μ :=
    (hP_st.pow T).vecMul_isProbDist (ProbabilityTheory.isProbDist_pi_single (IndepSet.empty G))
  have htv_le : ProbabilityTheory.tvDistVec μ π ≤ ε :=
    (Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π T
      (ProbabilityTheory.isProbDist_pi_single (IndepSet.empty G))).trans
      ((Matrix.maxTvDist_antitone hP_st (G.isStationaryMeasure_mvGlauberMatrix w) hT).trans
        (Matrix.maxTvDist_mixingTime_le (exists_maxTvDist_mvGlauberMatrix_le G w hε)))
  have hπ_eq : hπ_prob.toPMF = G.mvHardCorePMF w := by
    ext I; rw [ProbabilityTheory.IsProbDist.toPMF_apply, G.mvHardCoreGibbs_eq_pmf_toReal w I,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hμ_meas : hμ_prob.toPMF.toMeasure =
      unifStreamMeasure.map fun ω ↦
        decodeIndepSet n G (execStmt glauberSamplerProg (encodeGlauberInput n G w ε T) ω) := by
    have hlaw : ∀ I : G.IndepSet,
        (unifStreamMeasure.map fun ω ↦
            decodeIndepSet n G (execStmt glauberSamplerProg (encodeGlauberInput n G w ε T) ω))
          {I} = ENNReal.ofReal (μ I) := fun I ↦
      glauberSamplerProg_law_eq_of_mem hn n G w (encodeGlauberInput n G w ε T) T rfl rfl rfl
        (fun u v ↦ by simpa [encodeGlauberInput_def, encodeGlauberPrefixInput_iarr] using
          encodeWeightedGraph_iarr_zero_fin n G w ε u v)
        (fun u ↦ by simp [encodeGlauberInput_def, encodeGlauberPrefixInput_rarr]) I
    refine Measure.ext fun S _ ↦ ?_
    let Sfin : Finset G.IndepSet := (Set.toFinite S).toFinset
    have hS : S = ⋃ I ∈ Sfin, ({I} : Set G.IndepSet) := by ext I; simp [Sfin]
    rw [hS, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _),
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton I),
      ProbabilityTheory.IsProbDist.toPMF_apply, hlaw I]
  rw [← hπ_eq, ← hμ_meas, isDistApprox_iff_tvDist]
  refine ⟨hε.le, ?_⟩
  rw [← ProbabilityTheory.probTvDist_def, ProbabilityTheory.probTvDist_comm,
    ← ProbabilityTheory.tvDistVec_eq_probTvDist hμ_prob hπ_prob]
  exact htv_le

end RealRAMSampler

end PaperLib.Probability.StatisticalMechanics
