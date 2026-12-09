/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.LWE
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Partitioned

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Hop Adaptive cPIR Composition, LWE Instantiation & Cuckoo Contrast (Palette²)

Stateless two-round adaptive sequential composition (`twoHopRun`, `twoHopServerView`),
specialization to two-hop `PartitionedCPIR` (Palette²), concrete instantiation with
`lweBlockMatrixCPIR` (SimplePIR) under `DecisionLWE`, deterministic zero-failure 1-scan contrast
against `k`-hash Cuckoo replication batch PIR, and unconditional 3-color non-vacuity witnesses.

Built directly on `ComputationalPIR.Partitioned` and `ComputationalPIR.LWE`.

## Main definitions

* `twoHopRun`, `twoHopServerView`: stateless two-hop adaptive execution and server query view
  (zero persistent server state, fresh independent client randomness per hop).
* `twoHopHop1Dist`, `twoHopHop2Dist`: single-hop hybrid distinguishers.
* `lwePartitionedCPIR`: concrete `P`-color instantiation with `lweBlockMatrixCPIR` (SimplePIR).
* `batchFailureProb`, `cuckooReplicationWork`: exact batch retrieval failure probability and
  `k`-hash Cuckoo replication scan cost `k * K`.

## Main results

* `twoHopRun_correct`, `twoHopRun_correct_on`, `twoHopRun_statCorrect`,
  `twoHopRun_statCorrect_on`: exact and `δ₁ n + δ₂ n` statistical two-hop adaptive correctness.
* `eval_twoHopServerView_eq_prod_of_correct`, `eval_twoHopServerView_eq_prod_of_correctOn`,
  `eval_twoHopServerView_closeTo_prod_of_statCorrect`,
  `eval_twoHopServerView_closeTo_prod_of_statCorrectOn`: exact product-law factorization (and
  `δ₁ n` `CloseTo` approximation) of the adaptive two-hop server view.
* `palette2_adaptive_advantage_le`, `palette2_adaptive_advantage_le_of_correctOn`,
  `palette2_adaptive_advantage_le_of_statCorrect`,
  `palette2_adaptive_advantage_le_of_statCorrectOn`: concrete advantage bounds `Adv₁ + Adv₂` (and
  `+ δ₁ n + δ₁ n` under statistical correctness).
* `palette2_adaptivePrivate`, `palette2_adaptivePrivate_of_correctOn`,
  `palette2_adaptivePrivate_of_statCorrectOn`: asymptotic uniform strict-PPT adaptive privacy.
* `palette2_partitioned_twoHopRun_correct`, `palette2_partitioned_adaptive_advantage_le_sum`,
  `palette2_partitioned_adaptive_advantage_le`, `palette2_partitioned_adaptivePrivate`:
  specializations to two-hop `PartitionedCPIR` (Palette²), including `≤ P₁ * ε₁ + P₂ * ε₂`.
* `isPPTOn_serverQuery_lweBlockMatrixCPIR`, `isCorrect_lwePartitionedCPIR`,
  `isCompPrivate_lwePartitionedCPIR`, `hasCommBound_lwePartitionedCPIR`,
  `lwePalette2_correct_private`: concrete LWE / SimplePIR instantiation theorems under
  `DecisionLWE`.
* `batchFailureProb_eq_zero_of_isCorrect`, `sum_partition_lt_cuckoo_work`,
  `partitionedCPIR_beats_cuckoo_work`: deterministic zero-failure exact 1-scan server work strictly
  beats `k`-hash Cuckoo replication (`K < k * K`) for `k ≥ 2`.

## Scope and modeling boundaries

* **Stateless per-hop server**: `twoHopServerView` models fresh independent client randomness and
  zero persistent server state across hops; hop-1 correctness (`IsCorrect` / `IsStatCorrect`)
  decouples the adaptive second-hop query `q₂` from the first-hop randomness, reducing the joint
  view to an independent product law.
* **Shared LWE parameters in `lwePalette2_correct_private`**: both hops share `(n, w, η)` while
  allowing distinct partition counts `(P₁, P₂)`, matrix shapes `(r₁, col₁)` and `(r₂, col₂)`, and
  block bit-widths `(B₁, B₂)`.

## References

* A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan,
  *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval*,
  32nd USENIX Security Symposium (USENIX Security 2023), pp. 3889–3905.
* S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*, IEEE Symposium on Security and Privacy (S&P 2018), pp. 962–979,
  doi:10.1109/SP.2018.00062.
* Y. Ishai, E. Kushilevitz, R. Ostrovsky, and A. Sahai, *Batch Codes and Their Applications*,
  36th ACM Symposium on Theory of Computing (STOC 2004), pp. 262–271,
  doi:10.1145/1007352.1007396.
* O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*,
  Journal of the ACM 56(6) (2009), Article 34, pp. 1–40, doi:10.1145/1568318.1568324.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Layer 3: Two-Round Adaptive Sequential Composition (`palette2_adaptivePrivate`) -/

section Layer3

variable {ι₁ β₁ ι₂ β₂ : Type}

/-- Two-hop adaptive execution (zero persistent server state, fresh independent randomness per
hop): runs `P₁` on `(D₁, i₁)` to obtain `out₁`, then runs `P₂` on `(D₂, nextIdx out₁)`. -/
@[expose] def twoHopRun (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) (n : ℕ) (D₁ : ι₁ → β₁) (D₂ : ι₂ → β₂) (i₁ : ι₁) : ProbComp β₂ := do
  let (st₁, q₁) ← P₁.query n i₁
  let out₁ := P₁.reconstruct n i₁ st₁ (P₁.answer n D₁ q₁)
  P₂.run n D₂ (nextIdx out₁)

/-- Server view of the two-hop adaptive protocol: outputs the pair of server queries `(q₁, q₂)`
where `q₂` is generated for `nextIdx out₁` with fresh independent randomness. -/
@[expose] def twoHopServerView (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ : ι₁) :
    ProbComp (List Bool × List Bool) := do
  let (st₁, q₁) ← P₁.query n i₁
  let out₁ := P₁.reconstruct n i₁ st₁ (P₁.answer n D₁ q₁)
  let q₂ ← P₂.serverQuery n (nextIdx out₁)
  return (q₁, q₂)

/-- Hop-1 distinguisher for the two-hop hybrid reduction: pairs the challenge query `q₁` with a
fresh independent hop-2 query for `i₂`. -/
@[expose] def twoHopHop1Dist (P₂ : SingleServerCPIR ι₂ β₂) (i₂ : ι₂)
    (D : List Bool × List Bool → Experiment) (n : ℕ) (q₁ : List Bool) : Experiment := do
  let q₂ ← P₂.serverQuery n i₂
  D (q₁, q₂)

/-- Hop-2 distinguisher for the two-hop hybrid reduction: pairs a fresh independent hop-1 query
for `i₁'` with the challenge query `q₂`. -/
@[expose] def twoHopHop2Dist (P₁ : SingleServerCPIR ι₁ β₁) (i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) (n : ℕ) (q₂ : List Bool) : Experiment := do
  let q₁ ← P₁.serverQuery n i₁'
  D (q₁, q₂)

/-- Support-level consequence of per-database correctness: every supported `(st₁, q₁)` reconstructs
exactly `D₁ i₁`. -/
private theorem reconstruct_eq_of_eval_run_pure {P : SingleServerCPIR ι₁ β₁} {n : ℕ}
    {D₁ : ι₁ → β₁} {i₁ : ι₁} (h : ProbComp.eval (P.run n D₁ i₁) = PMF.pure (D₁ i₁))
    {rq : List Bool × List Bool} (hrq : rq ∈ (ProbComp.eval (P.query n i₁)).support) :
    P.reconstruct n i₁ rq.1 (P.answer n D₁ rq.2) = D₁ i₁ := by
  have hmem : P.reconstruct n i₁ rq.1 (P.answer n D₁ rq.2) ∈
      (ProbComp.eval (P.run n D₁ i₁)).support := by
    simp only [SingleServerCPIR.run, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨rq, hrq, rfl⟩
  rw [h, PMF.support_pure, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Binding over two continuations that agree on `μ.support` produces the same `PMF`. -/
private theorem pmf_bind_congr_support {α γ : Type*} (μ : PMF α) {f g : α → PMF γ}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff μ a).mpr ha]

/-- **Per-database two-hop adaptive correctness**: if `P₁` is correct on `D₁` and `P₂` is correct
on `D₂`, `twoHopRun` deterministically outputs `D₂ (nextIdx (D₁ i₁))`. -/
theorem twoHopRun_correct_on (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {D₂ : ι₂ → β₂}
    (h₁ : P₁.IsCorrectOn D₁) (h₂ : P₂.IsCorrectOn D₂) (n : ℕ) (i₁ : ι₁) :
    ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁) =
      PMF.pure (D₂ (nextIdx (D₁ i₁))) := by
  simp only [twoHopRun, ProbComp.eval_bind]
  refine (pmf_bind_congr_support (ProbComp.eval (P₁.query n i₁))
    (g := fun _ => PMF.pure (D₂ (nextIdx (D₁ i₁)))) fun rq hrq => ?_).trans (PMF.bind_const _ _)
  rw [reconstruct_eq_of_eval_run_pure (h₁ n i₁) hrq, h₂ n (nextIdx (D₁ i₁))]

/-- **Two-hop adaptive correctness (`twoHopRun_correct`)**: if `P₁.IsCorrect` and `P₂.IsCorrect`,
then `twoHopRun` deterministically outputs `D₂ (nextIdx (D₁ i₁))`. -/
theorem twoHopRun_correct (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) (h₁ : P₁.IsCorrect) (h₂ : P₂.IsCorrect)
    (n : ℕ) (D₁ : ι₁ → β₁) (D₂ : ι₂ → β₂) (i₁ : ι₁) :
    ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁) =
      PMF.pure (D₂ (nextIdx (D₁ i₁))) :=
  twoHopRun_correct_on P₁ P₂ nextIdx (h₁.isCorrectOn D₁) (h₂.isCorrectOn D₂) n i₁

/-- **Statistical two-hop adaptive correctness**: if `P₁` is `δ₁`-statistically correct on `D₁`
and `P₂` is `δ₂`-statistically correct on `D₂`, `twoHopRun` is `(δ₁ n + δ₂ n)`-close to
`PMF.pure (D₂ (nextIdx (D₁ i₁)))`. -/
theorem twoHopRun_statCorrect_on (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {D₂ : ι₂ → β₂} {δ₁ δ₂ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (h₂ : P₂.IsStatCorrectOn D₂ δ₂) (n : ℕ) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁))
      (PMF.pure (D₂ (nextIdx (D₁ i₁)))) ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞) := by
  have heq : ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁) =
      (ProbComp.eval (P₁.run n D₁ i₁)).bind fun out₁ =>
        ProbComp.eval (P₂.run n D₂ (nextIdx out₁)) := by
    simp only [twoHopRun, SingleServerCPIR.run, pmf_norm]
  rw [heq, ENNReal.coe_add]
  have hbind := (h₁ n i₁).bind
    (f := fun out₁ => ProbComp.eval (P₂.run n D₂ (nextIdx out₁)))
    (g := fun out₁ => PMF.pure (D₂ (nextIdx out₁)))
    fun a ha => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at ha
      subst ha
      exact h₂ n (nextIdx (D₁ i₁))
  simpa only [PMF.pure_bind] using hbind

/-- **Statistical two-hop adaptive correctness (`twoHopRun_statCorrect`)**. -/
theorem twoHopRun_statCorrect (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) {δ₁ δ₂ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrect δ₁) (h₂ : P₂.IsStatCorrect δ₂)
    (n : ℕ) (D₁ : ι₁ → β₁) (D₂ : ι₂ → β₂) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁))
      (PMF.pure (D₂ (nextIdx (D₁ i₁)))) ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞) :=
  twoHopRun_statCorrect_on P₁ P₂ nextIdx (h₁.isStatCorrectOn D₁) (h₂.isStatCorrectOn D₂) n i₁

/-- **Exact product-law factorization (per-database)**: if `P₁` is correct on `D₁`, the adaptive
two-hop server view factors into the independent product of `P₁.serverQuery n i₁` and
`P₂.serverQuery n (nextIdx (D₁ i₁))`. -/
theorem eval_twoHopServerView_eq_prod_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (n : ℕ) (i₁ : ι₁) :
    ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁) =
      (ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·) := by
  simp only [twoHopServerView, SingleServerCPIR.serverQuery, pmf_norm, PMF.bind_map]
  refine pmf_bind_congr_support (ProbComp.eval (P₁.query n i₁)) fun rq hrq => ?_
  rw [reconstruct_eq_of_eval_run_pure (h₁ n i₁) hrq]
  exact PMF.bind_pure_comp (fun x : List Bool × List Bool => (rq.2, x.2)) _

/-- **Exact product-law factorization (`eval_twoHopServerView_eq_prod_of_correct`)**: if
`P₁.IsCorrect`, the adaptive two-hop server view is identically equal to the independent product of
`P₁.serverQuery n i₁` and `P₂.serverQuery n (nextIdx (D₁ i₁))`. -/
theorem eval_twoHopServerView_eq_prod_of_correct (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂)
    (h₁ : P₁.IsCorrect) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ : ι₁) :
    ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁) =
      (ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·) :=
  eval_twoHopServerView_eq_prod_of_correctOn P₁ P₂ nextIdx (h₁.isCorrectOn D₁) n i₁

/-- **Statistical product-law factorization (per-database)**: if `P₁` is `δ₁`-statistically
correct on `D₁`, the adaptive two-hop server view is within statistical distance `δ₁ n` of the
independent product of `P₁.serverQuery n i₁` and `P₂.serverQuery n (nextIdx (D₁ i₁))`. -/
theorem eval_twoHopServerView_closeTo_prod_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (n : ℕ) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁))
      ((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·))
      (δ₁ n) := by
  let μ := ProbComp.eval (P₁.query n i₁)
  let out : List Bool × List Bool → β₁ := fun rq => P₁.reconstruct n i₁ rq.1 (P₁.answer n D₁ rq.2)
  let bad : Set (List Bool × List Bool) := {rq | out rq ≠ D₁ i₁}
  classical
  have hclose : CloseTo (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁))
      ((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·))
      (∑' rq, μ rq * if out rq = D₁ i₁ then 0 else 1) := by
    simp only [twoHopServerView, SingleServerCPIR.serverQuery, pmf_norm, PMF.bind_map]
    refine CloseTo.bind_right_tsum μ fun rq _ => ?_
    by_cases hok : out rq = D₁ i₁
    · simp only [hok, ↓reduceIte]
      have heq : P₁.reconstruct n i₁ rq.1 (P₁.answer n D₁ rq.2) = D₁ i₁ := hok
      rw [heq]
      exact (PMF.bind_pure_comp (fun x : List Bool × List Bool => (rq.2, x.2)) _).symm ▸
        CloseTo.refl _
    · simp only [hok, ↓reduceIte]
      intro event
      exact (Probability.PMF.toOuterMeasure_le_one _ event).trans le_add_self
  refine hclose.mono ?_
  have hsum : (∑' rq, μ rq * if out rq = D₁ i₁ then (0 : ℝ≥0∞) else 1) =
      μ.toOuterMeasure bad := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun rq => ?_
    by_cases hok : out rq = D₁ i₁ <;> simp [bad, hok]
  have hrun : ProbComp.eval (P₁.run n D₁ i₁) = μ.map out := by
    simp only [SingleServerCPIR.run, μ, out, pmf_norm]
    exact PMF.bind_pure_comp _ _
  rw [hsum]
  have hpre : bad = out ⁻¹' {D₁ i₁}ᶜ := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, ← hrun]
  exact closeTo_pure_iff.mp (h₁ n i₁)

/-- **Statistical product-law factorization
(`eval_twoHopServerView_closeTo_prod_of_statCorrect`)**. -/
theorem eval_twoHopServerView_closeTo_prod_of_statCorrect (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrect δ₁) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁))
      ((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·))
      (δ₁ n) :=
  eval_twoHopServerView_closeTo_prod_of_statCorrectOn P₁ P₂ nextIdx (h₁.isStatCorrectOn D₁) n i₁

/-- Two-hop triangle inequality between two independent product views `(q₁, q₂)`. -/
private theorem advantage_twoHop_prod_le (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (n : ℕ) (i₁ i₁' : ι₁) (i₂ i₂' : ι₂)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage
        (((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
            (ProbComp.eval (P₂.serverQuery n i₂)).map (q₁, ·)).bind fun p => ProbComp.eval (D p))
        (((ProbComp.eval (P₁.serverQuery n i₁')).bind fun q₁ =>
            (ProbComp.eval (P₂.serverQuery n i₂')).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ i₂ D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n i₂ >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n)) := by
  let mid : Game := ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ i₂ D n)
  have hL :
      (((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
          (ProbComp.eval (P₂.serverQuery n i₂)).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) =
        ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n) := by
    simp only [twoHopHop1Dist, pmf_norm, PMF.bind_map]
  have hM : mid = ProbComp.eval (P₂.serverQuery n i₂ >>= twoHopHop2Dist P₁ i₁' D n) := by
    simp only [mid, twoHopHop1Dist, twoHopHop2Dist, pmf_norm]
    exact PMF.bind_comm _ _ _
  have hR :
      (((ProbComp.eval (P₁.serverQuery n i₁')).bind fun q₁ =>
          (ProbComp.eval (P₂.serverQuery n i₂')).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) =
        ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n) := by
    simp only [twoHopHop2Dist, pmf_norm, PMF.bind_map]
    exact PMF.bind_comm _ _ _
  rw [hL, hR]
  simpa only [← hM] using Game.advantage_triangle
    (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n))
    mid
    (ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n))

/-- **Concrete two-hop adaptive advantage bound (per-database)**: when `P₁` is correct on `D₁`,
the adaptive two-hop distinguishing advantage is at most
`Adv_hop1(i₁, i₁') + Adv_hop2(nextIdx (D₁ i₁), nextIdx (D₁ i₁'))`. -/
theorem palette2_adaptive_advantage_le_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (n : ℕ) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) := by
  conv_lhs =>
    simp only [ProbComp.eval_bind,
      eval_twoHopServerView_eq_prod_of_correctOn P₁ P₂ nextIdx h₁ n i₁,
      eval_twoHopServerView_eq_prod_of_correctOn P₁ P₂ nextIdx h₁ n i₁']
  exact advantage_twoHop_prod_le P₁ P₂ n i₁ i₁' (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) D

/-- **Concrete two-hop adaptive advantage bound (`palette2_adaptive_advantage_le`)**: when
`P₁.IsCorrect`, the adaptive two-hop distinguishing advantage is at most the sum of the hop-1 and
hop-2 distinguishing advantages. -/
theorem palette2_adaptive_advantage_le (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂)
    (h₁ : P₁.IsCorrect) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) :=
  palette2_adaptive_advantage_le_of_correctOn P₁ P₂ nextIdx (h₁.isCorrectOn D₁) n i₁ i₁' D

/-- **Statistical-correctness two-hop adaptive advantage bound (per-database)**: when `P₁` is
`δ₁`-statistically correct on `D₁`, the adaptive two-hop advantage gains at most `δ₁ n + δ₁ n`
over `Adv_hop1 + Adv_hop2`. -/
theorem palette2_adaptive_advantage_le_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (n : ℕ) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) +
        δ₁ n + δ₁ n := by
  let prod (i : ι₁) : PMF (List Bool × List Bool) :=
    (ProbComp.eval (P₁.serverQuery n i)).bind fun q₁ =>
      (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i)))).map (q₁, ·)
  let test : List Bool × List Bool → Game := fun p => ProbComp.eval (D p)
  have hleft : Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
      ((prod i₁).bind test) ≤ δ₁ n := by
    rw [ProbComp.eval_bind]
    exact Game.advantage_bind_le_of_closeTo
      (eval_twoHopServerView_closeTo_prod_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁) test
  have hright : Game.advantage ((prod i₁').bind test)
      (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤ δ₁ n := by
    rw [ProbComp.eval_bind, Game.advantage_comm]
    exact Game.advantage_bind_le_of_closeTo
      (eval_twoHopServerView_closeTo_prod_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁') test
  have hmid := advantage_twoHop_prod_le P₁ P₂ n i₁ i₁' (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) D
  calc Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
          (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D))
      ≤ Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
          ((prod i₁).bind test) +
        Game.advantage ((prod i₁).bind test)
          (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) :=
        Game.advantage_triangle _ _ _
    _ ≤ δ₁ n + (Game.advantage ((prod i₁).bind test) ((prod i₁').bind test) +
          Game.advantage ((prod i₁').bind test)
            (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D))) :=
        add_le_add hleft (Game.advantage_triangle _ _ _)
    _ ≤ δ₁ n + ((Game.advantage
            (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
            (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
          Game.advantage
            (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
            (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n))) +
          δ₁ n) :=
        add_le_add le_rfl (add_le_add hmid hright)
    _ = _ := by ring

/-- **Statistical-correctness two-hop adaptive advantage bound
(`palette2_adaptive_advantage_le_of_statCorrect`)**. -/
theorem palette2_adaptive_advantage_le_of_statCorrect (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrect δ₁) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) +
        δ₁ n + δ₁ n :=
  palette2_adaptive_advantage_le_of_statCorrectOn P₁ P₂ nextIdx (h₁.isStatCorrectOn D₁) n i₁ i₁' D

/-- **Asymptotic uniform strict-PPT two-hop adaptive privacy (per-database)**: if `P₁` is correct
on `D₁`, both `P₁` and `P₂` are `IsCompPrivate`, and the simulated hop-1 (`i₁'`) and hop-2
(`nextIdx (D₁ i₁)`) query samplers are uniform strict-PPT, then the framed two-hop server views for
`i₁` and `i₁'` are `ComputationallyIndistinguishable`. -/
theorem palette2_adaptivePrivate_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (hpriv₁ : P₁.IsCompPrivate) (hpriv₂ : P₂.IsCompPrivate)
    (i₁ i₁' : ι₁)
    (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁'))
    (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n (nextIdx (D₁ i₁)))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map
        (encPair encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map
        (encPair encBits encBits)) := by
  intro D hD
  let Dhop1 : Distinguisher := fun n q₁ =>
    twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) (fun p => D n (encPair encBits encBits p)) n q₁
  let Dhop2 : Distinguisher := fun n q₂ =>
    twoHopHop2Dist P₁ i₁' (fun p => D n (encPair encBits encBits p)) n q₂
  have hDhop1 : IsPPT encBool Dhop1 := by
    change IsPPT encBool fun n q₁ => do
      let q₂ ← P₂.serverQuery n (nextIdx (D₁ i₁))
      D n (encPair encBits encBits (q₁, q₂))
    ppt
  have hDhop2 : IsPPT encBool Dhop2 := by
    change IsPPT encBool fun n q₂ => do
      let q₁ ← P₁.serverQuery n i₁'
      D n (encPair encBits encBits (q₁, q₂))
    ppt
  have hneg₁ := hpriv₁ i₁ i₁' Dhop1 hDhop1
  have hneg₂ := hpriv₂ (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) Dhop2 hDhop2
  refine negligible_of_le (hneg₁.add hneg₂) fun n => ?_
  have hle := palette2_adaptive_advantage_le_of_correctOn P₁ P₂ nextIdx h₁ n i₁ i₁'
    (fun p => D n (encPair encBits encBits p))
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    ProbComp.eval_bind, Function.comp_def, Dhop1, Dhop2, Pi.add_apply] using hle

/-- **Asymptotic uniform strict-PPT two-hop adaptive privacy (`palette2_adaptivePrivate`)**: if
`P₁.IsCorrect`, `P₁.IsCompPrivate`, `P₂.IsCompPrivate`, and the simulated hop-1/hop-2 query
samplers are uniform strict-PPT, the framed two-hop server views for any `i₁, i₁' : ι₁` are
`ComputationallyIndistinguishable`. -/
theorem palette2_adaptivePrivate (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂)
    (h₁ : P₁.IsCorrect) (hpriv₁ : P₁.IsCompPrivate) (hpriv₂ : P₂.IsCompPrivate)
    (D₁ : ι₁ → β₁) (i₁ i₁' : ι₁)
    (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁'))
    (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n (nextIdx (D₁ i₁)))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map
        (encPair encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map
        (encPair encBits encBits)) :=
  palette2_adaptivePrivate_of_correctOn P₁ P₂ nextIdx (h₁.isCorrectOn D₁) hpriv₁ hpriv₂
    i₁ i₁' hppt₁ hppt₂

/-- **Asymptotic two-hop adaptive privacy under negligible statistical error**: if `P₁` is
`δ₁`-statistically correct on `D₁` with `Negligible δ₁`, both hops are `IsCompPrivate`, and the
simulated query samplers are uniform strict-PPT, the framed two-hop server views are
`ComputationallyIndistinguishable`. -/
theorem palette2_adaptivePrivate_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (hδ₁ : Negligible δ₁)
    (hpriv₁ : P₁.IsCompPrivate) (hpriv₂ : P₂.IsCompPrivate) (i₁ i₁' : ι₁)
    (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁'))
    (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n (nextIdx (D₁ i₁)))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map
        (encPair encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map
        (encPair encBits encBits)) := by
  intro D hD
  let Dhop1 : Distinguisher := fun n q₁ =>
    twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) (fun p => D n (encPair encBits encBits p)) n q₁
  let Dhop2 : Distinguisher := fun n q₂ =>
    twoHopHop2Dist P₁ i₁' (fun p => D n (encPair encBits encBits p)) n q₂
  have hDhop1 : IsPPT encBool Dhop1 := by
    change IsPPT encBool fun n q₁ => do
      let q₂ ← P₂.serverQuery n (nextIdx (D₁ i₁))
      D n (encPair encBits encBits (q₁, q₂))
    ppt
  have hDhop2 : IsPPT encBool Dhop2 := by
    change IsPPT encBool fun n q₂ => do
      let q₁ ← P₁.serverQuery n i₁'
      D n (encPair encBits encBits (q₁, q₂))
    ppt
  have hneg₁ := hpriv₁ i₁ i₁' Dhop1 hDhop1
  have hneg₂ := hpriv₂ (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) Dhop2 hDhop2
  refine negligible_of_le (((hneg₁.add hneg₂).add hδ₁).add hδ₁) fun n => ?_
  have hle := palette2_adaptive_advantage_le_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁ i₁'
    (fun p => D n (encPair encBits encBits p))
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    ProbComp.eval_bind, Function.comp_def, Dhop1, Dhop2, Pi.add_apply] using hle

/-! #### Specialization to Two-Hop `PartitionedCPIR` (Palette²) -/

section PartitionedTwoHop

variable {P₁ P₂ : ℕ} {ι₁ : Fin P₁ → Type} {ι₂ : Fin P₂ → Type} {β₁ β₂ : Type}

/-- Exact two-hop correctness for Palette² (`S₁.toSingleServerCPIR` followed by
`S₂.toSingleServerCPIR`) on partitioned databases `D₁, D₂`. -/
theorem palette2_partitioned_twoHopRun_correct (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect) (h₂ : ∀ c, (S₂.proto c).IsCorrect)
    (n : ℕ) (D₁ : PartitionedDB P₁ ι₁ β₁) (D₂ : PartitionedDB P₂ ι₂ β₂)
    (i₁ : (c : Fin P₁) → ι₁ c) :
    ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx n
        D₁.toBatchFn D₂.toBatchFn i₁) =
      PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c)) :=
  twoHopRun_correct_on S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁) (isCorrectOn_toSingleServerCPIR S₂ h₂ D₂) n i₁

/-- Concrete sum-of-slots adaptive advantage bound for two-hop `PartitionedCPIR` (Palette²). -/
theorem palette2_partitioned_adaptive_advantage_le_sum (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect) (n : ℕ) (D₁ : PartitionedDB P₁ ι₁ β₁)
    (i₁ i₁' : (c : Fin P₁) → ι₁ c) (D : List Bool × List Bool → Experiment) :
    let i₂ := nextIdx (D₁.toBatchFn i₁)
    let i₂' := nextIdx (D₁.toBatchFn i₁')
    let Dhop1 : ((c : Fin P₁) → List Bool) → Experiment :=
      fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR i₂ D n (encodeWordVec qs₁)
    let Dhop2 : ((c : Fin P₂) → List Bool) → Experiment :=
      fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encodeWordVec qs₂)
    Game.advantage
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁ >>= D))
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁' >>= D)) ≤
      (∑ c : Fin P₁,
        Game.advantage
          (ProbComp.eval ((S₁.proto c).serverQuery n (i₁ c) >>=
            slotDistinguisher S₁ i₁ i₁' Dhop1 n c))
          (ProbComp.eval ((S₁.proto c).serverQuery n (i₁' c) >>=
            slotDistinguisher S₁ i₁ i₁' Dhop1 n c))) +
      (∑ c : Fin P₂,
        Game.advantage
          (ProbComp.eval ((S₂.proto c).serverQuery n (i₂ c) >>=
            slotDistinguisher S₂ i₂ i₂' Dhop2 n c))
          (ProbComp.eval ((S₂.proto c).serverQuery n (i₂' c) >>=
            slotDistinguisher S₂ i₂ i₂' Dhop2 n c))) := by
  dsimp only
  have hmain := palette2_adaptive_advantage_le_of_correctOn
    S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁) n i₁ i₁' D
  refine hmain.trans (add_le_add ?_ ?_)
  · have hq₁ : ∀ i,
        ProbComp.eval (S₁.toSingleServerCPIR.serverQuery n i >>=
            twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n) =
          ProbComp.eval (batchServerQuery S₁ n i >>=
            fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n
              (encodeWordVec qs₁)) := fun i => by
      simp only [ProbComp.eval_bind, eval_serverQuery_toSingleServerCPIR, batchServerQueryWord,
        encodeWordVec, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rw [hq₁ i₁, hq₁ i₁']
    exact partitionedCPIR_parallel_advantage_le_sum S₁ i₁ i₁' n _
  · have hq₂ : ∀ j,
        ProbComp.eval (S₂.toSingleServerCPIR.serverQuery n j >>=
            twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n) =
          ProbComp.eval (batchServerQuery S₂ n j >>=
            fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encodeWordVec qs₂)) :=
      fun j => by
        simp only [ProbComp.eval_bind, eval_serverQuery_toSingleServerCPIR, batchServerQueryWord,
          encodeWordVec, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rw [hq₂ _, hq₂ _]
    exact partitionedCPIR_parallel_advantage_le_sum S₂
      (nextIdx (D₁.toBatchFn i₁)) (nextIdx (D₁.toBatchFn i₁')) n _

/-- **Concrete `P₁ * ε₁ + P₂ * ε₂` adaptive advantage bound for Palette²**
(`palette2_partitioned_adaptive_advantage_le`): if every hop-1 slot has advantage `≤ ε₁` and every
hop-2 slot has advantage `≤ ε₂`, the two-hop partitioned adaptive advantage is at most
`P₁ * ε₁ + P₂ * ε₂`. -/
theorem palette2_partitioned_adaptive_advantage_le (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect) (n : ℕ) (D₁ : PartitionedDB P₁ ι₁ β₁)
    (i₁ i₁' : (c : Fin P₁) → ι₁ c) (D : List Bool × List Bool → Experiment) {ε₁ ε₂ : ℝ≥0}
    (hslot₁ : ∀ c : Fin P₁,
      Game.advantage
        (ProbComp.eval ((S₁.proto c).serverQuery n (i₁ c) >>=
          slotDistinguisher S₁ i₁ i₁'
            (fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n
              (encodeWordVec qs₁)) n c))
        (ProbComp.eval ((S₁.proto c).serverQuery n (i₁' c) >>=
          slotDistinguisher S₁ i₁ i₁'
            (fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n
              (encodeWordVec qs₁)) n c)) ≤ ε₁)
    (hslot₂ : ∀ c : Fin P₂,
      Game.advantage
        (ProbComp.eval ((S₂.proto c).serverQuery n (nextIdx (D₁.toBatchFn i₁) c) >>=
          slotDistinguisher S₂ (nextIdx (D₁.toBatchFn i₁)) (nextIdx (D₁.toBatchFn i₁'))
            (fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encodeWordVec qs₂)) n c))
        (ProbComp.eval ((S₂.proto c).serverQuery n (nextIdx (D₁.toBatchFn i₁') c) >>=
          slotDistinguisher S₂ (nextIdx (D₁.toBatchFn i₁)) (nextIdx (D₁.toBatchFn i₁'))
            (fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encodeWordVec qs₂)) n c)) ≤
        ε₂) :
    Game.advantage
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁ >>= D))
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁' >>= D)) ≤
      P₁ * ε₁ + P₂ * ε₂ := by
  refine (palette2_partitioned_adaptive_advantage_le_sum S₁ S₂ nextIdx h₁ n D₁ i₁ i₁' D).trans ?_
  exact add_le_add
    (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun c _ => hslot₁ c)
    (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun c _ => hslot₂ c)

/-- **Asymptotic uniform strict-PPT adaptive privacy for two-hop `PartitionedCPIR` (Palette²)**
(`palette2_partitioned_adaptivePrivate`). -/
theorem palette2_partitioned_adaptivePrivate (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect)
    (hpriv₁ : ∀ c, (S₁.proto c).IsCompPrivate)
    (hpriv₂ : ∀ c, (S₂.proto c).IsCompPrivate)
    (hppt₁ : ∀ c i, IsPPTOn encUnary encBits (fun n => (S₁.proto c).serverQuery n i))
    (hppt₂ : ∀ c i, IsPPTOn encUnary encBits (fun n => (S₂.proto c).serverQuery n i))
    (D₁ : PartitionedDB P₁ ι₁ β₁) (i₁ i₁' : (c : Fin P₁) → ι₁ c) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
        nextIdx n D₁.toBatchFn i₁)).map (encPair encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
        nextIdx n D₁.toBatchFn i₁')).map (encPair encBits encBits)) :=
  palette2_adaptivePrivate_of_correctOn S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁)
    (isCompPrivate_toSingleServerCPIR S₁ hpriv₁ hppt₁)
    (isCompPrivate_toSingleServerCPIR S₂ hpriv₂ hppt₂)
    i₁ i₁'
    ((isPPTOn_batchServerQueryWord S₁ i₁' fun c => hppt₁ c (i₁' c)).congr fun n =>
      (eval_serverQuery_toSingleServerCPIR S₁ n i₁').symm)
    ((isPPTOn_batchServerQueryWord S₂ (nextIdx (D₁.toBatchFn i₁)) fun c =>
        hppt₂ c (nextIdx (D₁.toBatchFn i₁) c)).congr fun n =>
      (eval_serverQuery_toSingleServerCPIR S₂ n (nextIdx (D₁.toBatchFn i₁))).symm)

end PartitionedTwoHop

end Layer3

/-! ### 2. Layer 4: Concrete `lweBlockMatrixCPIR` (SimplePIR) Instantiation & Cuckoo Contrast -/

section Layer4

/-- Concrete `P`-color partitioned batch cPIR scheme instantiated with stateless
`lweBlockMatrixCPIR` (SimplePIR) on per-color `r c × col c` matrices of `B`-bit blocks
(`Fin (2 ^ B)`). -/
@[expose] noncomputable def lwePartitionedCPIR {P : ℕ} (n w η : ℕ → ℕ)
    (r col : Fin P → ℕ) (B : ℕ) :
    PartitionedCPIR P (fun c => Fin (r c) × Fin (col c)) (Fin (2 ^ B)) where
  proto c := lweBlockMatrixCPIR n w η (r c) (col c) B

/-- Uniform strict-PPT server query sampling for `lweBlockMatrixCPIR` at any fixed index `idx`,
realized via `LWE.keyGenSerialized` and `addScaleToCol0`. -/
theorem isPPTOn_serverQuery_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) (idx : Fin r × Fin c) :
    IsPPTOn encUnary encBits (fun κ => (lweBlockMatrixCPIR n w η r c B).serverQuery κ idx) := by
  let sampler : ℕ → ProbComp (List Bool) := fun κ => do
    let keys ← LWE.keyGenSerialized (n κ) c (w κ) (η κ)
    return addScaleToCol0 (n κ) c (w κ) B idx.2.val keys.1
  have hkey : IsPPTOn encUnary (encPair encBits encBits)
      (fun κ => LWE.keyGenSerialized (n κ) c (w κ) (η κ)) :=
    LWE.isPPTOn_keyGenSerialized hn (ComputableInPolyTime.const c) hw hη
  have hpost : ComputableInPolyTime
      (fun q : ℕ × (List Bool × List Bool) =>
        addScaleToCol0 (n q.1) c (w q.1) B idx.2.val q.2.1)
      (encPair encUnary (encPair encBits encBits)) encBits := by
    let E := encPair encUnary (encPair encBits encBits)
    have hq := ComputableInPolyTime.id' (encIn := E)
    exact computableInPolyTime_addScaleToCol0 (hn.comp hq.fst') (ComputableInPolyTime.const c)
      (hw.comp hq.fst') (ComputableInPolyTime.const B) (ComputableInPolyTime.const idx.2.val)
      hq.snd'.fst'
  have hsampler : IsPPTOn encUnary encBits sampler := by
    dsimp only [sampler]
    ppt
  refine hsampler.congr fun κ => ?_
  symm
  rw [SingleServerCPIR.serverQuery, ProbComp.eval_map,
    eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized]
  simp only [sampler, pmf_norm]

/-- **Zero-error correctness of `lwePartitionedCPIR`**: whenever each color's column count satisfies
the deterministic centered-binomial noise margin, `batchRun` always retrieves the exact `P`-tuple
of `B`-bit blocks. -/
theorem isCorrect_lwePartitionedCPIR {P : ℕ} {n w η : ℕ → ℕ} {r col : Fin P → ℕ} {B : ℕ}
    (h : ∀ c κ, B < w κ ∧ 2 ^ (B + 1) * (col c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    ∀ κ D idx,
      ProbComp.eval (batchRun (lwePartitionedCPIR n w η r col B) κ D idx) =
        PMF.pure (fun c => D c (idx c)) :=
  isCorrect_partitionedCPIR (lwePartitionedCPIR n w η r col B) fun c =>
    isCorrect_lweBlockMatrixCPIR (h c)

/-- **Uniform strict-PPT parallel privacy of `lwePartitionedCPIR`** under per-color `DecisionLWE`
with `col c` samples and unary-polynomial-time `n, w, η`. -/
theorem isCompPrivate_lwePartitionedCPIR {P : ℕ} {n w η : ℕ → ℕ} {r col : Fin P → ℕ} {B : ℕ}
    (hLWE : ∀ c : Fin P, DecisionLWE n (fun _ => col c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (idx₀ idx₁ : (c : Fin P) → Fin (r c) × Fin (col c)) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (batchServerQueryWord (lwePartitionedCPIR n w η r col B) κ idx₀))
      (fun κ => ProbComp.eval (batchServerQueryWord (lwePartitionedCPIR n w η r col B) κ idx₁)) :=
  isCompPrivate_partitionedCPIR (lwePartitionedCPIR n w η r col B)
    (fun c => isCompPrivate_lweBlockMatrixCPIR (hLWE c) hn hw) idx₀ idx₁
    (fun c => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη (idx₀ c))
    (fun c => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη (idx₁ c))

/-- **Exact additive communication bound for `lwePartitionedCPIR`**: across all `P` colors, total
unframed query plus answer length is at most `∑ c, (col c + r c) * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lwePartitionedCPIR {P : ℕ} (n w η : ℕ → ℕ) (r col : Fin P → ℕ) (B : ℕ)
    (κ : ℕ) (D : PartitionedDB P (fun c => Fin (r c) × Fin (col c)) (Fin (2 ^ B)))
    (idx : (c : Fin P) → Fin (r c) × Fin (col c)) (st qs : (c : Fin P) → List Bool)
    (hsupp : (st, qs) ∈ (ProbComp.eval
      (batchQuery (lwePartitionedCPIR n w η r col B) κ idx)).support) :
    ∑ c : Fin P,
        ((qs c).length + (batchAnswer (lwePartitionedCPIR n w η r col B) κ D qs c).length) ≤
      ∑ c : Fin P, (col c + r c) * (n κ + 1) * w κ :=
  hasCommBound_partitionedCPIR (lwePartitionedCPIR n w η r col B)
    (fun c => hasCommBound_lweBlockMatrixCPIR n w η (r c) (col c) B) κ D idx st qs hsupp

/-- **End-to-end Palette² theorem for two-hop `lwePartitionedCPIR`**
(`lwePalette2_correct_private`): simultaneously establishes exact zero-error two-hop adaptive
retrieval and uniform strict-PPT adaptive server-view privacy from `DecisionLWE`. -/
theorem lwePalette2_correct_private {P₁ P₂ : ℕ} {n w η : ℕ → ℕ}
    {r₁ col₁ : Fin P₁ → ℕ} {r₂ col₂ : Fin P₂ → ℕ} {B₁ B₂ : ℕ}
    (nextIdx : (Fin P₁ → Fin (2 ^ B₁)) → (c : Fin P₂) → Fin (r₂ c) × Fin (col₂ c))
    (hcorr₁ : ∀ c κ, B₁ < w κ ∧ 2 ^ (B₁ + 1) * (col₁ c * (2 ^ B₁ - 1) * η κ) < 2 ^ w κ)
    (hcorr₂ : ∀ c κ, B₂ < w κ ∧ 2 ^ (B₂ + 1) * (col₂ c * (2 ^ B₂ - 1) * η κ) < 2 ^ w κ)
    (hLWE₁ : ∀ c : Fin P₁, DecisionLWE n (fun _ => col₁ c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hLWE₂ : ∀ c : Fin P₂, DecisionLWE n (fun _ => col₂ c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) :
    let S₁ := lwePartitionedCPIR n w η r₁ col₁ B₁
    let S₂ := lwePartitionedCPIR n w η r₂ col₂ B₂
    (∀ (κ : ℕ)
      (D₁ : PartitionedDB P₁ (fun c => Fin (r₁ c) × Fin (col₁ c)) (Fin (2 ^ B₁)))
      (D₂ : PartitionedDB P₂ (fun c => Fin (r₂ c) × Fin (col₂ c)) (Fin (2 ^ B₂)))
      (i₁ : (c : Fin P₁) → Fin (r₁ c) × Fin (col₁ c)),
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (r₁ c) × Fin (col₁ c)) (Fin (2 ^ B₁)))
      (i₁ i₁' : (c : Fin P₁) → Fin (r₁ c) × Fin (col₁ c)),
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encPair encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encPair encBits encBits))) :=
  ⟨fun κ D₁ D₂ i₁ =>
      palette2_partitioned_twoHopRun_correct (lwePartitionedCPIR n w η r₁ col₁ B₁)
        (lwePartitionedCPIR n w η r₂ col₂ B₂) nextIdx
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₁ c))
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₂ c)) κ D₁ D₂ i₁,
    fun D₁ i₁ i₁' =>
      palette2_partitioned_adaptivePrivate (lwePartitionedCPIR n w η r₁ col₁ B₁)
        (lwePartitionedCPIR n w η r₂ col₂ B₂) nextIdx
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₁ c))
        (fun c => isCompPrivate_lweBlockMatrixCPIR (hLWE₁ c) hn hw)
        (fun c => isCompPrivate_lweBlockMatrixCPIR (hLWE₂ c) hn hw)
        (fun _ i => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη i)
        (fun _ i => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη i)
        D₁ i₁ i₁'⟩

/-! #### Deterministic Zero-Failure / 1-Scan Contrast vs. `k`-Hash Cuckoo Batching -/

/-- Exact probability that `batchRun` fails to output the target tuple `fun c => D c (idx c)`. -/
@[expose] noncomputable def batchFailureProb {P : ℕ} {ι : Fin P → Type} {β : Type}
    (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) : ℝ≥0∞ :=
  (ProbComp.eval (batchRun S n D idx)).toOuterMeasure {fun c => D c (idx c)}ᶜ

/-- Every perfectly correct `PartitionedCPIR` scheme has exact zero batch failure probability (zero
placement failure and zero decoding error). -/
theorem batchFailureProb_eq_zero_of_isCorrect {P : ℕ} {ι : Fin P → Type} {β : Type}
    (S : PartitionedCPIR P ι β) (h : ∀ c, (S.proto c).IsCorrect)
    (n : ℕ) (D : PartitionedDB P ι β) (idx : (c : Fin P) → ι c) :
    batchFailureProb S n D idx = 0 := by
  unfold batchFailureProb
  rw [isCorrect_partitionedCPIR S h n D idx, PMF.toOuterMeasure_pure_apply]
  simp

/-- Total server database entries scanned by naive `k`-hash Cuckoo replication batch PIR on a
`K`-item database (each item replicated across `k` hash buckets). -/
@[expose] def cuckooReplicationWork (k K : ℕ) : ℕ := k * K

/-- Explicit bin-size arithmetic form: any partition `m : Fin P → ℕ` summing to `K ≥ 1` has
strictly smaller total scan work than `k`-hash Cuckoo replication `k * K` for all `k ≥ 2`. -/
theorem sum_partition_lt_cuckoo_work {P k K : ℕ} {m : Fin P → ℕ}
    (hsum : ∑ c : Fin P, m c = K) (hk : 2 ≤ k) (hK : 1 ≤ K) :
    ∑ c : Fin P, m c < cuckooReplicationWork k K := by
  rw [hsum, cuckooReplicationWork]
  nlinarith

/-- **Partitioned batch cPIR beats `k`-hash Cuckoo replication (`partitionedCPIR_beats_cuckoo_work`)
**: for any `k ≥ 2` and nonempty finite key space `K` partitioned along `color : K → Fin P`, any
perfectly correct `PartitionedCPIR` over `colorFiber color` scans exactly `|K|` total entries
(strictly `k×` fewer than `cuckooReplicationWork k |K| = k * |K|`) with exact zero placement /
retrieval failure probability. -/
theorem partitionedCPIR_beats_cuckoo_work {K β : Type} [Fintype K] {P k : ℕ}
    (hk : 2 ≤ k) (hK : 1 ≤ Fintype.card K) (color : K → Fin P)
    (S : PartitionedCPIR P (colorFiber color) β) (hcorr : ∀ c, (S.proto c).IsCorrect) :
    (∑ c : Fin P, Fintype.card (colorFiber color c) = Fintype.card K) ∧
      (cuckooReplicationWork k (Fintype.card K) =
        k * ∑ c : Fin P, Fintype.card (colorFiber color c)) ∧
      (∑ c : Fin P, Fintype.card (colorFiber color c) <
        cuckooReplicationWork k (Fintype.card K)) ∧
      (∀ n (D : K → β) idx, batchFailureProb S n (partitionDB color D) idx = 0) := by
  have hscan : ∑ c : Fin P, Fintype.card (colorFiber color c) = Fintype.card K :=
    partitionedDB_oneScan_work_eq color
  refine ⟨hscan, by rw [hscan, cuckooReplicationWork], ?_, ?_⟩
  · exact sum_partition_lt_cuckoo_work hscan hk hK
  · intro n D idx
    exact batchFailureProb_eq_zero_of_isCorrect S hcorr n (partitionDB color D) idx

end Layer4

/-! ### 3. Unconditional Non-Vacuity Witnesses -/

/-- Concrete 3-color (`P = 3`) `lwePartitionedCPIR` witness on a 12-block database
(`r = ![2, 2, 2]`, `col = ![2, 2, 2]`, `n = 2`, `w = 8`, `η = 1`, `B = 1`):
jointly witnesses:
1. `isCorrect_lwePartitionedCPIR` (`2 ^ 2 * (2 * 1 * 1) = 8 < 256 = 2 ^ 8`),
2. exact 1-scan work `4 + 4 + 4 = 12 < 3 * 12 = 36` (3× fewer DB items than 3-hash Cuckoo),
3. exact zero batch failure probability,
4. exact additive wire bound `3 * ((2 + 2) * (2 + 1) * 8) = 288`,
5. exact 2-hop adaptive recovery via `palette2_partitioned_twoHopRun_correct`, and
6. direct plain `twoHopRun_correct` on `lweBlockMatrixCPIR`. -/
example
    (D₁ D₂ : PartitionedDB 3 (fun c : Fin 3 =>
      Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c)) (Fin (2 ^ 1)))
    (i₁ : (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (nextIdx : (Fin 3 → Fin (2 ^ 1)) →
      (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (flatD₁ flatD₂ : Fin 2 × Fin 2 → Fin (2 ^ 1)) (fi₁ : Fin 2 × Fin 2)
    (flatNext : Fin (2 ^ 1) → Fin 2 × Fin 2) (κ : ℕ) :
    let r : Fin 3 → ℕ := ![2, 2, 2]
    let col : Fin 3 → ℕ := ![2, 2, 2]
    let S := lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
    let P := lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
    let color : Fin 12 → Fin 3 := fun x => ⟨x.val / 4, by omega⟩
    (ProbComp.eval (batchRun S κ D₁ i₁) = PMF.pure (fun c => D₁ c (i₁ c))) ∧
      (∑ c : Fin 3, r c * col c = 12) ∧
      (∑ c : Fin 3, r c * col c < cuckooReplicationWork 3 12) ∧
      (∑ c : Fin 3, Fintype.card (colorFiber color c) = 12) ∧
      (batchFailureProb S κ D₁ i₁ = 0) ∧
      (∑ c : Fin 3, (col c + r c) * (2 + 1) * 8 = 288) ∧
      (ProbComp.eval (twoHopRun S.toSingleServerCPIR S.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
      (ProbComp.eval (twoHopRun P P flatNext κ flatD₁ flatD₂ fi₁) =
        PMF.pure (flatD₂ (flatNext (flatD₁ fi₁)))) := by
  intro r col S P color
  have hmargin : ∀ c : Fin 3, ∀ m : ℕ,
      1 < 8 ∧ 2 ^ (1 + 1) * (col c * (2 ^ 1 - 1) * 1) < 2 ^ 8 := fun c _ => by
    fin_cases c <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCorrect_lwePartitionedCPIR hmargin κ D₁ i₁
  · decide
  · exact sum_partition_lt_cuckoo_work (m := fun c => r c * col c) (by decide) (by decide)
      (by decide)
  · simpa [Fintype.card_fin] using partitionedDB_oneScan_work_eq color
  · exact batchFailureProb_eq_zero_of_isCorrect S
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ i₁
  · decide
  · exact palette2_partitioned_twoHopRun_correct S S nextIdx
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c))
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ D₂ i₁
  · exact twoHopRun_correct P P flatNext
      (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩)
      (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩) κ flatD₁ flatD₂ fi₁

/-- Concrete `partitionedCPIR_beats_cuckoo_work` witness on `Fin 12` partitioned into 3 equal
4-item color fibers against 3-hash Cuckoo replication (`12 < 36`, exact failure probability `0`). -/
example (D : Fin 12 → Fin (2 ^ 1))
    (idx : (c : Fin 3) → colorFiber (fun x : Fin 12 => (⟨x.val / 4, by omega⟩ : Fin 3)) c)
    (κ : ℕ) :
    let color : Fin 12 → Fin 3 := fun x => ⟨x.val / 4, by omega⟩
    let S : PartitionedCPIR 3 (colorFiber color) (Fin (2 ^ 1)) :=
      { proto := fun c =>
          (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1).comap
            (fun x => (⟨(x.1.val % 4) / 2, by omega⟩, ⟨(x.1.val % 4) % 2, by omega⟩))
            (fun tbl p => tbl ⟨⟨c.val * 4 + p.1.val * 2 + p.2.val, by omega⟩, by
              apply Fin.ext; dsimp only [color]; omega⟩)
            id }
    (∑ c : Fin 3, Fintype.card (colorFiber color c) = 12) ∧
      (∑ c : Fin 3, Fintype.card (colorFiber color c) < cuckooReplicationWork 3 12) ∧
      (batchFailureProb S κ (partitionDB color D) idx = 0) := by
  intro color S
  have hcorr : ∀ c : Fin 3, (S.proto c).IsCorrect := fun c =>
    (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩).comap fun tbl x => by
      refine congrArg tbl (Subtype.ext (Fin.ext ?_))
      have hx : x.1.val / 4 = c.val := congrArg Fin.val x.2
      dsimp only
      omega
  have hbeat := partitionedCPIR_beats_cuckoo_work (k := 3) (by decide)
    (by simp [Fintype.card_fin]) color S hcorr
  simpa [Fintype.card_fin] using ⟨hbeat.1, hbeat.2.2.1, hbeat.2.2.2 κ D idx⟩

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
