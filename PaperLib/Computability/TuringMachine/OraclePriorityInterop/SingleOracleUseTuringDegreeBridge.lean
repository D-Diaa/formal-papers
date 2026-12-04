module

public import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import PaperLib.Computability.TuringDegree.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Computability.Priority.Injury.Basic
public import TauCeti.Computability.SingleOracle.Agreement
public import TauCeti.Computability.SingleOracle.Stage

import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringDegree
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Option.Basic
import Mathlib.Data.PFun
import Mathlib.Data.Part
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.WithBot
import Mathlib.Tactic.Push
import TauCeti.Computability.Approximation.Limit
import TauCeti.Computability.Approximation.Modulus
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Enumeration.Converges
import TauCeti.Computability.Enumeration.Stage
import TauCeti.Computability.Join
import TauCeti.Computability.Priority.Agreement.Basic
import TauCeti.Computability.Priority.Agreement.Stabilization
import TauCeti.Computability.Priority.Preservation
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Limit
import TauCeti.Computability.TuringDegree
import TauCeti.Data.PFun.Basic

/-!
# Single-Oracle Use Principles, Priority Stabilization, and Turing-Degree Bridges

This module bridges three components of the computability stack under standard Lean axioms:
single-oracle bounded evaluation and stage-use semantics (`TauCeti.Oracle.Single.Code`),
finite-injury priority agreement and restraint bookkeeping (`TauCeti.Priority`), and the
upper semilattice of partial and total Turing degrees (`TuringDegree`).

## Main results

- **Bounded-stage oracle use principles**:
  - `Computability.OraclePriorityInterop.evaln_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.evaln_eq_of_isSome_stageUse`,
    `Computability.OraclePriorityInterop.agreesAt_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.stageUse_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.evalHalt_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.evalUse_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.eval_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.evalStage_eq_of_agreesAt_stageUse`,
    `Computability.OraclePriorityInterop.evaln_setAnswers_eq_of_mem_iff_lt_stageUse`,
    `Computability.OraclePriorityInterop.evaln_eq_of_zero_stageUse`, and
    `Computability.OraclePriorityInterop.agreesAt_iff_evalHalt_mem`:
    agreement of oracle answer tables below `stageUse` preserves bounded runs, normalized stage
    runs, unbounded halting records, partial use functionals, and agreement predicates.
- **Single-oracle code reductions and Turing degrees**:
  - `Computability.OraclePriorityInterop.oracleComputable_implies_turingDegree_le`,
    `Computability.OraclePriorityInterop.codeEval_set_implies_turingDegree_le`,
    `Computability.OraclePriorityInterop.codeEval_fun_implies_turingDegree_le`,
    `Computability.OraclePriorityInterop.turingDegree_ofPFun_le_iff_exists_code`,
    `Computability.OraclePriorityInterop.turingDegree_ofSet_le_iff_exists_code`,
    `Computability.OraclePriorityInterop.turingDegree_ofPFun_le_sup_of_codes`,
    `Computability.OraclePriorityInterop.turingDegree_ofSet_sup_le_of_codes`,
    `Computability.OraclePriorityInterop.turingDegree_ofSet_le_ofSet_of_forall_agreesAt`,
    `Computability.OraclePriorityInterop.turingDegree_ofPFun_eq_bot_of_use_zero`, and
    `Computability.OraclePriorityInterop.turingDegree_ofSet_eq_bot_of_queryFree`:
    soundness and completeness of single-oracle code evaluation for `TuringDegree` inequalities,
    suprema, and the computable degree `⊥`.
- **Restraint-guarded agreement monotonicity and finite-injury stabilization**:
  - `Computability.OraclePriorityInterop.agreementLength_mono_in_restraint`,
    `Computability.OraclePriorityInterop.agreementRestraint_mono_in_restraint`,
    `Computability.OraclePriorityInterop.agreementLength_mono_of_injuriesAt_eq_empty_Ico`,
    `Computability.OraclePriorityInterop.eventually_le_agreementLength_of_frequently_le`,
    `Computability.OraclePriorityInterop.liminf_agreementLength_eq_limsup_agreementLength`,
    `Computability.OraclePriorityInterop.eval_stageLimit_eq_of_unbounded_agreementLength`,
    `Computability.OraclePriorityInterop.unbounded_agreementLength_implies_turingDegree_le`,
    `Computability.OraclePriorityInterop.unbounded_agreementLength_implies_turingDegree_eq_bot`,
    and `Computability.OraclePriorityInterop.eventually_agreementLength_eq_of_not_turingDegree_le`:
    preservation of agreement lengths and restraints on injury-free intervals, collapse of
    `liminf` and `limsup` under finite injury, Turing-degree translation of unbounded agreement,
    and stabilization under non-reducibility.
- **Concrete non-vacuity and sharpness witnesses**:
  - `Computability.OraclePriorityInterop.oracleCode_stageUse_witness`,
    `Computability.OraclePriorityInterop.succCode_zero_stageUse_witness`,
    `Computability.OraclePriorityInterop.turingDegree_ofSet_sup_reduction_witness`, and
    `Computability.OraclePriorityInterop.finiteInjury_agreementLength_stabilization_witness`.
-/

public section

open Filter Set TauCeti.Approximation TauCeti.Enumeration TauCeti.Oracle.Single
open PaperLib.Oracle.Single TauCeti.Priority

namespace Computability.OraclePriorityInterop

/-! ### Bounded-Stage Oracle Use Principle -/

/-- If a bounded stage evaluation succeeds, enlarging fuel and agreeing on `Set.Iio` of its
`stageUse` preserves the exact halting result (`output` and `use`). -/
theorem evaln_eq_of_isSome_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {x : ℕ}
    (hsome : (Code.evaln σ k c x).isSome) (hk : k ≤ k')
    (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) :
    Code.evaln τ k' c x = Code.evaln σ k c x := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hsome
  have huse : Set.EqOn σ τ (Set.Iio d.use) := by
    simpa only [Code.stageUse_eq_of_evaln_eq_some hd] using hστ
  rw [hd]
  exact Code.evaln_mono hk (Code.evaln_eq_some_of_eqOn hd huse)

/-- **Bounded-stage oracle use principle.** If `Code.AgreesAt σ k c g x`, `k ≤ k'`, and
`Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))`, then `Code.evaln τ k' c x = Code.evaln σ k c x`.
-/
theorem evaln_eq_of_agreesAt_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {g : ℕ → ℕ}
    {x : ℕ} (hagree : Code.AgreesAt σ k c g x) (hk : k ≤ k')
    (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) :
    Code.evaln τ k' c x = Code.evaln σ k c x := by
  obtain ⟨d, hd, _⟩ := Code.agreesAt_iff.1 hagree
  exact evaln_eq_of_isSome_stageUse (Option.isSome_iff_exists.2 ⟨d, hd⟩) hk hστ

/-- Agreement at `x` persists across fuel increase, target agreement at `x`, and oracle agreement
below `stageUse`. -/
theorem agreesAt_of_agreesAt_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {g g' : ℕ → ℕ}
    {x : ℕ} (hagree : Code.AgreesAt σ k c g x) (hk : k ≤ k')
    (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) (hg : g' x = g x) :
    Code.AgreesAt τ k' c g' x := by
  obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 hagree
  refine Code.agreesAt_iff.2 ⟨d, ?_, hdx.trans hg.symm⟩
  rw [evaln_eq_of_agreesAt_stageUse hagree hk hστ, hd]

/-- Stage use is invariant across fuel increase and oracle agreement below `stageUse` whenever
agreement holds at `x`. -/
theorem stageUse_eq_of_agreesAt_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {g : ℕ → ℕ}
    {x : ℕ} (hagree : Code.AgreesAt σ k c g x) (hk : k ≤ k')
    (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) :
    Code.stageUse τ k' c x = Code.stageUse σ k c x :=
  Code.stageUse_congr (evaln_eq_of_agreesAt_stageUse hagree hk hστ)

/-- Unbounded halting evaluation `Code.evalHalt` is preserved under oracle agreement below the
bounded `stageUse` of an agreeing run. -/
theorem evalHalt_eq_of_agreesAt_stageUse {O₁ O₂ : ℕ →. ℕ} {k : ℕ} {c : Code} {g : ℕ → ℕ} {x : ℕ}
    (hagree : Code.AgreesAt (Code.partAnswers O₁) k c g x)
    (hO : Set.EqOn O₁ O₂ (Set.Iio (Code.stageUse (Code.partAnswers O₁) k c x))) :
    Code.evalHalt O₂ c x = Code.evalHalt O₁ c x := by
  obtain ⟨d, hd, _⟩ := Code.agreesAt_iff.1 hagree
  have hd₁ : d ∈ Code.evalHalt O₁ c x := Code.mem_evalHalt_iff.2 ⟨k, hd⟩
  have huse : Set.EqOn O₁ O₂ (Set.Iio d.use) := by
    simpa only [Code.stageUse_eq_of_evaln_eq_some hd] using hO
  have hd₂ : d ∈ Code.evalHalt O₂ c x := Code.mem_evalHalt_of_eqOn hd₁ huse
  rw [Part.eq_some_iff.2 hd₂, Part.eq_some_iff.2 hd₁]

/-- Unbounded query use `Code.evalUse` is preserved under oracle agreement below the bounded
`stageUse` of an agreeing run. -/
theorem evalUse_eq_of_agreesAt_stageUse {O₁ O₂ : ℕ →. ℕ} {k : ℕ} {c : Code} {g : ℕ → ℕ} {x : ℕ}
    (hagree : Code.AgreesAt (Code.partAnswers O₁) k c g x)
    (hO : Set.EqOn O₁ O₂ (Set.Iio (Code.stageUse (Code.partAnswers O₁) k c x))) :
    Code.evalUse O₂ c x = Code.evalUse O₁ c x := by
  simp only [Code.evalUse_def, evalHalt_eq_of_agreesAt_stageUse hagree hO]

/-- Unbounded evaluation `Code.eval` is preserved under oracle agreement below the bounded
`stageUse` of an agreeing run. -/
theorem eval_eq_of_agreesAt_stageUse {O₁ O₂ : ℕ →. ℕ} {k : ℕ} {c : Code} {g : ℕ → ℕ} {x : ℕ}
    (hagree : Code.AgreesAt (Code.partAnswers O₁) k c g x)
    (hO : Set.EqOn O₁ O₂ (Set.Iio (Code.stageUse (Code.partAnswers O₁) k c x))) :
    Code.eval O₂ c x = Code.eval O₁ c x := by
  rw [← Code.map_output_evalHalt O₂ c x, ← Code.map_output_evalHalt O₁ c x,
    evalHalt_eq_of_agreesAt_stageUse hagree hO]

/-- An agreeing bounded run against answer table `σ` determines the unbounded evaluation `Code.eval`
relative to any partial oracle `O` extending `σ` below `stageUse`. -/
theorem eval_eq_some_of_agreesAt_stageUse {σ : ℕ → Option ℕ} {O : ℕ →. ℕ} {k : ℕ} {c : Code}
    {g : ℕ → ℕ} {x : ℕ} (hagree : Code.AgreesAt σ k c g x)
    (hσ : ∀ z < Code.stageUse σ k c x, ∀ y, σ z = some y → y ∈ O z) :
    Code.eval O c x = Part.some (g x) := by
  obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 hagree
  have hmem : d.output ∈ Code.eval O c x :=
    Code.evaln_sound hd fun z hz y hy ↦
      hσ z (by simpa only [Code.stageUse_eq_of_evaln_eq_some hd] using hz) y hy
  exact Part.eq_some_iff.2 (hdx ▸ hmem)

/-- Normalized stage evaluation `Code.evalStage` is preserved when the stage bound increases and the
oracle answers agree below `stageUse`, provided `Code.evalStage σ k c x` already succeeded. -/
theorem evalStage_eq_of_isSome_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {x : ℕ}
    (hstage : (Code.evalStage σ k c x).isSome) (hk : k ≤ k')
    (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) :
    Code.evalStage τ k' c x = Code.evalStage σ k c x := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hstage
  obtain ⟨hc, hn, hout⟩ := Code.evalStage_eq_some_iff.1 hd
  have huse : Set.EqOn σ τ (Set.Iio d.use) := by
    simpa only [Code.stageUse_eq_of_evaln_eq_some hn] using hστ
  rw [hd]
  exact Code.evalStage_eq_some_of_eqOn hd huse hk

/-- Normalized stage evaluation `Code.evalStage` is preserved under `Code.AgreesAt`, stage bounds
`encode c < k` and `g x < k`, fuel monotonicity, and oracle agreement below `stageUse`. -/
theorem evalStage_eq_of_agreesAt_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {g : ℕ → ℕ}
    {x : ℕ} (hagree : Code.AgreesAt σ k c g x) (hc : Encodable.encode c < k) (hg : g x < k)
    (hk : k ≤ k') (hστ : Set.EqOn σ τ (Set.Iio (Code.stageUse σ k c x))) :
    Code.evalStage τ k' c x = Code.evalStage σ k c x := by
  obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 hagree
  have hstage : Code.evalStage σ k c x = some d :=
    Code.evalStage_eq_some_iff.2 ⟨hc, hd, hdx ▸ hg⟩
  exact evalStage_eq_of_isSome_stageUse (Option.isSome_iff_exists.2 ⟨d, hstage⟩) hk hστ

/-- Specialization of the bounded-stage use principle to set oracles `Code.setAnswers`. -/
theorem evaln_setAnswers_eq_of_mem_iff_lt_stageUse {A B : Set ℕ} {k k' : ℕ} {c : Code} {x : ℕ}
    (hsome : (Code.evaln (Code.setAnswers A) k c x).isSome) (hk : k ≤ k')
    (hAB : ∀ z < Code.stageUse (Code.setAnswers A) k c x, z ∈ A ↔ z ∈ B) :
    Code.evaln (Code.setAnswers B) k' c x = Code.evaln (Code.setAnswers A) k c x :=
  evaln_eq_of_isSome_stageUse hsome hk (Code.eqOn_setAnswers_iff.2 fun z hz ↦ hAB z hz)

/-- A successful bounded run with `stageUse = 0` is invariant under arbitrary oracle replacement
and fuel increase. -/
theorem evaln_eq_of_zero_stageUse {σ τ : ℕ → Option ℕ} {k k' : ℕ} {c : Code} {x : ℕ}
    (hsome : (Code.evaln σ k c x).isSome) (hk : k ≤ k') (huse : Code.stageUse σ k c x = 0) :
    Code.evaln τ k' c x = Code.evaln σ k c x :=
  evaln_eq_of_isSome_stageUse hsome hk (by simp [huse])

/-- Existence of a fuel at which `Code.AgreesAt (Code.partAnswers O) k c g x` holds is equivalent
to membership of a halting record with output `g x` in `Code.evalHalt O c x`. -/
theorem agreesAt_iff_evalHalt_mem {O : ℕ →. ℕ} {c : Code} {g : ℕ → ℕ} {x : ℕ} :
    (∃ k, Code.AgreesAt (Code.partAnswers O) k c g x) ↔
      ∃ d ∈ Code.evalHalt O c x, d.output = g x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 hk
    exact ⟨d, Code.mem_evalHalt_iff.2 ⟨k, hd⟩, hdx⟩
  · rintro ⟨d, hd, hdx⟩
    obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hd
    exact ⟨k, Code.agreesAt_iff.2 ⟨d, hk, hdx⟩⟩

/-! ### Single-Oracle Code Translation to `TuringDegree` -/

/-- Sound translation of single-oracle code evaluation to partial-function Turing degrees. -/
theorem oracleComputable_implies_turingDegree_le {f g : ℕ →. ℕ} {c : Code}
    (hc : Code.eval g c = f) : TuringDegree.ofPFun f ≤ TuringDegree.ofPFun g :=
  TuringDegree.ofPFun_le_ofPFun_iff.2 (Code.turingReducible_iff_exists_code.2 ⟨c, hc⟩)

/-- Sound translation of single-oracle code evaluation on set oracles to `TuringDegree.ofSet`. -/
theorem codeEval_set_implies_turingDegree_le {A B : Set ℕ} {c : Code}
    (hc : Code.eval B.oracle c = A.oracle) : TuringDegree.ofSet A ≤ TuringDegree.ofSet B := by
  rw [TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofSet_eq_ofPFun_oracle]
  exact oracleComputable_implies_turingDegree_le hc

/-- Sound translation of single-oracle code evaluation on total functions to `TuringDegree.ofFun`.
-/
theorem codeEval_fun_implies_turingDegree_le {f g : ℕ → ℕ} {c : Code}
    (hc : Code.eval (g : ℕ →. ℕ) c = (f : ℕ →. ℕ)) :
    TuringDegree.ofFun f ≤ TuringDegree.ofFun g := by
  rw [TuringDegree.ofFun_eq_ofPFun_coe, TuringDegree.ofFun_eq_ofPFun_coe]
  exact oracleComputable_implies_turingDegree_le hc

/-- Sound translation from a set oracle to a total function via single-oracle code evaluation. -/
theorem codeEval_fun_set_implies_turingDegree_le {f : ℕ → ℕ} {B : Set ℕ} {c : Code}
    (hc : Code.eval B.oracle c = (f : ℕ →. ℕ)) :
    TuringDegree.ofFun f ≤ TuringDegree.ofSet B := by
  rw [TuringDegree.ofFun_eq_ofPFun_coe, TuringDegree.ofSet_eq_ofPFun_oracle]
  exact oracleComputable_implies_turingDegree_le hc

/-- Sound translation from a total-function oracle to a set via single-oracle code evaluation. -/
theorem codeEval_set_fun_implies_turingDegree_le {A : Set ℕ} {g : ℕ → ℕ} {c : Code}
    (hc : Code.eval (g : ℕ →. ℕ) c = A.oracle) :
    TuringDegree.ofSet A ≤ TuringDegree.ofFun g := by
  rw [TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofFun_eq_ofPFun_coe]
  exact oracleComputable_implies_turingDegree_le hc

/-- Characterization of `TuringDegree.ofPFun f ≤ TuringDegree.ofPFun g` via single-oracle codes.
-/
theorem turingDegree_ofPFun_le_iff_exists_code {f g : ℕ →. ℕ} :
    TuringDegree.ofPFun f ≤ TuringDegree.ofPFun g ↔ ∃ c : Code, Code.eval g c = f :=
  TuringDegree.ofPFun_le_ofPFun_iff.trans Code.turingReducible_iff_exists_code

/-- Characterization of `TuringDegree.ofSet A ≤ TuringDegree.ofSet B` via single-oracle codes. -/
theorem turingDegree_ofSet_le_iff_exists_code {A B : Set ℕ} :
    TuringDegree.ofSet A ≤ TuringDegree.ofSet B ↔ ∃ c : Code, Code.eval B.oracle c = A.oracle := by
  rw [TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofSet_eq_ofPFun_oracle]
  exact turingDegree_ofPFun_le_iff_exists_code

/-- Characterization of `TuringDegree.ofFun f ≤ TuringDegree.ofFun g` via single-oracle codes. -/
theorem turingDegree_ofFun_le_iff_exists_code {f g : ℕ → ℕ} :
    TuringDegree.ofFun f ≤ TuringDegree.ofFun g ↔
      ∃ c : Code, Code.eval (g : ℕ →. ℕ) c = (f : ℕ →. ℕ) := by
  rw [TuringDegree.ofFun_eq_ofPFun_coe, TuringDegree.ofFun_eq_ofPFun_coe]
  exact turingDegree_ofPFun_le_iff_exists_code

/-- Characterization of equality of partial-function Turing degrees via bidirectional codes. -/
theorem turingDegree_ofPFun_eq_iff_exists_codes {f g : ℕ →. ℕ} :
    TuringDegree.ofPFun f = TuringDegree.ofPFun g ↔
      (∃ c₁ : Code, Code.eval g c₁ = f) ∧ (∃ c₂ : Code, Code.eval f c₂ = g) := by
  rw [le_antisymm_iff, turingDegree_ofPFun_le_iff_exists_code,
    turingDegree_ofPFun_le_iff_exists_code]

/-- Characterization of equality of set Turing degrees via bidirectional single-oracle codes. -/
theorem turingDegree_ofSet_eq_iff_exists_codes {A B : Set ℕ} :
    TuringDegree.ofSet A = TuringDegree.ofSet B ↔
      (∃ c₁ : Code, Code.eval B.oracle c₁ = A.oracle) ∧
        (∃ c₂ : Code, Code.eval A.oracle c₂ = B.oracle) := by
  rw [TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofSet_eq_ofPFun_oracle]
  exact turingDegree_ofPFun_eq_iff_exists_codes

/-- The Turing join of two partial functions computed by codes relative to `g` and `h` has degree
at most `TuringDegree.ofPFun g ⊔ TuringDegree.ofPFun h`. -/
theorem turingDegree_ofPFun_le_sup_of_codes {f₁ f₂ g h : ℕ →. ℕ} {c₁ c₂ : Code}
    (h₁ : Code.eval g c₁ = f₁) (h₂ : Code.eval h c₂ = f₂) :
    TuringDegree.ofPFun (f₁.turingJoin f₂) ≤ TuringDegree.ofPFun g ⊔ TuringDegree.ofPFun h := by
  rw [← TuringDegree.ofPFun_sup_ofPFun]
  exact sup_le_sup (oracleComputable_implies_turingDegree_le h₁)
    (oracleComputable_implies_turingDegree_le h₂)

/-- The join of two sets computed by single-oracle codes relative to `C.oracle` has Turing degree
at most `TuringDegree.ofSet C`. -/
theorem turingDegree_ofSet_sup_le_of_codes {A B C : Set ℕ} {c₁ c₂ : Code}
    (h₁ : Code.eval C.oracle c₁ = A.oracle) (h₂ : Code.eval C.oracle c₂ = B.oracle) :
    TuringDegree.ofSet A ⊔ TuringDegree.ofSet B ≤ TuringDegree.ofSet C :=
  sup_le (codeEval_set_implies_turingDegree_le h₁) (codeEval_set_implies_turingDegree_le h₂)

/-- Pointwise bounded-stage convergence of a single-oracle code to a total function relative to
`Code.setAnswers A` implies `TuringDegree.ofFun f ≤ TuringDegree.ofSet A`. -/
theorem turingDegree_ofFun_le_ofSet_of_forall_evaln {f : ℕ → ℕ} {A : Set ℕ} {c : Code}
    (h : ∀ x, ∃ k d, Code.evaln (Code.setAnswers A) k c x = some d ∧ d.output = f x) :
    TuringDegree.ofFun f ≤ TuringDegree.ofSet A := by
  refine codeEval_fun_set_implies_turingDegree_le (c := c) (funext fun x ↦ ?_)
  obtain ⟨k, d, hd, hdx⟩ := h x
  have hmem : f x ∈ Code.eval A.oracle c x :=
    (Code.mem_eval_iff_exists_evaln (O := A.oracle) (σ := Code.setAnswers A)
      (fun z y ↦ by simp [Set.oracle_apply, eq_comm])).2 ⟨k, d, hd, hdx⟩
  exact Part.eq_some_iff.2 hmem

/-- Pointwise bounded-stage convergence of a single-oracle code to `A.indicator 1` relative to
`Code.setAnswers B` implies `TuringDegree.ofSet A ≤ TuringDegree.ofSet B`. -/
theorem turingDegree_ofSet_le_ofSet_of_forall_evaln {A B : Set ℕ} {c : Code}
    (h : ∀ x, ∃ k d,
      Code.evaln (Code.setAnswers B) k c x = some d ∧ d.output = A.indicator 1 x) :
    TuringDegree.ofSet A ≤ TuringDegree.ofSet B := by
  refine codeEval_set_implies_turingDegree_le (c := c) (funext fun x ↦ ?_)
  obtain ⟨k, d, hd, hdx⟩ := h x
  have hmem : A.indicator 1 x ∈ Code.eval B.oracle c x :=
    (Code.mem_eval_iff_exists_evaln (O := B.oracle) (σ := Code.setAnswers B)
      (fun z y ↦ by simp [Set.oracle_apply, eq_comm])).2 ⟨k, d, hd, hdx⟩
  rw [Set.oracle_apply]
  exact Part.eq_some_iff.2 hmem

/-- Pointwise bounded-stage `Code.AgreesAt` against `A.indicator 1` relative to `Code.setAnswers B`
implies `TuringDegree.ofSet A ≤ TuringDegree.ofSet B`. -/
theorem turingDegree_ofSet_le_ofSet_of_forall_agreesAt {A B : Set ℕ} {c : Code}
    (h : ∀ x, ∃ k, Code.AgreesAt (Code.setAnswers B) k c (A.indicator 1) x) :
    TuringDegree.ofSet A ≤ TuringDegree.ofSet B :=
  turingDegree_ofSet_le_ofSet_of_forall_evaln fun x ↦
    let ⟨k, hk⟩ := h x
    ⟨k, Code.agreesAt_iff.1 hk⟩

/-- If every halting run of `c` relative to `g` has query use `0`, then the computed partial
function `f = Code.eval g c` has computable Turing degree `⊥`. -/
theorem turingDegree_ofPFun_eq_bot_of_use_zero {f g : ℕ →. ℕ} {c : Code}
    (hc : Code.eval g c = f) (huse : ∀ x, ∀ u ∈ Code.evalUse g c x, u = 0) :
    TuringDegree.ofPFun f = ⊥ := by
  have heq : Code.eval g c = Code.eval (fun _ ↦ Part.none) c := by
    refine funext fun x ↦ Part.ext_iff.2 fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [← Code.map_output_evalHalt g c x, Part.mem_map_iff] at hy
      obtain ⟨d, hd, rfl⟩ := hy
      have hduse : d.use = 0 := huse x d.use (Code.use_mem_evalUse hd)
      exact Code.output_mem_eval (Code.mem_evalHalt_of_use_eq_zero (fun _ ↦ Part.none) hd hduse)
    · rw [← Code.map_output_evalHalt (fun _ ↦ Part.none) c x, Part.mem_map_iff] at hy
      obtain ⟨d, hd, rfl⟩ := hy
      exact Code.output_mem_eval
        (Code.mem_evalHalt_of_forall_lt_use hd fun _ _ _ hmem ↦ (Part.notMem_none _ hmem).elim)
  have hbot : TuringDegree.ofPFun (fun _ : ℕ ↦ (Part.none : Part ℕ)) = ⊥ :=
    TuringDegree.ofPFun_eq_bot_iff.2 (Partrec.nat_iff.2 Nat.Partrec.none)
  have hle : TuringDegree.ofPFun (Code.eval (fun _ ↦ Part.none) c) ≤
      TuringDegree.ofPFun (fun _ : ℕ ↦ (Part.none : Part ℕ)) :=
    oracleComputable_implies_turingDegree_le rfl
  rw [← hc, heq]
  exact le_bot_iff.1 (hle.trans_eq hbot)

/-- A syntactically query-free single-oracle code computing `A.oracle` relative to any oracle `g`
forces `TuringDegree.ofSet A = ⊥`. -/
theorem turingDegree_ofSet_eq_bot_of_queryFree {A : Set ℕ} {g : ℕ →. ℕ} {c : Code}
    (hqf : Code.IsQueryFree c) (hc : Code.eval g c = A.oracle) : TuringDegree.ofSet A = ⊥ := by
  rw [TuringDegree.ofSet_eq_ofPFun_oracle, TuringDegree.ofPFun_eq_bot_iff]
  rw [← hc]
  exact Partrec.nat_iff.2 (hqf.partrec_eval g)

/-! ### Restraint-Guarded Agreement Monotonicity and Stabilization -/

/-- **Restraint-guarded monotonicity of agreement length.** -/
theorem agreementLength_mono_in_restraint {σ τ : ℕ → Option ℕ} {k k' R : ℕ} {c : Code}
    {g g' : ℕ → ℕ} (hk : k ≤ k') (hR : Code.agreementRestraint σ k c g ≤ R)
    (hστ : Set.EqOn σ τ (Set.Iic R)) (hg : ∀ x < Code.agreementLength σ k c g, g' x = g x) :
    Code.agreementLength σ k c g ≤ Code.agreementLength τ k' c g' :=
  Code.agreementLength_le_of_eqOn_agreementRestraint hk
    (hστ.mono (Set.Iic_subset_Iic.2 hR)) hg

/-- Restraint-guarded monotonicity of the agreement restraint itself. -/
theorem agreementRestraint_mono_in_restraint {σ τ : ℕ → Option ℕ} {k k' R : ℕ} {c : Code}
    {g g' : ℕ → ℕ} (hk : k ≤ k') (hR : Code.agreementRestraint σ k c g ≤ R)
    (hστ : Set.EqOn σ τ (Set.Iic R)) (hg : ∀ x < Code.agreementLength σ k c g, g' x = g x) :
    Code.agreementRestraint σ k c g ≤ Code.agreementRestraint τ k' c g' :=
  Code.agreementRestraint_le_of_eqOn_agreementRestraint hk
    (hστ.mono (Set.Iic_subset_Iic.2 hR)) hg

/-- Joint restraint-guarded monotonicity of both `agreementLength` and `agreementRestraint`. -/
theorem agreementLength_and_restraint_mono_in_restraint {σ τ : ℕ → Option ℕ} {k k' R : ℕ}
    {c : Code} {g g' : ℕ → ℕ} (hk : k ≤ k') (hR : Code.agreementRestraint σ k c g ≤ R)
    (hστ : Set.EqOn σ τ (Set.Iic R)) (hg : ∀ x < Code.agreementLength σ k c g, g' x = g x) :
    Code.agreementLength σ k c g ≤ Code.agreementLength τ k' c g' ∧
      Code.agreementRestraint σ k c g ≤ Code.agreementRestraint τ k' c g' :=
  ⟨agreementLength_mono_in_restraint hk hR hστ hg,
    agreementRestraint_mono_in_restraint hk hR hστ hg⟩

/-- On any injury-free stage interval `[s, t)` where the active restraint covers
`agreementRestraint` and the target enumeration `C` stays unchanged below the agreement length at
each step, `agreementLength` is monotone from `s` to `t`. -/
theorem agreementLength_mono_of_injuriesAt_eq_empty_Ico {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e s t : ℕ} {c : Code} (hA : Monotone A) (hst : s ≤ t)
    (hr : ∀ u ∈ Set.Ico s t, ∃ b, r e u = some b ∧
      Code.agreementRestraint (Code.setAnswers (A u)) u c ((C u : Set ℕ).indicator 1) ≤ b)
    (hI : ∀ u ∈ Set.Ico s t, injuriesAt A r e u = ∅)
    (hC : ∀ u ∈ Set.Ico s t,
      ∀ x < Code.agreementLength (Code.setAnswers (A u)) u c ((C u : Set ℕ).indicator 1),
        x ∈ C (u + 1) ↔ x ∈ C u) :
    Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤
      Code.agreementLength (Code.setAnswers (A t)) t c ((C t : Set ℕ).indicator 1) := by
  refine Code.agreementLength_le_of_forall_Ico
    (σ := fun u ↦ Code.setAnswers (A u)) (g := fun u ↦ (C u : Set ℕ).indicator 1)
    hst fun u hu ↦ ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨b, hb, hbr⟩ := hr u hu
    exact (Code.eqOn_setAnswers_of_injuriesAt_eq_empty (hA u.le_succ) hb (hI u hu)).mono
      (Set.Iic_subset_Iic.2 hbr)
  · simp [Set.indicator_apply, hC u hu x hx]

/-- On any injury-free stage interval `[s, t)` satisfying the hypotheses of
`agreementLength_mono_of_injuriesAt_eq_empty_Ico`, `agreementRestraint` is also monotone. -/
theorem agreementRestraint_mono_of_injuriesAt_eq_empty_Ico {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e s t : ℕ} {c : Code} (hA : Monotone A) (hst : s ≤ t)
    (hr : ∀ u ∈ Set.Ico s t, ∃ b, r e u = some b ∧
      Code.agreementRestraint (Code.setAnswers (A u)) u c ((C u : Set ℕ).indicator 1) ≤ b)
    (hI : ∀ u ∈ Set.Ico s t, injuriesAt A r e u = ∅)
    (hC : ∀ u ∈ Set.Ico s t,
      ∀ x < Code.agreementLength (Code.setAnswers (A u)) u c ((C u : Set ℕ).indicator 1),
        x ∈ C (u + 1) ↔ x ∈ C u) :
    Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤
      Code.agreementRestraint (Code.setAnswers (A t)) t c ((C t : Set ℕ).indicator 1) := by
  refine Code.agreementRestraint_le_of_forall_Ico
    (σ := fun u ↦ Code.setAnswers (A u)) (g := fun u ↦ (C u : Set ℕ).indicator 1)
    hst fun u hu ↦ ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨b, hb, hbr⟩ := hr u hu
    exact (Code.eqOn_setAnswers_of_injuriesAt_eq_empty (hA u.le_succ) hb (hI u hu)).mono
      (Set.Iic_subset_Iic.2 hbr)
  · simp [Set.indicator_apply, hC u hu x hx]

/-- Under monotone enumerations, finite injury, and an eventually covering restraint, if
`n ≤ agreementLength` holds frequently along `Filter.atTop`, then it holds eventually. -/
theorem eventually_le_agreementLength_of_frequently_le {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e n : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite)
    (hf : ∃ᶠ s in atTop,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) :
    ∀ᶠ s in atTop,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) := by
  obtain ⟨sI, hsI⟩ := (finite_injurySet_iff_eventually_eq_empty hA).1 hI
  obtain ⟨sR, hsR⟩ := Filter.eventually_atTop.1 hr
  obtain ⟨sC, hsC⟩ := finite_prefix_stabilizes hC n
  obtain ⟨s, hsge, hsn⟩ := Filter.frequently_atTop.1 hf (max sI (max sR sC))
  have hsI_le : sI ≤ s := (le_max_left _ _).trans hsge
  have hsR_le : sR ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsge
  have hsC_le : sC ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsge
  refine Filter.eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩
  refine Code.le_agreementLength_of_forall_Ico
    (σ := fun u ↦ Code.setAnswers (A u)) (g := fun u ↦ (C u : Set ℕ).indicator 1)
    hst (fun u hu ↦ ⟨?_, fun x hx ↦ ?_⟩) hsn
  · obtain ⟨b, hb, hbr⟩ := hsR u (hsR_le.trans hu.1)
    exact (Code.eqOn_setAnswers_of_injuriesAt_eq_empty (hA u.le_succ) hb
      (hsI u (hsI_le.trans hu.1))).mono (Set.Iic_subset_Iic.2 hbr)
  · have h1 : x ∈ C (u + 1) ↔ x ∈ stageLimit C :=
      hsC (u + 1) (hsC_le.trans (hu.1.trans u.le_succ)) x hx
    have h2 : x ∈ C u ↔ x ∈ stageLimit C := hsC u (hsC_le.trans hu.1) x hx
    simp [Set.indicator_apply, h1.trans h2.symm]

/-- Under monotone enumerations, finite injury, and an eventually covering restraint,
frequent and eventual lower bounds on `agreementLength` are equivalent. -/
theorem frequently_le_agreementLength_iff_eventually_le {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e n : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite) :
    (∃ᶠ s in atTop,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) ↔
      ∀ᶠ s in atTop,
        n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) :=
  ⟨eventually_le_agreementLength_of_frequently_le hA hC hr hI, fun h ↦ h.frequently⟩

/-- Under monotone enumerations, finite injury, and an eventually covering restraint, frequent
agreement up to `n` holds if and only if `c` relative to `(stageLimit A).oracle` computes
`(stageLimit C).oracle` on `Set.Iio n`. -/
theorem frequently_le_agreementLength_iff_eval_eqOn {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e n : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite) :
    (∃ᶠ s in atTop,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) ↔
      ∀ x < n, Code.eval (stageLimit A).oracle c x = (stageLimit C).oracle x := by
  constructor
  · intro hf x hx
    have hev : ∀ᶠ s in atTop,
        n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) :=
      eventually_le_agreementLength_of_frequently_le hA hC hr hI hf
    have hevx : ∀ᶠ s in atTop,
        x ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) :=
      hev.mono fun s hs ↦ hx.le.trans hs
    obtain ⟨o, ho⟩ := Code.exists_eventually_evaln_eq_of_le_agreementLength hA hr hI hevx
    have hlt : ∀ᶠ s in atTop,
        x < Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) :=
      hev.mono fun s hs ↦ hx.trans_le hs
    have hlim : ∀ᶠ s in atTop,
        (C s : Set ℕ).indicator (1 : ℕ → ℕ) x = (stageLimit C).indicator 1 x := by
      obtain ⟨sC, hsC⟩ := finite_prefix_stabilizes hC (x + 1)
      exact (Filter.eventually_ge_atTop sC).mono fun s hs ↦
        Set.indicator_eq_indicator (hsC s hs x x.lt_succ_self) rfl
    obtain ⟨s, hs_lt, hs_eval, hs_ind⟩ := (hlt.and (ho.and hlim)).exists
    obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 (Code.agreesAt_of_lt_agreementLength hs_lt)
    have ho_eq : o = some d := hs_eval.symm.trans hd
    have ho_ev : ∀ᶠ t in atTop, Code.evaln (Code.setAnswers (A t)) t c x = some d := by
      simpa only [ho_eq] using ho
    have hmem : d.output ∈ Code.eval (stageLimit A).oracle c x :=
      Code.mem_eval_of_eventually_evaln_eq_some (O := (stageLimit A).oracle)
        (by simp [Set.oracle_apply]) (Code.converges_setAnswers_stageLimit hA) ho_ev
    rw [Set.oracle_apply]
    exact Part.eq_some_iff.2 ((hdx.trans hs_ind).symm ▸ hmem)
  · intro heval
    exact (Code.eventually_le_agreementLength_of_eval_eq hA hC heval).frequently

/-- Under monotone enumerations, finite injury, and an eventually covering restraint, the `liminf`
and `limsup` of `agreementLength` in `ℕ∞` coincide. -/
theorem liminf_agreementLength_eq_limsup_agreementLength {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite) :
    Filter.liminf (fun s ↦
      (Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) : ℕ∞))
      atTop =
      Filter.limsup (fun s ↦
        (Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) : ℕ∞))
        atTop := by
  refine le_antisymm (Filter.liminf_le_limsup) ?_
  set L := Filter.liminf (fun s ↦
    (Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) : ℕ∞)) atTop
  by_cases htop : L = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 htop
    have hnot : ¬ ∀ᶠ s in atTop,
        m + 1 ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) := by
      intro hev
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ L := by
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        exact hev.mono fun s hs ↦ ENat.natCast_le_natCast.2 hs
      rw [← hm] at hle
      have hnat : m + 1 ≤ m := ENat.natCast_le_natCast.1 hle
      omega
    have hnotf : ¬ ∃ᶠ s in atTop,
        m + 1 ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) :=
      fun hf ↦ hnot (eventually_le_agreementLength_of_frequently_le hA hC hr hI hf)
    have hev_le : ∀ᶠ s in atTop,
        (Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) : ℕ∞) ≤
          (m : ℕ∞) := by
      rw [Filter.not_frequently] at hnotf
      exact hnotf.mono fun s hs ↦ ENat.natCast_le_natCast.2 (by omega)
    rw [← hm]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev_le

private theorem frequently_le_of_forall_exists_le {ℓ : ℕ → ℕ} (hle : ∀ s, ℓ s ≤ s)
    (hunb : ∀ n, ∃ s, n ≤ ℓ s) (n : ℕ) : ∃ᶠ s in atTop, n ≤ ℓ s := by
  refine Filter.frequently_atTop.2 fun N ↦ ?_
  obtain ⟨s, hs⟩ := hunb (max n N)
  have hNs : N ≤ s := (le_max_right n N).trans (hs.trans (hle s))
  exact ⟨s, hNs, (le_max_left n N).trans hs⟩

/-- If `agreementLength` is unbounded under monotone enumerations, finite injury, and an
eventually covering restraint, then `c` relative to `(stageLimit A).oracle` computes
`(stageLimit C).oracle`. -/
theorem eval_stageLimit_eq_of_unbounded_agreementLength {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite)
    (hunb : ∀ n, ∃ s,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) :
    Code.eval (stageLimit A).oracle c = (stageLimit C).oracle := by
  refine funext fun x ↦ ?_
  have hf := frequently_le_of_forall_exists_le (fun s ↦ Code.agreementLength_le) hunb (x + 1)
  exact (frequently_le_agreementLength_iff_eval_eqOn hA hC hr hI).1 hf x x.lt_succ_self

/-- Unbounded agreement length under finite injury yields `TuringDegree.ofSet (stageLimit C) ≤
TuringDegree.ofSet (stageLimit A)`. -/
theorem unbounded_agreementLength_implies_turingDegree_le {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite)
    (hunb : ∀ n, ∃ s,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) :
    TuringDegree.ofSet (stageLimit C) ≤ TuringDegree.ofSet (stageLimit A) :=
  codeEval_set_implies_turingDegree_le
    (eval_stageLimit_eq_of_unbounded_agreementLength hA hC hr hI hunb)

/-- Unbounded agreement length under finite injury for monotone stages with computable binary
codes forces `TuringDegree.ofSet (stageLimit C) = ⊥` (Soare's Lemma 1 in degree form). -/
theorem unbounded_agreementLength_implies_turingDegree_eq_bot {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hCc : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite)
    (hunb : ∀ n, ∃ s,
      n ≤ Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1)) :
    TuringDegree.ofSet (stageLimit C) = ⊥ := by
  classical
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 hr
  let r' : ℕ → ℕ → Option ℕ := fun e' s ↦ if s < s₁ then some s else r e' s
  have hr' : ∀ s, ∃ b, r' e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b := by
    intro s
    by_cases hs : s < s₁
    · exact ⟨s, by simp [r', hs], Code.agreementRestraint_le⟩
    · simp only [r', hs, ↓reduceIte]
      exact hs₁ s (Nat.le_of_not_lt hs)
  have hI' : (injurySet A r' e).Finite := by
    refine (((Set.finite_Iio s₁).biUnion fun s _ ↦ (A (s + 1)).finite_toSet).union hI).subset
      fun x hx ↦ ?_
    obtain ⟨s, hs⟩ := mem_injurySet.1 hx
    by_cases hlt : s < s₁
    · exact Or.inl (Set.mem_biUnion hlt (Finset.mem_coe.2 (mem_injuriesAt.1 hs).1))
    · refine Or.inr (mem_injurySet.2 ⟨s, ?_⟩)
      simpa [r', hlt] using hs
  have heval := eval_stageLimit_eq_of_unbounded_agreementLength hA hC hr hI hunb
  exact TuringDegree.ofSet_eq_bot_iff.2
    (Code.computablePred_mem_stageLimit_of_eval_eq hA hC hAc hCc hr' hI' heval)

/-- Under `¬ TuringDegree.ofSet (stageLimit C) ≤ TuringDegree.ofSet (stageLimit A)`, the
agreement length stabilizes eventually at a finite value. -/
theorem eventually_agreementLength_eq_of_not_turingDegree_le {A C : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} {c : Code} (hA : Monotone A) (hC : Monotone C)
    (hr : ∀ᶠ s in atTop, ∃ b, r e s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b)
    (hI : (injurySet A r e).Finite)
    (hnot : ¬ TuringDegree.ofSet (stageLimit C) ≤ TuringDegree.ofSet (stageLimit A)) :
    ∃ n, ∀ᶠ s in atTop,
      Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) = n := by
  have hne : Code.eval (stageLimit A).oracle c ≠ (stageLimit C).oracle :=
    fun heq ↦ hnot (codeEval_set_implies_turingDegree_le heq)
  obtain ⟨n, b, hlen⟩ :=
    Code.exists_eventually_agreementLength_eq_and_agreementRestraint_eq hA hC hr hI hne
  exact ⟨n, hlen.mono fun _ hs ↦ hs.1⟩

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Sharpness witness for `Code.stageUse`: running `Code.oracle` at `x` has `stageUse = x + 1`;
agreeing on `Set.Iio (x + 1)` preserves `evaln`, whereas flipping the oracle at `x` while agreeing
on `Set.Iio x` changes the output. -/
theorem oracleCode_stageUse_witness (x : ℕ) :
    Code.evaln (Code.setAnswers ∅) (x + 1) Code.oracle x = some ⟨0, x + 1⟩ ∧
      Code.stageUse (Code.setAnswers ∅) (x + 1) Code.oracle x = x + 1 ∧
      Code.AgreesAt (Code.setAnswers ∅) (x + 1) Code.oracle (fun _ ↦ 0) x ∧
      (∀ τ, Set.EqOn (Code.setAnswers ∅) τ (Set.Iio (x + 1)) →
        Code.evaln τ (x + 1) Code.oracle x = some ⟨0, x + 1⟩) ∧
      Set.EqOn (Code.setAnswers ∅) (Code.setAnswers {x}) (Set.Iio x) ∧
      Code.evaln (Code.setAnswers {x}) (x + 1) Code.oracle x = some ⟨1, x + 1⟩ ∧
      Code.evaln (Code.setAnswers {x}) (x + 1) Code.oracle x ≠
        Code.evaln (Code.setAnswers ∅) (x + 1) Code.oracle x := by
  have hev0 : Code.evaln (Code.setAnswers ∅) (x + 1) Code.oracle x = some ⟨0, x + 1⟩ :=
    Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, by simp, rfl⟩
  have hev1 : Code.evaln (Code.setAnswers {x}) (x + 1) Code.oracle x = some ⟨1, x + 1⟩ :=
    Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 1, by simp, rfl⟩
  have huse : Code.stageUse (Code.setAnswers ∅) (x + 1) Code.oracle x = x + 1 :=
    Code.stageUse_eq_of_evaln_eq_some hev0
  have hagree : Code.AgreesAt (Code.setAnswers ∅) (x + 1) Code.oracle (fun _ ↦ 0) x :=
    Code.agreesAt_iff.2 ⟨⟨0, x + 1⟩, hev0, rfl⟩
  refine ⟨hev0, huse, hagree, fun τ hτ ↦ ?_, ?_, hev1, ?_⟩
  · have hτ' : Set.EqOn (Code.setAnswers ∅) τ
        (Set.Iio (Code.stageUse (Code.setAnswers ∅) (x + 1) Code.oracle x)) := by
      simpa only [huse] using hτ
    rw [evaln_eq_of_agreesAt_stageUse hagree le_rfl hτ', hev0]
  · refine Code.eqOn_setAnswers_iff.2 fun z hz ↦ ?_
    have hzx : z ≠ x := ne_of_lt (Set.mem_Iio.1 hz)
    simp [hzx]
  · simp [hev0, hev1]

/-- Zero-use query-free witness: `Code.succ` is syntactically query-free, has identically zero
`stageUse`, evaluates identically across all partial oracles, and yields Turing degree `⊥`. -/
theorem succCode_zero_stageUse_witness :
    Code.IsQueryFree Code.succ ∧
      (∀ σ k x, Code.stageUse σ k Code.succ x = 0) ∧
      (∀ O₁ O₂ : ℕ →. ℕ, Code.eval O₁ Code.succ = Code.eval O₂ Code.succ) ∧
      TuringDegree.ofFun (fun n ↦ n + 1) = ⊥ ∧
      TuringDegree.ofPFun (Code.eval (∅ : Set ℕ).oracle Code.succ) = ⊥ := by
  refine ⟨Code.isQueryFree_succ, fun σ k x ↦ ?_, fun O₁ O₂ ↦ ?_, ?_, ?_⟩
  · cases h : Code.evaln σ k Code.succ x with
    | none => exact Code.stageUse_eq_zero_of_evaln_eq_none h
    | some d =>
      cases k with
      | zero => simp at h
      | succ k =>
        obtain ⟨-, rfl⟩ := Code.evaln_succ_succ_eq_some.1 h
        exact Code.stageUse_eq_of_evaln_eq_some h
  · funext x
    simp
  · rw [TuringDegree.ofFun_eq_bot_iff]
    exact Computable.succ
  · exact turingDegree_ofPFun_eq_bot_of_use_zero rfl fun x u hu ↦ by
      simp only [Code.evalUse_succ, Part.mem_some_iff] at hu
      exact hu

private def doubleCode : Code :=
  Code.comp
    (Code.prec Code.zero
      (Code.comp Code.succ (Code.comp Code.succ (Code.comp Code.right Code.right))))
    (Code.pair Code.zero (Code.pair Code.left Code.right))

private theorem eval_doubleCode (O : ℕ →. ℕ) (x : ℕ) :
    Code.eval O doubleCode x = Part.some (2 * x) := by
  rw [doubleCode, Code.eval_comp, Code.eval_pair, Code.eval_zero, Code.eval_pair,
    Code.eval_left, Code.eval_right]
  have hpair : (Nat.pair <$> Part.some x.unpair.1 <*> Part.some x.unpair.2) = Part.some x := by
    simp [Seq.seq]
  rw [hpair]
  have h0x : (Nat.pair <$> Part.some 0 <*> Part.some x) = Part.some (Nat.pair 0 x) := by
    simp [Seq.seq]
  rw [h0x, PFun.some_bind]
  clear hpair h0x
  induction x with
  | zero => simp
  | succ y ih =>
    rw [Code.eval_prec_succ, ih]
    simp [Part.bind_eq_bind, Part.bind_some, Nat.mul_succ]

/-- Explicit single-oracle reduction witness in the Turing-degree upper semilattice: concrete codes
`c₁, c₂` compute `A.oracle` and `B.oracle` from `(A.turingJoin B).oracle` for all `A, B : Set ℕ`,
witnessing `TuringDegree.ofSet A ≤ TuringDegree.ofSet (A.turingJoin B)` and
`TuringDegree.ofSet B ≤ TuringDegree.ofSet (A.turingJoin B)`. -/
theorem turingDegree_ofSet_sup_reduction_witness :
    ∃ c₁ c₂ : Code, ∀ A B : Set ℕ,
      Code.eval (A.turingJoin B).oracle c₁ = A.oracle ∧
        Code.eval (A.turingJoin B).oracle c₂ = B.oracle ∧
        TuringDegree.ofSet A ≤ TuringDegree.ofSet (A.turingJoin B) ∧
        TuringDegree.ofSet B ≤ TuringDegree.ofSet (A.turingJoin B) ∧
        TuringDegree.ofSet A ⊔ TuringDegree.ofSet B ≤ TuringDegree.ofSet (A.turingJoin B) := by
  refine ⟨Code.comp Code.oracle doubleCode, Code.comp Code.oracle (Code.comp Code.succ doubleCode),
    fun A B ↦ ?_⟩
  have hc₁ : Code.eval (A.turingJoin B).oracle (Code.comp Code.oracle doubleCode) = A.oracle := by
    refine funext fun x ↦ ?_
    rw [Code.eval_comp, eval_doubleCode, PFun.some_bind, Code.eval_oracle, Set.oracle_apply,
      Set.oracle_apply]
    by_cases hx : x ∈ A <;> simp [hx]
  have hc₂ : Code.eval (A.turingJoin B).oracle
      (Code.comp Code.oracle (Code.comp Code.succ doubleCode)) = B.oracle := by
    refine funext fun x ↦ ?_
    rw [Code.eval_comp, Code.eval_comp, eval_doubleCode, PFun.some_bind, Code.eval_succ,
      PFun.some_bind, Code.eval_oracle, Set.oracle_apply, Set.oracle_apply]
    by_cases hx : x ∈ B <;> simp [hx]
  exact ⟨hc₁, hc₂, codeEval_set_implies_turingDegree_le hc₁,
    codeEval_set_implies_turingDegree_le hc₂, turingDegree_ofSet_sup_le_of_codes hc₁ hc₂⟩

/-- Concrete non-vacuity and finite-injury stabilization witness: a computable monotone stage
enumeration with one nontrivial injury event (`injurySet = {1}`) whose agreement length and
restraint stabilize at `1` and `2` respectively (`liminf = limsup = 1`). -/
theorem finiteInjury_agreementLength_stabilization_witness :
    ∃ (A C : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (c : Code),
      Monotone A ∧ Monotone C ∧
      (∀ s, ∃ b, r 0 s = some b ∧
        Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) ≤ b) ∧
      injurySet A r 0 = {1} ∧
      (injurySet A r 0).Finite ∧
      (∀ s ≥ 2,
        Code.agreementLength (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) = 1 ∧
        Code.agreementRestraint (Code.setAnswers (A s)) s c ((C s : Set ℕ).indicator 1) = 2) ∧
      Filter.liminf (fun s ↦ (Code.agreementLength (Code.setAnswers (A s)) s c
        ((C s : Set ℕ).indicator 1) : ℕ∞)) atTop = 1 ∧
      Filter.limsup (fun s ↦ (Code.agreementLength (Code.setAnswers (A s)) s c
        ((C s : Set ℕ).indicator 1) : ℕ∞)) atTop = 1 := by
  let A : ℕ → Finset ℕ := fun s ↦ if s < 2 then ∅ else {1}
  let C : ℕ → Finset ℕ := fun _ ↦ ∅
  let r : ℕ → ℕ → Option ℕ := fun _ s ↦
    some (Code.agreementRestraint (Code.setAnswers (A s)) s Code.oracle ((C s : Set ℕ).indicator 1))
  have hA : Monotone A := by
    intro s t hst x hx
    dsimp only [A] at hx ⊢
    split_ifs at hx ⊢ with hs ht ht <;> simp_all
    omega
  have hC : Monotone C := fun _ _ _ ↦ Subset.rfl
  have hr : ∀ s, ∃ b, r 0 s = some b ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s Code.oracle
        ((C s : Set ℕ).indicator 1) ≤ b :=
    fun s ↦ ⟨_, rfl, le_rfl⟩
  have hlen1 : Code.agreementLength (Code.setAnswers (A 1)) 1 Code.oracle
      ((C 1 : Set ℕ).indicator 1) = 1 := by
    refine Code.agreementLength_eq_iff.2 ⟨Code.not_agreesAt_of_le le_rfl, fun x hx ↦ ?_⟩
    obtain rfl : x = 0 := by omega
    refine Code.agreesAt_iff.2 ⟨⟨0, 1⟩, ?_, by simp [C]⟩
    exact Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, by simp [A], rfl⟩
  have hres1 : Code.agreementRestraint (Code.setAnswers (A 1)) 1 Code.oracle
      ((C 1 : Set ℕ).indicator 1) = 1 := by
    have hu0 : Code.stageUse (Code.setAnswers (A 1)) 1 Code.oracle 0 = 1 :=
      Code.stageUse_eq_of_evaln_eq_some
        (Code.evaln_succ_oracle_eq_some.2 ⟨le_rfl, 0, by simp [A], rfl⟩)
    have hu1 : Code.stageUse (Code.setAnswers (A 1)) 1 Code.oracle 1 = 0 :=
      Code.stageUse_eq_zero_of_evaln_eq_none (Code.evaln_eq_none_of_le le_rfl)
    rw [Code.agreementRestraint_def, hlen1]
    have hrange : Finset.range 2 = {0, 1} := by decide
    rw [hrange]
    simp [hu0, hu1]
  have hIset : injurySet A r 0 = {1} := by
    ext x
    simp only [mem_injurySet, mem_injuriesAt, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hx1, hx2, b, hb, hxb⟩
      have hs1 : s = 1 := by
        by_contra hne
        by_cases h0 : s = 0
        · subst h0; simp [A] at hx1
        · have hs2 : 2 ≤ s := by omega
          have hA1 : A (s + 1) = {1} := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          have hA2 : A s = {1} := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hA1] at hx1
          rw [hA2] at hx2
          exact hx2 hx1
      subst hs1
      have hA2 : A 2 = {1} := by decide
      rw [hA2, Finset.mem_singleton] at hx1
      exact hx1
    · rintro rfl
      refine ⟨1, by simp [A], by simp [A], 1, ?_, le_rfl⟩
      simp [r, hres1]
  have hIfin : (injurySet A r 0).Finite := hIset ▸ Set.finite_singleton 1
  have hstab : ∀ s ≥ 2,
      Code.agreementLength (Code.setAnswers (A s)) s Code.oracle ((C s : Set ℕ).indicator 1) = 1 ∧
      Code.agreementRestraint (Code.setAnswers (A s)) s Code.oracle
        ((C s : Set ℕ).indicator 1) = 2 := by
    intro s hs
    have hAs : A s = {1} := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hev0 : Code.evaln (Code.setAnswers (A s)) s Code.oracle 0 = some ⟨0, 1⟩ := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      exact Code.evaln_succ_oracle_eq_some.2 ⟨by omega, 0, by simp [hAs], rfl⟩
    have hev1 : Code.evaln (Code.setAnswers (A s)) s Code.oracle 1 = some ⟨1, 2⟩ := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      exact Code.evaln_succ_oracle_eq_some.2 ⟨by omega, 1, by simp [hAs], rfl⟩
    have hlen : Code.agreementLength (Code.setAnswers (A s)) s Code.oracle
        ((C s : Set ℕ).indicator 1) = 1 := by
      refine Code.agreementLength_eq_iff.2 ⟨?_, fun x hx ↦ ?_⟩
      · intro hna
        obtain ⟨d, hd, hdx⟩ := Code.agreesAt_iff.1 hna
        have hd_eq : d = ⟨1, 2⟩ := Option.some.inj (hd.symm.trans hev1)
        simp [hd_eq, C] at hdx
      · obtain rfl : x = 0 := by omega
        exact Code.agreesAt_iff.2 ⟨⟨0, 1⟩, hev0, by simp [C]⟩
    have hu0 : Code.stageUse (Code.setAnswers (A s)) s Code.oracle 0 = 1 :=
      Code.stageUse_eq_of_evaln_eq_some hev0
    have hu1 : Code.stageUse (Code.setAnswers (A s)) s Code.oracle 1 = 2 :=
      Code.stageUse_eq_of_evaln_eq_some hev1
    refine ⟨hlen, ?_⟩
    rw [Code.agreementRestraint_def, hlen]
    have hrange : Finset.range 2 = {0, 1} := by decide
    rw [hrange]
    simp [hu0, hu1]
  have hlim_ev : ∀ᶠ s in atTop,
      (Code.agreementLength (Code.setAnswers (A s)) s Code.oracle
        ((C s : Set ℕ).indicator 1) : ℕ∞) = 1 :=
    (Filter.eventually_ge_atTop 2).mono fun s hs ↦ by simp [(hstab s hs).1]
  have hlimsup : Filter.limsup (fun s ↦ (Code.agreementLength (Code.setAnswers (A s)) s Code.oracle
      ((C s : Set ℕ).indicator 1) : ℕ∞)) atTop = 1 := by
    rw [Filter.limsup_congr hlim_ev, Filter.limsup_const]
  have hliminf : Filter.liminf (fun s ↦ (Code.agreementLength (Code.setAnswers (A s)) s Code.oracle
      ((C s : Set ℕ).indicator 1) : ℕ∞)) atTop = 1 := by
    have heq :=
      liminf_agreementLength_eq_limsup_agreementLength hA hC (Filter.Eventually.of_forall hr) hIfin
    exact heq.trans hlimsup
  exact ⟨A, C, r, Code.oracle, hA, hC, hr, hIset, hIfin, hstab, hliminf, hlimsup⟩

end Computability.OraclePriorityInterop
