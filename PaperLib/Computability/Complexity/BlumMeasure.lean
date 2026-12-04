module

public import Mathlib.Computability.RE
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Computability.Halting.Completeness
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Blum Complexity Measures, Canonical Step Fuel, and Arbitrary-Factor Lower Bounds

Machine-independent Blum complexity measures `PaperLib.Computability.IsBlumMeasure` on
`Nat.Partrec.Code`, bounded-cost program evaluation `PaperLib.Computability.evalWithinCost`,
almost-everywhere complexity classes `PaperLib.Computability.complexityClass` and
`PaperLib.Computability.predComplexityClass`, the canonical step-fuel measure
`PaperLib.Computability.stepBlumMeasure`, and Blum's arbitrary computable lower-bound theorem for
`{0, 1}`-valued predicates.

## Main declarations

- `PaperLib.Computability.IsBlumMeasure`, `PaperLib.Computability.isBlumMeasure_iff`,
  `PaperLib.Computability.IsBlumMeasure.computablePred_le`,
  `PaperLib.Computability.IsBlumMeasure.partrec₂`: Blum complexity-measure mixin on
  `Nat.Partrec.Code → ℕ →. ℕ`, sublevel decidability, and `Partrec₂`.
- `PaperLib.Computability.costWithin`, `PaperLib.Computability.evalWithinCost`,
  `PaperLib.Computability.costIfExact`: computable bounded-cost extraction, bounded-cost
  evaluation, and exact-cost cross-translation.
- `PaperLib.Computability.RunsWithinAE`, `PaperLib.Computability.complexityClass`,
  `PaperLib.Computability.predChar`, `PaperLib.Computability.predComplexityClass`,
  `PaperLib.Computability.codeCost`: almost-everywhere bounds, complexity classes
  $\mathrm{Comp}_\Phi(t)$ and $\mathrm{Pred}_\Phi(t)$, order calculus, and halting-set separation.
- `PaperLib.Computability.stepBlumMeasure`, `PaperLib.Computability.instIsBlumMeasureStep`,
  `PaperLib.Computability.succ_le_of_mem_stepBlumMeasure`,
  `PaperLib.Computability.stepBlumMeasure_zero`,
  `PaperLib.Computability.complexityClass_stepBlumMeasure_id`: canonical step-fuel Blum measure,
  input-size lower bound `x + 1 ≤ k`, non-emptiness at `x + 1`, collapse at `id`, and
  `[Nontrivial]` witnesses.
- `PaperLib.Computability.exists_computablePred_eventually_gt_of_computable`,
  `PaperLib.Computability.exists_computablePred_notMem_predComplexityClass`: Blum's arbitrary
  computable lower-bound theorem for `{0, 1}` predicates.
-/

public section

namespace PaperLib.Computability

open _root_.Computability Encodable Denumerable Nat.Partrec

/-! ### Blum complexity measures and bounded-cost evaluators -/

/-- A partial cost functional `Φ : Code → ℕ →. ℕ` on partial recursive codes is a **Blum
complexity measure** if `Φ c x` has the exact same halting domain as `c.eval x` and the ternary
exact-cost relation `k ∈ Φ c x` is decidable (`ComputablePred`) uniformly in `((c, x), k)`. -/
class IsBlumMeasure (Φ : Code → ℕ →. ℕ) : Prop where
  /-- Exact halting-domain agreement between resource cost `Φ c x` and evaluation `c.eval x`. -/
  dom_iff (c : Code) (x : ℕ) : (Φ c x).Dom ↔ (c.eval x).Dom
  /-- Uniform computability (decidability) of the ternary exact-cost graph `k ∈ Φ c x`. -/
  computablePred_mem : ComputablePred fun p : (Code × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2

/-- Explicit characterization of `Computability.IsBlumMeasure` without unfolding the class. -/
theorem isBlumMeasure_iff {Φ : Code → ℕ →. ℕ} :
    IsBlumMeasure Φ ↔ (∀ c x, (Φ c x).Dom ↔ (c.eval x).Dom) ∧
      ComputablePred (fun p : (Code × ℕ) × ℕ ↦ p.2 ∈ Φ p.1.1 p.1.2) :=
  ⟨fun h ↦ ⟨h.dom_iff, h.computablePred_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Bounded cost extractor on `((c, x), B)`: returns `some k` when `k ≤ B` and `k ∈ Φ c x`, else
`none`. -/
noncomputable def costWithin (Φ : Code → ℕ →. ℕ) : (Code × ℕ) × ℕ → Option ℕ := fun p ↦ by
  classical exact if h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 then Option.some h.choose else Option.none

/-- Definitional unfolding of `PaperLib.Computability.costWithin`. -/
theorem costWithin_def (Φ : Code → ℕ →. ℕ) (p : (Code × ℕ) × ℕ) :
    costWithin Φ p = by
      classical
      exact if h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 then Option.some h.choose else Option.none :=
  (rfl)

/-- `costWithin Φ p` equals `some k` iff `k ≤ p.2` and `k ∈ Φ p.1.1 p.1.2`. -/
@[simp, grind =]
theorem costWithin_eq_some_iff {Φ : Code → ℕ →. ℕ} {p : (Code × ℕ) × ℕ} {k : ℕ} :
    costWithin Φ p = Option.some k ↔ k ≤ p.2 ∧ k ∈ Φ p.1.1 p.1.2 := by
  classical
  simp only [costWithin]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hk ↦ hk ▸ h.choose_spec, fun ⟨_, hk⟩ ↦ Part.mem_unique h.choose_spec.2 hk⟩
  · exact Iff.intro (fun hk ↦ by cases hk) (fun ⟨hkB, hk⟩ ↦ (h ⟨k, hkB, hk⟩).elim)

/-- `costWithin Φ p` equals `none` iff no cost `k ≤ p.2` belongs to `Φ p.1.1 p.1.2`. -/
@[grind =]
theorem costWithin_eq_none_iff {Φ : Code → ℕ →. ℕ} {p : (Code × ℕ) × ℕ} :
    costWithin Φ p = Option.none ↔ ∀ k ≤ p.2, k ∉ Φ p.1.1 p.1.2 := by
  classical simp [costWithin]

/-- `costWithin Φ p` is `some` iff there exists a cost `k ≤ p.2` in `Φ p.1.1 p.1.2`. -/
@[grind =]
theorem costWithin_isSome_iff {Φ : Code → ℕ →. ℕ} {p : (Code × ℕ) × ℕ} :
    (costWithin Φ p).isSome = true ↔ ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 := by
  rw [Option.isSome_iff_exists]; simp only [costWithin_eq_some_iff]

section BlumMeasureExplicit

variable (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]

/-- Propositional equality between the halting propositions of `Φ c x` and `c.eval x`. -/
theorem IsBlumMeasure.dom_eq (c : Code) (x : ℕ) : (Φ c x).Dom = (c.eval x).Dom :=
  propext (IsBlumMeasure.dom_iff (Φ := Φ) c x)

/-- Existential membership form of Blum's domain axiom. -/
theorem IsBlumMeasure.mem_dom_iff {c : Code} {x : ℕ} : (∃ k, k ∈ Φ c x) ↔ (c.eval x).Dom := by
  rw [← Part.dom_iff_mem, IsBlumMeasure.dom_iff (Φ := Φ)]

/-- In any Blum complexity measure, the ternary sublevel relation `∃ k ≤ B, k ∈ Φ c x` is a
computable (decidable) predicate of `((c, x), B)`. -/
theorem IsBlumMeasure.computablePred_le :
    ComputablePred fun p : (Code × ℕ) × ℕ ↦ ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 := by
  have hlt : ComputablePred fun p : (Code × ℕ) × ℕ ↦ ∃ k < p.2, k ∈ Φ p.1.1 p.1.2 :=
    ComputablePred.exists_lt (p := fun (q : Code × ℕ) (k : ℕ) ↦ k ∈ Φ q.1 q.2)
      (IsBlumMeasure.computablePred_mem (Φ := Φ))
  have hle : ComputablePred fun p : (Code × ℕ) × ℕ ↦ ∃ k < p.2 + 1, k ∈ Φ p.1.1 p.1.2 := by
    classical
    exact Computable.computablePred
      (hlt.decide.comp (Computable.fst.pair (Computable.succ.comp Computable.snd)))
  exact hle.of_eq fun _ ↦ by simp

/-- For any Blum complexity measure `Φ`, the binary cost functional `(c, x) ↦ Φ c x` is partial
recursive (`Partrec₂ Φ`), computed via unbounded minimization `Nat.rfind` over the decidable
exact-cost graph. -/
theorem IsBlumMeasure.partrec₂ : Partrec₂ Φ := by
  classical
  have hmem : Computable fun p : (Code × ℕ) × ℕ ↦ decide (p.2 ∈ Φ p.1.1 p.1.2) :=
    (IsBlumMeasure.computablePred_mem (Φ := Φ)).decide
  let g : Code × ℕ → ℕ →. Bool := fun q k ↦ Part.some (decide (k ∈ Φ q.1 q.2))
  refine (Partrec.rfind (p := g) hmem.partrec.to₂).of_eq fun q ↦ Part.ext fun k ↦ ?_
  rw [Nat.mem_rfind]
  simp only [g, Part.mem_some_iff, true_eq_decide_iff, false_eq_decide_iff]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, fun hlt hm ↦ hlt.ne (Part.mem_unique hm hk)⟩⟩

/-- Bounded cost extraction `Computability.costWithin Φ` is a total computable function. -/
theorem computable_costWithin : Computable (costWithin Φ) := by
  classical
  have hle : Computable fun p : (Code × ℕ) × ℕ ↦ decide (∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2) :=
    (IsBlumMeasure.computablePred_le Φ).decide
  have hcost := Partrec.cond hle
    (((IsBlumMeasure.partrec₂ Φ).comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)).map (Computable.option_some.comp Computable.snd).to₂)
    (Computable.const Option.none).partrec
  refine hcost.of_eq_tot fun p ↦ ?_
  by_cases h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2
  · obtain ⟨k, hkB, hk⟩ := h
    have hex : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 := ⟨k, hkB, hk⟩
    have hc : costWithin Φ p = Option.some k := costWithin_eq_some_iff.2 ⟨hkB, hk⟩
    simp [hex, hk, hc]
  · have hc : costWithin Φ p = Option.none := costWithin_eq_none_iff.2 (by push Not at h; exact h)
    simp [h, hc]

/-- Total bounded-cost program evaluator `evalWithinCost Φ ((c, x), B)`: tests whether `Φ c x`
halts within resource budget `B`, and if so returns `some y` for the unique halting output
`y ∈ c.eval x` (guaranteed to exist by Blum's domain axiom), otherwise `none`. -/
noncomputable def evalWithinCost : (Code × ℕ) × ℕ → Option ℕ := fun p ↦ by
  classical
  exact if h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 then
    Option.some ((p.1.1.eval p.1.2).get
      ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1
        (Part.dom_iff_mem.2 ⟨h.choose, h.choose_spec.2⟩)))
  else Option.none

/-- Definitional unfolding of `Computability.evalWithinCost`. -/
theorem evalWithinCost_def (p : (Code × ℕ) × ℕ) :
    evalWithinCost Φ p = by
      classical
      exact if h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 then
        Option.some ((p.1.1.eval p.1.2).get
          ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1
            (Part.dom_iff_mem.2 ⟨h.choose, h.choose_spec.2⟩)))
      else Option.none :=
  (rfl)

end BlumMeasureExplicit

section EvalWithinCostSimp

variable {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]

/-- `evalWithinCost Φ p` equals `some y` iff some cost `k ≤ p.2` lies in `Φ p.1.1 p.1.2` and
`y ∈ p.1.1.eval p.1.2`. -/
@[grind =]
theorem evalWithinCost_eq_some_iff {p : (Code × ℕ) × ℕ} {y : ℕ} :
    evalWithinCost Φ p = Option.some y ↔
      (∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2) ∧ y ∈ p.1.1.eval p.1.2 := by
  classical
  simp only [evalWithinCost]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hy ↦ ⟨h, hy ▸ Part.get_mem _⟩,
      fun ⟨_, hy⟩ ↦ (Part.eq_get_iff_mem _ |>.2 hy).symm⟩
  · simp [h]

/-- `evalWithinCost Φ p` equals `none` iff no cost `k ≤ p.2` belongs to `Φ p.1.1 p.1.2`. -/
@[grind =]
theorem evalWithinCost_eq_none_iff {p : (Code × ℕ) × ℕ} :
    evalWithinCost Φ p = Option.none ↔ ∀ k ≤ p.2, k ∉ Φ p.1.1 p.1.2 := by
  classical simp [evalWithinCost]

/-- `evalWithinCost Φ p` is `some` iff there exists a cost `k ≤ p.2` in `Φ p.1.1 p.1.2`. -/
@[grind =]
theorem evalWithinCost_isSome_iff {p : (Code × ℕ) × ℕ} :
    (evalWithinCost Φ p).isSome = true ↔ ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 := by
  rw [Option.isSome_iff_exists]
  simp only [evalWithinCost_eq_some_iff]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun ⟨k, hkB, hk⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1
    ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1 (Part.dom_iff_mem.2 ⟨k, hk⟩))
  exact ⟨y, ⟨k, hkB, hk⟩, hy⟩

/-- Monotonicity of `evalWithinCost` in the resource budget `B`. -/
theorem evalWithinCost_mono {c : Code} {x B₁ B₂ y : ℕ} (hB : B₁ ≤ B₂)
    (hy : evalWithinCost Φ ((c, x), B₁) = Option.some y) :
    evalWithinCost Φ ((c, x), B₂) = Option.some y := by
  obtain ⟨⟨k, hk₁, hk⟩, hyeval⟩ := evalWithinCost_eq_some_iff.1 hy
  exact evalWithinCost_eq_some_iff.2 ⟨⟨k, hk₁.trans hB, hk⟩, hyeval⟩

end EvalWithinCostSimp

/-- Bounded-cost program evaluation `Computability.evalWithinCost Φ` is a total computable
function of `((c, x), B)`. -/
theorem computable_evalWithinCost (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    Computable (evalWithinCost Φ) := by
  classical
  have hle : Computable fun p : (Code × ℕ) × ℕ ↦ decide (∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2) :=
    (IsBlumMeasure.computablePred_le Φ).decide
  have hval := Partrec.cond hle
    ((Code.eval_part.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)).map (Computable.option_some.comp Computable.snd).to₂)
    (Computable.const Option.none).partrec
  refine hval.of_eq_tot fun p ↦ ?_
  by_cases h : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2
  · obtain ⟨k, hkB, hk⟩ := h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1
      ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1 (Part.dom_iff_mem.2 ⟨k, hk⟩))
    have hev : evalWithinCost Φ p = Option.some y := evalWithinCost_eq_some_iff.2 ⟨⟨k, hkB, hk⟩, hy⟩
    have hex : ∃ k ≤ p.2, k ∈ Φ p.1.1 p.1.2 := ⟨k, hkB, hk⟩
    simp [hex, hev, hy]
  · have hev : evalWithinCost Φ p = Option.none :=
      evalWithinCost_eq_none_iff.2 (by push Not at h; exact h)
    simp [h, hev]

section CrossTranslation

/-- Exact-cost cross-measure evaluator `costIfExact Φ Ψ f hf_dom ((c, x), y)`: tests whether
`y ∈ Φ c x`; if so, provided `(f c).eval x` halts whenever `c.eval x` halts, evaluates and returns
`Ψ (f c) x`, and returns `0` otherwise. -/
noncomputable def costIfExact (Φ Ψ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] [IsBlumMeasure Ψ]
    (f : Code → Code) (hf_dom : ∀ c x, (c.eval x).Dom → ((f c).eval x).Dom) :
    (Code × ℕ) × ℕ → ℕ := fun p ↦ by
  classical
  exact if h : p.2 ∈ Φ p.1.1 p.1.2 then
    (Ψ (f p.1.1) p.1.2).get
      ((IsBlumMeasure.dom_iff (Φ := Ψ) (f p.1.1) p.1.2).2
        (hf_dom p.1.1 p.1.2
          ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1 (Part.dom_iff_mem.2 ⟨p.2, h⟩))))
  else 0

/-- Definitional unfolding of `Computability.costIfExact`. -/
theorem costIfExact_def (Φ Ψ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] [IsBlumMeasure Ψ]
    (f : Code → Code) (hf_dom : ∀ c x, (c.eval x).Dom → ((f c).eval x).Dom)
    (p : (Code × ℕ) × ℕ) :
    costIfExact Φ Ψ f hf_dom p = by
      classical
      exact if h : p.2 ∈ Φ p.1.1 p.1.2 then
        (Ψ (f p.1.1) p.1.2).get
          ((IsBlumMeasure.dom_iff (Φ := Ψ) (f p.1.1) p.1.2).2
            (hf_dom p.1.1 p.1.2
              ((IsBlumMeasure.dom_iff (Φ := Φ) p.1.1 p.1.2).1 (Part.dom_iff_mem.2 ⟨p.2, h⟩))))
      else 0 :=
  (rfl)

section CostIfExactLemmas

variable {Φ Ψ : Code → ℕ →. ℕ} [IsBlumMeasure Φ] [IsBlumMeasure Ψ]
  {f : Code → Code} {hf_dom : ∀ c x, (c.eval x).Dom → ((f c).eval x).Dom}

/-- When `p.2 ∉ Φ p.1.1 p.1.2`, `costIfExact Φ Ψ f hf_dom p` defaults to `0`. -/
@[simp, grind =]
theorem costIfExact_of_notMem {p : (Code × ℕ) × ℕ} (h : p.2 ∉ Φ p.1.1 p.1.2) :
    costIfExact Φ Ψ f hf_dom p = 0 := by classical simp [costIfExact, h]

/-- When `y ∈ Φ c x`, `costIfExact Φ Ψ f hf_dom ((c, x), y)` belongs to `Ψ (f c) x`. -/
theorem costIfExact_mem_of_mem {c : Code} {x y : ℕ} (hy : y ∈ Φ c x) :
    costIfExact Φ Ψ f hf_dom ((c, x), y) ∈ Ψ (f c) x := by
  classical simp only [costIfExact, hy, ↓reduceDIte]; exact Part.get_mem _

/-- When `y ∈ Φ c x` and `z ∈ Ψ (f c) x`, `costIfExact Φ Ψ f hf_dom ((c, x), y)` equals `z`. -/
theorem costIfExact_eq_of_mem {c : Code} {x y z : ℕ} (hy : y ∈ Φ c x) (hz : z ∈ Ψ (f c) x) :
    costIfExact Φ Ψ f hf_dom ((c, x), y) = z :=
  Part.mem_unique (costIfExact_mem_of_mem hy) hz

end CostIfExactLemmas

/-- For any computable code transformer `f : Code → Code` preserving halting on `(c, x)`, the
exact-cost cross-translator `costIfExact Φ Ψ f hf_dom` is a total computable function. -/
theorem computable_costIfExact (Φ Ψ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] [IsBlumMeasure Ψ]
    {f : Code → Code} (hf : Computable f)
    (hf_dom : ∀ c x, (c.eval x).Dom → ((f c).eval x).Dom) :
    Computable (costIfExact Φ Ψ f hf_dom) := by
  classical
  have hmem : Computable fun p : (Code × ℕ) × ℕ ↦ decide (p.2 ∈ Φ p.1.1 p.1.2) :=
    (IsBlumMeasure.computablePred_mem (Φ := Φ)).decide
  have hpart := Partrec.cond hmem
    ((IsBlumMeasure.partrec₂ Ψ).comp
      (hf.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst))
    (Computable.const 0).partrec
  refine hpart.of_eq_tot fun p ↦ ?_
  by_cases hp : p.2 ∈ Φ p.1.1 p.1.2
  · simp [hp, costIfExact_mem_of_mem (Ψ := Ψ) (hf_dom := hf_dom) hp]
  · simp [hp]

end CrossTranslation

/-! ### Almost-everywhere bounds, function complexity classes, and 0-1 predicate classes -/

/-- A code `c` runs within resource bound `t : ℕ → ℕ` almost everywhere in `Φ` (written
$\Phi_c \le_{\mathrm{ae}} t$) if `c` is total (`∀ x, (c.eval x).Dom`) and there exists a threshold
`N` such that for every `x ≥ N` some halting cost `k ≤ t x` belongs to `Φ c x`. -/
def RunsWithinAE (Φ : Code → ℕ →. ℕ) (c : Code) (t : ℕ → ℕ) : Prop :=
  (∀ x, (c.eval x).Dom) ∧ ∃ N, ∀ x ≥ N, ∃ k ≤ t x, k ∈ Φ c x

/-- Definitional unfolding of `Computability.RunsWithinAE`. -/
theorem runsWithinAE_def (Φ : Code → ℕ →. ℕ) (c : Code) (t : ℕ → ℕ) :
    RunsWithinAE Φ c t = ((∀ x, (c.eval x).Dom) ∧ ∃ N, ∀ x ≥ N, ∃ k ≤ t x, k ∈ Φ c x) := (rfl)

/-- Equivalence characterization of `PaperLib.Computability.RunsWithinAE`. -/
@[grind =]
theorem runsWithinAE_iff {Φ : Code → ℕ →. ℕ} {c : Code} {t : ℕ → ℕ} :
    RunsWithinAE Φ c t ↔ (∀ x, (c.eval x).Dom) ∧ ∃ N, ∀ x ≥ N, ∃ k ≤ t x, k ∈ Φ c x :=
  Iff.rfl

/-- Filter `∀ᶠ x in Filter.atTop` characterization of `PaperLib.Computability.RunsWithinAE`. -/
theorem runsWithinAE_iff_eventually {Φ : Code → ℕ →. ℕ} {c : Code} {t : ℕ → ℕ} :
    RunsWithinAE Φ c t ↔ (∀ x, (c.eval x).Dom) ∧ ∀ᶠ x in Filter.atTop, ∃ k ≤ t x, k ∈ Φ c x := by
  rw [runsWithinAE_iff, Filter.eventually_atTop]

/-- Every code satisfying `RunsWithinAE Φ c t` is total. -/
theorem RunsWithinAE.dom {Φ : Code → ℕ →. ℕ} {c : Code} {t : ℕ → ℕ}
    (h : RunsWithinAE Φ c t) (x : ℕ) : (c.eval x).Dom :=
  h.1 x

/-- Eventual upper bounds `s ≤ᶠ[atTop] t` preserve `RunsWithinAE`. -/
theorem RunsWithinAE.mono_ae {Φ : Code → ℕ →. ℕ} {c : Code} {s t : ℕ → ℕ}
    (hc : RunsWithinAE Φ c s) (hst : ∃ N, ∀ x ≥ N, s x ≤ t x) :
    RunsWithinAE Φ c t := by
  obtain ⟨hdom, N₁, hN₁⟩ := hc
  obtain ⟨N₂, hN₂⟩ := hst
  refine ⟨hdom, max N₁ N₂, fun x hx ↦ ?_⟩
  obtain ⟨k, hks, hk⟩ := hN₁ x ((le_max_left N₁ N₂).trans hx)
  exact ⟨k, hks.trans (hN₂ x ((le_max_right N₁ N₂).trans hx)), hk⟩

/-- Pointwise inequality `s ≤ t` preserves `RunsWithinAE`. -/
theorem RunsWithinAE.mono {Φ : Code → ℕ →. ℕ} {c : Code} {s t : ℕ → ℕ}
    (hc : RunsWithinAE Φ c s) (hst : s ≤ t) : RunsWithinAE Φ c t :=
  hc.mono_ae ⟨0, fun x _ ↦ hst x⟩

/-- The **Blum function complexity class** $\mathrm{Comp}_\Phi(t)$ of total functions `f : ℕ → ℕ`
computed by some partial recursive code `c` satisfying `RunsWithinAE Φ c t`. -/
def complexityClass (Φ : Code → ℕ →. ℕ) (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {f | ∃ c : Code, (∀ x, f x ∈ c.eval x) ∧ RunsWithinAE Φ c t}

/-- Definitional unfolding of `PaperLib.Computability.complexityClass`. -/
theorem complexityClass_def (Φ : Code → ℕ →. ℕ) (t : ℕ → ℕ) :
    complexityClass Φ t = {f | ∃ c : Code, (∀ x, f x ∈ c.eval x) ∧ RunsWithinAE Φ c t} := (rfl)

/-- Membership characterization of `PaperLib.Computability.complexityClass`. -/
@[grind =]
theorem mem_complexityClass_iff {Φ : Code → ℕ →. ℕ} {t : ℕ → ℕ} {f : ℕ → ℕ} :
    f ∈ complexityClass Φ t ↔ ∃ c : Code, (∀ x, f x ∈ c.eval x) ∧ RunsWithinAE Φ c t :=
  Iff.rfl

/-- `{0, 1}`-valued characteristic function $\chi_P : \mathbb{N} \to \mathbb{N}$ of `P : Set ℕ`. -/
noncomputable def predChar (P : Set ℕ) (x : ℕ) : ℕ := by classical exact if x ∈ P then 1 else 0

/-- Definitional unfolding of `Computability.predChar`. -/
theorem predChar_def (P : Set ℕ) (x : ℕ) :
    predChar P x = by classical exact if x ∈ P then 1 else 0 := (rfl)

/-- `predChar P x` evaluates to `1` when `x ∈ P`. -/
@[simp, grind =]
theorem predChar_of_mem {P : Set ℕ} {x : ℕ} (hx : x ∈ P) : predChar P x = 1 := by
  classical simp [predChar, hx]

/-- `predChar P x` evaluates to `0` when `x ∉ P`. -/
@[simp, grind =]
theorem predChar_of_notMem {P : Set ℕ} {x : ℕ} (hx : x ∉ P) : predChar P x = 0 := by
  classical simp [predChar, hx]

/-- Every value of `predChar P` is at most `1`. -/
theorem predChar_le_one (P : Set ℕ) (x : ℕ) : predChar P x ≤ 1 := by
  by_cases hx : x ∈ P <;> simp [hx]

/-- `predChar P x = 1` holds iff `x ∈ P`. -/
@[simp, grind =]
theorem predChar_eq_one_iff {P : Set ℕ} {x : ℕ} : predChar P x = 1 ↔ x ∈ P := by
  by_cases hx : x ∈ P <;> simp [hx]

/-- `predChar P x = 0` holds iff `x ∉ P`. -/
@[simp, grind =]
theorem predChar_eq_zero_iff {P : Set ℕ} {x : ℕ} : predChar P x = 0 ↔ x ∉ P := by
  by_cases hx : x ∈ P <;> simp [hx]

/-- `predChar P x` takes values exclusively in `{0, 1}`. -/
theorem predChar_eq_one_or_zero (P : Set ℕ) (x : ℕ) : predChar P x = 1 ∨ predChar P x = 0 := by
  by_cases hx : x ∈ P <;> [exact Or.inl (predChar_of_mem hx); exact Or.inr (predChar_of_notMem hx)]

/-- Injectivity of `predChar`: two subsets of `ℕ` agree if and only if their `{0, 1}`
characteristic functions agree. -/
theorem predChar_injective : Function.Injective predChar := fun _ _ h ↦
  Set.ext fun x ↦ by rw [← predChar_eq_one_iff, ← predChar_eq_one_iff, congrFun h x]

/-- A subset `P : Set ℕ` has computable `{0, 1}` characteristic function `predChar P` if and only
if membership `(· ∈ P)` is a computable predicate. -/
@[simp, grind =]
theorem computable_predChar_iff {P : Set ℕ} :
    Computable (predChar P) ↔ ComputablePred (· ∈ P) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Computable.computablePred
      (Primrec.eq.computablePred.decide.comp (h.pair (Computable.const 1)))).of_eq
      fun _ ↦ predChar_eq_one_iff
  · exact (Computable.cond h.decide (Computable.const 1) (Computable.const 0)).of_eq fun x ↦ by
      by_cases hx : x ∈ P <;> simp [hx]

/-- The **Blum $0$-$1$ predicate complexity class** $\mathrm{Pred}_\Phi(t)$ consisting of all
subsets `P : Set ℕ` whose characteristic function `predChar P` belongs to `complexityClass Φ t`. -/
def predComplexityClass (Φ : Code → ℕ →. ℕ) (t : ℕ → ℕ) : Set (Set ℕ) :=
  {P | predChar P ∈ complexityClass Φ t}

/-- Definitional unfolding of `Computability.predComplexityClass`. -/
theorem predComplexityClass_def (Φ : Code → ℕ →. ℕ) (t : ℕ → ℕ) :
    predComplexityClass Φ t = {P | predChar P ∈ complexityClass Φ t} := (rfl)

/-- Membership characterization of `Computability.predComplexityClass`. -/
@[simp, grind =]
theorem mem_predComplexityClass_iff {Φ : Code → ℕ →. ℕ} {t : ℕ → ℕ} {P : Set ℕ} :
    P ∈ predComplexityClass Φ t ↔ predChar P ∈ complexityClass Φ t :=
  Iff.rfl

/-! ### Order calculus, computability, finite/cofinite sets, and halting separation -/

/-- Every function `f ∈ complexityClass Φ t` is a total computable function `ℕ → ℕ`. -/
theorem computable_of_mem_complexityClass {Φ : Code → ℕ →. ℕ} {t f : ℕ → ℕ}
    (hf : f ∈ complexityClass Φ t) : Computable f := by
  obtain ⟨c, hcf, _⟩ := hf
  exact (Code.eval_part.comp (Computable.const c) Computable.id).of_eq_tot hcf

/-- Every predicate `P ∈ predComplexityClass Φ t` is a computable predicate on `ℕ`. -/
theorem computablePred_of_mem_predComplexityClass {Φ : Code → ℕ →. ℕ} {t : ℕ → ℕ} {P : Set ℕ}
    (hP : P ∈ predComplexityClass Φ t) : ComputablePred (· ∈ P) :=
  computable_predChar_iff.1 (computable_of_mem_complexityClass hP)

/-- Eventual monotonicity of Blum function complexity classes. -/
theorem complexityClass_mono_ae {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ}
    (hst : ∃ N, ∀ x ≥ N, s x ≤ t x) : complexityClass Φ s ⊆ complexityClass Φ t :=
  fun _ ⟨c, hcf, hcs⟩ ↦ ⟨c, hcf, hcs.mono_ae hst⟩

/-- Pointwise monotonicity of `complexityClass Φ`. -/
theorem complexityClass_mono {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ} (hst : s ≤ t) :
    complexityClass Φ s ⊆ complexityClass Φ t :=
  complexityClass_mono_ae ⟨0, fun x _ ↦ hst x⟩

/-- Eventual monotonicity of Blum $0$-$1$ predicate complexity classes. -/
theorem predComplexityClass_mono_ae {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ}
    (hst : ∃ N, ∀ x ≥ N, s x ≤ t x) : predComplexityClass Φ s ⊆ predComplexityClass Φ t :=
  fun _ hP ↦ complexityClass_mono_ae hst hP

/-- Pointwise monotonicity of `predComplexityClass Φ`. -/
theorem predComplexityClass_mono {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ} (hst : s ≤ t) :
    predComplexityClass Φ s ⊆ predComplexityClass Φ t :=
  predComplexityClass_mono_ae ⟨0, fun x _ ↦ hst x⟩

/-- Eventual congruence of Blum function complexity classes. -/
theorem complexityClass_congr_ae {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ}
    (hst : ∃ N, ∀ x ≥ N, s x = t x) : complexityClass Φ s = complexityClass Φ t := by
  obtain ⟨N, hN⟩ := hst
  exact Set.Subset.antisymm (complexityClass_mono_ae ⟨N, fun x hx ↦ (hN x hx).le⟩)
    (complexityClass_mono_ae ⟨N, fun x hx ↦ (hN x hx).ge⟩)

/-- Eventual congruence of Blum $0$-$1$ predicate complexity classes. -/
theorem predComplexityClass_congr_ae {Φ : Code → ℕ →. ℕ} {s t : ℕ → ℕ}
    (hst : ∃ N, ∀ x ≥ N, s x = t x) : predComplexityClass Φ s = predComplexityClass Φ t := by
  obtain ⟨N, hN⟩ := hst
  exact Set.Subset.antisymm (predComplexityClass_mono_ae ⟨N, fun x hx ↦ (hN x hx).le⟩)
    (predComplexityClass_mono_ae ⟨N, fun x hx ↦ (hN x hx).ge⟩)

/-- Every finite subset of `ℕ` has computable membership and computable `{0, 1}` characteristic
function, via binary finite-set encoding in `Finset.equivBitIndices`. -/
theorem computable_predChar_of_finite {P : Set ℕ} (hP : P.Finite) : Computable (predChar P) := by
  let u : ℕ := Finset.equivBitIndices.symm hP.toFinset
  exact computable_predChar_iff.2 <|
    (Primrec.mem_equivBitIndices.comp (Primrec.const u) Primrec.id).computablePred.of_eq
      fun x ↦ by simp [u]

/-- Every cofinite subset of `ℕ` has computable `{0, 1}` characteristic function. -/
theorem computable_predChar_of_cofinite {P : Set ℕ} (hP : Pᶜ.Finite) : Computable (predChar P) := by
  classical
  exact computable_predChar_iff.2 <|
    (computable_predChar_iff.1 (computable_predChar_of_finite hP)).not.of_eq fun _ ↦ not_not

/-- Every finite or cofinite subset of `ℕ` has computable membership. -/
theorem computablePred_of_finite_or_cofinite {P : Set ℕ} (hP : P.Finite ∨ Pᶜ.Finite) :
    ComputablePred (· ∈ P) :=
  computable_predChar_iff.1 (hP.elim computable_predChar_of_finite computable_predChar_of_cofinite)

section CodeCost

variable (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]

/-- Total running-time function `x ↦ Φ c x` of any total partial recursive code `c` under a Blum
complexity measure `Φ`. -/
noncomputable def codeCost (c : Code) (hc : ∀ x, (c.eval x).Dom) (x : ℕ) : ℕ :=
  (Φ c x).get ((IsBlumMeasure.dom_iff (Φ := Φ) c x).2 (hc x))

/-- Definitional unfolding of `Computability.codeCost`. -/
theorem codeCost_def (c : Code) (hc : ∀ x, (c.eval x).Dom) (x : ℕ) :
    codeCost Φ c hc x = (Φ c x).get ((IsBlumMeasure.dom_iff (Φ := Φ) c x).2 (hc x)) :=
  (rfl)

/-- `codeCost Φ c hc x` belongs to `Φ c x`. -/
@[simp]
theorem codeCost_mem (c : Code) (hc : ∀ x, (c.eval x).Dom) (x : ℕ) :
    codeCost Φ c hc x ∈ Φ c x :=
  Part.get_mem _

/-- For every total code `c`, its exact running time `codeCost Φ c hc` is computable. -/
theorem computable_codeCost (c : Code) (hc : ∀ x, (c.eval x).Dom) :
    Computable (codeCost Φ c hc) :=
  ((IsBlumMeasure.partrec₂ Φ).comp (Computable.const c) Computable.id).of_eq_tot
    (codeCost_mem Φ c hc)

/-- Every total code `c` runs within its own exact cost `codeCost Φ c hc` everywhere. -/
theorem runsWithinAE_codeCost (c : Code) (hc : ∀ x, (c.eval x).Dom) :
    RunsWithinAE Φ c (codeCost Φ c hc) :=
  ⟨hc, 0, fun x _ ↦ ⟨codeCost Φ c hc x, le_rfl, codeCost_mem Φ c hc x⟩⟩

/-- For every `m : ℕ`, the canonical constant code `Code.const m` computes `fun _ ↦ m` within
its own computable running time. -/
theorem const_mem_complexityClass_codeCost (m : ℕ) :
    (fun _ ↦ m) ∈ complexityClass Φ (codeCost Φ (Code.const m) fun x ↦ by simp) :=
  ⟨Code.const m, fun x ↦ by simp, runsWithinAE_codeCost Φ (Code.const m) fun x ↦ by simp⟩

/-- In particular, `(fun _ ↦ 0)` lies in `complexityClass Φ` at `codeCost Φ (Code.const 0) _`. -/
theorem zero_mem_complexityClass_codeCost :
    (fun _ ↦ 0) ∈ complexityClass Φ (codeCost Φ (Code.const 0) fun x ↦ by simp) :=
  const_mem_complexityClass_codeCost Φ 0

end CodeCost

/-- Equality characterization of `Computability.codeCost`: `codeCost Φ c hc x = k` iff
`k ∈ Φ c x`. -/
theorem codeCost_eq_iff {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ] {c : Code}
    {hc : ∀ x, (c.eval x).Dom} {x k : ℕ} :
    codeCost Φ c hc x = k ↔ k ∈ Φ c x :=
  ⟨fun hk ↦ hk ▸ codeCost_mem Φ c hc x, fun hk ↦ Part.mem_unique (codeCost_mem Φ c hc x) hk⟩

private lemma eval_zero_eq_some (x : ℕ) : Code.zero.eval x = Part.some 0 := by
  change (Code.const 0).eval x = Part.some 0
  exact Code.eval_const 0 x

/-- No uncomputable function can belong to `complexityClass Φ t` for any resource bound `t`. -/
theorem notMem_complexityClass_of_not_computable {Φ : Code → ℕ →. ℕ} {t f : ℕ → ℕ}
    (hf : ¬ Computable f) : f ∉ complexityClass Φ t :=
  fun hmem ↦ hf (computable_of_mem_complexityClass hmem)

/-- No undecidable predicate can belong to `predComplexityClass Φ t` for any resource bound `t`. -/
theorem notMem_predComplexityClass_of_not_computablePred {Φ : Code → ℕ →. ℕ} {t : ℕ → ℕ}
    {P : Set ℕ} (hP : ¬ ComputablePred (· ∈ P)) : P ∉ predComplexityClass Φ t :=
  fun hmem ↦ hP (computablePred_of_mem_predComplexityClass hmem)

/-- For every resource bound `t : ℕ → ℕ`, the diagonal halting set lies outside
`predComplexityClass Φ t`, and its characteristic function lies outside `complexityClass Φ t`. -/
theorem notMem_predComplexityClass_halting (Φ : Code → ℕ →. ℕ) (t : ℕ → ℕ) :
    {e : ℕ | ((ofNat Code e).eval e).Dom} ∉ predComplexityClass Φ t ∧
      predChar {e : ℕ | ((ofNat Code e).eval e).Dom} ∉ complexityClass Φ t := by
  have hnot_comp : ¬ ComputablePred (fun e : ℕ ↦ ((ofNat Code e).eval e).Dom) := by
    simpa only [Nat.Partrec.mem_diagonalHaltingSet] using
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
  have hnot : {e : ℕ | ((ofNat Code e).eval e).Dom} ∉ predComplexityClass Φ t :=
    notMem_predComplexityClass_of_not_computablePred hnot_comp
  exact ⟨hnot, hnot⟩

/-- For every Blum measure `Φ`, every constant `m : ℕ` is computed by `Code.const m`, and there
exists a computable bound `t₀` whose complexity class contains `x ↦ 0` while omitting the diagonal
halting characteristic function. -/
theorem exists_computable_bound_const_mem_complexityClass (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ] :
    (∀ m x, m ∈ (Code.const m).eval x) ∧
      ∃ t₀ : ℕ → ℕ, Computable t₀ ∧ (fun _ ↦ 0) ∈ complexityClass Φ t₀ ∧
        predChar {e : ℕ | ((ofNat Code e).eval e).Dom} ∉ complexityClass Φ t₀ :=
  ⟨fun m x ↦ by simp, codeCost Φ (Code.const 0) fun x ↦ by simp,
    computable_codeCost Φ (Code.const 0) fun x ↦ by simp, zero_mem_complexityClass_codeCost Φ,
    (notMem_predComplexityClass_halting Φ _).2⟩

/-! ### Canonical step-fuel Blum measure on `Nat.Partrec.Code` -/

/-- The **canonical step-fuel Blum measure** $\Phi^{\mathrm{step}}_c(x)$ on `Nat.Partrec.Code`:
returns via `Nat.rfind` the least fuel parameter `k : ℕ` for which `Code.evaln k c x` halts, and
diverges when `c.eval x` diverges. -/
def stepBlumMeasure : Code → ℕ →. ℕ := fun c x ↦
  Nat.rfind fun k ↦ Part.some (Code.evaln k c x).isSome

/-- Definitional unfolding of `Computability.stepBlumMeasure`. -/
theorem stepBlumMeasure_def (c : Code) (x : ℕ) :
    stepBlumMeasure c x = Nat.rfind fun k ↦ Part.some (Code.evaln k c x).isSome := (rfl)

/-- Membership characterization of `PaperLib.Computability.stepBlumMeasure`:
`k ∈ stepBlumMeasure c x` iff `Code.evaln k c x` halts and `Code.evaln j c x = none` for every
`j < k`. -/
@[grind =]
theorem mem_stepBlumMeasure_iff {c : Code} {x k : ℕ} :
    k ∈ stepBlumMeasure c x ↔
      (Code.evaln k c x).isSome = true ∧ ∀ j < k, Code.evaln j c x = Option.none := by
  let g : ℕ →. Bool := fun n ↦ Part.some (Code.evaln n c x).isSome
  change k ∈ Nat.rfind g ↔ _
  rw [Nat.mem_rfind]
  simp only [g, Part.mem_some_iff]
  refine ⟨fun ⟨hk, hmin⟩ ↦ ⟨hk.symm, fun j hj ↦ ?_⟩,
    fun ⟨hk, hmin⟩ ↦ ⟨hk.symm, fun {j} hj ↦ by simp [hmin j hj]⟩⟩
  cases hjeq : Code.evaln j c x with
  | none => rfl
  | some _ => cases hjeq ▸ (hmin hj).symm

/-- Predecessor characterization of the canonical step-fuel measure: `k ∈ stepBlumMeasure c x`
holds if and only if `Code.evaln k c x` succeeds and either `k = 0` or
`Code.evaln (k - 1) c x = none`. -/
theorem mem_stepBlumMeasure_iff_pred {c : Code} {x k : ℕ} :
    k ∈ stepBlumMeasure c x ↔
      (Code.evaln k c x).isSome = true ∧ (k = 0 ∨ Code.evaln (k - 1) c x = Option.none) := by
  rw [mem_stepBlumMeasure_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun hpred j hj ↦ ?_⟩
  · rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr (hmin k (Nat.lt_succ_self k))
  · rcases hpred with rfl | hpred
    · exact (Nat.not_lt_zero j hj).elim
    · cases hj' : Code.evaln j c x with
      | none => rfl
      | some y =>
        have hy : y ∈ Code.evaln (k - 1) c x := Code.evaln_mono (Nat.le_sub_one_of_lt hj) hj'
        rw [Option.mem_def, hpred] at hy
        cases hy

/-- Every defined step-fuel cost strictly bounds the input size: `x + 1 ≤ k`. -/
theorem succ_le_of_mem_stepBlumMeasure {c : Code} {x k : ℕ}
    (hk : k ∈ stepBlumMeasure c x) : x + 1 ≤ k := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_stepBlumMeasure_iff.1 hk).1
  exact Code.evaln_bound hy

/-- Exact domain agreement for `stepBlumMeasure`: `(stepBlumMeasure c x).Dom ↔ (c.eval x).Dom`. -/
@[simp, grind =]
theorem dom_stepBlumMeasure_iff (c : Code) (x : ℕ) :
    (stepBlumMeasure c x).Dom ↔ (c.eval x).Dom := by
  let g : ℕ →. Bool := fun k ↦ Part.some (Code.evaln k c x).isSome
  change (Nat.rfind g).Dom ↔ (c.eval x).Dom
  rw [Nat.rfind_dom, Part.dom_iff_mem]
  simp only [g, Part.mem_some_iff, Part.some_dom, implies_true, and_true, Code.evaln_complete]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨_, k, hk⟩ ↦ ⟨k, Option.mem_def.1 hk ▸ rfl⟩⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk.symm
  exact ⟨y, k, hy⟩

/-- The ternary exact-cost relation `k ∈ stepBlumMeasure c x` is primitive recursive. -/
theorem primrecPred_mem_stepBlumMeasure :
    PrimrecPred fun p : (Code × ℕ) × ℕ ↦ p.2 ∈ stepBlumMeasure p.1.1 p.1.2 := by
  have hev_k : Primrec fun p : (Code × ℕ) × ℕ ↦ (Code.evaln p.2 p.1.1 p.1.2).isSome :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)))
  have hev_pred : Primrec fun p : (Code × ℕ) × ℕ ↦ !(Code.evaln (p.2 - 1) p.1.1 p.1.2).isSome :=
    Primrec.not.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((Primrec.pred.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst))))
  have hcomb := Primrec.and.comp hev_k
    (Primrec.or.comp (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide hev_pred)
  refine ⟨fun p ↦ Classical.propDecidable _, ?_⟩
  classical
  refine hcomb.of_eq fun p ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, decide_eq_true_eq]
  exact mem_stepBlumMeasure_iff_pred.symm

/-- The canonical fuel-bounded step measure `stepBlumMeasure` satisfies Blum's axioms. -/
instance instIsBlumMeasureStep : IsBlumMeasure stepBlumMeasure where
  dom_iff := dom_stepBlumMeasure_iff
  computablePred_mem := primrecPred_mem_stepBlumMeasure.computablePred

/-- On the constant zero code `Code.zero`, the canonical step-fuel cost at input `x` is `x + 1`. -/
@[simp, grind =]
theorem stepBlumMeasure_zero (x : ℕ) : stepBlumMeasure Code.zero x = Part.some (x + 1) := by
  refine Part.eq_some_iff.2 (mem_stepBlumMeasure_iff_pred.2 ⟨by simp [Code.evaln], ?_⟩)
  rcases x with _ | x <;> simp [Code.evaln]

/-- The constant zero function `fun _ ↦ 0` belongs to `complexityClass stepBlumMeasure (· + 1)`. -/
theorem zero_mem_complexityClass_stepBlumMeasure_succ :
    (fun _ ↦ 0) ∈ complexityClass stepBlumMeasure (· + 1) :=
  ⟨Code.zero, fun x ↦ by rw [eval_zero_eq_some]; exact Part.mem_some 0,
    ⟨fun x ↦ by rw [eval_zero_eq_some]; exact Part.some_dom 0,
      0, fun x _ ↦ ⟨x + 1, le_rfl, by simp⟩⟩⟩

/-- No code can run within bound `id` (`x ↦ x`) almost everywhere under `stepBlumMeasure`. -/
theorem not_runsWithinAE_stepBlumMeasure_id (c : Code) :
    ¬ RunsWithinAE stepBlumMeasure c id := fun ⟨_, N, hN⟩ ↦
  let ⟨_, hkN, hk⟩ := hN N le_rfl
  Nat.not_succ_le_self N ((succ_le_of_mem_stepBlumMeasure hk).trans hkN)

/-- At the identity bound `x ↦ x`, the canonical step-fuel complexity class is empty. -/
@[simp, grind =]
theorem complexityClass_stepBlumMeasure_id : complexityClass stepBlumMeasure id = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨c, _, hc⟩ ↦ not_runsWithinAE_stepBlumMeasure_id c hc

/-- At the identity bound `x ↦ x`, the canonical step-fuel $0$-$1$ predicate class is empty. -/
@[simp, grind =]
theorem predComplexityClass_stepBlumMeasure_id : predComplexityClass stepBlumMeasure id = ∅ := by
  ext P; simp

/-- Non-vacuity witness: there exists a Blum complexity measure on `Code → ℕ →. ℕ`. -/
theorem exists_isBlumMeasure : ∃ Φ : Code → ℕ →. ℕ, IsBlumMeasure Φ :=
  ⟨stepBlumMeasure, inferInstance⟩

/-- Non-tautology witness: not every functional `Code → ℕ →. ℕ` is a Blum complexity measure. -/
theorem exists_not_isBlumMeasure : ∃ Φ : Code → ℕ →. ℕ, ¬ IsBlumMeasure Φ :=
  ⟨fun _ _ ↦ Part.none, fun h ↦ Part.not_none_dom
    ((h.dom_iff Code.zero 0).2 (by rw [eval_zero_eq_some]; exact Part.some_dom 0))⟩

/-! ### Blum's Arbitrary Computable Lower-Bound Theorem for 0-1 Predicates -/

section ArbitraryLowerBound

private lemma list_find?_congr {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    cases q x
    · exact list_find?_congr fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    · rfl

private lemma computable_list_map_range {α : Type*} [Primcodable α]
    {b : α → ℕ} {f : α → ℕ → Bool} (hb : Computable b) (hf : Computable₂ f) :
    Computable fun a : α ↦ (List.range (b a)).map (f a) := by
  refine (Computable.nat_rec hb (Computable.const ([] : List Bool))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction b a with
  | zero => rfl
  | succ k ih =>
    change (Nat.rec _ _ k) ++ [f a k] = _
    rw [ih, List.range_succ, List.map_append, List.map_singleton]

/-- Finding the first element of `List.range (b a)` satisfying a computable binary predicate `p a`
is a total computable function of `a`. -/
theorem computable_find_range {α : Type*} [Primcodable α]
    {b : α → ℕ} {p : α → ℕ → Bool} (hb : Computable b) (hp : Computable₂ p) :
    Computable fun a : α ↦ (List.range (b a)).find? (p a) := by
  have hflags : Computable fun a : α ↦ (List.range (b a)).map (p a) :=
    computable_list_map_range hb hp
  have hidx : Primrec fun l : List Bool ↦
      (List.range l.length).find? fun i ↦ l.getD i false :=
    Primrec.list_find? (Primrec.list_range.comp Primrec.list_length)
      (((Primrec.list_getD false).comp Primrec.fst Primrec.snd).to₂)
  refine (hidx.to_comp.comp hflags).of_eq fun a ↦ ?_
  rw [List.length_map, List.length_range]
  exact list_find?_congr fun i hi ↦ by simp [List.getD, List.mem_range.1 hi]

private noncomputable def cancelPick (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (g : ℕ → ℕ) (x C : ℕ) : Option ℕ :=
  (List.range (x + 1)).find? fun e ↦
    !C.testBit e && (evalWithinCost Φ ((ofNat Code e, x), g x)).isSome

private noncomputable def cancelState (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => match cancelPick Φ g x (cancelState Φ g x) with
    | Option.none => cancelState Φ g x
    | Option.some e => cancelState Φ g x ||| 2 ^ e

private noncomputable def cancelBit (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  match cancelPick Φ g x (cancelState Φ g x) with
  | Option.none => 0
  | Option.some e => if (evalWithinCost Φ ((ofNat Code e, x), g x)).getD 0 = 0 then 1 else 0

private lemma computable_cancelPick (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {g : ℕ → ℕ} (hg : Computable g) :
    Computable fun q : ℕ × ℕ ↦ cancelPick Φ g q.1 q.2 := by
  refine computable_find_range (Computable.succ.comp Computable.fst) ?_
  have hev : Computable fun r : (ℕ × ℕ) × ℕ ↦
      evalWithinCost Φ ((ofNat Code r.2, r.1.1), g r.1.1) :=
    (computable_evalWithinCost Φ).comp
      ((((Computable.ofNat Code).comp Computable.snd).pair
        (Computable.fst.comp Computable.fst)).pair (hg.comp (Computable.fst.comp Computable.fst)))
  exact (Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp
      (Primrec.nat_testBit.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
    (Primrec.option_isSome.to_comp.comp hev)).to₂

private lemma computable_cancelState (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {g : ℕ → ℕ} (hg : Computable g) : Computable (cancelState Φ g) := by
  have hpick := computable_cancelPick Φ hg
  let step : ℕ → ℕ × ℕ → ℕ := fun _ q ↦
    Option.casesOn (cancelPick Φ g q.1 q.2) q.2 fun e ↦ q.2 ||| 2 ^ e
  have hstep : Computable₂ step := Computable₂.mk <| (Computable.option_casesOn
    (o := fun r : ℕ × (ℕ × ℕ) ↦ cancelPick Φ g r.2.1 r.2.2) (hpick.comp Computable.snd)
    (Computable.snd.comp Computable.snd)
    ((Primrec.nat_lor.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Primrec.nat_pow.to_comp.comp (Computable.const 2) Computable.snd)).to₂)).of_eq fun _ ↦ rfl
  refine (Computable.nat_rec Computable.id (Computable.const 0) hstep).of_eq fun x ↦ ?_
  dsimp only [id_eq]
  induction x with
  | zero => rfl
  | succ x ih =>
    change step x (x, _) = _
    rw [ih]; simp only [step, cancelState]
    cases cancelPick Φ g x (cancelState Φ g x) <;> rfl

private lemma computable_cancelBit (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {g : ℕ → ℕ} (hg : Computable g) : Computable (cancelBit Φ g) := by
  have hpick : Computable fun x : ℕ ↦ cancelPick Φ g x (cancelState Φ g x) :=
    (computable_cancelPick Φ hg).comp (Computable.id.pair (computable_cancelState Φ hg))
  have hev : Computable fun q : ℕ × ℕ ↦
      (evalWithinCost Φ ((ofNat Code q.2, q.1), g q.1)).getD 0 :=
    Computable.option_getD ((computable_evalWithinCost Φ).comp
      ((((Computable.ofNat Code).comp Computable.snd).pair Computable.fst).pair
        (hg.comp Computable.fst))) (Computable.const 0)
  have hzero : Computable fun q : ℕ × ℕ ↦
      decide ((evalWithinCost Φ ((ofNat Code q.2, q.1), g q.1)).getD 0 = 0) :=
    (Primrec.eq.computablePred.decide.comp (hev.pair (Computable.const 0))).of_eq fun _ ↦ rfl
  refine (Computable.option_casesOn hpick (Computable.const 0)
    (Computable.cond hzero (Computable.const 1) (Computable.const 0)).to₂).of_eq fun x ↦ ?_
  simp only [cancelBit]
  cases cancelPick Φ g x (cancelState Φ g x) with
  | none => rfl
  | some _ => simp only [Bool.cond_decide]

private lemma cancelBit_eq_zero_or_one (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (g : ℕ → ℕ) (x : ℕ) : cancelBit Φ g x = 0 ∨ cancelBit Φ g x = 1 := by
  simp only [cancelBit]
  cases cancelPick Φ g x (cancelState Φ g x) with
  | none => exact Or.inl rfl
  | some _ => dsimp only; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma cancelPick_mem_spec {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {g : ℕ → ℕ} {x C e : ℕ} (h : cancelPick Φ g x C = Option.some e) :
    e ≤ x ∧ C.testBit e = false ∧ ∃ k ≤ g x, k ∈ Φ (ofNat Code e) x := by
  have hflt := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', evalWithinCost_isSome_iff] at hflt
  exact ⟨Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_of_find?_eq_some h)), hflt.1, hflt.2⟩

private lemma cancelPick_isSome_of_active {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {g : ℕ → ℕ} {x C e : ℕ} (he : e ≤ x) (hbit : C.testBit e = false)
    (hk : ∃ k ≤ g x, k ∈ Φ (ofNat Code e) x) :
    ∃ j ≤ e, cancelPick Φ g x C = Option.some j := by
  have hisSome : (evalWithinCost Φ ((ofNat Code e, x), g x)).isSome = true :=
    evalWithinCost_isSome_iff.2 hk
  by_contra hno
  push Not at hno
  cases hfind : cancelPick Φ g x C with
  | none =>
    have hall := List.find?_eq_none.1 hfind e (List.mem_range.2 (Nat.lt_succ_of_le he))
    simp [hbit, hisSome] at hall
  | some j =>
    have hj_gt : e < j := lt_of_not_ge fun hje ↦ hno j hje hfind
    obtain ⟨_, as, bs, hrange, hbefore⟩ := List.find?_eq_some_iff_append.1 hfind
    have hemem : e ∈ List.range (x + 1) := List.mem_range.2 (Nat.lt_succ_of_le he)
    rw [hrange, List.mem_append, List.mem_cons] at hemem
    rcases hemem with heas | rfl | hebs
    · have hbf := hbefore e heas
      simp [hbit, hisSome] at hbf
    · exact hj_gt.false
    · have hsorted := (List.sortedLT_range (x + 1)).pairwise
      rw [hrange, List.pairwise_append] at hsorted
      exact (hj_gt.trans ((List.pairwise_cons.1 hsorted.2.1).1 e hebs)).false

private lemma testBit_cancelState_mono {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {g : ℕ → ℕ} {i x y : ℕ} (hxy : x ≤ y) (hx : (cancelState Φ g x).testBit i = true) :
    (cancelState Φ g y).testBit i = true := by
  induction hxy with
  | refl => exact hx
  | step _ ih =>
    rename_i m _; simp only [cancelState]
    cases cancelPick Φ g m (cancelState Φ g m) <;> simp [ih]

private lemma testBit_cancelState_succ_iff {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {g : ℕ → ℕ} {x i : ℕ} :
    (cancelState Φ g (x + 1)).testBit i = true ↔
      (cancelState Φ g x).testBit i = true ∨
        cancelPick Φ g x (cancelState Φ g x) = Option.some i := by
  simp only [cancelState]
  cases cancelPick Φ g x (cancelState Φ g x) with
  | none => simp
  | some e =>
    simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      Option.some.injEq, eq_comm (a := e)]

private lemma exists_stage_of_testBit_cancelState {Φ : Code → ℕ →. ℕ} [IsBlumMeasure Φ]
    {g : ℕ → ℕ} {y i : ℕ} (hi : (cancelState Φ g y).testBit i = true) :
    ∃ x < y, cancelPick Φ g x (cancelState Φ g x) = Option.some i := by
  induction y with
  | zero => simp [cancelState] at hi
  | succ y ih =>
    rcases testBit_cancelState_succ_iff.1 hi with hy | hpick
    · obtain ⟨x, hxy, hx⟩ := ih hy
      exact ⟨x, Nat.lt_succ_of_lt hxy, hx⟩
    · exact ⟨y, Nat.lt_succ_self y, hpick⟩

/-- **Blum's Arbitrary Computable Lower-Bound Theorem for $0$-$1$ Predicates**: for any Blum
complexity measure `Φ` and any total computable function `g : ℕ → ℕ`, there exists a computable
predicate `P : Set ℕ` such that for every code `c : Code` computing `predChar P`, all sufficiently
large inputs `x` satisfy `g x < k` for every `k ∈ Φ c x`. -/
theorem exists_computablePred_eventually_gt_of_computable (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ P : Set ℕ, ComputablePred (· ∈ P) ∧
      ∀ c : Code, (∀ x, predChar P x ∈ c.eval x) →
        ∃ N, ∀ x ≥ N, ∀ k ∈ Φ c x, g x < k := by
  let P : Set ℕ := {x | cancelBit Φ g x = 1}
  have hchar : predChar P = cancelBit Φ g := funext fun x ↦ by
    rcases cancelBit_eq_zero_or_one Φ g x with h0 | h1
    · rw [predChar_of_notMem (by simp [P, h0]), h0]
    · rw [predChar_of_mem h1, h1]
  refine ⟨P, computable_predChar_iff.1 (hchar ▸ computable_cancelBit Φ hg), fun c hc ↦ ?_⟩
  let e : ℕ := encode c
  have he_code : ofNat Code e = c := ofNat_encode c
  have he_never : ∀ y, (cancelState Φ g y).testBit e = false := fun y ↦ by
    by_contra htrue
    obtain ⟨x, _, hpick⟩ :=
      exists_stage_of_testBit_cancelState (Bool.eq_true_of_not_eq_false htrue)
    obtain ⟨_, _, k, hkg, hk⟩ := cancelPick_mem_spec hpick
    rw [he_code] at hk
    have heval : evalWithinCost Φ ((ofNat Code e, x), g x) = Option.some (predChar P x) := by
      rw [he_code]; exact evalWithinCost_eq_some_iff.2 ⟨⟨k, hkg, hk⟩, hc x⟩
    have hdiag : cancelBit Φ g x = if predChar P x = 0 then 1 else 0 := by
      simp [cancelBit, hpick, heval]
    rw [← congrFun hchar x] at hdiag
    rcases predChar_eq_one_or_zero P x with h1 | h0
    · simp [h1] at hdiag
    · simp [h0] at hdiag
  have hbound : ∃ N₀, ∀ i < e, ∀ y,
      (cancelState Φ g y).testBit i = true → (cancelState Φ g N₀).testBit i = true := by
    classical
    let stageOf : ℕ → ℕ := fun i ↦
      if h : ∃ y, (cancelState Φ g y).testBit i = true then Nat.find h else 0
    refine ⟨(Finset.range e).sup stageOf, fun i hie y hiy ↦ ?_⟩
    have hex : ∃ z, (cancelState Φ g z).testBit i = true := ⟨y, hiy⟩
    have hspec : (cancelState Φ g (stageOf i)).testBit i = true := by
      simp only [stageOf, hex, ↓reduceDIte]; exact Nat.find_spec hex
    exact testBit_cancelState_mono (Finset.le_sup (f := stageOf) (Finset.mem_range.2 hie)) hspec
  obtain ⟨N₀, hN₀⟩ := hbound
  refine ⟨max N₀ e, fun x hx k hk ↦ ?_⟩
  by_contra hnotgt
  have hN₀x : N₀ ≤ x := (le_max_left N₀ e).trans hx
  obtain ⟨j, hje, hpickj⟩ := cancelPick_isSome_of_active ((le_max_right N₀ e).trans hx)
    (he_never x) ⟨k, Nat.le_of_not_lt hnotgt, he_code.symm ▸ hk⟩
  have hj_uncanc : (cancelState Φ g x).testBit j = false := (cancelPick_mem_spec hpickj).2.1
  have hj_canc : (cancelState Φ g (x + 1)).testBit j = true :=
    testBit_cancelState_succ_iff.2 (Or.inr hpickj)
  rcases hje.lt_or_eq with hjlt | rfl
  · have hj_at_x := testBit_cancelState_mono hN₀x (hN₀ j hjlt (x + 1) hj_canc)
    rw [hj_uncanc] at hj_at_x; cases hj_at_x
  · rw [he_never (x + 1)] at hj_canc; cases hj_canc

/-- Class-exclusion corollary of Blum's arbitrary lower-bound theorem: for every Blum complexity
measure `Φ` and every total computable resource bound `g : ℕ → ℕ`, there exists a computable
predicate `P : Set ℕ` with `P ∉ predComplexityClass Φ g` and `predChar P ∉ complexityClass Φ g`. -/
theorem exists_computablePred_notMem_predComplexityClass (Φ : Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ P : Set ℕ, ComputablePred (· ∈ P) ∧
      P ∉ predComplexityClass Φ g ∧ predChar P ∉ complexityClass Φ g := by
  obtain ⟨P, hPcomp, hlow⟩ := exists_computablePred_eventually_gt_of_computable Φ hg
  have hnot : P ∉ predComplexityClass Φ g := fun ⟨c, hc, _, M, hM⟩ ↦ by
    obtain ⟨N, hN⟩ := hlow c hc
    obtain ⟨k, hkg, hk⟩ := hM (max M N) (le_max_left M N)
    exact (hN (max M N) (le_max_right M N) k hk).not_ge hkg
  exact ⟨P, hPcomp, hnot, hnot⟩

end ArbitraryLowerBound

end PaperLib.Computability
