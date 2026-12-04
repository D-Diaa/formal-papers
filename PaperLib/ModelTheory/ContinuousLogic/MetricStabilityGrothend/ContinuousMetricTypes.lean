module

public import PaperLib.ModelTheory.ContinuousLogic.MetricUltraproduct.ContinuousLosCompactness
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuous Theories, Type Spaces, Type Metric, and Stone–Weierstrass Definability

Develops continuous first-order theories, complete type spaces, the type metric, and continuous
definable predicates directly on the canonical bounded complete continuous-logic carriers from
`ModelTheory.AECContinuousRobinson`:
1. Variable relabeling (`relabelTerm`, `relabelFormula`) and finite formula combinators
   (`maxListForm`, `infLast`, `infN`).
2. `ContinuousTheory`, `ModelsTheory`, `completeTheory`, `IsCompleteContinuousTheory`, and
   preservation of theories under `MetricUltraproduct`.
3. `realizedType`, `RealizedTypes`, `CompleteContinuousType` with its compact Hausdorff logic
   topology (`TopologicalSpace`, `T2Space`, `CompactSpace`,
   `CompleteContinuousType.eval_continuous`), compactness realization
   (`continuousCompactness_realize_type`), the type metric (`typeDist`, `typeDist_def`,
   `typeDistMetricSpace`), and topology refinement
   (`formulaTypeEval_uniformContinuous_typeDist`, `typeDist_refines_logicTopology`).
4. `ContinuousDefinablePred`, the Stone–Weierstrass uniform-approximation characterization
   `continuousDefinablePred_uniformLimit_formulas`, and a non-degenerate witness on
   `HilbertUnitBall ℝ`.
All results are proved under standard Lean axioms.
-/

open Filter Topology
open ModelTheory.AECContinuousRobinson

namespace ModelTheory.GrothendieckKeislerVaught

universe u v w w' m

public section

/-! ### 1. Variable Relabeling and Formula Combinators -/

/-- Relabeling variables in a continuous term along `g : Fin n → Fin k`. -/
def relabelTerm {L : ContinuousSignature.{u, v}} {n k : ℕ} (g : Fin n → Fin k) :
    ContinuousTerm L n → ContinuousTerm L k
  | .var j => .var (g j)
  | .func f ts => .func f (fun i ↦ relabelTerm g (ts i))

@[simp] theorem evalTerm_relabelTerm {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n k : ℕ} (g : Fin n → Fin k) (t : ContinuousTerm L n)
    (v : Fin k → M) :
    evalTerm (M := M) (relabelTerm g t) v = evalTerm (M := M) t (v ∘ g) := by
  induction t with
  | var _ => simp [relabelTerm]
  | func f ts ih => simp [relabelTerm, ih]

private def liftFin {n k : ℕ} (g : Fin n → Fin k) : Fin (n + 1) → Fin (k + 1) :=
  Fin.lastCases (Fin.last k) (fun j ↦ (g j).castSucc)

private lemma snoc_comp_liftFin {M : Type*} {n k : ℕ} (g : Fin n → Fin k) (v : Fin k → M)
    (a : M) : Fin.snoc v a ∘ liftFin g = Fin.snoc (v ∘ g) a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [liftFin]

/-- Relabeling free variables in a continuous formula along `g : Fin n → Fin k`. -/
def relabelFormula {L : ContinuousSignature.{u, v}} :
    {n k : ℕ} → (Fin n → Fin k) → ContinuousFormula L n → ContinuousFormula L k
  | _, _, g, .distEq t₁ t₂ => .distEq (relabelTerm g t₁) (relabelTerm g t₂)
  | _, _, g, .pred P ts => .pred P (fun i ↦ relabelTerm g (ts i))
  | _, _, g, .connective c hc fs => .connective c hc (fun i ↦ relabelFormula g (fs i))
  | _, _, g, .sup φ => .sup (relabelFormula (liftFin g) φ)
  | _, _, g, .inf φ => .inf (relabelFormula (liftFin g) φ)

@[simp] theorem evalFormula_relabelFormula {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n k : ℕ} (g : Fin n → Fin k) (φ : ContinuousFormula L n)
    (v : Fin k → M) :
    evalFormula (M := M) (relabelFormula g φ) v = evalFormula (M := M) φ (v ∘ g) := by
  induction φ generalizing k with
  | distEq _ _ => simp [relabelFormula]
  | pred _ _ => simp [relabelFormula]
  | connective c hc fs ih =>
    simp only [relabelFormula, evalFormula_connective]
    congr 1; congr 1; funext i; exact Subtype.ext (ih i g v)
  | sup φ ih =>
    simp only [relabelFormula, evalFormula_sup]
    congr 1; funext a; rw [ih (liftFin g) (Fin.snoc v a), snoc_comp_liftFin]
  | inf φ ih =>
    simp only [relabelFormula, evalFormula_inf]
    congr 1; funext a; rw [ih (liftFin g) (Fin.snoc v a), snoc_comp_liftFin]

/-- Finite pointwise maximum of a list of continuous formulas. -/
def maxListForm {L : ContinuousSignature.{u, v}} {n : ℕ}
    (l : List (ContinuousFormula L n)) : ContinuousFormula L n :=
  l.foldr ContinuousFormula.max (ContinuousFormula.const ⟨0, le_rfl, zero_le_one⟩)

theorem eval_maxListForm_le {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n : ℕ} (v : Fin n → M)
    (l : List (ContinuousFormula L n)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ φ ∈ l, evalFormula (M := M) φ v ≤ r) :
    evalFormula (M := M) (maxListForm l) v ≤ r := by
  induction l with
  | nil => simpa [maxListForm] using hr
  | cons φ _ ih =>
    simpa [maxListForm] using max_le (h φ (by simp)) (ih fun θ hθ ↦ h θ (by simp [hθ]))

theorem le_eval_maxListForm {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n : ℕ} (v : Fin n → M)
    (l : List (ContinuousFormula L n)) {φ : ContinuousFormula L n}
    (hφ : φ ∈ l) : evalFormula (M := M) φ v ≤ evalFormula (M := M) (maxListForm l) v := by
  induction l with
  | nil => simp at hφ
  | cons _ _ ih =>
    simp only [maxListForm, List.foldr_cons, evalFormula_max]
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private lemma fin_snoc_append {M : Type*} {p k : ℕ} (bs : Fin p → M) (cs : Fin k → M) (x : M) :
    Fin.snoc (Fin.append bs cs) x = Fin.append bs (Fin.snoc cs x) := by
  funext i; refine Fin.addCases (m := p) (n := k + 1) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc from rfl,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]; refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · rw [Fin.snoc_last, show Fin.natAdd p (Fin.last k) = Fin.last (p + k) from Fin.ext rfl]
      exact Fin.snoc_last (α := fun _ ↦ M) x (Fin.append bs cs)
    · rw [Fin.snoc_castSucc, show Fin.natAdd p l.castSucc = (Fin.natAdd p l).castSucc from rfl,
        Fin.snoc_castSucc, Fin.append_right]

/-- Quantifies out the last `k` variables of an `(p + k)`-variable formula by iterated `inf`. -/
def infLast {L : ContinuousSignature.{u, v}} {p : ℕ} :
    {k : ℕ} → ContinuousFormula L (p + k) → ContinuousFormula L p
  | 0, φ => φ
  | _ + 1, φ => infLast (.inf φ)

theorem eval_infLast_le {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {p : ℕ} :
    ∀ {k : ℕ} (φ : ContinuousFormula L (p + k)) (b : Fin p → M) (c : Fin k → M),
      evalFormula (M := M) (infLast φ) b ≤ evalFormula (M := M) φ (Fin.append b c)
  | 0, _, b, c => by
    have h : Fin.append b c = b := funext fun j ↦ Fin.append_left b c j
    rw [h]; exact le_rfl
  | k + 1, φ, b, c => (eval_infLast_le (.inf φ) b (Fin.init c)).trans (by
      rw [evalFormula_inf]
      have hle := ciInf_le (f := fun x : M ↦
          evalFormula (M := M) φ (Fin.snoc (Fin.append b (Fin.init c)) x))
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ evalFormula_nonneg φ _⟩ (c (Fin.last k))
      rwa [fin_snoc_append, Fin.snoc_init_self] at hle)

theorem exists_lt_of_eval_infLast_lt {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {p : ℕ} :
    ∀ {k : ℕ} (φ : ContinuousFormula L (p + k)) (b : Fin p → M) {r : ℝ},
      evalFormula (M := M) (infLast φ) b < r →
        ∃ c : Fin k → M, evalFormula (M := M) φ (Fin.append b c) < r
  | 0, _, b, _, hlt => ⟨Fin.elim0, by
      have h : Fin.append b (Fin.elim0 : Fin 0 → M) = b := funext fun j ↦ Fin.append_left b _ j
      rwa [h]⟩
  | _ + 1, φ, b, _, hlt => by
    obtain ⟨ys, hys⟩ := exists_lt_of_eval_infLast_lt (.inf φ) b hlt
    rw [evalFormula_inf] at hys
    obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hys
    exact ⟨Fin.snoc ys x, by rwa [← fin_snoc_append]⟩

/-- Universal `inf` closure over all `n` variables of a continuous formula. -/
def infN {L : ContinuousSignature.{u, v}} :
    {n : ℕ} → ContinuousFormula L n → ContinuousSentence L
  | 0, φ => φ
  | _ + 1, φ => infN (.inf φ)

theorem eval_infN_le {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] :
    ∀ {n : ℕ} (φ : ContinuousFormula L n) (xs : Fin n → M),
      evalSentence M (infN φ) ≤ evalFormula (M := M) φ xs
  | 0, _, xs => by
    rw [evalSentence_def, show xs = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
    exact le_rfl
  | n + 1, φ, xs => (eval_infN_le (.inf φ) (Fin.init xs)).trans (by
      rw [evalFormula_inf]
      have hle := ciInf_le (f := fun x : M ↦ evalFormula (M := M) φ (Fin.snoc (Fin.init xs) x))
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ evalFormula_nonneg φ _⟩ (xs (Fin.last n))
      rwa [Fin.snoc_init_self] at hle)

theorem exists_lt_of_eval_infN_lt {L : ContinuousSignature.{u, v}} {M : Type w}
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] :
    ∀ {n : ℕ} (φ : ContinuousFormula L n) {r : ℝ},
      evalSentence M (infN φ) < r → ∃ xs : Fin n → M, evalFormula (M := M) φ xs < r
  | 0, _, _, hlt => ⟨Fin.elim0, by rwa [evalSentence_def] at hlt⟩
  | _ + 1, φ, _, hlt => by
    obtain ⟨ys, hys⟩ := exists_lt_of_eval_infN_lt (.inf φ) hlt
    rw [evalFormula_inf] at hys
    obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hys
    exact ⟨Fin.snoc ys x, hx⟩

/-! ### 2. Continuous Theories, Completeness, and Ultraproduct Preservation -/

/-- A continuous first-order theory is a set of closed conditions `σ = 0`. -/
abbrev ContinuousTheory (L : ContinuousSignature.{u, v}) := Set (ContinuousSentence L)

section Theories
variable {L : ContinuousSignature.{u, v}} (M : Type w)
  [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
  [BoundedMetricStructure L M]

/-- A bounded complete metric `L`-structure `M` models `T` when every sentence in `T` evaluates
to `0`. -/
def ModelsTheory (T : ContinuousTheory L) : Prop :=
  ∀ σ ∈ T, evalSentence M σ = 0

theorem modelsTheory_def (T : ContinuousTheory L) :
    ModelsTheory (L := L) M T = ∀ σ ∈ T, evalSentence M σ = 0 := by rfl

@[simp] theorem modelsTheory_iff (T : ContinuousTheory L) :
    ModelsTheory (L := L) M T ↔ ∀ σ ∈ T, evalSentence M σ = 0 := Iff.rfl

/-- The complete continuous theory of a bounded complete metric `L`-structure `M`. -/
def completeTheory : ContinuousTheory L := {σ | evalSentence M σ = 0}

theorem completeTheory_def :
    completeTheory (L := L) M = {σ | evalSentence M σ = 0} := by rfl

@[simp] theorem mem_completeTheory (σ : ContinuousSentence L) :
    σ ∈ completeTheory (L := L) M ↔ evalSentence M σ = 0 := Iff.rfl

theorem modelsTheory_completeTheory : ModelsTheory (L := L) M (completeTheory (L := L) M) :=
  fun _ h ↦ h

end Theories

/-- A continuous theory is complete (at model universe `max u v m`) if it is satisfiable and
determines the exact truth value of every sentence across all its models. -/
def IsCompleteContinuousTheory {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) : Prop :=
  (∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M), ModelsTheory (L := L) M T) ∧
  ∀ (M₁ : Type (max u v m)) [MetricSpace M₁] [CompleteSpace M₁] [Nonempty M₁]
    [IsBoundedMetricOne M₁] [BoundedMetricStructure L M₁]
    (M₂ : Type (max u v m)) [MetricSpace M₂] [CompleteSpace M₂] [Nonempty M₂]
    [IsBoundedMetricOne M₂] [BoundedMetricStructure L M₂],
    ModelsTheory (L := L) M₁ T → ModelsTheory (L := L) M₂ T →
      ∀ σ : ContinuousSentence L, evalSentence M₁ σ = evalSentence M₂ σ

theorem isCompleteContinuousTheory_def {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) :
    IsCompleteContinuousTheory.{u, v, m} T =
      ((∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M), ModelsTheory (L := L) M T) ∧
      ∀ (M₁ : Type (max u v m)) [MetricSpace M₁] [CompleteSpace M₁] [Nonempty M₁]
        [IsBoundedMetricOne M₁] [BoundedMetricStructure L M₁]
        (M₂ : Type (max u v m)) [MetricSpace M₂] [CompleteSpace M₂] [Nonempty M₂]
        [IsBoundedMetricOne M₂] [BoundedMetricStructure L M₂],
        ModelsTheory (L := L) M₁ T → ModelsTheory (L := L) M₂ T →
          ∀ σ : ContinuousSentence L, evalSentence M₁ σ = evalSentence M₂ σ) := by rfl

theorem isCompleteContinuousTheory_iff {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) :
    IsCompleteContinuousTheory.{u, v, m} T ↔
      ((∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M), ModelsTheory (L := L) M T) ∧
      ∀ (M₁ : Type (max u v m)) [MetricSpace M₁] [CompleteSpace M₁] [Nonempty M₁]
        [IsBoundedMetricOne M₁] [BoundedMetricStructure L M₁]
        (M₂ : Type (max u v m)) [MetricSpace M₂] [CompleteSpace M₂] [Nonempty M₂]
        [IsBoundedMetricOne M₂] [BoundedMetricStructure L M₂],
        ModelsTheory (L := L) M₁ T → ModelsTheory (L := L) M₂ T →
          ∀ σ : ContinuousSentence L, evalSentence M₁ σ = evalSentence M₂ σ) := Iff.rfl

theorem modelsTheory_completeTheory_eval_eq {L : ContinuousSignature.{u, v}}
    (M₀ : Type w) [MetricSpace M₀] [CompleteSpace M₀] [Nonempty M₀] [IsBoundedMetricOne M₀]
    [BoundedMetricStructure L M₀]
    (M : Type w') [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M]
    (hM : ModelsTheory (L := L) M (completeTheory (L := L) M₀)) (σ : ContinuousSentence L) :
    evalSentence M σ = evalSentence M₀ σ := by
  let c : Set.Icc (0 : ℝ) 1 := ⟨evalSentence M₀ σ, evalSentence_mem_Icc M₀ σ⟩
  let τ : ContinuousSentence L := ContinuousFormula.absDiff σ (.const c)
  have hτ0 : τ ∈ completeTheory (L := L) M₀ := by
    rw [mem_completeTheory, evalSentence_def, evalFormula_absDiff, evalFormula_const,
      ← evalSentence_def, sub_self, abs_zero]
  have hτM := hM τ hτ0
  rw [evalSentence_def, evalFormula_absDiff, evalFormula_const, ← evalSentence_def] at hτM
  exact sub_eq_zero.mp (abs_eq_zero.mp hτM)

/-- The complete continuous theory of any bounded complete metric `L`-structure in universe
`max u v m` is complete. -/
theorem isCompleteContinuousTheory_completeTheory {L : ContinuousSignature.{u, v}}
    (M₀ : Type (max u v m)) [MetricSpace M₀] [CompleteSpace M₀] [Nonempty M₀]
    [IsBoundedMetricOne M₀] [BoundedMetricStructure L M₀] :
    IsCompleteContinuousTheory.{u, v, m} (completeTheory (L := L) M₀) :=
  ⟨⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      modelsTheory_completeTheory M₀⟩,
   fun M₁ _ _ _ _ _ M₂ _ _ _ _ _ h₁ h₂ σ ↦ by
     rw [modelsTheory_completeTheory_eval_eq M₀ M₁ h₁ σ,
       modelsTheory_completeTheory_eval_eq M₀ M₂ h₂ σ]⟩

/-- A metric ultraproduct of models of a continuous theory `T` is again a model of `T`. -/
theorem modelsTheory_ultraproduct {L : ContinuousSignature.{u, v}} {ι : Type w'}
    (M : ι → Type w) [∀ i, MetricSpace (M i)] [∀ i, CompleteSpace (M i)] [∀ i, Nonempty (M i)]
    [∀ i, IsBoundedMetricOne (M i)] [∀ i, BoundedMetricStructure L (M i)]
    (U : Ultrafilter ι) (T : ContinuousTheory L) (hT : ∀ i, ModelsTheory (L := L) (M i) T) :
    ModelsTheory (L := L) (MetricUltraproduct M U) T := by
  intro σ hσ
  rw [metricUltraproduct_losSentence (L := L) (M := M) U σ]
  exact ultraLim_eq_of_tendsto U (by simp [hT _ σ hσ])

/-! ### 3. Complete Continuous Type Spaces, Compactness, and Type Metric -/

/-- The complete continuous `n`-type realized by a tuple `a : Fin n → M`. -/
noncomputable def realizedType {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n : ℕ} (a : Fin n → M) :
    ContinuousFormula L n → Set.Icc (0 : ℝ) 1 :=
  fun φ ↦ ⟨evalFormula (M := M) φ a, evalFormula_mem_Icc φ a⟩

theorem realizedType_def {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n : ℕ} (a : Fin n → M) :
    realizedType (L := L) M a = fun φ ↦ ⟨evalFormula (M := M) φ a, evalFormula_mem_Icc φ a⟩ :=
  by rfl

@[simp] theorem realizedType_apply_val {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] {n : ℕ} (a : Fin n → M) (φ : ContinuousFormula L n) :
    (realizedType (L := L) M a φ : ℝ) = evalFormula (M := M) φ a := by rfl

/-- The set of all continuous `n`-types realized in models of `T` of universe `max u v m`. -/
def RealizedTypes {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) (n : ℕ) :
    Set (ContinuousFormula L n → Set.Icc (0 : ℝ) 1) :=
  {p | ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a : Fin n → M),
      ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p}

theorem realizedTypes_def {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) (n : ℕ) :
    RealizedTypes.{u, v, m} T n =
      {p | ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a : Fin n → M),
          ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p} := by rfl

theorem mem_realizedTypes {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L) (n : ℕ)
    (p : ContinuousFormula L n → Set.Icc (0 : ℝ) 1) :
    p ∈ RealizedTypes.{u, v, m} T n ↔
      ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
        (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a : Fin n → M),
        ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p := Iff.rfl

/-- The space `S_n(T)` of complete continuous `n`-types of a continuous theory `T`, equipped with
the compact Hausdorff logic topology induced from `[0, 1]^{Form_n(L)}`. -/
@[ext]
structure CompleteContinuousType {L : ContinuousSignature.{u, v}} (T : ContinuousTheory L)
    (n : ℕ) : Type (max u v) where
  /-- Truth-value assignment `φ ↦ φ(p) ∈ [0, 1]` on `n`-variable formulas. -/
  eval : ContinuousFormula L n → Set.Icc (0 : ℝ) 1
  /-- Membership in the logic-topology closure of realized `n`-types of `T`. -/
  mem_closure_realized : eval ∈ closure (RealizedTypes.{u, v, m} T n)

section TypeTopology
variable {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}

instance instTopologicalSpaceCompleteContinuousType :
    TopologicalSpace (CompleteContinuousType.{u, v, m} T n) :=
  TopologicalSpace.induced CompleteContinuousType.eval inferInstance

theorem CompleteContinuousType.eval_injective :
    Function.Injective (CompleteContinuousType.eval (L := L) (T := T) (n := n)) :=
  fun _ _ h ↦ CompleteContinuousType.ext h

theorem CompleteContinuousType.isInducing_eval :
    Topology.IsInducing (CompleteContinuousType.eval (L := L) (T := T) (n := n)) := ⟨rfl⟩

theorem CompleteContinuousType.isEmbedding_eval :
    Topology.IsEmbedding (CompleteContinuousType.eval (L := L) (T := T) (n := n)) :=
  ⟨CompleteContinuousType.isInducing_eval, CompleteContinuousType.eval_injective⟩

theorem CompleteContinuousType.eval_continuous (φ : ContinuousFormula L n) :
    Continuous (fun p : CompleteContinuousType.{u, v, m} T n ↦ p.eval φ) :=
  (continuous_apply φ).comp CompleteContinuousType.isInducing_eval.continuous

theorem CompleteContinuousType.eval_val_continuous (φ : ContinuousFormula L n) :
    Continuous (fun p : CompleteContinuousType.{u, v, m} T n ↦ (p.eval φ : ℝ)) :=
  continuous_subtype_val.comp (CompleteContinuousType.eval_continuous φ)

instance instT2SpaceCompleteContinuousType : T2Space (CompleteContinuousType.{u, v, m} T n) :=
  CompleteContinuousType.isEmbedding_eval.t2Space

instance instCompactSpaceCompleteContinuousType :
    CompactSpace (CompleteContinuousType.{u, v, m} T n) := by
  have hIcc : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hrange : Set.range (CompleteContinuousType.eval (L := L) (T := T) (n := n)) =
      closure (RealizedTypes.{u, v, m} T n) := by
    ext f; constructor
    · rintro ⟨p, rfl⟩; exact p.mem_closure_realized
    · intro hf; exact ⟨⟨f, hf⟩, rfl⟩
  rw [← isCompact_univ_iff, CompleteContinuousType.isInducing_eval.isCompact_iff, Set.image_univ,
    hrange]
  exact isClosed_closure.isCompact

end TypeTopology

private lemma exists_tail_ultrafilter {γ : Type*} :
    ∃ U : Ultrafilter (Finset γ × ℕ),
      ∀ (F : Finset γ) (k : ℕ), {j : Finset γ × ℕ | F ⊆ j.1 ∧ k ≤ j.2} ∈ (U : Filter _) := by
  classical
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (Set.range fun i : Finset γ × ℕ ↦ {j : Finset γ × ℕ | i.1 ⊆ j.1 ∧ i.2 ≤ j.2}) fun s hs ↦ by
      choose idx hidx using fun t : s ↦ hs t.2
      refine ⟨(Finset.univ.biUnion fun t : s ↦ (idx t).1,
        Finset.univ.sup fun t : s ↦ (idx t).2), fun t ht ↦ ?_⟩
      have ht' : {j : Finset γ × ℕ | (idx ⟨t, ht⟩).1 ⊆ j.1 ∧ (idx ⟨t, ht⟩).2 ≤ j.2} = t :=
        hidx ⟨t, ht⟩
      rw [← ht']
      exact ⟨Finset.subset_biUnion_of_mem (u := fun t : s ↦ (idx t).1)
          (Finset.mem_univ (⟨t, ht⟩ : s)),
        Finset.le_sup (f := fun t : s ↦ (idx t).2) (Finset.mem_univ (⟨t, ht⟩ : s))⟩
  exact ⟨U, fun F k ↦ hU ⟨(F, k), rfl⟩⟩

private lemma ultraLim_eq_of_tail_close {γ : Type*} (U : Ultrafilter (Finset γ × ℕ))
    (hU : ∀ F k, {j : Finset γ × ℕ | F ⊆ j.1 ∧ k ≤ j.2} ∈ (U : Filter _))
    (f : Finset γ × ℕ → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (φ : γ)
    (hclose : ∀ j, φ ∈ j.1 → |f j - r| < 1 / ((j.2 : ℝ) + 1)) :
    ultraLim U f = r := by
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine (le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
    ((tendsto_ultraLim U hf).sub (tendsto_const_nhds (x := r)))) ?_).trans hk.le
  filter_upwards [hU {φ} k] with j hj
  exact (hclose j (hj.1 (Finset.mem_singleton_self φ))).le.trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj.2 1))

/-- Compactness and realization of continuous types: every point in `CompleteContinuousType T n`
is realized by an `n`-tuple in a complete bounded metric model of `T` via `MetricUltraproduct`. -/
theorem continuousCompactness_realize_type {L : ContinuousSignature.{u, v}}
    {T : ContinuousTheory L} {n : ℕ} (p : CompleteContinuousType.{u, v, m} T n) :
    p.eval ∈ RealizedTypes.{u, v, m} T n := by
  have happrox : ∀ i : Finset (ContinuousFormula L n) × ℕ,
      ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
        (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a : Fin n → M),
        ModelsTheory (L := L) M T ∧
        ∀ φ ∈ i.1, |evalFormula (M := M) φ a - (p.eval φ : ℝ)| < 1 / ((i.2 : ℝ) + 1) := by
    intro i
    obtain ⟨_, hqU, M, hM, hcs, hne, hbd, hstr, a, hmod, rfl⟩ := mem_closure_iff.mp
      p.mem_closure_realized
      (⋂ φ ∈ i.1, {q | |(q φ : ℝ) - (p.eval φ : ℝ)| < 1 / ((i.2 : ℝ) + 1)})
      (isOpen_biInter_finset fun φ _ ↦ isOpen_lt
        ((continuous_subtype_val.comp (continuous_apply φ)).sub continuous_const).abs
        continuous_const)
      (Set.mem_iInter₂.mpr fun _ _ ↦ by simpa using (by positivity : (0 : ℝ) < 1 / ((i.2 : ℝ) + 1)))
    exact ⟨M, hM, hcs, hne, hbd, hstr, a, hmod, fun φ hφ ↦ Set.mem_iInter₂.mp hqU φ hφ⟩
  choose M hM hcs hne hbd hstr a hmod hclose using happrox
  let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
  obtain ⟨U, hU⟩ := exists_tail_ultrafilter (γ := ContinuousFormula L n)
  refine ⟨MetricUltraproduct M U, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun j ↦ MetricUltraproduct.mk (U := U) (fun i ↦ a i j),
    modelsTheory_ultraproduct M U T hmod, funext fun φ ↦ Subtype.ext ?_⟩
  rw [realizedType_apply_val, metricUltraproduct_losTheorem (L := L) (M := M) U φ]
  exact ultraLim_eq_of_tail_close U hU _ (fun i ↦ evalFormula_mem_Icc φ _) (p.eval φ : ℝ) φ
    (fun j hj ↦ hclose j φ hj)

/-- Maximum coordinate distance between two `n`-tuples in a metric space. -/
def tupleDist {M : Type*} [MetricSpace M] {n : ℕ} (a b : Fin n → M) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ dist (a i) (b i))

theorem tupleDist_def {M : Type*} [MetricSpace M] {n : ℕ} :
    (tupleDist (M := M) (n := n)) =
      fun a b ↦ Finset.univ.fold max 0 (fun i ↦ dist (a i) (b i)) := by rfl

private lemma tupleDist_nonneg {M : Type*} [MetricSpace M] {n : ℕ} (a b : Fin n → M) :
    0 ≤ tupleDist a b := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

private lemma dist_le_tupleDist {M : Type*} [MetricSpace M] {n : ℕ} (a b : Fin n → M) (i : Fin n) :
    dist (a i) (b i) ≤ tupleDist a b :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

private lemma tupleDist_le_iff {M : Type*} [MetricSpace M] {n : ℕ} (a b : Fin n → M) {r : ℝ}
    (hr : 0 ≤ r) : tupleDist a b ≤ r ↔ ∀ i, dist (a i) (b i) ≤ r := by
  unfold tupleDist; rw [Finset.fold_max_le]; simp [hr]

/-- Set of tuple distances between joint realizations of `p` and `q` in complete bounded models
of `T`. -/
def jointTypeDistSet {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (p q : CompleteContinuousType.{u, v, m} T n) : Set ℝ :=
  {d | ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a b : Fin n → M),
      ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p.eval ∧
      realizedType (L := L) M b = q.eval ∧ d = tupleDist a b}

theorem jointTypeDistSet_def {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (p q : CompleteContinuousType.{u, v, m} T n) :
    jointTypeDistSet p q =
      {d | ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a b : Fin n → M),
          ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p.eval ∧
          realizedType (L := L) M b = q.eval ∧ d = tupleDist a b} := by rfl

theorem mem_jointTypeDistSet {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (p q : CompleteContinuousType.{u, v, m} T n) (d : ℝ) :
    d ∈ jointTypeDistSet p q ↔
      ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
        (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M) (a b : Fin n → M),
        ModelsTheory (L := L) M T ∧ realizedType (L := L) M a = p.eval ∧
        realizedType (L := L) M b = q.eval ∧ d = tupleDist a b := Iff.rfl

/-- The type metric `d(p, q)` on `CompleteContinuousType T n`. -/
noncomputable def typeDist {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (p q : CompleteContinuousType.{u, v, m} T n) : ℝ :=
  sInf (jointTypeDistSet p q)

theorem typeDist_def {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (p q : CompleteContinuousType.{u, v, m} T n) :
    typeDist p q = sInf (jointTypeDistSet p q) := by rfl

private lemma exists_joint_ultrapower {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L}
    {n k : ℕ}
    (M₁ : Type (max u v m)) [MetricSpace M₁] [CompleteSpace M₁] [Nonempty M₁]
    [IsBoundedMetricOne M₁] [BoundedMetricStructure L M₁] (hM₁ : ModelsTheory (L := L) M₁ T)
    (a₁ : Fin n → M₁)
    (M₂ : Type (max u v m)) [MetricSpace M₂] [CompleteSpace M₂] [Nonempty M₂]
    [IsBoundedMetricOne M₂] [BoundedMetricStructure L M₂] (c₂ : Fin n → M₂)
    (b₁ : Fin k → M₁) (b₂ : Fin k → M₂)
    (hb : realizedType (L := L) M₁ b₁ = realizedType (L := L) M₂ b₂)
    (idx : List (Fin k × Fin n)) (dBound : Set.Icc (0 : ℝ) 1)
    (hd : ∀ p ∈ idx, dist (b₂ p.1) (c₂ p.2) ≤ (dBound : ℝ)) :
    ∃ (M₃ : Type (max u v m)) (_ : MetricSpace M₃) (_ : CompleteSpace M₃) (_ : Nonempty M₃)
      (_ : IsBoundedMetricOne M₃) (_ : BoundedMetricStructure L M₃)
      (a₃ c₃ : Fin n → M₃) (b₃ : Fin k → M₃),
      ModelsTheory (L := L) M₃ T ∧
      realizedType (L := L) M₃ a₃ = realizedType (L := L) M₁ a₁ ∧
      realizedType (L := L) M₃ c₃ = realizedType (L := L) M₂ c₂ ∧
      (∀ x j, dist (b₃ x) (a₃ j) = dist (b₁ x) (a₁ j)) ∧
      (∀ p ∈ idx, dist (b₃ p.1) (c₃ p.2) ≤ (dBound : ℝ)) := by
  let ι := Finset (ContinuousFormula L n) × ℕ
  have hevShift : ∀ {M : Type (max u v m)} [MetricSpace M] [CompleteSpace M] [Nonempty M]
      [IsBoundedMetricOne M] [BoundedMetricStructure L M]
      (b : Fin k → M) (c : Fin n → M) (φ : ContinuousFormula L n),
      evalFormula (M := M) (relabelFormula (Fin.natAdd k) φ) (Fin.append b c) =
        evalFormula (M := M) φ c := fun b c φ ↦ by
    rw [evalFormula_relabelFormula]
    congr 1; funext j; exact Fin.append_right b c j
  have hstep : ∀ i : ι, ∃ c : Fin n → M₁,
      (∀ φ ∈ i.1, |evalFormula (M := M₁) φ c - evalFormula (M := M₂) φ c₂| <
        1 / ((i.2 : ℝ) + 1)) ∧
      ∀ p ∈ idx, dist (b₁ p.1) (c p.2) ≤ (dBound : ℝ) + 1 / ((i.2 : ℝ) + 1) := by
    intro ⟨F, r⟩
    let dF : List (ContinuousFormula L (k + n)) :=
      idx.map fun p ↦ ContinuousFormula.tsub
        (.distEq (.var (Fin.castAdd n p.1)) (.var (Fin.natAdd k p.2))) (.const dBound)
    let tF : List (ContinuousFormula L (k + n)) := F.toList.map fun φ ↦
      ContinuousFormula.absDiff (relabelFormula (Fin.natAdd k) φ)
        (.const ⟨evalFormula (M := M₂) φ c₂, evalFormula_mem_Icc φ c₂⟩)
    let body := maxListForm (dF ++ tF)
    have hψ₂ : evalFormula (M := M₂) (infLast body) b₂ = 0 := by
      refine le_antisymm ((eval_infLast_le body b₂ c₂).trans
        (eval_maxListForm_le (Fin.append b₂ c₂) _ le_rfl fun θ hθ ↦ ?_))
        (evalFormula_nonneg _ _)
      rcases List.mem_append.mp hθ with hdm | htm
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hdm
        simp only [evalFormula_tsub, evalFormula_distEq, evalTerm_var, evalFormula_const,
          Fin.append_left, Fin.append_right]
        exact max_le (sub_nonpos.mpr (hd p hp)) le_rfl
      · obtain ⟨φ, _, rfl⟩ := List.mem_map.mp htm
        simp [hevShift]
    have hψ₁ : evalFormula (M := M₁) (infLast body) b₁ < 1 / ((r : ℝ) + 1) := by
      have heq : evalFormula (M := M₁) (infLast body) b₁ =
          evalFormula (M := M₂) (infLast body) b₂ :=
            congrArg Subtype.val (congrFun hb (infLast body))
      rw [heq, hψ₂]; positivity
    obtain ⟨c, hc⟩ := exists_lt_of_eval_infLast_lt body b₁ hψ₁
    refine ⟨c, fun φ hφ ↦ ?_, fun p hp ↦ ?_⟩
    · have hle := (le_eval_maxListForm (Fin.append b₁ c) _ (List.mem_append_right _
        (List.mem_map.mpr ⟨φ, Finset.mem_toList.mpr hφ, rfl⟩))).trans_lt hc
      simpa only [evalFormula_absDiff, evalFormula_const, hevShift] using hle
    · have hle := (le_eval_maxListForm (Fin.append b₁ c) _ (List.mem_append_left _
        (List.mem_map.mpr ⟨p, hp, rfl⟩))).trans_lt hc
      simp only [evalFormula_tsub, evalFormula_distEq, evalTerm_var, evalFormula_const,
        Fin.append_left, Fin.append_right] at hle
      linarith [le_max_left (dist (b₁ p.1) (c p.2) - (dBound : ℝ)) 0]
  choose cs hcs_tp hcs_dist using hstep
  obtain ⟨U, hU⟩ := exists_tail_ultrafilter (γ := ContinuousFormula L n)
  let M₃ := MetricUltraproduct (fun _ : ι ↦ M₁) U
  refine ⟨M₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun j ↦ MetricUltraproduct.mk (U := U) (fun _ ↦ a₁ j),
    fun j ↦ MetricUltraproduct.mk (U := U) (fun i ↦ cs i j),
    fun x ↦ MetricUltraproduct.mk (U := U) (fun _ ↦ b₁ x),
    modelsTheory_ultraproduct (fun _ : ι ↦ M₁) U T (fun _ ↦ hM₁),
    funext fun φ ↦ Subtype.ext (by
      rw [realizedType_apply_val, realizedType_apply_val,
        metricUltraproduct_losTheorem (L := L) (M := fun _ : ι ↦ M₁) U φ]
      exact ultraLim_const U _),
    funext fun φ ↦ Subtype.ext (by
      rw [realizedType_apply_val, realizedType_apply_val,
        metricUltraproduct_losTheorem (L := L) (M := fun _ : ι ↦ M₁) U φ]
      exact ultraLim_eq_of_tail_close U hU _ (fun i ↦ evalFormula_mem_Icc φ _) _ φ
        (fun j hj ↦ hcs_tp j φ hj)),
    fun x j ↦ by
      rw [MetricUltraproduct.dist_mk, MetricUltraproduct.preDist_def]; exact ultraLim_const U _,
    fun p hp ↦ by
      rw [MetricUltraproduct.dist_mk, MetricUltraproduct.preDist_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
      refine ultraLim_le_of_eventually_le U
        (fun i ↦ ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩) ?_
      filter_upwards [hU ∅ r] with i hi
      have hm : (1 : ℝ) / ((i.2 : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hi.2 1)
      linarith [hcs_dist i p hp, hm, hr]⟩

section TypeMetricSection
variable {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}

private lemma jointTypeDistSet_nonempty (hT : IsCompleteContinuousTheory.{u, v, m} T)
    (p q : CompleteContinuousType.{u, v, m} T n) : (jointTypeDistSet p q).Nonempty := by
  obtain ⟨M₁, hM₁, hcs₁, hne₁, hbd₁, hstr₁, a₁, hmod₁, hp₁⟩ := continuousCompactness_realize_type p
  obtain ⟨M₂, hM₂, hcs₂, hne₂, hbd₂, hstr₂, c₂, hmod₂, hq₂⟩ := continuousCompactness_realize_type q
  let _ := hM₁; let _ := hcs₁; let _ := hne₁; let _ := hbd₁; let _ := hstr₁
  let _ := hM₂; let _ := hcs₂; let _ := hne₂; let _ := hbd₂; let _ := hstr₂
  obtain ⟨M₃, hM₃, hcs₃, hne₃, hbd₃, hstr₃, a₃, c₃, _, hmod₃, ha₃, hc₃, _, _⟩ :=
    exists_joint_ultrapower.{u, v, m} (L := L) (T := T) M₁ hmod₁ a₁ M₂ c₂ Fin.elim0 Fin.elim0
      (funext fun σ ↦ Subtype.ext (by
        simpa only [realizedType_apply_val, ← evalSentence_def] using
          hT.2 M₁ M₂ hmod₁ hmod₂ σ))
      [] ⟨1, zero_le_one, le_rfl⟩ (fun _ h ↦ by simp at h)
  let _ := hM₃
  exact ⟨tupleDist a₃ c₃, M₃, hM₃, hcs₃, hne₃, hbd₃, hstr₃, a₃, c₃, hmod₃,
    ha₃.trans hp₁, hc₃.trans hq₂, rfl⟩

private lemma jointTypeDistSet_bddBelow (p q : CompleteContinuousType.{u, v, m} T n) :
    BddBelow (jointTypeDistSet p q) :=
  ⟨0, by rintro _ ⟨_, hM, _, _, _, _, a, b, _, _, _, rfl⟩; let _ := hM; exact tupleDist_nonneg a b⟩

theorem typeDist_nonneg (p q : CompleteContinuousType.{u, v, m} T n) : 0 ≤ typeDist p q :=
  Real.sInf_nonneg fun _ ⟨_, hM, _, _, _, _, a, b, _, _, _, hd⟩ ↦ by
    let _ := hM; rw [hd]; exact tupleDist_nonneg a b

theorem typeDist_le_one (hT : IsCompleteContinuousTheory.{u, v, m} T)
    (p q : CompleteContinuousType.{u, v, m} T n) : typeDist p q ≤ 1 := by
  obtain ⟨_, M, hM, hcs, hne, hbd, hstr, a, b, hmod, hp, hq, rfl⟩ :=
    jointTypeDistSet_nonempty hT p q
  let _ := hM; let _ := hbd
  exact (csInf_le (jointTypeDistSet_bddBelow p q)
    ⟨M, hM, hcs, hne, hbd, hstr, a, b, hmod, hp, hq, rfl⟩).trans
    ((tupleDist_le_iff a b zero_le_one).mpr fun i ↦ IsBoundedMetricOne.dist_le_one _ _)

theorem typeDist_self (p : CompleteContinuousType.{u, v, m} T n) : typeDist p p = 0 := by
  obtain ⟨M, hM, hcs, hne, hbd, hstr, a, hmod, hp⟩ := continuousCompactness_realize_type p
  let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
  have h0 : tupleDist a a = 0 :=
    le_antisymm ((tupleDist_le_iff a a le_rfl).mpr fun _ ↦ by simp) (tupleDist_nonneg a a)
  exact le_antisymm (csInf_le (jointTypeDistSet_bddBelow p p)
    ⟨M, hM, hcs, hne, hbd, hstr, a, a, hmod, hp, hp, h0.symm⟩) (typeDist_nonneg p p)

theorem typeDist_comm (p q : CompleteContinuousType.{u, v, m} T n) :
    typeDist p q = typeDist q p := by
  have hcomm : ∀ {M : Type (max u v m)} [MetricSpace M] (a b : Fin n → M),
      tupleDist a b = tupleDist b a := fun a b ↦ le_antisymm
    ((tupleDist_le_iff a b (tupleDist_nonneg b a)).mpr fun i ↦ by
      rw [dist_comm]; exact dist_le_tupleDist b a i)
    ((tupleDist_le_iff b a (tupleDist_nonneg a b)).mpr fun i ↦ by
      rw [dist_comm]; exact dist_le_tupleDist a b i)
  rw [typeDist_def, typeDist_def]; congr 1; ext d
  constructor <;> rintro ⟨M, hM, hcs, hne, hbd, hstr, a, b, hmod, hp, hq, rfl⟩ <;>
    (let _ := hM; exact ⟨M, hM, hcs, hne, hbd, hstr, b, a, hmod, hq, hp, hcomm a b⟩)

/-- Triangle inequality for the type metric on `CompleteContinuousType T n` of a complete theory. -/
theorem typeDist_triangle (hT : IsCompleteContinuousTheory.{u, v, m} T)
    (p q r : CompleteContinuousType.{u, v, m} T n) :
    typeDist p r ≤ typeDist p q + typeDist q r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨M₁, hM₁, hcs₁, hne₁, hbd₁, hstr₁, a₁, b₁, hmod₁, hp₁, hq₁, rfl⟩, hd₁_lt⟩ :=
    Real.lt_sInf_add_pos (jointTypeDistSet_nonempty hT p q) (half_pos hε)
  obtain ⟨_, ⟨M₂, hM₂, hcs₂, hne₂, hbd₂, hstr₂, b₂, c₂, hmod₂, hq₂, hr₂, rfl⟩, hd₂_lt⟩ :=
    Real.lt_sInf_add_pos (jointTypeDistSet_nonempty hT q r) (half_pos hε)
  let _ := hM₁; let _ := hcs₁; let _ := hne₁; let _ := hbd₁; let _ := hstr₁
  let _ := hM₂; let _ := hcs₂; let _ := hne₂; let _ := hbd₂; let _ := hstr₂
  let d₂ : Set.Icc (0 : ℝ) 1 := ⟨tupleDist b₂ c₂, tupleDist_nonneg b₂ c₂,
    (tupleDist_le_iff b₂ c₂ zero_le_one).mpr fun i ↦ IsBoundedMetricOne.dist_le_one _ _⟩
  obtain ⟨M₃, hM₃, hcs₃, hne₃, hbd₃, hstr₃, a₃, c₃, b₃, hmod₃, ha₃, hc₃, hba₃, hbc₃⟩ :=
    exists_joint_ultrapower.{u, v, m} (L := L) (T := T) M₁ hmod₁ a₁ M₂ c₂ b₁ b₂
      (hq₁.trans hq₂.symm) ((List.finRange n).map fun j ↦ (j, j)) d₂ (fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact dist_le_tupleDist b₂ c₂ j)
  let _ := hM₃; let _ := hcs₃; let _ := hne₃; let _ := hbd₃; let _ := hstr₃
  have hle : typeDist p r ≤ tupleDist a₃ c₃ := csInf_le (jointTypeDistSet_bddBelow p r)
    ⟨M₃, hM₃, hcs₃, hne₃, hbd₃, hstr₃, a₃, c₃, hmod₃, ha₃.trans hp₁, hc₃.trans hr₂, rfl⟩
  have htri : tupleDist a₃ c₃ ≤ tupleDist a₁ b₁ + tupleDist b₂ c₂ :=
    (tupleDist_le_iff a₃ c₃ (add_nonneg (tupleDist_nonneg a₁ b₁) (tupleDist_nonneg b₂ c₂))).mpr
      fun j ↦ (dist_triangle (a₃ j) (b₃ j) (c₃ j)).trans (add_le_add
        (by rw [dist_comm, hba₃ j j, dist_comm]; exact dist_le_tupleDist a₁ b₁ j)
        (hbc₃ (j, j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  change tupleDist a₁ b₁ < typeDist p q + ε / 2 at hd₁_lt
  change tupleDist b₂ c₂ < typeDist q r + ε / 2 at hd₂_lt; linarith

/-- Two types of a complete continuous theory have type distance `0` iff they are equal. -/
theorem typeDist_eq_zero_iff (hT : IsCompleteContinuousTheory.{u, v, m} T)
    (p q : CompleteContinuousType.{u, v, m} T n) : typeDist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ CompleteContinuousType.ext (funext fun φ ↦
    Subtype.ext (eq_of_abs_sub_le_all fun ε hε ↦ ?_)), fun h ↦ h ▸ typeDist_self p⟩
  have hδ_pos : 0 < (formulaModulus φ).toFun ε := (formulaModulus φ).pos hε
  obtain ⟨_, ⟨M, hM, hcs, hne, hbd, hstr, a, b, _, hp, hq, rfl⟩, hd_lt⟩ :=
    Real.lt_sInf_add_pos (jointTypeDistSet_nonempty hT p q) hδ_pos
  change tupleDist a b < typeDist p q + (formulaModulus φ).toFun ε at hd_lt
  rw [h0, zero_add] at hd_lt
  let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
  have hval := evalFormula_respectsModulus (L := L) (M := M) φ ε hε a b
    fun i ↦ (dist_le_tupleDist a b i).trans_lt hd_lt
  rw [Real.dist_eq] at hval
  rwa [← congrArg Subtype.val (congrFun hp φ), ← congrArg Subtype.val (congrFun hq φ)]

/-- Explicit `MetricSpace` structure on `CompleteContinuousType T n` induced by `typeDist`
(kept non-instance so `CompleteContinuousType` retains the compact logic topology by default). -/
@[instance_reducible] noncomputable def typeDistMetricSpace
    (hT : IsCompleteContinuousTheory.{u, v, m} T) :
    MetricSpace (CompleteContinuousType.{u, v, m} T n) where
  dist := typeDist
  dist_self := typeDist_self
  dist_comm := typeDist_comm
  dist_triangle := typeDist_triangle hT
  eq_of_dist_eq_zero := (typeDist_eq_zero_iff hT _ _).mp
  edist_dist _ _ := rfl

end TypeMetricSection

/-- Every formula evaluation `p ↦ p.eval φ` is uniformly continuous with respect to `typeDist`. -/
theorem formulaTypeEval_uniformContinuous_typeDist {L : ContinuousSignature.{u, v}}
    {T : ContinuousTheory L} (hT : IsCompleteContinuousTheory.{u, v, m} T) {n : ℕ}
    (φ : ContinuousFormula L n) :
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p q : CompleteContinuousType.{u, v, m} T n,
      typeDist p q < δ → |(p.eval φ : ℝ) - (q.eval φ : ℝ)| < ε) ∧
    @UniformContinuous _ _ (typeDistMetricSpace (T := T) (n := n) hT).toUniformSpace _
      (fun p : CompleteContinuousType.{u, v, m} T n ↦ p.eval φ) := by
  have hunif : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p q : CompleteContinuousType.{u, v, m} T n,
      typeDist p q < δ → |(p.eval φ : ℝ) - (q.eval φ : ℝ)| < ε := by
    intro ε hε
    let δ := (formulaModulus φ).toFun (ε / 2)
    have hδ_pos : 0 < δ := (formulaModulus φ).pos (half_pos hε)
    refine ⟨δ, hδ_pos, fun p q hpq ↦ ?_⟩
    obtain ⟨_, ⟨M, hM, hcs, hne, hbd, hstr, a, b, _, hp, hq, rfl⟩, hd_lt⟩ :=
      Real.lt_sInf_add_pos (jointTypeDistSet_nonempty hT p q) (sub_pos.mpr hpq)
    change tupleDist a b < typeDist p q + (δ - typeDist p q) at hd_lt
    let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
    have hval := evalFormula_respectsModulus (L := L) (M := M) φ (ε / 2) (half_pos hε) a b
      fun i ↦ (dist_le_tupleDist a b i).trans_lt (by linarith)
    rw [Real.dist_eq] at hval
    rw [← congrArg Subtype.val (congrFun hp φ), ← congrArg Subtype.val (congrFun hq φ)]
    exact hval.trans_lt (half_lt_self hε)
  refine ⟨hunif, ?_⟩
  let _ : MetricSpace (CompleteContinuousType.{u, v, m} T n) := typeDistMetricSpace hT
  rw [Metric.uniformContinuous_iff]; intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  exact ⟨δ, hδ_pos, fun {p q} hpq ↦ by simpa [Subtype.dist_eq, Real.dist_eq] using hδ p q hpq⟩

/-- The metric topology induced by `typeDist` refines the logic topology on
`CompleteContinuousType T n`. -/
theorem typeDist_refines_logicTopology {L : ContinuousSignature.{u, v}}
    {T : ContinuousTheory L} (hT : IsCompleteContinuousTheory.{u, v, m} T) {n : ℕ} :
    ((typeDistMetricSpace (T := T) (n := n) hT).toUniformSpace.toTopologicalSpace ≤
      (inferInstance : TopologicalSpace (CompleteContinuousType.{u, v, m} T n))) ∧
    (∀ U : Set (CompleteContinuousType.{u, v, m} T n), IsOpen U → ∀ p ∈ U,
      ∃ δ > (0 : ℝ), ∀ q, typeDist p q < δ → q ∈ U) ∧
    (∀ (ps : ℕ → CompleteContinuousType.{u, v, m} T n) (p),
      Tendsto (fun k ↦ typeDist (ps k) p) atTop (𝓝 0) → Tendsto ps atTop (𝓝 p)) := by
  let Mτ : MetricSpace (CompleteContinuousType.{u, v, m} T n) := typeDistMetricSpace hT
  have hcont : @Continuous _ _ Mτ.toUniformSpace.toTopologicalSpace inferInstance id := by
    rw [@continuous_induced_rng _ _ _ _ _ inferInstance Mτ.toUniformSpace.toTopologicalSpace]
    exact @continuous_pi _ _ _ Mτ.toUniformSpace.toTopologicalSpace inferInstance _ fun φ ↦
      @UniformContinuous.continuous _ _ Mτ.toUniformSpace _ _
        (formulaTypeEval_uniformContinuous_typeDist hT φ).2
  have hle : Mτ.toUniformSpace.toTopologicalSpace ≤
      (inferInstance : TopologicalSpace (CompleteContinuousType.{u, v, m} T n)) :=
    (@continuous_id_iff_le _ Mτ.toUniformSpace.toTopologicalSpace inferInstance).mp hcont
  refine ⟨hle, fun U hU p hp ↦ ?_, fun ps p hps ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hball⟩ := (@Metric.isOpen_iff _ Mτ.toPseudoMetricSpace U).mp (hle U hU) p hp
    exact ⟨δ, hδ_pos, fun q hq ↦ hball (by change typeDist q p < δ; rwa [typeDist_comm])⟩
  · have htend : @Tendsto _ _ ps atTop (@nhds _ Mτ.toUniformSpace.toTopologicalSpace p) := by
      rw [@tendsto_nhds _ Mτ.toUniformSpace.toTopologicalSpace _ p ps atTop]
      intro U hU hpU
      obtain ⟨δ, hδ_pos, hball⟩ := (@Metric.isOpen_iff _ Mτ.toPseudoMetricSpace U).mp hU p hpU
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hps δ hδ_pos
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hball ?_⟩
      change typeDist (ps k) p < δ; have hdist := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (typeDist_nonneg (ps k) p)] at hdist
    exact htend.mono_right (nhds_mono hle)

/-! ### 4. Continuous Definable Predicates and Stone–Weierstrass Characterization -/

/-- A `[0, 1]`-valued predicate `f` on `CompleteContinuousType T n` is a continuous definable
predicate if it is continuous in the logic topology on `S_n(T)`. -/
def ContinuousDefinablePred {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L} {n : ℕ}
    (f : CompleteContinuousType.{u, v, m} T n → Set.Icc (0 : ℝ) 1) : Prop :=
  Continuous f

theorem continuousDefinablePred_def {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L}
    {n : ℕ} (f : CompleteContinuousType.{u, v, m} T n → Set.Icc (0 : ℝ) 1) :
    ContinuousDefinablePred f = Continuous f := by rfl

@[simp] theorem continuousDefinablePred_iff {L : ContinuousSignature.{u, v}}
    {T : ContinuousTheory L} {n : ℕ}
    (f : CompleteContinuousType.{u, v, m} T n → Set.Icc (0 : ℝ) 1) :
    ContinuousDefinablePred f ↔ Continuous f := Iff.rfl

section StoneWeierstrassSection
variable {L : ContinuousSignature.{u, v}} {T : ContinuousTheory L}

private noncomputable def scaleClamp {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (φ : ContinuousFormula L n) :
    ContinuousFormula L n :=
  .connective (k := 1)
    (fun v ↦ ⟨min 1 (c * (v 0).1), le_min zero_le_one (mul_nonneg hc (v 0).2.1), min_le_left _ _⟩)
    (Continuous.subtype_mk
      (continuous_const.min (continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply 0)))) _)
    (fun _ ↦ φ)

private lemma exists_formula_exact_pair {n : ℕ}
    (f : CompleteContinuousType.{u, v, m} T n → Set.Icc (0 : ℝ) 1)
    (p q : CompleteContinuousType.{u, v, m} T n) :
    ∃ ψ : ContinuousFormula L n, p.eval ψ = f p ∧ q.eval ψ = f q := by
  obtain ⟨Mp, hMp, hcsp, hnep, hbdp, hstrp, ap, _, hp⟩ := continuousCompactness_realize_type p
  let _ := hMp; let _ := hcsp; let _ := hnep; let _ := hbdp; let _ := hstrp
  by_cases hpq : p = q
  · subst hpq
    refine ⟨.const (f p), ?_, ?_⟩ <;>
      exact Subtype.ext (by rw [← congrArg Subtype.val (congrFun hp _)]; simp)
  · obtain ⟨Mq, hMq, hcsq, hneq, hbdq, hstrq, aq, _, hq⟩ := continuousCompactness_realize_type q
    let _ := hMq; let _ := hcsq; let _ := hneq; let _ := hbdq; let _ := hstrq
    obtain ⟨φ, hφ_lt⟩ : ∃ φ : ContinuousFormula L n, (p.eval φ : ℝ) < (q.eval φ : ℝ) := by
      obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, p.eval φ₀ ≠ q.eval φ₀ := by
        by_contra h; push Not at h; exact hpq (CompleteContinuousType.ext (funext h))
      rcases lt_or_gt_of_ne (fun h ↦ hφ₀ (Subtype.ext h)) with h | h
      · exact ⟨φ₀, h⟩
      · refine ⟨.neg φ₀, ?_⟩
        rw [← congrArg Subtype.val (congrFun hp (.neg φ₀)),
          ← congrArg Subtype.val (congrFun hq (.neg φ₀)),
          realizedType_apply_val, realizedType_apply_val, evalFormula_neg, evalFormula_neg,
          ← realizedType_apply_val Mp ap φ₀, ← realizedType_apply_val Mq aq φ₀,
          congrArg Subtype.val (congrFun hp φ₀), congrArg Subtype.val (congrFun hq φ₀)]
        linarith
    have hd : 0 < (q.eval φ : ℝ) - (p.eval φ : ℝ) := sub_pos.mpr hφ_lt
    let χ : ContinuousFormula L n :=
      scaleClamp (1 / ((q.eval φ : ℝ) -
        (p.eval φ : ℝ))) (by positivity) (.tsub φ (.const (p.eval φ)))
    have hχp : evalFormula (M := Mp) χ ap = 0 := by
      simp only [χ, scaleClamp, evalFormula_connective, evalFormula_tsub, evalFormula_const]
      rw [← realizedType_apply_val Mp ap φ, congrArg Subtype.val (congrFun hp φ)]
      simp
    have hχq : evalFormula (M := Mq) χ aq = 1 := by
      simp only [χ, scaleClamp, evalFormula_connective, evalFormula_tsub, evalFormula_const]
      rw [← realizedType_apply_val Mq aq φ, congrArg Subtype.val (congrFun hq φ),
        max_eq_left hd.le, one_div_mul_cancel hd.ne', min_self]
    refine ⟨.max (.min (.const (f q)) χ) (.min (.const (f p)) (.neg χ)), ?_, ?_⟩
    · apply Subtype.ext
      rw [← congrArg Subtype.val (congrFun hp _), realizedType_apply_val,
        evalFormula_max, evalFormula_min, evalFormula_min, evalFormula_const, evalFormula_const,
        evalFormula_neg, hχp, sub_zero, min_eq_right (f q).2.1, min_eq_left (f p).2.2,
        max_eq_right (f p).2.1]
    · apply Subtype.ext
      rw [← congrArg Subtype.val (congrFun hq _), realizedType_apply_val,
        evalFormula_max, evalFormula_min, evalFormula_min, evalFormula_const, evalFormula_const,
        evalFormula_neg, hχq, sub_self, min_eq_left (f q).2.2, min_eq_right (f p).2.1,
        max_eq_left (f q).2.1]

private lemma eval_fold_bounds {n : ℕ} (p : CompleteContinuousType.{u, v, m} T n)
    (l : List (ContinuousFormula L n)) :
    ((∀ φ ∈ l, (p.eval (l.foldr .min (.const ⟨1, zero_le_one, le_rfl⟩)) : ℝ) ≤ (p.eval φ : ℝ)) ∧
     ∀ r : ℝ, r < 1 → (∀ φ ∈ l, r < (p.eval φ : ℝ)) →
      r < (p.eval (l.foldr .min (.const ⟨1, zero_le_one, le_rfl⟩)) : ℝ)) ∧
    ((∀ φ ∈ l, (p.eval φ : ℝ) ≤ (p.eval (maxListForm l) : ℝ)) ∧
     ∀ r : ℝ, 0 < r → (∀ φ ∈ l, (p.eval φ : ℝ) < r) →
      (p.eval (maxListForm l) : ℝ) < r) := by
  obtain ⟨M, hM, hcs, hne, hbd, hstr, a, _, hp⟩ := continuousCompactness_realize_type p
  let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
  have hev : ∀ φ, (p.eval φ : ℝ) = evalFormula (M := M) φ a :=
    fun φ ↦ (congrArg Subtype.val (congrFun hp φ)).symm
  induction l with
  | nil =>
    exact ⟨⟨fun _ h ↦ by simp at h, fun _ hr _ ↦ by simp [hev, hr]⟩,
      ⟨fun _ h ↦ by simp at h, fun _ hr _ ↦ by simp [maxListForm, hev, hr]⟩⟩
  | cons ψ l ih =>
    refine ⟨⟨fun φ hφ ↦ by
        rw [List.foldr_cons, hev (.min _ _), evalFormula_min, ← hev ψ, ← hev]
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.1.1 φ hm),
      fun r hr hlt ↦ by
        rw [List.foldr_cons, hev (.min _ _), evalFormula_min, ← hev ψ, ← hev]
        exact lt_min (hlt ψ (by simp)) (ih.1.2 r hr fun χ hχ ↦ hlt χ (by simp [hχ]))⟩,
      ⟨fun φ hφ ↦ by
        dsimp only [maxListForm]; rw [List.foldr_cons, hev (.max _ _), evalFormula_max, ← hev ψ,
          ← hev]
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact le_max_left _ _
        · exact (ih.2.1 φ hm).trans (le_max_right _ _),
      fun r hr hlt ↦ by
        dsimp only [maxListForm]; rw [List.foldr_cons, hev (.max _ _), evalFormula_max, ← hev ψ,
          ← hev]
        exact max_lt (hlt ψ (by simp)) (ih.2.2 r hr fun χ hχ ↦ hlt χ (by simp [hχ]))⟩⟩

/-- Stone–Weierstrass characterization of continuous definable predicates: a `[0, 1]`-valued
predicate `f` on `CompleteContinuousType T n` is definable (continuous in the logic topology) if
and only if it is a uniform limit of evaluations of `ContinuousFormula L n` formulas. -/
theorem continuousDefinablePred_uniformLimit_formulas {n : ℕ}
    (f : CompleteContinuousType.{u, v, m} T n → Set.Icc (0 : ℝ) 1) :
    ContinuousDefinablePred f ↔ ∃ φs : ℕ → ContinuousFormula L n,
      TendstoUniformly (fun k p ↦ (p.eval (φs k) : ℝ)) (fun p ↦ (f p : ℝ)) atTop := by
  rw [continuousDefinablePred_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨φs, hlim⟩ ↦ continuous_induced_rng.mpr
    (TendstoUniformly.continuous hlim (Filter.Eventually.of_forall fun k ↦
      CompleteContinuousType.eval_val_continuous (φs k)).frequently)⟩
  have happrox : ∀ ε > (0 : ℝ), ∃ Φ : ContinuousFormula L n,
      ∀ x : CompleteContinuousType.{u, v, m} T n, |(x.eval Φ : ℝ) - (f x : ℝ)| < ε := by
    intro ε hε
    have hupper : ∀ p : CompleteContinuousType.{u, v, m} T n, ∃ θ : ContinuousFormula L n,
        (f p : ℝ) - ε < (p.eval θ : ℝ) ∧ ∀ x, (x.eval θ : ℝ) < (f x : ℝ) + ε := by
      intro p; choose ψ hψp hψq using fun q ↦ exists_formula_exact_pair f p q
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
        (fun q ↦ {x : CompleteContinuousType.{u, v, m} T n |
          (x.eval (ψ q) : ℝ) < (f x : ℝ) + ε})
        (fun q ↦ isOpen_lt (CompleteContinuousType.eval_val_continuous (ψ q))
          ((continuous_subtype_val.comp hf).add continuous_const))
        (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by
          change (x.eval (ψ x) : ℝ) < _; rw [hψq x]; linarith⟩)
      refine ⟨(s.toList.map ψ).foldr .min (.const ⟨1, zero_le_one, le_rfl⟩),
        (eval_fold_bounds p (s.toList.map ψ)).1.2 _ (by linarith [(f p).2.2])
          fun χ hχ ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hχ; rw [hψp q]; linarith,
        fun x ↦ by
          obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
          exact ((eval_fold_bounds x (s.toList.map ψ)).1.1 (ψ q)
            (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqs, rfl⟩)).trans_lt hxq⟩
    choose θ hθ_gt hθ_lt using hupper
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun p ↦ {x : CompleteContinuousType.{u, v, m} T n |
        (f x : ℝ) - ε < (x.eval (θ p) : ℝ)})
      (fun p ↦ isOpen_lt ((continuous_subtype_val.comp hf).sub continuous_const)
        (CompleteContinuousType.eval_val_continuous (θ p)))
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hθ_gt x⟩)
    refine ⟨maxListForm (t.toList.map θ), fun x ↦ abs_lt.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      change (f x : ℝ) - ε < (x.eval (θ p) : ℝ) at hxp
      linarith [(eval_fold_bounds x (t.toList.map θ)).2.1 (θ p)
        (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpt, rfl⟩)]
    · linarith [(eval_fold_bounds x (t.toList.map θ)).2.2 ((f x : ℝ) + ε)
        (by linarith [(f x).2.1]) fun χ hχ ↦ by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hχ; exact hθ_lt p x]
  choose φs hφs using fun k : ℕ ↦ happrox (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨φs, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hφs k x).trans_le ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)

end StoneWeierstrassSection

/-- Non-degenerate witness on `HilbertUnitBall ℝ`: its complete theory is complete, its 1-type
space contains two distinct types at positive `typeDist`, and distance to the origin yields a
nonconstant `ContinuousDefinablePred`. -/
theorem completeContinuousType_hilbert_nonvacuous :
    let T := completeTheory (L := hilbertUnitBallSignature) (HilbertUnitBall ℝ)
    IsCompleteContinuousTheory.{0, 0, 0} T ∧
    ∃ (p q : CompleteContinuousType.{0, 0, 0} T 1)
      (f : CompleteContinuousType.{0, 0, 0} T 1 → Set.Icc (0 : ℝ) 1),
      p ≠ q ∧ 0 < typeDist p q ∧ ContinuousDefinablePred f ∧ f p ≠ f q := by
  let T := completeTheory (L := hilbertUnitBallSignature) (HilbertUnitBall ℝ)
  have hT : IsCompleteContinuousTheory.{0, 0, 0} T :=
    isCompleteContinuousTheory_completeTheory (HilbertUnitBall ℝ)
  let x₀ : HilbertUnitBall ℝ := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let x₁ : HilbertUnitBall ℝ := ⟨⟨1, by simp [Metric.mem_closedBall]⟩⟩
  let p : CompleteContinuousType.{0, 0, 0} T 1 :=
    ⟨realizedType (L := hilbertUnitBallSignature) (HilbertUnitBall ℝ) ![x₀],
     subset_closure ⟨HilbertUnitBall ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
       inferInstance, ![x₀], modelsTheory_completeTheory _, rfl⟩⟩
  let q : CompleteContinuousType.{0, 0, 0} T 1 :=
    ⟨realizedType (L := hilbertUnitBallSignature) (HilbertUnitBall ℝ) ![x₁],
     subset_closure ⟨HilbertUnitBall ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
       inferInstance, ![x₁], modelsTheory_completeTheory _, rfl⟩⟩
  let φ : ContinuousFormula hilbertUnitBallSignature 1 :=
    .distEq (.var 0) (.func HilbertUnitBallFun.zero Fin.elim0)
  have hzero : ∀ v : Fin 1 → HilbertUnitBall ℝ,
      ((evalTerm (L := hilbertUnitBallSignature) (M := HilbertUnitBall ℝ)
        (.func HilbertUnitBallFun.zero Fin.elim0) v).val : ℝ) = 0 := fun v ↦ by
    have h1 := evalTerm_func (L := hilbertUnitBallSignature) (M := HilbertUnitBall ℝ)
      (f := HilbertUnitBallFun.zero) Fin.elim0 v
    rw [h1]
    exact hilbertUnitBall_funMap_zero (H := ℝ) _
  have hpφ : (p.eval φ : ℝ) = 0 := by
    dsimp only [p, φ]
    rw [realizedType_apply_val, evalFormula_distEq, evalTerm_var, HilbertUnitBall.dist_def, hzero]
    simp [x₀]
  have hqφ : (q.eval φ : ℝ) = 1 / 2 := by
    dsimp only [q, φ]
    rw [realizedType_apply_val, evalFormula_distEq, evalTerm_var, HilbertUnitBall.dist_def, hzero]
    simp [x₁]
  have hpq : p ≠ q := fun h ↦ by
    have h1 := congrArg (fun t : CompleteContinuousType.{0, 0, 0} T 1 ↦ (t.eval φ : ℝ)) h
    rw [hpφ, hqφ] at h1; norm_num at h1
  have hpos : 0 < typeDist p q :=
    lt_of_le_of_ne (typeDist_nonneg p q) fun h ↦ hpq ((typeDist_eq_zero_iff hT p q).mp h.symm)
  refine ⟨hT, p, q, fun r ↦ r.eval φ, hpq, hpos, CompleteContinuousType.eval_continuous φ,
    fun h ↦ by have h1 := congrArg Subtype.val h; rw [hpφ, hqφ] at h1; norm_num at h1⟩

end

end ModelTheory.GrothendieckKeislerVaught
