module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Metric Continuous Logic, Ultraproducts, Łoś Theorem, and Compactness
This module develops `[0, 1]`-valued continuous first-order model theory for bounded complete
metric structures following Ben Yaacov, Berenstein, Henson, and Usvyatsov:
1. **Continuous signatures and bounded metric structures**: `ContModulus`, `RespectsModulus`,
   `ContinuousSignature`, `IsBoundedMetricOne`, and `BoundedMetricStructure`.
2. **Continuous terms and formulas**: `ContinuousTerm`, `ContinuousFormula`, smart constructors
   for standard connectives (`const`, `neg`, `tsub`, `half`, `min`, `max`, `absDiff`),
   `sup`/`inf` quantifiers, inherited uniform-continuity moduli (`termModulus`, `formulaModulus`),
   and uniform modulus respect for `evalFormula`.
3. **Metric ultraproducts and completeness**: `ultraLim`, `MetricUltraproduct`, its metric space
   structure, completeness via the unified fast-Cauchy subsequence proof, and its canonical
   `BoundedMetricStructure` instance.
4. **Continuous Łoś theorem**: `metricUltraproduct_losTheorem`.
5. **Compactness**: `continuousLogic_compactness` and the closed-interval corollary
   `continuousLogic_compactness_le`.
6. **Canonical concrete instances and witnesses**: the rescaled closed unit ball of a real Hilbert
   space (`HilbertUnitBall`) with a concrete witness on `ℝ`, and the probability measure algebra
   (`ProbMeasureEvent`, realized as `{0, 1}`-valued equivalence classes in `MeasureTheory.Lp ℝ 1 μ`)
   with completeness via convergence in measure and a concrete witness on `Bool` with uniform
   probability measure.
All proofs use standard Lean axioms only.
-/

open Filter Topology MeasureTheory
open scoped ENNReal symmDiff

public section

namespace ModelTheory.AECContinuousRobinson

universe u v w u₀

/-! ### 1. Continuity Moduli, Signatures, and Bounded Metric Structures -/

/-- A positive uniform-continuity modulus mapping each tolerance `ε > 0` to `δ > 0`. -/
structure ContModulus where
  /-- The modulus function `ε ↦ δ`. -/
  toFun : ℝ → ℝ
  /-- Strict positivity on positive tolerances. -/
  pos : ∀ {ε : ℝ}, 0 < ε → 0 < toFun ε
/-- The identity continuity modulus `ε ↦ ε`. -/
def ContModulus.id : ContModulus := ⟨fun ε => ε, fun h => h⟩
/-- The constant-one continuity modulus `ε ↦ 1`, suitable for constant maps. -/
def ContModulus.constOne : ContModulus := ⟨fun _ => 1, fun _ => zero_lt_one⟩
/-- The halving continuity modulus `ε ↦ ε / 2`. -/
noncomputable def ContModulus.half : ContModulus := ⟨fun ε => ε / 2, fun h => half_pos h⟩
/-- Pointwise minimum of two continuity moduli. -/
def ContModulus.inf (Δ₁ Δ₂ : ContModulus) : ContModulus :=
  ⟨fun ε => min (Δ₁.toFun ε) (Δ₂.toFun ε), fun h => lt_min (Δ₁.pos h) (Δ₂.pos h)⟩
/-- Composition of two continuity moduli `ε ↦ Δ₂ (Δ₁ ε)`. -/
def ContModulus.comp (Δ₁ Δ₂ : ContModulus) : ContModulus :=
  ⟨fun ε => Δ₂.toFun (Δ₁.toFun ε), fun h => Δ₂.pos (Δ₁.pos h)⟩
/-- Finite pointwise minimum of a `Fin k`-indexed family of continuity moduli. -/
def ContModulus.finInf : {k : ℕ} → (Fin k → ContModulus) → ContModulus
  | 0, _ => ContModulus.constOne
  | _ + 1, Δs => ContModulus.inf (Δs 0) (ContModulus.finInf (fun i => Δs i.succ))
@[simp] theorem ContModulus.id_toFun (ε : ℝ) : ContModulus.id.toFun ε = ε := by rfl
@[simp] theorem ContModulus.constOne_toFun (ε : ℝ) : ContModulus.constOne.toFun ε = 1 := by rfl
@[simp] theorem ContModulus.half_toFun (ε : ℝ) : ContModulus.half.toFun ε = ε / 2 := by rfl
@[simp] theorem ContModulus.inf_toFun (Δ₁ Δ₂ : ContModulus) (ε : ℝ) :
    (ContModulus.inf Δ₁ Δ₂).toFun ε = min (Δ₁.toFun ε) (Δ₂.toFun ε) := by rfl
@[simp] theorem ContModulus.comp_toFun (Δ₁ Δ₂ : ContModulus) (ε : ℝ) :
    (ContModulus.comp Δ₁ Δ₂).toFun ε = Δ₂.toFun (Δ₁.toFun ε) := by rfl
theorem ContModulus.finInf_le {k : ℕ} (Δs : Fin k → ContModulus) (i : Fin k) (ε : ℝ) :
    (ContModulus.finInf Δs).toFun ε ≤ (Δs i).toFun ε := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => exact Fin.cases (min_le_left _ _) (fun j => le_trans (min_le_right _ _) (ih _ j)) i
/-- A map `f : (Fin n → M) → N` respects a continuity modulus `Δ` if `Δ ε`-close tuples in every
coordinate have `ε`-close images. -/
@[expose] def RespectsModulus {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] {n : ℕ}
    (Δ : ContModulus) (f : (Fin n → M) → N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ x y : Fin n → M,
    (∀ i : Fin n, dist (x i) (y i) < Δ.toFun ε) → dist (f x) (f y) ≤ ε
theorem respectsModulus_iff {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] {n : ℕ}
    (Δ : ContModulus) (f : (Fin n → M) → N) :
    RespectsModulus Δ f ↔
      ∀ ε : ℝ, 0 < ε → ∀ x y : Fin n → M,
        (∀ i : Fin n, dist (x i) (y i) < Δ.toFun ε) → dist (f x) (f y) ≤ ε := Iff.rfl
theorem RespectsModulus.mono {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] {n : ℕ}
    {Δ₁ Δ₂ : ContModulus} {f : (Fin n → M) → N}
    (h : RespectsModulus Δ₁ f) (hle : ∀ {ε}, 0 < ε → Δ₂.toFun ε ≤ Δ₁.toFun ε) :
    RespectsModulus Δ₂ f :=
  fun ε hε x y hxy => h ε hε x y fun i => lt_of_lt_of_le (hxy i) (hle hε)
/-- A `[0, 1]`-valued bounded metric continuous signature specifying function and predicate symbols
with explicit uniform-continuity moduli. -/
structure ContinuousSignature : Type (max (u + 1) (v + 1)) where
  /-- Function symbols of arity `n`. -/
  Functions : ℕ → Type u
  /-- Predicate symbols of arity `n`. -/
  Predicates : ℕ → Type v
  /-- Uniform-continuity modulus for each function symbol. -/
  funModulus : ∀ {n : ℕ}, Functions n → ContModulus
  /-- Uniform-continuity modulus for each predicate symbol. -/
  predModulus : ∀ {n : ℕ}, Predicates n → ContModulus
/-- A metric space whose distance is uniformly bounded by `1`. -/
class IsBoundedMetricOne (M : Type*) [PseudoMetricSpace M] : Prop where
  /-- Every pair of points has distance at most `1`. -/
  dist_le_one : ∀ x y : M, dist x y ≤ 1
/-- A `[0, 1]`-bounded complete metric `L`-structure on a nonempty complete metric space `M`. -/
class BoundedMetricStructure (L : ContinuousSignature.{u, v}) (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M] where
  /-- Interpretation of function symbols. -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M
  /-- Every interpreted function respects its continuity modulus. -/
  funMap_respects : ∀ {n : ℕ} (f : L.Functions n), RespectsModulus (L.funModulus f) (funMap f)
  /-- Interpretation of predicate symbols as real-valued maps. -/
  predMap : ∀ {n : ℕ}, L.Predicates n → (Fin n → M) → ℝ
  /-- Every interpreted predicate lands in `[0, 1]`. -/
  predMap_mem_Icc : ∀ {n : ℕ} (P : L.Predicates n) (x : Fin n → M),
    predMap P x ∈ Set.Icc (0 : ℝ) 1
  /-- Every interpreted predicate respects its continuity modulus. -/
  predMap_respects : ∀ {n : ℕ} (P : L.Predicates n), RespectsModulus (L.predModulus P) (predMap P)

/-! ### 2. Continuous Terms, Formulas, Moduli, and Semantics -/

/-- A continuous term in `n` free variables over a signature `L`. -/
inductive ContinuousTerm (L : ContinuousSignature.{u, v}) (n : ℕ) : Type u where
  | var : Fin n → ContinuousTerm L n
  | func : ∀ {k : ℕ}, L.Functions k → (Fin k → ContinuousTerm L n) → ContinuousTerm L n
/-- A continuous formula in `n` free variables over a signature `L`. -/
inductive ContinuousFormula (L : ContinuousSignature.{u, v}) : ℕ → Type (max u v) where
  | distEq {n : ℕ} : ContinuousTerm L n → ContinuousTerm L n → ContinuousFormula L n
  | pred {n k : ℕ} : L.Predicates k → (Fin k → ContinuousTerm L n) → ContinuousFormula L n
  | connective {n k : ℕ} (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1)
      (hc : Continuous c) (fs : Fin k → ContinuousFormula L n) : ContinuousFormula L n
  | sup {n : ℕ} : ContinuousFormula L (n + 1) → ContinuousFormula L n
  | inf {n : ℕ} : ContinuousFormula L (n + 1) → ContinuousFormula L n
/-- A continuous sentence over a signature `L` is a continuous formula with no free variables. -/
abbrev ContinuousSentence (L : ContinuousSignature.{u, v}) : Type (max u v) :=
  ContinuousFormula L 0
private theorem exists_delta_of_continuous_connective {k : ℕ}
    (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Fin k → Set.Icc (0 : ℝ) 1,
      (∀ i : Fin k, dist (u i) (v i) < δ) → dist (c u) (c v) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  exact ⟨δ, hδ, fun u v huv => le_of_lt (h ((dist_pi_lt_iff hδ).2 huv))⟩
/-- A uniform-continuity modulus extracted from a continuous connective on `[0, 1]^k`. -/
noncomputable def ContModulus.ofContinuousConnective {k : ℕ}
    (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) (hc : Continuous c) : ContModulus where
  toFun ε :=
    if hε : 0 < ε then Classical.choose (exists_delta_of_continuous_connective c hc hε) else 1
  pos {ε} hε := by
    simp only [hε, ↓reduceDIte]
    exact (Classical.choose_spec (exists_delta_of_continuous_connective c hc hε)).1
theorem ContModulus.ofContinuousConnective_spec {k : ℕ}
    (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {u v : Fin k → Set.Icc (0 : ℝ) 1}
    (huv : ∀ i : Fin k, dist (u i) (v i) < (ContModulus.ofContinuousConnective c hc).toFun ε) :
    dist (c u) (c v) ≤ ε :=
  (Classical.choose_spec (exists_delta_of_continuous_connective c hc hε)).2 u v fun i => by
    simpa [ContModulus.ofContinuousConnective, hε] using huv i
/-- The explicit uniform-continuity modulus inherited by a continuous term. -/
noncomputable def termModulus {L : ContinuousSignature.{u, v}} {n : ℕ} :
    ContinuousTerm L n → ContModulus
  | .var _ => ContModulus.id
  | .func f ts =>
    ContModulus.comp (ContModulus.comp (L.funModulus f) ContModulus.half)
      (ContModulus.finInf (fun i => termModulus (ts i)))
/-- The explicit uniform-continuity modulus inherited by a continuous formula. -/
noncomputable def formulaModulus {L : ContinuousSignature.{u, v}} :
    {n : ℕ} → ContinuousFormula L n → ContModulus
  | _, .distEq t₁ t₂ =>
    ContModulus.comp ContModulus.half (ContModulus.inf (termModulus t₁) (termModulus t₂))
  | _, .pred P ts =>
    ContModulus.comp (ContModulus.comp (L.predModulus P) ContModulus.half)
      (ContModulus.finInf (fun i => termModulus (ts i)))
  | _, .connective c hc fs =>
    ContModulus.comp
      (ContModulus.comp (ContModulus.ofContinuousConnective c hc) ContModulus.half)
      (ContModulus.finInf (fun i => formulaModulus (fs i)))
  | _, .sup φ => formulaModulus φ
  | _, .inf φ => formulaModulus φ

section Semantics

variable {L : ContinuousSignature.{u, v}} {M : Type w}
  [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
  [BoundedMetricStructure L M]
/-- Interpretation of a continuous term in a bounded metric `L`-structure. -/
def evalTerm {n : ℕ} : ContinuousTerm L n → (Fin n → M) → M
  | .var j, v => v j
  | .func f ts, v => BoundedMetricStructure.funMap f (fun i => evalTerm (ts i) v)
@[simp] theorem evalTerm_var {n : ℕ} (j : Fin n) (v : Fin n → M) :
    evalTerm (L := L) (M := M) (.var j) v = v j := by rfl
@[simp] theorem evalTerm_func {n k : ℕ} (f : L.Functions k) (ts : Fin k → ContinuousTerm L n)
    (v : Fin n → M) : evalTerm (L := L) (M := M) (.func f ts) v =
      BoundedMetricStructure.funMap f (fun i => evalTerm (L := L) (M := M) (ts i) v) := by rfl
theorem evalTerm_respectsModulus {n : ℕ} (t : ContinuousTerm L n) :
    RespectsModulus (termModulus t) (evalTerm (L := L) (M := M) t) := by
  induction t with
  | var j => exact fun _ _ _ _ hxy => le_of_lt (hxy j)
  | func f ts ih =>
    intro ε hε x y hxy
    refine BoundedMetricStructure.funMap_respects f ε hε _ _ fun i => ?_
    have hle := ih i ((L.funModulus f).toFun ε / 2) (half_pos ((L.funModulus f).pos hε)) x y
      fun j => lt_of_lt_of_le (hxy j) (ContModulus.finInf_le (fun r => termModulus (ts r)) i _)
    linarith [(L.funModulus f).pos hε]
private noncomputable def evalFormulaIcc :
    {n : ℕ} → ContinuousFormula L n → (Fin n → M) → Set.Icc (0 : ℝ) 1
  | _, .distEq t₁ t₂, v =>
    ⟨dist (evalTerm (M := M) t₁ v) (evalTerm (M := M) t₂ v),
      dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩
  | _, .pred P ts, v =>
    ⟨BoundedMetricStructure.predMap P (fun i => evalTerm (M := M) (ts i) v),
      BoundedMetricStructure.predMap_mem_Icc P _⟩
  | _, .connective c _ fs, v => c (fun i => evalFormulaIcc (fs i) v)
  | _, .sup φ, v =>
    ⟨⨆ a : M, (evalFormulaIcc φ (Fin.snoc v a)).1, by
      constructor
      · obtain ⟨a₀⟩ := ‹Nonempty M›
        have hbdd : BddAbove (Set.range fun a : M => (evalFormulaIcc φ (Fin.snoc v a)).1) :=
          ⟨1, by rintro _ ⟨a, rfl⟩; exact (evalFormulaIcc φ (Fin.snoc v a)).2.2⟩
        exact le_trans (evalFormulaIcc φ (Fin.snoc v a₀)).2.1 (le_ciSup hbdd a₀)
      · exact ciSup_le fun a => (evalFormulaIcc φ (Fin.snoc v a)).2.2⟩
  | _, .inf φ, v =>
    ⟨⨅ a : M, (evalFormulaIcc φ (Fin.snoc v a)).1, by
      constructor
      · exact le_ciInf fun a => (evalFormulaIcc φ (Fin.snoc v a)).2.1
      · obtain ⟨a₀⟩ := ‹Nonempty M›
        have hbdd : BddBelow (Set.range fun a : M => (evalFormulaIcc φ (Fin.snoc v a)).1) :=
          ⟨0, by rintro _ ⟨a, rfl⟩; exact (evalFormulaIcc φ (Fin.snoc v a)).2.1⟩
        exact le_trans (ciInf_le hbdd a₀) (evalFormulaIcc φ (Fin.snoc v a₀)).2.2⟩
/-- Evaluation of a continuous formula in a bounded metric `L`-structure, returning a value in
`[0, 1]`. -/
noncomputable def evalFormula {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) : ℝ :=
  (evalFormulaIcc (M := M) φ v).1
theorem evalFormula_mem_Icc {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (M := M) φ v ∈ Set.Icc (0 : ℝ) 1 := (evalFormulaIcc (M := M) φ v).2
theorem evalFormula_nonneg {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) :
    0 ≤ evalFormula (M := M) φ v := (evalFormula_mem_Icc (M := M) φ v).1
theorem evalFormula_le_one {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (M := M) φ v ≤ 1 := (evalFormula_mem_Icc (M := M) φ v).2
@[simp] theorem evalFormula_distEq {n : ℕ} (t₁ t₂ : ContinuousTerm L n) (v : Fin n → M) :
    evalFormula (M := M) (.distEq t₁ t₂) v =
      dist (evalTerm (M := M) t₁ v) (evalTerm (M := M) t₂ v) := by rfl
@[simp] theorem evalFormula_pred {n k : ℕ} (P : L.Predicates k) (ts : Fin k → ContinuousTerm L n)
    (v : Fin n → M) :
    evalFormula (M := M) (.pred P ts) v =
      BoundedMetricStructure.predMap P (fun i => evalTerm (M := M) (ts i) v) := by rfl
@[simp] theorem evalFormula_connective {n k : ℕ}
    (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) (hc : Continuous c)
    (fs : Fin k → ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (M := M) (.connective c hc fs) v =
      (c (fun i => ⟨evalFormula (M := M) (fs i) v,
        evalFormula_mem_Icc (M := M) (fs i) v⟩)).1 := by rfl
@[simp] theorem evalFormula_sup {n : ℕ} (φ : ContinuousFormula L (n + 1)) (v : Fin n → M) :
    evalFormula (M := M) (.sup φ) v = ⨆ a : M, evalFormula (M := M) φ (Fin.snoc v a) := by rfl
@[simp] theorem evalFormula_inf {n : ℕ} (φ : ContinuousFormula L (n + 1)) (v : Fin n → M) :
    evalFormula (M := M) (.inf φ) v = ⨅ a : M, evalFormula (M := M) φ (Fin.snoc v a) := by rfl

end Semantics
/-- Evaluation of a continuous sentence in a bounded metric `L`-structure. -/
noncomputable def evalSentence {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] (φ : ContinuousSentence L) : ℝ :=
  evalFormula (M := M) φ Fin.elim0
theorem evalSentence_def {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] (φ : ContinuousSentence L) :
    evalSentence M φ = evalFormula (M := M) φ Fin.elim0 := by rfl
theorem evalSentence_mem_Icc {L : ContinuousSignature.{u, v}} (M : Type w)
    [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
    [BoundedMetricStructure L M] (φ : ContinuousSentence L) :
    evalSentence M φ ∈ Set.Icc (0 : ℝ) 1 := evalFormula_mem_Icc (M := M) φ Fin.elim0
section Semantics
variable {L : ContinuousSignature.{u, v}} {M : Type w}
  [MetricSpace M] [CompleteSpace M] [Nonempty M] [IsBoundedMetricOne M]
  [BoundedMetricStructure L M]
private theorem abs_ciSup_sub_ciSup_le {α : Type*} [Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) (h : ∀ a, |f a - g a| ≤ ε) :
    |(⨆ a, f a) - (⨆ a, g a)| ≤ ε := by
  rw [abs_sub_le_iff]; constructor
  · have h1 : (⨆ a, f a) ≤ (⨆ a, g a) + ε := ciSup_le fun a => by
      linarith [(abs_sub_le_iff.mp (h a)).1, le_ciSup hg a]
    linarith
  · have h2 : (⨆ a, g a) ≤ (⨆ a, f a) + ε := ciSup_le fun a => by
      linarith [(abs_sub_le_iff.mp (h a)).2, le_ciSup hf a]
    linarith
private theorem abs_ciInf_sub_ciInf_le {α : Type*} [Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) (h : ∀ a, |f a - g a| ≤ ε) :
    |(⨅ a, f a) - (⨅ a, g a)| ≤ ε := by
  rw [abs_sub_le_iff]; constructor
  · have h1 : (⨅ a, f a) - ε ≤ (⨅ a, g a) := le_ciInf fun a => by
      linarith [(abs_sub_le_iff.mp (h a)).1, ciInf_le hf a]
    linarith
  · have h2 : (⨅ a, g a) - ε ≤ (⨅ a, f a) := le_ciInf fun a => by
      linarith [(abs_sub_le_iff.mp (h a)).2, ciInf_le hg a]
    linarith
/-- Every continuous formula respects its explicit uniform-continuity modulus uniformly across all
bounded metric `L`-structures. -/
theorem evalFormula_respectsModulus {n : ℕ} (φ : ContinuousFormula L n) :
    RespectsModulus (formulaModulus φ) (evalFormula (M := M) φ) := by
  induction φ with
  | distEq t₁ t₂ =>
    intro ε hε x y hxy
    have h₁ := evalTerm_respectsModulus (M := M) t₁ (ε / 2) (half_pos hε) x y fun i =>
      lt_of_lt_of_le (hxy i) (min_le_left _ _)
    have h₂ := evalTerm_respectsModulus (M := M) t₂ (ε / 2) (half_pos hε) x y fun i =>
      lt_of_lt_of_le (hxy i) (min_le_right _ _)
    simp only [evalFormula_distEq, Real.dist_eq]
    have h1 := dist_triangle4 (evalTerm (M := M) t₁ x) (evalTerm (M := M) t₁ y)
      (evalTerm (M := M) t₂ y) (evalTerm (M := M) t₂ x)
    have h2 := dist_triangle4 (evalTerm (M := M) t₁ y) (evalTerm (M := M) t₁ x)
      (evalTerm (M := M) t₂ x) (evalTerm (M := M) t₂ y)
    rw [dist_comm (evalTerm (M := M) t₂ y) (evalTerm (M := M) t₂ x)] at h1
    rw [dist_comm (evalTerm (M := M) t₁ y) (evalTerm (M := M) t₁ x)] at h2
    rw [abs_sub_le_iff]; constructor <;> linarith
  | pred P ts =>
    intro ε hε x y hxy; simp only [evalFormula_pred]
    refine BoundedMetricStructure.predMap_respects P ε hε _ _ fun i => ?_
    have hle := evalTerm_respectsModulus (M := M) (ts i) ((L.predModulus P).toFun ε / 2)
      (half_pos ((L.predModulus P).pos hε)) x y fun j =>
        lt_of_lt_of_le (hxy j) (ContModulus.finInf_le (fun r => termModulus (ts r)) i _)
    linarith [(L.predModulus P).pos hε]
  | connective c hc fs ih =>
    intro ε hε x y hxy; simp only [evalFormula_connective]
    refine ContModulus.ofContinuousConnective_spec c hc hε fun i => ?_
    change dist (evalFormula (M := M) (fs i) x) (evalFormula (M := M) (fs i) y) < _
    have hle := ih i ((ContModulus.ofContinuousConnective c hc).toFun ε / 2)
      (half_pos ((ContModulus.ofContinuousConnective c hc).pos hε)) x y fun j =>
        lt_of_lt_of_le (hxy j) (ContModulus.finInf_le (fun r => formulaModulus (fs r)) i _)
    linarith [(ContModulus.ofContinuousConnective c hc).pos hε]
  | sup φ ih =>
    intro ε hε x y hxy; simp only [evalFormula_sup, Real.dist_eq]
    refine abs_ciSup_sub_ciSup_le ⟨1, by rintro _ ⟨a, rfl⟩; exact evalFormula_le_one φ _⟩
      ⟨1, by rintro _ ⟨a, rfl⟩; exact evalFormula_le_one φ _⟩ fun a => ?_
    rw [← Real.dist_eq]
    exact ih ε hε (Fin.snoc x a) (Fin.snoc y a) (Fin.lastCases
      (by simp [(formulaModulus φ).pos hε]) fun j => by simpa [formulaModulus] using hxy j)
  | inf φ ih =>
    intro ε hε x y hxy; simp only [evalFormula_inf, Real.dist_eq]
    refine abs_ciInf_sub_ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact evalFormula_nonneg φ _⟩
      ⟨0, by rintro _ ⟨a, rfl⟩; exact evalFormula_nonneg φ _⟩ fun a => ?_
    rw [← Real.dist_eq]
    exact ih ε hε (Fin.snoc x a) (Fin.snoc y a) (Fin.lastCases
      (by simp [(formulaModulus φ).pos hε]) fun j => by simpa [formulaModulus] using hxy j)

/-! #### Smart Constructors for Standard Continuous Connectives -/

/-- Constant `[0, 1]`-valued continuous formula. -/
def ContinuousFormula.const {n : ℕ} (r : Set.Icc (0 : ℝ) 1) : ContinuousFormula L n :=
  .connective (k := 0) (fun _ => r) continuous_const Fin.elim0
/-- Continuous negation `1 - φ`. -/
def ContinuousFormula.neg {n : ℕ} (φ : ContinuousFormula L n) : ContinuousFormula L n :=
  .connective (k := 1)
    (fun v => ⟨1 - (v 0).1, by linarith [(v 0).2.1, (v 0).2.2], by linarith [(v 0).2.1]⟩)
    (Continuous.subtype_mk
      (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))) _) (fun _ => φ)
/-- Truncated subtraction `φ ∸ ψ = max (φ - ψ) 0`. -/
def ContinuousFormula.tsub {n : ℕ} (φ ψ : ContinuousFormula L n) : ContinuousFormula L n :=
  .connective (k := 2)
    (fun v => ⟨max ((v 0).1 - (v 1).1) 0, le_max_right _ _,
      max_le (by linarith [(v 0).2.2, (v 1).2.1]) zero_le_one⟩)
    (Continuous.subtype_mk (((continuous_subtype_val.comp (continuous_apply 0)).sub
      (continuous_subtype_val.comp (continuous_apply 1))).max continuous_const) _) ![φ, ψ]
/-- Halving connective `φ / 2`. -/
noncomputable def ContinuousFormula.half {n : ℕ} (φ : ContinuousFormula L n) :
    ContinuousFormula L n :=
  .connective (k := 1)
    (fun v => ⟨(v 0).1 / 2, by linarith [(v 0).2.1], by linarith [(v 0).2.2]⟩)
    (Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply 0)).div_const 2) _)
    (fun _ => φ)
/-- Pointwise minimum connective `min φ ψ`. -/
def ContinuousFormula.min {n : ℕ} (φ ψ : ContinuousFormula L n) : ContinuousFormula L n :=
  .connective (k := 2)
    (fun v => ⟨Min.min (v 0).1 (v 1).1, le_min (v 0).2.1 (v 1).2.1,
      le_trans (min_le_left _ _) (v 0).2.2⟩)
    (Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply 0)).min
      (continuous_subtype_val.comp (continuous_apply 1))) _) ![φ, ψ]
/-- Pointwise maximum connective `max φ ψ`. -/
def ContinuousFormula.max {n : ℕ} (φ ψ : ContinuousFormula L n) : ContinuousFormula L n :=
  .connective (k := 2)
    (fun v => ⟨Max.max (v 0).1 (v 1).1, le_trans (v 0).2.1 (le_max_left _ _),
      max_le (v 0).2.2 (v 1).2.2⟩)
    (Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply 0)).max
      (continuous_subtype_val.comp (continuous_apply 1))) _) ![φ, ψ]
/-- Absolute difference connective `|φ - ψ|`. -/
def ContinuousFormula.absDiff {n : ℕ} (φ ψ : ContinuousFormula L n) : ContinuousFormula L n :=
  .connective (k := 2)
    (fun v => ⟨|(v 0).1 - (v 1).1|, abs_nonneg _,
      abs_sub_le_iff.mpr ⟨by linarith [(v 0).2.2, (v 1).2.1],
        by linarith [(v 1).2.2, (v 0).2.1]⟩⟩)
    (Continuous.subtype_mk (((continuous_subtype_val.comp (continuous_apply 0)).sub
      (continuous_subtype_val.comp (continuous_apply 1))).abs) _) ![φ, ψ]
@[simp] theorem evalFormula_const {n : ℕ} (r : Set.Icc (0 : ℝ) 1) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.const r) v = r.1 := by rfl
@[simp] theorem evalFormula_neg {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.neg φ) v =
      1 - evalFormula (L := L) (M := M) φ v := by rfl
@[simp] theorem evalFormula_tsub {n : ℕ} (φ ψ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.tsub φ ψ) v =
      Max.max (evalFormula (L := L) (M := M) φ v - evalFormula (L := L) (M := M) ψ v) 0 := by rfl
@[simp] theorem evalFormula_half {n : ℕ} (φ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.half φ) v =
      evalFormula (L := L) (M := M) φ v / 2 := by rfl
@[simp] theorem evalFormula_min {n : ℕ} (φ ψ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.min φ ψ) v =
      Min.min (evalFormula (L := L) (M := M) φ v) (evalFormula (L := L) (M := M) ψ v) := by rfl
@[simp] theorem evalFormula_max {n : ℕ} (φ ψ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.max φ ψ) v =
      Max.max (evalFormula (L := L) (M := M) φ v) (evalFormula (L := L) (M := M) ψ v) := by rfl
@[simp] theorem evalFormula_absDiff {n : ℕ} (φ ψ : ContinuousFormula L n) (v : Fin n → M) :
    evalFormula (L := L) (M := M) (ContinuousFormula.absDiff φ ψ) v =
      |evalFormula (L := L) (M := M) φ v - evalFormula (L := L) (M := M) ψ v| := by rfl

end Semantics

/-! ### 3. Ultralimits, Metric Ultraproducts, and Completeness -/

section UltraLim

variable {ι : Type*} (U : Ultrafilter ι)
/-- The ultralimit of a real-valued function along an ultrafilter `U`. For `[0, 1]`-valued
functions, compactness of `[0, 1]` guarantees convergence to this unique limit. -/
noncomputable def ultraLim (f : ι → ℝ) : ℝ := Filter.limUnder (U : Filter ι) f
theorem ultraLim_def (f : ι → ℝ) : ultraLim U f = Filter.limUnder (U : Filter ι) f := by rfl
theorem ultraLim_eq_of_tendsto {f : ι → ℝ} {x : ℝ} (h : Tendsto f (U : Filter ι) (𝓝 x)) :
    ultraLim U f = x := h.limUnder_eq
private theorem exists_tendsto_Icc_of_mem_Icc {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Tendsto f (U : Filter ι) (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (U.map f)
    (by rw [Ultrafilter.mem_map]; exact Filter.univ_mem' hf)
/-- Any `[0, 1]`-valued family converges along `U` to its `ultraLim`. -/
theorem tendsto_ultraLim {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto f (U : Filter ι) (𝓝 (ultraLim U f)) := by
  obtain ⟨x, _, hx⟩ := exists_tendsto_Icc_of_mem_Icc U hf; rwa [ultraLim_eq_of_tendsto U hx]
theorem ultraLim_mem_Icc {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ultraLim U f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx, htx⟩ := exists_tendsto_Icc_of_mem_Icc U hf; rwa [ultraLim_eq_of_tendsto U htx]
theorem ultraLim_nonneg {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ultraLim U f := (ultraLim_mem_Icc U hf).1
theorem ultraLim_le_one {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ultraLim U f ≤ 1 := (ultraLim_mem_Icc U hf).2
@[simp] theorem ultraLim_const (c : ℝ) : ultraLim U (fun _ => c) = c :=
  ultraLim_eq_of_tendsto U tendsto_const_nhds
theorem ultraLim_congr_eventually {f g : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ i in (U : Filter ι), f i = g i) : ultraLim U f = ultraLim U g :=
  (ultraLim_eq_of_tendsto U ((tendsto_ultraLim U hf).congr' h)).symm
theorem ultraLim_mono {f g : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ i in (U : Filter ι), f i ≤ g i) :
    ultraLim U f ≤ ultraLim U g :=
  le_of_tendsto_of_tendsto (tendsto_ultraLim U hf) (tendsto_ultraLim U hg) h
theorem ultraLim_le_of_eventually_le {f : ι → ℝ} {c : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ i in (U : Filter ι), f i ≤ c) :
    ultraLim U f ≤ c := le_of_tendsto (tendsto_ultraLim U hf) h
theorem le_ultraLim_of_eventually_le {f : ι → ℝ} {c : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ i in (U : Filter ι), c ≤ f i) :
    c ≤ ultraLim U f := ge_of_tendsto (tendsto_ultraLim U hf) h
theorem eventually_lt_of_ultraLim_lt {f : ι → ℝ} {c : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (h : ultraLim U f < c) :
    ∀ᶠ i in (U : Filter ι), f i < c := (tendsto_ultraLim U hf).eventually (gt_mem_nhds h)
theorem ultraLim_add_of_mem_Icc {f g : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    ultraLim U (fun i => f i + g i) = ultraLim U f + ultraLim U g :=
  ultraLim_eq_of_tendsto U ((tendsto_ultraLim U hf).add (tendsto_ultraLim U hg))
theorem ultraLim_sub_of_mem_Icc {f g : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    ultraLim U (fun i => f i - g i) = ultraLim U f - ultraLim U g :=
  ultraLim_eq_of_tendsto U ((tendsto_ultraLim U hf).sub (tendsto_ultraLim U hg))
theorem ultraLim_comp_continuous {k : ℕ}
    (c : (Fin k → Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1) (hc : Continuous c)
    (fs : Fin k → ι → ℝ) (hfs : ∀ j i, fs j i ∈ Set.Icc (0 : ℝ) 1) :
    ultraLim U (fun i => (c (fun j => ⟨fs j i, hfs j i⟩)).1) =
      (c (fun j => ⟨ultraLim U (fs j), ultraLim_mem_Icc U (hfs j)⟩)).1 := by
  have hpi : Tendsto (fun i : ι => fun j : Fin k => (⟨fs j i, hfs j i⟩ : Set.Icc (0 : ℝ) 1))
      (U : Filter ι) (𝓝 fun j : Fin k => ⟨ultraLim U (fs j), ultraLim_mem_Icc U (hfs j)⟩) :=
    tendsto_pi_nhds.mpr fun j => tendsto_subtype_rng.mpr (tendsto_ultraLim U (hfs j))
  exact ultraLim_eq_of_tendsto U ((continuous_subtype_val.comp hc).continuousAt.tendsto.comp hpi)

end UltraLim

private theorem snoc_apply_eq {ι : Type u₀} {M : ι → Type w} {n : ℕ}
    (a : Fin n → ∀ i, M i) (c : ∀ i, M i) (i : ι) :
    (fun j => Fin.snoc (α := fun _ => ∀ i, M i) a c j i) =
      Fin.snoc (α := fun _ => M i) (fun j => a j i) (c i) := by
  funext j; refine Fin.lastCases ?_ ?_ j <;> simp

section Ultraproduct

variable {ι : Type u₀} {M : ι → Type w} [∀ i, MetricSpace (M i)]
/-- Pseudodistance on the Cartesian product `∀ i, M i` along an ultrafilter `U`. -/
noncomputable def MetricUltraproduct.preDist (U : Ultrafilter ι) (x y : ∀ i, M i) : ℝ :=
  ultraLim U (fun i => dist (x i) (y i))
theorem MetricUltraproduct.preDist_def (U : Ultrafilter ι) (x y : ∀ i, M i) :
    MetricUltraproduct.preDist U x y = ultraLim U (fun i => dist (x i) (y i)) := by rfl
private theorem preDist_self (U : Ultrafilter ι) (x : ∀ i, M i) :
    MetricUltraproduct.preDist U x x = 0 := by simp [MetricUltraproduct.preDist]
private theorem preDist_comm (U : Ultrafilter ι) (x y : ∀ i, M i) :
    MetricUltraproduct.preDist U x y = MetricUltraproduct.preDist U y x := by
  simp [MetricUltraproduct.preDist, dist_comm]
variable [∀ i, IsBoundedMetricOne (M i)]
private theorem preDist_mem_Icc (U : Ultrafilter ι) (x y : ∀ i, M i) :
    MetricUltraproduct.preDist U x y ∈ Set.Icc (0 : ℝ) 1 :=
  ultraLim_mem_Icc U fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩
private theorem preDist_triangle (U : Ultrafilter ι) (x y z : ∀ i, M i) :
    MetricUltraproduct.preDist U x z ≤
      MetricUltraproduct.preDist U x y + MetricUltraproduct.preDist U y z :=
  le_of_tendsto_of_tendsto'
    (tendsto_ultraLim U (f := fun i => dist (x i) (z i))
      fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩)
    ((tendsto_ultraLim U (f := fun i => dist (x i) (y i))
      fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩).add
     (tendsto_ultraLim U (f := fun i => dist (y i) (z i))
      fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩))
    (fun i => dist_triangle (x i) (y i) (z i))
/-- Equivalence relation identifying families at `U`-ultralimit distance `0`. -/
@[expose] def MetricUltraproduct.setoid (M : ι → Type w)
    [∀ i, MetricSpace (M i)] [∀ i, IsBoundedMetricOne (M i)]
    (U : Ultrafilter ι) : Setoid (∀ i, M i) where
  r x y := MetricUltraproduct.preDist U x y = 0
  iseqv :=
    { refl := fun x => by exact preDist_self U x
      symm := fun h => by rw [preDist_comm, h]
      trans := fun {x y z} hxy hyz => by
        linarith [preDist_triangle U x y z, (preDist_mem_Icc U x z).1] }
/-- The metric ultraproduct `(∏ M_i)_U` of a family of `[0, 1]`-bounded metric spaces along an
ultrafilter `U`. -/
@[expose] def MetricUltraproduct (M : ι → Type w)
    [∀ i, MetricSpace (M i)] [∀ i, IsBoundedMetricOne (M i)]
    (U : Ultrafilter ι) : Type (max u₀ w) :=
  Quotient (MetricUltraproduct.setoid M U)
/-- Canonical quotient projection into the metric ultraproduct. -/
@[expose] def MetricUltraproduct.mk {U : Ultrafilter ι} (x : ∀ i, M i) :
    MetricUltraproduct M U := Quotient.mk (MetricUltraproduct.setoid M U) x
theorem MetricUltraproduct.mk_out {U : Ultrafilter ι} (x : MetricUltraproduct M U) :
    MetricUltraproduct.mk (U := U) (Quotient.out x) = x := Quotient.out_eq x
theorem MetricUltraproduct.exists_mk {U : Ultrafilter ι} (x : MetricUltraproduct M U) :
    ∃ a : ∀ i, M i, MetricUltraproduct.mk (U := U) a = x := Quotient.exists_rep x
theorem MetricUltraproduct.mk_eq_mk_iff {U : Ultrafilter ι} {x y : ∀ i, M i} :
    MetricUltraproduct.mk (U := U) x = MetricUltraproduct.mk (U := U) y ↔
      MetricUltraproduct.preDist U x y = 0 := Quotient.eq (r := MetricUltraproduct.setoid M U)
private theorem preDist_congr (U : Ultrafilter ι) {x₁ x₂ y₁ y₂ : ∀ i, M i}
    (hx : MetricUltraproduct.preDist U x₁ x₂ = 0)
    (hy : MetricUltraproduct.preDist U y₁ y₂ = 0) :
    MetricUltraproduct.preDist U x₁ y₁ = MetricUltraproduct.preDist U x₂ y₂ := by
  have h2 := preDist_triangle U x₂ y₂ y₁; have h3 := preDist_triangle U x₂ x₁ y₂
  rw [preDist_comm U y₂ y₁] at h2; rw [preDist_comm U x₂ x₁] at h3
  linarith [preDist_triangle U x₁ x₂ y₁, preDist_triangle U x₁ y₁ y₂]
noncomputable instance MetricUltraproduct.instMetricSpace {U : Ultrafilter ι} :
    MetricSpace (MetricUltraproduct M U) where
  dist := Quotient.lift₂ (MetricUltraproduct.preDist U)
    (by intro _ _ _ _ hx hy; exact preDist_congr U hx hy)
  dist_self x := by exact Quotient.inductionOn x fun a => preDist_self U a
  dist_comm x y := by exact Quotient.inductionOn₂ x y fun a b => preDist_comm U a b
  dist_triangle x y z := by exact Quotient.inductionOn₃ x y z fun a b c => preDist_triangle U a b c
  eq_of_dist_eq_zero {x y} h := by exact Quotient.inductionOn₂ x y (fun _ _ h => Quotient.sound h) h
@[simp] theorem MetricUltraproduct.dist_mk {U : Ultrafilter ι} (x y : ∀ i, M i) :
    dist (MetricUltraproduct.mk (U := U) x) (MetricUltraproduct.mk (U := U) y) =
      MetricUltraproduct.preDist U x y := by rfl
instance MetricUltraproduct.instIsBoundedMetricOne {U : Ultrafilter ι} :
    IsBoundedMetricOne (MetricUltraproduct M U) where
  dist_le_one x y := by exact Quotient.inductionOn₂ x y fun a b => (preDist_mem_Icc U a b).2
instance MetricUltraproduct.instNonempty [∀ i, Nonempty (M i)] {U : Ultrafilter ι} :
    Nonempty (MetricUltraproduct M U) := ⟨MetricUltraproduct.mk fun i => Classical.arbitrary (M i)⟩
private theorem snoc_mk_eq {U : Ultrafilter ι} {n : ℕ}
    (a : Fin n → ∀ i, M i) (c : ∀ i, M i) :
    Fin.snoc (α := fun _ => MetricUltraproduct M U)
      (fun j => MetricUltraproduct.mk (U := U) (a j)) (MetricUltraproduct.mk (U := U) c) =
      fun j => MetricUltraproduct.mk (U := U) (Fin.snoc (α := fun _ => ∀ i, M i) a c j) := by
  funext j; refine Fin.lastCases ?_ ?_ j <;> simp

end Ultraproduct

private theorem sum_half_pow_Ico_eq {n m : ℕ} (hnm : n ≤ m) :
    (∑ k ∈ Finset.Ico n m, ((2⁻¹ : ℝ) ^ (k + 2))) = (2⁻¹ : ℝ) ^ (n + 1) - (2⁻¹ : ℝ) ^ (m + 1) := by
  induction m with
  | zero => have h0 : n = 0 := Nat.eq_zero_of_le_zero hnm; subst h0; simp
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have heq : n = m + 1 := by omega
      subst heq; simp
private theorem sum_half_pow_Ico_le (n m : ℕ) :
    (∑ k ∈ Finset.Ico n m, ((2⁻¹ : ℝ) ^ (k + 2))) ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
  by_cases hnm : n ≤ m
  · rw [sum_half_pow_Ico_eq hnm]
    have hpos : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (m + 1) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty_of_le (by omega)]; simp
private theorem dist_le_sum_Ico {α : Type*} [PseudoMetricSpace α] (f : ℕ → α) {n m : ℕ}
    (hnm : n ≤ m) : dist (f n) (f m) ≤ ∑ k ∈ Finset.Ico n m, dist (f k) (f (k + 1)) := by
  induction m with
  | zero => have h0 : n = 0 := Nat.eq_zero_of_le_zero hnm; subst h0; simp
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [Finset.sum_Ico_succ_top h]; linarith [dist_triangle (f n) (f m) (f (m + 1)), ih h]
    · have heq : n = m + 1 := by omega
      subst heq; simp
private theorem fast_cauchy_subseq {α : Type*} [MetricSpace α] {u : ℕ → α} (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, dist (u (φ n)) (u (φ (n + 1))) < (2⁻¹ : ℝ) ^ (n + 2) := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, dist (u m) (u l) < (2⁻¹ : ℝ) ^ (k + 2) := fun k =>
    Metric.cauchySeq_iff.mp hu ((2⁻¹ : ℝ) ^ (k + 2)) (by positivity)
  let N : ℕ → ℕ := fun k => Classical.choose (hN k)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k, N k ≤ φ k := fun k => by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  exact ⟨φ, hφ_strict, fun n => Classical.choose_spec (hN n) (φ n) (hφ_ge n) (φ (n + 1))
    (le_trans (hφ_ge n) (le_of_lt (hφ_strict (Nat.lt_succ_self n))))⟩
private theorem half_pow_lt_of_ge {N n : ℕ} {ε : ℝ} (hN : (2⁻¹ : ℝ) ^ N < ε) (hn : N ≤ n) :
    (2⁻¹ : ℝ) ^ (n + 1) < ε := by
  have hstep : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n := by
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
  exact lt_of_le_of_lt (le_trans hstep (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)) hN
private theorem tendsto_of_dist_le_half_pow {α : Type*} [MetricSpace α] {v : ℕ → α} {a : α}
    (h : ∀ n : ℕ, dist (v n) a ≤ (2⁻¹ : ℝ) ^ (n + 1)) : Tendsto v atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  exact ⟨N, fun n hn => lt_of_le_of_lt (h n) (half_pow_lt_of_ge hN hn)⟩
private theorem exists_nat_flip (P : ℕ → Prop) (h0 : P 0) (hex : ∃ k, ¬ P k) :
    ∃ j : ℕ, P j ∧ ¬ P (j + 1) := by
  classical
  let k₀ := Nat.find hex
  have hk₀ : ¬ P k₀ := Nat.find_spec hex
  have hpos : 0 < k₀ := by by_contra h; rw [show k₀ = 0 by omega] at hk₀; exact hk₀ h0
  refine ⟨k₀ - 1, Classical.not_not.mp (Nat.find_min hex (by omega : k₀ - 1 < k₀)), ?_⟩
  rwa [show k₀ - 1 + 1 = k₀ by omega]

/-- Completeness of the metric ultraproduct `(∏ M_i)_U` of complete `[0, 1]`-bounded metric spaces,
proved by the unified fast-Cauchy subsequence construction. -/
theorem metricUltraproduct_complete {ι : Type u₀} {M : ι → Type w}
    [∀ i, MetricSpace (M i)] [∀ i, CompleteSpace (M i)] [∀ i, IsBoundedMetricOne (M i)]
    {U : Ultrafilter ι} : CompleteSpace (MetricUltraproduct M U) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨φ, hφ_strict, hφ_fast⟩ := fast_cauchy_subseq hu
  let r : ℕ → ∀ i, M i := fun n => Quotient.out (u (φ n))
  have hr_mk : ∀ n, MetricUltraproduct.mk (U := U) (r n) = u (φ n) :=
    fun n => MetricUltraproduct.mk_out (u (φ n))
  let B : ℕ → Set ι := fun n => {i : ι | dist (r n i) (r (n + 1) i) < (2⁻¹ : ℝ) ^ (n + 2)}
  have hB_mem : ∀ n, B n ∈ (U : Filter ι) := fun n => by
    have hlt : MetricUltraproduct.preDist U (r n) (r (n + 1)) < (2⁻¹ : ℝ) ^ (n + 2) := by
      rw [← MetricUltraproduct.dist_mk, hr_mk, hr_mk]; exact hφ_fast n
    exact eventually_lt_of_ultraLim_lt U
      (fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩) hlt
  let A : ℕ → Set ι := Nat.rec Set.univ (fun n prev => prev ∩ B n)
  have hA_mem : ∀ n, A n ∈ (U : Filter ι) := fun n => by
    induction n with
    | zero => exact Filter.univ_mem
    | succ n ih => exact Filter.inter_mem ih (hB_mem n)
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun _ _ hi => hi.1
  have hA_step : ∀ {n i}, i ∈ A (n + 1) → dist (r n i) (r (n + 1) i) < (2⁻¹ : ℝ) ^ (n + 2) :=
    fun hi => hi.2
  have hex_c : ∀ i : ι, ∃ x : M i, ∀ n, i ∈ A n → dist (r n i) x ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
    intro i; classical
    have : Nonempty (M i) := ⟨r 0 i⟩
    rcases Classical.em (∀ k, i ∈ A k) with hall | hall
    · have h_dist_le : ∀ {p q}, p ≤ q → dist (r p i) (r q i) ≤ (2⁻¹ : ℝ) ^ (p + 1) := fun hpq =>
        le_trans (dist_le_sum_Ico (fun k => r k i) hpq)
          (le_trans (Finset.sum_le_sum fun k _ => le_of_lt (hA_step (hall (k + 1))))
            (sum_half_pow_Ico_le _ _))
      have hcauchy_i : CauchySeq (fun k => r k i) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
        refine ⟨N, fun p hp q hq => ?_⟩
        wlog hpq : p ≤ q generalizing p q
        · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
        exact lt_of_le_of_lt (h_dist_le hpq) (half_pow_lt_of_ge hN hp)
      refine ⟨Filter.limUnder atTop (fun k => r k i), fun n _ => ?_⟩
      exact le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp
        hcauchy_i.tendsto_limUnder) (Filter.eventually_atTop.mpr ⟨n, fun _ hnq => h_dist_le hnq⟩)
    · obtain ⟨m, hm_in, hm_not⟩ := exists_nat_flip (fun k => i ∈ A k) trivial (not_forall.mp hall)
      refine ⟨r m i, fun n hi => ?_⟩
      have hnm : n ≤ m := by by_contra hgt; exact hm_not (hA_anti (by omega : m + 1 ≤ n) hi)
      exact le_trans (dist_le_sum_Ico (fun k => r k i) hnm)
        (le_trans (Finset.sum_le_sum fun k hk =>
          le_of_lt (hA_step (hA_anti (Finset.mem_Ico.mp hk).2 hm_in))) (sum_half_pow_Ico_le n m))
  let c : ∀ i, M i := fun i => Classical.choose (hex_c i)
  refine ⟨MetricUltraproduct.mk c, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop
    (tendsto_of_dist_le_half_pow fun n => ?_)⟩
  change dist (u (φ n)) (MetricUltraproduct.mk c) ≤ _
  rw [← hr_mk n, MetricUltraproduct.dist_mk]
  exact ultraLim_le_of_eventually_le U
    (fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩)
    (Filter.mem_of_superset (hA_mem n) fun i hi => Classical.choose_spec (hex_c i) n hi)
instance MetricUltraproduct.instCompleteSpace {ι : Type u₀} {M : ι → Type w}
    [∀ i, MetricSpace (M i)] [∀ i, CompleteSpace (M i)] [∀ i, IsBoundedMetricOne (M i)]
    {U : Ultrafilter ι} : CompleteSpace (MetricUltraproduct M U) := metricUltraproduct_complete

section UltraproductStructure

variable {L : ContinuousSignature.{u, v}} {ι : Type u₀} {M : ι → Type w}
  [∀ i, MetricSpace (M i)] [∀ i, CompleteSpace (M i)] [∀ i, Nonempty (M i)]
  [∀ i, IsBoundedMetricOne (M i)] [∀ i, BoundedMetricStructure L (M i)]
private theorem preDist_funMap_respects (U : Ultrafilter ι)
    {k : ℕ} (f : L.Functions k) {ε : ℝ} (hε : 0 < ε) {a b : Fin k → ∀ i, M i}
    (hab : ∀ j : Fin k, MetricUltraproduct.preDist U (a j) (b j) < (L.funModulus f).toFun ε) :
    MetricUltraproduct.preDist U
      (fun i => BoundedMetricStructure.funMap f (fun j => a j i))
      (fun i => BoundedMetricStructure.funMap f (fun j => b j i)) ≤ ε :=
  ultraLim_le_of_eventually_le U (fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩)
    ((Filter.eventually_all.mpr fun j => eventually_lt_of_ultraLim_lt U
      (fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩) (hab j)).mono fun _ hi =>
      BoundedMetricStructure.funMap_respects f ε hε _ _ hi)
private theorem preDist_predMap_respects (U : Ultrafilter ι)
    {k : ℕ} (P : L.Predicates k) {ε : ℝ} (hε : 0 < ε) {a b : Fin k → ∀ i, M i}
    (hab : ∀ j : Fin k, MetricUltraproduct.preDist U (a j) (b j) < (L.predModulus P).toFun ε) :
    dist (ultraLim U fun i => BoundedMetricStructure.predMap P (fun j => a j i))
      (ultraLim U fun i => BoundedMetricStructure.predMap P (fun j => b j i)) ≤ ε :=
  le_of_tendsto
    ((tendsto_ultraLim U (f := fun i => BoundedMetricStructure.predMap P (fun j => a j i))
      fun _ => BoundedMetricStructure.predMap_mem_Icc P _).dist
     (tendsto_ultraLim U (f := fun i => BoundedMetricStructure.predMap P (fun j => b j i))
      fun _ => BoundedMetricStructure.predMap_mem_Icc P _))
    ((Filter.eventually_all.mpr fun j => eventually_lt_of_ultraLim_lt U
      (fun _ => ⟨dist_nonneg, IsBoundedMetricOne.dist_le_one _ _⟩) (hab j)).mono fun _ hi =>
      BoundedMetricStructure.predMap_respects P ε hε _ _ hi)
/-- Canonical `BoundedMetricStructure` instance on the metric ultraproduct `(∏ M_i)_U`. -/
noncomputable instance MetricUltraproduct.instBoundedMetricStructure {U : Ultrafilter ι} :
    BoundedMetricStructure L (MetricUltraproduct M U) where
  funMap f x := MetricUltraproduct.mk fun i =>
    BoundedMetricStructure.funMap f (fun j => (Quotient.out (x j)) i)
  funMap_respects f := by
    intro _ hε _ _ hxy
    refine preDist_funMap_respects U f hε fun j => ?_
    rw [← MetricUltraproduct.dist_mk, MetricUltraproduct.mk_out, MetricUltraproduct.mk_out]
    exact hxy j
  predMap P x := ultraLim U fun i =>
    BoundedMetricStructure.predMap P (fun j => (Quotient.out (x j)) i)
  predMap_mem_Icc P _ := ultraLim_mem_Icc U fun _ => BoundedMetricStructure.predMap_mem_Icc P _
  predMap_respects P := by
    intro _ hε _ _ hxy
    refine preDist_predMap_respects U P hε fun j => ?_
    rw [← MetricUltraproduct.dist_mk, MetricUltraproduct.mk_out, MetricUltraproduct.mk_out]
    exact hxy j
theorem MetricUltraproduct.funMap_mk {U : Ultrafilter ι} {k : ℕ} (f : L.Functions k)
    (a : Fin k → ∀ i, M i) :
    BoundedMetricStructure.funMap (M := MetricUltraproduct M U) f
        (fun j => MetricUltraproduct.mk (a j)) =
      MetricUltraproduct.mk (fun i => BoundedMetricStructure.funMap f (fun j => a j i)) := by
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
  rw [zero_add]; change MetricUltraproduct.preDist U _ _ ≤ ε
  refine preDist_funMap_respects U f hε fun j => ?_
  rw [← MetricUltraproduct.dist_mk, MetricUltraproduct.mk_out, dist_self]
  exact (L.funModulus f).pos hε
theorem MetricUltraproduct.predMap_mk {U : Ultrafilter ι} {k : ℕ} (P : L.Predicates k)
    (a : Fin k → ∀ i, M i) :
    BoundedMetricStructure.predMap (M := MetricUltraproduct M U) P
        (fun j => MetricUltraproduct.mk (a j)) =
      ultraLim U (fun i => BoundedMetricStructure.predMap P (fun j => a j i)) := by
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
  rw [zero_add]; change dist (ultraLim U _) (ultraLim U _) ≤ ε
  refine preDist_predMap_respects U P hε fun j => ?_
  rw [← MetricUltraproduct.dist_mk, MetricUltraproduct.mk_out, dist_self]
  exact (L.predModulus P).pos hε

/-! ### 4. Continuous Łoś Theorem -/

theorem metricUltraproduct_evalTerm (U : Ultrafilter ι) {n : ℕ}
    (t : ContinuousTerm L n) (a : Fin n → ∀ i, M i) :
    evalTerm (M := MetricUltraproduct M U) t (fun j => MetricUltraproduct.mk (a j)) =
      MetricUltraproduct.mk (fun i => evalTerm (M := M i) t (fun j => a j i)) := by
  induction t with
  | var j => rfl
  | func f ts ih => simp only [evalTerm_func, ih]; exact MetricUltraproduct.funMap_mk f _
/-- The continuous Łoś theorem: the truth value of any continuous formula in a metric ultraproduct
equals the ultralimit of its truth values in the factor structures. -/
theorem metricUltraproduct_losTheorem (U : Ultrafilter ι) {n : ℕ}
    (φ : ContinuousFormula L n) (a : Fin n → ∀ i, M i) :
    evalFormula (M := MetricUltraproduct M U) φ (fun j => MetricUltraproduct.mk (a j)) =
      ultraLim U (fun i => evalFormula (M := M i) φ (fun j => a j i)) := by
  induction φ with
  | distEq t₁ t₂ =>
    simp only [evalFormula_distEq, metricUltraproduct_evalTerm U, MetricUltraproduct.dist_mk,
      MetricUltraproduct.preDist_def]
  | pred P ts =>
    simp only [evalFormula_pred, metricUltraproduct_evalTerm U]
    exact MetricUltraproduct.predMap_mk P _
  | connective c hc fs ih =>
    simp only [evalFormula_connective]
    rw [ultraLim_comp_continuous U c hc
      (fun k_idx i => evalFormula (M := M i) (fs k_idx) (fun j => a j i))
      (fun k_idx i => evalFormula_mem_Icc (fs k_idx) _)]
    exact congrArg (fun v => (c v).1) (funext fun k_idx => Subtype.ext (ih k_idx a))
  | sup φ ih =>
    simp only [evalFormula_sup]; apply le_antisymm
    · refine ciSup_le fun b => ?_
      obtain ⟨c, rfl⟩ := MetricUltraproduct.exists_mk b
      rw [snoc_mk_eq, ih (Fin.snoc (α := fun _ => ∀ i, M i) a c)]
      refine ultraLim_mono U (fun _ => evalFormula_mem_Icc φ _)
        (fun i => by
          simpa [evalFormula_sup] using evalFormula_mem_Icc (M := M i) (.sup φ) (fun j => a j i))
        (Filter.Eventually.of_forall fun i => ?_)
      rw [snoc_apply_eq]
      exact le_ciSup (f := fun x : M i => evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) x))
        ⟨1, by rintro _ ⟨x, rfl⟩; exact evalFormula_le_one (M := M i) φ _⟩ (c i)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hex : ∀ i : ι, ∃ x : M i,
          (⨆ y : M i, evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) y)) - ε <
            evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) x) :=
        fun i => exists_lt_of_lt_ciSup (by linarith)
      let c : ∀ i, M i := fun i => Classical.choose (hex i)
      have hle_lim := le_of_tendsto_of_tendsto'
        ((tendsto_ultraLim U fun i => by
          simpa [evalFormula_sup] using
            evalFormula_mem_Icc (M := M i) (.sup φ) (fun j => a j i)).sub_const ε)
        (tendsto_ultraLim U fun i => evalFormula_mem_Icc φ (Fin.snoc (fun j => a j i) (c i)))
        (fun i => le_of_lt (Classical.choose_spec (hex i)))
      have hle_sup := le_ciSup (f := fun b : MetricUltraproduct M U =>
          evalFormula (M := MetricUltraproduct M U) φ
            (Fin.snoc (fun j => MetricUltraproduct.mk (U := U) (a j)) b))
        ⟨1, by rintro _ ⟨b, rfl⟩; exact evalFormula_le_one φ _⟩ (MetricUltraproduct.mk (U := U) c)
      rw [snoc_mk_eq, ih (Fin.snoc (α := fun _ => ∀ i, M i) a c)] at hle_sup
      simp_rw [snoc_apply_eq] at hle_sup; linarith
  | inf φ ih =>
    simp only [evalFormula_inf]; apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hex : ∀ i : ι, ∃ x : M i,
          evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) x) <
            (⨅ y : M i, evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) y)) + ε :=
        fun i => exists_lt_of_ciInf_lt (by linarith)
      let c : ∀ i, M i := fun i => Classical.choose (hex i)
      have hle_lim := le_of_tendsto_of_tendsto'
        (tendsto_ultraLim U fun i => evalFormula_mem_Icc φ (Fin.snoc (fun j => a j i) (c i)))
        ((tendsto_ultraLim U fun i => by
          simpa [evalFormula_inf] using
            evalFormula_mem_Icc (M := M i) (.inf φ) (fun j => a j i)).add_const ε)
        (fun i => le_of_lt (Classical.choose_spec (hex i)))
      have hinf_le := ciInf_le (f := fun b : MetricUltraproduct M U =>
          evalFormula (M := MetricUltraproduct M U) φ
            (Fin.snoc (fun j => MetricUltraproduct.mk (U := U) (a j)) b))
        ⟨0, by rintro _ ⟨b, rfl⟩; exact evalFormula_nonneg φ _⟩ (MetricUltraproduct.mk (U := U) c)
      rw [snoc_mk_eq, ih (Fin.snoc (α := fun _ => ∀ i, M i) a c)] at hinf_le
      simp_rw [snoc_apply_eq] at hinf_le; linarith
    · refine le_ciInf fun b => ?_
      obtain ⟨c, rfl⟩ := MetricUltraproduct.exists_mk b
      rw [snoc_mk_eq, ih (Fin.snoc (α := fun _ => ∀ i, M i) a c)]
      refine ultraLim_mono U
        (fun i => by
          simpa [evalFormula_inf] using evalFormula_mem_Icc (M := M i) (.inf φ) (fun j => a j i))
        (fun _ => evalFormula_mem_Icc φ _) (Filter.Eventually.of_forall fun i => ?_)
      rw [snoc_apply_eq]
      exact ciInf_le (f := fun x : M i => evalFormula (M := M i) φ (Fin.snoc (fun j => a j i) x))
        ⟨0, by rintro _ ⟨x, rfl⟩; exact evalFormula_nonneg (M := M i) φ _⟩ (c i)
theorem metricUltraproduct_losSentence (U : Ultrafilter ι) (φ : ContinuousSentence L) :
    evalSentence (MetricUltraproduct M U) φ = ultraLim U (fun i => evalSentence (M i) φ) := by
  have h := metricUltraproduct_losTheorem (L := L) (M := M) U φ Fin.elim0
  have h1 : (fun j : Fin 0 => MetricUltraproduct.mk (U := U)
      ((Fin.elim0 : Fin 0 → ∀ i, M i) j)) = Fin.elim0 := funext fun j => Fin.elim0 j
  have h2 : ∀ i, (fun j : Fin 0 => (Fin.elim0 : Fin 0 → ∀ i, M i) j i) = Fin.elim0 :=
    fun _ => funext fun j => Fin.elim0 j
  simpa [evalSentence_def, h1, h2] using h

end UltraproductStructure

/-! ### 5. Continuous-Logic Compactness Theorem -/

private structure CompactModel (L : ContinuousSignature.{u, v}) where
  carrier : Type w
  ms : MetricSpace carrier
  cs : CompleteSpace carrier
  ne : Nonempty carrier
  b1 : IsBoundedMetricOne carrier
  bs : BoundedMetricStructure L carrier
/-- Full continuous-logic compactness: any approximately finitely satisfiable set `T` of
continuous sentences is exactly satisfiable by a complete `[0, 1]`-bounded metric structure. -/
theorem continuousLogic_compactness {L : ContinuousSignature.{u, v}}
    (T : Set (ContinuousSentence L))
    (hfin : ∀ F : Finset (ContinuousSentence L), (↑F : Set (ContinuousSentence L)) ⊆ T →
      ∀ ε : ℝ, 0 < ε →
        ∃ (M : Type w) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M),
          ∀ φ ∈ F, evalSentence M φ ≤ ε) :
    ∃ (M : Type (max u v w)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M),
      ∀ φ ∈ T, evalSentence M φ = 0 := by
  classical
  let ι := {p : Finset (ContinuousSentence L) × ℕ // (↑p.1 : Set (ContinuousSentence L)) ⊆ T}
  have hex : ∀ p : ι, ∃ C : CompactModel.{u, v, w} L,
      ∀ φ ∈ p.1.1, @evalSentence L C.carrier C.ms C.cs C.ne C.b1 C.bs φ ≤
        1 / ((p.1.2 : ℝ) + 1) := fun p => by
    obtain ⟨M, ms, cs, ne, b1, bs, hM⟩ := hfin p.1.1 p.2 (1 / ((p.1.2 : ℝ) + 1)) (by positivity)
    exact ⟨⟨M, ms, cs, ne, b1, bs⟩, hM⟩
  let C : ι → CompactModel.{u, v, w} L := fun p => Classical.choose (hex p)
  let M : ι → Type w := fun p => (C p).carrier
  let instMS : ∀ p, MetricSpace (M p) := fun p => (C p).ms
  let instCS : ∀ p, CompleteSpace (M p) := fun p => (C p).cs
  let instNE : ∀ p, Nonempty (M p) := fun p => (C p).ne
  let instB1 : ∀ p, IsBoundedMetricOne (M p) := fun p => (C p).b1
  let instBS : ∀ p, BoundedMetricStructure L (M p) := fun p => (C p).bs
  have hsat : ∀ p : ι, ∀ φ ∈ p.1.1, evalSentence (M p) φ ≤ 1 / ((p.1.2 : ℝ) + 1) :=
    fun p => Classical.choose_spec (hex p)
  let cone : ι → Set ι := fun p₀ => {p : ι | p₀.1.1 ⊆ p.1.1 ∧ p₀.1.2 ≤ p.1.2}
  let ℱ : Filter ι := ⨅ p₀ : ι, Filter.principal (cone p₀)
  have hℱ_neBot : ℱ.NeBot := by
    have : Nonempty ι := ⟨⟨(∅, 0), by simp⟩⟩
    have hdir : Directed (· ≥ ·) (fun p₀ : ι => Filter.principal (cone p₀)) := fun p₁ p₂ =>
      ⟨⟨(p₁.1.1 ∪ p₂.1.1, max p₁.1.2 p₂.1.2), by
        simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨p₁.2, p₂.2⟩⟩,
        Filter.principal_mono.mpr fun _ hp =>
          ⟨Finset.Subset.trans Finset.subset_union_left hp.1, le_trans (le_max_left _ _) hp.2⟩,
        Filter.principal_mono.mpr fun _ hp =>
          ⟨Finset.Subset.trans Finset.subset_union_right hp.1, le_trans (le_max_right _ _) hp.2⟩⟩
    exact (Filter.iInf_neBot_iff_of_directed' hdir).mpr
      fun p₀ => Filter.principal_neBot_iff.mpr ⟨p₀, Finset.Subset.refl _, le_rfl⟩
  let U : Ultrafilter ι := Ultrafilter.of ℱ
  have hU_cone : ∀ p₀ : ι, cone p₀ ∈ (U : Filter ι) := fun p₀ =>
    Ultrafilter.of_le ℱ (Filter.mem_iInf_of_mem p₀ (Filter.mem_principal_self _))
  refine ⟨MetricUltraproduct M U, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun φ hφ => le_antisymm
      (le_of_forall_pos_le_add fun ε hε => ?_) (evalSentence_mem_Icc _ φ).1⟩
  rw [zero_add, metricUltraproduct_losSentence U φ]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine le_trans (ultraLim_le_of_eventually_le U (fun p => evalSentence_mem_Icc (M p) φ) ?_)
    (le_of_lt hk)
  refine Filter.mem_of_superset (hU_cone ⟨({φ}, k), by simp [hφ]⟩) fun p hp =>
    le_trans (hsat p φ (hp.1 (Finset.mem_singleton_self φ))) ?_
  gcongr; exact_mod_cast hp.2
/-- Closed-interval form of continuous-logic compactness: if every finite subset of `T` is
approximately satisfied up to `r φ + ε`, then `T` has a model with `evalSentence M φ ≤ r φ`. -/
theorem continuousLogic_compactness_le {L : ContinuousSignature.{u, v}}
    (T : Set (ContinuousSentence L)) (r : ContinuousSentence L → ℝ)
    (hfin : ∀ F : Finset (ContinuousSentence L), (↑F : Set (ContinuousSentence L)) ⊆ T →
      ∀ ε : ℝ, 0 < ε →
        ∃ (M : Type w) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M),
          ∀ φ ∈ F, evalSentence M φ ≤ r φ + ε) :
    ∃ (M : Type (max u v w)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M),
      ∀ φ ∈ T, evalSentence M φ ≤ r φ := by
  classical
  have hr_nonneg : ∀ φ ∈ T, 0 ≤ r φ := fun φ hφ => by
    by_contra hneg; push Not at hneg
    obtain ⟨M, _, _, _, _, _, hM⟩ := hfin {φ} (by simp [hφ]) (-r φ / 2) (by linarith)
    linarith [(evalSentence_mem_Icc M φ).1, hM φ (Finset.mem_singleton_self φ)]
  let clamp : ContinuousSentence L → Set.Icc (0 : ℝ) 1 := fun φ =>
    ⟨min (max (r φ) 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  let shift : ContinuousSentence L → ContinuousSentence L := fun φ =>
    ContinuousFormula.tsub φ (ContinuousFormula.const (clamp φ))
  obtain ⟨M, _, _, _, _, _, hM⟩ := continuousLogic_compactness (shift '' T) fun F hF ε hε => by
    have hpre : ∀ ψ : F, ∃ φ ∈ T, shift φ = ψ.1 := fun ψ => hF ψ.2
    let G : Finset (ContinuousSentence L) := F.attach.image fun ψ => Classical.choose (hpre ψ)
    have hG : (↑G : Set (ContinuousSentence L)) ⊆ T := by
      intro φ hφ
      simp only [G, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and] at hφ
      obtain ⟨ψ, rfl⟩ := hφ; exact (Classical.choose_spec (hpre ψ)).1
    obtain ⟨M, _, _, _, _, _, hM⟩ := hfin G hG ε hε
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun ψ hψ => ?_⟩
    let ψ' : F := ⟨ψ, hψ⟩
    let φ := Classical.choose (hpre ψ')
    have hφ_mem : φ ∈ T := (Classical.choose_spec (hpre ψ')).1
    have hφ_eq : shift φ = ψ := (Classical.choose_spec (hpre ψ')).2
    have hle := hM φ (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach F ψ', rfl⟩)
    rw [← hφ_eq, evalSentence_def]; rw [evalSentence_def] at hle
    simp only [shift, evalFormula_tsub, evalFormula_const]
    refine max_le ?_ (le_of_lt hε)
    have h1 := evalFormula_le_one (M := M) φ Fin.elim0
    have hcl : (clamp φ).1 = min (r φ) 1 := by simp [clamp, max_eq_left (hr_nonneg φ hφ_mem)]
    rw [hcl]; rcases le_total (r φ) 1 with hle1 | hge1
    · rw [min_eq_left hle1]; linarith
    · rw [min_eq_right hge1]; linarith
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun φ hφ => ?_⟩
  have h0 := hM (shift φ) ⟨φ, hφ, rfl⟩
  rw [evalSentence_def] at h0 ⊢; simp only [shift, evalFormula_tsub, evalFormula_const] at h0
  have hcl : (clamp φ).1 ≤ r φ := by
    simp only [clamp, max_eq_left (hr_nonneg φ hφ)]; exact min_le_left _ _
  linarith [le_trans (le_max_left _ _) (le_of_eq h0)]

/-! ### 6. Canonical Concrete Instances and Non-Vacuity Witnesses -/

/-! #### 6A. Rescaled Closed Unit Ball of a Real Hilbert Space -/

/-- Function symbols for the continuous language of Hilbert space unit balls: `0`, negation `-x`,
and midpoint `(x + y) / 2`. -/
inductive HilbertUnitBallFun : ℕ → Type where
  | zero : HilbertUnitBallFun 0
  | neg : HilbertUnitBallFun 1
  | midpoint : HilbertUnitBallFun 2
/-- Predicate symbols for the continuous language of Hilbert space unit balls: the rescaled inner
product `(⟪x, y⟫ + 1) / 2`. -/
inductive HilbertUnitBallPred : ℕ → Type where
  | innerProd : HilbertUnitBallPred 2
/-- The continuous signature of `[0, 1]`-bounded Hilbert space unit balls. -/
@[expose] noncomputable def hilbertUnitBallSignature : ContinuousSignature.{0, 0} where
  Functions := HilbertUnitBallFun
  Predicates := HilbertUnitBallPred
  funModulus | .zero => ContModulus.constOne | .neg => ContModulus.id | .midpoint => ContModulus.id
  predModulus | .innerProd => ContModulus.half
/-- The closed unit ball `Metric.closedBall (0 : H) 1` of a real Hilbert space, equipped with the
`[0, 1]`-bounded rescaled metric `d(x, y) = ‖x - y‖ / 2`. -/
@[ext]
structure HilbertUnitBall (H : Type w) [NormedAddCommGroup H] where
  /-- The underlying point in `Metric.closedBall (0 : H) 1`. -/
  val : Metric.closedBall (0 : H) 1

section HilbertBall

variable {H : Type w} [NormedAddCommGroup H]
theorem HilbertUnitBall.norm_le_one (x : HilbertUnitBall H) : ‖(x.val : H)‖ ≤ 1 := by
  have h := x.val.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
instance HilbertUnitBall.instNonempty : Nonempty (HilbertUnitBall H) :=
  ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩⟩
noncomputable instance HilbertUnitBall.instMetricSpace : MetricSpace (HilbertUnitBall H) where
  dist x y := ‖(x.val : H) - (y.val : H)‖ / 2
  dist_self x := by simp
  dist_comm x y := by rw [norm_sub_rev]
  dist_triangle x y z := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (x.val : H) (y.val : H) (z.val : H)]
  eq_of_dist_eq_zero {x y} h :=
    HilbertUnitBall.ext (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))))
theorem HilbertUnitBall.dist_def (x y : HilbertUnitBall H) :
    dist x y = ‖(x.val : H) - (y.val : H)‖ / 2 := by rfl
instance HilbertUnitBall.instIsBoundedMetricOne : IsBoundedMetricOne (HilbertUnitBall H) where
  dist_le_one x y := by
    rw [HilbertUnitBall.dist_def]
    linarith [norm_sub_le (x.val : H) (y.val : H), x.norm_le_one, y.norm_le_one]
instance HilbertUnitBall.instCompleteSpace [CompleteSpace H] :
    CompleteSpace (HilbertUnitBall H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => ((u n).val : H)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by
      have h := hN m hm n hn; rw [HilbertUnitBall.dist_def] at h; rw [dist_eq_norm]; linarith⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨⟨a, Metric.isClosed_closedBall.mem_of_tendsto ha
    (Filter.Eventually.of_forall fun n => (u n).val.2)⟩⟩, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ha (2 * ε) (by linarith)
  exact ⟨N, fun n hn => by
    have h := hN n hn; rw [dist_eq_norm] at h; rw [HilbertUnitBall.dist_def]; linarith⟩
/-- Canonical `BoundedMetricStructure` instance on the rescaled closed unit ball of any real
Hilbert space `H`. -/
noncomputable instance hilbertUnitBallStructure [InnerProductSpace ℝ H] [CompleteSpace H] :
    BoundedMetricStructure hilbertUnitBallSignature (HilbertUnitBall H) where
  funMap
    | .zero, _ => ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    | .neg, x => ⟨⟨-(x 0).val, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]; exact (x 0).norm_le_one⟩⟩
    | .midpoint, x => ⟨⟨(2⁻¹ : ℝ) • ((x 0).val.1 + (x 1).val.1), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le (x 0).val.1 (x 1).val.1, (x 0).norm_le_one, (x 1).norm_le_one]⟩⟩
  funMap_respects
    | .zero => fun _ hε _ _ _ => by simp [le_of_lt hε]
    | .neg => fun _ _ x y hxy => by
        have h0 := hxy 0
        simp only [HilbertUnitBall.dist_def, hilbertUnitBallSignature, ContModulus.id_toFun] at h0 ⊢
        rw [show -((x 0).val : H) - -((y 0).val : H) = -(((x 0).val : H) - ((y 0).val : H)) by abel,
          norm_neg]; exact le_of_lt h0
    | .midpoint => fun _ _ x y hxy => by
        have h0 := hxy 0; have h1 := hxy 1
        simp only [HilbertUnitBall.dist_def, hilbertUnitBallSignature,
          ContModulus.id_toFun] at h0 h1 ⊢
        set a₀ : H := (x 0).val.1; set a₁ : H := (x 1).val.1
        set b₀ : H := (y 0).val.1; set b₁ : H := (y 1).val.1
        rw [show (2⁻¹ : ℝ) • (a₀ + a₁) - (2⁻¹ : ℝ) • (b₀ + b₁) =
            (2⁻¹ : ℝ) • ((a₀ - b₀) + (a₁ - b₁)) by rw [← smul_sub]; congr 1; abel,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le (a₀ - b₀) (a₁ - b₁)]
  predMap | .innerProd, x => (inner ℝ (x 0).val.1 (x 1).val.1 + 1) / 2
  predMap_mem_Icc
    | .innerProd, x => by
        have habs : |inner ℝ (x 0).val.1 (x 1).val.1| ≤ 1 := le_trans (abs_real_inner_le_norm _ _)
          (by nlinarith [(x 0).norm_le_one, (x 1).norm_le_one,
            norm_nonneg (x 0).val.1, norm_nonneg (x 1).val.1])
        rw [abs_le] at habs; constructor <;> linarith
  predMap_respects
    | .innerProd => fun _ _ x y hxy => by
        have h0 := hxy 0; have h1 := hxy 1
        simp only [HilbertUnitBall.dist_def, hilbertUnitBallSignature,
          ContModulus.half_toFun] at h0 h1
        set a₀ : H := (x 0).val.1; set a₁ : H := (x 1).val.1
        set b₀ : H := (y 0).val.1; set b₁ : H := (y 1).val.1
        rw [Real.dist_eq, show (inner ℝ a₀ a₁ + 1) / 2 - (inner ℝ b₀ b₁ + 1) / 2 =
            (inner ℝ (a₀ - b₀) a₁ + inner ℝ b₀ (a₁ - b₁)) / 2 by
            rw [inner_sub_left, inner_sub_right]; ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcs1 : |inner ℝ (a₀ - b₀) a₁| ≤ ‖a₀ - b₀‖ := by
          nlinarith [abs_real_inner_le_norm (a₀ - b₀) a₁, (x 1).norm_le_one, norm_nonneg (a₀ - b₀)]
        have hcs2 : |inner ℝ b₀ (a₁ - b₁)| ≤ ‖a₁ - b₁‖ := by
          nlinarith [abs_real_inner_le_norm b₀ (a₁ - b₁), (y 0).norm_le_one, norm_nonneg (a₁ - b₁)]
        linarith [abs_add_le (inner ℝ (a₀ - b₀) a₁) (inner ℝ b₀ (a₁ - b₁))]
@[simp] theorem hilbertUnitBall_funMap_zero [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Fin 0 → HilbertUnitBall H) :
    ((BoundedMetricStructure.funMap (L := hilbertUnitBallSignature)
      HilbertUnitBallFun.zero v).val : H) = 0 := by rfl
@[simp] theorem hilbertUnitBall_funMap_midpoint [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Fin 2 → HilbertUnitBall H) :
    ((BoundedMetricStructure.funMap (L := hilbertUnitBallSignature)
      HilbertUnitBallFun.midpoint v).val : H) = (2⁻¹ : ℝ) • ((v 0).val.1 + (v 1).val.1) := by rfl
@[simp] theorem hilbertUnitBall_predMap_innerProd [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : Fin 2 → HilbertUnitBall H) :
    BoundedMetricStructure.predMap (L := hilbertUnitBallSignature)
      HilbertUnitBallPred.innerProd v = (inner ℝ (v 0).val.1 (v 1).val.1 + 1) / 2 := by rfl

end HilbertBall

/-- Non-degenerate witness for `hilbertUnitBallStructure` on `ℝ`, exhibiting distinct unit-ball
points at distance `1`, inner-product values `1` and `0`, and midpoint `0`. -/
theorem hilbertUnitBall_nondegenerate_witness :
    ∃ x y : HilbertUnitBall ℝ,
      dist x y = 1 ∧
      BoundedMetricStructure.predMap (L := hilbertUnitBallSignature)
        HilbertUnitBallPred.innerProd ![x, x] = 1 ∧
      BoundedMetricStructure.predMap (L := hilbertUnitBallSignature)
        HilbertUnitBallPred.innerProd ![x, y] = 0 ∧
      BoundedMetricStructure.funMap (L := hilbertUnitBallSignature)
        HilbertUnitBallFun.midpoint ![x, y] =
        BoundedMetricStructure.funMap (L := hilbertUnitBallSignature)
          HilbertUnitBallFun.zero Fin.elim0 := by
  let x : HilbertUnitBall ℝ := ⟨⟨1, by simp [Metric.mem_closedBall]⟩⟩
  let y : HilbertUnitBall ℝ := ⟨⟨-1, by simp [Metric.mem_closedBall]⟩⟩
  exact ⟨x, y, by simp [x, y, HilbertUnitBall.dist_def]; norm_num, by simp [x], by simp [x, y],
    HilbertUnitBall.ext (Subtype.ext (by simp [x, y]))⟩

/-! #### 6B. Probability Measure Algebra -/

/-- Function symbols for probability measure algebras: `bot`, `top`, `compl`, `inf`, `sup`. -/
inductive ProbMeasureAlgebraFun : ℕ → Type where
  | bot : ProbMeasureAlgebraFun 0 | top : ProbMeasureAlgebraFun 0 | compl : ProbMeasureAlgebraFun 1
  | inf : ProbMeasureAlgebraFun 2 | sup : ProbMeasureAlgebraFun 2
/-- Predicate symbol for probability measure algebras: the probability measure predicate `μ`. -/
inductive ProbMeasureAlgebraPred : ℕ → Type where | meas : ProbMeasureAlgebraPred 1
/-- The continuous signature of probability measure algebras. -/
@[expose] noncomputable def probMeasureAlgebraSignature : ContinuousSignature.{0, 0} where
  Functions := ProbMeasureAlgebraFun
  Predicates := ProbMeasureAlgebraPred
  funModulus
    | .bot | .top => ContModulus.constOne | .compl => ContModulus.id
    | .inf | .sup => ContModulus.half
  predModulus | .meas => ContModulus.id
/-- Probability measure algebra of `(Ω, μ)`, realized as `{0, 1}`-valued `Lp ℝ 1 μ` classes. -/
@[ext]
structure ProbMeasureEvent {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- The underlying `L¹` equivalence class. -/
  val : Lp ℝ 1 μ
  /-- Almost-everywhere `{0, 1}`-valuedness with respect to `μ`. -/
  ae_zero_or_one : ∀ᵐ x ∂μ, val x = 0 ∨ val x = 1

section ProbMeasureAlgebra
variable {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω}
namespace ProbMeasureEvent
theorem ext_ae {a b : ProbMeasureEvent μ} (h : a.val =ᵐ[μ] b.val) : a = b :=
  ProbMeasureEvent.ext (Lp.ext h)
instance instNonempty : Nonempty (ProbMeasureEvent μ) :=
  ⟨⟨0, Filter.Eventually.mono (Lp.coeFn_zero ℝ 1 μ) fun _ hx => Or.inl hx⟩⟩
noncomputable instance instMetricSpace : MetricSpace (ProbMeasureEvent μ) where
  dist a b := dist a.val b.val; dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val; dist_triangle a b c := dist_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := ProbMeasureEvent.ext (eq_of_dist_eq_zero h)
theorem dist_def (a b : ProbMeasureEvent μ) : dist a b = dist a.val b.val := rfl
theorem dist_eq_norm (a b : ProbMeasureEvent μ) : dist a b = ‖a.val - b.val‖ :=
  _root_.dist_eq_norm a.val b.val
/-- The subalgebra `{f : Lp ℝ 1 μ | ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1}` is closed in `Lp ℝ 1 μ`. -/
theorem isClosed_ae_zero_or_one : IsClosed {f : Lp ℝ 1 μ | ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1} := by
  rw [← isSeqClosed_iff_isClosed]; intro u f hu hlim
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hclosed : IsClosed ({0, 1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed
  filter_upwards [hae, ae_all_iff.mpr fun i => hu (ns i)] with x h1 h2
  exact hclosed.mem_of_tendsto h1 (Filter.Eventually.of_forall fun i => h2 i)
instance instCompleteSpace : CompleteSpace (ProbMeasureEvent μ) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      (show CauchySeq fun n => (u n).val by rw [Metric.cauchySeq_iff] at hu ⊢; exact hu)
    exact ⟨⟨L, isClosed_ae_zero_or_one.mem_of_tendsto hL
      (Filter.Eventually.of_forall fun n => (u n).ae_zero_or_one)⟩,
      by rw [Metric.tendsto_atTop] at hL ⊢; exact hL⟩
instance instIsBoundedMetricOne [IsProbabilityMeasure μ] :
    IsBoundedMetricOne (ProbMeasureEvent μ) where
  dist_le_one a b := by
    rw [dist_eq_norm]; refine (Lp.norm_le_of_ae_bound zero_le_one ?_).trans
      (by simp [measureUnivNNReal])
    filter_upwards [Lp.coeFn_sub a.val b.val, a.ae_zero_or_one, b.ae_zero_or_one] with x hs ha hb
    rw [hs, Pi.sub_apply, Real.norm_eq_abs]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
private theorem lipAbs : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y =>
  by simpa [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
private noncomputable def absLp (f : Lp ℝ 1 μ) : Lp ℝ 1 μ := lipAbs.compLp abs_zero f
private noncomputable def latVal (s : ℝ) (f g : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  (2⁻¹ : ℝ) • (f + g + s • absLp (f - g))
private theorem latVal_coeFn (s : ℝ) (f g : Lp ℝ 1 μ) :
    ⇑(latVal s f g) =ᵐ[μ] fun x => 2⁻¹ * (f x + g x + s * |f x - g x|) := by
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℝ) (f + g + s • absLp (f - g)),
    Lp.coeFn_add (f + g) (s • absLp (f - g)), Lp.coeFn_add f g, Lp.coeFn_smul s (absLp (f - g)),
    lipAbs.coeFn_compLp abs_zero (f - g), Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5 h6
  change ((2⁻¹ : ℝ) • (f + g + s • absLp (f - g))) x = _; unfold absLp at h1 h2 h4 ⊢
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply,
    smul_eq_mul, h5, Function.comp_apply, h6, Pi.sub_apply]
private theorem latVal_ae {s : ℝ} (hs : s = -1 ∨ s = 1) (a b : ProbMeasureEvent μ) :
    ∀ᵐ x ∂μ, latVal s a.val b.val x = 0 ∨ latVal s a.val b.val x = 1 := by
  filter_upwards [latVal_coeFn s a.val b.val, a.ae_zero_or_one, b.ae_zero_or_one] with x h ha hb
  rw [h]; rcases hs with rfl | rfl <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb] <;> norm_num
private theorem dist_lat_respects {s : ℝ} (hs : |s| = 1) {ε : ℝ} {a₀ a₁ b₀ b₁ : Lp ℝ 1 μ}
    (h0 : ‖a₀ - b₀‖ < ε / 2) (h1 : ‖a₁ - b₁‖ < ε / 2) :
    ‖latVal s a₀ a₁ - latVal s b₀ b₁‖ ≤ ε := by
  rw [latVal, latVal, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    show (a₀ + a₁ + s • absLp (a₀ - a₁)) - (b₀ + b₁ + s • absLp (b₀ - b₁)) =
      (a₀ - b₀) + (a₁ - b₁) + s • (absLp (a₀ - a₁) - absLp (b₀ - b₁)) by rw [smul_sub]; abel]
  have h := lipAbs.norm_compLp_sub_le abs_zero (a₀ - a₁) (b₀ - b₁)
  rw [NNReal.coe_one, one_mul, show (a₀ - a₁) - (b₀ - b₁) = (a₀ - b₀) - (a₁ - b₁) by abel] at h
  have habs : ‖s • (absLp (a₀ - a₁) - absLp (b₀ - b₁))‖ ≤ ‖a₀ - b₀‖ + ‖a₁ - b₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact le_trans (by simpa [absLp] using h) (norm_sub_le _ _)
  linarith [norm_add_le ((a₀ - b₀) + (a₁ - b₁)) (s • (absLp (a₀ - a₁) - absLp (b₀ - b₁))),
    norm_add_le (a₀ - b₀) (a₁ - b₁)]
/-- Canonical embedding of a measurable set `A` into `ProbMeasureEvent μ` via `indicatorConstLp`. -/
noncomputable def ofMeasurableSet (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) : ProbMeasureEvent μ where
  val := indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℝ)
  ae_zero_or_one := (indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := measure_ne_top μ A)
    (c := (1 : ℝ))).mono fun x hx => by rw [hx]; by_cases h : x ∈ A <;> simp [h]
private theorem ofMeasurableSet_coeFn [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    (ofMeasurableSet μ A hA).val =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ))
/-- The empty event `0` in `ProbMeasureEvent μ`. -/
def bot (μ : Measure Ω) : ProbMeasureEvent μ :=
  ⟨0, (Lp.coeFn_zero ℝ 1 μ).mono fun _ hx => Or.inl hx⟩
/-- The full-space event `1` in `ProbMeasureEvent μ` for a finite measure `μ`. -/
noncomputable def top (μ : Measure Ω) [IsFiniteMeasure μ] : ProbMeasureEvent μ :=
  ofMeasurableSet μ Set.univ MeasurableSet.univ
/-- The complement event `1 - a` in `ProbMeasureEvent μ` for a finite measure `μ`. -/
noncomputable def compl [IsFiniteMeasure μ] (a : ProbMeasureEvent μ) : ProbMeasureEvent μ where
  val := (top μ).val - a.val
  ae_zero_or_one := by
    filter_upwards [ofMeasurableSet_coeFn (μ := μ) .univ, Lp.coeFn_sub (top μ).val a.val,
      a.ae_zero_or_one] with x ht hs ha
    unfold top at hs ⊢; rw [hs, Pi.sub_apply, ht, Set.indicator_univ]
    rcases ha with ha | ha <;> simp [ha]
/-- The meet (intersection) event `min a b` in `ProbMeasureEvent μ`. -/
noncomputable def inf (a b : ProbMeasureEvent μ) : ProbMeasureEvent μ :=
  ⟨latVal (-1) a.val b.val, latVal_ae (Or.inl rfl) a b⟩
/-- The join (union) event `max a b` in `ProbMeasureEvent μ`. -/
noncomputable def sup (a b : ProbMeasureEvent μ) : ProbMeasureEvent μ :=
  ⟨latVal 1 a.val b.val, latVal_ae (Or.inr rfl) a b⟩
theorem norm_eq_integral (a : ProbMeasureEvent μ) : ‖a.val‖ = ∫ x, a.val x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] ⇑a.val := a.ae_zero_or_one.mono fun _ hx => by
    rcases hx with hx | hx <;> simp [hx]
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable a.val),
    lintegral_congr_ae (hnn.mono fun _ hx => Real.eNorm_eq_ofReal hx),
    integral_eq_lintegral_of_nonneg_ae hnn (Lp.aestronglyMeasurable a.val)]
theorem dist_ofMeasurableSet [IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : dist (ofMeasurableSet μ A hA) (ofMeasurableSet μ B hB) =
      μ.real (A ∆ B) := by
  rw [dist_def]; dsimp only [ofMeasurableSet]
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]; simp
theorem ofMeasurableSet_empty [IsFiniteMeasure μ] :
    ofMeasurableSet μ ∅ MeasurableSet.empty = bot μ := ProbMeasureEvent.ext indicatorConstLp_empty
theorem ofMeasurableSet_univ [IsFiniteMeasure μ] :
    ofMeasurableSet μ Set.univ MeasurableSet.univ = top μ := ProbMeasureEvent.ext rfl
theorem ofMeasurableSet_compl [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    compl (ofMeasurableSet μ A hA) = ofMeasurableSet μ Aᶜ hA.compl := ext_ae <| by
  filter_upwards [ofMeasurableSet_coeFn (μ := μ) .univ,
    Lp.coeFn_sub (top μ).val (ofMeasurableSet μ A hA).val, ofMeasurableSet_coeFn (μ := μ) hA,
    ofMeasurableSet_coeFn (μ := μ) hA.compl] with x ht hs h1 h2
  change ((top μ).val - (ofMeasurableSet μ A hA).val) x = _; unfold top at hs ⊢
  rw [hs, Pi.sub_apply, ht, Set.indicator_univ, h1, h2]; by_cases h : x ∈ A <;> simp [h]
private theorem ofMeasurableSet_lat {s : ℝ} (hs : s = -1 ∨ s = 1) [IsFiniteMeasure μ]
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ x, 2⁻¹ * (A.indicator (fun _ => (1 : ℝ)) x + B.indicator (fun _ => 1) x +
      s * |A.indicator (fun _ => 1) x - B.indicator (fun _ => 1) x|) = C.indicator (fun _ => 1) x) :
    (⟨latVal s (ofMeasurableSet μ A hA).val (ofMeasurableSet μ B hB).val,
      latVal_ae hs _ _⟩ : ProbMeasureEvent μ) = ofMeasurableSet μ C hC := ext_ae <| by
  filter_upwards [latVal_coeFn s _ _, ofMeasurableSet_coeFn (μ := μ) hA,
    ofMeasurableSet_coeFn (μ := μ) hB, ofMeasurableSet_coeFn (μ := μ) hC] with x hl ha hb hc
  exact hl.trans (by rw [ha, hb, hc, h x])
theorem ofMeasurableSet_inter [IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : inf (ofMeasurableSet μ A hA) (ofMeasurableSet μ B hB) =
      ofMeasurableSet μ (A ∩ B) (hA.inter hB) :=
  ofMeasurableSet_lat (Or.inl rfl) hA hB (hA.inter hB) fun x => by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]; norm_num
theorem ofMeasurableSet_union [IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : sup (ofMeasurableSet μ A hA) (ofMeasurableSet μ B hB) =
      ofMeasurableSet μ (A ∪ B) (hA.union hB) :=
  ofMeasurableSet_lat (Or.inr rfl) hA hB (hA.union hB) fun x => by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb] <;> norm_num
end ProbMeasureEvent

variable [IsProbabilityMeasure μ]

/-- Canonical `BoundedMetricStructure` instance on `ProbMeasureEvent μ`. -/
noncomputable instance probMeasureAlgebraStructure :
    BoundedMetricStructure probMeasureAlgebraSignature (ProbMeasureEvent μ) where
  funMap
    | .bot, _ => ProbMeasureEvent.bot μ | .top, _ => ProbMeasureEvent.top μ
    | .compl, x => ProbMeasureEvent.compl (x 0)
    | .inf, x => ProbMeasureEvent.inf (x 0) (x 1) | .sup, x => ProbMeasureEvent.sup (x 0) (x 1)
  funMap_respects
    | .bot | .top => fun _ hε _ _ _ => by simp [le_of_lt hε]
    | .compl => fun _ _ x y hxy => by
        have h0 := hxy 0; simp only [probMeasureAlgebraSignature, ContModulus.id_toFun] at h0
        dsimp only [ProbMeasureEvent.compl]; rw [ProbMeasureEvent.dist_eq_norm,
          sub_sub_sub_cancel_left, ← ProbMeasureEvent.dist_eq_norm, dist_comm]; exact le_of_lt h0
    | .inf => fun _ _ x y hxy => by
        simp only [probMeasureAlgebraSignature, ContModulus.half_toFun,
          ProbMeasureEvent.dist_eq_norm] at hxy; rw [ProbMeasureEvent.dist_eq_norm]
        exact ProbMeasureEvent.dist_lat_respects (by norm_num) (hxy 0) (hxy 1)
    | .sup => fun _ _ x y hxy => by
        simp only [probMeasureAlgebraSignature, ContModulus.half_toFun,
          ProbMeasureEvent.dist_eq_norm] at hxy; rw [ProbMeasureEvent.dist_eq_norm]
        exact ProbMeasureEvent.dist_lat_respects (by norm_num) (hxy 0) (hxy 1)
  predMap | .meas, x => ‖(x 0).val‖
  predMap_mem_Icc | .meas, x => ⟨norm_nonneg _, by
    have h := IsBoundedMetricOne.dist_le_one (x 0) (ProbMeasureEvent.bot μ)
    rw [ProbMeasureEvent.dist_eq_norm] at h; dsimp [ProbMeasureEvent.bot] at h; simpa using h⟩
  predMap_respects
    | .meas => fun _ _ x y hxy => by
        dsimp only; rw [Real.dist_eq]; exact le_trans (abs_norm_sub_norm_le (x 0).val (y 0).val)
          (by rw [← ProbMeasureEvent.dist_eq_norm]; exact le_of_lt (hxy 0))

open BoundedMetricStructure
@[simp] theorem probMeasureAlgebra_funMap_bot (v : Fin 0 → ProbMeasureEvent μ) :
    funMap (L := probMeasureAlgebraSignature) .bot v = ProbMeasureEvent.bot μ := by rfl
@[simp] theorem probMeasureAlgebra_funMap_top (v : Fin 0 → ProbMeasureEvent μ) :
    funMap (L := probMeasureAlgebraSignature) .top v = ProbMeasureEvent.top μ := by rfl
@[simp] theorem probMeasureAlgebra_funMap_compl (v : Fin 1 → ProbMeasureEvent μ) :
    funMap (L := probMeasureAlgebraSignature) .compl v = ProbMeasureEvent.compl (v 0) := by rfl
@[simp] theorem probMeasureAlgebra_funMap_inf (v : Fin 2 → ProbMeasureEvent μ) :
    funMap (L := probMeasureAlgebraSignature) .inf v = ProbMeasureEvent.inf (v 0) (v 1) := by rfl
@[simp] theorem probMeasureAlgebra_funMap_sup (v : Fin 2 → ProbMeasureEvent μ) :
    funMap (L := probMeasureAlgebraSignature) .sup v = ProbMeasureEvent.sup (v 0) (v 1) := by rfl
@[simp] theorem probMeasureAlgebra_predMap_meas (v : Fin 1 → ProbMeasureEvent μ) :
    predMap (L := probMeasureAlgebraSignature) .meas v = ‖(v 0).val‖ := by rfl
theorem ProbMeasureEvent.meas_ofMeasurableSet {A : Set Ω} (hA : MeasurableSet A) :
    predMap (L := probMeasureAlgebraSignature) .meas
      ![ProbMeasureEvent.ofMeasurableSet μ A hA] = μ.real A := by
  simp only [probMeasureAlgebra_predMap_meas, Matrix.cons_val_zero]
  dsimp only [ProbMeasureEvent.ofMeasurableSet]
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]; simp
end ProbMeasureAlgebra

/-- The uniform `(1/2, 1/2)` probability measure on `Bool`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
instance boolUniformMeasure_isProbabilityMeasure : IsProbabilityMeasure boolUniformMeasure where
  measure_univ := by
    simp only [boolUniformMeasure, add_apply, smul_apply, smul_eq_mul, one_div, Measure.dirac_apply'
      _ .univ, Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.inv_two_add_inv_two]
open BoundedMetricStructure in
/-- Non-degenerate witness for `probMeasureAlgebraStructure` on `Bool` with uniform probability
measure, exhibiting complementary events of measure `1/2` at Fréchet–Nikodym distance `1`. -/
theorem probMeasureAlgebra_nondegenerate_witness :
    ∃ a b : ProbMeasureEvent boolUniformMeasure, dist a b = 1 ∧
      predMap (L := probMeasureAlgebraSignature) .meas ![a] = 1 / 2 ∧
      funMap (L := probMeasureAlgebraSignature) .compl ![a] = b ∧
      funMap (L := probMeasureAlgebraSignature) .sup ![a, b] =
        funMap (L := probMeasureAlgebraSignature) .top Fin.elim0 ∧
      funMap (L := probMeasureAlgebraSignature) .inf ![a, b] =
        funMap (L := probMeasureAlgebraSignature) .bot Fin.elim0 := by
  let a := ProbMeasureEvent.ofMeasurableSet boolUniformMeasure {true} MeasurableSet.of_discrete
  let b := ProbMeasureEvent.ofMeasurableSet boolUniformMeasure {false} MeasurableSet.of_discrete
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ProbMeasureEvent.dist_ofMeasurableSet, show ({true} : Set Bool) ∆ {false} = Set.univ by
      ext x; cases x <;> simp [symmDiff], measureReal_def, measure_univ]; norm_num
  · rw [ProbMeasureEvent.meas_ofMeasurableSet]; simp [boolUniformMeasure, measureReal_def]
  · simp only [probMeasureAlgebra_funMap_compl, Matrix.cons_val_zero, a, b,
      ProbMeasureEvent.ofMeasurableSet_compl]; congr 1; ext x; cases x <;> simp
  · simp only [probMeasureAlgebra_funMap_sup, probMeasureAlgebra_funMap_top,
      Matrix.cons_val_zero, Matrix.cons_val_one, a, b, ProbMeasureEvent.ofMeasurableSet_union,
      ← ProbMeasureEvent.ofMeasurableSet_univ]; congr 1; ext x; cases x <;> simp
  · simp only [probMeasureAlgebra_funMap_inf, probMeasureAlgebra_funMap_bot,
      Matrix.cons_val_zero, Matrix.cons_val_one, a, b, ProbMeasureEvent.ofMeasurableSet_inter,
      ← ProbMeasureEvent.ofMeasurableSet_empty]; congr 1; ext x; cases x <;> simp

end ModelTheory.AECContinuousRobinson
end
