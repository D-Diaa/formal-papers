module

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Witness Trees and Finite Resampling Tables for the Moser–Tardos Framework

This module formalizes the universe-polymorphic finite resampling-table and witness-tree
combinatorics underlying the constructive Lovász Local Lemma (Moser–Tardos, 2010) and the
associated LLL-distribution analysis (Haeupler–Saha–Srinivasan, 2011), under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.MoserTardos.prodPMF_toProbDist_apply`,
  `ProbabilityTheory.MoserTardos.eventProb`: real-valued event probability under `prodPMF`.
- `ProbabilityTheory.MoserTardos.ResamplingTable`, `ProbabilityTheory.MoserTardos.tablePMF`:
  finite resampling tables $V \to \mathrm{Fin}(T+1) \to \alpha_v$ and their product PMF.
- `ProbabilityTheory.MoserTardos.inclNbr`, `ProbabilityTheory.MoserTardos.probeNbr`: inclusive
  variable-overlap neighborhoods for bad events and probe events.
- `ProbabilityTheory.MoserTardos.WTreeNode`, `ProbabilityTheory.MoserTardos.WTree`,
  `ProbabilityTheory.MoserTardos.WTree.IsProper`, `ProbabilityTheory.MoserTardos.WTree.weight`,
  `ProbabilityTheory.MoserTardos.WTree.layer`, `ProbabilityTheory.MoserTardos.witnessWeightRec`:
  bounded-depth witness trees, properness, weights, layer projections, and recursive weight sums.
- `ProbabilityTheory.MoserTardos.sum_wtree_weight_eq_witnessWeightRec`,
  `ProbabilityTheory.MoserTardos.witnessWeightRec_le_mu`: exact summation of proper witness-tree
  weights and inductive upper bound under the asymmetric LLL condition.
- `ProbabilityTheory.MoserTardos.WitnessLayers`,
  `ProbabilityTheory.MoserTardos.IsProperWitnessLayers`,
  `ProbabilityTheory.MoserTardos.IsProperProbeLayers`, `ProbabilityTheory.MoserTardos.varDepth`,
  `ProbabilityTheory.MoserTardos.varDepthProbe`, `ProbabilityTheory.MoserTardos.layersConsistent`,
  `ProbabilityTheory.MoserTardos.probeConsistent`: layered witness structures, per-variable depth
  counters, and resampling-table consistency predicates.
- `ProbabilityTheory.MoserTardos.sum_tablePMF_layersConsistent`,
  `ProbabilityTheory.MoserTardos.sum_tablePMF_probeConsistent`: witness-tree probability
  factorization lemmas for bad-event layers and probe-event extensions.
- `ProbabilityTheory.MoserTardos.sum_properWitnessLayers_weight_le`,
  `ProbabilityTheory.MoserTardos.sum_properProbeLayers_weight_le`: injective weight-preserving
  embedding of layered witness structures into proper witness trees and forests.
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory.MoserTardos

universe u v w

/-! ### Section 1: Product PMFs, Event Probabilities, and Resampling Tables -/

section ResamplingTables

variable {V : Type u} {α : V → Type v}

/-- Pointwise factorization of `(prodPMF ν).toProbDist` into coordinate probabilities. -/
theorem prodPMF_toProbDist_apply [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (x : ∀ v : V, α v) :
    (prodPMF ν).toProbDist x = ∏ v : V, (ν v).toProbDist (x v) := by
  rw [toProbDist_prodPMF, prodTypeDist_apply]

/-- A finite resampling table of horizon `T`, providing `T + 1` draws per variable `v : V`. -/
abbrev ResamplingTable (V : Type u) (α : V → Type v) (T : ℕ) : Type (max u v) :=
  ∀ v : V, Fin (T + 1) → α v

/-- Independent product probability mass function on `ResamplingTable V α T`. -/
noncomputable def tablePMF [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) : PMF (ResamplingTable V α T) :=
  prodPMF fun v ↦ prodPMF fun _ : Fin (T + 1) ↦ ν v

/-- Unfolding formula for `tablePMF`. -/
theorem tablePMF_def [Fintype V] [∀ v, Fintype (α v)] (ν : ∀ v : V, PMF (α v)) (T : ℕ) :
    tablePMF ν T = prodPMF fun v ↦ prodPMF fun _ : Fin (T + 1) ↦ ν v := by rfl

/-- Pointwise evaluation of `tablePMF`. -/
@[simp, grind =]
theorem tablePMF_apply [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) (R : ResamplingTable V α T) :
    tablePMF ν T R = ∏ v : V, ∏ k : Fin (T + 1), ν v (R v k) := by
  simp only [tablePMF_def, prodPMF_apply]

/-- Pointwise real-valued probability of a resampling table under `tablePMF`. -/
theorem tablePMF_toProbDist_apply [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) (R : ResamplingTable V α T) :
    (tablePMF ν T).toProbDist R = ∏ v : V, ∏ k : Fin (T + 1), (ν v).toProbDist (R v k) := by
  simp only [tablePMF_def, prodPMF_toProbDist_apply]

section EventProb

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]

/-- Real-valued probability of a decidable event `E` under `prodPMF ν`. -/
noncomputable def eventProb (ν : ∀ v : V, PMF (α v)) (E : (∀ v : V, α v) → Prop)
    [DecidablePred E] : ℝ :=
  ∑ x ∈ Finset.univ.filter E, (prodPMF ν).toProbDist x

/-- Unfolding formula for `eventProb`. -/
theorem eventProb_def (ν : ∀ v : V, PMF (α v)) (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    eventProb ν E = ∑ x ∈ Finset.univ.filter E, (prodPMF ν).toProbDist x := by rfl

/-- An event probability is nonnegative. -/
theorem eventProb_nonneg (ν : ∀ v : V, PMF (α v)) (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    0 ≤ eventProb ν E := by
  rw [eventProb_def]; exact Finset.sum_nonneg fun x _ ↦ (prodPMF ν).toProbDist_nonneg x

/-- An event probability is at most `1`. -/
theorem eventProb_le_one (ν : ∀ v : V, PMF (α v)) (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    eventProb ν E ≤ 1 := by
  rw [eventProb_def]
  calc ∑ x ∈ Finset.univ.filter E, (prodPMF ν).toProbDist x
      ≤ ∑ x : ∀ v : V, α v, (prodPMF ν).toProbDist x :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦ (prodPMF ν).toProbDist_nonneg x
    _ = 1 := (prodPMF ν).isProbDist_toProbDist.sum_eq_one

/-- Expressing `eventProb` as the real part of the `ENNReal` sum of `prodPMF ν`. -/
theorem eventProb_eq_toReal_sum (ν : ∀ v : V, PMF (α v))
    (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    eventProb ν E = (∑ x ∈ Finset.univ.filter E, prodPMF ν x).toReal := by
  rw [eventProb_def, ENNReal.toReal_sum (fun x _ ↦ (prodPMF ν).apply_ne_top x)]
  exact Finset.sum_congr rfl fun x _ ↦ (prodPMF ν).toProbDist_apply x

/-- Indicator-sum representation of `eventProb`. -/
theorem eventProb_eq_sum_ite (ν : ∀ v : V, PMF (α v))
    (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    eventProb ν E = ∑ x : ∀ v : V, α v, if E x then (prodPMF ν).toProbDist x else 0 := by
  rw [eventProb_def, Finset.sum_filter]

/-- Extensionality of `eventProb` for equivalent predicates. -/
theorem eventProb_congr (ν : ∀ v : V, PMF (α v)) {E₁ E₂ : (∀ v : V, α v) → Prop}
    [DecidablePred E₁] [DecidablePred E₂] (h : ∀ x, E₁ x ↔ E₂ x) :
    eventProb ν E₁ = eventProb ν E₂ := by
  simp only [eventProb_eq_sum_ite, h]

end EventProb

end ResamplingTables

/-! ### Section 2: Variable-Overlap Neighborhoods and Proper Witness Trees -/

section WitnessTrees

variable {V : Type u} {I : Type w}

/-- Inclusive variable-overlap neighborhood of `i : I`. -/
def inclNbr [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) (i : I) : Finset I :=
  Finset.univ.filter fun j ↦ j = i ∨ ¬ Disjoint (scope i) (scope j)

/-- Unfolding formula for `inclNbr`. -/
theorem inclNbr_def [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) (i : I) :
    inclNbr scope i = Finset.univ.filter (fun j ↦ j = i ∨ ¬ Disjoint (scope i) (scope j)) := by rfl

/-- Membership characterization for `inclNbr`. -/
@[simp, grind =]
theorem mem_inclNbr_iff [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) (i j : I) :
    j ∈ inclNbr scope i ↔ j = i ∨ ¬ Disjoint (scope i) (scope j) := by simp [inclNbr_def]

/-- Every index belongs to its own inclusive neighborhood. -/
theorem mem_inclNbr_self [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) (i : I) : i ∈ inclNbr scope i := by simp

/-- Symmetry of the inclusive variable-overlap neighborhood relation. -/
theorem inclNbr_symm [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {i j : I} : j ∈ inclNbr scope i ↔ i ∈ inclNbr scope j := by
  simp only [mem_inclNbr_iff, eq_comm, disjoint_comm]

/-- Indices whose variable scope overlaps a given probe scope `scopeE`. -/
def probeNbr [Fintype I] [DecidableEq V] (scopeE : Finset V) (scope : I → Finset V) : Finset I :=
  Finset.univ.filter fun j ↦ ¬ Disjoint scopeE (scope j)

/-- Unfolding formula for `probeNbr`. -/
theorem probeNbr_def [Fintype I] [DecidableEq V] (scopeE : Finset V) (scope : I → Finset V) :
    probeNbr scopeE scope = Finset.univ.filter (fun j ↦ ¬ Disjoint scopeE (scope j)) := by rfl

/-- Membership characterization for `probeNbr`. -/
@[simp, grind =]
theorem mem_probeNbr_iff [Fintype I] [DecidableEq V]
    (scopeE : Finset V) (scope : I → Finset V) (j : I) :
    j ∈ probeNbr scopeE scope ↔ ¬ Disjoint scopeE (scope j) := by simp [probeNbr_def]

/-- One node of a bounded-depth witness tree: a root label in `I` and an optional child map. -/
@[ext]
structure WTreeNode (I : Type w) (Child : Type w) : Type w where
  /-- Label of the root node. -/
  root : I
  /-- Optional child subtree indexed by label. -/
  children : I → Option Child

/-- A witness tree of exact height `d` labeled by `I`, where each node has at most one child
labeled by each `j : I`. Note that `WTree I 0` is empty. -/
@[expose] def WTree (I : Type w) : ℕ → Type w
  | 0 => PEmpty
  | d + 1 => WTreeNode I (WTree I d)

/-- Construct a witness tree of height `d + 1` from a root label and child map. -/
def WTree.mk {d : ℕ} (root : I) (children : I → Option (WTree I d)) : WTree I (d + 1) :=
  ⟨root, children⟩

/-- Root label of a nonempty witness tree. -/
def WTree.root {d : ℕ} (τ : WTree I (d + 1)) : I := WTreeNode.root τ

/-- Child map of a nonempty witness tree. -/
def WTree.children {d : ℕ} (τ : WTree I (d + 1)) : I → Option (WTree I d) := WTreeNode.children τ

/-- Root label of `WTree.mk`. -/
@[simp, grind =]
theorem WTree.root_mk {d : ℕ} (r : I) (c : I → Option (WTree I d)) :
    (WTree.mk r c).root = r := by rfl

/-- Child map of `WTree.mk`. -/
@[simp, grind =]
theorem WTree.children_mk {d : ℕ} (r : I) (c : I → Option (WTree I d)) :
    (WTree.mk r c).children = c := by rfl

/-- Extensionality for witness trees of height `d + 1`. -/
@[ext]
theorem WTree.ext {d : ℕ} {τ₁ τ₂ : WTree I (d + 1)}
    (hroot : τ₁.root = τ₂.root) (hch : τ₁.children = τ₂.children) : τ₁ = τ₂ :=
  WTreeNode.ext hroot hch

/-- There are no witness trees of height `0`. -/
instance instIsEmptyWTreeZero : IsEmpty (WTree I 0) := inferInstanceAs (IsEmpty PEmpty)

/-- Equivalence decomposing `WTree I (d + 1)` into its root and child map. -/
def WTree.equivProd (d : ℕ) : WTree I (d + 1) ≃ I × (I → Option (WTree I d)) where
  toFun τ := (τ.root, τ.children)
  invFun p := WTree.mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `WTree.equivProd`. -/
@[simp]
theorem WTree.equivProd_apply {d : ℕ} (τ : WTree I (d + 1)) :
    WTree.equivProd d τ = (τ.root, τ.children) := by rfl

/-- Evaluation of `(WTree.equivProd d).symm`. -/
@[simp]
theorem WTree.equivProd_symm_apply {d : ℕ} (p : I × (I → Option (WTree I d))) :
    (WTree.equivProd d).symm p = WTree.mk p.1 p.2 := by rfl

/-- Decidable equality on `WTree I d`. -/
instance instDecidableEqWTree [Fintype I] [DecidableEq I] : ∀ {d : ℕ}, DecidableEq (WTree I d)
  | 0 => inferInstanceAs (DecidableEq PEmpty)
  | d + 1 =>
      let _ : DecidableEq (WTree I d) := instDecidableEqWTree (d := d)
      (WTree.equivProd d).decidableEq

/-- `Fintype` instance on `WTree I d`. -/
instance instFintypeWTree [Fintype I] [DecidableEq I] : ∀ {d : ℕ}, Fintype (WTree I d)
  | 0 => inferInstanceAs (Fintype PEmpty)
  | d + 1 =>
      let _ : Fintype (WTree I d) := instFintypeWTree (d := d)
      Fintype.ofEquiv (I × (I → Option (WTree I d))) (WTree.equivProd d).symm

/-- Properness of a witness tree with respect to `scope`. -/
def WTree.IsProper [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) : ∀ {d : ℕ}, WTree I d → Prop
  | 0, τ => PEmpty.elim τ
  | 1, _ => True
  | _ + 2, τ =>
      ∀ j sub, τ.children j = some sub →
        sub.root = j ∧ j ∈ inclNbr scope τ.root ∧ sub.IsProper scope

/-- Every witness tree of height `1` is proper. -/
@[simp]
theorem WTree.isProper_one [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) (τ : WTree I 1) : τ.IsProper scope := by trivial

/-- Characterization of properness for a witness tree of height `d + 2`. -/
theorem WTree.isProper_succ_iff [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {d : ℕ} (τ : WTree I (d + 2)) :
    τ.IsProper scope ↔
      ∀ j sub, τ.children j = some sub →
        sub.root = j ∧ j ∈ inclNbr scope τ.root ∧ sub.IsProper scope := by rfl

/-- Decidability of `WTree.IsProper`. -/
instance instDecidablePredIsProper [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) : ∀ {d : ℕ}, DecidablePred (WTree.IsProper (I := I) (d := d) scope)
  | 0 => fun τ ↦ PEmpty.elim τ
  | 1 => fun τ ↦ isTrue (WTree.isProper_one scope τ)
  | d + 2 => fun τ ↦ by
      let _ : DecidablePred (WTree.IsProper (I := I) (d := d + 1) scope) :=
        instDecidablePredIsProper scope (d := d + 1)
      rw [WTree.isProper_succ_iff]
      exact inferInstance

/-- Multiplicative weight of a witness tree under event weights `p : I → ℝ`. -/
def WTree.weight [Fintype I] (p : I → ℝ) : ∀ {d : ℕ}, WTree I d → ℝ
  | 0, τ => PEmpty.elim τ
  | _ + 1, τ =>
      p τ.root * ∏ j : I, match τ.children j with | none => 1 | some sub => sub.weight p

/-- Weight formula on `WTree I (d + 1)`. -/
theorem WTree.weight_succ [Fintype I] (p : I → ℝ) {d : ℕ} (τ : WTree I (d + 1)) :
    τ.weight p =
      p τ.root * ∏ j : I, match τ.children j with | none => 1 | some sub => sub.weight p := by rfl

/-- Weight formula on `WTree.mk`. -/
@[simp]
theorem WTree.weight_mk [Fintype I] (p : I → ℝ) {d : ℕ}
    (root : I) (children : I → Option (WTree I d)) :
    (WTree.mk root children).weight p =
      p root * ∏ j : I, match children j with | none => 1 | some sub => sub.weight p := by rfl

/-- Weight of a height-`1` witness tree equals the weight of its root. -/
theorem WTree.weight_one [Fintype I] (p : I → ℝ) (τ : WTree I 1) : τ.weight p = p τ.root := by
  rw [WTree.weight_succ]
  trans p τ.root * 1
  · refine congrArg (p τ.root * ·) (Finset.prod_eq_one fun j _ ↦ ?_)
    cases τ.children j with | none => rfl | some sub => exact PEmpty.elim sub
  · exact mul_one _

/-- Nonnegativity of `WTree.weight` when all node weights are nonnegative. -/
theorem WTree.weight_nonneg [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ {d : ℕ} (τ : WTree I d), 0 ≤ τ.weight p
  | 0, τ => PEmpty.elim τ
  | _ + 1, τ => by
      rw [WTree.weight_succ]
      refine mul_nonneg (hp τ.root) (Finset.prod_nonneg fun j _ ↦ ?_)
      cases τ.children j with
      | none => exact zero_le_one
      | some sub => exact WTree.weight_nonneg hp sub

/-- Set of node labels appearing at depth `r` of a witness tree `τ`. -/
def WTree.layer [Fintype I] [DecidableEq I] : ∀ {d : ℕ}, WTree I d → Fin d → Finset I
  | 0, τ, _ => PEmpty.elim τ
  | _ + 1, τ, r =>
      Fin.cases {τ.root} (fun r' ↦
        Finset.univ.biUnion fun j ↦
          match τ.children j with | none => ∅ | some sub => sub.layer r') r

/-- Depth-`0` layer of a witness tree is `{τ.root}`. -/
@[simp]
theorem WTree.layer_zero [Fintype I] [DecidableEq I] {d : ℕ} (τ : WTree I (d + 1)) :
    τ.layer 0 = {τ.root} := by rfl

/-- Depth-`r.succ` layer of a witness tree is the union of depth-`r` layers of its children. -/
@[simp]
theorem WTree.layer_succ [Fintype I] [DecidableEq I] {d : ℕ}
    (τ : WTree I (d + 1)) (r : Fin d) :
    τ.layer r.succ = Finset.univ.biUnion fun j ↦
      match τ.children j with | none => ∅ | some sub => sub.layer r := by rfl

section WeightRec

variable [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Recursive witness-tree total weight of depth `d` rooted at `i`. -/
def witnessWeightRec (scope : I → Finset V) (p : I → ℝ) : ℕ → I → ℝ
  | 0, _ => 0
  | d + 1, i => p i * ∏ j ∈ inclNbr scope i, (1 + witnessWeightRec scope p d j)

/-- Base case `d = 0` of `witnessWeightRec`. -/
@[simp, grind =]
theorem witnessWeightRec_zero (scope : I → Finset V) (p : I → ℝ) (i : I) :
    witnessWeightRec scope p 0 i = 0 := by rfl

/-- Recursive step of `witnessWeightRec`. -/
@[simp, grind =]
theorem witnessWeightRec_succ (scope : I → Finset V) (p : I → ℝ) (d : ℕ) (i : I) :
    witnessWeightRec scope p (d + 1) i =
      p i * ∏ j ∈ inclNbr scope i, (1 + witnessWeightRec scope p d j) := by rfl

/-- Nonnegativity of `witnessWeightRec` for nonnegative weights `p`. -/
theorem witnessWeightRec_nonneg (scope : I → Finset V) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ d i, 0 ≤ witnessWeightRec scope p d i
  | 0, _ => le_rfl
  | d + 1, i => by
      rw [witnessWeightRec_succ]
      exact mul_nonneg (hp i) (Finset.prod_nonneg fun j _ ↦ by
        linarith [witnessWeightRec_nonneg scope hp d j])

private theorem sum_forest_weight_eq (scope : I → Finset V) (p : I → ℝ) (S : Finset I) (d : ℕ) :
    (∑ f : I → Option (WTree I (d + 1)),
        if ∀ j sub, f j = some sub → j ∈ S ∧ sub.root = j ∧ sub.IsProper scope
        then ∏ j : I, match f j with | none => 1 | some sub => sub.weight p
        else 0) =
      ∏ j ∈ S, (1 + ∑ sub ∈ Finset.univ.filter
        (fun τ : WTree I (d + 1) ↦ τ.root = j ∧ τ.IsProper scope), sub.weight p) := by
  let g : I → Option (WTree I (d + 1)) → ℝ := fun j o ↦
    match o with
    | none => 1
    | some sub => if j ∈ S ∧ sub.root = j ∧ sub.IsProper scope then sub.weight p else 0
  have hterm : ∀ f : I → Option (WTree I (d + 1)),
      (if ∀ j sub, f j = some sub → j ∈ S ∧ sub.root = j ∧ sub.IsProper scope
      then ∏ j : I, match f j with | none => 1 | some sub => sub.weight p
      else 0) = ∏ j : I, g j (f j) := by
    intro f
    split_ifs with hf
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases hfj : f j with
      | none => rfl
      | some sub => simp [g, hf j sub hfj]
    · push Not at hf
      rcases hf with ⟨j, sub, hfj, hbad⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hfj]
      simp only [g]
      split_ifs with h
      · exact (hbad h.1 h.2.1 h.2.2).elim
      · rfl
  calc
    _ = ∑ f : I → Option (WTree I (d + 1)), ∏ j : I, g j (f j) :=
          Finset.sum_congr rfl fun f _ ↦ hterm f
    _ = ∏ j : I, ∑ o : Option (WTree I (d + 1)), g j o := (Fintype.prod_sum g).symm
    _ = ∏ j : I, (if j ∈ S then
          1 + ∑ sub ∈ Finset.univ.filter
            (fun τ : WTree I (d + 1) ↦ τ.root = j ∧ τ.IsProper scope), sub.weight p
        else 1) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_option]
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte, g, true_and, Finset.sum_filter]
          · simp only [hj, ↓reduceIte, g, false_and, Finset.sum_const_zero, add_zero]
    _ = _ := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter]

/-- **Witness-tree summation identity**: the sum of weights of all proper height-`d + 1` witness
trees rooted at `i` equals `witnessWeightRec scope p (d + 1) i`. -/
theorem sum_wtree_weight_eq_witnessWeightRec (scope : I → Finset V) (p : I → ℝ) :
    ∀ (d : ℕ) (i : I),
      (∑ τ ∈ Finset.univ.filter (fun τ : WTree I (d + 1) ↦ τ.root = i ∧ τ.IsProper scope),
        τ.weight p) = witnessWeightRec scope p (d + 1) i
  | 0, i => by
      have huniq : Finset.univ.filter
          (fun τ : WTree I 1 ↦ τ.root = i ∧ τ.IsProper scope) = {WTree.mk i fun _ ↦ none} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hroot, _⟩ ↦ WTree.ext hroot (funext fun j ↦ ?_), fun h ↦ h ▸ ⟨rfl, trivial⟩⟩
        cases τ.children j with | none => rfl | some sub => exact PEmpty.elim sub
      rw [huniq, Finset.sum_singleton, WTree.weight_one, WTree.root_mk, witnessWeightRec_succ]
      simp
  | d + 1, i => by
      rw [Finset.sum_filter]
      have heq := Fintype.sum_equiv (WTree.equivProd (d + 1))
        (fun τ : WTree I (d + 2) ↦
          if τ.root = i ∧ τ.IsProper scope then τ.weight p else 0)
        (fun q : I × (I → Option (WTree I (d + 1))) ↦
          if q.1 = i ∧ (WTree.mk q.1 q.2).IsProper scope then (WTree.mk q.1 q.2).weight p else 0)
        (fun _ ↦ rfl)
      rw [heq, Fintype.sum_prod_type]
      have hfst : ∀ r : I,
          (∑ f : I → Option (WTree I (d + 1)),
            if r = i ∧ (WTree.mk r f).IsProper scope then (WTree.mk r f).weight p else 0) =
          if r = i then ∑ f : I → Option (WTree I (d + 1)),
            if (WTree.mk i f).IsProper scope then (WTree.mk i f).weight p else 0
          else 0 := fun r ↦ by by_cases hr : r = i <;> simp [hr]
      simp only [hfst, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpull :
          (∑ f : I → Option (WTree I (d + 1)),
            if (WTree.mk i f).IsProper scope then (WTree.mk i f).weight p else 0) =
          p i * ∑ f : I → Option (WTree I (d + 1)),
            if ∀ j sub, f j = some sub → j ∈ inclNbr scope i ∧ sub.root = j ∧ sub.IsProper scope
            then ∏ j : I, match f j with | none => 1 | some sub => sub.weight p
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hiff : (WTree.mk i f).IsProper scope ↔
            ∀ j sub, f j = some sub →
              j ∈ inclNbr scope i ∧ sub.root = j ∧ sub.IsProper scope := by
          rw [WTree.isProper_succ_iff, WTree.root_mk, WTree.children_mk]
          exact ⟨fun h j sub hs ↦ let ⟨a, b, c⟩ := h j sub hs; ⟨b, a, c⟩,
            fun h j sub hs ↦ let ⟨b, a, c⟩ := h j sub hs; ⟨a, b, c⟩⟩
        split_ifs with h1 h2 h3
        · exact (WTree.weight_mk p i f).trans <|
            congrArg (p i * ·) (Finset.prod_congr rfl fun j _ ↦ by cases f j <;> rfl)
        · exact (h2 (hiff.mp h1)).elim
        · exact (h1 (hiff.mpr h3)).elim
        · exact (mul_zero _).symm
      rw [hpull, sum_forest_weight_eq, witnessWeightRec_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sum_wtree_weight_eq_witnessWeightRec scope p d j]

/-- **Inductive LLL weight bound**: under the asymmetric LLL condition
$p_i \prod_{j \in \Gamma^+(i)} (1 + \mu_j) \le \mu_i$, every finite-depth witness-tree weight sum
is bounded above by $\mu_i$. -/
theorem witnessWeightRec_le_mu (scope : I → Finset V) (p μ : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, p i * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i) :
    ∀ d i, witnessWeightRec scope p d i ≤ μ i
  | 0, i => by rw [witnessWeightRec_zero]; exact hμ i
  | d + 1, i => by
      rw [witnessWeightRec_succ]
      calc p i * ∏ j ∈ inclNbr scope i, (1 + witnessWeightRec scope p d j)
          ≤ p i * ∏ j ∈ inclNbr scope i, (1 + μ j) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun j _ ↦ by linarith [witnessWeightRec_nonneg scope hp d j])
              (fun j _ ↦ by linarith [witnessWeightRec_le_mu scope p μ hp hμ hlll d j])) (hp i)
        _ ≤ μ i := hlll i

end WeightRec

end WitnessTrees

/-! ### Section 3: Layered Witness Structures and Consistency Probability Lemma -/

section WitnessLayers

variable {V : Type u} {α : V → Type v} {I : Type w}

/-- A layered witness structure of depth `T`, recording a finite set of events at each layer. -/
abbrev WitnessLayers (I : Type w) (T : ℕ) : Type w := Fin T → Finset I

/-- Properness of a depth-`T + 1` witness layer sequence rooted at `i₀`. -/
def IsProperWitnessLayers [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} (i₀ : I) (L : WitnessLayers I (T + 1)) : Prop :=
  L 0 = {i₀} ∧
  (∀ r : Fin (T + 1), ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) ∧
  (∀ r : Fin T, ∀ j ∈ L r.succ, ∃ i ∈ L r.castSucc, j ∈ inclNbr scope i)

/-- Characterization of `IsProperWitnessLayers`. -/
@[simp]
theorem isProperWitnessLayers_iff [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} (i₀ : I) (L : WitnessLayers I (T + 1)) :
    IsProperWitnessLayers scope i₀ L ↔
      L 0 = {i₀} ∧
      (∀ r : Fin (T + 1), ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) ∧
      (∀ r : Fin T, ∀ j ∈ L r.succ, ∃ i ∈ L r.castSucc, j ∈ inclNbr scope i) := by rfl

/-- Decidability of `IsProperWitnessLayers`. -/
instance instDecidablePredIsProperWitnessLayers [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} (i₀ : I) :
    DecidablePred (IsProperWitnessLayers scope (T := T) i₀) := fun L ↦
  decidable_of_iff' _ (isProperWitnessLayers_iff scope i₀ L)

/-- Properness of a depth-`T` probe witness layer sequence for probe scope `scopeE`. -/
def IsProperProbeLayers [Fintype I] [DecidableEq I] [DecidableEq V]
    (scopeE : Finset V) (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T) : Prop :=
  (∀ h : 0 < T, ∀ j ∈ L ⟨0, h⟩, j ∈ probeNbr scopeE scope) ∧
  (∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) ∧
  (∀ r : Fin T, ∀ hr : r.1 + 1 < T, ∀ j ∈ L ⟨r.1 + 1, hr⟩, ∃ i ∈ L r, j ∈ inclNbr scope i)

/-- Characterization of `IsProperProbeLayers`. -/
@[simp]
theorem isProperProbeLayers_iff [Fintype I] [DecidableEq I] [DecidableEq V]
    (scopeE : Finset V) (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T) :
    IsProperProbeLayers scopeE scope L ↔
      (∀ h : 0 < T, ∀ j ∈ L ⟨0, h⟩, j ∈ probeNbr scopeE scope) ∧
      (∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) ∧
      (∀ r : Fin T, ∀ hr : r.1 + 1 < T, ∀ j ∈ L ⟨r.1 + 1, hr⟩,
        ∃ i ∈ L r, j ∈ inclNbr scope i) := by rfl

/-- Decidability of `IsProperProbeLayers`. -/
instance instDecidablePredIsProperProbeLayers [Fintype I] [DecidableEq I] [DecidableEq V]
    (scopeE : Finset V) (scope : I → Finset V) {T : ℕ} :
    DecidablePred (IsProperProbeLayers scopeE scope (T := T)) := fun L ↦
  decidable_of_iff' _ (isProperProbeLayers_iff scopeE scope L)

/-- Number of appearances of variable `v` strictly below layer `r` in `L`. -/
def varDepth [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : ℕ) (v : V) : ℕ :=
  ∑ r' ∈ Finset.univ.filter (fun r' : Fin T ↦ r < r'.1),
    ((L r').filter fun j ↦ v ∈ scope j).card

/-- Unfolding formula for `varDepth`. -/
theorem varDepth_def [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : ℕ) (v : V) :
    varDepth scope L r v = ∑ r' ∈ Finset.univ.filter (fun r' : Fin T ↦ r < r'.1),
      ((L r').filter fun j ↦ v ∈ scope j).card := by rfl

/-- Total number of appearances of variable `v` across all layers of `L`. -/
def varDepthProbe [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (v : V) : ℕ :=
  ∑ r' : Fin T, ((L r').filter fun j ↦ v ∈ scope j).card

/-- Unfolding formula for `varDepthProbe`. -/
theorem varDepthProbe_def [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (v : V) :
    varDepthProbe scope L v = ∑ r' : Fin T, ((L r').filter fun j ↦ v ∈ scope j).card := by rfl

private theorem card_filter_scope_le_one [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} {L : WitnessLayers I T}
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i)
    (r : Fin T) (v : V) : ((L r).filter fun j ↦ v ∈ scope j).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  rw [Finset.mem_filter] at hi hj
  by_contra hne
  have hnot := hdisj r i hi.1 j hj.1 hne
  rw [mem_inclNbr_iff] at hnot
  exact hnot (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hi.2, hj.2⟩))

/-- In a pairwise non-overlapping layer sequence, `varDepthProbe` is at most `T`. -/
theorem varDepthProbe_le [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} {L : WitnessLayers I T}
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) (v : V) :
    varDepthProbe scope L v ≤ T := by
  rw [varDepthProbe_def]
  calc ∑ r' : Fin T, ((L r').filter fun j ↦ v ∈ scope j).card
      ≤ ∑ _r' : Fin T, 1 := Finset.sum_le_sum fun r' _ ↦ card_filter_scope_le_one scope hdisj r' v
    _ = T := by simp

/-- In a pairwise non-overlapping layer sequence, `varDepth` is at most `T`. -/
theorem varDepth_le [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} {L : WitnessLayers I T}
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i)
    (r : ℕ) (v : V) : varDepth scope L r v ≤ T :=
  le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (varDepthProbe_le scope hdisj v)

/-- Strict monotonicity of `varDepth` across layers containing `v`. -/
theorem varDepth_lt_of_lt [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    {L : WitnessLayers I T} {r₁ r₂ : Fin T} (hlt : r₁ < r₂)
    {i₂ : I} (hi₂ : i₂ ∈ L r₂) {v : V} (hv : v ∈ scope i₂) :
    varDepth scope L r₂.1 v < varDepth scope L r₁.1 v := by
  have hsub : insert r₂ (Finset.univ.filter fun r' : Fin T ↦ r₂.1 < r'.1) ⊆
      Finset.univ.filter fun r' : Fin T ↦ r₁.1 < r'.1 := fun r' hr' ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
    rcases hr' with rfl | hr'
    · exact hlt
    · exact lt_trans hlt hr'
  have hpos : 0 < ((L r₂).filter fun j ↦ v ∈ scope j).card :=
    Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨hi₂, hv⟩⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun r' ↦ ((L r').filter fun j ↦ v ∈ scope j).card)
    hsub
  rw [Finset.sum_insert (by simp)] at hle
  rw [varDepth_def, varDepth_def]
  omega

/-- Any appearance of `v` in layer `r` makes `varDepth scope L r.1 v < varDepthProbe scope L v`. -/
theorem varDepth_lt_varDepthProbe [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    {L : WitnessLayers I T} {r : Fin T} {i : I} (hi : i ∈ L r) {v : V} (hv : v ∈ scope i) :
    varDepth scope L r.1 v < varDepthProbe scope L v := by
  have hpos : 0 < ((L r).filter fun j ↦ v ∈ scope j).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun r' ↦ ((L r').filter fun j ↦ v ∈ scope j).card)
    (Finset.subset_univ (insert r (Finset.univ.filter fun r' : Fin T ↦ r.1 < r'.1)))
  rw [Finset.sum_insert (by simp)] at hle
  rw [varDepth_def, varDepthProbe_def]
  omega

/-- Clamped `Fin (T + 1)` index corresponding to `varDepth scope L r v`. -/
def varDepthFin [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : ℕ) (v : V) : Fin (T + 1) :=
  ⟨min (varDepth scope L r v) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Unfolding formula for `varDepthFin`. -/
theorem varDepthFin_def [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : ℕ) (v : V) :
    varDepthFin scope L r v =
      ⟨min (varDepth scope L r v) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by rfl

/-- For pairwise non-overlapping layers, `(varDepthFin scope L r v).1 = varDepth scope L r v`. -/
theorem varDepthFin_val_of_disjoint [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} {L : WitnessLayers I T}
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i)
    (r : ℕ) (v : V) : (varDepthFin scope L r v).1 = varDepth scope L r v := by
  rw [varDepthFin_def]; exact Nat.min_eq_left (varDepth_le scope hdisj r v)

/-- Clamped `Fin (T + 1)` index corresponding to `varDepthProbe scope L v`. -/
def varDepthProbeFin [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (v : V) : Fin (T + 1) :=
  ⟨min (varDepthProbe scope L v) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Unfolding formula for `varDepthProbeFin`. -/
theorem varDepthProbeFin_def [DecidableEq V] (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (v : V) :
    varDepthProbeFin scope L v =
      ⟨min (varDepthProbe scope L v) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by rfl

/-- For pairwise non-overlapping layers, `(varDepthProbeFin scope L v).1 = varDepthProbe ...`. -/
theorem varDepthProbeFin_val_of_disjoint [Fintype I] [DecidableEq I] [DecidableEq V]
    (scope : I → Finset V) {T : ℕ} {L : WitnessLayers I T}
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) (v : V) :
    (varDepthProbeFin scope L v).1 = varDepthProbe scope L v := by
  rw [varDepthProbeFin_def]; exact Nat.min_eq_left (varDepthProbe_le scope hdisj v)

/-- Consistency of a resampling table `R` with a layered witness structure `L`. -/
def layersConsistent [DecidableEq V] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) {T : ℕ} (L : WitnessLayers I T)
    (R : ResamplingTable V α T) : Prop :=
  ∀ (r : Fin T) (i : I), i ∈ L r → bad i fun v ↦ R v (varDepthFin scope L r.1 v)

/-- Characterization of `layersConsistent`. -/
@[simp]
theorem layersConsistent_iff [DecidableEq V] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) {T : ℕ} (L : WitnessLayers I T)
    (R : ResamplingTable V α T) :
    layersConsistent scope bad L R ↔
      ∀ (r : Fin T) (i : I), i ∈ L r → bad i fun v ↦ R v (varDepthFin scope L r.1 v) := by rfl

/-- Decidability of `layersConsistent`. -/
instance instDecidablePredLayersConsistent [DecidableEq V] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {T : ℕ} (L : WitnessLayers I T) : DecidablePred (layersConsistent scope bad L) := fun R ↦
  decidable_of_iff' _ (layersConsistent_iff scope bad L R)

/-- Consistency of `R` with a probe event `E` at `varDepthProbeFin` and all events in `L`. -/
def probeConsistent [DecidableEq V] (scope : I → Finset V)
    (E : (∀ v : V, α v) → Prop) (bad : I → (∀ v : V, α v) → Prop)
    {T : ℕ} (L : WitnessLayers I T) (R : ResamplingTable V α T) : Prop :=
  E (fun v ↦ R v (varDepthProbeFin scope L v)) ∧ layersConsistent scope bad L R

/-- Characterization of `probeConsistent`. -/
@[simp]
theorem probeConsistent_iff [DecidableEq V] (scope : I → Finset V)
    (E : (∀ v : V, α v) → Prop) (bad : I → (∀ v : V, α v) → Prop)
    {T : ℕ} (L : WitnessLayers I T) (R : ResamplingTable V α T) :
    probeConsistent scope E bad L R ↔
      E (fun v ↦ R v (varDepthProbeFin scope L v)) ∧ layersConsistent scope bad L R := by rfl

/-- Decidability of `probeConsistent`. -/
instance instDecidablePredProbeConsistent [DecidableEq V] (scope : I → Finset V)
    (E : (∀ v : V, α v) → Prop) [DecidablePred E]
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {T : ℕ} (L : WitnessLayers I T) : DecidablePred (probeConsistent scope E bad L) := fun R ↦
  decidable_of_iff' _ (probeConsistent_iff scope E bad L R)

private def piSplitFinsetEquiv {ι : Type*} [DecidableEq ι] (β : ι → Type*) (S : Finset ι) :
    (∀ c : ι, β c) ≃ (∀ c : {c : ι // c ∈ S}, β c.1) × (∀ c : {c : ι // c ∉ S}, β c.1) where
  toFun x := (fun c ↦ x c.1, fun c ↦ x c.1)
  invFun p c := if hc : c ∈ S then p.1 ⟨c, hc⟩ else p.2 ⟨c, hc⟩
  left_inv x := by funext c; by_cases hc : c ∈ S <;> simp [hc]
  right_inv p := Prod.ext (funext fun c ↦ by simp [c.2]) (funext fun c ↦ by simp [c.2])

private theorem sum_prod_all_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ c, Fintype (β c)] {q : ∀ c : ι, β c → ℝ}
    (hq : ∀ c, ∑ b : β c, q c b = 1) : (∑ x : ∀ c : ι, β c, ∏ c : ι, q c (x c)) = 1 := by
  rw [← Fintype.prod_sum q]; exact Finset.prod_eq_one fun c _ ↦ hq c

private theorem sum_prod_of_split_ind {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ c, Fintype (β c)] {q : ∀ c : ι, β c → ℝ} {S : Finset ι}
    {P₁ : (∀ c : {c : ι // c ∈ S}, β c.1) → Prop} [DecidablePred P₁]
    {P₂ : (∀ c : {c : ι // c ∉ S}, β c.1) → Prop} [DecidablePred P₂] :
    (∑ x : ∀ c : ι, β c,
        if P₁ (fun c ↦ x c.1) ∧ P₂ (fun c ↦ x c.1) then ∏ c : ι, q c (x c) else 0) =
      (∑ x₁ : ∀ c : {c : ι // c ∈ S}, β c.1,
        if P₁ x₁ then ∏ c : {c : ι // c ∈ S}, q c.1 (x₁ c) else 0) *
      (∑ x₂ : ∀ c : {c : ι // c ∉ S}, β c.1,
        if P₂ x₂ then ∏ c : {c : ι // c ∉ S}, q c.1 (x₂ c) else 0) := by
  let e := piSplitFinsetEquiv β S
  have hprod : ∀ x : ∀ c : ι, β c, ∏ c : ι, q c (x c) =
      (∏ c : {c : ι // c ∈ S}, q c.1 (x c.1)) * (∏ c : {c : ι // c ∉ S}, q c.1 (x c.1)) := by
    intro x
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) (fun c ↦ q c (x c))]
    congr 1
    · exact Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (p := (· ∈ S)) (fun _ ↦ by simp)
        (fun c ↦ q c (x c))
    · exact Finset.prod_subtype (Finset.univ.filter (· ∉ S)) (p := (· ∉ S)) (fun _ ↦ by simp)
        (fun c ↦ q c (x c))
  calc
    _ = ∑ p : (∀ c : {c : ι // c ∈ S}, β c.1) × (∀ c : {c : ι // c ∉ S}, β c.1),
            (if P₁ p.1 then ∏ c : {c : ι // c ∈ S}, q c.1 (p.1 c) else 0) *
            (if P₂ p.2 then ∏ c : {c : ι // c ∉ S}, q c.1 (p.2 c) else 0) := by
          refine Fintype.sum_equiv e _ _ fun x ↦ ?_
          rw [hprod x]
          by_cases h1 : P₁ (fun c ↦ x c.1) <;> by_cases h2 : P₂ (fun c ↦ x c.1) <;>
            simp [e, piSplitFinsetEquiv, h1, h2]
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private theorem sum_prod_ind_and_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ c, Fintype (β c)] {q : ∀ c : ι, β c → ℝ}
    (hq : ∀ c, ∑ b : β c, q c b = 1) {S T : Finset ι} (hdisj : Disjoint S T)
    {P Q : (∀ c : ι, β c) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x y, (∀ c ∈ S, x c = y c) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ c ∈ T, x c = y c) → (Q x ↔ Q y)) :
    (∑ x : ∀ c : ι, β c, if P x ∧ Q x then ∏ c : ι, q c (x c) else 0) =
      (∑ x : ∀ c : ι, β c, if P x then ∏ c : ι, q c (x c) else 0) *
      (∑ x : ∀ c : ι, β c, if Q x then ∏ c : ι, q c (x c) else 0) := by
  classical
  by_cases hne : Nonempty (∀ c : ι, β c)
  · rcases hne with ⟨x₀⟩
    let P₁ : (∀ c : {c : ι // c ∈ S}, β c.1) → Prop := fun x₁ ↦
      P ((piSplitFinsetEquiv β S).symm (x₁, fun c ↦ x₀ c.1))
    let Q₂ : (∀ c : {c : ι // c ∉ S}, β c.1) → Prop := fun x₂ ↦
      Q ((piSplitFinsetEquiv β S).symm (fun c ↦ x₀ c.1, x₂))
    have hP_eq : ∀ x, P x ↔ P₁ (fun c ↦ x c.1) := fun x ↦
      hP x _ fun c hc ↦ by simp [piSplitFinsetEquiv, hc]
    have hQ_eq : ∀ x, Q x ↔ Q₂ (fun c ↦ x c.1) := fun x ↦
      hQ x _ fun c hc ↦ by simp [piSplitFinsetEquiv, Finset.disjoint_right.mp hdisj hc]
    have hboth : (∑ x : ∀ c : ι, β c, if P x ∧ Q x then ∏ c : ι, q c (x c) else 0) =
        (∑ x₁ : ∀ c : {c : ι // c ∈ S}, β c.1,
          if P₁ x₁ then ∏ c : {c : ι // c ∈ S}, q c.1 (x₁ c) else 0) *
        (∑ x₂ : ∀ c : {c : ι // c ∉ S}, β c.1,
          if Q₂ x₂ then ∏ c : {c : ι // c ∉ S}, q c.1 (x₂ c) else 0) :=
      (Finset.sum_congr rfl fun x _ ↦ by simp only [hP_eq x, hQ_eq x]).trans sum_prod_of_split_ind
    have hleft : (∑ x : ∀ c : ι, β c, if P x then ∏ c : ι, q c (x c) else 0) =
        ∑ x₁ : ∀ c : {c : ι // c ∈ S}, β c.1,
          if P₁ x₁ then ∏ c : {c : ι // c ∈ S}, q c.1 (x₁ c) else 0 := by
      have h1 := sum_prod_of_split_ind (q := q) (S := S) (P₁ := P₁) (P₂ := fun _ ↦ True)
      have h2 : (∑ x₂ : ∀ c : {c : ι // c ∉ S}, β c.1,
          if True then ∏ c : {c : ι // c ∉ S}, q c.1 (x₂ c) else 0) = 1 := by
        simpa using sum_prod_all_one (q := fun c : {c : ι // c ∉ S} ↦ q c.1) (fun c ↦ hq c.1)
      rw [h2, mul_one] at h1
      exact (Finset.sum_congr rfl fun x _ ↦ by simp only [hP_eq x, and_true]).trans h1
    have hright : (∑ x : ∀ c : ι, β c, if Q x then ∏ c : ι, q c (x c) else 0) =
        ∑ x₂ : ∀ c : {c : ι // c ∉ S}, β c.1,
          if Q₂ x₂ then ∏ c : {c : ι // c ∉ S}, q c.1 (x₂ c) else 0 := by
      have h1 := sum_prod_of_split_ind (q := q) (S := S) (P₁ := fun _ ↦ True) (P₂ := Q₂)
      have h2 : (∑ x₁ : ∀ c : {c : ι // c ∈ S}, β c.1,
          if True then ∏ c : {c : ι // c ∈ S}, q c.1 (x₁ c) else 0) = 1 := by
        simpa using sum_prod_all_one (q := fun c : {c : ι // c ∈ S} ↦ q c.1) (fun c ↦ hq c.1)
      rw [h2, one_mul] at h1
      exact (Finset.sum_congr rfl fun x _ ↦ by simp only [hQ_eq x, true_and]).trans h1
    rw [hboth, hleft, hright]
  · have : IsEmpty (∀ c : ι, β c) := not_nonempty_iff.mp hne; simp

private theorem sum_prod_of_disjoint_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ c, Fintype (β c)] {q : ∀ c : ι, β c → ℝ}
    (hq : ∀ c, ∑ b : β c, q c b = 1) {κ : Type*} (B : Finset κ) (supp : κ → Finset ι)
    (hdisj : (B : Set κ).PairwiseDisjoint supp)
    (P : κ → (∀ c : ι, β c) → Prop) [∀ b, DecidablePred (P b)]
    (hlocal : ∀ b ∈ B, ∀ x y, (∀ c ∈ supp b, x c = y c) → (P b x ↔ P b y)) :
    (∑ x : ∀ c : ι, β c, if ∀ b ∈ B, P b x then ∏ c : ι, q c (x c) else 0) =
      ∏ b ∈ B, ∑ x : ∀ c : ι, β c, if P b x then ∏ c : ι, q c (x c) else 0 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
        Finset.prod_empty]
      exact sum_prod_all_one hq
  | @insert b₀ B hb₀ ih =>
      have hdisjB : (B : Set κ).PairwiseDisjoint supp :=
        hdisj.subset fun b hb ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)
      have hlocalB : ∀ b ∈ B, ∀ x y, (∀ c ∈ supp b, x c = y c) → (P b x ↔ P b y) :=
        fun b hb ↦ hlocal b (Finset.mem_insert_of_mem hb)
      have hdisj_bi : Disjoint (supp b₀) (B.biUnion supp) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self b₀ B))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) fun heq ↦ hb₀ (heq ▸ hb)
      have hlocal_rest : ∀ x y : ∀ c : ι, β c, (∀ c ∈ B.biUnion supp, x c = y c) →
          ((∀ b ∈ B, P b x) ↔ (∀ b ∈ B, P b y)) := fun x y hxy ↦
        forall₂_congr fun b hb ↦ hlocalB b hb x y fun c hc ↦
          hxy c (Finset.mem_biUnion.mpr ⟨b, hb, hc⟩)
      have hsplit : (∑ x : ∀ c : ι, β c,
            if ∀ b ∈ insert b₀ B, P b x then ∏ c : ι, q c (x c) else 0) =
          (∑ x : ∀ c : ι, β c, if P b₀ x then ∏ c : ι, q c (x c) else 0) *
          (∑ x : ∀ c : ι, β c, if ∀ b ∈ B, P b x then ∏ c : ι, q c (x c) else 0) :=
        (Finset.sum_congr rfl fun x _ ↦ by simp only [Finset.forall_mem_insert]).trans
          (sum_prod_ind_and_of_disjoint hq hdisj_bi
            (hlocal b₀ (Finset.mem_insert_self b₀ B)) hlocal_rest)
      rw [hsplit, Finset.prod_insert hb₀, ih hdisjB hlocalB]

private def resamplingTableEquivPi (V : Type u) (α : V → Type v) (T : ℕ) :
    ResamplingTable V α T ≃ ∀ c : V × Fin (T + 1), α c.1 where
  toFun R c := R c.1 c.2
  invFun f v k := f (v, k)
  left_inv _ := rfl
  right_inv _ := rfl

private def sliceEquiv (V : Type u) (α : V → Type v) (T : ℕ) (slice : V → Fin (T + 1)) :
    ResamplingTable V α T ≃
      (∀ v : V, α v) × (∀ v : V, {k : Fin (T + 1) // k ≠ slice v} → α v) where
  toFun R := (fun v ↦ R v (slice v), fun v k ↦ R v k.1)
  invFun p v k := if hk : k = slice v then p.1 v else p.2 v ⟨k, hk⟩
  left_inv R := by funext v k; by_cases hk : k = slice v <;> simp [hk]
  right_inv p := Prod.ext (funext fun v ↦ by simp) (funext fun v ↦ funext fun k ↦ by simp [k.2])

private theorem sum_tablePMF_slice [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) (slice : V → Fin (T + 1))
    (E : (∀ v : V, α v) → Prop) [DecidablePred E] :
    (∑ R : ResamplingTable V α T,
        if E (fun v ↦ R v (slice v)) then (tablePMF ν T).toProbDist R else 0) =
      eventProb ν E := by
  let e := sliceEquiv V α T slice
  have hfactor : ∀ R : ResamplingTable V α T,
      (tablePMF ν T).toProbDist R =
        (prodPMF ν).toProbDist (fun v ↦ R v (slice v)) *
        ∏ v : V, ∏ k : {k : Fin (T + 1) // k ≠ slice v}, (ν v).toProbDist (R v k.1) := by
    intro R
    rw [tablePMF_toProbDist_apply, prodPMF_toProbDist_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (ν v).toProbDist (R v k))
      (Finset.mem_univ (slice v))]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase (slice v)) (p := fun k ↦ k ≠ slice v)
      (fun _ ↦ by simp) (fun k ↦ (ν v).toProbDist (R v k))
  have hrest :
      (∑ g : ∀ v : V, {k : Fin (T + 1) // k ≠ slice v} → α v,
          ∏ v : V, ∏ k : {k : Fin (T + 1) // k ≠ slice v}, (ν v).toProbDist (g v k)) = 1 := by
    rw [← Fintype.prod_sum fun v (f : {k : Fin (T + 1) // k ≠ slice v} → α v) ↦
      ∏ k : {k : Fin (T + 1) // k ≠ slice v}, (ν v).toProbDist (f k)]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    exact sum_prod_all_one (q := fun (_ : {k : Fin (T + 1) // k ≠ slice v}) ↦ (ν v).toProbDist)
      fun _ ↦ (ν v).isProbDist_toProbDist.sum_eq_one
  calc
    _ = ∑ p : (∀ v : V, α v) × (∀ v : V, {k : Fin (T + 1) // k ≠ slice v} → α v),
            (if E p.1 then (prodPMF ν).toProbDist p.1 else 0) *
            (∏ v : V, ∏ k : {k : Fin (T + 1) // k ≠ slice v}, (ν v).toProbDist (p.2 v k)) := by
          refine Fintype.sum_equiv e _ _ fun R ↦ ?_
          rw [hfactor R]
          by_cases hE : E (fun v ↦ R v (slice v)) <;> simp [e, sliceEquiv, hE]
    _ = (∑ x : ∀ v : V, α v, if E x then (prodPMF ν).toProbDist x else 0) *
        (∑ g : ∀ v : V, {k : Fin (T + 1) // k ≠ slice v} → α v,
          ∏ v : V, ∏ k : {k : Fin (T + 1) // k ≠ slice v}, (ν v).toProbDist (g v k)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = eventProb ν E := by rw [hrest, mul_one, eventProb_eq_sum_ite]

/-- **Witness-tree probability lemma**: for any pairwise non-overlapping layered witness structure
`L`, the probability under `tablePMF ν T` that a resampling table is consistent with `L` factors
as the product of the bad-event probabilities across all nodes of `L`. -/
theorem sum_tablePMF_layersConsistent [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I] (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlocal : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    {T : ℕ} (L : WitnessLayers I T)
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) :
    (∑ R ∈ Finset.univ.filter (layersConsistent scope bad L), (tablePMF ν T).toProbDist R) =
      ∏ r : Fin T, ∏ i ∈ L r, eventProb ν (bad i) := by
  let e := resamplingTableEquivPi V α T
  let B : Finset (Σ _r : Fin T, I) := Finset.univ.sigma fun r : Fin T ↦ L r
  let supp : (Σ _r : Fin T, I) → Finset (V × Fin (T + 1)) := fun b ↦
    (scope b.2).image fun v ↦ (v, varDepthFin scope L b.1.1 v)
  let P : (Σ _r : Fin T, I) → (∀ c : V × Fin (T + 1), α c.1) → Prop := fun b f ↦
    bad b.2 fun v ↦ f (v, varDepthFin scope L b.1.1 v)
  let q : ∀ c : V × Fin (T + 1), α c.1 → ℝ := fun c ↦ (ν c.1).toProbDist
  have hq : ∀ c : V × Fin (T + 1), ∑ a : α c.1, q c a = 1 :=
    fun c ↦ (ν c.1).isProbDist_toProbDist.sum_eq_one
  have hdisjB : (B : Set (Σ _r : Fin T, I)).PairwiseDisjoint supp := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.mem_coe, Finset.mem_sigma] at hb₁ hb₂
    change Disjoint (supp b₁) (supp b₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨v₁, hv₁, rfl⟩
    rcases hc₂ with ⟨v₂, hv₂, hpair⟩
    have hv : v₂ = v₁ := congrArg Prod.fst hpair
    subst hv
    have hkval : varDepth scope L b₂.1.1 v₂ = varDepth scope L b₁.1.1 v₂ := by
      have h1 := congrArg (fun p : V × Fin (T + 1) ↦ p.2.1) hpair
      simpa only [varDepthFin_val_of_disjoint scope hdisj] using h1
    rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
    · have := varDepth_lt_of_lt scope hlt hb₂.2 hv₂; omega
    · have hi : b₁.2 ≠ b₂.2 := fun hi ↦ hne (by
        cases b₁; cases b₂; simp only at heq hi; subst heq; subst hi; rfl)
      have hnot := hdisj b₁.1 b₁.2 hb₁.2 b₂.2 (heq ▸ hb₂.2) hi
      rw [mem_inclNbr_iff] at hnot
      exact hnot (Or.inr (Finset.not_disjoint_iff.mpr ⟨v₂, hv₁, hv₂⟩))
    · have := varDepth_lt_of_lt scope hgt hb₁.2 hv₁; omega
  have hlocalB : ∀ b ∈ B, ∀ f g : ∀ c : V × Fin (T + 1), α c.1,
      (∀ c ∈ supp b, f c = g c) → (P b f ↔ P b g) := fun b _ f g hfg ↦
    hlocal b.2 _ _ fun v hv ↦ hfg _ (Finset.mem_image_of_mem _ hv)
  have htable_eq : ∀ R : ResamplingTable V α T,
      (tablePMF ν T).toProbDist R = ∏ c : V × Fin (T + 1), q c (e R c) := fun R ↦ by
    rw [tablePMF_toProbDist_apply, Fintype.prod_prod_type]; rfl
  have hcons_iff : ∀ R : ResamplingTable V α T,
      layersConsistent scope bad L R ↔ ∀ b ∈ B, P b (e R) := fun R ↦ by
    simp only [layersConsistent_iff, B, Finset.mem_sigma, Finset.mem_univ, true_and, P,
      Sigma.forall]
    rfl
  have hfactor := sum_prod_of_disjoint_blocks hq B supp hdisjB P hlocalB
  calc
    (∑ R ∈ Finset.univ.filter (layersConsistent scope bad L), (tablePMF ν T).toProbDist R)
        = ∑ R : ResamplingTable V α T,
            if layersConsistent scope bad L R then (tablePMF ν T).toProbDist R else 0 :=
          Finset.sum_filter _ _
    _ = ∑ f : ∀ c : V × Fin (T + 1), α c.1,
            if ∀ b ∈ B, P b f then ∏ c : V × Fin (T + 1), q c (f c) else 0 := by
          refine Fintype.sum_equiv e _ _ fun R ↦ ?_
          rw [htable_eq R]
          split_ifs with h1 h2 h3
          · rfl
          · exact (h2 ((hcons_iff R).mp h1)).elim
          · exact (h1 ((hcons_iff R).mpr h3)).elim
          · rfl
    _ = ∏ b ∈ B, ∑ f : ∀ c : V × Fin (T + 1), α c.1,
            if P b f then ∏ c : V × Fin (T + 1), q c (f c) else 0 := by
          rw [← hfactor]
          exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> rfl
    _ = ∏ b ∈ B, eventProb ν (bad b.2) := by
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          rw [← sum_tablePMF_slice ν T (fun v ↦ varDepthFin scope L b.1.1 v) (bad b.2)]
          symm
          exact Fintype.sum_equiv e _ _ fun R ↦ by rw [htable_eq R]; rfl
    _ = ∏ r : Fin T, ∏ i ∈ L r, eventProb ν (bad i) := Finset.prod_sigma _ _ _

/-- **Probe-event witness-tree probability lemma**: for a local probe event `E` supported on
`scopeE` and any pairwise non-overlapping layered witness structure `L`, the joint probability of
`E` at `varDepthProbeFin` together with `layersConsistent` factors as
`eventProb ν E * ∏ r, ∏ i ∈ L r, eventProb ν (bad i)`. -/
theorem sum_tablePMF_probeConsistent [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I] (ν : ∀ v : V, PMF (α v)) (scopeE : Finset V) (scope : I → Finset V)
    (E : (∀ v : V, α v) → Prop) [DecidablePred E]
    (hlocalE : ∀ x y, (∀ v ∈ scopeE, x v = y v) → (E x ↔ E y))
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlocal : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    {T : ℕ} (L : WitnessLayers I T)
    (hdisj : ∀ r : Fin T, ∀ i ∈ L r, ∀ j ∈ L r, i ≠ j → j ∉ inclNbr scope i) :
    (∑ R ∈ Finset.univ.filter (probeConsistent scope E bad L), (tablePMF ν T).toProbDist R) =
      eventProb ν E * ∏ r : Fin T, ∏ i ∈ L r, eventProb ν (bad i) := by
  let e := resamplingTableEquivPi V α T
  let q : ∀ c : V × Fin (T + 1), α c.1 → ℝ := fun c ↦ (ν c.1).toProbDist
  have hq : ∀ c : V × Fin (T + 1), ∑ a : α c.1, q c a = 1 :=
    fun c ↦ (ν c.1).isProbDist_toProbDist.sum_eq_one
  let S₁ : Finset (V × Fin (T + 1)) := scopeE.image fun v ↦ (v, varDepthProbeFin scope L v)
  let S₂ : Finset (V × Fin (T + 1)) :=
    (Finset.univ.sigma fun r : Fin T ↦ L r).biUnion fun b ↦
      (scope b.2).image fun v ↦ (v, varDepthFin scope L b.1.1 v)
  let P₁ : (∀ c : V × Fin (T + 1), α c.1) → Prop := fun f ↦
    E fun v ↦ f (v, varDepthProbeFin scope L v)
  let P₂ : (∀ c : V × Fin (T + 1), α c.1) → Prop := fun f ↦
    layersConsistent scope bad L (e.symm f)
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_image] at hc₁
    rcases hc₁ with ⟨v₁, _, rfl⟩
    rw [Finset.mem_biUnion] at hc₂
    rcases hc₂ with ⟨b, hb, hcb⟩
    rw [Finset.mem_sigma] at hb
    rw [Finset.mem_image] at hcb
    rcases hcb with ⟨v₂, hv₂, hpair⟩
    have hv : v₂ = v₁ := congrArg Prod.fst hpair
    subst hv
    have hkval : varDepth scope L b.1.1 v₂ = varDepthProbe scope L v₂ := by
      have h1 := congrArg (fun p : V × Fin (T + 1) ↦ p.2.1) hpair
      simpa only [varDepthFin_val_of_disjoint scope hdisj,
        varDepthProbeFin_val_of_disjoint scope hdisj] using h1
    have hlt := varDepth_lt_varDepthProbe scope hb.2 hv₂
    omega
  have hP₁ : ∀ f g, (∀ c ∈ S₁, f c = g c) → (P₁ f ↔ P₁ g) := fun f g hfg ↦
    hlocalE _ _ fun v hv ↦ hfg _ (Finset.mem_image_of_mem _ hv)
  have hP₂ : ∀ f g, (∀ c ∈ S₂, f c = g c) → (P₂ f ↔ P₂ g) := fun f g hfg ↦ by
    simp only [P₂, layersConsistent_iff]
    refine forall₃_congr fun r i hi ↦ hlocal i _ _ fun v hv ↦ ?_
    exact hfg _ (Finset.mem_biUnion.mpr
      ⟨⟨r, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ r, hi⟩, Finset.mem_image_of_mem _ hv⟩)
  have htable_eq : ∀ R : ResamplingTable V α T,
      (tablePMF ν T).toProbDist R = ∏ c : V × Fin (T + 1), q c (e R c) := fun R ↦ by
    rw [tablePMF_toProbDist_apply, Fintype.prod_prod_type]; rfl
  have hfirst :
      (∑ f : ∀ c : V × Fin (T + 1), α c.1,
          if P₁ f then ∏ c : V × Fin (T + 1), q c (f c) else 0) = eventProb ν E := by
    rw [← sum_tablePMF_slice ν T (fun v ↦ varDepthProbeFin scope L v) E]
    symm
    exact Fintype.sum_equiv e _ _ fun R ↦ by rw [htable_eq R]; rfl
  have hsecond :
      (∑ f : ∀ c : V × Fin (T + 1), α c.1,
          if P₂ f then ∏ c : V × Fin (T + 1), q c (f c) else 0) =
        ∏ r : Fin T, ∏ i ∈ L r, eventProb ν (bad i) := by
    rw [← sum_tablePMF_layersConsistent ν scope bad hlocal L hdisj, Finset.sum_filter]
    symm
    exact Fintype.sum_equiv e _ _ fun R ↦ by rw [htable_eq R]; simp [P₂]
  calc
    (∑ R ∈ Finset.univ.filter (probeConsistent scope E bad L), (tablePMF ν T).toProbDist R)
        = ∑ R : ResamplingTable V α T,
            if probeConsistent scope E bad L R then (tablePMF ν T).toProbDist R else 0 :=
          Finset.sum_filter _ _
    _ = ∑ f : ∀ c : V × Fin (T + 1), α c.1,
            if P₁ f ∧ P₂ f then ∏ c : V × Fin (T + 1), q c (f c) else 0 :=
          Fintype.sum_equiv e _ _ fun R ↦ by
            rw [htable_eq R]; simp [probeConsistent_iff, P₁, P₂, e, resamplingTableEquivPi]
    _ = eventProb ν E * ∏ r : Fin T, ∏ i ∈ L r, eventProb ν (bad i) := by
          rw [sum_prod_ind_and_of_disjoint hq hdisjS hP₁ hP₂, hfirst, hsecond]

end WitnessLayers

/-! ### Section 4: Weight Bounds for Layered Witness Structures -/

section LayerToTree

variable {V : Type u} {I : Type w} [Fintype I] [DecidableEq I] [DecidableEq V]

private noncomputable def chooseParent (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : Fin T) (j : I) : Option I :=
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let parents : Finset I := (L r).filter fun i ↦ j ∈ inclNbr scope i
  if h : parents.Nonempty then some (e.symm ((parents.image e).min' (h.image e))) else none

private theorem chooseParent_spec (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : Fin T) (j : I) (hex : ∃ i ∈ L r, j ∈ inclNbr scope i) :
    ∃ i ∈ L r, chooseParent scope L r j = some i ∧ j ∈ inclNbr scope i := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let parents : Finset I := (L r).filter fun i ↦ j ∈ inclNbr scope i
  have hne : parents.Nonempty := let ⟨i, hi, hn⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  have hmin : (parents.image e).min' (hne.image e) ∈ parents.image e := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmin with ⟨i, hi, hei⟩
  have hfil := Finset.mem_filter.mp hi
  refine ⟨i, hfil.1, ?_, hfil.2⟩
  dsimp only [chooseParent]
  split_ifs with h
  · congr 1; rw [← hei, Equiv.symm_apply_apply]
  · exact (h hne).elim

private theorem chooseParent_mem_inclNbr (scope : I → Finset V) {T : ℕ}
    (L : WitnessLayers I T) (r : Fin T) (j i : I) (h : chooseParent scope L r j = some i) :
    i ∈ L r ∧ j ∈ inclNbr scope i := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let parents : Finset I := (L r).filter fun i' ↦ j ∈ inclNbr scope i'
  dsimp only [chooseParent] at h
  split_ifs at h with hne
  have hinj := Option.some.inj h
  rcases Finset.mem_image.mp (Finset.min'_mem (parents.image e) (hne.image e)) with ⟨i', hi', hei'⟩
  have hii' : i = i' := by rw [← hinj, ← hei', Equiv.symm_apply_apply]
  subst hii'
  exact Finset.mem_filter.mp hi'

private noncomputable def buildSubtree (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T) :
    (d : ℕ) → (r : ℕ) → (r + d < T) → I → WTree I (d + 1)
  | 0, _, _, i => WTree.mk i fun _ ↦ none
  | d + 1, r, hrd, i =>
      WTree.mk i fun j ↦
        if j ∈ L ⟨r + 1, by omega⟩ ∧ chooseParent scope L ⟨r, by omega⟩ j = some i then
          some (buildSubtree scope L d (r + 1) (by omega) j)
        else none

private theorem buildSubtree_zero (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T)
    (r : ℕ) (hrd : r + 0 < T) (i : I) :
    buildSubtree scope L 0 r hrd i = WTree.mk i fun _ ↦ none := rfl

private theorem buildSubtree_succ (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T)
    (d r : ℕ) (hrd : r + (d + 1) < T) (i : I) :
    buildSubtree scope L (d + 1) r hrd i =
      WTree.mk i (fun j ↦
        if j ∈ L ⟨r + 1, by omega⟩ ∧ chooseParent scope L ⟨r, by omega⟩ j = some i then
          some (buildSubtree scope L d (r + 1) (by omega) j)
        else none) := rfl

private theorem buildSubtree_root (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T) :
    ∀ (d r : ℕ) (hrd : r + d < T) (i : I), (buildSubtree scope L d r hrd i).root = i
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

private theorem buildSubtree_isProper (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T) :
    ∀ (d r : ℕ) (hrd : r + d < T) (i : I), (buildSubtree scope L d r hrd i).IsProper scope
  | 0, _, _, _ => trivial
  | d + 1, r, hrd, i => by
      rw [buildSubtree_succ, WTree.isProper_succ_iff]
      intro j sub hsub
      rw [WTree.children_mk] at hsub
      split_ifs at hsub with hcond
      cases hsub
      exact ⟨buildSubtree_root scope L d (r + 1) (by omega) j,
        (chooseParent_mem_inclNbr scope L ⟨r, by omega⟩ j i hcond.2).2,
        buildSubtree_isProper scope L d (r + 1) (by omega) j⟩

private theorem buildSubtree_biUnion_layer (scope : I → Finset V) {T : ℕ} (L : WitnessLayers I T)
    (hstep : ∀ r : Fin T, ∀ hr : r.1 + 1 < T, ∀ j ∈ L ⟨r.1 + 1, hr⟩,
      ∃ i ∈ L r, j ∈ inclNbr scope i) :
    ∀ (d r : ℕ) (hrd : r + d < T) (s : Fin (d + 1)),
      (L ⟨r, by omega⟩).biUnion (fun i ↦ (buildSubtree scope L d r hrd i).layer s) =
        L ⟨r + s.1, by omega⟩
  | 0, r, hrd, s => by
      have hs : s = 0 := Fin.eq_zero s; subst hs; simp [buildSubtree_zero]
  | d + 1, r, hrd, s => by
      refine Fin.cases (by simp [buildSubtree_succ]) (fun s' ↦ ?_) s
      simp only [buildSubtree_succ, WTree.layer_succ, WTree.children_mk]
      have hr1 : r + 1 < T := by omega
      have hpart : (L ⟨r, by omega⟩).biUnion (fun i ↦
          (L ⟨r + 1, hr1⟩).filter fun j ↦ chooseParent scope L ⟨r, by omega⟩ j = some i) =
            L ⟨r + 1, hr1⟩ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hj, _⟩ ↦ hj, fun hj ↦ ?_⟩
        obtain ⟨i, hi, hpar, _⟩ :=
          chooseParent_spec scope L ⟨r, by omega⟩ j (hstep ⟨r, by omega⟩ hr1 j hj)
        exact ⟨i, hi, hj, hpar⟩
      trans (L ⟨r, by omega⟩).biUnion fun i ↦
          ((L ⟨r + 1, hr1⟩).filter fun j ↦ chooseParent scope L ⟨r, by omega⟩ j = some i).biUnion
            fun j ↦ (buildSubtree scope L d (r + 1) (by omega) j).layer s'
      · refine Finset.biUnion_congr rfl fun i _ ↦ ?_
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, hx⟩
          split_ifs at hx with hcond
          · exact ⟨j, hcond, hx⟩
          · exact (Finset.notMem_empty x hx).elim
        · rintro ⟨j, hcond, hx⟩
          refine ⟨j, ?_⟩
          split_ifs with hcond'
          · exact hx
          · exact (hcond' hcond).elim
      · rw [← Finset.biUnion_biUnion, hpart]
        have hih := buildSubtree_biUnion_layer scope L hstep d (r + 1) (by omega) s'
        convert hih using 2
        ext; simp only [Fin.val_succ]; omega

private theorem buildSubtree_prod_weight (scope : I → Finset V) (p : I → ℝ) {T : ℕ}
    (L : WitnessLayers I T)
    (hstep : ∀ r : Fin T, ∀ hr : r.1 + 1 < T, ∀ j ∈ L ⟨r.1 + 1, hr⟩,
      ∃ i ∈ L r, j ∈ inclNbr scope i) :
    ∀ (d r : ℕ) (hrd : r + d < T),
      (∏ i ∈ L ⟨r, by omega⟩, (buildSubtree scope L d r hrd i).weight p) =
        ∏ s : Fin (d + 1), ∏ j ∈ L ⟨r + s.1, by omega⟩, p j
  | 0, r, hrd => by simp [buildSubtree_zero, WTree.weight_one]
  | d + 1, r, hrd => by
      have hr1 : r + 1 < T := by omega
      let C : I → Finset I := fun i ↦
        (L ⟨r + 1, hr1⟩).filter fun j ↦ chooseParent scope L ⟨r, by omega⟩ j = some i
      have hdisjC : ((L ⟨r, by omega⟩ : Set I)).PairwiseDisjoint C := fun i₁ _ i₂ _ hne ↦ by
        change Disjoint (C i₁) (C i₂)
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        rw [Finset.mem_filter] at hj₁ hj₂
        exact hne (Option.some.inj (hj₁.2.symm.trans hj₂.2))
      have hpart : (L ⟨r, by omega⟩).biUnion C = L ⟨r + 1, hr1⟩ := by
        ext j
        simp only [Finset.mem_biUnion, C, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hj, _⟩ ↦ hj, fun hj ↦ ?_⟩
        obtain ⟨i, hi, hpar, _⟩ :=
          chooseParent_spec scope L ⟨r, by omega⟩ j (hstep ⟨r, by omega⟩ hr1 j hj)
        exact ⟨i, hi, hj, hpar⟩
      have hweight : ∀ i : I, (buildSubtree scope L (d + 1) r hrd i).weight p =
          p i * ∏ j ∈ C i, (buildSubtree scope L d (r + 1) (by omega) j).weight p := by
        intro i
        rw [buildSubtree_succ, WTree.weight_mk]
        congr 1
        trans ∏ j : I, if j ∈ C i then
            (buildSubtree scope L d (r + 1) (by omega) j).weight p else 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs with h1 h2 h3
          · rfl
          · exact (h2 (Finset.mem_filter.mpr h1)).elim
          · exact (h1 (Finset.mem_filter.mp h3)).elim
          · rfl
        · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
      simp_rw [hweight]
      rw [Finset.prod_mul_distrib, ← Finset.prod_biUnion hdisjC, hpart,
        buildSubtree_prod_weight scope p L hstep d (r + 1) (by omega)]
      symm
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have heq : (⟨r + s.succ.1, by omega⟩ : Fin T) = ⟨r + 1 + s.1, by omega⟩ := by
        ext; simp only [Fin.val_succ]; omega
      rw [heq]

/-- **Layered witness-structure weight bound**: the total weight of all proper depth-`T + 1`
layered witness structures rooted at `i₀` is bounded above by `witnessWeightRec scope p (T + 1) i₀`.
-/
theorem sum_properWitnessLayers_weight_le (scope : I → Finset V) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {T : ℕ} (i₀ : I) :
    (∑ L ∈ Finset.univ.filter (IsProperWitnessLayers scope (T := T) i₀),
        ∏ r : Fin (T + 1), ∏ j ∈ L r, p j) ≤
      witnessWeightRec scope p (T + 1) i₀ := by
  classical
  let toTree : WitnessLayers I (T + 1) → WTree I (T + 1) :=
    fun L ↦ buildSubtree scope L T 0 (by omega) i₀
  let S_L := Finset.univ.filter (IsProperWitnessLayers scope (T := T) i₀)
  let S_T := Finset.univ.filter fun τ : WTree I (T + 1) ↦ τ.root = i₀ ∧ τ.IsProper scope
  have hstep : ∀ L ∈ S_L, ∀ r : Fin (T + 1), ∀ hr : r.1 + 1 < T + 1,
      ∀ j ∈ L ⟨r.1 + 1, hr⟩, ∃ i ∈ L r, j ∈ inclNbr scope i := by
    intro L hL r hr j hj
    have hval := (Finset.mem_filter.mp hL).2
    let r' : Fin T := ⟨r.1, by omega⟩
    have h1 : r'.castSucc = r := by ext; rfl
    have h2 : r'.succ = ⟨r.1 + 1, hr⟩ := by ext; rfl
    obtain ⟨i, hi, hn⟩ := hval.2.2 r' j (h2 ▸ hj)
    exact ⟨i, h1 ▸ hi, hn⟩
  have hlayer : ∀ L ∈ S_L, (toTree L).layer = L := fun L hL ↦ funext fun s ↦ by
    have hval := (Finset.mem_filter.mp hL).2
    have h := buildSubtree_biUnion_layer scope L (hstep L hL) T 0 (by omega) s
    have h0 : (⟨0, by omega⟩ : Fin (T + 1)) = 0 := rfl
    have hs : (⟨0 + s.1, by omega⟩ : Fin (T + 1)) = s := by ext; simp
    rw [h0, hs, hval.1, Finset.singleton_biUnion] at h
    exact h
  have hinj : Set.InjOn toTree (S_L : Set (WitnessLayers I (T + 1))) := fun L₁ h₁ L₂ h₂ heq ↦ by
    rw [← hlayer L₁ h₁, ← hlayer L₂ h₂, heq]
  have hweight : ∀ L ∈ S_L, (∏ r : Fin (T + 1), ∏ j ∈ L r, p j) = (toTree L).weight p := by
    intro L hL
    have hval := (Finset.mem_filter.mp hL).2
    have h := buildSubtree_prod_weight scope p L (hstep L hL) T 0 (by omega)
    have h0 : (⟨0, by omega⟩ : Fin (T + 1)) = 0 := rfl
    rw [h0, hval.1, Finset.prod_singleton] at h
    rw [h]
    exact Finset.prod_congr rfl fun s _ ↦ by
      have hs : (⟨0 + s.1, by omega⟩ : Fin (T + 1)) = s := by ext; simp
      rw [hs]
  have hsub : S_L.image toTree ⊆ S_T := fun τ hτ ↦ by
    rcases Finset.mem_image.mp hτ with ⟨L, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, buildSubtree_root scope L T 0 (by omega) i₀,
      buildSubtree_isProper scope L T 0 (by omega) i₀⟩
  calc (∑ L ∈ S_L, ∏ r : Fin (T + 1), ∏ j ∈ L r, p j)
      = ∑ L ∈ S_L, (toTree L).weight p := Finset.sum_congr rfl hweight
    _ = ∑ τ ∈ S_L.image toTree, τ.weight p := (Finset.sum_image hinj).symm
    _ ≤ ∑ τ ∈ S_T, τ.weight p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦ WTree.weight_nonneg hp τ
    _ = witnessWeightRec scope p (T + 1) i₀ := sum_wtree_weight_eq_witnessWeightRec scope p T i₀

/-- **Probe layered witness-structure weight bound**: the total weight of all proper depth-`T`
probe witness layer sequences for `scopeE` is bounded above by
$\prod_{j \in \Gamma(E)} (1 + W_T(j))$. -/
theorem sum_properProbeLayers_weight_le (scopeE : Finset V) (scope : I → Finset V) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    ∀ (T : ℕ),
      (∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
          ∏ r : Fin T, ∏ j ∈ L r, p j) ≤
        ∏ j ∈ probeNbr scopeE scope, (1 + witnessWeightRec scope p T j)
  | 0 => by
      have huniq : Finset.univ.filter (IsProperProbeLayers scopeE scope (T := 0)) =
          {Fin.elim0} := by
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun r ↦ Fin.elim0 r, fun h ↦ h ▸
          ⟨fun h0 ↦ (Nat.not_lt_zero 0 h0).elim, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩⟩
      rw [huniq, Finset.sum_singleton]; simp
  | d + 1 => by
      classical
      let toForest : WitnessLayers I (d + 1) → (I → Option (WTree I (d + 1))) := fun L j ↦
        if j ∈ L 0 then some (buildSubtree scope L d 0 (by omega) j) else none
      let fWeight : (I → Option (WTree I (d + 1))) → ℝ := fun f ↦
        ∏ j : I, match f j with | none => 1 | some sub => sub.weight p
      let S_L := Finset.univ.filter (IsProperProbeLayers scopeE scope (T := d + 1))
      let S_F : Finset (I → Option (WTree I (d + 1))) :=
        Finset.univ.filter fun f ↦
          ∀ j sub, f j = some sub → j ∈ probeNbr scopeE scope ∧ sub.root = j ∧ sub.IsProper scope
      have hlayer : ∀ L ∈ S_L, ∀ s : Fin (d + 1),
          (Finset.univ.biUnion fun j : I ↦
            match toForest L j with | none => (∅ : Finset I) | some sub => sub.layer s) = L s := by
        intro L hL s
        have hval := (Finset.mem_filter.mp hL).2
        have hbi : (Finset.univ.biUnion fun j : I ↦
            match toForest L j with | none => (∅ : Finset I) | some sub => sub.layer s) =
            (L 0).biUnion fun j ↦ (buildSubtree scope L d 0 (by omega) j).layer s := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, toForest]
          constructor
          · rintro ⟨j, hx⟩
            split_ifs at hx with hj
            · exact ⟨j, hj, hx⟩
            · exact (Finset.notMem_empty x hx).elim
          · rintro ⟨j, hj, hx⟩
            exact ⟨j, by rw [ite_eq_left_iff.mpr fun hn ↦ (hn hj).elim]; exact hx⟩
        rw [hbi]
        have h := buildSubtree_biUnion_layer scope L hval.2.2 d 0 (by omega) s
        have h0 : (⟨0, by omega⟩ : Fin (d + 1)) = 0 := rfl
        have hs : (⟨0 + s.1, by omega⟩ : Fin (d + 1)) = s := by ext; simp
        rw [h0, hs] at h
        exact h
      have hinj : Set.InjOn toForest (S_L : Set (WitnessLayers I (d + 1))) :=
        fun L₁ h₁ L₂ h₂ heq ↦ funext fun s ↦ by rw [← hlayer L₁ h₁ s, ← hlayer L₂ h₂ s, heq]
      have hweight : ∀ L ∈ S_L,
          (∏ r : Fin (d + 1), ∏ j ∈ L r, p j) = fWeight (toForest L) := by
        intro L hL
        have hval := (Finset.mem_filter.mp hL).2
        have hprod : fWeight (toForest L) =
            ∏ j ∈ L 0, (buildSubtree scope L d 0 (by omega) j).weight p := by
          simp only [fWeight, toForest]
          have hterm : ∀ j : I,
              (match (if j ∈ L 0 then some (buildSubtree scope L d 0 (by omega) j) else none) with
              | none => (1 : ℝ) | some sub => sub.weight p) =
              if j ∈ L 0 then (buildSubtree scope L d 0 (by omega) j).weight p else 1 := fun j ↦ by
            split_ifs <;> rfl
          simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hprod]
        have h := buildSubtree_prod_weight scope p L hval.2.2 d 0 (by omega)
        have h0 : (⟨0, by omega⟩ : Fin (d + 1)) = 0 := rfl
        rw [h0] at h; rw [h]
        exact Finset.prod_congr rfl fun s _ ↦ by
          have hs : (⟨0 + s.1, by omega⟩ : Fin (d + 1)) = s := by ext; simp
          rw [hs]
      have hsub : S_L.image toForest ⊆ S_F := fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨L, hL, rfl⟩
        have hval := (Finset.mem_filter.mp hL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j sub hsub ↦ ?_⟩
        dsimp only [toForest] at hsub
        split_ifs at hsub with hj
        cases hsub
        exact ⟨hval.1 (Nat.succ_pos d) j hj, buildSubtree_root scope L d 0 (by omega) j,
          buildSubtree_isProper scope L d 0 (by omega) j⟩
      have hnonneg : ∀ f : I → Option (WTree I (d + 1)), 0 ≤ fWeight f := fun f ↦
        Finset.prod_nonneg fun j _ ↦ by
          cases f j with | none => exact zero_le_one | some sub => exact WTree.weight_nonneg hp sub
      calc (∑ L ∈ S_L, ∏ r : Fin (d + 1), ∏ j ∈ L r, p j)
          = ∑ L ∈ S_L, fWeight (toForest L) := Finset.sum_congr rfl hweight
        _ = ∑ f ∈ S_L.image toForest, fWeight f := (Finset.sum_image hinj).symm
        _ ≤ ∑ f ∈ S_F, fWeight f :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hnonneg f
        _ = ∏ j ∈ probeNbr scopeE scope,
              (1 + ∑ sub ∈ Finset.univ.filter
                (fun τ : WTree I (d + 1) ↦ τ.root = j ∧ τ.IsProper scope), sub.weight p) := by
              rw [Finset.sum_filter]
              exact (Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> rfl).trans
                (sum_forest_weight_eq scope p (probeNbr scopeE scope) d)
        _ = ∏ j ∈ probeNbr scopeE scope, (1 + witnessWeightRec scope p (d + 1) j) :=
              Finset.prod_congr rfl fun j _ ↦ by rw [sum_wtree_weight_eq_witnessWeightRec]

end LayerToTree

/-- Non-degenerate witness inhabiting proper witness trees, proper layered witness structures,
and positive recursive witness weights on two overlapping events over `Fin 2`. -/
theorem exists_nontrivial_witnessLayers_and_wtree :
    ∃ (scope : Fin 2 → Finset (Fin 2)) (p : Fin 2 → ℝ)
      (L : WitnessLayers (Fin 2) 2) (τ : WTree (Fin 2) 2),
      IsProperWitnessLayers scope (0 : Fin 2) L ∧
      τ.root = 0 ∧ τ.IsProper scope ∧ 0 < witnessWeightRec scope p 2 0 := by
  let scope : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let p : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 4
  let L : WitnessLayers (Fin 2) 2 := Fin.cases {0} (fun _ ↦ {1})
  let τ : WTree (Fin 2) 2 := WTree.mk 0 fun j ↦
    if j = 1 then some (WTree.mk 1 fun _ ↦ none) else none
  refine ⟨scope, p, L, τ, ?_, rfl, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro r i hi j hj hne
      refine Fin.cases (fun hi hj ↦ ?_) (fun _ hi hj ↦ ?_) r hi hj
      · simp only [L, Fin.cases_zero, Finset.mem_singleton] at hi hj
        exact (hne (hi.trans hj.symm)).elim
      · simp only [L, Fin.cases_succ, Finset.mem_singleton] at hi hj
        exact (hne (hi.trans hj.symm)).elim
    · intro r j hj
      fin_cases r
      simp only [L, Fin.cases_succ, Finset.mem_singleton] at hj
      subst hj
      refine ⟨0, by simp [L], ?_⟩
      rw [mem_inclNbr_iff]
      exact Or.inr (Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩)
  · rw [WTree.isProper_succ_iff]
    intro j sub hsub
    rw [WTree.children_mk] at hsub
    split_ifs at hsub with hj
    subst hj; cases hsub
    exact ⟨rfl, (mem_inclNbr_iff scope 0 1).mpr
      (Or.inr (Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩)), trivial⟩
  · have hpos : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
    rw [witnessWeightRec_succ]
    exact mul_pos (hpos 0) (Finset.prod_pos fun j _ ↦ by
      linarith [witnessWeightRec_nonneg scope (fun i ↦ le_of_lt (hpos i)) 1 j])

end ProbabilityTheory.MoserTardos
