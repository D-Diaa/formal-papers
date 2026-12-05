module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bundled Contraction IFS Carrier and Hutchinson--Barnsley Attractor

Finite contraction IFS carrier `Dynamics.ContractionIFS`, uniform contraction factor `maxRatio`,
similarity IFS predicate `Dynamics.IsSimilarityIFS`, and the Hutchinson--Barnsley unique compact
attractor and geometric convergence theorems. All proofs use standard Lean axioms only.

## Main declarations

- `Dynamics.ContractionIFS`, `Dynamics.ContractionIFS.maxRatio`,
  `Dynamics.ContractionIFS.hutchinsonOp`, `Dynamics.ContractionIFS.attractor`,
  `Dynamics.IsSimilarityIFS`
- `Dynamics.ContractionIFS.uniqueCompactAttractor`,
  `Dynamics.ContractionIFS.dist_iterate_hutchinsonOp_attractor_le`,
  `Dynamics.ContractionIFS.tendsto_iterate_hutchinsonOp`
-/

public section

namespace Dynamics

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

universe u v

/-! ### Section 1: Bundled Contraction IFS Carrier and Hutchinson Operator -/

section ContractionIFSDef

/-- Finite nonempty contracting IFS on a metric space `X`. -/
@[ext] structure ContractionIFS (ι : Type u) (X : Type v) [Fintype ι] [Nonempty ι]
    [MetricSpace X] where
  /-- Indexed family of contraction maps on `X`. -/
  map : ι → X → X
  /-- Nonnegative contraction ratio of each branch. -/
  ratio : ι → ℝ≥0
  /-- Strict contraction hypothesis `ratio i < 1`. -/
  ratio_lt_one : ∀ i : ι, ratio i < 1
  /-- Lipschitz witness for each branch map. -/
  lipschitzWith : ∀ i : ι, LipschitzWith (ratio i) (map i)

variable {ι : Type u} {X : Type v} [Fintype ι] [Nonempty ι] [MetricSpace X]

/-- Each branch ratio of a contraction IFS is strictly less than `1` as a real number. -/
theorem ContractionIFS.coe_ratio_lt_one (ifs : ContractionIFS ι X) (i : ι) :
    (ifs.ratio i : ℝ) < 1 := NNReal.coe_lt_one.mpr (ifs.ratio_lt_one i)

/-- Uniform maximum contraction ratio $\max_{i \in \iota} r_i$. -/
def ContractionIFS.maxRatio (ifs : ContractionIFS ι X) : ℝ≥0 :=
  Finset.univ.sup' Finset.univ_nonempty ifs.ratio

/-- Definitional unfolding of `ContractionIFS.maxRatio`. -/
@[simp] theorem ContractionIFS.maxRatio_def (ifs : ContractionIFS ι X) :
    ifs.maxRatio = Finset.univ.sup' Finset.univ_nonempty ifs.ratio := by rfl

/-- Every branch ratio is bounded above by `ContractionIFS.maxRatio`. -/
theorem ContractionIFS.ratio_le_maxRatio (ifs : ContractionIFS ι X) (i : ι) :
    ifs.ratio i ≤ ifs.maxRatio := Finset.le_sup' ifs.ratio (Finset.mem_univ i)

/-- The maximum contraction ratio of a finite contraction IFS is strictly less than `1`. -/
theorem ContractionIFS.maxRatio_lt_one (ifs : ContractionIFS ι X) : ifs.maxRatio < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ifs.ratio_lt_one i

/-- Every branch map is Lipschitz with constant `ContractionIFS.maxRatio`. -/
theorem ContractionIFS.lipschitzWith_maxRatio (ifs : ContractionIFS ι X) (i : ι) :
    LipschitzWith ifs.maxRatio (ifs.map i) := (ifs.lipschitzWith i).weaken (ifs.ratio_le_maxRatio i)

/-- Every branch map of a `ContractionIFS` is continuous. -/
theorem ContractionIFS.continuous (ifs : ContractionIFS ι X) (i : ι) : Continuous (ifs.map i) :=
  (ifs.lipschitzWith i).continuous

/-- Every branch map of a `ContractionIFS` is Borel measurable. -/
theorem ContractionIFS.measurable [MeasurableSpace X] [BorelSpace X]
    (ifs : ContractionIFS ι X) (i : ι) : Measurable (ifs.map i) := (ifs.continuous i).measurable

/-- A `ContractionIFS` is hyperbolic with uniform contraction factor `ifs.maxRatio`. -/
theorem ContractionIFS.isHyperbolicIFSWith (ifs : ContractionIFS ι X) :
    Dynamics.IsHyperbolicIFSWith ifs.maxRatio ifs.map :=
  ⟨ifs.maxRatio_lt_one, ifs.lipschitzWith_maxRatio⟩

/-- A `ContractionIFS` satisfies `Dynamics.IsHyperbolicIFS`. -/
theorem ContractionIFS.isHyperbolicIFS (ifs : ContractionIFS ι X) :
    Dynamics.IsHyperbolicIFS ifs.map := ifs.isHyperbolicIFSWith.isHyperbolicIFS

/-- Hutchinson hyperspace union operator $B \mapsto \bigcup_{i \in \iota} w_i(B)$. -/
def ContractionIFS.hutchinsonOp (ifs : ContractionIFS ι X)
    (B : TopologicalSpace.NonemptyCompacts X) : TopologicalSpace.NonemptyCompacts X :=
  Dynamics.hutchinsonOp ifs.map ifs.continuous B

/-- Definitional unfolding of `ContractionIFS.hutchinsonOp`. -/
@[simp] theorem ContractionIFS.hutchinsonOp_def (ifs : ContractionIFS ι X)
    (B : TopologicalSpace.NonemptyCompacts X) :
    ifs.hutchinsonOp B = Dynamics.hutchinsonOp ifs.map ifs.continuous B := by rfl

/-- Underlying set of `ContractionIFS.hutchinsonOp B`. -/
theorem ContractionIFS.coe_hutchinsonOp (ifs : ContractionIFS ι X)
    (B : TopologicalSpace.NonemptyCompacts X) :
    (ifs.hutchinsonOp B : Set X) = ⋃ i : ι, ifs.map i '' (B : Set X) :=
  Dynamics.coe_hutchinsonOp ifs.map ifs.continuous B

/-- Monotonicity of `ContractionIFS.hutchinsonOp` with respect to set inclusion. -/
theorem ContractionIFS.hutchinsonOp_mono (ifs : ContractionIFS ι X)
    {A B : TopologicalSpace.NonemptyCompacts X} (hAB : A ≤ B) :
    ifs.hutchinsonOp A ≤ ifs.hutchinsonOp B := Dynamics.hutchinsonOp_mono ifs.map ifs.continuous hAB

/-- `ContractionIFS.hutchinsonOp` is a strict contraction with constant `ifs.maxRatio`. -/
theorem ContractionIFS.contractingWith_hutchinsonOp (ifs : ContractionIFS ι X) :
    ContractingWith ifs.maxRatio ifs.hutchinsonOp := by
  have heq : ifs.hutchinsonOp = Dynamics.hutchinsonOp ifs.map ifs.continuous := rfl
  rw [heq]; exact Dynamics.contractingWith_hutchinsonOp ifs.isHyperbolicIFSWith

/-- Unique nonempty compact attractor of `ifs` on a nonempty complete metric space. -/
noncomputable def ContractionIFS.attractor [CompleteSpace X] [Nonempty X]
    (ifs : ContractionIFS ι X) : TopologicalSpace.NonemptyCompacts X :=
  ifs.isHyperbolicIFSWith.attractor

/-- Definitional unfolding of `ContractionIFS.attractor`. -/
@[simp] theorem ContractionIFS.attractor_def [CompleteSpace X] [Nonempty X]
    (ifs : ContractionIFS ι X) : ifs.attractor = ifs.isHyperbolicIFSWith.attractor := by rfl

/-- Factor independence: `ifs.attractor` agrees with any `IsHyperbolicIFSWith` attractor. -/
theorem ContractionIFS.attractor_eq_isHyperbolicIFSWith_attractor [CompleteSpace X] [Nonempty X]
    (ifs : ContractionIFS ι X) {r : ℝ≥0} (hr : Dynamics.IsHyperbolicIFSWith r ifs.map) :
    ifs.attractor = hr.attractor :=
  Dynamics.IsHyperbolicIFSWith.attractor_eq_attractor ifs.isHyperbolicIFSWith hr

/-- The attractor is a fixed point of `ContractionIFS.hutchinsonOp`. -/
theorem ContractionIFS.hutchinsonOp_attractor [CompleteSpace X] [Nonempty X]
    (ifs : ContractionIFS ι X) : ifs.hutchinsonOp ifs.attractor = ifs.attractor := by
  rw [ContractionIFS.attractor_def, ifs.isHyperbolicIFSWith.attractor_eq,
    ContractionIFS.hutchinsonOp_def]
  exact Dynamics.hutchinsonOp_attractor ifs.isHyperbolicIFS

/-- Self-similarity equation for the underlying compact set of `ContractionIFS.attractor`. -/
theorem ContractionIFS.iUnion_image_attractor [CompleteSpace X] [Nonempty X]
    (ifs : ContractionIFS ι X) :
    (⋃ i : ι, ifs.map i '' (ifs.attractor : Set X)) = (ifs.attractor : Set X) := by
  rw [ContractionIFS.attractor_def, ifs.isHyperbolicIFSWith.attractor_eq]
  exact Dynamics.iUnion_image_attractor ifs.isHyperbolicIFS

/-- Similarity IFS predicate: each branch is a contracting similarity with its assigned ratio. -/
def IsSimilarityIFS (ifs : ContractionIFS ι X) : Prop :=
  ∀ i : ι, Dynamics.IsContractingSimilarity (ifs.ratio i : ℝ) (ifs.map i)

/-- Definitional unfolding of `IsSimilarityIFS`. -/
theorem isSimilarityIFS_def (ifs : ContractionIFS ι X) :
    IsSimilarityIFS ifs =
      (∀ i : ι, Dynamics.IsContractingSimilarity (ifs.ratio i : ℝ) (ifs.map i)) := by rfl

/-- Logical characterization of `IsSimilarityIFS`. -/
@[simp] theorem isSimilarityIFS_iff {ifs : ContractionIFS ι X} :
    IsSimilarityIFS ifs ↔
      ∀ i : ι, Dynamics.IsContractingSimilarity (ifs.ratio i : ℝ) (ifs.map i) := Iff.rfl

/-- Each branch of a similarity IFS is a contracting similarity with its assigned ratio. -/
theorem IsSimilarityIFS.isContractingSimilarity {ifs : ContractionIFS ι X}
    (h : IsSimilarityIFS ifs) (i : ι) :
    Dynamics.IsContractingSimilarity (ifs.ratio i : ℝ) (ifs.map i) := h i

/-- Each branch ratio of a similarity IFS is strictly positive as a real number. -/
theorem IsSimilarityIFS.ratio_pos {ifs : ContractionIFS ι X} (h : IsSimilarityIFS ifs) (i : ι) :
    0 < (ifs.ratio i : ℝ) := (h i).pos

/-- Each branch ratio of a similarity IFS is strictly less than `1` as a real number. -/
theorem IsSimilarityIFS.ratio_lt_one {ifs : ContractionIFS ι X} (h : IsSimilarityIFS ifs)
    (i : ι) : (ifs.ratio i : ℝ) < 1 := (h.isContractingSimilarity i).lt_one

end ContractionIFSDef

/-! ### Section 2: Hutchinson--Barnsley Compact Attractor Theorem -/

section HutchinsonAttractor

variable {ι : Type u} {X : Type v} [Fintype ι] [Nonempty ι] [MetricSpace X]
  [CompleteSpace X] [Nonempty X]

/-- **Hutchinson--Barnsley Compact Attractor Theorem**: unique nonempty compact fixed point
satisfying $\bigcup_{i \in \iota} w_i(K) = K$. -/
theorem ContractionIFS.uniqueCompactAttractor (ifs : ContractionIFS ι X) :
    ∃! K : TopologicalSpace.NonemptyCompacts X,
      (⋃ i : ι, ifs.map i '' (K : Set X)) = (K : Set X) := by
  refine ⟨ifs.attractor, ifs.iUnion_image_attractor, fun K hK ↦ ?_⟩
  rw [ContractionIFS.attractor_def, ifs.isHyperbolicIFSWith.attractor_eq]
  exact Dynamics.eq_attractor_of_iUnion_image_eq ifs.isHyperbolicIFS hK

/-- Geometric Hausdorff convergence $d_{\mathrm{H}}(F^n(B_0), K) \le r_{\max}^n \,
d_{\mathrm{H}}(B_0, K)$. -/
theorem ContractionIFS.dist_iterate_hutchinsonOp_attractor_le (ifs : ContractionIFS ι X)
    (B₀ : TopologicalSpace.NonemptyCompacts X) (n : ℕ) :
    dist ((ifs.hutchinsonOp)^[n] B₀) ifs.attractor ≤
      (ifs.maxRatio : ℝ) ^ n * dist B₀ ifs.attractor := by
  have heq : ifs.hutchinsonOp = Dynamics.hutchinsonOp ifs.map ifs.continuous := rfl
  rw [heq, ContractionIFS.attractor_def]
  exact Dynamics.dist_iterate_hutchinsonOp_attractor_le ifs.isHyperbolicIFSWith B₀ n

/-- Topological Hausdorff convergence $F^n(B_0) \to K$ as $n \to \infty$. -/
theorem ContractionIFS.tendsto_iterate_hutchinsonOp (ifs : ContractionIFS ι X)
    (B₀ : TopologicalSpace.NonemptyCompacts X) :
    Tendsto (fun n ↦ (ifs.hutchinsonOp)^[n] B₀) atTop (𝓝 ifs.attractor) := by
  have heq : ifs.hutchinsonOp = Dynamics.hutchinsonOp ifs.map ifs.continuous := rfl
  rw [heq, ContractionIFS.attractor_def, ifs.isHyperbolicIFSWith.attractor_eq]
  exact Dynamics.tendsto_iterate_hutchinsonOp ifs.isHyperbolicIFS B₀

end HutchinsonAttractor

end Dynamics
