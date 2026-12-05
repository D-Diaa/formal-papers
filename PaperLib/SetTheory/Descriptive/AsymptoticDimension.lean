module

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.SetTheory.Descriptive.BorelGraph
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence

/-!
# Borel Extended Metrics, Power Graphs, Borel Asymptotic Dimension, and Hyperfiniteness

Large-scale Borel geometry of extended metrics and locally finite Borel graphs, working directly on
`Setoid X`, `Setoid.IsBorel`, `Setoid.IsFiniteBorel`, `Setoid.IsHyperfiniteBorel`, and
`SimpleGraph.IsHyperfiniteBorelGraph`:

1. **Borel and countable Borel extended metrics (`Descriptive`, `SimpleGraph`)**:
   `Descriptive.IsBorelExtendedMetric`, `Descriptive.FiniteDistRel`, canonical finite-distance
   setoid `Descriptive.finiteDistSetoid : Setoid X`, `Descriptive.IsCountableBorelExtendedMetric`,
   closed balls `Descriptive.rhoBall`, graph path extended metric `SimpleGraph.pathEDist`, and
   `k`-th power graphs `SimpleGraph.powerGraph` (preserving bounded degree and Borelness).
2. **Borel asymptotic dimension and coarse transfer (`Descriptive`, `SimpleGraph`)**:
   equivalence-class collections `Descriptive.classesMeeting` and `Descriptive.MeetsAtMostClasses`,
   metric and graph asymptotic dimension `Descriptive.HasBorelAsymptoticDimLe`,
   `Descriptive.HasFiniteBorelAsymptoticDim`, `SimpleGraph.HasBorelAsymptoticDimLe`, and
   `SimpleGraph.HasFiniteBorelAsymptoticDim`, `ℝ≥0` and `ℕ` radius characterizations, the
   bounded-diameter `0`-dimensional criterion, and coarse transfer of Borel asymptotic dimension.
3. **Zero-dimensional hyperfiniteness and `[Nontrivial]` witnesses on `ℤ`**:
   hyperfiniteness (`Setoid.IsHyperfiniteBorel`) of locally finite Borel extended metrics of Borel
   asymptotic dimension `0`, finite Borel connectedness and `SimpleGraph.IsHyperfiniteBorelGraph`
   for locally finite Borel graphs with `HasBorelAsymptoticDimLe 0` and their increasing unions
   `⨆ n : ℕ, G n`, and concrete `0`- and `1`-dimensional witnesses on `ℤ`
   (`intSingleEdgeGraph` and `intStepGraph`).

## Main declarations

- `Descriptive.IsBorelExtendedMetric`, `Descriptive.FiniteDistRel`,
  `Descriptive.finiteDistSetoid`, `Descriptive.IsCountableBorelExtendedMetric`,
  `Descriptive.rhoBall`: Borel and countable Borel extended metrics, `E_ρ : Setoid X`, and balls.
- `SimpleGraph.pathEDist`, `SimpleGraph.powerGraph`,
  `SimpleGraph.isBorelExtendedMetric_pathEDist_of_measurableSet_edist_le`,
  `SimpleGraph.IsLocallyFiniteBorelGraph.isCountableBorelExtendedMetric_pathEDist`,
  `SimpleGraph.isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree`,
  `SimpleGraph.HasBoundedDegree.powerGraph`, `SimpleGraph.IsBorelGraph.powerGraph`: graph path
  extended metrics and power graphs.
- `Descriptive.classesMeeting`, `Descriptive.MeetsAtMostClasses`,
  `Descriptive.HasBorelAsymptoticDimLe`, `Descriptive.HasFiniteBorelAsymptoticDim`,
  `SimpleGraph.HasBorelAsymptoticDimLe`, `SimpleGraph.HasFiniteBorelAsymptoticDim`,
  `Descriptive.hasBorelAsymptoticDimLe_zero_of_bounded_finiteDistRel`,
  `Descriptive.hasBorelAsymptoticDimLe_of_coarseTransfer`,
  `Descriptive.hasFiniteBorelAsymptoticDim_of_coarseTransfer`: Borel asymptotic dimension and coarse
  transfer.
- `Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe_zero`,
  `SimpleGraph.HasBorelAsymptoticDimLe.isFiniteBorel_reachableSetoid`,
  `SimpleGraph.HasBorelAsymptoticDimLe.isHyperfiniteBorelGraph_of_zero`,
  `SimpleGraph.isBorelGraph_iSup`, `SimpleGraph.reachable_iSup_iff_exists_of_monotone`,
  `SimpleGraph.isHyperfiniteBorelGraph_iSup_of_hasBorelAsymptoticDimLe_zero`: zero-dimensional
  hyperfiniteness for locally finite Borel extended metrics, graphs, and increasing unions.
- `Descriptive.intStepGraph`, `Descriptive.hasBorelAsymptoticDimLe_zero_intSingleEdgeGraph`,
  `Descriptive.hasBorelAsymptoticDimLe_one_intStepGraph`,
  `Descriptive.not_hasBorelAsymptoticDimLe_zero_intStepGraph`,
  `Descriptive.isHyperfiniteBorelGraph_intStepGraph`: `[Nontrivial]` `0`- and `1`-dimensional
  witnesses on `ℤ`.
-/

@[expose] public section

open ENNReal Function MeasureTheory NNReal Set

namespace Descriptive
section BorelExtendedMetrics

variable {X : Type*}

/-- On a measurable space `X`, `ρ : X → X → ℝ≥0∞` is a **Borel extended metric**
(`Descriptive.IsBorelExtendedMetric ρ`) if `ρ x x = 0`, `ρ` is symmetric, `ρ` satisfies the triangle
inequality, and `{p : X × X | ρ p.1 p.2 ≤ r}` is measurable for every `r : ℝ≥0∞`. -/
def IsBorelExtendedMetric [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) : Prop :=
  (∀ x : X, ρ x x = 0) ∧
    (∀ x y : X, ρ x y = ρ y x) ∧
    (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z) ∧
    ∀ r : ℝ≥0∞, MeasurableSet {p : X × X | ρ p.1 p.2 ≤ r}

lemma isBorelExtendedMetric_def [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) :
    IsBorelExtendedMetric ρ =
      ((∀ x : X, ρ x x = 0) ∧ (∀ x y : X, ρ x y = ρ y x) ∧
        (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z) ∧
        ∀ r : ℝ≥0∞, MeasurableSet {p : X × X | ρ p.1 p.2 ≤ r}) := rfl

@[simp, grind =]
lemma isBorelExtendedMetric_iff [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} :
    IsBorelExtendedMetric ρ ↔
      (∀ x : X, ρ x x = 0) ∧
        (∀ x y : X, ρ x y = ρ y x) ∧
        (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z) ∧
        ∀ r : ℝ≥0∞, MeasurableSet {p : X × X | ρ p.1 p.2 ≤ r} := Iff.rfl

lemma IsBorelExtendedMetric.self [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) (x : X) : ρ x x = 0 := hρ.1 x

lemma IsBorelExtendedMetric.comm [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) (x y : X) : ρ x y = ρ y x := hρ.2.1 x y

lemma IsBorelExtendedMetric.triangle [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) (x y z : X) : ρ x z ≤ ρ x y + ρ y z := hρ.2.2.1 x y z

lemma IsBorelExtendedMetric.measurableSet_le [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) (r : ℝ≥0∞) :
    MeasurableSet {p : X × X | ρ p.1 p.2 ≤ r} := hρ.2.2.2 r

/-- The **finite-distance relation** `E_ρ` (`Descriptive.FiniteDistRel ρ`) of `ρ : X → X → ℝ≥0∞`,
holding iff `ρ x y < ⊤`. -/
def FiniteDistRel (ρ : X → X → ℝ≥0∞) (x y : X) : Prop := ρ x y < ⊤

lemma finiteDistRel_def (ρ : X → X → ℝ≥0∞) (x y : X) : FiniteDistRel ρ x y = (ρ x y < ⊤) := rfl

@[simp, grind =]
lemma finiteDistRel_iff {ρ : X → X → ℝ≥0∞} {x y : X} : FiniteDistRel ρ x y ↔ ρ x y < ⊤ := Iff.rfl

/-- For a Borel extended metric `ρ`, `FiniteDistRel ρ` is an equivalence relation on `X`. -/
lemma IsBorelExtendedMetric.equivalence_finiteDistRel [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) : Equivalence (FiniteDistRel ρ) where
  refl x := by simp [FiniteDistRel, hρ.self]
  symm hxy := by simp only [FiniteDistRel] at hxy ⊢; rwa [hρ.comm]
  trans hxy hyz := lt_of_le_of_lt (hρ.triangle _ _ _) (ENNReal.add_lt_top.mpr ⟨hxy, hyz⟩)

/-- Canonical `Setoid X` (`Descriptive.finiteDistSetoid hρ`) of finite `ρ`-distance for a Borel
extended metric `hρ : IsBorelExtendedMetric ρ`. -/
def finiteDistSetoid [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) :
    Setoid X where
  r := FiniteDistRel ρ
  iseqv := hρ.equivalence_finiteDistRel

/-- Dot-notation alias for `Descriptive.finiteDistSetoid`. -/
abbrev IsBorelExtendedMetric.finiteDistSetoid [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) : Setoid X :=
  Descriptive.finiteDistSetoid hρ

lemma finiteDistSetoid_def [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) :
    finiteDistSetoid hρ = ⟨FiniteDistRel ρ, hρ.equivalence_finiteDistRel⟩ := rfl

@[simp]
lemma finiteDistSetoid_rel [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    {x y : X} : finiteDistSetoid hρ x y ↔ ρ x y < ⊤ := Iff.rfl

/-- For a Borel extended metric `ρ`, the graph of `FiniteDistRel ρ` is measurable in `X × X`. -/
lemma IsBorelExtendedMetric.measurableSet_finiteDistRel [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) : MeasurableSet {p : X × X | FiniteDistRel ρ p.1 p.2} := by
  have h_eq : {p : X × X | FiniteDistRel ρ p.1 p.2} =
      ⋃ n : ℕ, {p : X × X | ρ p.1 p.2 ≤ (n : ℝ≥0∞)} := by
    ext ⟨x, y⟩
    simp only [FiniteDistRel, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (natCast_lt_top n)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ x y).toNNReal
    refine ⟨n, ?_⟩
    calc ρ x y = ((ρ x y).toNNReal : ℝ≥0∞) := (coe_toNNReal hlt.ne).symm
      _ ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
  rw [h_eq]
  exact MeasurableSet.iUnion fun n ↦ hρ.measurableSet_le (n : ℝ≥0∞)

/-- For any Borel extended metric `hρ`, `finiteDistSetoid hρ` is a Borel equivalence relation
(`Setoid.IsBorel`). -/
theorem IsBorelExtendedMetric.isBorel_finiteDistSetoid [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) : (finiteDistSetoid hρ).IsBorel :=
  Setoid.isBorel_iff.mpr hρ.measurableSet_finiteDistRel

/-- A Borel extended metric `ρ` is a **countable Borel extended metric**
(`Descriptive.IsCountableBorelExtendedMetric ρ`) if every `FiniteDistRel ρ`-class is countable. -/
def IsCountableBorelExtendedMetric [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) : Prop :=
  IsBorelExtendedMetric ρ ∧ ∀ x : X, {y : X | FiniteDistRel ρ x y}.Countable

lemma isCountableBorelExtendedMetric_def [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) :
    IsCountableBorelExtendedMetric ρ =
      (IsBorelExtendedMetric ρ ∧ ∀ x : X, {y : X | FiniteDistRel ρ x y}.Countable) := rfl

@[simp, grind =]
lemma isCountableBorelExtendedMetric_iff [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} :
    IsCountableBorelExtendedMetric ρ ↔
      ((∀ x : X, ρ x x = 0) ∧ (∀ x y : X, ρ x y = ρ y x) ∧
        (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z) ∧
        ∀ r : ℝ≥0∞, MeasurableSet {p : X × X | ρ p.1 p.2 ≤ r}) ∧
        ∀ x : X, {y : X | ρ x y < ⊤}.Countable := by
  simp [IsCountableBorelExtendedMetric]

lemma IsCountableBorelExtendedMetric.isBorelExtendedMetric [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsCountableBorelExtendedMetric ρ) : IsBorelExtendedMetric ρ := hρ.1

/-- For any countable Borel extended metric `hρ`, `finiteDistSetoid hρ.isBorelExtendedMetric` is a
countable Borel equivalence relation (`Setoid.IsCountableBorel`). -/
theorem IsCountableBorelExtendedMetric.isCountableBorel_finiteDistSetoid [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsCountableBorelExtendedMetric ρ) :
    (finiteDistSetoid hρ.isBorelExtendedMetric).IsCountableBorel :=
  (Setoid.isCountableBorel_iff _).mpr ⟨hρ.1.isBorel_finiteDistSetoid, hρ.2⟩

/-- Closed `ρ`-ball `B_ρ(x, r) = {y : X | ρ x y ≤ r}` (`Descriptive.rhoBall ρ x r`). -/
def rhoBall (ρ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X := {y : X | ρ x y ≤ r}

lemma rhoBall_def (ρ : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    rhoBall ρ x r = {y : X | ρ x y ≤ r} := rfl

@[simp, grind =]
lemma mem_rhoBall_iff {ρ : X → X → ℝ≥0∞} {x y : X} {r : ℝ≥0∞} :
    y ∈ rhoBall ρ x r ↔ ρ x y ≤ r := Iff.rfl

lemma self_mem_rhoBall {ρ : X → X → ℝ≥0∞} {x : X} (hx : ρ x x = 0) (r : ℝ≥0∞) :
    x ∈ rhoBall ρ x r := by simp [rhoBall, hx]

lemma rhoBall_mono {ρ : X → X → ℝ≥0∞} (x : X) {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    rhoBall ρ x r₁ ⊆ rhoBall ρ x r₂ :=
  fun _ hy ↦ hy.trans hr

lemma IsBorelExtendedMetric.measurableSet_rhoBall [MeasurableSpace X] {ρ : X → X → ℝ≥0∞}
    (hρ : IsBorelExtendedMetric ρ) (x : X) (r : ℝ≥0∞) : MeasurableSet (rhoBall ρ x r) :=
  (hρ.measurableSet_le r).preimage (measurable_const.prodMk measurable_id)
end BorelExtendedMetrics
end Descriptive

namespace SimpleGraph
section PathEDistAndPowerGraphs

open Descriptive

variable {X : Type*}

/-- The **path extended metric** `G.pathEDist : X → X → ℝ≥0∞` coercing `G.edist x y : ℕ∞`. -/
noncomputable def pathEDist (G : SimpleGraph X) (x y : X) : ℝ≥0∞ := (G.edist x y : ℝ≥0∞)

@[simp, grind =]
lemma pathEDist_apply (G : SimpleGraph X) (x y : X) : G.pathEDist x y = (G.edist x y : ℝ≥0∞) := rfl

lemma pathEDist_self (G : SimpleGraph X) (x : X) : G.pathEDist x x = 0 := by simp [pathEDist]

lemma pathEDist_comm (G : SimpleGraph X) (x y : X) : G.pathEDist x y = G.pathEDist y x := by
  simp [pathEDist, G.edist_comm]

lemma pathEDist_triangle (G : SimpleGraph X) (x y z : X) :
    G.pathEDist x z ≤ G.pathEDist x y + G.pathEDist y z := by
  simp only [pathEDist, ← ENat.toENNReal_add, ENat.toENNReal_le]
  exact G.edist_triangle

lemma finiteDistRel_pathEDist_iff (G : SimpleGraph X) (x y : X) :
    FiniteDistRel G.pathEDist x y ↔ G.Reachable x y := by
  rw [finiteDistRel_iff, pathEDist_apply, lt_top_iff_ne_top,
    ← ENat.toENNReal_top, Ne, ENat.toENNReal_inj, ← ne_eq, G.edist_ne_top_iff_reachable]

lemma finiteDistRel_pathEDist_eq (G : SimpleGraph X) :
    FiniteDistRel G.pathEDist = G.Reachable := by
  ext x y; exact G.finiteDistRel_pathEDist_iff x y

lemma edist_le_add_one_iff (G : SimpleGraph X) (x y : X) (k : ℕ) :
    G.edist x y ≤ (k + 1 : ℕ) ↔
      G.edist x y ≤ (k : ℕ) ∨ ∃ z : X, G.Adj x z ∧ G.edist z y ≤ (k : ℕ) := by
  rw [show ((k + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) from rfl,
    G.edist_le_add_one_iff_exists_mem_insert_neighborSet]
  simp only [mem_insert_iff, mem_neighborSet]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦
      hz.elim (fun hzx ↦ Or.inl (hzx ▸ hzy)) (fun hadj ↦ Or.inr ⟨z, hadj, hzy⟩),
    fun h ↦ h.elim (fun hxy ↦ ⟨x, Or.inl rfl, hxy⟩) fun ⟨z, hadj, hzy⟩ ↦ ⟨z, Or.inr hadj, hzy⟩⟩

lemma HasBoundedDegree.finite_edist_le_nat {G : SimpleGraph X} {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (k : ℕ) (x : X) : {y : X | G.edist x y ≤ (k : ℕ)}.Finite :=
  G.finite_edist_le_of_finite_neighborSet hΔ.finite_neighborSet k x

/-- If `{p : X × X | G.edist p.1 p.2 ≤ k}` is measurable for all `k : ℕ`, then `G.pathEDist` is a
Borel extended metric. -/
theorem isBorelExtendedMetric_pathEDist_of_measurableSet_edist_le [MeasurableSpace X]
    {G : SimpleGraph X}
    (hmeas : ∀ k : ℕ, MeasurableSet {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)}) :
    IsBorelExtendedMetric G.pathEDist := by
  refine ⟨G.pathEDist_self, G.pathEDist_comm, G.pathEDist_triangle, fun r ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : r ≤ ⊤) with rfl | hr
  · have h_univ : {p : X × X | G.pathEDist p.1 p.2 ≤ ⊤} = univ := by ext p; simp
    exact h_univ ▸ MeasurableSet.univ
  · have h_eq : {p : X × X | G.pathEDist p.1 p.2 ≤ r} =
        ⋃ (k : ℕ) (_ : (k : ℝ≥0∞) ≤ r), {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} := by
      ext ⟨x, y⟩
      simp only [pathEDist_apply, mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hle ↦ ?_, fun ⟨k, hkr, hk⟩ ↦ (ENat.toENNReal_le.mpr hk).trans hkr⟩
      cases hed : G.edist x y with
      | top => rw [hed, ENat.toENNReal_top] at hle; exact absurd hle (not_le_of_gt hr)
      | coe k => rw [hed, ENat.toENNReal_coe] at hle; exact ⟨k, hle, le_rfl⟩
    rw [h_eq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hmeas k

/-- For any locally finite Borel graph `G` on a standard Borel space `X`, `G.pathEDist` is a
countable Borel extended metric. -/
theorem IsLocallyFiniteBorelGraph.isCountableBorelExtendedMetric_pathEDist
    [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) : IsCountableBorelExtendedMetric G.pathEDist := by
  refine ⟨G.isBorelExtendedMetric_pathEDist_of_measurableSet_edist_le hG.measurableSet_edist_le_nat,
    fun x ↦ ?_⟩
  rw [G.finiteDistRel_pathEDist_eq]
  exact hG.isCountableBorel_reachableSetoid.countable_equivClass x

/-- For any Borel graph `G` of bounded degree `Δ` on a standard Borel space `X`, `G.pathEDist` is a
countable Borel extended metric. -/
theorem isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree
    [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X} {Δ : ℕ}
    (hB : G.IsBorelGraph) (hΔ : G.HasBoundedDegree Δ) :
    IsCountableBorelExtendedMetric G.pathEDist :=
  (hB.isLocallyFiniteBorelGraph_of_hasBoundedDegree hΔ).isCountableBorelExtendedMetric_pathEDist

/-- The `finiteDistSetoid` of `G.pathEDist` coincides with `G.reachableSetoid`. -/
lemma finiteDistSetoid_pathEDist_eq [MeasurableSpace X] {G : SimpleGraph X}
    (hρ : IsBorelExtendedMetric G.pathEDist) :
    finiteDistSetoid hρ = G.reachableSetoid := by
  ext x y
  exact G.finiteDistRel_pathEDist_iff x y

/-- The **`k`-th power graph** `G.powerGraph k` (`G_{≤ k}`), with `x ≠ y ∧ G.edist x y ≤ k`. -/
def powerGraph (G : SimpleGraph X) (k : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ G.edist x y ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [G.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma powerGraph_def (G : SimpleGraph X) (k : ℕ) (x y : X) :
    (G.powerGraph k).Adj x y = (x ≠ y ∧ G.edist x y ≤ k) := rfl

@[simp, grind =]
lemma powerGraph_adj {G : SimpleGraph X} {k : ℕ} {x y : X} :
    (G.powerGraph k).Adj x y ↔ x ≠ y ∧ G.edist x y ≤ k := Iff.rfl

/-- If `G.HasBoundedDegree Δ`, then `(G.powerGraph k).HasBoundedDegree ((Δ + 1) ^ k)`. -/
theorem HasBoundedDegree.powerGraph {G : SimpleGraph X} {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (k : ℕ) :
    (G.powerGraph k).HasBoundedDegree ((Δ + 1) ^ k) := by
  rw [hasBoundedDegree_iff]
  intro x
  have hsub : (G.powerGraph k).neighborSet x ⊆
      verticalSection {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} x := fun _ hy ↦ hy.2
  exact (encard_le_encard hsub).trans
    (G.encard_verticalSection_edist_le_pow hΔ.encard_neighborSet_le k x)

/-- If `G` is a locally finite Borel graph on a standard Borel space `X`, then `G.powerGraph k` is a
locally finite Borel graph. -/
theorem IsLocallyFiniteBorelGraph.powerGraph [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} (hG : G.IsLocallyFiniteBorelGraph) (k : ℕ) :
    (G.powerGraph k).IsLocallyFiniteBorelGraph := by
  refine ⟨?_, fun x ↦ (G.finite_edist_le_of_finite_neighborSet hG.finite_neighborSet k x).subset
    fun _ hy ↦ hy.2⟩
  rw [isBorelGraph_iff]
  have h_eq : {p : X × X | (G.powerGraph k).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩ {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} := by
    ext p; simp [powerGraph_adj]
  rw [h_eq]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter
    (hG.measurableSet_edist_le_nat k)

/-- If `G` is a Borel graph of bounded degree `Δ` on `X`, then `G.powerGraph k` is Borel. -/
theorem IsBorelGraph.powerGraph [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} {Δ : ℕ} (hB : G.IsBorelGraph) (hΔ : G.HasBoundedDegree Δ) (k : ℕ) :
    (G.powerGraph k).IsBorelGraph :=
  ((hB.isLocallyFiniteBorelGraph_of_hasBoundedDegree hΔ).powerGraph k).isBorelGraph
end PathEDistAndPowerGraphs
end SimpleGraph

namespace Descriptive
section BorelAsymptoticDimension

variable {X : Type*}

/-- Collection `Descriptive.classesMeeting F S` of `F`-classes `{{z : X | F y z} | y ∈ S}` of points
`y ∈ S`. -/
def classesMeeting (F : X → X → Prop) (S : Set X) : Set (Set X) :=
  (fun y : X ↦ {z : X | F y z}) '' S

lemma classesMeeting_def (F : X → X → Prop) (S : Set X) :
    classesMeeting F S = (fun y : X ↦ {z : X | F y z}) '' S := rfl

@[simp, grind =]
lemma mem_classesMeeting_iff {F : X → X → Prop} {S : Set X} {C : Set X} :
    C ∈ classesMeeting F S ↔ ∃ y ∈ S, {z : X | F y z} = C := Iff.rfl

/-- `S ⊆ X` **meets at most `m` many `F`-classes** (`Descriptive.MeetsAtMostClasses F S m`) if
`(classesMeeting F S).encard ≤ m`. -/
def MeetsAtMostClasses (F : X → X → Prop) (S : Set X) (m : ℕ) : Prop :=
  (classesMeeting F S).encard ≤ m

lemma meetsAtMostClasses_def (F : X → X → Prop) (S : Set X) (m : ℕ) :
    MeetsAtMostClasses F S m = ((classesMeeting F S).encard ≤ m) := rfl

@[simp, grind =]
lemma meetsAtMostClasses_iff {F : X → X → Prop} {S : Set X} {m : ℕ} :
    MeetsAtMostClasses F S m ↔ (classesMeeting F S).encard ≤ m := Iff.rfl

lemma meetsAtMostClasses_iff_finite_and_ncard_le {F : X → X → Prop} {S : Set X} {m : ℕ} :
    MeetsAtMostClasses F S m ↔
      (classesMeeting F S).Finite ∧ (classesMeeting F S).ncard ≤ m := by
  rw [meetsAtMostClasses_iff, encard_le_coe_iff_finite_ncard_le]

lemma MeetsAtMostClasses.subset {F : X → X → Prop} {S₁ S₂ : Set X} {m : ℕ}
    (hsub : S₁ ⊆ S₂) (h : MeetsAtMostClasses F S₂ m) : MeetsAtMostClasses F S₁ m :=
  (encard_le_encard (image_mono hsub)).trans h

lemma MeetsAtMostClasses.mono {F : X → X → Prop} {S : Set X} {m₁ m₂ : ℕ}
    (h : MeetsAtMostClasses F S m₁) (hm : m₁ ≤ m₂) : MeetsAtMostClasses F S m₂ :=
  h.trans (Nat.cast_le.mpr hm)

/-- For an equivalence relation `F`, two equivalence classes coincide iff their representatives are
`F`-related. -/
lemma equivClass_eq_iff {F : X → X → Prop} (hF : Equivalence F) {x y : X} :
    {z : X | F x z} = {z : X | F y z} ↔ F x y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ Set.ext fun _ ↦
    ⟨fun hxz ↦ hF.trans (hF.symm hxy) hxz, hF.trans hxy⟩⟩
  have hy : y ∈ {z : X | F y z} := hF.refl y
  rwa [← h] at hy

/-- If `F` is an equivalence relation and `MeetsAtMostClasses F S 1`, then any `x, y ∈ S` are
`F`-related. -/
lemma MeetsAtMostClasses.rel_of_le_one {F : X → X → Prop} (hF : Equivalence F)
    {S : Set X} (h : MeetsAtMostClasses F S 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : F x y := by
  rw [meetsAtMostClasses_iff_finite_and_ncard_le] at h
  have hsub : ({({z : X | F x z}), ({z : X | F y z})} : Set (Set X)) ⊆ classesMeeting F S := by
    rintro C (rfl | rfl)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
  have hle := (ncard_le_ncard hsub h.1).trans h.2
  by_contra hnot
  have hne : {z : X | F x z} ≠ {z : X | F y z} := fun heq ↦ hnot ((equivClass_eq_iff hF).mp heq)
  rw [ncard_pair hne] at hle; omega

/-- Two-level equivalence-class refinement: if `S` meets at most `M` `E`-classes and every `E`-slice
of `S` meets at most `k` `F`-classes, then `S` meets at most `M * k` `F`-classes. -/
lemma MeetsAtMostClasses.mul_of_inter {E F : X → X → Prop} (hE : Equivalence E)
    {S : Set X} {M k : ℕ} (hM : MeetsAtMostClasses E S M)
    (hk : ∀ y ∈ S, MeetsAtMostClasses F {z : X | z ∈ S ∧ E y z} k) :
    MeetsAtMostClasses F S (M * k) := by
  classical
  rw [meetsAtMostClasses_iff_finite_and_ncard_le] at hM
  have hfin_slice : ∀ C ∈ classesMeeting E S, (classesMeeting F (S ∩ C)).Finite := by
    rintro _ ⟨y, hyS, rfl⟩
    exact (meetsAtMostClasses_iff_finite_and_ncard_le.mp (hk y hyS)).1
  have hcard_slice : ∀ C ∈ classesMeeting E S, (classesMeeting F (S ∩ C)).ncard ≤ k := by
    rintro _ ⟨y, hyS, rfl⟩
    exact (meetsAtMostClasses_iff_finite_and_ncard_le.mp (hk y hyS)).2
  let T : Finset (Set X) := hM.1.toFinset
  let U : Finset (Set X) := T.biUnion fun C ↦
    if hC : C ∈ classesMeeting E S then (hfin_slice C hC).toFinset else ∅
  have hsub : classesMeeting F S ⊆ (U : Set (Set X)) := by
    rintro _ ⟨z, hzS, rfl⟩
    have hCz : {w : X | E z w} ∈ classesMeeting E S := ⟨z, hzS, rfl⟩
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, T, Set.Finite.mem_toFinset]
    refine ⟨{w : X | E z w}, hCz, ?_⟩
    rw [dite_eq_left hCz, Set.Finite.mem_toFinset]
    exact ⟨z, ⟨hzS, hE.refl z⟩, rfl⟩
  rw [meetsAtMostClasses_iff]
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast]
  have hT_card : T.card ≤ M := by rw [← Set.ncard_eq_toFinset_card _ hM.1]; exact hM.2
  calc U.card ≤ ∑ C ∈ T,
        (if hC : C ∈ classesMeeting E S then (hfin_slice C hC).toFinset else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ T, k := Finset.sum_le_sum fun C hCT ↦ by
        have hC : C ∈ classesMeeting E S := hM.1.mem_toFinset.mp hCT
        rw [dite_eq_left hC, ← Set.ncard_eq_toFinset_card _ (hfin_slice C hC)]
        exact hcard_slice C hC
    _ = T.card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * k := Nat.mul_le_mul_right k hT_card

/-- Space `(X, ρ)` has **Borel asymptotic dimension at most `n`**
(`Descriptive.HasBorelAsymptoticDimLe ρ n`) if for every finite `r < ⊤` there exist a Borel
equivalence relation `F : Setoid X` and finite `D < ⊤` with `F x y → ρ x y ≤ D` such that every
`rhoBall ρ x r` meets at most `n + 1` `F`-classes. -/
def HasBorelAsymptoticDimLe [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) (n : ℕ) : Prop :=
  ∀ r : ℝ≥0∞, r < ⊤ →
    ∃ F : Setoid X, F.IsBorel ∧
      ∃ D : ℝ≥0∞, D < ⊤ ∧
        (∀ ⦃x y : X⦄, F x y → ρ x y ≤ D) ∧
        ∀ x : X, MeetsAtMostClasses F (rhoBall ρ x r) (n + 1)

lemma hasBorelAsymptoticDimLe_def [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) (n : ℕ) :
    HasBorelAsymptoticDimLe ρ n =
      ∀ r : ℝ≥0∞, r < ⊤ →
        ∃ F : Setoid X, F.IsBorel ∧
          ∃ D : ℝ≥0∞, D < ⊤ ∧
            (∀ ⦃x y : X⦄, F x y → ρ x y ≤ D) ∧
            ∀ x : X, MeetsAtMostClasses F (rhoBall ρ x r) (n + 1) := rfl

@[simp, grind =]
lemma hasBorelAsymptoticDimLe_iff [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} {n : ℕ} :
    HasBorelAsymptoticDimLe ρ n ↔
      ∀ r : ℝ≥0∞, r < ⊤ →
        ∃ F : Setoid X, F.IsBorel ∧
          ∃ D : ℝ≥0∞, D < ⊤ ∧
            (∀ ⦃x y : X⦄, F x y → ρ x y ≤ D) ∧
            ∀ x : X, MeetsAtMostClasses F (rhoBall ρ x r) (n + 1) := Iff.rfl

/-- Positive `ℝ≥0`-radius characterization of `HasBorelAsymptoticDimLe ρ n`. -/
theorem hasBorelAsymptoticDimLe_iff_nnreal [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} {n : ℕ} :
    HasBorelAsymptoticDimLe ρ n ↔
      ∀ r : ℝ≥0, 0 < r →
        ∃ F : Setoid X, F.IsBorel ∧
          ∃ D : ℝ≥0, (∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) ∧
            ∀ x : X, MeetsAtMostClasses F (rhoBall ρ x (r : ℝ≥0∞)) (n + 1) := by
  refine ⟨fun h r _ ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨F, hF, D, hD, hdiam, hball⟩ := h (r : ℝ≥0∞) coe_lt_top
    refine ⟨F, hF, D.toNNReal, fun x y hxy ↦ ?_, hball⟩
    rw [coe_toNNReal hD.ne]; exact hdiam hxy
  · let r' : ℝ≥0 := max 1 r.toNNReal
    have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one (le_max_left 1 r.toNNReal)
    obtain ⟨F, hF, D, hdiam, hball⟩ := h r' hr'_pos
    have hr_le : r ≤ (r' : ℝ≥0∞) := by
      calc r = (r.toNNReal : ℝ≥0∞) := (coe_toNNReal hr.ne).symm
        _ ≤ (r' : ℝ≥0∞) := coe_le_coe.mpr (le_max_right 1 r.toNNReal)
    exact ⟨F, hF, (D : ℝ≥0∞), coe_lt_top, hdiam, fun x ↦ (hball x).subset (rhoBall_mono x hr_le)⟩

/-- Natural-number radius and diameter characterization of `HasBorelAsymptoticDimLe ρ n`. -/
theorem hasBorelAsymptoticDimLe_iff_nat [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} {n : ℕ} :
    HasBorelAsymptoticDimLe ρ n ↔
      ∀ k : ℕ,
        ∃ F : Setoid X, F.IsBorel ∧
          ∃ D : ℕ, (∀ ⦃x y : X⦄, F x y → ρ x y ≤ (D : ℝ≥0∞)) ∧
            ∀ x : X, MeetsAtMostClasses F (rhoBall ρ x (k : ℝ≥0∞)) (n + 1) := by
  refine ⟨fun h k ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨F, hF, D, hD, hdiam, hball⟩ := h (k : ℝ≥0∞) (natCast_lt_top k)
    obtain ⟨m, hm⟩ := exists_nat_gt D.toNNReal
    refine ⟨F, hF, m, fun x y hxy ↦ ?_, hball⟩
    calc ρ x y ≤ D := hdiam hxy
      _ = (D.toNNReal : ℝ≥0∞) := (coe_toNNReal hD.ne).symm
      _ ≤ (m : ℝ≥0∞) := by exact_mod_cast hm.le
  · obtain ⟨k, hk⟩ := exists_nat_gt r.toNNReal
    obtain ⟨F, hF, D, hdiam, hball⟩ := h k
    have hr_le : r ≤ (k : ℝ≥0∞) := by
      calc r = (r.toNNReal : ℝ≥0∞) := (coe_toNNReal hr.ne).symm
        _ ≤ (k : ℝ≥0∞) := by exact_mod_cast hk.le
    exact ⟨F, hF, (D : ℝ≥0∞), natCast_lt_top D, hdiam,
      fun x ↦ (hball x).subset (rhoBall_mono x hr_le)⟩

theorem HasBorelAsymptoticDimLe.mono [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} {n m : ℕ}
    (h : HasBorelAsymptoticDimLe ρ n) (hnm : n ≤ m) : HasBorelAsymptoticDimLe ρ m := by
  intro r hr
  obtain ⟨F, hF, D, hD, hdiam, hball⟩ := h r hr
  exact ⟨F, hF, D, hD, hdiam, fun x ↦ (hball x).mono (Nat.add_le_add_right hnm 1)⟩

/-- `(X, ρ)` has **finite Borel asymptotic dimension** (`Descriptive.HasFiniteBorelAsymptoticDim ρ`)
if `HasBorelAsymptoticDimLe ρ n` holds for some `n : ℕ`. -/
def HasFiniteBorelAsymptoticDim [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) : Prop :=
  ∃ n : ℕ, HasBorelAsymptoticDimLe ρ n

lemma hasFiniteBorelAsymptoticDim_def [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) :
    HasFiniteBorelAsymptoticDim ρ = ∃ n : ℕ, HasBorelAsymptoticDimLe ρ n := rfl

@[simp, grind =]
lemma hasFiniteBorelAsymptoticDim_iff [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} :
    HasFiniteBorelAsymptoticDim ρ ↔ ∃ n : ℕ, HasBorelAsymptoticDimLe ρ n := Iff.rfl

lemma HasBorelAsymptoticDimLe.hasFiniteBorelAsymptoticDim [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} {n : ℕ} (h : HasBorelAsymptoticDimLe ρ n) :
    HasFiniteBorelAsymptoticDim ρ := ⟨n, h⟩

/-- **Zero-dimensional criterion**: if `hρ : IsBorelExtendedMetric ρ` has uniformly bounded finite
distances `ρ x y ≤ D < ⊤` whenever `FiniteDistRel ρ x y`, then `HasBorelAsymptoticDimLe ρ 0`. -/
theorem hasBorelAsymptoticDimLe_zero_of_bounded_finiteDistRel [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    {D : ℝ≥0∞} (hD : D < ⊤) (hdiam : ∀ ⦃x y : X⦄, FiniteDistRel ρ x y → ρ x y ≤ D) :
    HasBorelAsymptoticDimLe ρ 0 := by
  intro r hr
  refine ⟨finiteDistSetoid hρ, hρ.isBorel_finiteDistSetoid, D, hD, hdiam, fun x ↦ ?_⟩
  rw [meetsAtMostClasses_iff]
  have hsub : classesMeeting (finiteDistSetoid hρ) (rhoBall ρ x r) ⊆
      {{z : X | finiteDistSetoid hρ x z}} := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_singleton_iff]
    have hxy : FiniteDistRel ρ x y := lt_of_le_of_lt hy hr
    exact (equivClass_eq_iff (finiteDistSetoid hρ).iseqv).mpr
      (hρ.equivalence_finiteDistRel.symm hxy)
  calc (classesMeeting (finiteDistSetoid hρ) (rhoBall ρ x r)).encard
      ≤ ({{z : X | finiteDistSetoid hρ x z}} : Set (Set X)).encard := encard_le_encard hsub
    _ = 1 := encard_singleton _
    _ = ((0 + 1 : ℕ) : ℕ∞) := rfl

/-- **Coarse transfer of Borel asymptotic dimension**: if Borel extended metrics `ρ, σ` satisfy
`MeetsAtMostClasses (FiniteDistRel σ) {y | FiniteDistRel ρ x y} M` (`M ≥ 1`), `ρ ≤ A * σ` on
`FiniteDistRel σ` (`A < ⊤`), and coarse properness `ρ x y ≤ R ∧ σ x y < ⊤ → σ x y ≤ θ`, then
`HasBorelAsymptoticDimLe σ n → HasBorelAsymptoticDimLe ρ (M * (n + 1) - 1)`. -/
theorem hasBorelAsymptoticDimLe_of_coarseTransfer [MeasurableSpace X]
    {ρ σ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) (hσ : IsBorelExtendedMetric σ)
    {M : ℕ} (hM_pos : 1 ≤ M)
    (h_classes : ∀ x : X, MeetsAtMostClasses (FiniteDistRel σ) {y : X | FiniteDistRel ρ x y} M)
    {A : ℝ≥0∞} (hA : A < ⊤)
    (h_lip : ∀ ⦃x y : X⦄, FiniteDistRel σ x y → ρ x y ≤ A * σ x y)
    (h_proper : ∀ R : ℝ≥0∞, R < ⊤ → ∃ θ : ℝ≥0∞, θ < ⊤ ∧
      ∀ ⦃x y : X⦄, ρ x y ≤ R → FiniteDistRel σ x y → σ x y ≤ θ)
    {n : ℕ} (hasdim : HasBorelAsymptoticDimLe σ n) :
    HasBorelAsymptoticDimLe ρ (M * (n + 1) - 1) := by
  intro r hr
  have h2r : 2 * r < ⊤ := ENNReal.mul_lt_top (by simp) hr
  obtain ⟨θ, hθ, hθ_bound⟩ := h_proper (2 * r) h2r
  obtain ⟨F, hF, D, hD, hF_diam, hF_ball⟩ := hasdim θ hθ
  refine ⟨F, hF, A * D, ENNReal.mul_lt_top hA hD, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hσ_lt : FiniteDistRel σ x y := lt_of_le_of_lt (hF_diam hxy) hD
    exact (h_lip hσ_lt).trans (mul_le_mul_right (hF_diam hxy) A)
  · have hM_ball : MeetsAtMostClasses (FiniteDistRel σ) (rhoBall ρ x r) M :=
      (h_classes x).subset fun _ hy ↦ lt_of_le_of_lt hy hr
    have h_mul : MeetsAtMostClasses F (rhoBall ρ x r) (M * (n + 1)) := by
      refine MeetsAtMostClasses.mul_of_inter hσ.equivalence_finiteDistRel hM_ball fun y hy ↦ ?_
      refine (hF_ball y).subset fun z ⟨hz_ball, hσ_yz⟩ ↦ ?_
      have hρ_yz : ρ y z ≤ 2 * r := by
        calc ρ y z ≤ ρ y x + ρ x z := hρ.triangle y x z
          _ = ρ x y + ρ x z := by rw [hρ.comm y x]
          _ ≤ r + r := add_le_add hy hz_ball
          _ = 2 * r := (two_mul r).symm
      exact hθ_bound hρ_yz hσ_yz
    have h_eq : M * (n + 1) - 1 + 1 = M * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos hM_pos (Nat.succ_pos n))
    rwa [h_eq]

/-- Coarse transfer of finite Borel asymptotic dimension (`HasFiniteBorelAsymptoticDim`). -/
theorem hasFiniteBorelAsymptoticDim_of_coarseTransfer [MeasurableSpace X]
    {ρ σ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ) (hσ : IsBorelExtendedMetric σ)
    {M : ℕ} (hM_pos : 1 ≤ M)
    (h_classes : ∀ x : X, MeetsAtMostClasses (FiniteDistRel σ) {y : X | FiniteDistRel ρ x y} M)
    {A : ℝ≥0∞} (hA : A < ⊤)
    (h_lip : ∀ ⦃x y : X⦄, FiniteDistRel σ x y → ρ x y ≤ A * σ x y)
    (h_proper : ∀ R : ℝ≥0∞, R < ⊤ → ∃ θ : ℝ≥0∞, θ < ⊤ ∧
      ∀ ⦃x y : X⦄, ρ x y ≤ R → FiniteDistRel σ x y → σ x y ≤ θ)
    (hasdim : HasFiniteBorelAsymptoticDim σ) :
    HasFiniteBorelAsymptoticDim ρ :=
  let ⟨n, hn⟩ := hasdim
  ⟨M * (n + 1) - 1,
    hasBorelAsymptoticDimLe_of_coarseTransfer hρ hσ hM_pos h_classes hA h_lip h_proper hn⟩

/-- **Zero-dimensional metric hyperfiniteness**: if `hρ : IsBorelExtendedMetric ρ` has finite
natural-radius balls `(rhoBall ρ x k).Finite` and `HasBorelAsymptoticDimLe ρ 0`, then
`finiteDistSetoid hρ` is a hyperfinite Borel equivalence relation (`Setoid.IsHyperfiniteBorel`). -/
theorem IsBorelExtendedMetric.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe_zero
    [MeasurableSpace X] {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (h0 : HasBorelAsymptoticDimLe ρ 0) :
    (finiteDistSetoid hρ).IsHyperfiniteBorel := by
  choose F hFBorel D hdiam hball using hasBorelAsymptoticDimLe_iff_nat.mp h0
  let H : ℕ → Setoid X := fun n ↦
    { r := fun x y ↦ ∀ m : ℕ, n ≤ m → F m x y
      iseqv :=
        { refl := fun x _ _ ↦ (F _).refl x
          symm := fun h m hm ↦ (F m).symm (h m hm)
          trans := fun h₁ h₂ m hm ↦ (F m).trans (h₁ m hm) (h₂ m hm) } }
  refine Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel (F := H) ?_ ?_ ?_
  · intro n
    rw [Setoid.isFiniteBorel_iff, Setoid.isBorel_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · have heq : {p : X × X | H n p.1 p.2} =
          ⋂ m : ℕ, ⋂ _ : n ≤ m, {p : X × X | F m p.1 p.2} := by
        ext p; change (∀ m : ℕ, n ≤ m → F m p.1 p.2) ↔ _; simp
      rw [heq]
      exact MeasurableSet.iInter fun m ↦
        MeasurableSet.iInter fun _ ↦ (hFBorel m).measurableSet_setOf
    · refine (hfin_ball (D n) x).subset fun y hxy ↦ ?_
      exact hdiam n (hxy n le_rfl)
  · intro n x y hxy m hm
    exact hxy m ((Nat.le_succ n).trans hm)
  · intro x y
    refine ⟨fun hxy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt (hdiam n (hn n le_rfl)) (natCast_lt_top _)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ x y).toNNReal
    have hle_n : ρ x y ≤ (n : ℝ≥0∞) := by
      calc ρ x y = ((ρ x y).toNNReal : ℝ≥0∞) := (coe_toNNReal hxy.ne).symm
        _ ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
    refine ⟨n, fun m hnm ↦ ?_⟩
    have hx_mem : x ∈ rhoBall ρ x (m : ℝ≥0∞) := self_mem_rhoBall (hρ.self x) _
    have hy_mem : y ∈ rhoBall ρ x (m : ℝ≥0∞) := hle_n.trans (Nat.cast_le.mpr hnm)
    exact (hball m x).rel_of_le_one (F m).iseqv hx_mem hy_mem
end BorelAsymptoticDimension
end Descriptive

namespace SimpleGraph
section GraphAsymptoticDimensionAndHyperfiniteness

open Descriptive

variable {X : Type*}

/-- A graph `G : SimpleGraph X` has **Borel asymptotic dimension at most `n`**
(`G.HasBorelAsymptoticDimLe n`) if `G.pathEDist` has Borel asymptotic dimension at most `n`. -/
def HasBorelAsymptoticDimLe [MeasurableSpace X] (G : SimpleGraph X) (n : ℕ) : Prop :=
  Descriptive.HasBorelAsymptoticDimLe G.pathEDist n

lemma hasBorelAsymptoticDimLe_def [MeasurableSpace X] (G : SimpleGraph X) (n : ℕ) :
    G.HasBorelAsymptoticDimLe n = Descriptive.HasBorelAsymptoticDimLe G.pathEDist n := rfl

@[simp, grind =]
lemma hasBorelAsymptoticDimLe_iff [MeasurableSpace X] {G : SimpleGraph X} {n : ℕ} :
    G.HasBorelAsymptoticDimLe n ↔ Descriptive.HasBorelAsymptoticDimLe G.pathEDist n := Iff.rfl

/-- `G : SimpleGraph X` has **finite Borel asymptotic dimension** (`G.HasFiniteBorelAsymptoticDim`)
if `G.pathEDist` has finite Borel asymptotic dimension. -/
def HasFiniteBorelAsymptoticDim [MeasurableSpace X] (G : SimpleGraph X) : Prop :=
  Descriptive.HasFiniteBorelAsymptoticDim G.pathEDist

lemma hasFiniteBorelAsymptoticDim_def [MeasurableSpace X] (G : SimpleGraph X) :
    G.HasFiniteBorelAsymptoticDim = Descriptive.HasFiniteBorelAsymptoticDim G.pathEDist := rfl

@[simp, grind =]
lemma hasFiniteBorelAsymptoticDim_iff [MeasurableSpace X] {G : SimpleGraph X} :
    G.HasFiniteBorelAsymptoticDim ↔ ∃ n : ℕ, Descriptive.HasBorelAsymptoticDimLe G.pathEDist n :=
  Iff.rfl

lemma HasBorelAsymptoticDimLe.hasFiniteBorelAsymptoticDim [MeasurableSpace X] {G : SimpleGraph X}
    {n : ℕ} (h : G.HasBorelAsymptoticDimLe n) : G.HasFiniteBorelAsymptoticDim :=
  Descriptive.HasBorelAsymptoticDimLe.hasFiniteBorelAsymptoticDim h

lemma HasBorelAsymptoticDimLe.mono [MeasurableSpace X] {G : SimpleGraph X} {n m : ℕ}
    (h : G.HasBorelAsymptoticDimLe n) (hnm : n ≤ m) : G.HasBorelAsymptoticDimLe m :=
  Descriptive.HasBorelAsymptoticDimLe.mono h hnm

/-- **Zero-dimensional graph finiteness**: if `G` is a locally finite Borel graph on `X` with
`G.HasBorelAsymptoticDimLe 0`, then `G.reachableSetoid` is a finite Borel equivalence relation
(`Setoid.IsFiniteBorel`). -/
theorem HasBorelAsymptoticDimLe.isFiniteBorel_reachableSetoid [MeasurableSpace X]
    {G : SimpleGraph X} (hG : G.IsLocallyFiniteBorelGraph) (h0 : G.HasBorelAsymptoticDimLe 0) :
    G.reachableSetoid.IsFiniteBorel := by
  obtain ⟨F, hFBorel, D, hdiam, hball⟩ :=
    (Descriptive.hasBorelAsymptoticDimLe_iff_nat.mp (G.hasBorelAsymptoticDimLe_iff.mp h0)) 1
  have hF_iff : ∀ x y : X, F x y ↔ G.Reachable x y := by
    intro x y
    refine ⟨fun hxy ↦ (G.finiteDistRel_pathEDist_iff x y).mp
      (lt_of_le_of_lt (hdiam hxy) (natCast_lt_top D)), ?_⟩
    rintro ⟨p⟩
    induction p with
    | nil => exact F.refl _
    | @cons u v w hadj _ ih =>
      have huv : F u v := by
        refine (hball u).rel_of_le_one F.iseqv (self_mem_rhoBall (G.pathEDist_self u) _) ?_
        simp only [mem_rhoBall_iff, pathEDist_apply]
        have hed : G.edist u v ≤ (1 : ℕ) := (G.edist_eq_one_iff_adj.mpr hadj).le
        exact ENat.toENNReal_le.mpr hed
      exact F.trans huv ih
  have h_eq : G.reachableSetoid = F := by
    ext x y; exact (hF_iff x y).symm
  rw [h_eq]
  refine Setoid.isFiniteBorel_iff.mpr ⟨hFBorel, fun x ↦ ?_⟩
  have hsub : {y : X | F x y} ⊆ {y : X | G.edist x y ≤ (D : ℕ)} :=
    fun _ hxy ↦ ENat.toENNReal_le.mp (hdiam hxy)
  exact (G.finite_edist_le_of_finite_neighborSet hG.finite_neighborSet D x).subset hsub

/-- Every locally finite Borel graph `G` with `G.HasBorelAsymptoticDimLe 0` is a hyperfinite Borel
graph (`G.IsHyperfiniteBorelGraph`). -/
theorem HasBorelAsymptoticDimLe.isHyperfiniteBorelGraph_of_zero [MeasurableSpace X]
    {G : SimpleGraph X} (hG : G.IsLocallyFiniteBorelGraph) (h0 : G.HasBorelAsymptoticDimLe 0) :
    G.IsHyperfiniteBorelGraph :=
  isHyperfiniteBorelGraph_iff.mpr
    ⟨hG.isBorelGraph, (h0.isFiniteBorel_reachableSetoid hG).isHyperfiniteBorel⟩

/-- Any countable supremum `⨆ i : ι, G i` of Borel graphs is a Borel graph. -/
theorem isBorelGraph_iSup [MeasurableSpace X] {ι : Type*} [Countable ι]
    {G : ι → SimpleGraph X} (hG : ∀ i : ι, (G i).IsBorelGraph) :
    (⨆ i : ι, G i).IsBorelGraph := by
  rw [isBorelGraph_iff]
  have h_eq : {p : X × X | (⨆ i : ι, G i).Adj p.1 p.2} =
      ⋃ i : ι, {p : X × X | (G i).Adj p.1 p.2} := by
    ext ⟨x, y⟩; simp [SimpleGraph.iSup_adj]
  rw [h_eq]
  exact MeasurableSet.iUnion fun i ↦ (hG i).measurableSet_adj

/-- For a monotone sequence `G : ℕ → SimpleGraph X`, reachability in `⨆ n : ℕ, G n` is the union of
reachability in `G n`. -/
lemma reachable_iSup_iff_exists_of_monotone {G : ℕ → SimpleGraph X}
    (hmono : Monotone G) (x y : X) :
    (⨆ n : ℕ, G n).Reachable x y ↔ ∃ n : ℕ, (G n).Reachable x y := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ Reachable.map (Hom.ofLE (le_iSup G n)) hn⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact ⟨0, Reachable.refl _⟩
  | @cons u v w hadj _ ih =>
    obtain ⟨m, hm⟩ := SimpleGraph.iSup_adj.mp hadj
    obtain ⟨n, hn⟩ := ih
    exact ⟨max m n, ((hmono (le_max_left m n)) hm).reachable.trans
      (Reachable.map (Hom.ofLE (hmono (le_max_right m n))) hn)⟩

/-- **Increasing union theorem for zero-dimensional locally finite Borel graphs**: if `G₀ ≤ G₁ ≤ …`
are locally finite Borel graphs on `X` with `(G n).HasBorelAsymptoticDimLe 0`, then
`⨆ n : ℕ, G n` is a hyperfinite Borel graph (`IsHyperfiniteBorelGraph`). -/
theorem isHyperfiniteBorelGraph_iSup_of_hasBorelAsymptoticDimLe_zero [MeasurableSpace X]
    {G : ℕ → SimpleGraph X} (hmono : Monotone G)
    (hG : ∀ n : ℕ, (G n).IsLocallyFiniteBorelGraph)
    (h0 : ∀ n : ℕ, (G n).HasBorelAsymptoticDimLe 0) :
    (⨆ n : ℕ, G n).IsHyperfiniteBorelGraph := by
  refine isHyperfiniteBorelGraph_iff.mpr
    ⟨SimpleGraph.isBorelGraph_iSup fun n ↦ (hG n).isBorelGraph, ?_⟩
  exact Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel
    (F := fun n ↦ (G n).reachableSetoid)
    (fun n ↦ (h0 n).isFiniteBorel_reachableSetoid (hG n))
    (fun n _ _ hxy ↦ Reachable.map (Hom.ofLE (hmono (Nat.le_succ n))) hxy)
    (SimpleGraph.reachable_iSup_iff_exists_of_monotone hmono)
end GraphAsymptoticDimensionAndHyperfiniteness
end SimpleGraph

namespace Descriptive
section WitnessesOnInt

open SimpleGraph

lemma edist_intSingleEdgeGraph_le_one_of_reachable {x y : ℤ}
    (h : intSingleEdgeGraph.Reachable x y) :
    intSingleEdgeGraph.edist x y ≤ (1 : ℕ) := by
  rcases reachable_intSingleEdgeGraph_iff.mp h with rfl | hadj
  · simp
  · exact (intSingleEdgeGraph.edist_eq_one_iff_adj.mpr hadj).le

/-- Positive witness: `intSingleEdgeGraph.pathEDist` is a countable Borel extended metric on `ℤ`. -/
lemma isCountableBorelExtendedMetric_pathEDist_intSingleEdgeGraph :
    IsCountableBorelExtendedMetric intSingleEdgeGraph.pathEDist :=
  SimpleGraph.isCountableBorelExtendedMetric_pathEDist_of_hasBoundedDegree
    isBorelGraph_intSingleEdgeGraph hasBoundedDegree_intSingleEdgeGraph

lemma isBorelExtendedMetric_pathEDist_intSingleEdgeGraph :
    IsBorelExtendedMetric intSingleEdgeGraph.pathEDist :=
  isCountableBorelExtendedMetric_pathEDist_intSingleEdgeGraph.isBorelExtendedMetric

lemma not_isBorelExtendedMetric_const_one_int :
    ¬ IsBorelExtendedMetric (fun _ _ : ℤ ↦ (1 : ℝ≥0∞)) :=
  fun h ↦ one_ne_zero (h.self 0)

lemma not_isCountableBorelExtendedMetric_const_one_int :
    ¬ IsCountableBorelExtendedMetric (fun _ _ : ℤ ↦ (1 : ℝ≥0∞)) :=
  fun h ↦ not_isBorelExtendedMetric_const_one_int h.isBorelExtendedMetric

/-- Positive `0`-dimensional witness: `intSingleEdgeGraph.HasBorelAsymptoticDimLe 0`. -/
lemma hasBorelAsymptoticDimLe_zero_intSingleEdgeGraph :
    intSingleEdgeGraph.HasBorelAsymptoticDimLe 0 := by
  rw [SimpleGraph.hasBorelAsymptoticDimLe_iff]
  refine hasBorelAsymptoticDimLe_zero_of_bounded_finiteDistRel
    isBorelExtendedMetric_pathEDist_intSingleEdgeGraph (D := (1 : ℕ)) (natCast_lt_top 1) ?_
  intro x y hxy
  exact ENat.toENNReal_le.mpr
    (edist_intSingleEdgeGraph_le_one_of_reachable
      ((intSingleEdgeGraph.finiteDistRel_pathEDist_iff x y).mp hxy))

lemma hasFiniteBorelAsymptoticDim_intSingleEdgeGraph :
    intSingleEdgeGraph.HasFiniteBorelAsymptoticDim :=
  hasBorelAsymptoticDimLe_zero_intSingleEdgeGraph.hasFiniteBorelAsymptoticDim

lemma not_hasBorelAsymptoticDimLe_const_top_int (n : ℕ) :
    ¬ HasBorelAsymptoticDimLe (fun _ _ : ℤ ↦ (⊤ : ℝ≥0∞)) n := by
  intro h
  obtain ⟨F, _, D, hD, hdiam, _⟩ := h 1 (by simp)
  exact hD.ne (top_le_iff.mp (hdiam (F.refl (0 : ℤ))))

lemma not_hasFiniteBorelAsymptoticDim_const_top_int :
    ¬ HasFiniteBorelAsymptoticDim (fun _ _ : ℤ ↦ (⊤ : ℝ≥0∞)) :=
  fun ⟨n, hn⟩ ↦ not_hasBorelAsymptoticDimLe_const_top_int n hn

lemma meetsAtMostClasses_intSingleEdgeGraph_pair :
    MeetsAtMostClasses intSingleEdgeGraph.reachableSetoid ({0, 1} : Set ℤ) 1 := by
  rw [meetsAtMostClasses_iff]
  have hsub : classesMeeting intSingleEdgeGraph.reachableSetoid ({0, 1} : Set ℤ) ⊆
      {{z : ℤ | intSingleEdgeGraph.reachableSetoid 0 z}} := by
    rintro _ ⟨y, rfl | rfl, rfl⟩
    · rfl
    · rw [mem_singleton_iff]
      exact (equivClass_eq_iff intSingleEdgeGraph.reachableSetoid.iseqv).mpr
        (intSingleEdgeGraph_adj.mpr (Or.inr ⟨rfl, rfl⟩)).reachable
  exact (encard_le_encard hsub).trans_eq (encard_singleton _)

lemma not_meetsAtMostClasses_intSingleEdgeGraph_zero_two :
    ¬ MeetsAtMostClasses intSingleEdgeGraph.reachableSetoid ({0, 2} : Set ℤ) 1 := by
  intro h
  have h02 : intSingleEdgeGraph.Reachable 0 2 :=
    h.rel_of_le_one intSingleEdgeGraph.reachableSetoid.iseqv (by simp) (by simp)
  rcases reachable_intSingleEdgeGraph_iff.mp h02 with h0 | hadj
  · omega
  · rw [intSingleEdgeGraph_adj] at hadj
    rcases hadj with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega

/-- Bi-infinite integer line graph `Descriptive.intStepGraph : SimpleGraph ℤ` joining integers at
distance `1` (`(x - y).natAbs = 1`). -/
def intStepGraph : SimpleGraph ℤ where
  Adj x y := (x - y).natAbs = 1
  symm := ⟨fun x y h ↦ by rw [← Int.natAbs_neg, neg_sub]; exact h⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

lemma intStepGraph_def (x y : ℤ) : intStepGraph.Adj x y = ((x - y).natAbs = 1) := rfl

@[simp, grind =]
lemma intStepGraph_adj {x y : ℤ} : intStepGraph.Adj x y ↔ (x - y).natAbs = 1 := Iff.rfl

lemma isBorelGraph_intStepGraph : intStepGraph.IsBorelGraph := MeasurableSet.of_discrete

lemma hasBoundedDegree_intStepGraph : intStepGraph.HasBoundedDegree 2 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : intStepGraph.neighborSet x ⊆ ({x - 1, x + 1} : Set ℤ) := by
    intro y hy
    simp only [SimpleGraph.mem_neighborSet, intStepGraph_adj, mem_insert_iff,
      mem_singleton_iff] at hy ⊢
    omega
  have hfin : ({x - 1, x + 1} : Set ℤ).Finite := (finite_singleton _).insert _
  exact ⟨hfin.subset hsub,
    (ncard_le_ncard hsub hfin).trans ((ncard_insert_le _ _).trans (by simp))⟩

private lemma reachable_intStepGraph_all (x y : ℤ) : intStepGraph.Reachable x y := by
  suffices ∀ d : ℕ, ∀ z : ℤ, intStepGraph.Reachable z (z + d) by
    rcases le_total x y with hxy | hyx
    · have hy : y = x + (y - x).toNat := by omega
      rw [hy]; exact this _ x
    · have hx : x = y + (x - y).toNat := by omega
      rw [hx]; exact (this _ y).symm
  intro d
  induction d with
  | zero => intro z; simp
  | succ d ih =>
    intro z
    have hadj : intStepGraph.Adj (z + d) (z + (d + 1 : ℕ)) := by
      rw [intStepGraph_adj]; omega
    exact (ih z).trans hadj.reachable

private lemma natAbs_sub_le_walk_length {u w : ℤ} (p : intStepGraph.Walk u w) :
    (u - w).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hadj' : (a - b).natAbs = 1 := intStepGraph_adj.mp hadj
    simp only [Walk.length_cons]; omega

private lemma natAbs_sub_le_edist_intStepGraph (x y : ℤ) :
    ((x - y).natAbs : ℕ∞) ≤ intStepGraph.edist x y := by
  cases hed : intStepGraph.edist x y with
  | top => exact le_top
  | coe n =>
    obtain ⟨p, rfl⟩ := intStepGraph.exists_walk_of_edist_eq_coe hed
    exact ENat.natCast_le_natCast.mpr (natAbs_sub_le_walk_length p)

private lemma edist_intStepGraph_eq (x y : ℤ) :
    intStepGraph.edist x y = ((x - y).natAbs : ℕ∞) := by
  apply le_antisymm _ (natAbs_sub_le_edist_intStepGraph x y)
  suffices ∀ (d : ℕ) (z : ℤ), (z - y).natAbs = d → intStepGraph.edist z y ≤ d from
    this (x - y).natAbs x rfl
  intro d
  induction d with
  | zero =>
    intro z hz
    have hzy : z = y := by omega
    subst hzy; simp
  | succ d ih =>
    intro z hz
    let z' : ℤ := if z ≤ y then z + 1 else z - 1
    have hadj : intStepGraph.Adj z z' := by
      dsimp [z']; split_ifs <;> rw [intStepGraph_adj] <;> omega
    have hz' : (z' - y).natAbs = d := by dsimp [z']; split_ifs <;> omega
    calc intStepGraph.edist z y ≤ intStepGraph.edist z z' + intStepGraph.edist z' y :=
          intStepGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (intStepGraph.edist_eq_one_iff_adj.mpr hadj).le (ih z' hz')
      _ = ((d + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Positive `1`-dimensional witness on `ℤ`: `intStepGraph.HasBorelAsymptoticDimLe 1`. -/
theorem hasBorelAsymptoticDimLe_one_intStepGraph : intStepGraph.HasBorelAsymptoticDimLe 1 := by
  rw [SimpleGraph.hasBorelAsymptoticDimLe_iff, hasBorelAsymptoticDimLe_iff_nat]
  intro k
  let L : ℤ := 2 * (k : ℤ) + 1
  let F : Setoid ℤ := Setoid.comap (fun z : ℤ ↦ z / L) ⊥
  refine ⟨F, MeasurableSet.of_discrete, 2 * k, ?_, fun x ↦ ?_⟩
  · intro x y (hxy : x / L = y / L)
    rw [SimpleGraph.pathEDist_apply, edist_intStepGraph_eq, ENat.toENNReal_coe, Nat.cast_le]
    have hL : 0 < L := by omega
    have hx := Int.ediv_mul_add_emod x L; rw [hxy] at hx
    have hy := Int.ediv_mul_add_emod y L
    have hx0 := Int.emod_nonneg x hL.ne'; have hx1 := Int.emod_lt_of_pos x hL
    have hy0 := Int.emod_nonneg y hL.ne'; have hy1 := Int.emod_lt_of_pos y hL
    omega
  · rw [meetsAtMostClasses_iff_finite_and_ncard_le]
    let q₀ : ℤ := (x - k) / L
    let P : Set (Set ℤ) := {{z : ℤ | F (q₀ * L) z}, {z : ℤ | F ((q₀ + 1) * L) z}}
    have hP_fin : P.Finite := (finite_singleton _).insert _
    have hsub : classesMeeting F (rhoBall intStepGraph.pathEDist x k) ⊆ P := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_rhoBall_iff, SimpleGraph.pathEDist_apply, edist_intStepGraph_eq,
        ENat.toENNReal_coe, Nat.cast_le] at hy
      have hL : 0 < L := by omega
      have hq₀ : q₀ * L + (x - k) % L = x - k := Int.ediv_mul_add_emod (x - k) L
      have hr₀0 := Int.emod_nonneg (x - k) hL.ne'; have hr₀1 := Int.emod_lt_of_pos (x - k) hL
      have hqy := Int.ediv_mul_add_emod y L
      have hry0 := Int.emod_nonneg y hL.ne'; have hry1 := Int.emod_lt_of_pos y hL
      have hy_lo : x - k ≤ y := by omega
      have hy_hi : y ≤ x + k := by omega
      have hge_q : q₀ ≤ y / L := by
        by_contra! hlt
        have h1 : y / L + 1 ≤ q₀ := by omega
        have h2 : (y / L + 1) * L ≤ q₀ * L := mul_le_mul_of_nonneg_right h1 hL.le
        linarith
      have hlt_q : y / L < q₀ + 2 := by
        by_contra! hge
        have h2 : (q₀ + 2) * L ≤ y / L * L := mul_le_mul_of_nonneg_right hge hL.le
        have hLdef : L = 2 * (k : ℤ) + 1 := rfl
        linarith
      have hdiv : y / L = q₀ ∨ y / L = q₀ + 1 := by omega
      rcases hdiv with hq | hq
      · refine mem_insert_iff.mpr (Or.inl ((equivClass_eq_iff F.iseqv).mpr ?_))
        change y / L = (q₀ * L) / L; rw [hq, Int.mul_ediv_cancel q₀ hL.ne']
      · refine mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          ((equivClass_eq_iff F.iseqv).mpr ?_)))
        change y / L = ((q₀ + 1) * L) / L; rw [hq, Int.mul_ediv_cancel (q₀ + 1) hL.ne']
    exact ⟨hP_fin.subset hsub,
      (ncard_le_ncard hsub hP_fin).trans ((ncard_insert_le _ _).trans (by simp))⟩

/-- Sharp lower bound on `ℤ`: `¬ intStepGraph.HasBorelAsymptoticDimLe 0`. -/
theorem not_hasBorelAsymptoticDimLe_zero_intStepGraph :
    ¬ intStepGraph.HasBorelAsymptoticDimLe 0 := by
  intro h0
  have hlf : intStepGraph.IsLocallyFiniteBorelGraph :=
    isBorelGraph_intStepGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
      hasBoundedDegree_intStepGraph
  have hfin := h0.isFiniteBorel_reachableSetoid hlf
  have htop : intStepGraph.reachableSetoid = ⊤ := by
    ext x y; exact ⟨fun _ ↦ trivial, fun _ ↦ reachable_intStepGraph_all x y⟩
  rw [htop] at hfin
  exact not_isFiniteBorel_top_int hfin

/-- `intStepGraph` is a hyperfinite Borel graph on `ℤ` (strictly `1`-dimensional witness). -/
theorem isHyperfiniteBorelGraph_intStepGraph : intStepGraph.IsHyperfiniteBorelGraph := by
  refine SimpleGraph.isHyperfiniteBorelGraph_iff.mpr ⟨isBorelGraph_intStepGraph, ?_⟩
  have htop : intStepGraph.reachableSetoid = ⊤ := by
    ext x y; exact ⟨fun _ ↦ trivial, fun _ ↦ reachable_intStepGraph_all x y⟩
  rw [htop]
  let F : ℕ → Setoid ℤ := fun n ↦
    { r := fun x y ↦ x = y ∨ (x.natAbs ≤ n ∧ y.natAbs ≤ n)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
          trans := fun h₁ h₂ ↦ by
            rcases h₁ with rfl | ⟨hx, hy⟩
            · exact h₂
            rcases h₂ with rfl | ⟨-, hz⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hz⟩ } }
  refine Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel (F := F) (fun n ↦ ?_)
    (fun n _ _ h ↦ h.imp id fun ⟨hx, hy⟩ ↦ ⟨hx.trans (Nat.le_succ n), hy.trans (Nat.le_succ n)⟩)
    fun x y ↦ ⟨fun _ ↦ ⟨max x.natAbs y.natAbs, Or.inr ⟨le_max_left _ _, le_max_right _ _⟩⟩,
      fun _ ↦ trivial⟩
  refine Setoid.isFiniteBorel_iff.mpr ⟨MeasurableSet.of_discrete, fun x ↦ ?_⟩
  have hball : {z : ℤ | z.natAbs ≤ n}.Finite :=
    ((finite_Icc (-(n : ℤ)) (n : ℤ)).subset fun z (hz : z.natAbs ≤ n) ↦ ⟨by omega, by omega⟩)
  exact (hball.insert x).subset fun y hy ↦ hy.elim (fun hxy ↦ mem_insert_iff.mpr (Or.inl hxy.symm))
    fun ⟨_, hy'⟩ ↦ mem_insert_of_mem x hy'
end WitnessesOnInt
end Descriptive
