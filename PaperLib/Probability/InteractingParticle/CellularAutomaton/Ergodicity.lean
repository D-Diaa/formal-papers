module

public import PaperLib.Probability.InteractingParticle.CellularAutomaton.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Ultrafilter

/-!
# Stationary Measures, Krylov–Bogolyubov Averaging, and Ergodicity of Cellular Automata

This module develops stationary probability measures, ergodicity, and Krylov–Bogolyubov Cesàro
averaging for discrete-time probabilistic cellular automata (PCA) on product configuration spaces
`I → A` over countable index sets `I` and finite discrete alphabets `A`:

1. **Stationary measures**:
   `PaperLib.ProbabilityTheory.IsPCAStationary`, fixed-point iteration, cylinder characterization,
   shift equivariance of stationarity, and weak closedness
   `PaperLib.ProbabilityTheory.isClosed_isPCAStationary`.
2. **Ergodicity and automatic spatial symmetries**:
   `PaperLib.ProbabilityTheory.IsPCAErgodic`, equivalence with universal weak convergence of
   iterates (`PaperLib.ProbabilityTheory.isPCAErgodic_iff_exists_forall_tendsto`), canonical
   stationary-measure extraction (`PaperLib.ProbabilityTheory.IsPCAErgodic.stationaryMeasure`), and
   automatic translation and reflection invariance
   (`PaperLib.ProbabilityTheory.IsPCAErgodic.isShiftInvariant_of_stationary`,
   `PaperLib.ProbabilityTheory.IsPCAErgodic.isReflectInvariant_of_stationary_of_symm`).
3. **Krylov–Bogolyubov Cesàro averaging and invariant closed subsets**:
   convex linearity `PaperLib.ProbabilityTheory.pcaStep_probConvexAvg`, Cesàro averages
   `PaperLib.ProbabilityTheory.pcaCesaroAvg`, telescoping `2 / (n + 1)` cylinder discrepancy
   bounds, stationarity of weak cluster points
   (`PaperLib.ProbabilityTheory.isPCAStationary_of_mapClusterPt_pcaCesaroAvg`), compactness
   existence (`PaperLib.ProbabilityTheory.exists_clusterPt_pcaCesaroAvg`,
   `PaperLib.ProbabilityTheory.exists_isPCAStationary`,
   `PaperLib.ProbabilityTheory.exists_isPCAStationary_mem_of_isClosed`), observable and cylinder
   bound transfer at cluster points, and jointly shift- and reflection-invariant stationary
   measures (`PaperLib.ProbabilityTheory.exists_shift_and_reflect_invariant_stationary_of_symm`).
4. **Concrete witnesses and sharpness on `ℤ → Bool`**:
   ergodicity of memoryless product rules (`PaperLib.ProbabilityTheory.isPCAErgodic_const`,
   `PaperLib.ProbabilityTheory.exists_isPCAErgodic_bool`) versus universal stationarity,
   non-ergodicity, and non-shift-invariant stationarity for the deterministic single-site identity
   rule (`PaperLib.ProbabilityTheory.pcaStep_identity`,
   `PaperLib.ProbabilityTheory.isPCAStationary_identity`,
   `PaperLib.ProbabilityTheory.not_isPCAErgodic_identity_bool`,
   `PaperLib.ProbabilityTheory.exists_stationary_not_isShiftInvariant_identity_bool`).

## Main declarations

- `PaperLib.ProbabilityTheory.IsPCAStationary`,
  `PaperLib.ProbabilityTheory.isClosed_isPCAStationary`: stationarity under `pcaStep` and weak
  closedness of the stationary locus.
- `PaperLib.ProbabilityTheory.IsPCAErgodic`,
  `PaperLib.ProbabilityTheory.isPCAErgodic_iff_exists_forall_tendsto`,
  `PaperLib.ProbabilityTheory.IsPCAErgodic.isShiftInvariant_of_stationary`,
  `PaperLib.ProbabilityTheory.IsPCAErgodic.isReflectInvariant_of_stationary_of_symm`: ergodicity,
  universal iterate convergence, and automatic spatial symmetries.
- `PaperLib.ProbabilityTheory.pcaStep_probConvexAvg`, `PaperLib.ProbabilityTheory.pcaCesaroAvg`,
  `PaperLib.ProbabilityTheory.abs_pcaStep_pcaCesaroAvg_cylinder_real_sub_le`,
  `PaperLib.ProbabilityTheory.isPCAStationary_of_mapClusterPt_pcaCesaroAvg`,
  `PaperLib.ProbabilityTheory.exists_clusterPt_pcaCesaroAvg`,
  `PaperLib.ProbabilityTheory.exists_isPCAStationary`,
  `PaperLib.ProbabilityTheory.exists_isPCAStationary_mem_of_isClosed`,
  `PaperLib.ProbabilityTheory.le_integral_of_mapClusterPt_pcaCesaroAvg`,
  `PaperLib.ProbabilityTheory.exists_shift_and_reflect_invariant_stationary_of_symm`:
  Krylov–Bogolyubov Cesàro theory and invariant closed-subset existence.
- `PaperLib.ProbabilityTheory.isPCAErgodic_const`, `PaperLib.ProbabilityTheory.pcaStep_identity`,
  `PaperLib.ProbabilityTheory.exists_isPCAErgodic_bool`,
  `PaperLib.ProbabilityTheory.not_isPCAErgodic_identity_bool`,
  `PaperLib.ProbabilityTheory.exists_stationary_not_isShiftInvariant_identity_bool`: ergodic and
  non-ergodic separation witnesses on `ℤ → Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Stationary measures for probabilistic cellular automata -/

section Stationarity

variable {I ι A : Type*}

section Algebraic

variable [Add I] [Finite ι] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- A probability measure `μ` on `I → A` is stationary for the PCA `(nbr, φ)` if it is a fixed
point of the one-step pushforward operator `pcaStep nbr φ`. -/
def IsPCAStationary (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A)) : Prop :=
  pcaStep nbr φ μ = μ

/-- Equational unfolding of `PaperLib.ProbabilityTheory.IsPCAStationary`. -/
lemma isPCAStationary_def (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A)) :
    IsPCAStationary nbr φ μ = (pcaStep nbr φ μ = μ) := by rfl

/-- Fixed-point characterization of `PaperLib.ProbabilityTheory.IsPCAStationary`. -/
@[simp, grind =]
lemma isPCAStationary_iff {nbr : ι → I} {φ : (ι → A) → PMF A} {μ : ProbabilityMeasure (I → A)} :
    IsPCAStationary nbr φ μ ↔ pcaStep nbr φ μ = μ := by rfl

/-- Applying `pcaStep nbr φ` leaves a stationary measure unchanged. -/
lemma IsPCAStationary.pcaStep_eq {nbr : ι → I} {φ : (ι → A) → PMF A}
    {μ : ProbabilityMeasure (I → A)} (h : IsPCAStationary nbr φ μ) :
    pcaStep nbr φ μ = μ := h

/-- Every iterate `(pcaStep nbr φ)^[t]` fixes a stationary probability measure `μ`. -/
lemma IsPCAStationary.iterate {nbr : ι → I} {φ : (ι → A) → PMF A} {μ : ProbabilityMeasure (I → A)}
    (h : IsPCAStationary nbr φ μ) (t : ℕ) : (pcaStep nbr φ)^[t] μ = μ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, h.pcaStep_eq]

/-- Pointwise-cylinder characterization of `PaperLib.ProbabilityTheory.IsPCAStationary` in
`Measure.real`. -/
lemma isPCAStationary_iff_forall_cylinder_real {nbr : ι → I} {φ : (ι → A) → PMF A}
    {μ : ProbabilityMeasure (I → A)} :
    IsPCAStationary nbr φ μ ↔
      ∀ (S : Finset I) (a : ↥S → A),
        (pcaStep nbr φ μ : Measure (I → A)).real (configEqCylinder S a) =
          (μ : Measure (I → A)).real (configEqCylinder S a) :=
  ⟨fun h S a ↦ by rw [h.pcaStep_eq], fun h ↦ probabilityMeasure_eq_of_forall_cylinder_real_eq h⟩

end Algebraic

/-- Spatial translation preserves PCA stationarity on an additive commutative group. -/
lemma IsPCAStationary.map_configShift [AddCommGroup I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {nbr : ι → I} {φ : (ι → A) → PMF A} {μ : ProbabilityMeasure (I → A)}
    (h : IsPCAStationary nbr φ μ) (y : I) :
    IsPCAStationary nbr φ (μ.map (configShift y)) := by
  rw [isPCAStationary_iff, ← pcaStep_map_configShift, h.pcaStep_eq]

section Topological

variable [Add I] [Countable I] [Finite ι] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Iterates of `pcaStep nbr φ` starting at a stationary measure `μ` converge weakly to `μ`. -/
lemma IsPCAStationary.tendsto_iterate {nbr : ι → I} {φ : (ι → A) → PMF A}
    {μ : ProbabilityMeasure (I → A)} (h : IsPCAStationary nbr φ μ) :
    Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] μ) atTop (𝓝 μ) := by
  simp_rw [h.iterate]; exact tendsto_const_nhds

/-- The set of stationary probability measures of a PCA on `I → A` is closed in the weak topology.
-/
theorem isClosed_isPCAStationary (nbr : ι → I) (φ : (ι → A) → PMF A) :
    IsClosed {μ : ProbabilityMeasure (I → A) | IsPCAStationary nbr φ μ} :=
  isClosed_eq (continuous_pcaStep nbr φ) continuous_id

end Topological

end Stationarity

/-! ### Ergodicity, unique stationarity, and automatic symmetry -/

section Ergodicity

variable {I ι A : Type*}

section General

variable [Add I] [Countable I] [Finite ι] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- A probabilistic cellular automaton `(nbr, φ)` on `I → A` is ergodic if it possesses a unique
stationary probability measure `μ` and the iterates `(pcaStep nbr φ)^[t] ν` converge weakly to `μ`
as `t → ∞` from every initial probability measure `ν`. -/
def IsPCAErgodic (nbr : ι → I) (φ : (ι → A) → PMF A) : Prop :=
  ∃ μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ ∧
    (∀ μ', IsPCAStationary nbr φ μ' → μ' = μ) ∧
    ∀ ν : ProbabilityMeasure (I → A), Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 μ)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.IsPCAErgodic`. -/
lemma isPCAErgodic_def (nbr : ι → I) (φ : (ι → A) → PMF A) :
    IsPCAErgodic nbr φ =
      ∃ μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ ∧
        (∀ μ', IsPCAStationary nbr φ μ' → μ' = μ) ∧
        ∀ ν : ProbabilityMeasure (I → A),
          Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 μ) := by rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsPCAErgodic`. -/
@[grind =]
lemma isPCAErgodic_iff {nbr : ι → I} {φ : (ι → A) → PMF A} :
    IsPCAErgodic nbr φ ↔
      ∃ μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ ∧
        (∀ μ', IsPCAStationary nbr φ μ' → μ' = μ) ∧
        ∀ ν : ProbabilityMeasure (I → A),
          Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 μ) := by rfl

/-- An ergodic PCA admits a unique stationary probability measure. -/
theorem IsPCAErgodic.existsUnique_stationary {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) : ∃! μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ :=
  let ⟨μ, hstat, huniq, _⟩ := h; ⟨μ, hstat, huniq⟩

/-- The unique stationary probability measure of an ergodic PCA. -/
noncomputable def IsPCAErgodic.stationaryMeasure {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) : ProbabilityMeasure (I → A) := h.choose

/-- `IsPCAErgodic.stationaryMeasure` is stationary for `(nbr, φ)`. -/
lemma IsPCAErgodic.isPCAStationary_stationaryMeasure {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) : IsPCAStationary nbr φ h.stationaryMeasure := h.choose_spec.1

/-- Any stationary measure of an ergodic PCA equals `h.stationaryMeasure`. -/
lemma IsPCAErgodic.eq_stationaryMeasure_of_stationary {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) {μ' : ProbabilityMeasure (I → A)}
    (hμ' : IsPCAStationary nbr φ μ') : μ' = h.stationaryMeasure := h.choose_spec.2.1 μ' hμ'

/-- Any two stationary probability measures of an ergodic PCA coincide. -/
lemma IsPCAErgodic.stationary_unique {nbr : ι → I} {φ : (ι → A) → PMF A} (h : IsPCAErgodic nbr φ)
    {μ₁ μ₂ : ProbabilityMeasure (I → A)}
    (h₁ : IsPCAStationary nbr φ μ₁) (h₂ : IsPCAStationary nbr φ μ₂) : μ₁ = μ₂ :=
  (h.eq_stationaryMeasure_of_stationary h₁).trans (h.eq_stationaryMeasure_of_stationary h₂).symm

/-- From any initial law `ν`, the iterates of an ergodic PCA converge weakly to
`h.stationaryMeasure`. -/
lemma IsPCAErgodic.tendsto_iterate_stationaryMeasure {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) (ν : ProbabilityMeasure (I → A)) :
    Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 h.stationaryMeasure) :=
  h.choose_spec.2.2 ν

/-- From any initial law `ν`, the iterates of an ergodic PCA converge weakly to any stationary
measure `μ`. -/
lemma IsPCAErgodic.tendsto_iterate_of_stationary {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) {μ : ProbabilityMeasure (I → A)} (hμ : IsPCAStationary nbr φ μ)
    (ν : ProbabilityMeasure (I → A)) :
    Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 μ) := by
  have heq := h.eq_stationaryMeasure_of_stationary hμ
  exact heq ▸ h.tendsto_iterate_stationaryMeasure ν

/-- On a countable index set `I` and finite discrete alphabet `A`, a PCA is ergodic iff there
exists a single probability measure `μ` to which all iterate trajectories converge weakly; both
stationarity and uniqueness of `μ` follow from weak continuity and Hausdorffness. -/
theorem isPCAErgodic_iff_exists_forall_tendsto (nbr : ι → I) (φ : (ι → A) → PMF A) :
    IsPCAErgodic nbr φ ↔
      ∃ μ : ProbabilityMeasure (I → A),
        ∀ ν : ProbabilityMeasure (I → A),
          Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t] ν) atTop (𝓝 μ) := by
  refine ⟨fun ⟨μ, _, _, htend⟩ ↦ ⟨μ, htend⟩, fun ⟨μ, htend⟩ ↦ ⟨μ, ?_, ?_, htend⟩⟩
  · have hshift : Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t + 1] μ) atTop (𝓝 μ) :=
      (tendsto_add_atTop_iff_nat 1).mpr (htend μ)
    have hcont : Tendsto (fun t : ℕ ↦ (pcaStep nbr φ)^[t + 1] μ) atTop (𝓝 (pcaStep nbr φ μ)) := by
      simp_rw [Function.iterate_succ_apply']
      exact (continuous_pcaStep nbr φ).continuousAt.tendsto.comp (htend μ)
    exact tendsto_nhds_unique hcont hshift
  · exact fun μ' hμ' ↦ tendsto_nhds_unique hμ'.tendsto_iterate (htend μ')

end General

/-- Spatial reflection preserves shift invariance on an additive commutative group. -/
lemma IsShiftInvariant.map_configReflect [AddCommGroup I] [MeasurableSpace A]
    {μ : ProbabilityMeasure (I → A)} (hμ : IsShiftInvariant μ) :
    IsShiftInvariant (μ.map configReflect) := isShiftInvariant_iff.mpr fun y ↦ by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_configShift y) measurable_configReflect]
  have hcomp : configShift (A := A) y ∘ configReflect = configReflect ∘ configShift (-y) := by
    ext η x; simp [add_comm]
  rw [hcomp, ← Measure.map_map measurable_configReflect (measurable_configShift (-y)),
    ← ProbabilityMeasure.toMeasure_map, isShiftInvariant_iff.mp hμ (-y)]

section Symmetries

variable [AddCommGroup I] [Countable I] [Finite ι] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Every stationary measure of an ergodic PCA on a countable additive commutative group is
automatically shift-invariant, by translation equivariance of `pcaStep` and uniqueness. -/
theorem IsPCAErgodic.isShiftInvariant_of_stationary {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) {μ : ProbabilityMeasure (I → A)} (hμ : IsPCAStationary nbr φ μ) :
    IsShiftInvariant μ :=
  isShiftInvariant_iff.mpr fun y ↦ h.stationary_unique (hμ.map_configShift y) hμ

/-- The canonical stationary measure of an ergodic PCA on a countable additive commutative group is
shift-invariant. -/
theorem IsPCAErgodic.isShiftInvariant_stationaryMeasure {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) : IsShiftInvariant h.stationaryMeasure :=
  h.isShiftInvariant_of_stationary h.isPCAStationary_stationaryMeasure

/-- Every stationary measure of an ergodic PCA with shifted reflection symmetry on a countable
additive commutative group is automatically reflection-invariant. -/
theorem IsPCAErgodic.isReflectInvariant_of_stationary_of_symm {nbr : ι → I} {φ : (ι → A) → PMF A}
    (h : IsPCAErgodic nbr φ) {μ : ProbabilityMeasure (I → A)} (hμ : IsPCAStationary nbr φ μ)
    (e : ι ≃ ι) (c : I) (he : ∀ k, -nbr k = nbr (e k) + c) (hφ : ∀ w : ι → A, φ (w ∘ e) = φ w) :
    IsReflectInvariant μ := by
  have hshift : IsShiftInvariant μ := h.isShiftInvariant_of_stationary hμ
  have hrefl_stat : IsPCAStationary nbr φ (μ.map configReflect) := by
    rw [isPCAStationary_iff]
    have hstep_shift : IsShiftInvariant (pcaStep nbr φ (μ.map configReflect)) :=
      hshift.map_configReflect.pcaStep nbr φ
    have hsymm := pcaStep_map_configReflect_of_symm nbr φ μ e c he hφ
    rw [hμ.pcaStep_eq, isShiftInvariant_iff.mp hstep_shift c] at hsymm
    exact hsymm.symm
  exact isReflectInvariant_iff.mpr (h.stationary_unique hrefl_stat hμ)

end Symmetries

end Ergodicity

/-! ### Krylov–Bogolyubov Cesàro averaging and invariant closed subsets -/

section KrylovBogolyubov

variable {I ι A : Type*}

private lemma weight_ne_top_of_sum_eq_one {J : Type*} {s : Finset J} {w : J → ℝ≥0∞}
    (hw : ∑ j ∈ s, w j = 1) {j : J} (hj : j ∈ s) : w j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hj)

/-- Real-valued set evaluation of `PaperLib.ProbabilityTheory.probConvexAvg`. -/
lemma probConvexAvg_real_apply {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μs : J → ProbabilityMeasure Ω) (E : Set Ω) :
    (probConvexAvg s w hw μs : Measure Ω).real E =
      ∑ j ∈ s, (w j).toReal * (μs j : Measure Ω).real E := by
  rw [measureReal_def, probConvexAvg_apply, ENNReal.toReal_sum fun j hj ↦
    ENNReal.mul_ne_top (weight_ne_top_of_sum_eq_one hw hj) (measure_ne_top (μs j : Measure Ω) E)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.toReal_mul, measureReal_def]

private lemma integrable_finset_sum_smul_measure {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∀ j ∈ s, w j ≠ ⊤)
    (μs : J → Measure Ω) {f : Ω → ℝ} (hf : ∀ j ∈ s, Integrable f (μs j)) :
    Integrable f (∑ j ∈ s, w j • μs j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j s)).smul_measure
      (hw j (Finset.mem_insert_self j s))).add_measure
      (ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))

private lemma integral_finset_sum_smul_measure {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∀ j ∈ s, w j ≠ ⊤)
    (μs : J → Measure Ω) {f : Ω → ℝ} (hf : ∀ j ∈ s, Integrable f (μs j)) :
    ∫ x, f x ∂(∑ j ∈ s, w j • μs j) = ∑ j ∈ s, (w j).toReal * ∫ x, f x ∂(μs j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hwj := hw j (Finset.mem_insert_self j s)
    have hfj := hf j (Finset.mem_insert_self j s)
    have hws : ∀ k ∈ s, w k ≠ ⊤ := fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    have hfs : ∀ k ∈ s, Integrable f (μs k) := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, integral_add_measure (hfj.smul_measure hwj)
      (integrable_finset_sum_smul_measure s w hws μs hfs), integral_smul_measure, smul_eq_mul,
      ih hws hfs]

/-- Bochner integral of a real-valued function against
`PaperLib.ProbabilityTheory.probConvexAvg`. -/
lemma integral_probConvexAvg {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1) (μs : J → ProbabilityMeasure Ω)
    {f : Ω → ℝ} (hf : ∀ j ∈ s, Integrable f (μs j : Measure Ω)) :
    ∫ x, f x ∂(probConvexAvg s w hw μs : Measure Ω) =
      ∑ j ∈ s, (w j).toReal * ∫ x, f x ∂(μs j : Measure Ω) := by
  rw [toMeasure_probConvexAvg]
  exact integral_finset_sum_smul_measure s w (fun j hj ↦ weight_ne_top_of_sum_eq_one hw hj)
    (fun j ↦ (μs j : Measure Ω)) hf

private lemma comp_finset_sum_smul {J α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (s : Finset J) (w : J → ℝ≥0∞) (μs : J → Measure α) :
    κ ∘ₘ (∑ j ∈ s, w j • μs j) = ∑ j ∈ s, w j • (κ ∘ₘ μs j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext E hE; simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.comp_add, Measure.comp_smul, ih]

section ConvexAndCesaro

variable [Add I] [Finite ι] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Binary convex linearity of `PaperLib.ProbabilityTheory.pcaStep`. -/
lemma pcaStep_convexComb (nbr : ι → I) (φ : (ι → A) → PMF A) {a b : ℝ≥0∞} (hab : a + b = 1)
    (μ ν : ProbabilityMeasure (I → A)) :
    pcaStep nbr φ (ProbabilityMeasure.convexComb hab μ ν) =
      ProbabilityMeasure.convexComb hab (pcaStep nbr φ μ) (pcaStep nbr φ ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_pcaStep, ProbabilityMeasure.toMeasure_convexComb,
    ProbabilityMeasure.toMeasure_convexComb, Measure.comp_add, Measure.comp_smul,
    Measure.comp_smul, toMeasure_pcaStep, toMeasure_pcaStep]

/-- Finite convex linearity of `PaperLib.ProbabilityTheory.pcaStep` over `probConvexAvg`. -/
theorem pcaStep_probConvexAvg {J : Type*} (nbr : ι → I) (φ : (ι → A) → PMF A)
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μs : J → ProbabilityMeasure (I → A)) :
    pcaStep nbr φ (probConvexAvg s w hw μs) =
      probConvexAvg s w hw (fun j ↦ pcaStep nbr φ (μs j)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_pcaStep, toMeasure_probConvexAvg, toMeasure_probConvexAvg, comp_finset_sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toMeasure_pcaStep]

/-- Binary convex combinations preserve PCA stationarity. -/
lemma IsPCAStationary.convexComb {nbr : ι → I} {φ : (ι → A) → PMF A} {a b : ℝ≥0∞}
    (hab : a + b = 1) {μ ν : ProbabilityMeasure (I → A)}
    (hμ : IsPCAStationary nbr φ μ) (hν : IsPCAStationary nbr φ ν) :
    IsPCAStationary nbr φ (ProbabilityMeasure.convexComb hab μ ν) := by
  rw [isPCAStationary_iff, pcaStep_convexComb, hμ.pcaStep_eq, hν.pcaStep_eq]

/-- Finite convex averages `probConvexAvg` preserve PCA stationarity. -/
lemma IsPCAStationary.probConvexAvg {J : Type*} {nbr : ι → I} {φ : (ι → A) → PMF A}
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μs : J → ProbabilityMeasure (I → A)) (hstat : ∀ j ∈ s, IsPCAStationary nbr φ (μs j)) :
    IsPCAStationary nbr φ (probConvexAvg s w hw μs) := by
  rw [isPCAStationary_iff, pcaStep_probConvexAvg]
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_probConvexAvg, toMeasure_probConvexAvg]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(hstat j hj).pcaStep_eq]

/-- Krylov–Bogolyubov Cesàro time average `(n + 1)⁻¹ ∑_{t=0}^n (pcaStep nbr φ)^[t] ν` of the
first `n + 1` PCA iterates starting at `ν`. -/
noncomputable def pcaCesaroAvg (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) : ProbabilityMeasure (I → A) :=
  probConvexAvg (Finset.range (n + 1)) (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top (n + 1)))
    (fun t ↦ (pcaStep nbr φ)^[t] ν)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.pcaCesaroAvg`. -/
lemma pcaCesaroAvg_def (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) :
    pcaCesaroAvg nbr φ n ν =
      probConvexAvg (Finset.range (n + 1)) (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top (n + 1)))
        (fun t ↦ (pcaStep nbr φ)^[t] ν) := by rfl

/-- Underlying measure of `PaperLib.ProbabilityTheory.pcaCesaroAvg`. -/
lemma toMeasure_pcaCesaroAvg (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) :
    (pcaCesaroAvg nbr φ n ν : Measure (I → A)) =
      ∑ t ∈ Finset.range (n + 1),
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • (((pcaStep nbr φ)^[t] ν : ProbabilityMeasure (I → A)) :
          Measure (I → A)) := by
  rw [pcaCesaroAvg_def, toMeasure_probConvexAvg]

/-- At horizon `n = 0`, `pcaCesaroAvg` returns the initial probability measure `ν`. -/
@[simp, grind =]
lemma pcaCesaroAvg_zero (nbr : ι → I) (φ : (ι → A) → PMF A) (ν : ProbabilityMeasure (I → A)) :
    pcaCesaroAvg nbr φ 0 ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective; simp [toMeasure_pcaCesaroAvg]

/-- Every Cesàro average starting from a stationary measure `μ` equals `μ`. -/
lemma IsPCAStationary.pcaCesaroAvg_eq {nbr : ι → I} {φ : (ι → A) → PMF A}
    {μ : ProbabilityMeasure (I → A)} (h : IsPCAStationary nbr φ μ) (n : ℕ) :
    pcaCesaroAvg nbr φ n μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_pcaCesaroAvg]
  simp_rw [h.iterate]
  rw [← Finset.sum_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (ENNReal.natCast_ne_top (n + 1)), one_smul]

private lemma toReal_pcaCesaroWeight (n : ℕ) :
    (((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = ((n : ℝ) + 1)⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]

/-- Real-valued probability of a set `E` under `pcaCesaroAvg nbr φ n ν`. -/
lemma pcaCesaroAvg_real_apply (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) (E : Set (I → A)) :
    (pcaCesaroAvg nbr φ n ν : Measure (I → A)).real E =
      ((n : ℝ) + 1)⁻¹ *
        ∑ t ∈ Finset.range (n + 1), ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real E := by
  rw [pcaCesaroAvg_def, probConvexAvg_real_apply]
  simp_rw [toReal_pcaCesaroWeight, ← Finset.mul_sum]

/-- Telescoping bound on the one-step shift of `pcaCesaroAvg` on any event `E : Set (I → A)`. -/
lemma abs_pcaStep_pcaCesaroAvg_real_sub_le (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) (E : Set (I → A)) :
    |(pcaStep nbr φ (pcaCesaroAvg nbr φ n ν) : Measure (I → A)).real E -
        (pcaCesaroAvg nbr φ n ν : Measure (I → A)).real E| ≤ 2 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [pcaCesaroAvg_def, pcaStep_probConvexAvg, probConvexAvg_real_apply, probConvexAvg_real_apply]
  simp_rw [toReal_pcaCesaroWeight, ← Function.iterate_succ_apply' (pcaStep nbr φ),
    ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  let u : ℕ → ℝ := fun t ↦ ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real E
  change |((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), (u (t + 1) - u t)| ≤ 2 / ((n : ℝ) + 1)
  rw [Finset.sum_range_sub u (n + 1), abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hu_le : ∀ t, |u t| ≤ 1 := fun t ↦
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have hdiff : |u (n + 1) - u 0| ≤ 2 :=
    (abs_sub (u (n + 1)) (u 0)).trans (by linarith [hu_le (n + 1), hu_le 0])
  calc
    ((n : ℝ) + 1)⁻¹ * |u (n + 1) - u 0|
      ≤ ((n : ℝ) + 1)⁻¹ * 2 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hpos.le)
    _ = 2 / ((n : ℝ) + 1) := by ring

/-- Telescoping `2 / (n + 1)` cylinder discrepancy bound for `pcaCesaroAvg`. -/
theorem abs_pcaStep_pcaCesaroAvg_cylinder_real_sub_le (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) (S : Finset I) (a : ↥S → A) :
    |(pcaStep nbr φ (pcaCesaroAvg nbr φ n ν) : Measure (I → A)).real (configEqCylinder S a) -
        (pcaCesaroAvg nbr φ n ν : Measure (I → A)).real (configEqCylinder S a)| ≤
      2 / ((n : ℝ) + 1) :=
  abs_pcaStep_pcaCesaroAvg_real_sub_le nbr φ n ν (configEqCylinder S a)

end ConvexAndCesaro

private lemma tendsto_two_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using h1.const_mul 2

section ClusterPoints

variable [Add I] [Countable I] [Finite ι] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Integral of a continuous observable `f : C(I → A, ℝ)` against `pcaCesaroAvg nbr φ n ν`. -/
lemma integral_pcaCesaroAvg_continuousMap (nbr : ι → I) (φ : (ι → A) → PMF A) (n : ℕ)
    (ν : ProbabilityMeasure (I → A)) (f : C(I → A, ℝ)) :
    ∫ η, f η ∂(pcaCesaroAvg nbr φ n ν : Measure (I → A)) =
      ((n : ℝ) + 1)⁻¹ *
        ∑ t ∈ Finset.range (n + 1),
          ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A)) := by
  rw [pcaCesaroAvg_def, integral_probConvexAvg _ _ _ _ (f := ⇑f) fun t _ ↦
    (BoundedContinuousFunction.mkOfCompact f).integrable _]
  simp_rw [toReal_pcaCesaroWeight, ← Finset.mul_sum]

/-- Every weak cluster point of the Krylov–Bogolyubov Cesàro sequence `pcaCesaroAvg nbr φ n ν` as
`n → ∞` is stationary for the PCA `(nbr, φ)`. -/
theorem isPCAStationary_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν)) :
    IsPCAStationary nbr φ μ := by
  obtain ⟨U, hU, htend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have htend_step : Tendsto (fun n ↦ pcaStep nbr φ (pcaCesaroAvg nbr φ n ν)) U
      (𝓝 (pcaStep nbr φ μ)) :=
    (continuous_pcaStep nbr φ).continuousAt.tendsto.comp htend
  rw [isPCAStationary_iff_forall_cylinder_real]
  intro S a
  have hlim_sub := (tendsto_probabilityMeasure_iff_forall_cylinder.mp htend_step S a).sub
    (tendsto_probabilityMeasure_iff_forall_cylinder.mp htend S a)
  have hzero_atTop :
      Tendsto (fun n ↦
          (pcaStep nbr φ (pcaCesaroAvg nbr φ n ν) : Measure (I → A)).real (configEqCylinder S a) -
            (pcaCesaroAvg nbr φ n ν : Measure (I → A)).real (configEqCylinder S a))
        atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_pcaStep_pcaCesaroAvg_cylinder_real_sub_le nbr φ n ν S a)
      tendsto_two_div_nat_add_one
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub (hzero_atTop.mono_left hU))

/-- Krylov–Bogolyubov compactness: for every initial probability measure `ν` on `I → A`, the
Cesàro averages `pcaCesaroAvg nbr φ n ν` admit at least one weak cluster point as `n → ∞`, and
every such cluster point is stationary for `(nbr, φ)`. -/
theorem exists_clusterPt_pcaCesaroAvg (nbr : ι → I) (φ : (ι → A) → PMF A)
    (ν : ProbabilityMeasure (I → A)) :
    ∃ μ : ProbabilityMeasure (I → A),
      MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν) ∧ IsPCAStationary nbr φ μ := by
  obtain ⟨μ, -, hcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop)
    (u := fun n ↦ pcaCesaroAvg nbr φ n ν) (le_principal_iff.mpr univ_mem)
  exact ⟨μ, hcl, isPCAStationary_of_mapClusterPt_pcaCesaroAvg hcl⟩

/-- Krylov–Bogolyubov existence theorem: every PCA on `I → A` over a countable index set `I` and
nonempty finite discrete alphabet `A` admits at least one stationary probability measure. -/
theorem exists_isPCAStationary [Nonempty A] (nbr : ι → I) (φ : (ι → A) → PMF A) :
    ∃ μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ := by
  let ν : ProbabilityMeasure (I → A) :=
    ⟨Measure.dirac (fun _ ↦ Classical.arbitrary A), inferInstance⟩
  exact (exists_clusterPt_pcaCesaroAvg nbr φ ν).imp fun _ h ↦ h.2

/-- Krylov–Bogolyubov theorem on closed subsets: if `K` is weakly closed in
`ProbabilityMeasure (I → A)` and contains `pcaCesaroAvg nbr φ n ν` for all `n : ℕ`, then `K`
contains a stationary cluster point of `pcaCesaroAvg nbr φ n ν`. -/
theorem exists_isPCAStationary_mem_of_isClosed (nbr : ι → I) (φ : (ι → A) → PMF A)
    (ν : ProbabilityMeasure (I → A)) {K : Set (ProbabilityMeasure (I → A))} (hK : IsClosed K)
    (hmem : ∀ n : ℕ, pcaCesaroAvg nbr φ n ν ∈ K) :
    ∃ μ ∈ K,
      MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν) ∧ IsPCAStationary nbr φ μ := by
  obtain ⟨μ, hcl, hstat⟩ := exists_clusterPt_pcaCesaroAvg nbr φ ν
  exact ⟨μ, hK.mem_of_mapClusterPt hcl (Eventually.of_forall hmem), hcl, hstat⟩

/-- Unique ergodicity for Cesàro averages: if `μ` is the unique stationary probability measure of
`(nbr, φ)`, then `pcaCesaroAvg nbr φ n ν` converges weakly to `μ` as `n → ∞` from every initial
law `ν`. -/
theorem tendsto_pcaCesaroAvg_of_unique_stationary {nbr : ι → I} {φ : (ι → A) → PMF A}
    {μ : ProbabilityMeasure (I → A)} (huniq : ∀ μ', IsPCAStationary nbr φ μ' → μ' = μ)
    (ν : ProbabilityMeasure (I → A)) :
    Tendsto (fun n ↦ pcaCesaroAvg nbr φ n ν) atTop (𝓝 μ) :=
  tendsto_nhds_of_unique_mapClusterPt fun μ' hcl ↦
    huniq μ' (isPCAStationary_of_mapClusterPt_pcaCesaroAvg hcl)

/-- Lower continuous-observable bound transfer at a Cesàro weak cluster point: if
`c ≤ ∫ η, f η ∂((pcaStep nbr φ)^[t] ν)` for all `t : ℕ`, then `c ≤ ∫ η, f η ∂μ` at any weak
cluster point `μ` of `pcaCesaroAvg nbr φ n ν`. -/
theorem le_integral_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν)) (f : C(I → A, ℝ)) {c : ℝ}
    (hc : ∀ t : ℕ, c ≤ ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A))) :
    c ≤ ∫ η, f η ∂(μ : Measure (I → A)) := by
  obtain ⟨U, _, htend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hint_tend :
      Tendsto (fun n ↦ ∫ η, f η ∂(pcaCesaroAvg nbr φ n ν : Measure (I → A))) U
        (𝓝 (∫ η, f η ∂(μ : Measure (I → A)))) :=
    (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp htend
  refine ge_of_tendsto hint_tend (Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [integral_pcaCesaroAvg_continuousMap]
  have hsum : ((n : ℝ) + 1) * c ≤
      ∑ t ∈ Finset.range (n + 1), ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A)) := by
    calc
      ((n : ℝ) + 1) * c = ∑ _ ∈ Finset.range (n + 1), c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ t ∈ Finset.range (n + 1), ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A)) :=
        Finset.sum_le_sum fun t _ ↦ hc t
  calc
    c = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * c) := by field_simp
    _ ≤ ((n : ℝ) + 1)⁻¹ *
          ∑ t ∈ Finset.range (n + 1), ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

/-- Upper continuous-observable bound transfer at a Cesàro weak cluster point: if
`∫ η, f η ∂((pcaStep nbr φ)^[t] ν) ≤ c` for all `t : ℕ`, then `∫ η, f η ∂μ ≤ c` at any weak
cluster point `μ` of `pcaCesaroAvg nbr φ n ν`. -/
theorem integral_le_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν)) (f : C(I → A, ℝ)) {c : ℝ}
    (hc : ∀ t : ℕ, ∫ η, f η ∂((pcaStep nbr φ)^[t] ν : Measure (I → A)) ≤ c) :
    ∫ η, f η ∂(μ : Measure (I → A)) ≤ c := by
  have hneg := le_integral_of_mapClusterPt_pcaCesaroAvg hcl (-f) (c := -c) fun t ↦ by
    change -c ≤ ∫ η, -(f η) ∂((pcaStep nbr φ)^[t] ν : Measure (I → A))
    rw [integral_neg]; exact neg_le_neg (hc t)
  change ∫ η, -(f η) ∂(μ : Measure (I → A)) ≥ -c at hneg
  rw [integral_neg] at hneg; linarith

/-- Lower pointwise-cylinder probability bound transfer at a Cesàro weak cluster point. -/
theorem le_cylinder_real_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν))
    (S : Finset I) (a : ↥S → A) {c : ℝ}
    (hc : ∀ t : ℕ, c ≤ ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real (configEqCylinder S a)) :
    c ≤ (μ : Measure (I → A)).real (configEqCylinder S a) := by
  rw [← integral_configEqCylinderIndicator]
  refine le_integral_of_mapClusterPt_pcaCesaroAvg hcl (configEqCylinderIndicator S a) fun t ↦ ?_
  rw [integral_configEqCylinderIndicator]; exact hc t

/-- Upper pointwise-cylinder probability bound transfer at a Cesàro weak cluster point. -/
theorem cylinder_real_le_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν))
    (S : Finset I) (a : ↥S → A) {c : ℝ}
    (hc : ∀ t : ℕ, ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real (configEqCylinder S a) ≤ c) :
    (μ : Measure (I → A)).real (configEqCylinder S a) ≤ c := by
  rw [← integral_configEqCylinderIndicator]
  refine integral_le_of_mapClusterPt_pcaCesaroAvg hcl (configEqCylinderIndicator S a) fun t ↦ ?_
  rw [integral_configEqCylinderIndicator]; exact hc t

/-- Lower single-site probability bound transfer at a Cesàro weak cluster point. -/
theorem le_configAt_real_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν)) (x : I) (b : A) {c : ℝ}
    (hc : ∀ t : ℕ, c ≤ ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real (configAt x b)) :
    c ≤ (μ : Measure (I → A)).real (configAt x b) := by
  rw [configAt_eq_configEqCylinder]
  refine le_cylinder_real_of_mapClusterPt_pcaCesaroAvg hcl {x} (fun _ ↦ b) fun t ↦ ?_
  rw [← configAt_eq_configEqCylinder]; exact hc t

/-- Upper single-site probability bound transfer at a Cesàro weak cluster point. -/
theorem configAt_real_le_of_mapClusterPt_pcaCesaroAvg {nbr : ι → I} {φ : (ι → A) → PMF A}
    {ν μ : ProbabilityMeasure (I → A)}
    (hcl : MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν)) (x : I) (b : A) {c : ℝ}
    (hc : ∀ t : ℕ, ((pcaStep nbr φ)^[t] ν : Measure (I → A)).real (configAt x b) ≤ c) :
    (μ : Measure (I → A)).real (configAt x b) ≤ c := by
  rw [configAt_eq_configEqCylinder]
  refine cylinder_real_le_of_mapClusterPt_pcaCesaroAvg hcl {x} (fun _ ↦ b) fun t ↦ ?_
  rw [← configAt_eq_configEqCylinder]; exact hc t

end ClusterPoints

section ShiftAlgebraic

variable [AddCommGroup I] [Finite ι] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Iterates of `pcaStep nbr φ` preserve shift invariance on an additive commutative group. -/
lemma IsShiftInvariant.iterate_pcaStep (nbr : ι → I) (φ : (ι → A) → PMF A)
    {ν : ProbabilityMeasure (I → A)} (hν : IsShiftInvariant ν) (t : ℕ) :
    IsShiftInvariant ((PaperLib.ProbabilityTheory.pcaStep nbr φ)^[t] ν) := by
  induction t with
  | zero => exact hν
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.pcaStep nbr φ

/-- Krylov–Bogolyubov Cesàro averages preserve shift invariance on an additive commutative group. -/
lemma IsShiftInvariant.pcaCesaroAvg (nbr : ι → I) (φ : (ι → A) → PMF A)
    {ν : ProbabilityMeasure (I → A)} (hν : IsShiftInvariant ν) (n : ℕ) :
    IsShiftInvariant (PaperLib.ProbabilityTheory.pcaCesaroAvg nbr φ n ν) :=
  IsShiftInvariant.probConvexAvg _ _ _ _ fun t _ ↦ IsShiftInvariant.iterate_pcaStep nbr φ hν t

end ShiftAlgebraic

section InvariantExistence

variable [AddCommGroup I] [Countable I] [Finite ι] [Finite A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Starting from any shift-invariant initial measure `ν` on a countable additive commutative
group, `pcaCesaroAvg nbr φ n ν` admits a shift-invariant stationary weak cluster point. -/
theorem exists_shiftInvariant_stationary_of_isShiftInvariant (nbr : ι → I) (φ : (ι → A) → PMF A)
    {ν : ProbabilityMeasure (I → A)} (hν : IsShiftInvariant ν) :
    ∃ μ : ProbabilityMeasure (I → A),
      IsPCAStationary nbr φ μ ∧ IsShiftInvariant μ ∧
        MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν) := by
  obtain ⟨μ, hmem, hcl, hstat⟩ := exists_isPCAStationary_mem_of_isClosed nbr φ ν
    isClosed_isShiftInvariant (fun n ↦ IsShiftInvariant.pcaCesaroAvg nbr φ hν n)
  exact ⟨μ, hstat, hmem, hcl⟩

/-- Every PCA over a countable additive commutative group `I` and nonempty finite discrete alphabet
`A` admits a shift-invariant stationary probability measure. -/
theorem exists_shiftInvariant_stationary [Nonempty A] (nbr : ι → I) (φ : (ι → A) → PMF A) :
    ∃ μ : ProbabilityMeasure (I → A), IsPCAStationary nbr φ μ ∧ IsShiftInvariant μ := by
  let ν : ProbabilityMeasure (I → A) :=
    ⟨Measure.dirac (fun _ ↦ Classical.arbitrary A), inferInstance⟩
  have hν : IsShiftInvariant ν := isShiftInvariant_iff.mpr fun y ↦ by
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
    simp only [ν, ProbabilityMeasure.coe_mk, Measure.map_dirac' (measurable_configShift y)]
    exact congrArg Measure.dirac (by ext x; simp)
  obtain ⟨μ, hstat, hshift, _⟩ := exists_shiftInvariant_stationary_of_isShiftInvariant nbr φ hν
  exact ⟨μ, hstat, hshift⟩

/-- Starting from any shift- and reflection-invariant initial probability measure `ν` on a
countable additive commutative group, a PCA satisfying shifted reflection symmetry admits a
stationary weak cluster point of `pcaCesaroAvg nbr φ n ν` that is both shift- and
reflection-invariant. -/
theorem exists_shift_and_reflect_invariant_stationary_of_symm (nbr : ι → I) (φ : (ι → A) → PMF A)
    {ν : ProbabilityMeasure (I → A)} (hshift : IsShiftInvariant ν) (hrefl : IsReflectInvariant ν)
    (e : ι ≃ ι) (c : I) (he : ∀ k, -nbr k = nbr (e k) + c) (hφ : ∀ w : ι → A, φ (w ∘ e) = φ w) :
    ∃ μ : ProbabilityMeasure (I → A),
      IsPCAStationary nbr φ μ ∧ IsShiftInvariant μ ∧ IsReflectInvariant μ ∧
        MapClusterPt μ atTop (fun n ↦ pcaCesaroAvg nbr φ n ν) := by
  have hiter : ∀ t : ℕ, IsShiftInvariant ((pcaStep nbr φ)^[t] ν) ∧
      IsReflectInvariant ((pcaStep nbr φ)^[t] ν) := fun t ↦ by
    induction t with
    | zero => exact ⟨hshift, hrefl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.2.pcaStep_of_symm nbr φ ih.1 e c he hφ
  have hcesaro : ∀ n : ℕ, pcaCesaroAvg nbr φ n ν ∈
      {μ : ProbabilityMeasure (I → A) | IsShiftInvariant μ ∧ IsReflectInvariant μ} := fun n ↦
    ⟨IsShiftInvariant.probConvexAvg _ _ _ _ fun t _ ↦ (hiter t).1,
      IsReflectInvariant.probConvexAvg _ _ _ _ fun t _ ↦ (hiter t).2⟩
  obtain ⟨μ, ⟨hμ_shift, hμ_refl⟩, hcl, hstat⟩ := exists_isPCAStationary_mem_of_isClosed nbr φ ν
    (isClosed_isShiftInvariant.inter isClosed_isReflectInvariant) hcesaro
  exact ⟨μ, hstat, hμ_shift, hμ_refl, hcl⟩

end InvariantExistence

end KrylovBogolyubov

/-! ### Concrete ergodicity and non-ergodicity witnesses on `ℤ → Bool` -/

section Witnesses

variable {I ι A : Type*}

/-- Homogeneous product probability measure `⨂_{x : I} p.toMeasure` on `I → A` induced by a
single-site law `p : PMF A`. -/
noncomputable def productPMFMeasure (I : Type*) {A : Type*} [MeasurableSpace A] (p : PMF A) :
    ProbabilityMeasure (I → A) :=
  ⟨Measure.infinitePi (fun _ : I ↦ p.toMeasure), inferInstance⟩

/-- Underlying measure of `PaperLib.ProbabilityTheory.productPMFMeasure`. -/
lemma toMeasure_productPMFMeasure (I : Type*) {A : Type*} [MeasurableSpace A] (p : PMF A) :
    (productPMFMeasure I p : Measure (I → A)) = Measure.infinitePi (fun _ : I ↦ p.toMeasure) := by
  rfl

/-- Pointwise-cylinder probability under `productPMFMeasure I p`. -/
@[simp, grind =]
lemma productPMFMeasure_apply_configEqCylinder [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : PMF A) (S : Finset I) (a : ↥S → A) :
    (productPMFMeasure I p : Measure (I → A)) (configEqCylinder S a) = ∏ x : ↥S, p (a x) := by
  classical
  rw [toMeasure_productPMFMeasure, configEqCylinder_eq_configCylinder, configCylinder_eq_pi,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Finset.prod_attach S, ← Finset.prod_coe_sort_eq_attach]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp [x.2, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- A memoryless constant PCA rule `fun _ ↦ p` maps every probability measure `ν` in one step to
the homogeneous product measure `productPMFMeasure I p`. -/
theorem pcaStep_const [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (p : PMF A) (ν : ProbabilityMeasure (I → A)) :
    pcaStep nbr (fun _ ↦ p) ν = productPMFMeasure I p := by
  refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
  rw [pcaStep_apply_configEqCylinder, productPMFMeasure_apply_configEqCylinder, lintegral_const,
    measure_univ, mul_one]

/-- Every memoryless constant PCA rule `fun _ ↦ p` is ergodic, with unique stationary measure
`productPMFMeasure I p` reached in a single step from any initial law. -/
theorem isPCAErgodic_const [Add I] [Countable I] [Finite ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (p : PMF A) : IsPCAErgodic nbr (fun _ ↦ p) := by
  refine ⟨productPMFMeasure I p, pcaStep_const nbr p _, fun μ' hμ' ↦ ?_, fun ν ↦ ?_⟩
  · rw [← hμ'.pcaStep_eq, pcaStep_const]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Function.iterate_succ_apply', pcaStep_const]

/-- One step of the single-site deterministic identity PCA `(fun _ : Fin 1 ↦ 0, w ↦ PMF.pure (w 0))`
leaves every probability measure `ν` on `I → A` unchanged. -/
theorem pcaStep_identity [AddZeroClass I] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ν : ProbabilityMeasure (I → A)) :
    pcaStep (fun _ : Fin 1 ↦ (0 : I)) (fun w : Fin 1 → A ↦ PMF.pure (w 0)) ν = ν := by
  classical
  refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
  rw [pcaStep_apply_configEqCylinder]
  have hpt : (fun η : I → A ↦
        ∏ x : ↥S, (PMF.pure (η (x.1 + (0 : I)))) (a x)) =
      (configEqCylinder S a).indicator 1 := by
    ext η
    by_cases hη : η ∈ configEqCylinder S a
    · rw [Set.indicator_of_mem hη, Pi.one_apply]
      refine Finset.prod_eq_one fun x _ ↦ ?_
      have hx : η x.1 = a x := mem_configEqCylinder_iff.mp hη x
      simp [hx]
    · rw [Set.indicator_of_notMem hη]
      have hex : ∃ x : ↥S, η x.1 ≠ a x := by
        by_contra hall; push Not at hall; exact hη (mem_configEqCylinder_iff.mpr hall)
      obtain ⟨x₀, hx₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      simp [Ne.symm hx₀]
  rw [hpt, lintegral_indicator_one (measurableSet_configEqCylinder S a)]

/-- Every probability measure `ν` on `I → A` is stationary for the single-site deterministic
identity PCA. -/
theorem isPCAStationary_identity [AddZeroClass I] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (ν : ProbabilityMeasure (I → A)) :
    IsPCAStationary (fun _ : Fin 1 ↦ (0 : I)) (fun w : Fin 1 → A ↦ PMF.pure (w 0)) ν :=
  pcaStep_identity ν

/-- Non-vacuity witness on `ℤ → Bool`: there exists an ergodic single-site PCA (realized by the
memoryless fair Bernoulli(`1/2`) rule). -/
theorem exists_isPCAErgodic_bool :
    ∃ (nbr : Fin 1 → ℤ) (φ : (Fin 1 → Bool) → PMF Bool), IsPCAErgodic nbr φ := by
  let fairCoin : PMF Bool :=
    pmfOfStochasticRow (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by simp)
  exact ⟨fun _ ↦ 0, fun _ ↦ fairCoin, isPCAErgodic_const (fun _ : Fin 1 ↦ (0 : ℤ)) fairCoin⟩

/-- The deterministic single-site identity PCA on `ℤ → Bool` is not ergodic, since it admits
distinct stationary probability measures. -/
theorem not_isPCAErgodic_identity_bool :
    ¬ IsPCAErgodic (fun _ : Fin 1 ↦ (0 : ℤ)) (fun w : Fin 1 → Bool ↦ PMF.pure (w 0)) := by
  intro herg
  obtain ⟨_, μ₁, μ₂, _, _, _, _, _, _, hne, _⟩ := exists_nontrivial_shift_and_reflect_separation
  exact hne (herg.stationary_unique (isPCAStationary_identity μ₁) (isPCAStationary_identity μ₂))

/-- Sharpness of `IsPCAErgodic.isShiftInvariant_of_stationary`: without ergodicity, the
translation-equivariant identity PCA on `ℤ → Bool` admits a stationary probability measure that is
not shift-invariant. -/
theorem exists_stationary_not_isShiftInvariant_identity_bool :
    ∃ μ : ProbabilityMeasure (ℤ → Bool),
      IsPCAStationary (fun _ : Fin 1 ↦ (0 : ℤ)) (fun w : Fin 1 → Bool ↦ PMF.pure (w 0)) μ ∧
        ¬ IsShiftInvariant μ := by
  obtain ⟨_, _, μ₂, _, _, _, hns, _, _, _, _⟩ := exists_nontrivial_shift_and_reflect_separation
  exact ⟨μ₂, isPCAStationary_identity μ₂, hns⟩

end Witnesses

end PaperLib.ProbabilityTheory
