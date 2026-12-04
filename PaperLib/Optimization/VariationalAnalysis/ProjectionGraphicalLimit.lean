/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Geometry.Euclidean.MedialAxis

/-!
# Painlevé–Kuratowski Set Convergence, Graphical Convergence, and Nearest-Point Projections

This module develops Painlevé–Kuratowski convergence of sequences of sets, graphical convergence
of set-valued maps, product nearest-point projections in Hilbert spaces, and Rockafellar–Wets
Exercise 5.35 on the equivalence between graphical convergence of metric projections and set
convergence of closed sets in proper real inner product spaces:

1. **Painlevé–Kuratowski set convergence**: `VariationalAnalysis.IsSetSeqConvergent`, equality of
   Kuratowski lower and upper limits (`IsSetSeqConvergent.seqSetLiminf_eq`,
   `IsSetSeqConvergent.seqSetLimsup_eq`), automatic closedness of limits
   (`isClosed_of_isSetSeqConvergent`), constant-sequence and closure-invariance lemmas, topological
   invariance under homeomorphisms and linear isometries (`isSetSeqConvergent_image_homeomorph`,
   `isSetSeqConvergent_image_linearIsometryEquiv`), and the first-countable sequential
   characterization (`isSetSeqConvergent_iff_seq`).
2. **Graphical convergence of set-valued maps**: `VariationalAnalysis.IsGraphicallyConvergent`,
   closedness of limit graphs (`isClosed_graph_of_isGraphicallyConvergent`), the first-countable
   pointwise-sequence characterization (`isGraphicallyConvergent_iff_pointwise`), and conjugation
   invariance under homeomorphisms and linear isometry equivalences
   (`isGraphicallyConvergent_conj_homeomorph`,
   `isGraphicallyConvergent_conj_linearIsometryEquiv`).
3. **Graphical convergence of nearest-point projections (Rockafellar–Wets Exercise 5.35)**:
   unconditional recovery of set convergence from graphical convergence of `nearestPts` on arbitrary
   pseudometric spaces (`isSetSeqConvergent_of_isGraphicallyConvergent_nearestPts`), upper-limit
   closure of projection graphs (`seqSetLimsup_graph_nearestPts_subset`), and the full equivalence
   `isGraphicallyConvergent_nearestPts_iff` for closed sets in proper real inner product spaces via
   `Metric.metricProjSet_combo_eq_singleton` and compactness of closed balls.
4. **Product nearest-point projections on `WithLp 2 (E × F)`**: isometric preimage and image
   formulas (`nearestPts_preimage_isometryEquiv`, `nearestPts_image_isometryEquiv`), exact
   product splitting `nearestPts_prod_univ` for cylindrical sets `{z | z.fst ∈ S}`, the linear
   isometry corollary `nearestPts_preimage_linearIsometryEquiv_prod_univ`, and product set and
   graphical convergence (`isSetSeqConvergent_prod_univ_iff`,
   `isGraphicallyConvergent_nearestPts_prod_univ_iff`).
5. **Explicit examples on `ℝ`**: contracting closed intervals `[-1/(k+1), 1/(k+1)]` converging to
   `{0}` with graphically convergent nearest-point projections (`isSetSeqConvergent_Icc_inv_zero`,
   `isGraphicallyConvergent_nearestPts_Icc_inv_zero`).

## Main declarations

- `VariationalAnalysis.IsSetSeqConvergent`, `VariationalAnalysis.isSetSeqConvergent_def`,
  `VariationalAnalysis.isSetSeqConvergent_iff`,
  `VariationalAnalysis.IsSetSeqConvergent.seqSetLiminf_eq`,
  `VariationalAnalysis.IsSetSeqConvergent.seqSetLimsup_eq`,
  `VariationalAnalysis.isClosed_of_isSetSeqConvergent`,
  `VariationalAnalysis.isSetSeqConvergent_const`,
  `VariationalAnalysis.isSetSeqConvergent_image_homeomorph`,
  `VariationalAnalysis.isSetSeqConvergent_image_linearIsometryEquiv`,
  `VariationalAnalysis.isSetSeqConvergent_iff_seq`.
- `VariationalAnalysis.IsGraphicallyConvergent`,
  `VariationalAnalysis.isGraphicallyConvergent_def`,
  `VariationalAnalysis.isGraphicallyConvergent_iff`,
  `VariationalAnalysis.isGraphicallyConvergent_iff_pointwise`,
  `VariationalAnalysis.isGraphicallyConvergent_conj_linearIsometryEquiv`.
- `VariationalAnalysis.isSetSeqConvergent_of_isGraphicallyConvergent_nearestPts`,
  `VariationalAnalysis.isGraphicallyConvergent_nearestPts_of_isSetSeqConvergent`,
  `VariationalAnalysis.isGraphicallyConvergent_nearestPts_iff`.
- `VariationalAnalysis.nearestPts_prod_univ`,
  `VariationalAnalysis.nearestPts_preimage_linearIsometryEquiv_prod_univ`,
  `VariationalAnalysis.isSetSeqConvergent_prod_univ_iff`,
  `VariationalAnalysis.isGraphicallyConvergent_nearestPts_prod_univ_iff`.
- `VariationalAnalysis.isSetSeqConvergent_Icc_inv_zero`,
  `VariationalAnalysis.isGraphicallyConvergent_nearestPts_Icc_inv_zero`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace VariationalAnalysis

/-! ### Part 1: Painlevé–Kuratowski Set Convergence -/

section SetConvergence

variable {X : Type*} [TopologicalSpace X]

/-- Painlevé–Kuratowski convergence of a sequence of sets `S : ℕ → Set X` to a limit set
`S₀ : Set X`: `seqSetLimsup S ⊆ S₀` and `S₀ ⊆ seqSetLiminf S`. -/
def IsSetSeqConvergent (S : ℕ → Set X) (S₀ : Set X) : Prop :=
  TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S

/-- Definitional unfolding of `VariationalAnalysis.IsSetSeqConvergent`. -/
theorem isSetSeqConvergent_def (S : ℕ → Set X) (S₀ : Set X) :
    IsSetSeqConvergent S S₀ =
      (TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S) := by
  rfl

/-- Logical equivalence unfolding `VariationalAnalysis.IsSetSeqConvergent`. -/
theorem isSetSeqConvergent_iff {S : ℕ → Set X} {S₀ : Set X} :
    IsSetSeqConvergent S S₀ ↔
      TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S := by
  rfl

/-- Extraction of the upper-limit inclusion `seqSetLimsup S ⊆ S₀`. -/
theorem IsSetSeqConvergent.seqSetLimsup_subset {S : ℕ → Set X} {S₀ : Set X}
    (h : IsSetSeqConvergent S S₀) : TopologicalSpace.seqSetLimsup S ⊆ S₀ :=
  (isSetSeqConvergent_iff.mp h).1

/-- Extraction of the lower-limit inclusion `S₀ ⊆ seqSetLiminf S`. -/
theorem IsSetSeqConvergent.subset_seqSetLiminf {S : ℕ → Set X} {S₀ : Set X}
    (h : IsSetSeqConvergent S S₀) : S₀ ⊆ TopologicalSpace.seqSetLiminf S :=
  (isSetSeqConvergent_iff.mp h).2

/-- A Painlevé–Kuratowski limit coincides with the sequential lower limit `seqSetLiminf S`. -/
theorem IsSetSeqConvergent.seqSetLiminf_eq {S : ℕ → Set X} {S₀ : Set X}
    (h : IsSetSeqConvergent S S₀) : TopologicalSpace.seqSetLiminf S = S₀ :=
  subset_antisymm
    ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S).trans h.seqSetLimsup_subset)
    h.subset_seqSetLiminf

/-- A Painlevé–Kuratowski limit coincides with the sequential upper limit `seqSetLimsup S`. -/
theorem IsSetSeqConvergent.seqSetLimsup_eq {S : ℕ → Set X} {S₀ : Set X}
    (h : IsSetSeqConvergent S S₀) : TopologicalSpace.seqSetLimsup S = S₀ :=
  subset_antisymm h.seqSetLimsup_subset
    (h.subset_seqSetLiminf.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S))

/-- Equivalence characterization of `IsSetSeqConvergent` via simultaneous equality with the
lower and upper Kuratowski limits. -/
theorem isSetSeqConvergent_iff_seqSetLiminf_eq_and_seqSetLimsup_eq {S : ℕ → Set X} {S₀ : Set X} :
    IsSetSeqConvergent S S₀ ↔
      TopologicalSpace.seqSetLiminf S = S₀ ∧ TopologicalSpace.seqSetLimsup S = S₀ :=
  ⟨fun h ↦ ⟨h.seqSetLiminf_eq, h.seqSetLimsup_eq⟩,
    fun ⟨hinf, hsup⟩ ↦ isSetSeqConvergent_iff.mpr ⟨hsup.subset, hinf.superset⟩⟩

/-- Any Painlevé–Kuratowski limit set `S₀` in a topological space is closed. -/
theorem isClosed_of_isSetSeqConvergent {S : ℕ → Set X} {S₀ : Set X}
    (h : IsSetSeqConvergent S S₀) : IsClosed S₀ := by
  rw [← h.seqSetLimsup_eq]
  exact TopologicalSpace.isClosed_seqSetLimsup S

/-- A constant sequence `fun _ ↦ A` converges in the Painlevé–Kuratowski sense to `closure A`. -/
theorem isSetSeqConvergent_const_closure (A : Set X) :
    IsSetSeqConvergent (fun _ ↦ A) (closure A) := by
  rw [isSetSeqConvergent_iff, TopologicalSpace.seqSetLimsup_const,
    TopologicalSpace.seqSetLiminf_const]
  exact ⟨subset_rfl, subset_rfl⟩

/-- A constant sequence `fun _ ↦ A` at a closed set `A` converges to `A`. -/
theorem isSetSeqConvergent_const {A : Set X} (hA : IsClosed A) :
    IsSetSeqConvergent (fun _ ↦ A) A := by
  simpa only [hA.closure_eq] using isSetSeqConvergent_const_closure A

/-- Exact characterization of Painlevé–Kuratowski limits of a constant sequence. -/
theorem isSetSeqConvergent_const_iff (A S₀ : Set X) :
    IsSetSeqConvergent (fun _ ↦ A) S₀ ↔ S₀ = closure A := by
  rw [isSetSeqConvergent_iff, TopologicalSpace.seqSetLimsup_const,
    TopologicalSpace.seqSetLiminf_const]
  exact ⟨fun ⟨h1, h2⟩ ↦ subset_antisymm h2 h1, fun h ↦ h ▸ ⟨subset_rfl, subset_rfl⟩⟩

/-- Replacing each term `S k` by `closure (S k)` leaves Painlevé–Kuratowski convergence
unchanged. -/
theorem isSetSeqConvergent_closure_iff {S : ℕ → Set X} {S₀ : Set X} :
    IsSetSeqConvergent (fun k ↦ closure (S k)) S₀ ↔ IsSetSeqConvergent S S₀ := by
  simp only [isSetSeqConvergent_iff, TopologicalSpace.seqSetLimsup_closure,
    TopologicalSpace.seqSetLiminf_closure]

/-- Homeomorphisms commute with `TopologicalSpace.seqSetLiminf`. -/
theorem seqSetLiminf_image_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (S : ℕ → Set X) :
    TopologicalSpace.seqSetLiminf (fun k ↦ φ '' S k) =
      φ '' TopologicalSpace.seqSetLiminf S := by
  ext y
  rw [TopologicalSpace.mem_seqSetLiminf_iff, φ.image_eq_preimage_symm, Set.mem_preimage,
    TopologicalSpace.mem_seqSetLiminf_iff]
  refine ⟨fun hy U hU ↦ (hy (φ.symm ⁻¹' U) (φ.symm.continuous.continuousAt hU)).mono
      fun k ⟨_, hzV, w, hwS, hwz⟩ ↦ ⟨w, by simpa [← hwz] using hzV, hwS⟩,
    fun hy V hV ↦ ?_⟩
  have hU : φ ⁻¹' V ∈ 𝓝 (φ.symm y) :=
    φ.continuous.continuousAt (by simpa [φ.apply_symm_apply] using hV)
  exact (hy (φ ⁻¹' V) hU).mono fun k ⟨x, hxU, hxS⟩ ↦ ⟨φ x, hxU, x, hxS, rfl⟩

/-- Homeomorphisms commute with `TopologicalSpace.seqSetLimsup`. -/
theorem seqSetLimsup_image_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (S : ℕ → Set X) :
    TopologicalSpace.seqSetLimsup (fun k ↦ φ '' S k) =
      φ '' TopologicalSpace.seqSetLimsup S := by
  ext y
  rw [TopologicalSpace.mem_seqSetLimsup_iff, φ.image_eq_preimage_symm, Set.mem_preimage,
    TopologicalSpace.mem_seqSetLimsup_iff]
  refine ⟨fun hy U hU ↦ (hy (φ.symm ⁻¹' U) (φ.symm.continuous.continuousAt hU)).mono
      fun k ⟨_, hzV, w, hwS, hwz⟩ ↦ ⟨w, by simpa [← hwz] using hzV, hwS⟩,
    fun hy V hV ↦ ?_⟩
  have hU : φ ⁻¹' V ∈ 𝓝 (φ.symm y) :=
    φ.continuous.continuousAt (by simpa [φ.apply_symm_apply] using hV)
  exact (hy (φ ⁻¹' V) hU).mono fun k ⟨x, hxU, hxS⟩ ↦ ⟨φ x, hxU, x, hxS, rfl⟩

/-- Painlevé–Kuratowski set convergence is invariant under homeomorphisms. -/
theorem isSetSeqConvergent_image_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    {S : ℕ → Set X} {S₀ : Set X} :
    IsSetSeqConvergent (fun k ↦ φ '' S k) (φ '' S₀) ↔ IsSetSeqConvergent S S₀ := by
  simp only [isSetSeqConvergent_iff, seqSetLimsup_image_homeomorph, seqSetLiminf_image_homeomorph,
    Set.image_subset_image_iff φ.injective]

/-- Painlevé–Kuratowski set convergence is invariant under isometric equivalences. -/
theorem isSetSeqConvergent_image_isometryEquiv {X₁ X₂ : Type*} [PseudoEMetricSpace X₁]
    [PseudoEMetricSpace X₂] (e : X₁ ≃ᵢ X₂) {S : ℕ → Set X₁} {S₀ : Set X₁} :
    IsSetSeqConvergent (fun k ↦ e '' S k) (e '' S₀) ↔ IsSetSeqConvergent S S₀ :=
  isSetSeqConvergent_image_homeomorph e.toHomeomorph

/-- Painlevé–Kuratowski set convergence is invariant under real linear isometry equivalences. -/
theorem isSetSeqConvergent_image_linearIsometryEquiv {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] [Module ℝ H₁] [Module ℝ H₂] (e : H₁ ≃ₗᵢ[ℝ] H₂)
    {S : ℕ → Set H₁} {S₀ : Set H₁} :
    IsSetSeqConvergent (fun k ↦ e '' S k) (e '' S₀) ↔ IsSetSeqConvergent S S₀ :=
  isSetSeqConvergent_image_isometryEquiv e.toIsometryEquiv

/-- Sequential characterization of `IsSetSeqConvergent` in first-countable topological spaces. -/
theorem isSetSeqConvergent_iff_seq [FirstCountableTopology X] {S : ℕ → Set X} {S₀ : Set X} :
    IsSetSeqConvergent S S₀ ↔
      (∀ (x : X) (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ → Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ S (φ k)) → x ∈ S₀) ∧
      (∀ x ∈ S₀, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ k in atTop, u k ∈ S k) := by
  rw [isSetSeqConvergent_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h x φ u hφ hu huS
      exact h (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr ⟨φ, u, hφ, hu, huS⟩)
    · intro h x hx
      obtain ⟨φ, u, hφ, hu, huS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
      exact h x φ u hφ hu huS
  · constructor
    · intro h x hx
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h hx)
    · intro h x hx
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr (h x hx)

end SetConvergence

/-! ### Part 2: Graphical Convergence of Set-Valued Maps -/

section GraphicalConvergence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Graphical convergence of a sequence of set-valued maps `F : ℕ → X → Set Y` to
`F₀ : X → Set Y` (Rockafellar–Wets Definition 5.32), defined as Painlevé–Kuratowski convergence of
their graphs in `X × Y`. -/
def IsGraphicallyConvergent (F : ℕ → X → Set Y) (F₀ : X → Set Y) : Prop :=
  IsSetSeqConvergent (fun k ↦ SetValuedMap.graph (F k)) (SetValuedMap.graph F₀)

/-- Definitional unfolding of `VariationalAnalysis.IsGraphicallyConvergent`. -/
theorem isGraphicallyConvergent_def (F : ℕ → X → Set Y) (F₀ : X → Set Y) :
    IsGraphicallyConvergent F F₀ =
      IsSetSeqConvergent (fun k ↦ SetValuedMap.graph (F k)) (SetValuedMap.graph F₀) := by
  rfl

/-- Logical equivalence unfolding `VariationalAnalysis.IsGraphicallyConvergent`. -/
theorem isGraphicallyConvergent_iff {F : ℕ → X → Set Y} {F₀ : X → Set Y} :
    IsGraphicallyConvergent F F₀ ↔
      IsSetSeqConvergent (fun k ↦ SetValuedMap.graph (F k)) (SetValuedMap.graph F₀) := by
  rfl

/-- Any graphical limit map has a closed graph in `X × Y`. -/
theorem isClosed_graph_of_isGraphicallyConvergent {F : ℕ → X → Set Y} {F₀ : X → Set Y}
    (h : IsGraphicallyConvergent F F₀) : IsClosed (SetValuedMap.graph F₀) :=
  isClosed_of_isSetSeqConvergent (isGraphicallyConvergent_iff.mp h)

/-- A constant sequence of set-valued maps with closed graph converges graphically to itself. -/
theorem isGraphicallyConvergent_const {F₀ : X → Set Y}
    (hF₀ : IsClosed (SetValuedMap.graph F₀)) : IsGraphicallyConvergent (fun _ ↦ F₀) F₀ :=
  isGraphicallyConvergent_iff.mpr (isSetSeqConvergent_const hF₀)

private noncomputable def extendSubseq {Z : Type*} (φ : ℕ → ℕ) (u : ℕ → Z) (z : Z)
    (k : ℕ) : Z := by
  classical
  exact if h : ∃ j, φ j = k then u h.choose else z

private lemma extendSubseq_apply {Z : Type*} {φ : ℕ → ℕ} (hφ : StrictMono φ) (u : ℕ → Z) (z : Z)
    (j : ℕ) : extendSubseq φ u z (φ j) = u j := by
  classical
  dsimp only [extendSubseq]
  split_ifs with h
  · rw [hφ.injective h.choose_spec]
  · exact (h ⟨j, rfl⟩).elim

private lemma tendsto_extendSubseq {Z : Type*} [TopologicalSpace Z] {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {u : ℕ → Z} {z : Z} (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (extendSubseq φ u z) atTop (𝓝 z) := by
  rw [tendsto_atTop']
  intro U hU
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hu.eventually hU)
  refine ⟨φ J, fun k hk ↦ ?_⟩
  classical
  dsimp only [extendSubseq]
  split_ifs with h
  · rw [← h.choose_spec] at hk
    exact hJ h.choose (hφ.le_iff_le.mp hk)
  · exact mem_of_mem_nhds hU

/-- Pointwise-sequence characterization of graphical convergence on first-countable spaces
(Rockafellar–Wets 5(19)):
`F k →^g F₀` if and only if for every `x`, `seqSetLimsup (F k (u k)) ⊆ F₀ x` along every
`u k → x`, and `F₀ x` is covered by `seqSetLiminf (F k (u k))` as `u` ranges over sequences
converging to `x`. -/
theorem isGraphicallyConvergent_iff_pointwise [FirstCountableTopology X]
    [FirstCountableTopology Y] {F : ℕ → X → Set Y} {F₀ : X → Set Y} :
    IsGraphicallyConvergent F F₀ ↔
      ∀ x : X,
        (∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
          TopologicalSpace.seqSetLimsup (fun k ↦ F k (u k)) ⊆ F₀ x) ∧
        F₀ x ⊆ ⋃ (u : ℕ → X) (_ : Tendsto u atTop (𝓝 x)),
          TopologicalSpace.seqSetLiminf (fun k ↦ F k (u k)) := by
  rw [isGraphicallyConvergent_iff, isSetSeqConvergent_iff]
  constructor
  · rintro ⟨hsup, hinf⟩ x
    refine ⟨fun u hu y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨φ, v, hφ, hv, hvF⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hy
      have hw : Tendsto (fun j ↦ (u (φ j), v j)) atTop (𝓝 (x, y)) :=
        (hu.comp hφ.tendsto_atTop).prodMk_nhds hv
      have hmem : (x, y) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ SetValuedMap.graph (F k)) :=
        TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
          ⟨φ, fun j ↦ (u (φ j), v j), hφ, hw, fun j ↦ SetValuedMap.mem_graph_iff.mpr (hvF j)⟩
      exact SetValuedMap.mem_graph_iff.mp (hsup hmem)
    · have hxy : (x, y) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ SetValuedMap.graph (F k)) :=
        hinf (SetValuedMap.mem_graph_iff.mpr hy)
      obtain ⟨w, hw, hwF⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hxy
      have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 x) :=
        (continuous_fst.tendsto (x, y)).comp hw
      have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 y) :=
        (continuous_snd.tendsto (x, y)).comp hw
      refine mem_iUnion₂.mpr ⟨fun k ↦ (w k).1, hw1, ?_⟩
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun k ↦ (w k).2, hw2, hwF.mono fun k hk ↦ SetValuedMap.mem_graph_iff.mp hk⟩
  · intro h
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨φ, w, hφ, hw, hwF⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hp
      have hw1 : Tendsto (fun j ↦ (w j).1) atTop (𝓝 p.1) :=
        (continuous_fst.tendsto p).comp hw
      have hw2 : Tendsto (fun j ↦ (w j).2) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto p).comp hw
      let u : ℕ → X := extendSubseq φ (fun j ↦ (w j).1) p.1
      have hu : Tendsto u atTop (𝓝 p.1) := tendsto_extendSubseq hφ hw1
      have hy : p.2 ∈ TopologicalSpace.seqSetLimsup (fun k ↦ F k (u k)) := by
        refine TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
          ⟨φ, fun j ↦ (w j).2, hφ, hw2, fun j ↦ ?_⟩
        dsimp only [u]
        rw [extendSubseq_apply hφ]
        exact SetValuedMap.mem_graph_iff.mp (hwF j)
      exact SetValuedMap.mem_graph_iff.mpr ((h p.1).1 u hu hy)
    · obtain ⟨u, hu, hy⟩ := mem_iUnion₂.mp ((h p.1).2 (SetValuedMap.mem_graph_iff.mp hp))
      obtain ⟨v, hv, hvF⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hy
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun k ↦ (u k, v k), hu.prodMk_nhds hv,
          hvF.mono fun k hk ↦ SetValuedMap.mem_graph_iff.mpr hk⟩

private lemma graph_conj_homeomorph {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂] (φ : X₁ ≃ₜ X₂)
    (ψ : Y₁ ≃ₜ Y₂) (F : X₁ → Set Y₁) :
    SetValuedMap.graph (fun x ↦ ψ '' F (φ.symm x)) =
      (φ.prodCongr ψ) '' SetValuedMap.graph F := by
  ext ⟨x, y⟩
  simp only [SetValuedMap.mem_graph_iff, mem_image, Prod.exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨φ.symm x, z, hz, ?_⟩
    change (φ (φ.symm x), ψ z) = (x, ψ z)
    rw [φ.apply_symm_apply]
  · rintro ⟨a, b, hb, hab⟩
    change (φ a, ψ b) = (x, y) at hab
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
    exact ⟨b, by simpa only [φ.symm_apply_apply] using hb, rfl⟩

/-- Graphical convergence is invariant under conjugation by homeomorphisms on domain and
codomain. -/
theorem isGraphicallyConvergent_conj_homeomorph {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂] (φ : X₁ ≃ₜ X₂)
    (ψ : Y₁ ≃ₜ Y₂) {F : ℕ → X₁ → Set Y₁} {F₀ : X₁ → Set Y₁} :
    IsGraphicallyConvergent F F₀ ↔
      IsGraphicallyConvergent (fun k x ↦ ψ '' F k (φ.symm x))
        (fun x ↦ ψ '' F₀ (φ.symm x)) := by
  simp only [isGraphicallyConvergent_iff, graph_conj_homeomorph]
  exact (isSetSeqConvergent_image_homeomorph (φ.prodCongr ψ)).symm

/-- Graphical convergence is invariant under conjugation by a real linear isometry equivalence. -/
theorem isGraphicallyConvergent_conj_linearIsometryEquiv {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] [Module ℝ H₁] [Module ℝ H₂] (e : H₁ ≃ₗᵢ[ℝ] H₂)
    {F : ℕ → H₁ → Set H₁} {F₀ : H₁ → Set H₁} :
    IsGraphicallyConvergent F F₀ ↔
      IsGraphicallyConvergent (fun k x ↦ e '' F k (e.symm x))
        (fun x ↦ e '' F₀ (e.symm x)) := by
  have h1 : ∀ k x, (e.toIsometryEquiv.toHomeomorph ''
      F k (e.toIsometryEquiv.toHomeomorph.symm x)) = e '' F k (e.symm x) := fun _ _ ↦ rfl
  have h2 : ∀ x, (e.toIsometryEquiv.toHomeomorph ''
      F₀ (e.toIsometryEquiv.toHomeomorph.symm x)) = e '' F₀ (e.symm x) := fun _ ↦ rfl
  simpa only [h1, h2] using
    isGraphicallyConvergent_conj_homeomorph e.toIsometryEquiv.toHomeomorph
      e.toIsometryEquiv.toHomeomorph (F := F) (F₀ := F₀)

end GraphicalConvergence

/-! ### Part 3: Graphical Convergence of Nearest-Point Projections (Rockafellar–Wets Ex. 5.35) -/

section NearestPointGraphicalConvergence

private lemma mem_nearestPts_iff_mem_metricProjSet {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x p : X} : p ∈ nearestPts S x ↔ p ∈ Metric.metricProjSet S x := by
  rw [mem_nearestPts_iff, Metric.mem_metricProjSet_iff]

/-- Interior-segment uniqueness for `VariationalAnalysis.nearestPts` in any real inner product
space: if `p ∈ nearestPts S x` and `t ∈ [0, 1)`, then
`nearestPts S ((1 - t) • p + t • x) = {p}`. -/
theorem nearestPts_combo_eq_singleton {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : Set V} {x p : V} (hp : p ∈ nearestPts S x)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    nearestPts S ((1 - t) • p + t • x) = {p} := by
  ext q
  rw [mem_nearestPts_iff_mem_metricProjSet,
    Metric.metricProjSet_combo_eq_singleton (mem_nearestPts_iff_mem_metricProjSet.mp hp) ht,
    Set.mem_singleton_iff]

/-- Unconditional converse of Rockafellar–Wets Exercise 5.35 on arbitrary pseudometric spaces:
graphical convergence of `nearestPts (S k)` to `nearestPts S₀` implies Painlevé–Kuratowski
convergence of `S k` to `S₀`, without closedness, inner-product, or properness assumptions. -/
theorem isSetSeqConvergent_of_isGraphicallyConvergent_nearestPts {X : Type*} [PseudoMetricSpace X]
    {S : ℕ → Set X} {S₀ : Set X}
    (h : IsGraphicallyConvergent (fun k ↦ nearestPts (S k)) (nearestPts S₀)) :
    IsSetSeqConvergent S S₀ := by
  rw [isGraphicallyConvergent_iff, isSetSeqConvergent_iff] at h
  rw [isSetSeqConvergent_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨φ, u, hφ, hu, huS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    have hmem : (x, x) ∈
        TopologicalSpace.seqSetLimsup (fun k ↦ SetValuedMap.graph (nearestPts (S k))) :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨φ, fun j ↦ (u j, u j), hφ, hu.prodMk_nhds hu,
          fun j ↦ SetValuedMap.mem_graph_iff.mpr (self_mem_nearestPts (huS j))⟩
    exact nearestPts_subset S₀ x (SetValuedMap.mem_graph_iff.mp (h.1 hmem))
  · have hmem : (x, x) ∈
        TopologicalSpace.seqSetLiminf (fun k ↦ SetValuedMap.graph (nearestPts (S k))) :=
      h.2 (SetValuedMap.mem_graph_iff.mpr (self_mem_nearestPts hx))
    obtain ⟨w, hw, hwN⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hmem
    have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 x) :=
      (continuous_snd.tendsto (x, x)).comp hw
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun k ↦ (w k).2, hw2,
        hwN.mono fun k hk ↦ nearestPts_subset (S k) (w k).1 (SetValuedMap.mem_graph_iff.mp hk)⟩

/-- In any pseudometric space, Painlevé–Kuratowski convergence `S k → S₀` implies the upper-limit
inclusion `seqSetLimsup (graph (nearestPts (S k))) ⊆ graph (nearestPts S₀)`. -/
theorem seqSetLimsup_graph_nearestPts_subset {X : Type*} [PseudoMetricSpace X]
    {S : ℕ → Set X} {S₀ : Set X} (h : IsSetSeqConvergent S S₀) :
    TopologicalSpace.seqSetLimsup (fun k ↦ SetValuedMap.graph (nearestPts (S k))) ⊆
      SetValuedMap.graph (nearestPts S₀) := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨φ, w, hφ, hw, hwN⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hxy
  have hw1 : Tendsto (fun j ↦ (w j).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, y)).comp hw
  have hw2 : Tendsto (fun j ↦ (w j).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto (x, y)).comp hw
  have hy_limsup : y ∈ TopologicalSpace.seqSetLimsup S :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨φ, fun j ↦ (w j).2, hφ, hw2,
        fun j ↦ nearestPts_subset (S (φ j)) (w j).1 (SetValuedMap.mem_graph_iff.mp (hwN j))⟩
  have hyS₀ : y ∈ S₀ := h.seqSetLimsup_subset hy_limsup
  refine SetValuedMap.mem_graph_iff.mpr (mem_nearestPts_iff.mpr ⟨hyS₀, fun z hz ↦ ?_⟩)
  obtain ⟨u, hu, huS⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h.subset_seqSetLiminf hz)
  have huφ : ∀ᶠ j in atTop, u (φ j) ∈ S (φ j) := hφ.tendsto_atTop.eventually huS
  have hle : ∀ᶠ j in atTop, dist (w j).1 (w j).2 ≤ dist (w j).1 (u (φ j)) :=
    huφ.mono fun j hj ↦ (mem_nearestPts_iff.mp (SetValuedMap.mem_graph_iff.mp (hwN j))).2 _ hj
  exact le_of_tendsto_of_tendsto (hw1.dist hw2) (hw1.dist (hu.comp hφ.tendsto_atTop)) hle

private lemma exists_combo_mem_nhds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x p : V} {U : Set V} (hU : U ∈ 𝓝 x) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • p + t • x ∈ U := by
  let f : ℝ → V := fun s ↦ (1 - s) • p + s • x
  have hf_cont : Continuous f := by fun_prop
  have hf1 : f 1 = x := by simp [f]
  have hf_nhds : f ⁻¹' U ∈ 𝓝 (1 : ℝ) := hf_cont.continuousAt (hf1 ▸ hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hf_nhds
  let t : ℝ := max 0 (1 - δ / 2)
  have ht0 : 0 ≤ t := le_max_left 0 (1 - δ / 2)
  have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith [ht1]
    · linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  exact ⟨t, ⟨ht0, ht1⟩, hball hdist⟩

/-- In a proper real inner product space, Painlevé–Kuratowski convergence `S k → S₀` of closed
sets implies graphical convergence of `nearestPts (S k)` to `nearestPts S₀`. -/
theorem isGraphicallyConvergent_nearestPts_of_isSetSeqConvergent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {S : ℕ → Set H} {S₀ : Set H}
    (hS : ∀ k, IsClosed (S k)) (hConv : IsSetSeqConvergent S S₀) :
    IsGraphicallyConvergent (fun k ↦ nearestPts (S k)) (nearestPts S₀) := by
  rw [isGraphicallyConvergent_iff, isSetSeqConvergent_iff]
  refine ⟨seqSetLimsup_graph_nearestPts_subset hConv, ?_⟩
  rintro ⟨x, p⟩ hp
  have hpN : p ∈ nearestPts S₀ x := SetValuedMap.mem_graph_iff.mp hp
  have hpS₀ : p ∈ S₀ := nearestPts_subset S₀ x hpN
  obtain ⟨pseq, hpseq, hpseq_mem⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hConv.subset_seqSetLiminf hpS₀)
  rw [TopologicalSpace.mem_seqSetLiminf_iff]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨V₀, hV₀_sub, hV₀_open, hpV₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨t, ht, hyU⟩ := exists_combo_mem_nhds (p := p) hU
  let y : H := (1 - t) • p + t • x
  have huniq : nearestPts S₀ y = {p} := nearestPts_combo_eq_singleton hpN ht
  classical
  let q : ℕ → H := fun k ↦ if hne : (nearestPts (S k) y).Nonempty then hne.some else p
  have hq_mem : ∀ᶠ k in atTop, q k ∈ nearestPts (S k) y := by
    refine hpseq_mem.mono fun k hk ↦ ?_
    have hne : (nearestPts (S k) y).Nonempty :=
      nonempty_nearestPts_of_isClosed ⟨pseq k, hk⟩ (hS k) y
    simpa only [q, hne, ↓reduceDIte] using hne.some_mem
  have hdist_lim : Tendsto (fun k ↦ dist y (pseq k)) atTop (𝓝 (dist y p)) :=
    tendsto_const_nhds.dist hpseq
  have hdist_ev : ∀ᶠ k in atTop, dist y (pseq k) < dist y p + 1 :=
    hdist_lim.eventually (gt_mem_nhds (by linarith))
  have hq_ball : ∀ᶠ k in atTop, q k ∈ Metric.closedBall y (dist y p + 1) := by
    filter_upwards [hq_mem, hpseq_mem, hdist_ev] with k hqk hpk hdk
    rw [Metric.mem_closedBall, dist_comm]
    exact ((mem_nearestPts_iff.mp hqk).2 (pseq k) hpk).trans hdk.le
  have hq_V₀ : ∀ᶠ k in atTop, q k ∈ V₀ := by
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, q k ∉ V₀ := Filter.not_eventually.mp hnot
    let K : Set H := Metric.closedBall y (dist y p + 1) ∩ V₀ᶜ
    have hfreqK : ∃ᶠ k in atTop, q k ∈ K ∧ q k ∈ nearestPts (S k) y :=
      (hfreq.and_eventually (hq_ball.and hq_mem)).mono fun k ⟨hkV, hkB, hkN⟩ ↦
        ⟨⟨hkB, hkV⟩, hkN⟩
    obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreqK
    have hK_compact : IsCompact K :=
      (isCompact_closedBall y (dist y p + 1)).inter_right hV₀_open.isClosed_compl
    obtain ⟨qstar, hqstarK, σ, hσ_mono, hqstar_lim⟩ :=
      hK_compact.tendsto_subseq fun j ↦ (hψ j).1
    let φ : ℕ → ℕ := ψ ∘ σ
    have hφ_mono : StrictMono φ := hψ_mono.comp hσ_mono
    have hgraph_sub : ∀ j, (y, q (φ j)) ∈ SetValuedMap.graph (nearestPts (S (φ j))) :=
      fun j ↦ SetValuedMap.mem_graph_iff.mpr (hψ (σ j)).2
    have hlim_pair : Tendsto (fun j ↦ (y, q (φ j))) atTop (𝓝 (y, qstar)) :=
      tendsto_const_nhds.prodMk_nhds hqstar_lim
    have hlimsup : (y, qstar) ∈
        TopologicalSpace.seqSetLimsup (fun k ↦ SetValuedMap.graph (nearestPts (S k))) :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨φ, fun j ↦ (y, q (φ j)), hφ_mono, hlim_pair, hgraph_sub⟩
    have hqstar_mem : qstar ∈ nearestPts S₀ y :=
      SetValuedMap.mem_graph_iff.mp (seqSetLimsup_graph_nearestPts_subset hConv hlimsup)
    rw [huniq, Set.mem_singleton_iff] at hqstar_mem
    exact hqstarK.2 (hqstar_mem ▸ hpV₀)
  filter_upwards [hq_V₀, hq_mem] with k hkV hkN
  exact ⟨(y, q k), hUV ⟨hyU, hV₀_sub hkV⟩, SetValuedMap.mem_graph_iff.mpr hkN⟩

/-- **Rockafellar–Wets Exercise 5.35**: for closed sets `S k` and any subset `S₀` (automatically
closed whenever convergence holds) in a proper real inner product space `H`, the nearest-point
projection maps `nearestPts (S k)` converge graphically to `nearestPts S₀` if and only if `S k`
converges in the Painlevé–Kuratowski sense to `S₀`. -/
theorem isGraphicallyConvergent_nearestPts_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {S : ℕ → Set H} {S₀ : Set H}
    (hS : ∀ k, IsClosed (S k)) :
    IsGraphicallyConvergent (fun k ↦ nearestPts (S k)) (nearestPts S₀) ↔
      IsSetSeqConvergent S S₀ :=
  ⟨fun h ↦ isSetSeqConvergent_of_isGraphicallyConvergent_nearestPts h,
    fun h ↦ isGraphicallyConvergent_nearestPts_of_isSetSeqConvergent hS h⟩

end NearestPointGraphicalConvergence

/-! ### Part 4: Product Nearest-Point Projections on `WithLp 2 (E × F)` -/

section ProductNearestPoints

/-- Isometric preimage formula for `nearestPts`. -/
theorem nearestPts_preimage_isometryEquiv {X₁ X₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] (e : X₁ ≃ᵢ X₂) (S : Set X₂) (x₀ : X₁) :
    nearestPts (e ⁻¹' S) x₀ = e ⁻¹' nearestPts S (e x₀) := by
  ext y
  simp only [Set.mem_preimage, mem_nearestPts_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h1 := h (e.symm z) (by simpa only [Set.mem_preimage, e.apply_symm_apply] using hz)
    rw [← e.dist_eq x₀ y, ← e.dist_eq x₀ (e.symm z), e.apply_symm_apply] at h1
    exact h1
  · have h1 := h (e z) hz
    rw [e.dist_eq x₀ y, e.dist_eq x₀ z] at h1
    exact h1

/-- Isometric image formula for `nearestPts`. -/
theorem nearestPts_image_isometryEquiv {X₁ X₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] (e : X₁ ≃ᵢ X₂) (S : Set X₁) (x₀ : X₂) :
    nearestPts (e '' S) x₀ = e '' nearestPts S (e.symm x₀) := by
  have himg : ∀ T : Set X₁, e '' T = e.symm ⁻¹' T := fun T ↦ by
    ext b
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, hab⟩ ↦ by simpa [← hab] using ha,
      fun hb ↦ ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩
  rw [himg S, himg (nearestPts S (e.symm x₀)), nearestPts_preimage_isometryEquiv]

/-- Preimage formula for `nearestPts` under a real linear isometry equivalence. -/
theorem nearestPts_preimage_linearIsometryEquiv {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] [Module ℝ H₁] [Module ℝ H₂] (e : H₁ ≃ₗᵢ[ℝ] H₂) (S : Set H₂)
    (x₀ : H₁) :
    nearestPts (e ⁻¹' S) x₀ = e ⁻¹' nearestPts S (e x₀) :=
  nearestPts_preimage_isometryEquiv e.toIsometryEquiv S x₀

private lemma withLp_two_dist_eq {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (x y : WithLp 2 (E × F)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [WithLp.prod_dist_eq_add h2pos, ENNReal.toReal_ofNat]
  simp [Real.sqrt_eq_rpow]

/-- Nearest-point projection onto a cylindrical set `{z : WithLp 2 (E × F) | z.fst ∈ S}` splits
as the nearest-point projection onto `S` in the first coordinate paired with identity in the
second coordinate. -/
theorem nearestPts_prod_univ {E F : Type*} [PseudoMetricSpace E] [MetricSpace F] (S : Set E)
    (x₀ : WithLp 2 (E × F)) :
    nearestPts {z : WithLp 2 (E × F) | z.fst ∈ S} x₀ =
      {z : WithLp 2 (E × F) | z.fst ∈ nearestPts S x₀.fst ∧ z.snd = x₀.snd} := by
  ext z
  simp only [mem_nearestPts_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzS, hle⟩
    have hz_snd : z.snd = x₀.snd := by
      have h0 := hle (WithLp.toLp 2 (z.fst, x₀.snd)) hzS
      rw [withLp_two_dist_eq, withLp_two_dist_eq] at h0
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_pow two_ne_zero, add_zero] at h0
      have hsq : dist x₀.fst z.fst ^ 2 + dist x₀.snd z.snd ^ 2 ≤ dist x₀.fst z.fst ^ 2 := by
        simpa [Real.sq_sqrt (by positivity : 0 ≤ dist x₀.fst z.fst ^ 2 + dist x₀.snd z.snd ^ 2),
          Real.sq_sqrt (sq_nonneg _)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
      have hsq0 : dist x₀.snd z.snd ^ 2 = 0 := by linarith [sq_nonneg (dist x₀.snd z.snd)]
      exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
    refine ⟨⟨hzS, fun q hq ↦ ?_⟩, hz_snd⟩
    have h1 := hle (WithLp.toLp 2 (q, x₀.snd)) hq
    rw [withLp_two_dist_eq, withLp_two_dist_eq, hz_snd] at h1
    simpa [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.sqrt_sq dist_nonneg] using h1
  · rintro ⟨⟨hzS, hle⟩, hz_snd⟩
    refine ⟨hzS, fun w hw ↦ ?_⟩
    rw [withLp_two_dist_eq, withLp_two_dist_eq, hz_snd, dist_self, zero_pow two_ne_zero, add_zero]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : dist x₀.fst z.fst ^ 2 ≤ dist x₀.fst w.fst ^ 2 := by gcongr; exact hle w.fst hw
    linarith [sq_nonneg (dist x₀.snd w.snd)]

/-- Image representation of `nearestPts_prod_univ` in `WithLp 2 (E × F)`. -/
theorem nearestPts_prod_univ_eq_image {E F : Type*} [PseudoMetricSpace E] [MetricSpace F]
    (S : Set E) (x₀ : WithLp 2 (E × F)) :
    nearestPts {z : WithLp 2 (E × F) | z.fst ∈ S} x₀ =
      (fun p ↦ WithLp.toLp 2 (p, x₀.snd)) '' nearestPts S x₀.fst := by
  rw [nearestPts_prod_univ]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨z.fst, h1, (WithLp.equiv 2 (E × F)).injective (Prod.ext rfl h2.symm)⟩,
    fun ⟨_, hp, h⟩ ↦ h ▸ ⟨hp, rfl⟩⟩

/-- Product nearest-point projection pulled back across a real linear isometry equivalence
`e : H ≃ₗᵢ[ℝ] WithLp 2 (E × F)`. -/
theorem nearestPts_preimage_linearIsometryEquiv_prod_univ {H E F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : H ≃ₗᵢ[ℝ] WithLp 2 (E × F))
    (S : Set E) (x₀ : H) :
    nearestPts (e ⁻¹' {z : WithLp 2 (E × F) | z.fst ∈ S}) x₀ =
      {y : H | (e y).fst ∈ nearestPts S (e x₀).fst ∧ (e y).snd = (e x₀).snd} := by
  rw [nearestPts_preimage_linearIsometryEquiv, nearestPts_prod_univ]; rfl

/-- Image representation of `nearestPts_preimage_linearIsometryEquiv_prod_univ`. -/
theorem nearestPts_preimage_linearIsometryEquiv_prod_univ_eq_image {H E F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : H ≃ₗᵢ[ℝ] WithLp 2 (E × F))
    (S : Set E) (x₀ : H) :
    nearestPts (e ⁻¹' {z : WithLp 2 (E × F) | z.fst ∈ S}) x₀ =
      (fun p ↦ e.symm (WithLp.toLp 2 (p, (e x₀).snd))) '' nearestPts S (e x₀).fst := by
  rw [nearestPts_preimage_linearIsometryEquiv, nearestPts_prod_univ_eq_image]
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨p, hp, hpe⟩ ↦ ⟨p, hp, by rw [hpe, e.symm_apply_apply]⟩,
    fun ⟨p, hp, hpe⟩ ↦ ⟨p, hp, hpe ▸ (e.apply_symm_apply _).symm⟩⟩

private lemma continuous_toLp_pair {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (y : F) : Continuous (fun e : E ↦ WithLp.toLp 2 (e, y)) :=
  (WithLp.prod_continuous_toLp 2 E F).comp (continuous_id.prodMk continuous_const)

/-- Painlevé–Kuratowski set convergence is preserved under taking cylindrical preimages in
`WithLp 2 (E × F)`. -/
theorem isSetSeqConvergent_prod_univ {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {S : ℕ → Set E} {S₀ : Set E} (h : IsSetSeqConvergent S S₀) :
    IsSetSeqConvergent (fun k ↦ {z : WithLp 2 (E × F) | z.fst ∈ S k})
      {z : WithLp 2 (E × F) | z.fst ∈ S₀} := by
  rw [isSetSeqConvergent_iff]
  refine ⟨fun z hz ↦ h.seqSetLimsup_subset ?_, fun z hz ↦ ?_⟩
  · rw [TopologicalSpace.mem_seqSetLimsup_iff] at hz ⊢
    intro U hU
    exact (hz _ ((WithLp.continuous_fst 2 E F).continuousAt hU)).mono
      fun k ⟨w, hwU, hwS⟩ ↦ ⟨w.fst, hwU, hwS⟩
  · have hz1 := h.subset_seqSetLiminf hz
    rw [TopologicalSpace.mem_seqSetLiminf_iff] at hz1 ⊢
    intro W hW
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := (WithLp.equiv 2 (E × F)).injective rfl
    have hU : (fun e : E ↦ WithLp.toLp 2 (e, z.snd)) ⁻¹' W ∈ 𝓝 z.fst := by
      have ht : Tendsto (fun e : E ↦ WithLp.toLp 2 (e, z.snd))
          (𝓝 z.fst) (𝓝 (WithLp.toLp 2 (z.fst, z.snd))) :=
        (continuous_toLp_pair z.snd).continuousAt
      exact (hz_eq ▸ ht) hW
    exact (hz1 _ hU).mono fun k ⟨e, heU, heS⟩ ↦ ⟨WithLp.toLp 2 (e, z.snd), heU, heS⟩

/-- When `F` is nonempty, Painlevé–Kuratowski convergence of cylindrical sets
`{z : WithLp 2 (E × F) | z.fst ∈ S k}` is equivalent to Painlevé–Kuratowski convergence of
`S k`. -/
theorem isSetSeqConvergent_prod_univ_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [Nonempty F] {S : ℕ → Set E} {S₀ : Set E} :
    IsSetSeqConvergent (fun k ↦ {z : WithLp 2 (E × F) | z.fst ∈ S k})
      {z : WithLp 2 (E × F) | z.fst ∈ S₀} ↔ IsSetSeqConvergent S S₀ := by
  refine ⟨fun h ↦ ?_, isSetSeqConvergent_prod_univ⟩
  obtain ⟨y₀⟩ := ‹Nonempty F›
  rw [isSetSeqConvergent_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : WithLp.toLp 2 (x, y₀) ∈
        TopologicalSpace.seqSetLimsup (fun k ↦ {z : WithLp 2 (E × F) | z.fst ∈ S k}) := by
      rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx ⊢
      intro W hW
      exact (hx _ ((continuous_toLp_pair y₀).continuousAt hW)).mono
        fun k ⟨e, heU, heS⟩ ↦ ⟨WithLp.toLp 2 (e, y₀), heU, heS⟩
    exact h.seqSetLimsup_subset hx'
  · have hx' : WithLp.toLp 2 (x, y₀) ∈
        TopologicalSpace.seqSetLiminf (fun k ↦ {z : WithLp 2 (E × F) | z.fst ∈ S k}) :=
      h.subset_seqSetLiminf hx
    rw [TopologicalSpace.mem_seqSetLiminf_iff] at hx' ⊢
    intro U hU
    exact (hx' _ ((WithLp.continuous_fst 2 E F).continuousAt hU)).mono
      fun k ⟨w, hwW, hwS⟩ ↦ ⟨w.fst, hwW, hwS⟩

private lemma properSpace_withLp_two {E F : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [PseudoMetricSpace F] [ProperSpace F] :
    ProperSpace (WithLp 2 (E × F)) where
  isCompact_closedBall x r := by
    let K : Set (WithLp 2 (E × F)) :=
      (WithLp.homeomorphProd 2 E F) ⁻¹' (Metric.closedBall x.fst r ×ˢ Metric.closedBall x.snd r)
    have hK_compact : IsCompact K :=
      (WithLp.homeomorphProd 2 E F).isCompact_preimage.mpr
        ((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r))
    have hsub : Metric.closedBall x r ⊆ K := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz
      exact ⟨(WithLp.dist_fst_le z x).trans hz, (WithLp.dist_snd_le z x).trans hz⟩
    exact hK_compact.of_isClosed_subset Metric.isClosed_closedBall hsub

/-- For closed sets `S k` and any subset `S₀` in proper real inner product spaces `E` and `F`,
graphical convergence of the cylindrical nearest-point projections on `WithLp 2 (E × F)` is
equivalent to Painlevé–Kuratowski convergence of `S k` to `S₀` in `E`. -/
theorem isGraphicallyConvergent_nearestPts_prod_univ_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]
    {S : ℕ → Set E} {S₀ : Set E} (hS : ∀ k, IsClosed (S k)) :
    IsGraphicallyConvergent
        (fun k ↦ nearestPts {z : WithLp 2 (E × F) | z.fst ∈ S k})
        (nearestPts {z : WithLp 2 (E × F) | z.fst ∈ S₀}) ↔
      IsSetSeqConvergent S S₀ := by
  let _ : ProperSpace (WithLp 2 (E × F)) := properSpace_withLp_two
  refine (isGraphicallyConvergent_nearestPts_iff
      (fun k ↦ ((hS k).preimage (WithLp.continuous_fst 2 E F) :
        IsClosed {z : WithLp 2 (E × F) | z.fst ∈ S k}))).trans
    isSetSeqConvergent_prod_univ_iff

end ProductNearestPoints

/-! ### Part 5: Explicit Examples on `ℝ` -/

section Examples

/-- The shrinking intervals `[-1/(k+1), 1/(k+1)]` in `ℝ` converge in the Painlevé–Kuratowski sense
to `{0}`. -/
theorem isSetSeqConvergent_Icc_inv_zero :
    IsSetSeqConvergent
      (fun k : ℕ ↦ Set.Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)))
      ({0} : Set ℝ) := by
  rw [isSetSeqConvergent_iff]
  constructor
  · intro x hx
    obtain ⟨φ, u, hφ, hu, huS⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    have htop : Tendsto (fun j ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hbot : Tendsto (fun j ↦ -(1 / ((φ j : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using htop.neg
    have hx_le : x ≤ 0 := le_of_tendsto_of_tendsto hu htop (Eventually.of_forall fun j ↦ (huS j).2)
    have h0_le : 0 ≤ x := le_of_tendsto_of_tendsto hbot hu (Eventually.of_forall fun j ↦ (huS j).1)
    exact Set.mem_singleton_iff.mpr (le_antisymm hx_le h0_le)
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun k ↦ ?_⟩
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨neg_nonpos.mpr hpos, hpos⟩

/-- The nearest-point projections onto `[-1/(k+1), 1/(k+1)]` in `ℝ` converge graphically to the
nearest-point projection onto `{0}`. -/
theorem isGraphicallyConvergent_nearestPts_Icc_inv_zero :
    IsGraphicallyConvergent
      (fun k : ℕ ↦ nearestPts (Set.Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1))))
      (nearestPts ({0} : Set ℝ)) :=
  (isGraphicallyConvergent_nearestPts_iff
      fun _ ↦ isClosed_Icc).mpr isSetSeqConvergent_Icc_inv_zero

end Examples

end VariationalAnalysis
