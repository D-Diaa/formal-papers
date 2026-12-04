module

public import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Compact
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Regularity

/-!
# Lovász–Szegedy Graphon Compactness and Dense Graph Limit Extraction

This module develops metric completeness and sequential compactness of `GraphonSpace`, the
heterogeneous and finite-graph Lovász–Szegedy compactness theorems, simultaneous convergence of
homomorphism, injective homomorphism, and induced homomorphism densities, weak-isomorphism
uniqueness of limits, Frieze–Kannan step-graphon approximation specialized to finite graphs, and
concrete convergent, divergent, and sharpness witnesses.

## Main declarations

- `DenseGraphLimits.completeSpace_graphonSpace`,
  `DenseGraphLimits.seqCompactSpace_graphonSpace`,
  `DenseGraphLimits.exists_subseq_tendsto_graphonSpace`,
  `DenseGraphLimits.exists_subseq_tendsto_graphonSpace_mk`,
  `DenseGraphLimits.exists_subseq_tendsto_toGraphonSpaceI`:
  metric completeness and sequential compactness of `GraphonSpace`, plus subsequence extraction on
  arbitrary carriers via `toGraphonSpaceI`.
- `DenseGraphLimits.tendsto_graphonSpace_iff_forall_indHomDensity`,
  `DenseGraphLimits.cauchySeq_graphonSpace_iff_forall_indHomDensity_cauchySeq`,
  `DenseGraphLimits.exists_tendsto_graphonSpace_iff_forall_indHomDensity_cauchySeq`,
  `DenseGraphLimits.tendsto_cutDist_iff_forall_indHomDensity_tendsto`,
  `DenseGraphLimits.tendsto_cutDist_prod_iff_forall_indHomDensity_cauchySeq`:
  characterization of quotient and cross-carrier cut-distance convergence through induced
  homomorphism densities.
- `DenseGraphLimits.exists_subseq_cutDist_tendsto_unitInterval`,
  `DenseGraphLimits.exists_subseq_cutDist_tendsto`,
  `DenseGraphLimits.exists_subseq_cutDist_and_homDensity_tendsto`:
  heterogeneous Lovász–Szegedy compactness for sequences of graphons on arbitrary probability
  spaces, with limits on `(I, volume)` and arbitrary atomless standard Borel carriers.
- `SimpleGraph.homDensityFin_eq_of_iso`,
  `SimpleGraph.injHomDensity_eq_of_iso`,
  `DenseGraphLimits.cutDist_finiteGraphGraphon_eq_zero_of_iso`,
  `DenseGraphLimits.exists_subseq_cutDist_finiteGraphGraphon_tendsto`,
  `DenseGraphLimits.exists_subseq_finiteGraph_tendsto_homDensityFin`,
  `DenseGraphLimits.exists_subseq_finiteGraph_tendsto_homDensityFin_and_injHomDensity`,
  `DenseGraphLimits.exists_subseq_finiteGraph_tendsto_of_fintype`,
  `DenseGraphLimits.exists_subseq_finiteGraph_tendsto_of_finite`:
  finite-graph isomorphism invariance and Lovász–Szegedy compactness for sequences of finite simple
  graphs on `Fin (m n)` and on arbitrary finite nonempty vertex types.
- `DenseGraphLimits.cutDist_eq_zero_of_tendsto_both`,
  `DenseGraphLimits.cutDist_eq_zero_of_forall_homDensity_tendsto`,
  `DenseGraphLimits.exists_stepGraphonAvg_cutDist_le`,
  `DenseGraphLimits.exists_stepGraphonAvg_cutDist_finiteGraphGraphon_le`:
  weak-isomorphism uniqueness of limits and Frieze–Kannan step-graphon approximation.
- `DenseGraphLimits.cutDist_finiteGraphGraphon_top_const_one_eq`,
  `DenseGraphLimits.tendsto_cutDist_finiteGraphGraphon_top_const_one`,
  `SimpleGraph.homDensityFin_completeBipartiteGraph_eq`,
  `DenseGraphLimits.cutDist_finiteGraphGraphon_completeBipartiteGraph_eq_zero`,
  `DenseGraphLimits.finiteGraphGraphon_top_two_not_cutDist_const`,
  `DenseGraphLimits.not_exists_tendsto_cutDist_finiteGraphGraphon_alternating`,
  `DenseGraphLimits.exists_const_graphSeq_tendsto_cutDist_not_tendsto_injHomDensity`:
  convergent (`K_{n+1}`, `K_{n+1, n+1}`), non-convergent alternating, and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace DenseGraphLimits

open SimpleGraph TauCeti.DenseGraphLimits

/-! ### 1. Metric completeness and sequential compactness of `GraphonSpace` -/

section MetricCompactness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Over an atomless standard Borel probability space, the cut-distance quotient
`GraphonSpace Ω μ` is a complete metric space, being compact. -/
theorem completeSpace_graphonSpace [StandardBorelSpace Ω] [NullSingletonClass μ] :
    CompleteSpace (GraphonSpace Ω μ) :=
  complete_of_compact

/-- Over an atomless standard Borel probability space, `GraphonSpace Ω μ` is sequentially
compact. -/
theorem seqCompactSpace_graphonSpace [StandardBorelSpace Ω] [NullSingletonClass μ] :
    SeqCompactSpace (GraphonSpace Ω μ) :=
  compactSpace_iff_seqCompactSpace.mp inferInstance

/-- Every sequence in `GraphonSpace Ω μ` over an atomless standard Borel probability space admits
a convergent subsequence in `GraphonSpace Ω μ`. -/
theorem exists_subseq_tendsto_graphonSpace [StandardBorelSpace Ω] [NullSingletonClass μ]
    (xs : ℕ → GraphonSpace Ω μ) :
    ∃ (x : GraphonSpace Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (xs ∘ φ) atTop (𝓝 x) :=
  CompactSpace.tendsto_subseq xs

/-- Every sequence of graphons on an atomless standard Borel probability space admits a subsequence
whose equivalence classes converge in `GraphonSpace Ω μ` to the class of a limit graphon. -/
theorem exists_subseq_tendsto_graphonSpace_mk [StandardBorelSpace Ω] [NullSingletonClass μ]
    (Ws : ℕ → Graphon Ω μ) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ (SeparationQuotient.mk (Ws (φ k)) : GraphonSpace Ω μ))
          atTop (𝓝 (SeparationQuotient.mk W)) := by
  obtain ⟨x, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_graphonSpace fun n ↦ (SeparationQuotient.mk (Ws n) : GraphonSpace Ω μ)
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨W, φ, hφ, hlim⟩

/-- Even without `[StandardBorelSpace]` or `[NullSingletonClass]` on the sequence domain, every
sequence in `GraphonSpace Ω μ` admits a subsequence whose isometric image in `GraphonSpaceI`
converges. -/
theorem exists_subseq_tendsto_toGraphonSpaceI (xs : ℕ → GraphonSpace Ω μ) :
    ∃ (y : GraphonSpaceI) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ toGraphonSpaceI (xs (φ k))) atTop (𝓝 y) :=
  CompactSpace.tendsto_subseq fun n ↦ toGraphonSpaceI (xs n)

end MetricCompactness

/-! ### 2. Induced-density characterization of convergence -/

section InducedConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On `GraphonSpace Ω μ`, `homDensityOnSpace F` equals the sum of `indHomDensityOnSpace G` over
all spanning supergraphs `G ≥ F` on the same finite vertex type. -/
theorem sum_indHomDensityOnSpace_supergraph_eq_homDensityOnSpace {V : Type*} [Fintype V]
    [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] [DecidablePred (F ≤ ·)]
    (x : GraphonSpace Ω μ) :
    ∑ G ∈ Finset.univ.filter (F ≤ ·), indHomDensityOnSpace G x = homDensityOnSpace F x := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  simp only [indHomDensityOnSpace_mk, homDensityOnSpace_mk]
  exact sum_indHomDensity_supergraph_eq_homDensity F W

/-- A family in `GraphonSpace Ω μ` along any filter converges to `W` if and only if every finite
induced homomorphism density converges to its value at `W`. -/
theorem tendsto_graphonSpace_iff_forall_indHomDensity {ι : Type*} {l : Filter ι}
    (Ws : ι → GraphonSpace Ω μ) (W : GraphonSpace Ω μ) :
    Tendsto Ws l (𝓝 W) ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
        Tendsto (fun k ↦ indHomDensityOnSpace F (Ws k)) l (𝓝 (indHomDensityOnSpace F W)) := by
  constructor
  · intro h n F
    exact ((continuous_indHomDensityOnSpace F).tendsto W).comp h
  · intro h
    rw [tendsto_graphonSpace_iff_forall_homDensity]
    intro n F _
    classical
    simp_rw [← sum_indHomDensityOnSpace_supergraph_eq_homDensityOnSpace F]
    exact tendsto_finsetSum _ fun G _ ↦ h n G

/-- A sequence in `GraphonSpace Ω μ` is Cauchy if and only if every finite induced homomorphism
density is a Cauchy sequence. -/
theorem cauchySeq_graphonSpace_iff_forall_indHomDensity_cauchySeq
    (Ws : ℕ → GraphonSpace Ω μ) :
    CauchySeq Ws ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
        CauchySeq (fun k ↦ indHomDensityOnSpace F (Ws k)) := by
  constructor
  · intro h n F
    exact (lipschitzWith_indHomDensityOnSpace F).uniformContinuous.comp_cauchySeq h
  · intro h
    rw [cauchySeq_graphonSpace_iff_forall_homDensity_cauchySeq]
    intro n F _
    classical
    simp_rw [← sum_indHomDensityOnSpace_supergraph_eq_homDensityOnSpace F]
    have hlim : ∀ G : SimpleGraph (Fin n),
        ∃ c : ℝ, Tendsto (fun k ↦ indHomDensityOnSpace G (Ws k)) atTop (𝓝 c) := fun G ↦
      cauchySeq_tendsto_of_complete (h n G)
    choose c hc using hlim
    exact (tendsto_finsetSum _ fun G _ ↦ hc G).cauchySeq

/-- Whenever `GraphonSpace Ω μ` is complete, a sequence converges if and only if every finite
induced homomorphism density is a Cauchy sequence. -/
theorem exists_tendsto_graphonSpace_iff_forall_indHomDensity_cauchySeq
    [CompleteSpace (GraphonSpace Ω μ)] (Ws : ℕ → GraphonSpace Ω μ) :
    (∃ W, Tendsto Ws atTop (𝓝 W)) ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
        CauchySeq (fun k ↦ indHomDensityOnSpace F (Ws k)) :=
  ⟨fun ⟨_, hW⟩ ↦ (cauchySeq_graphonSpace_iff_forall_indHomDensity_cauchySeq Ws).1 hW.cauchySeq,
    fun h ↦ cauchySeq_tendsto_of_complete
      ((cauchySeq_graphonSpace_iff_forall_indHomDensity_cauchySeq Ws).2 h)⟩

/-- Across arbitrary probability carriers, `cutDist (Ws i) W → 0` along a filter if and only if
every finite induced homomorphism density `indHomDensity F (Ws i)` converges to
`indHomDensity F W`. -/
theorem tendsto_cutDist_iff_forall_indHomDensity_tendsto {ι : Type*} {l : Filter ι}
    {Ωι : ι → Type*} [∀ i, MeasurableSpace (Ωι i)] {μι : ∀ i, Measure (Ωι i)}
    [∀ i, IsProbabilityMeasure (μι i)] (Ws : ∀ i, Graphon (Ωι i) (μι i))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (W : Graphon Ω' μ') :
    Tendsto (fun i ↦ cutDist (Ws i) W) l (𝓝 0) ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
        Tendsto (fun i ↦ indHomDensity F (Ws i)) l (𝓝 (indHomDensity F W)) := by
  have hd : (fun i ↦ cutDist (Ws i) W) = fun i ↦
      dist (SeparationQuotient.mk (Ws i).unitIntervalRepr : GraphonSpaceI)
        (SeparationQuotient.mk W.unitIntervalRepr) := by
    funext i
    simp [dist_graphonSpace_mk_mk]
  have hind : ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
      (fun i ↦ indHomDensity F (Ws i)) =
        fun i ↦ indHomDensityOnSpace F
          (SeparationQuotient.mk (Ws i).unitIntervalRepr : GraphonSpaceI) := by
    intro n F
    funext i
    rw [indHomDensityOnSpace_mk]
    have h0 := abs_indHomDensity_sub_le_cutDist F (Ws i) (Ws i).unitIntervalRepr
    rw [Graphon.cutDist_unitIntervalRepr, mul_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hW : ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
      indHomDensity F W =
        indHomDensityOnSpace F (SeparationQuotient.mk W.unitIntervalRepr : GraphonSpaceI) := by
    intro n F
    rw [indHomDensityOnSpace_mk]
    have h0 := abs_indHomDensity_sub_le_cutDist F W W.unitIntervalRepr
    rw [Graphon.cutDist_unitIntervalRepr, mul_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  rw [hd, ← tendsto_iff_dist_tendsto_zero, tendsto_graphonSpace_iff_forall_indHomDensity]
  refine forall₂_congr fun n F ↦ ?_
  rw [hind n F, hW n F]

/-- Across arbitrary probability carriers, `cutDist (Ws p.1) (Ws p.2) → 0` as `p.1, p.2 → ∞`
if and only if every finite induced homomorphism density `indHomDensity F (Ws k)` is Cauchy. -/
theorem tendsto_cutDist_prod_iff_forall_indHomDensity_cauchySeq
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] (Ws : ∀ n, Graphon (Ωs n) (μs n)) :
    Tendsto (fun p : ℕ × ℕ ↦ cutDist (Ws p.1) (Ws p.2)) atTop (𝓝 0) ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
        CauchySeq (fun k ↦ indHomDensity F (Ws k)) := by
  have hind : ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
      (fun k ↦ indHomDensity F (Ws k)) =
        fun k ↦ indHomDensityOnSpace F
          (SeparationQuotient.mk (Ws k).unitIntervalRepr : GraphonSpaceI) := by
    intro n F
    funext k
    rw [indHomDensityOnSpace_mk]
    have h0 := abs_indHomDensity_sub_le_cutDist F (Ws k) (Ws k).unitIntervalRepr
    rw [Graphon.cutDist_unitIntervalRepr, mul_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have key := (cauchySeq_iff_tendsto_dist_atTop_0 (u := fun n ↦
    (SeparationQuotient.mk (Ws n).unitIntervalRepr : GraphonSpaceI))).symm.trans
    (cauchySeq_graphonSpace_iff_forall_indHomDensity_cauchySeq _)
  simp only [dist_graphonSpace_mk_mk, Graphon.cutDist_unitIntervalRepr_left,
    Graphon.cutDist_unitIntervalRepr_right] at key
  rw [key]
  refine forall₂_congr fun n F ↦ ?_
  rw [hind n F]

end InducedConvergence

/-! ### 3. Heterogeneous Lovász–Szegedy graphon compactness -/

section HeterogeneousCompactness

universe u

/-- **Heterogeneous Lovász–Szegedy graphon compactness (unit-interval target).** Any sequence of
graphons on arbitrary, possibly varying, probability spaces admits a subsequence converging in
cut distance to a graphon on `(I, volume)`. -/
theorem exists_subseq_cutDist_tendsto_unitInterval
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] (Ws : ∀ n, Graphon (Ωs n) (μs n)) :
    ∃ (W : Graphon I (volume : Measure I)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ cutDist (Ws (φ k)) W) atTop (𝓝 0) := by
  let xs : ℕ → GraphonSpaceI := fun n ↦ SeparationQuotient.mk (Ws n).unitIntervalRepr
  obtain ⟨y, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq xs
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨W, φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hlim
  simpa only [xs, Function.comp_def, dist_graphonSpace_mk_mk,
    Graphon.cutDist_unitIntervalRepr_left] using hlim

/-- **Heterogeneous Lovász–Szegedy graphon compactness (general target).** Any sequence of
graphons on arbitrary, possibly varying, probability spaces admits a subsequence converging in
cut distance to a graphon on any prescribed atomless standard Borel probability space `(Ω, μ)`. -/
theorem exists_subseq_cutDist_tendsto
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] (Ws : ∀ n, Graphon (Ωs n) (μs n)) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ cutDist (Ws (φ k)) W) atTop (𝓝 0) := by
  obtain ⟨W₀, φ, hφ, hlim⟩ := exists_subseq_cutDist_tendsto_unitInterval Ws
  obtain ⟨W, hW⟩ := exists_graphon_cutDist_eq_zero μ W₀
  refine ⟨W, φ, hφ, ?_⟩
  simpa only [cutDist_congr_right hW] using hlim

private lemma tendsto_of_cutDist_tendsto_homDensity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] {Ws : ∀ n, Graphon (Ωs n) (μs n)} {W : Graphon Ω μ}
    {φ : ℕ → ℕ} (hcut : Tendsto (fun k ↦ cutDist (Ws (φ k)) W) atTop (𝓝 0))
    {V : Type u} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    Tendsto (fun k ↦ homDensity F (Ws (φ k))) atTop (𝓝 (homDensity F W)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hcut.const_mul (F.edgeFinset.card : ℝ))
  rw [Real.dist_eq]
  exact abs_homDensity_sub_le_cutDist F (Ws (φ k)) W

private lemma tendsto_of_cutDist_tendsto_indHomDensity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] {Ws : ∀ n, Graphon (Ωs n) (μs n)} {W : Graphon Ω μ}
    {φ : ℕ → ℕ} (hcut : Tendsto (fun k ↦ cutDist (Ws (φ k)) W) atTop (𝓝 0))
    {V : Type u} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun k ↦ indHomDensity F (Ws (φ k))) atTop (𝓝 (indHomDensity F W)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hcut.const_mul (((Fintype.card V).choose 2 : ℕ) : ℝ))
  rw [Real.dist_eq]
  exact abs_indHomDensity_sub_le_cutDist F (Ws (φ k)) W

/-- **Simultaneous heterogeneous compactness in cut distance and all subgraph densities.** Any
sequence of graphons on arbitrary probability spaces admits a subsequence converging in `cutDist`
to a graphon `W` on `(Ω, μ)` while simultaneously converging in both `homDensity` and
`indHomDensity` for every finite simple graph `F`. -/
theorem exists_subseq_cutDist_and_homDensity_tendsto
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μs : ∀ n, Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μs n)] (Ws : ∀ n, Graphon (Ωs n) (μs n)) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ cutDist (Ws (φ k)) W) atTop (𝓝 0) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj],
          Tendsto (fun k ↦ homDensity F (Ws (φ k))) atTop (𝓝 (homDensity F W))) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
          Tendsto (fun k ↦ indHomDensity F (Ws (φ k))) atTop (𝓝 (indHomDensity F W))) := by
  obtain ⟨W, φ, hφ, hcut⟩ := exists_subseq_cutDist_tendsto μ Ws
  exact ⟨W, φ, hφ, hcut, fun F _ ↦ tendsto_of_cutDist_tendsto_homDensity hcut F,
    fun F ↦ tendsto_of_cutDist_tendsto_indHomDensity hcut F⟩

end HeterogeneousCompactness

end DenseGraphLimits

/-! ### 4. Finite-graph isomorphism invariance and Lovász–Szegedy compactness -/

section FiniteGraphCompactness

universe u v

namespace SimpleGraph

open TauCeti.DenseGraphLimits

/-- Finite homomorphism density is invariant under graph isomorphism of the host graph. -/
theorem homDensityFin_eq_of_iso {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (F : SimpleGraph V) {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    homDensityFin F G₁ = homDensityFin F G₂ := by
  let eqv : (F →g G₁) ≃ (F →g G₂) :=
    { toFun := fun ψ ↦ e.toHom.comp ψ
      invFun := fun ψ ↦ e.symm.toHom.comp ψ
      left_inv := fun ψ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  rw [homDensityFin_def, homDensityFin_def, Nat.card_congr eqv,
    Fintype.card_congr e.toEquiv]

/-- Injective homomorphism density is invariant under graph isomorphism of the host graph. -/
theorem injHomDensity_eq_of_iso {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (F : SimpleGraph V) {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    injHomDensity F G₁ = injHomDensity F G₂ := by
  let eqv : {ψ : F →g G₁ // Function.Injective ψ} ≃ {ψ : F →g G₂ // Function.Injective ψ} :=
    { toFun := fun ψ ↦ ⟨e.toHom.comp ψ.1, e.injective.comp ψ.2⟩
      invFun := fun ψ ↦ ⟨e.symm.toHom.comp ψ.1, e.symm.injective.comp ψ.2⟩
      left_inv := fun ψ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  rw [injHomDensity_def, injHomDensity_def, Nat.card_congr eqv,
    Fintype.card_congr e.toEquiv]

end SimpleGraph

namespace DenseGraphLimits

open SimpleGraph TauCeti.DenseGraphLimits

/-- Isomorphic finite graphs on `Fin m₁` and `Fin m₂` have cut distance zero between their
associated unit-interval graphons. -/
theorem cutDist_finiteGraphGraphon_eq_zero_of_iso {m₁ m₂ : ℕ}
    {G₁ : SimpleGraph (Fin m₁)} {G₂ : SimpleGraph (Fin m₂)} (e : G₁ ≃g G₂) :
    cutDist (finiteGraphGraphon G₁) (finiteGraphGraphon G₂) = 0 := by
  have hm : m₁ = m₂ := by simpa using Fintype.card_congr e.toEquiv
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have hm₂ : m₂ = 0 := hm.symm
    subst hm₂
    rw [finiteGraphGraphon_eq_const_zero, finiteGraphGraphon_eq_const_zero, cutDist_self]
  · have hm₂ : 0 < m₂ := hm ▸ hm₁
    refine cutDist_eq_zero_of_forall_homDensity_eq_cross _ _ fun n F _ ↦ ?_
    rw [homDensity_finiteGraphGraphon F hm₁, homDensity_finiteGraphGraphon F hm₂]
    exact homDensityFin_eq_of_iso F e

/-- When a sequence of finite graphs on `Fin (m n)` has growing vertex count `m n → ∞` and
converges in cut distance to a graphon `W`, its injective homomorphism densities `injHomDensity`
converge to `homDensity F W` for every finite pattern graph `F`. -/
theorem tendsto_injHomDensity_of_tendsto_cutDist_finiteGraphGraphon
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop)
    (G : ∀ n, SimpleGraph (Fin (m n))) (W : Graphon Ω μ)
    (hcut : Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0))
    {V : Type u} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    Tendsto (fun n ↦ injHomDensity F (G n)) atTop (𝓝 (homDensity F W)) := by
  have hhom : Tendsto (fun n ↦ homDensityFin F (G n)) atTop (𝓝 (homDensity F W)) := by
    have h := tendsto_of_cutDist_tendsto_homDensity
      (Ws := fun n ↦ finiteGraphGraphon (G n)) (φ := id) hcut F
    simpa only [id_eq, homDensity_finiteGraphGraphon F (hm _)] using h
  have hdiff : Tendsto (fun n ↦ injHomDensity F (G n) - homDensityFin F (G n)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hzero : Tendsto (fun n ↦ ((Fintype.card V).choose 2 : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    simpa only [Fintype.card_fin] using homDensityFin_sub_injHomDensity_le F (G n)
  simpa using hhom.add hdiff

/-- **Finite-graph Lovász–Szegedy compactness (unit-interval target).** Any sequence of nonempty
finite simple graphs admits a subsequence whose step graphons converge in `cutDist` to a
unit-interval graphon. -/
theorem exists_subseq_cutDist_finiteGraphGraphon_tendsto {m : ℕ → ℕ}
    (G : ∀ n, SimpleGraph (Fin (m n))) :
    ∃ (W : Graphon I (volume : Measure I)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G (φ k))) W) atTop (𝓝 0) :=
  exists_subseq_cutDist_tendsto_unitInterval fun n ↦ finiteGraphGraphon (G n)

/-- **Finite-graph Lovász–Szegedy compactness (general target).** Any sequence of finite simple
graphs admits a subsequence whose step graphons converge in `cutDist` to a graphon on any
atomless standard Borel probability space `(Ω, μ)`. -/
theorem exists_subseq_cutDist_finiteGraphGraphon_tendsto_on
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ → ℕ} (G : ∀ n, SimpleGraph (Fin (m n))) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G (φ k))) W) atTop (𝓝 0) :=
  exists_subseq_cutDist_tendsto μ fun n ↦ finiteGraphGraphon (G n)

/-- **Finite-graph Lovász–Szegedy compactness with simultaneous density convergence.** Any
sequence of nonempty finite simple graphs admits a subsequence converging in `cutDist` to a
unit-interval graphon `W` while simultaneously converging in `homDensityFin` and `indHomDensity`
for every finite pattern graph `F`. -/
theorem exists_subseq_finiteGraph_tendsto_homDensityFin
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (G : ∀ n, SimpleGraph (Fin (m n))) :
    ∃ (W : Graphon I (volume : Measure I)) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G (φ k))) W) atTop (𝓝 0) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj],
          Tendsto (fun k ↦ homDensityFin F (G (φ k))) atTop (𝓝 (homDensity F W))) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
          Tendsto (fun k ↦ indHomDensity F (finiteGraphGraphon (G (φ k)))) atTop
            (𝓝 (indHomDensity F W))) := by
  obtain ⟨W, φ, hφ, hcut⟩ := exists_subseq_cutDist_finiteGraphGraphon_tendsto G
  refine ⟨W, φ, hφ, hcut, fun F _ ↦ ?_, fun F ↦ ?_⟩
  · have h := tendsto_of_cutDist_tendsto_homDensity (Ws := fun n ↦ finiteGraphGraphon (G n)) hcut F
    simpa only [homDensity_finiteGraphGraphon F (hm _)] using h
  · exact tendsto_of_cutDist_tendsto_indHomDensity (Ws := fun n ↦ finiteGraphGraphon (G n)) hcut F

/-- **Growing finite-graph compactness including injective homomorphism densities.** Under the
growing-order hypothesis `m n → ∞`, the extracted subsequence converges simultaneously in
`cutDist`, `homDensityFin`, `injHomDensity`, and `indHomDensity` for every finite pattern `F`. -/
theorem exists_subseq_finiteGraph_tendsto_homDensityFin_and_injHomDensity
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop)
    (G : ∀ n, SimpleGraph (Fin (m n))) :
    ∃ (W : Graphon I (volume : Measure I)) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G (φ k))) W) atTop (𝓝 0) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj],
          Tendsto (fun k ↦ homDensityFin F (G (φ k))) atTop (𝓝 (homDensity F W)) ∧
          Tendsto (fun k ↦ injHomDensity F (G (φ k))) atTop (𝓝 (homDensity F W))) ∧
        (∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
          Tendsto (fun k ↦ indHomDensity F (finiteGraphGraphon (G (φ k)))) atTop
            (𝓝 (indHomDensity F W))) := by
  obtain ⟨W, φ, hφ, hcut, hhom, hind⟩ := exists_subseq_finiteGraph_tendsto_homDensityFin hm G
  refine ⟨W, φ, hφ, hcut, fun F _ ↦ ⟨hhom F, ?_⟩, hind⟩
  exact tendsto_injHomDensity_of_tendsto_cutDist_finiteGraphGraphon (fun k ↦ hm (φ k))
    (hm_top.comp hφ.tendsto_atTop) (fun k ↦ G (φ k)) W hcut F

private noncomputable def graphIsoEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := SimpleGraph.map_adj_apply

/-- **Lovász–Szegedy compactness for arbitrary finite vertex types.** Any sequence of nonempty
finite simple graphs `G n : SimpleGraph (V n)` on varying vertex types admits a subsequence `φ`
and a limit graphon `W` on `(Ω, μ)` such that `homDensityFin F (G (φ k)) → homDensity F W`,
for every choice of vertex enumerations `e n : V n ≃ Fin |V n|` the corresponding
`finiteGraphGraphon`s converge to `W` in `cutDist` and `indHomDensity`, and if `|V n| → ∞` then
`injHomDensity F (G (φ k)) → homDensity F W` as well. -/
theorem exists_subseq_finiteGraph_tendsto_of_fintype
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {V : ℕ → Type v} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        (∀ e : ∀ n, V n ≃ Fin (Fintype.card (V n)),
          Tendsto (fun k ↦ cutDist (finiteGraphGraphon ((G (φ k)).map (e (φ k)).toEmbedding)) W)
            atTop (𝓝 0)) ∧
        (∀ {U : Type u} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
          Tendsto (fun k ↦ homDensityFin F (G (φ k))) atTop (𝓝 (homDensity F W))) ∧
        (Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop →
          ∀ {U : Type u} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
            Tendsto (fun k ↦ injHomDensity F (G (φ k))) atTop (𝓝 (homDensity F W))) ∧
        (∀ (e : ∀ n, V n ≃ Fin (Fintype.card (V n))) {U : Type u} [Fintype U]
            (F : SimpleGraph U),
          Tendsto
            (fun k ↦ indHomDensity F (finiteGraphGraphon ((G (φ k)).map (e (φ k)).toEmbedding)))
            atTop (𝓝 (indHomDensity F W))) := by
  let e₀ : ∀ n, V n ≃ Fin (Fintype.card (V n)) := fun n ↦ Fintype.equivFin (V n)
  let G' : ∀ n, SimpleGraph (Fin (Fintype.card (V n))) := fun n ↦ (G n).map (e₀ n).toEmbedding
  have hm : ∀ n, 0 < Fintype.card (V n) := fun _ ↦ Fintype.card_pos
  obtain ⟨W, φ, hφ, hcut⟩ := exists_subseq_cutDist_finiteGraphGraphon_tendsto_on μ G'
  have hcut_all : ∀ e : ∀ n, V n ≃ Fin (Fintype.card (V n)),
      Tendsto (fun k ↦ cutDist (finiteGraphGraphon ((G (φ k)).map (e (φ k)).toEmbedding)) W)
        atTop (𝓝 0) := by
    intro e
    have heq : ∀ n,
        cutDist (finiteGraphGraphon ((G n).map (e n).toEmbedding)) W =
          cutDist (finiteGraphGraphon (G' n)) W := fun n ↦
      cutDist_congr_left
        (cutDist_finiteGraphGraphon_eq_zero_of_iso
          ((graphIsoEquiv (G n) (e n)).symm.trans (graphIsoEquiv (G n) (e₀ n)))) W
    simpa only [heq] using hcut
  refine ⟨W, φ, hφ, hcut_all, ?_, ?_, ?_⟩
  · intro U _ F _
    have h := tendsto_of_cutDist_tendsto_homDensity (Ws := fun n ↦ finiteGraphGraphon (G' n)) hcut F
    have hinv : ∀ n, homDensityFin F (G' n) = homDensityFin F (G n) := fun n ↦
      homDensityFin_eq_of_iso F (graphIsoEquiv (G n) (e₀ n)).symm
    simpa only [homDensity_finiteGraphGraphon F (hm _), hinv] using h
  · intro htop U _ F _
    have h := tendsto_injHomDensity_of_tendsto_cutDist_finiteGraphGraphon (fun k ↦ hm (φ k))
      (htop.comp hφ.tendsto_atTop) (fun k ↦ G' (φ k)) W hcut F
    have hinv : ∀ n, injHomDensity F (G' n) = injHomDensity F (G n) := fun n ↦
      injHomDensity_eq_of_iso F (graphIsoEquiv (G n) (e₀ n)).symm
    simpa only [hinv] using h
  · intro e U _ F
    exact tendsto_of_cutDist_tendsto_indHomDensity
      (Ws := fun n ↦ finiteGraphGraphon ((G n).map (e n).toEmbedding)) (hcut_all e) F

/-- **Lovász–Szegedy compactness assuming only `[Finite (V n)]` and `[Nonempty (V n)]`.** Every
sequence of finite nonempty simple graphs admits a subsequence converging to a limit graphon `W` on
any atomless standard Borel probability space `(Ω, μ)` for all vertex enumerations
`e n : V n ≃ Fin (Nat.card (V n))` and normalized homomorphism counts. -/
theorem exists_subseq_finiteGraph_tendsto_of_finite
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {V : ℕ → Type v} [∀ n, Finite (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) :
    ∃ (W : Graphon Ω μ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        (∀ e : ∀ n, V n ≃ Fin (Nat.card (V n)),
          Tendsto (fun k ↦ cutDist (finiteGraphGraphon ((G (φ k)).map (e (φ k)).toEmbedding)) W)
            atTop (𝓝 0)) ∧
        (∀ {U : Type u} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj],
          Tendsto
            (fun k ↦ (Nat.card (F →g G (φ k)) : ℝ) / ((Nat.card (V (φ k)) : ℝ) ^ Fintype.card U))
            atTop (𝓝 (homDensity F W))) ∧
        (∀ (e : ∀ n, V n ≃ Fin (Nat.card (V n))) {U : Type u} [Fintype U]
            (F : SimpleGraph U),
          Tendsto
            (fun k ↦ indHomDensity F (finiteGraphGraphon ((G (φ k)).map (e (φ k)).toEmbedding)))
            atTop (𝓝 (indHomDensity F W))) := by
  let _ : ∀ n, Fintype (V n) := fun n ↦ Fintype.ofFinite (V n)
  obtain ⟨W, φ, hφ, hcut, hhom, _, hind⟩ := exists_subseq_finiteGraph_tendsto_of_fintype μ G
  refine ⟨W, φ, hφ, ?_, ?_, ?_⟩
  · intro e
    let e' : ∀ n, V n ≃ Fin (Fintype.card (V n)) :=
      fun n ↦ (e n).trans (finCongr Nat.card_eq_fintype_card)
    have heq : ∀ n,
        cutDist (finiteGraphGraphon ((G n).map (e n).toEmbedding)) W =
          cutDist (finiteGraphGraphon ((G n).map (e' n).toEmbedding)) W := fun n ↦
      cutDist_congr_left
        (cutDist_finiteGraphGraphon_eq_zero_of_iso
          ((graphIsoEquiv (G n) (e n)).symm.trans (graphIsoEquiv (G n) (e' n)))) W
    simpa only [heq] using hcut e'
  · intro U _ F _
    simpa only [homDensityFin_def, Nat.card_eq_fintype_card] using hhom F
  · intro e U _ F
    let e' : ∀ n, V n ≃ Fin (Fintype.card (V n)) :=
      fun n ↦ (e n).trans (finCongr Nat.card_eq_fintype_card)
    have heq : ∀ n,
        indHomDensity F (finiteGraphGraphon ((G n).map (e n).toEmbedding)) =
          indHomDensity F (finiteGraphGraphon ((G n).map (e' n).toEmbedding)) := fun n ↦ by
      have h0 := abs_indHomDensity_sub_le_cutDist F
        (finiteGraphGraphon ((G n).map (e n).toEmbedding))
        (finiteGraphGraphon ((G n).map (e' n).toEmbedding))
      rw [cutDist_finiteGraphGraphon_eq_zero_of_iso
        ((graphIsoEquiv (G n) (e n)).symm.trans (graphIsoEquiv (G n) (e' n))), mul_zero] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    simpa only [heq] using hind e' F

end DenseGraphLimits

end FiniteGraphCompactness

namespace DenseGraphLimits

open SimpleGraph TauCeti.DenseGraphLimits

/-! ### 5. Weak isomorphism uniqueness and finite-graph Frieze–Kannan step approximation -/

section UniquenessAndRegularity

/-- **Weak isomorphism uniqueness of cut-distance limits.** If a filter of graphons on arbitrary
probability spaces converges in `cutDist` to both `U` and `W`, then `cutDist U W = 0`. -/
theorem cutDist_eq_zero_of_tendsto_both {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ωι : ι → Type*} [∀ i, MeasurableSpace (Ωι i)] {μι : ∀ i, Measure (Ωι i)}
    [∀ i, IsProbabilityMeasure (μι i)] (Ws : ∀ i, Graphon (Ωι i) (μι i))
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hU : Tendsto (fun i ↦ cutDist (Ws i) U) l (𝓝 0))
    (hW : Tendsto (fun i ↦ cutDist (Ws i) W) l (𝓝 0)) :
    cutDist U W = 0 := by
  refine le_antisymm ?_ (cutDist_nonneg U W)
  have hsum : Tendsto (fun i ↦ cutDist (Ws i) U + cutDist (Ws i) W) l (𝓝 (0 + 0)) := hU.add hW
  rw [add_zero] at hsum
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [cutDist_comm (Ws i) U]
  exact cutDist_triangle U (Ws i) W

/-- **Weak isomorphism uniqueness from homomorphism-density limits.** If every finite homomorphism
density along a nontrivial filter converges to both `homDensity F U` and `homDensity F W`, then
`cutDist U W = 0`. -/
theorem cutDist_eq_zero_of_forall_homDensity_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (f : ∀ n : ℕ, SimpleGraph (Fin n) → ι → ℝ)
    (hU : ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      Tendsto (f n F) l (𝓝 (homDensity F U)))
    (hW : ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      Tendsto (f n F) l (𝓝 (homDensity F W))) :
    cutDist U W = 0 :=
  cutDist_eq_zero_of_forall_homDensity_eq_cross U W fun n F _ ↦
    tendsto_nhds_unique (hU n F) (hW n F)

/-- **Frieze–Kannan cut-distance approximation for general graphons.** Every graphon `W` on any
probability space is approximated within `ε > 0` in cut norm (and hence in `cutDist`) by the
block-average step graphon over a measurable partition with at most `4 ^ ⌈1 / ε²⌉` parts. -/
theorem exists_stepGraphonAvg_cutDist_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p),
      P.parts.card ≤ 4 ^ Nat.ceil (1 / ε ^ 2) ∧
        cutDist W (stepGraphonAvg (μ := μ) P hP W) ≤
          cutNorm μ (W.toSymmKernel - (stepGraphonAvg (μ := μ) P hP W).toSymmKernel) ∧
        cutNorm μ (W.toSymmKernel - (stepGraphonAvg (μ := μ) P hP W).toSymmKernel) ≤ ε := by
  obtain ⟨P, hP, hcard, hcut⟩ := weak_regularity_frieze_kannan μ W hε
  exact ⟨P, hP, hcard, cutDist_le_cutNorm_sub W (stepGraphonAvg (μ := μ) P hP W), hcut⟩

/-- **Frieze–Kannan step-graphon approximation specialized to finite graphs.** For every finite
simple graph `G : SimpleGraph (Fin m)` and `ε > 0`, `finiteGraphGraphon G` admits a measurable
block-average step graphon on at most `4 ^ ⌈1 / ε²⌉` parts satisfying `cutDist ≤ cutNorm ≤ ε`. -/
theorem exists_stepGraphonAvg_cutDist_finiteGraphGraphon_le {m : ℕ}
    (G : SimpleGraph (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Finpartition (Set.univ : Set I)) (hP : ∀ p ∈ P.parts, MeasurableSet p),
      P.parts.card ≤ 4 ^ Nat.ceil (1 / ε ^ 2) ∧
        cutDist (finiteGraphGraphon G)
            (stepGraphonAvg (μ := volume) P hP (finiteGraphGraphon G)) ≤
          cutNorm (volume : Measure I)
            ((finiteGraphGraphon G).toSymmKernel -
              (stepGraphonAvg (μ := volume) P hP (finiteGraphGraphon G)).toSymmKernel) ∧
        cutNorm (volume : Measure I)
          ((finiteGraphGraphon G).toSymmKernel -
            (stepGraphonAvg (μ := volume) P hP (finiteGraphGraphon G)).toSymmKernel) ≤ ε :=
  exists_stepGraphonAvg_cutDist_le (finiteGraphGraphon G) hε

end UniquenessAndRegularity

end DenseGraphLimits

/-! ### 6. Non-degenerate convergent, divergent, and sharpness witnesses -/

section Witnesses

namespace DenseGraphLimits

open SimpleGraph TauCeti.DenseGraphLimits

/-- Exact cut distance between the graphon of the complete graph `K_{n+1}` and the constant-one
graphon on any probability carrier `(Ω, μ)`: $\delta_\square(W_{K_{n+1}}, W_1) = 1 / (n + 1)$. -/
theorem cutDist_finiteGraphGraphon_top_const_one_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    cutDist (finiteGraphGraphon (⊤ : SimpleGraph (Fin (n + 1)))) (Graphon.const μ (1 : I)) =
      1 / ((n : ℝ) + 1) := by
  have hconst :
      cutDist (finiteGraphGraphon (⊤ : SimpleGraph (Fin (n + 1)))) (Graphon.const μ (1 : I)) =
        cutNorm (uniformOn (Set.univ : Set (Fin (n + 1))))
          ((finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin (n + 1)))).toSymmKernel -
            (Graphon.const (uniformOn (Set.univ : Set (Fin (n + 1)))) (1 : I)).toSymmKernel) := by
    rw [finiteGraphGraphon_eq_comap, cutDist_comm,
      cutDist_comap_right _ _ TauCeti.unitInterval.measurePreserving_cellFin, cutDist_comm,
      cutDist_const_right]
  rw [hconst]
  set K := (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin (n + 1)))).toSymmKernel -
    (Graphon.const (uniformOn (Set.univ : Set (Fin (n + 1)))) (1 : I)).toSymmKernel
  have hterm : ∀ i j : Fin (n + 1), K i j = if i = j then (-1 : ℝ) else 0 := fun i j ↦ by
    simp only [K, SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply, SimpleGraph.top_adj, Graphon.const_apply, Set.Icc.coe_one]
    by_cases hij : i = j <;> simp [hij]
  have hrect : ∀ A B : Finset (Fin (n + 1)),
      K.rectIntegral (uniformOn (Set.univ : Set (Fin (n + 1)))) (A : Set (Fin (n + 1)))
          (B : Set (Fin (n + 1))) =
        -((A ∩ B).card : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro A B
    rw [SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
    have hsum : (∑ i ∈ A, ∑ j ∈ B, K i j) = -((A ∩ B).card : ℝ) := by
      simp_rw [hterm, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum]
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine le_antisymm (cutNorm_le _ fun S _ T _ ↦ ?_) ?_
  · let A : Finset (Fin (n + 1)) := S.toFinite.toFinset
    let B : Finset (Fin (n + 1)) := T.toFinite.toFinset
    rw [show S = (A : Set (Fin (n + 1))) from S.toFinite.coe_toFinset.symm,
      show T = (B : Set (Fin (n + 1))) from T.toFinite.coe_toFinset.symm, hrect]
    have hcard : ((A ∩ B).card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (A ∩ B).card_le_univ.trans_eq (Fintype.card_fin (n + 1))
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _)]
    push_cast
    rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) hnpos]
    nlinarith
  · have h := abs_rectIntegral_le_cutNorm (uniformOn (Set.univ : Set (Fin (n + 1)))) K
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
    rw [hrect, Finset.inter_self, Finset.card_univ, Fintype.card_fin] at h
    push_cast at h
    rwa [abs_div, abs_neg, abs_of_pos hnpos, abs_of_pos (sq_pos_of_pos hnpos), sq,
      div_mul_cancel_left₀ hnpos.ne', ← one_div] at h

/-- The complete graph sequence `K_{n+1}` converges in cut distance to the constant-one graphon on
any probability space `(Ω, μ)`. -/
theorem tendsto_cutDist_finiteGraphGraphon_top_const_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto
      (fun n : ℕ ↦
        cutDist (finiteGraphGraphon (⊤ : SimpleGraph (Fin (n + 1)))) (Graphon.const μ (1 : I)))
      atTop (𝓝 0) := by
  simp_rw [cutDist_finiteGraphGraphon_top_const_one_eq μ]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end DenseGraphLimits

namespace SimpleGraph

open DenseGraphLimits TauCeti.DenseGraphLimits

/-- Every finite pattern graph `F` has `homDensityFin F K_{n+1} → 1`. -/
theorem tendsto_homDensityFin_top {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ homDensityFin F (⊤ : SimpleGraph (Fin (n + 1)))) atTop (𝓝 1) := by
  classical
  have hcut := tendsto_cutDist_finiteGraphGraphon_top_const_one (volume : Measure I)
  have h := tendsto_of_cutDist_tendsto_homDensity
    (Ws := fun n ↦ finiteGraphGraphon (⊤ : SimpleGraph (Fin (n + 1)))) (φ := id) hcut F
  simpa only [id_eq, homDensity_finiteGraphGraphon F (Nat.succ_pos _), homDensity_const,
    Set.Icc.coe_one, one_pow] using h

/-- Every finite pattern graph `F` has `injHomDensity F K_{n+1} → 1`. -/
theorem tendsto_injHomDensity_top {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ injHomDensity F (⊤ : SimpleGraph (Fin (n + 1)))) atTop (𝓝 1) := by
  classical
  have hcut := tendsto_cutDist_finiteGraphGraphon_top_const_one (volume : Measure I)
  have h := tendsto_injHomDensity_of_tendsto_cutDist_finiteGraphGraphon (fun _ ↦ Nat.succ_pos _)
    (tendsto_add_atTop_nat 1) (fun n ↦ (⊤ : SimpleGraph (Fin (n + 1))))
    (Graphon.const (volume : Measure I) (1 : I)) hcut F
  simpa only [homDensity_const, Set.Icc.coe_one, one_pow] using h

private def sumFinEquivProd (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin 2 × Fin (n + 1) where
  toFun
    | .inl i => (0, i)
    | .inr i => (1, i)
  invFun
    | (0, i) => .inl i
    | (1, i) => .inr i
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl

/-- Exact homomorphism density of any finite graph `F` in the balanced complete bipartite graph
$K_{n+1, n+1}$: for every $n$, $t(F, K_{n+1, n+1}) = t(F, K_2)$. -/
theorem homDensityFin_completeBipartiteGraph_eq {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) :
    homDensityFin F (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))) =
      homDensityFin F (⊤ : SimpleGraph (Fin 2)) := by
  let sEquiv := sumFinEquivProd n
  have hadj : ∀ x y : Fin (n + 1) ⊕ Fin (n + 1),
      (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))).Adj x y ↔
        (sEquiv x).1 ≠ (sEquiv y).1 := fun x y ↦ by
    cases x <;> cases y <;> simp [completeBipartiteGraph_adj, sEquiv, sumFinEquivProd]
  let homEquiv : (F →g completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))) ≃
      (F →g (⊤ : SimpleGraph (Fin 2))) × (V → Fin (n + 1)) :=
    { toFun := fun ψ ↦
        (⟨fun v ↦ (sEquiv (ψ v)).1, fun h ↦ by
          simpa only [SimpleGraph.top_adj] using (hadj _ _).1 (ψ.map_rel h)⟩,
          fun v ↦ (sEquiv (ψ v)).2)
      invFun := fun p ↦
        ⟨fun v ↦ sEquiv.symm (p.1 v, p.2 v), fun h ↦ by
          rw [hadj]
          simpa only [Equiv.apply_symm_apply, SimpleGraph.top_adj] using p.1.map_rel h⟩
      left_inv := fun ψ ↦ by ext v; simp
      right_inv := fun p ↦ by
        ext v <;> simp }
  rw [homDensityFin_def, homDensityFin_def, Nat.card_congr homEquiv, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin (n + 1)), Nat.card_eq_fintype_card (α := V),
    Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcard : n + 1 + (n + 1) = 2 * (n + 1) := by ring
  rw [hcard]
  push_cast
  rw [mul_pow]
  have hpos : ((n : ℝ) + 1) ^ Fintype.card V ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hpos

end SimpleGraph

namespace DenseGraphLimits

open SimpleGraph TauCeti.DenseGraphLimits

/-- For every $n$ and every vertex enumeration $e : \mathrm{Fin}(n + 1) \oplus \mathrm{Fin}(n + 1)
\simeq \mathrm{Fin}(2(n + 1))$, the graphon of $K_{n+1, n+1}$ is at cut distance zero from the
symmetric $2 \times 2$ bipartite block graphon $W_{K_2}$. -/
theorem cutDist_finiteGraphGraphon_completeBipartiteGraph_eq_zero (n : ℕ)
    (e : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * (n + 1))) :
    cutDist
        (finiteGraphGraphon
          ((completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))).map e.toEmbedding))
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) = 0 := by
  refine cutDist_eq_zero_of_forall_homDensity_eq_cross _ _ fun k F _ ↦ ?_
  have he : completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1)) ≃g
      (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))).map e.toEmbedding :=
    graphIsoEquiv _ e
  rw [homDensity_finiteGraphGraphon F (by positivity),
    homDensityFin_eq_of_iso F he.symm, homDensityFin_completeBipartiteGraph_eq,
    ← homDensity_finiteGraphGraphon F (by norm_num)]

/-- Every finite pattern `F` satisfies `injHomDensity F K_{n+1, n+1} → t(F, W_{K_2})`. -/
theorem tendsto_injHomDensity_completeBipartiteGraph {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] :
    Tendsto
      (fun n : ℕ ↦ injHomDensity F (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))))
      atTop (𝓝 (homDensity F (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))))) := by
  have heq : ∀ n : ℕ, homDensityFin F (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))) =
      homDensity F (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) := fun n ↦ by
    rw [homDensityFin_completeBipartiteGraph_eq, ← homDensity_finiteGraphGraphon F (by norm_num)]
  have hdiff : Tendsto
      (fun n : ℕ ↦
        injHomDensity F (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))) -
          homDensityFin F (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1))))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hzero : Tendsto
        (fun n : ℕ ↦ ((Fintype.card V).choose 2 : ℝ) / ((2 * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun n ↦ by omega) (tendsto_add_atTop_nat 1)))
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    have h := homDensityFin_sub_injHomDensity_le F
      (completeBipartiteGraph (Fin (n + 1)) (Fin (n + 1)))
    rwa [Fintype.card_sum, Fintype.card_fin, show n + 1 + (n + 1) = 2 * (n + 1) by ring] at h
  simpa only [heq, sub_add_cancel, zero_add] using hdiff.add_const
    (homDensity F (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))))

/-- The symmetric $2 \times 2$ bipartite limit graphon $W_{K_2}$ is non-constant: it has nonzero
cut distance from every constant graphon `Graphon.const μ p`. -/
theorem finiteGraphGraphon_top_two_not_cutDist_const
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    cutDist (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) (Graphon.const μ p) ≠ 0 := by
  intro hzero
  have heq := forall_homDensity_eq_of_cutDist_eq_zero _ _ hzero
  have hk2 := heq 2 (⊤ : SimpleGraph (Fin 2))
  have hk3 := heq 3 (⊤ : SimpleGraph (Fin 3))
  have h2 : homDensity (⊤ : SimpleGraph (Fin 2)) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) =
      1 / 2 := by
    rw [homDensity_finiteGraphGraphon _ (by norm_num), homDensityFin_def,
      SimpleGraph.card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hc : Finset.card
        (Finset.univ.filter fun ψ : Fin 2 → Fin 2 ↦
          ∀ a b, (⊤ : SimpleGraph (Fin 2)).Adj a b → (⊤ : SimpleGraph (Fin 2)).Adj (ψ a) (ψ b)) =
        2 := by decide
    rw [hc, Fintype.card_fin]
    norm_num
  have h3 : homDensity (⊤ : SimpleGraph (Fin 3)) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) =
      0 := by
    rw [homDensity_finiteGraphGraphon _ (by norm_num), homDensityFin_def,
      SimpleGraph.card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hc : Finset.card
        (Finset.univ.filter fun ψ : Fin 3 → Fin 2 ↦
          ∀ a b, (⊤ : SimpleGraph (Fin 3)).Adj a b → (⊤ : SimpleGraph (Fin 2)).Adj (ψ a) (ψ b)) =
        0 := by decide
    rw [hc]
    norm_num
  have hc2 : homDensity (⊤ : SimpleGraph (Fin 2)) (Graphon.const μ p) = (p : ℝ) := by
    rw [homDensity_const]
    have he : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    rw [he, pow_one]
  have hc3 : homDensity (⊤ : SimpleGraph (Fin 3)) (Graphon.const μ p) = (p : ℝ) ^ 3 := by
    rw [homDensity_const]
    have he : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    rw [he]
  rw [h2, hc2] at hk2
  rw [h3, hc3, ← hk2] at hk3
  norm_num at hk3

private lemma homDensityFin_top_fin_two_bot (m : ℕ) :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin (m + 1))) = 0 := by
  rw [homDensityFin_def, SimpleGraph.card_hom_eq_card_adjPreservingMaps,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : Finset.card
      (Finset.univ.filter fun ψ : Fin 2 → Fin (m + 1) ↦
        ∀ a b, (⊤ : SimpleGraph (Fin 2)).Adj a b →
          (⊥ : SimpleGraph (Fin (m + 1))).Adj (ψ a) (ψ b)) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ψ _ h
    exact h 0 1 (by decide)
  rw [h0]
  norm_num

/-- **Necessity of extracting a subsequence.** The alternating sequence taking `⊥` at even indices
and `⊤` at odd indices on `Fin (n + 1)` has no cut-distance limit graphon on any probability
space `(Ω, μ)`, even though compactness guarantees a convergent subsequence. -/
theorem not_exists_tendsto_cutDist_finiteGraphGraphon_alternating
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ ∃ W : Graphon Ω μ,
        Tendsto
          (fun n : ℕ ↦
            cutDist (finiteGraphGraphon (if Even n then (⊥ : SimpleGraph (Fin (n + 1))) else ⊤))
              W)
          atTop (𝓝 0) := by
  rintro ⟨W, hW⟩
  have hhom : Tendsto
      (fun n : ℕ ↦
        homDensityFin (⊤ : SimpleGraph (Fin 2))
          (if Even n then (⊥ : SimpleGraph (Fin (n + 1))) else ⊤))
      atTop (𝓝 (homDensity (⊤ : SimpleGraph (Fin 2)) W)) := by
    have h := tendsto_of_cutDist_tendsto_homDensity
      (Ws := fun n ↦
        finiteGraphGraphon (if Even n then (⊥ : SimpleGraph (Fin (n + 1))) else ⊤))
      (φ := id) hW (⊤ : SimpleGraph (Fin 2))
    simpa only [id_eq, homDensity_finiteGraphGraphon _ (Nat.succ_pos _)] using h
  have h0 : Tendsto
      (fun k : ℕ ↦
        homDensityFin (⊤ : SimpleGraph (Fin 2))
          (if Even (2 * k) then (⊥ : SimpleGraph (Fin (2 * k + 1))) else ⊤))
      atTop (𝓝 0) := by
    have hev : ∀ k : ℕ, Even (2 * k) := fun k ↦ ⟨k, by ring⟩
    simp_rw [hev, ite_true, homDensityFin_top_fin_two_bot]
    exact tendsto_const_nhds
  have h1 : Tendsto
      (fun k : ℕ ↦
        homDensityFin (⊤ : SimpleGraph (Fin 2))
          (if Even (2 * k + 1) then (⊥ : SimpleGraph (Fin (2 * k + 1 + 1))) else ⊤))
      atTop (𝓝 1) := by
    have hodd : ∀ k : ℕ, ¬ Even (2 * k + 1) := fun k ⟨m, hm⟩ ↦ by omega
    simp_rw [hodd, ite_false]
    exact (tendsto_homDensityFin_top (⊤ : SimpleGraph (Fin 2))).comp
      ((strictMono_mul_left_of_pos (by norm_num)).add_const 1).tendsto_atTop
  have hlim0 := tendsto_nhds_unique
    (hhom.comp (strictMono_mul_left_of_pos (by norm_num)).tendsto_atTop) h0
  have hlim1 := tendsto_nhds_unique
    (hhom.comp ((strictMono_mul_left_of_pos (by norm_num)).add_const 1).tendsto_atTop) h1
  linarith

/-- The alternating sequence `⊥, ⊤, ⊥, ⊤, ...` on `Fin (n + 1)` is not Cauchy in `cutDist`. -/
theorem not_tendsto_cutDist_prod_finiteGraphGraphon_alternating :
    ¬ Tendsto
        (fun p : ℕ × ℕ ↦
          cutDist
            (finiteGraphGraphon (if Even p.1 then (⊥ : SimpleGraph (Fin (p.1 + 1))) else ⊤))
            (finiteGraphGraphon (if Even p.2 then (⊥ : SimpleGraph (Fin (p.2 + 1))) else ⊤)))
        atTop (𝓝 0) := by
  intro hcauchy
  obtain ⟨W, hW⟩ :=
    (exists_graphon_tendsto_cutDist_iff_tendsto_cutDist_prod (volume : Measure I)
      fun n : ℕ ↦
        finiteGraphGraphon (if Even n then (⊥ : SimpleGraph (Fin (n + 1))) else ⊤)).2
      hcauchy
  exact not_exists_tendsto_cutDist_finiteGraphGraphon_alternating (volume : Measure I) ⟨W, hW⟩

/-- **Sharpness of the growing-order condition for `injHomDensity`.** The constant sequence `K_2`
on `Fin 2` converges in `cutDist` (and in `homDensityFin`) to `W_{K_2}`, yet its injective edge
density `injHomDensity K_2 K_2 = 1` does not converge to `homDensity K_2 W_{K_2} = 1 / 2`. -/
theorem exists_const_graphSeq_tendsto_cutDist_not_tendsto_injHomDensity :
    ∃ (G : ℕ → SimpleGraph (Fin 2)) (W : Graphon I (volume : Measure I)),
      Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) ∧
        ¬ Tendsto (fun n ↦ injHomDensity (⊤ : SimpleGraph (Fin 2)) (G n)) atTop
            (𝓝 (homDensity (⊤ : SimpleGraph (Fin 2)) W)) := by
  refine ⟨fun _ ↦ (⊤ : SimpleGraph (Fin 2)), finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)),
    by simp [cutDist_self], fun hlim ↦ ?_⟩
  have h1 : injHomDensity (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 :=
    injHomDensity_top_right (⊤ : SimpleGraph (Fin 2)) le_rfl
  have h2 : homDensity (⊤ : SimpleGraph (Fin 2)) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) =
      1 / 2 := by
    rw [homDensity_finiteGraphGraphon _ (by norm_num), homDensityFin_def,
      SimpleGraph.card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hc : Finset.card
        (Finset.univ.filter fun ψ : Fin 2 → Fin 2 ↦
          ∀ a b, (⊤ : SimpleGraph (Fin 2)).Adj a b → (⊤ : SimpleGraph (Fin 2)).Adj (ψ a) (ψ b)) =
        2 := by decide
    rw [hc, Fintype.card_fin]
    norm_num
  simp only [h1, h2] at hlim
  have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

end DenseGraphLimits

end Witnesses
