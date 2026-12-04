module

public import PaperLib.Probability.MarkovChain.KrylovBogolyubov
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Compact Metric Wasserstein Geometry and Feller Invariant Measures

Let $X$ be a compact metric space equipped with its Borel $\sigma$-algebra, and let
$1 \le p < \infty$. Every Borel probability measure on $X$ has finite $p$-moment, giving a
canonical bijection between `TauCeti.WassersteinSpace p X` and
`MeasureTheory.ProbabilityMeasure X`. Because bounded continuous functions capture the $p$-moment
convergence on compact spaces, this bijection is a homeomorphism:

1. **Universal finite moments and embedding**: `OptimalTransport.hasFiniteMoment_of_compactSpace`
   and `OptimalTransport.ofProbabilityMeasure` embed `ProbabilityMeasure X` into
   `TauCeti.WassersteinSpace p X` for every exponent $p \in [0, \infty]$.
2. **Homeomorphism with weak convergence**: `OptimalTransport.continuous_ofProbabilityMeasure` and
   `OptimalTransport.homeomorphProbabilityMeasure` show that `TauCeti.WassersteinSpace p X` is
   homeomorphic to `MeasureTheory.ProbabilityMeasure X` for every $1 \le p < \infty$.
3. **Compactness and nearest-point attainment**:
   `OptimalTransport.isCompact_univ_wassersteinSpace`,
   `OptimalTransport.compactSpace_wassersteinSpace` (an explicit `theorem`, avoiding any orphan
   global `instance` on `TauCeti.WassersteinSpace`),
   `OptimalTransport.isSeqCompact_univ_wassersteinSpace`,
   `OptimalTransport.exists_isMinOn_dist_wassersteinSpace`, and
   `OptimalTransport.infDist_eq_zero_iff_mem_wassersteinSpace`.
4. **Feller Markov invariant measures**: closedness
   (`OptimalTransport.isClosed_invariantMeasures`),
   compactness (`OptimalTransport.isCompact_invariantMeasures`), nonemptiness
   (`OptimalTransport.nonempty_invariantMeasures`), and nearest-point attainment onto
   `OptimalTransport.invariantMeasures p κ`.
5. **Witnesses and sharpness**: concrete distance and Krylov--Bogolyubov compactness witnesses on
   $[0, 1]$, a non-compact sharpness witness on $\mathbb{R}$, and an exponent-$p = \infty$
   sharpness witness on $[0, 1]$.

## Main declarations

- `OptimalTransport.hasFiniteMoment_of_compactSpace`, `OptimalTransport.ofProbabilityMeasure`,
  `OptimalTransport.ofProbabilityMeasure_def`, `OptimalTransport.coe_ofProbabilityMeasure`,
  `OptimalTransport.toProbabilityMeasure_ofProbabilityMeasure`,
  `OptimalTransport.ofProbabilityMeasure_toProbabilityMeasure`,
  `OptimalTransport.ofProbabilityMeasure_injective`, `OptimalTransport.equivProbabilityMeasure`,
  `OptimalTransport.equivProbabilityMeasure_def`,
  `OptimalTransport.equivProbabilityMeasure_apply`,
  `OptimalTransport.equivProbabilityMeasure_symm_apply`.
- `OptimalTransport.continuous_ofProbabilityMeasure`,
  `OptimalTransport.homeomorphProbabilityMeasure`,
  `OptimalTransport.homeomorphProbabilityMeasure_def`,
  `OptimalTransport.homeomorphProbabilityMeasure_apply`,
  `OptimalTransport.homeomorphProbabilityMeasure_symm_apply`,
  `OptimalTransport.isHomeomorph_toProbabilityMeasure`,
  `OptimalTransport.isHomeomorph_ofProbabilityMeasure`.
- `OptimalTransport.isCompact_univ_wassersteinSpace`,
  `OptimalTransport.compactSpace_wassersteinSpace`,
  `OptimalTransport.isSeqCompact_univ_wassersteinSpace`,
  `OptimalTransport.isCompact_of_isClosed_wassersteinSpace`,
  `OptimalTransport.exists_isMinOn_dist_wassersteinSpace`,
  `OptimalTransport.infDist_eq_zero_iff_mem_wassersteinSpace`.
- `OptimalTransport.invariantMeasures`, `OptimalTransport.invariantMeasures_def`,
  `OptimalTransport.mem_invariantMeasures_iff`, `OptimalTransport.isClosed_invariantMeasures`,
  `OptimalTransport.isCompact_invariantMeasures`,
  `OptimalTransport.isSeqCompact_invariantMeasures`,
  `OptimalTransport.nonempty_invariantMeasures`,
  `OptimalTransport.exists_isMinOn_dist_invariantMeasures`.
- `OptimalTransport.dist_ofProbabilityMeasure_diracProba_unitIcc`,
  `OptimalTransport.isCompact_invariantMeasures_dyadicContraction`,
  `OptimalTransport.exists_isMinOn_dist_invariantMeasures_dyadicContraction`,
  `OptimalTransport.not_isCompact_univ_wassersteinSpace_real`,
  `OptimalTransport.not_isCompact_univ_wassersteinSpace_top_unitIcc`,
  `OptimalTransport.not_continuous_ofProbabilityMeasure_top_unitIcc`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace OptimalTransport

/-! ### 1. Universal finite moments and embedding from `ProbabilityMeasure` -/

section Embedding

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Every Borel probability measure on a compact pseudometric space has finite `p`-moment for
every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_of_compactSpace (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (μ : Measure X) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  exact TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

/-- Canonical inclusion of `ProbabilityMeasure X` into `TauCeti.WassersteinSpace p X` on a
compact pseudometric space. -/
def ofProbabilityMeasure (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ)

/-- Definitional unfolding of `OptimalTransport.ofProbabilityMeasure`. -/
theorem ofProbabilityMeasure_def (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    ofProbabilityMeasure p μ =
      TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ) := by
  rw [ofProbabilityMeasure]

/-- Underlying `ProbabilityMeasure` of `ofProbabilityMeasure p μ`. -/
theorem toProbabilityMeasure_ofProbabilityMeasure (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    (ofProbabilityMeasure p μ : ProbabilityMeasure X) = μ := by
  rw [ofProbabilityMeasure_def, TauCeti.WassersteinSpace.coe_mk]

/-- Underlying `Measure` of `ofProbabilityMeasure p μ`. -/
@[simp]
theorem coe_ofProbabilityMeasure (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    ((ofProbabilityMeasure p μ : ProbabilityMeasure X) : Measure X) = (μ : Measure X) := by
  rw [toProbabilityMeasure_ofProbabilityMeasure]

/-- Applying `ofProbabilityMeasure` to the underlying probability measure of a point in
`TauCeti.WassersteinSpace p X` recovers that point. -/
@[simp]
theorem ofProbabilityMeasure_toProbabilityMeasure (p : ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace p X) :
    ofProbabilityMeasure p (μ : ProbabilityMeasure X) = μ := by
  rw [ofProbabilityMeasure_def, TauCeti.WassersteinSpace.mk_coe]

/-- `ofProbabilityMeasure p` is injective. -/
theorem ofProbabilityMeasure_injective (p : ℝ≥0∞) :
    Function.Injective (ofProbabilityMeasure (X := X) p) := by
  intro μ ν h
  simpa only [toProbabilityMeasure_ofProbabilityMeasure] using
    congrArg TauCeti.WassersteinSpace.toProbabilityMeasure h

/-- Canonical bijection between `TauCeti.WassersteinSpace p X` and `ProbabilityMeasure X` on a
compact pseudometric space. -/
def equivProbabilityMeasure (p : ℝ≥0∞) :
    TauCeti.WassersteinSpace p X ≃ ProbabilityMeasure X where
  toFun μ := (μ : ProbabilityMeasure X)
  invFun := ofProbabilityMeasure p
  left_inv := ofProbabilityMeasure_toProbabilityMeasure p
  right_inv := toProbabilityMeasure_ofProbabilityMeasure p

/-- Definitional equation for `OptimalTransport.equivProbabilityMeasure`. -/
theorem equivProbabilityMeasure_def (p : ℝ≥0∞) :
    equivProbabilityMeasure (X := X) p =
      { toFun := fun μ ↦ (μ : ProbabilityMeasure X)
        invFun := ofProbabilityMeasure p
        left_inv := ofProbabilityMeasure_toProbabilityMeasure p
        right_inv := toProbabilityMeasure_ofProbabilityMeasure p } := by
  rw [equivProbabilityMeasure]

/-- Application formula for `OptimalTransport.equivProbabilityMeasure`. -/
@[simp]
theorem equivProbabilityMeasure_apply (p : ℝ≥0∞) (μ : TauCeti.WassersteinSpace p X) :
    equivProbabilityMeasure p μ = (μ : ProbabilityMeasure X) := by
  rw [equivProbabilityMeasure_def]
  rfl

/-- Inverse application formula for `OptimalTransport.equivProbabilityMeasure`. -/
@[simp]
theorem equivProbabilityMeasure_symm_apply (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    (equivProbabilityMeasure p).symm μ = ofProbabilityMeasure p μ := by
  rw [equivProbabilityMeasure_def]
  rfl

end Embedding

/-! ### 2. Topological equivalence with weak convergence -/

section Homeomorphism

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric space, for finite `1 ≤ p < ∞`, the canonical embedding
`ofProbabilityMeasure p : ProbabilityMeasure X → TauCeti.WassersteinSpace p X` is continuous. -/
theorem continuous_ofProbabilityMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Continuous (ofProbabilityMeasure (X := X) p) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    refine continuous_iff_continuousAt.mpr fun μ ↦ ?_
    refine (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
      hp x₀).mpr ⟨?_, ?_⟩
    · rw [toProbabilityMeasure_ofProbabilityMeasure]
      exact tendsto_id.congr fun ν ↦ (toProbabilityMeasure_ofProbabilityMeasure p ν).symm
    · have hcont : Continuous fun y : X ↦ dist x₀ y ^ p.toReal :=
        (continuous_const.dist continuous_id).rpow_const fun _ ↦
          Or.inr ENNReal.toReal_nonneg
      let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
      have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) g
      have heq (ν : ProbabilityMeasure X) :
          ∫⁻ y, edist x₀ y ^ p.toReal
              ∂((ofProbabilityMeasure p ν : ProbabilityMeasure X) : Measure X) =
            ENNReal.ofReal (∫ y, g y ∂(ν : Measure X)) := by
        rw [coe_ofProbabilityMeasure, ofReal_integral_eq_lintegral_ofReal (g.integrable _)
          (.of_forall fun y ↦ by
            change 0 ≤ dist x₀ y ^ p.toReal
            positivity)]
        refine lintegral_congr fun y ↦ ?_
        change edist x₀ y ^ p.toReal = ENNReal.ofReal (dist x₀ y ^ p.toReal)
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
      simp_rw [heq]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hweak
  · rw [not_nonempty_iff] at hX
    have : IsEmpty (ProbabilityMeasure X) :=
      ⟨fun μ ↦ (nonempty_of_isProbabilityMeasure (μ : Measure X)).elim isEmptyElim⟩
    exact continuous_of_discreteTopology

/-- On a compact metric space, for finite `1 ≤ p < ∞`, `TauCeti.WassersteinSpace p X` is
homeomorphic to `ProbabilityMeasure X` with the weak topology. -/
noncomputable def homeomorphProbabilityMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TauCeti.WassersteinSpace p X ≃ₜ ProbabilityMeasure X where
  toFun μ := (μ : ProbabilityMeasure X)
  invFun := ofProbabilityMeasure p
  left_inv := ofProbabilityMeasure_toProbabilityMeasure p
  right_inv := toProbabilityMeasure_ofProbabilityMeasure p
  continuous_toFun := TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  continuous_invFun := continuous_ofProbabilityMeasure p hp

/-- Definitional unfolding of `OptimalTransport.homeomorphProbabilityMeasure` into its underlying
equivalence. -/
theorem homeomorphProbabilityMeasure_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (homeomorphProbabilityMeasure (X := X) p hp).toEquiv = equivProbabilityMeasure p := by
  ext μ
  rw [homeomorphProbabilityMeasure, equivProbabilityMeasure_apply]
  rfl

/-- Forward evaluation of `OptimalTransport.homeomorphProbabilityMeasure`. -/
@[simp]
theorem homeomorphProbabilityMeasure_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) :
    homeomorphProbabilityMeasure p hp μ = (μ : ProbabilityMeasure X) := by
  rw [homeomorphProbabilityMeasure]
  rfl

/-- Inverse evaluation of `OptimalTransport.homeomorphProbabilityMeasure`. -/
@[simp]
theorem homeomorphProbabilityMeasure_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : ProbabilityMeasure X) :
    (homeomorphProbabilityMeasure p hp).symm μ = ofProbabilityMeasure p μ := by
  rw [homeomorphProbabilityMeasure]
  rfl

/-- The forgetful map `TauCeti.WassersteinSpace.toProbabilityMeasure` is a homeomorphism when
`X` is a compact metric space and `1 ≤ p < ∞`. -/
theorem isHomeomorph_toProbabilityMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsHomeomorph
      (TauCeti.WassersteinSpace.toProbabilityMeasure :
        TauCeti.WassersteinSpace p X → ProbabilityMeasure X) := by
  have heq : (TauCeti.WassersteinSpace.toProbabilityMeasure :
        TauCeti.WassersteinSpace p X → ProbabilityMeasure X) =
      homeomorphProbabilityMeasure p hp := by
    ext1 μ
    exact (homeomorphProbabilityMeasure_apply p hp μ).symm
  rw [heq]
  exact (homeomorphProbabilityMeasure p hp).isHomeomorph

/-- The canonical embedding `ofProbabilityMeasure p` is a homeomorphism when `X` is a compact
metric space and `1 ≤ p < ∞`. -/
theorem isHomeomorph_ofProbabilityMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsHomeomorph (ofProbabilityMeasure (X := X) p) := by
  have heq : ofProbabilityMeasure (X := X) p = (homeomorphProbabilityMeasure p hp).symm := by
    ext1 μ
    exact (homeomorphProbabilityMeasure_symm_apply p hp μ).symm
  rw [heq]
  exact (homeomorphProbabilityMeasure p hp).symm.isHomeomorph

end Homeomorphism

/-! ### 3. Compactness and nearest-point attainment in `WassersteinSpace` -/

section Compactness

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For finite `1 ≤ p < ∞` on a compact metric space, the entire space
`TauCeti.WassersteinSpace p X` is compact. -/
theorem isCompact_univ_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsCompact (Set.univ : Set (TauCeti.WassersteinSpace p X)) := by
  have : CompactSpace (ProbabilityMeasure X) :=
    MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure.mp ‹CompactSpace X›
  have hImg : (homeomorphProbabilityMeasure (X := X) p hp).symm '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (homeomorphProbabilityMeasure p hp).symm.surjective
  rw [← hImg]
  exact isCompact_univ.image (homeomorphProbabilityMeasure p hp).symm.continuous

/-- `CompactSpace (TauCeti.WassersteinSpace p X)` as an explicit `theorem` (not an orphan
global `instance`) for finite `1 ≤ p < ∞` on a compact metric space. -/
theorem compactSpace_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    CompactSpace (TauCeti.WassersteinSpace p X) :=
  ⟨isCompact_univ_wassersteinSpace p hp⟩

/-- For finite `1 ≤ p < ∞` on a compact metric space, `TauCeti.WassersteinSpace p X` is
sequentially compact. -/
theorem isSeqCompact_univ_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsSeqCompact (Set.univ : Set (TauCeti.WassersteinSpace p X)) :=
  (isCompact_univ_wassersteinSpace p hp).isSeqCompact

/-- Every closed subset of `TauCeti.WassersteinSpace p X` is compact when `X` is a compact metric
space and `1 ≤ p < ∞`. -/
theorem isCompact_of_isClosed_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set (TauCeti.WassersteinSpace p X)} (hS : IsClosed S) : IsCompact S :=
  (isCompact_univ_wassersteinSpace p hp).of_isClosed_subset hS (Set.subset_univ S)

/-- **Nearest-point attainment in compact Wasserstein spaces**: on a compact metric space with
`1 ≤ p < ∞`, every nonempty closed subset `S` of `TauCeti.WassersteinSpace p X` attains its
infimal Wasserstein distance from any law `μ`. -/
theorem exists_isMinOn_dist_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set (TauCeti.WassersteinSpace p X)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (μ : TauCeti.WassersteinSpace p X) :
    ∃ π ∈ S, dist μ π = Metric.infDist μ S := by
  have hS_compact : IsCompact S := isCompact_of_isClosed_wassersteinSpace p hp hS_closed
  obtain ⟨π, hπS, hmin⟩ := hS_compact.exists_isMinOn hS_ne
    (continuous_const.dist continuous_id).continuousOn
  refine ⟨π, hπS, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hπS)⟩
  exact (Metric.le_infDist hS_ne).mpr fun ν hνS ↦ hmin hνS

/-- On a compact metric space, a nonempty closed subset `S` of `TauCeti.WassersteinSpace p X` has
`Metric.infDist μ S = 0` if and only if `μ ∈ S`. -/
theorem infDist_eq_zero_iff_mem_wassersteinSpace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {S : Set (TauCeti.WassersteinSpace p X)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (μ : TauCeti.WassersteinSpace p X) :
    Metric.infDist μ S = 0 ↔ μ ∈ S :=
  (hS_closed.mem_iff_infDist_zero hS_ne).symm

end Compactness

/-! ### 4. Invariant probability measures for Feller kernels -/

section InvariantMeasures

/-- The set of `κ`-invariant Borel probability measures viewed inside
`TauCeti.WassersteinSpace p X`. -/
def invariantMeasures {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X X) :
    Set (TauCeti.WassersteinSpace p X) :=
  {π | κ.Invariant ((π : ProbabilityMeasure X) : Measure X)}

/-- Definitional unfolding of `OptimalTransport.invariantMeasures`. -/
theorem invariantMeasures_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X X) :
    invariantMeasures (X := X) p κ =
      {π : TauCeti.WassersteinSpace p X |
        κ.Invariant ((π : ProbabilityMeasure X) : Measure X)} := by
  rw [invariantMeasures]

/-- Membership characterization for `OptimalTransport.invariantMeasures`. -/
@[simp]
theorem mem_invariantMeasures_iff {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (κ : ProbabilityTheory.Kernel X X) (π : TauCeti.WassersteinSpace p X) :
    π ∈ invariantMeasures p κ ↔ κ.Invariant ((π : ProbabilityMeasure X) : Measure X) := by
  rw [invariantMeasures_def]
  rfl

/-- The set of `κ`-invariant probability measures is closed in `TauCeti.WassersteinSpace p X` for
every Feller Markov kernel `κ` and exponent `1 ≤ p`. -/
theorem isClosed_invariantMeasures {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsFellerKernel κ] :
    IsClosed (invariantMeasures (X := X) p κ) := by
  have hpre : invariantMeasures (X := X) p κ =
      TauCeti.WassersteinSpace.toProbabilityMeasure ⁻¹'
        {μ : ProbabilityMeasure X | ProbabilityTheory.bindProbMeasure κ μ = μ} := by
    ext π
    rw [mem_invariantMeasures_iff, ← ProbabilityTheory.isFixedPt_bindProbMeasure_iff]
    rfl
  rw [hpre]
  exact (isClosed_eq (ProbabilityTheory.continuous_bindProbMeasure κ) continuous_id).preimage
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

/-- On a compact metric space, the set of `κ`-invariant probability measures is compact in
`TauCeti.WassersteinSpace p X` for every Feller Markov kernel `κ` and finite `1 ≤ p < ∞`. -/
theorem isCompact_invariantMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    [ProbabilityTheory.IsFellerKernel κ] :
    IsCompact (invariantMeasures (X := X) p κ) :=
  isCompact_of_isClosed_wassersteinSpace p hp (isClosed_invariantMeasures p κ)

/-- On a compact metric space, the set of `κ`-invariant probability measures is sequentially
compact in `TauCeti.WassersteinSpace p X` for every Feller Markov kernel `κ` and finite
`1 ≤ p < ∞`. -/
theorem isSeqCompact_invariantMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    [ProbabilityTheory.IsFellerKernel κ] :
    IsSeqCompact (invariantMeasures (X := X) p κ) :=
  (isCompact_invariantMeasures p hp κ).isSeqCompact

/-- On a nonempty compact metric space, the set of `κ`-invariant probability measures in
`TauCeti.WassersteinSpace p X` is nonempty for every Feller Markov kernel `κ`. -/
theorem nonempty_invariantMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞)
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    [ProbabilityTheory.IsFellerKernel κ] :
    (invariantMeasures (X := X) p κ).Nonempty := by
  have : CompactSpace (ProbabilityMeasure X) :=
    MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure.mp ‹CompactSpace X›
  obtain ⟨π, hπ⟩ := ProbabilityTheory.exists_invariant_of_compactSpace_probabilityMeasure κ
  exact ⟨ofProbabilityMeasure p π, by
    simpa only [mem_invariantMeasures_iff, coe_ofProbabilityMeasure] using hπ⟩

/-- Every law in `TauCeti.WassersteinSpace p X` (with `1 ≤ p < ∞` on a nonempty compact metric
space) admits a closest `κ`-invariant probability measure for any Feller Markov kernel `κ`. -/
theorem exists_isMinOn_dist_invariantMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    [ProbabilityTheory.IsFellerKernel κ] (μ : TauCeti.WassersteinSpace p X) :
    ∃ π ∈ invariantMeasures (X := X) p κ,
      dist μ π = Metric.infDist μ (invariantMeasures (X := X) p κ) :=
  exists_isMinOn_dist_wassersteinSpace p hp (nonempty_invariantMeasures p κ)
    (isClosed_invariantMeasures p κ) μ

end InvariantMeasures

/-! ### 5. Concrete witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

private theorem dist_ofProbabilityMeasure_diracProba_eq {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : X) :
    dist (ofProbabilityMeasure p (diracProba x)) (ofProbabilityMeasure p (diracProba y)) =
      dist x y := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [TauCeti.WassersteinSpace.dist_def, coe_ofProbabilityMeasure, coe_ofProbabilityMeasure,
    ProbabilityMeasure.toMeasure_diracProba, ProbabilityMeasure.toMeasure_diracProba,
    TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- Compact `[Nontrivial]` witness on `[0, 1]`: the `W₂` distance between the Dirac measures at
`0` and `1` embedded via `ofProbabilityMeasure` equals `1`. -/
theorem dist_ofProbabilityMeasure_diracProba_unitIcc :
    dist (ofProbabilityMeasure (X := Set.Icc (0 : ℝ) 1) 2 (diracProba ⟨0, by norm_num⟩))
      (ofProbabilityMeasure (X := Set.Icc (0 : ℝ) 1) 2 (diracProba ⟨1, by norm_num⟩)) = 1 := by
  rw [dist_ofProbabilityMeasure_diracProba_eq]
  simp [Subtype.dist_eq]

/-- Compactness and nonemptiness witness on `[0, 1]`: the invariant measures of the stochastic
dyadic contraction kernel form a nonempty compact set in `TauCeti.WassersteinSpace 2 [0, 1]`. -/
theorem isCompact_invariantMeasures_dyadicContraction :
    IsCompact (invariantMeasures (X := Set.Icc (0 : ℝ) 1) 2
      ProbabilityTheory.dyadicContractionKernel) ∧
    (invariantMeasures (X := Set.Icc (0 : ℝ) 1) 2
      ProbabilityTheory.dyadicContractionKernel).Nonempty := by
  have : ProbabilityTheory.IsFellerKernel ProbabilityTheory.dyadicContractionKernel :=
    ProbabilityTheory.isFellerKernel_dyadicContractionKernel
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact ⟨isCompact_invariantMeasures 2 ENNReal.ofNat_ne_top _,
    nonempty_invariantMeasures 2 _⟩

/-- Nearest-point attainment witness on `[0, 1]`: `δ_0` admits a closest `W₂`-invariant measure
for the dyadic contraction kernel. -/
theorem exists_isMinOn_dist_invariantMeasures_dyadicContraction :
    ∃ π ∈ invariantMeasures (X := Set.Icc (0 : ℝ) 1) 2
        ProbabilityTheory.dyadicContractionKernel,
      dist (ofProbabilityMeasure 2 (diracProba ⟨0, by norm_num⟩)) π =
        Metric.infDist (ofProbabilityMeasure 2 (diracProba ⟨0, by norm_num⟩))
          (invariantMeasures (X := Set.Icc (0 : ℝ) 1) 2
            ProbabilityTheory.dyadicContractionKernel) := by
  have : ProbabilityTheory.IsFellerKernel ProbabilityTheory.dyadicContractionKernel :=
    ProbabilityTheory.isFellerKernel_dyadicContractionKernel
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact exists_isMinOn_dist_invariantMeasures 2 ENNReal.ofNat_ne_top _ _

private noncomputable def diracNatWassersteinReal (n : ℕ) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (diracProba (n : ℝ))
    (by simpa only [ProbabilityMeasure.toMeasure_diracProba] using
      TauCeti.hasFiniteMoment_dirac 2 (n : ℝ))

/-- Non-compact sharpness counterexample on `ℝ`: `TauCeti.WassersteinSpace 2 ℝ` is not compact,
since the sequence `δ_n` (`n : ℕ`) has pairwise `W₂`-distances at least `1`. -/
theorem not_isCompact_univ_wassersteinSpace_real :
    ¬ IsCompact (Set.univ : Set (TauCeti.WassersteinSpace 2 ℝ)) := by
  intro hcomp
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    hcomp.isSeqCompact (fun n ↦ Set.mem_univ (diracNatWassersteinReal n))
  have hcauchy : CauchySeq (diracNatWassersteinReal ∘ φ) := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 one_pos
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have hdist : (1 : ℝ) ≤ dist (diracNatWassersteinReal (φ N))
      (diracNatWassersteinReal (φ (N + 1))) := by
    rw [TauCeti.WassersteinSpace.dist_def]
    simp only [diracNatWassersteinReal, TauCeti.WassersteinSpace.coe_mk,
      ProbabilityMeasure.toMeasure_diracProba,
      TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm, abs_of_nonneg]
    · have : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (φ N : ℝ) ≤ (φ (N + 1) : ℝ) := by exact_mod_cast hlt.le
      linarith
  have hN1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hN1
  linarith

private noncomputable def twoPointUnitIccProba (n : ℕ) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(1 - ((n : ℝ≥0∞) + 2)⁻¹) • Measure.dirac ⟨0, by norm_num⟩ +
      ((n : ℝ≥0∞) + 2)⁻¹ • Measure.dirac ⟨1, by norm_num⟩, ⟨by
    have hle : ((n : ℝ≥0∞) + 2)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_two.trans le_add_self)
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, mul_one]
    exact tsub_add_cancel_of_le hle⟩⟩

private theorem twoPointUnitIccProba_apply_one (n : ℕ) :
    (twoPointUnitIccProba n : Measure (Set.Icc (0 : ℝ) 1)) {⟨1, by norm_num⟩} =
      ((n : ℝ≥0∞) + 2)⁻¹ := by
  have h01 : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ≠ ⟨1, by norm_num⟩ := by
    intro h
    have h' := congrArg Subtype.val h
    norm_num at h'
  rw [twoPointUnitIccProba, ProbabilityMeasure.coe_mk, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h01), mul_zero, mul_one, zero_add]

private theorem twoPointUnitIccProba_top_dist (m n : ℕ) (hmn : m < n) :
    (1 : ℝ≥0∞) ≤ TauCeti.wassersteinEDist ∞
      (twoPointUnitIccProba m : Measure (Set.Icc (0 : ℝ) 1))
      (twoPointUnitIccProba n : Measure (Set.Icc (0 : ℝ) 1)) := by
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hp1_edist : edist p1 p0 = 1 := by
    rw [edist_dist, Subtype.dist_eq]
    norm_num [p0, p1]
  have hsupp_n : (twoPointUnitIccProba n : Measure (Set.Icc (0 : ℝ) 1)) {p0, p1}ᶜ = 0 := by
    rw [twoPointUnitIccProba, ProbabilityMeasure.coe_mk, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hm0 : p0 ∈ ({p0, p1} : Set (Set.Icc (0 : ℝ) 1)) := Set.mem_insert p0 {p1}
    have hm1 : p1 ∈ ({p0, p1} : Set (Set.Icc (0 : ℝ) 1)) :=
      Set.mem_insert_of_mem p0 (Set.mem_singleton p1)
    have hms : MeasurableSet ({p0, p1} : Set (Set.Icc (0 : ℝ) 1))ᶜ :=
      ((measurableSet_singleton p0).union (measurableSet_singleton p1)).compl
    rw [Measure.dirac_apply' _ hms, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm0),
      Measure.dirac_apply' _ hms, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm1),
      mul_zero, mul_zero, zero_add]
  have hfst : π ({p1} ×ˢ Set.univ) = ((m : ℝ≥0∞) + 2)⁻¹ := by
    have hpre : (Prod.fst ⁻¹' ({p1} : Set (Set.Icc (0 : ℝ) 1)) :
        Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = {p1} ×ˢ Set.univ := by
      ext z
      simp
    rw [← hpre, ← Measure.fst_apply (measurableSet_singleton p1), hπ.fst_eq,
      twoPointUnitIccProba_apply_one m]
  have hsnd : π ({p1} ×ˢ {p1}) ≤ ((n : ℝ≥0∞) + 2)⁻¹ := by
    have hpre : (Prod.snd ⁻¹' ({p1} : Set (Set.Icc (0 : ℝ) 1)) :
        Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = Set.univ ×ˢ {p1} := by
      ext z
      simp
    calc π ({p1} ×ˢ {p1})
        ≤ π (Set.univ ×ˢ {p1}) := measure_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
      _ = (twoPointUnitIccProba n : Measure (Set.Icc (0 : ℝ) 1)) {p1} := by
          rw [← hpre, ← Measure.snd_apply (measurableSet_singleton p1), hπ.snd_eq]
      _ = ((n : ℝ≥0∞) + 2)⁻¹ := twoPointUnitIccProba_apply_one n
  have hnull_compl : π ({p1} ×ˢ ({p0, p1}ᶜ)) = 0 := by
    have hpre : (Prod.snd ⁻¹' ({p0, p1}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :
        Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = Set.univ ×ˢ {p0, p1}ᶜ := by
      ext z
      simp
    have hms : MeasurableSet ({p0, p1} : Set (Set.Icc (0 : ℝ) 1))ᶜ :=
      ((measurableSet_singleton p0).union (measurableSet_singleton p1)).compl
    refine measure_mono_null (Set.prod_mono (Set.subset_univ _) Subset.rfl) ?_
    rw [← hpre, ← Measure.snd_apply hms, hπ.snd_eq]
    exact hsupp_n
  have hsplit : π ({p1} ×ˢ Set.univ) ≤ π ({p1} ×ˢ {p0}) + π ({p1} ×ˢ {p1}) := by
    have hsub : ({p1} ×ˢ Set.univ : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ⊆
        ({p1} ×ˢ ({p0} ∪ {p1})) ∪ ({p1} ×ˢ ({p0, p1}ᶜ)) := by
      intro z hz
      by_cases hz2 : z.2 = p0 ∨ z.2 = p1
      · exact Or.inl ⟨hz.1, hz2⟩
      · exact Or.inr ⟨hz.1, by simpa [Set.mem_insert_iff] using hz2⟩
    calc π ({p1} ×ˢ Set.univ)
        ≤ π (({p1} ×ˢ ({p0} ∪ {p1})) ∪ ({p1} ×ˢ ({p0, p1}ᶜ))) := measure_mono hsub
      _ ≤ π ({p1} ×ˢ ({p0} ∪ {p1})) + π ({p1} ×ˢ ({p0, p1}ᶜ)) := measure_union_le _ _
      _ = π ({p1} ×ˢ ({p0} ∪ {p1})) := by rw [hnull_compl, add_zero]
      _ ≤ π ({p1} ×ˢ {p0}) + π ({p1} ×ˢ {p1}) := by
          rw [Set.prod_union]
          exact measure_union_le _ _
  have hpos : 0 < π ({p1} ×ˢ {p0}) := by
    have hlt : ((n : ℝ≥0∞) + 2)⁻¹ < ((m : ℝ≥0∞) + 2)⁻¹ := by
      refine ENNReal.inv_lt_inv.mpr ?_
      exact_mod_cast Nat.add_lt_add_right hmn 2
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_add, hfst] at hsplit
    exact hlt.not_ge (hsplit.trans hsnd)
  by_contra hlt_norm
  rw [not_le] at hlt_norm
  have hess_lt : eLpNormEssSup (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      edist z.1 z.2) π < 1 :=
    eLpNormEssSup_le_eLpNorm_top.trans_lt hlt_norm
  have hae : ∀ᵐ z ∂π, edist z.1 z.2 < 1 := by
    filter_upwards [ae_le_eLpNormEssSup
      (f := fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2) (μ := π)]
      with z hz
    simpa only [eNorm_eq_self] using hz.trans_lt hess_lt
  have hnull : π ({p1} ×ˢ {p0}) = 0 := by
    refine measure_mono_null (t := {z | ¬ edist z.1 z.2 < 1}) ?_ (ae_iff.mp hae)
    intro z hz
    rcases hz with ⟨hz1, hz2⟩
    rw [Set.mem_singleton_iff] at hz1 hz2
    simp only [Set.mem_ofPred_eq, hz1, hz2, hp1_edist, lt_self_iff_false, not_false_eq_true]
  exact hpos.ne' hnull

/-- Exponent-`∞` sharpness witness on `[0, 1]`: even on the compact interval `[0, 1]`,
`TauCeti.WassersteinSpace ∞ [0, 1]` is not compact, showing that the finiteness hypothesis
`p ≠ ∞` in `isCompact_univ_wassersteinSpace` is essential. -/
theorem not_isCompact_univ_wassersteinSpace_top_unitIcc :
    ¬ IsCompact (Set.univ : Set (TauCeti.WassersteinSpace ∞ (Set.Icc (0 : ℝ) 1))) := by
  intro hcomp
  let μs : ℕ → TauCeti.WassersteinSpace ∞ (Set.Icc (0 : ℝ) 1) :=
    fun n ↦ ofProbabilityMeasure ∞ (twoPointUnitIccProba n)
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hcomp.isSeqCompact (fun n ↦ Set.mem_univ (μs n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 one_pos
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have h1 : (1 : ℝ) ≤ dist (μs (φ N)) (μs (φ (N + 1))) := by
    rw [TauCeti.WassersteinSpace.dist_def]
    simp only [μs, coe_ofProbabilityMeasure]
    have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist
      (μs (φ N)) (μs (φ (N + 1)))
    have hle := twoPointUnitIccProba_top_dist (φ N) (φ (N + 1)) hlt
    have h1' := ENNReal.toReal_mono (by simpa [μs] using hfin) hle
    rwa [ENNReal.toReal_one] at h1'
  have hN1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hN1
  linarith

/-- Exponent-`∞` continuity sharpness witness on `[0, 1]`: `ofProbabilityMeasure ∞` is not
continuous into `TauCeti.WassersteinSpace ∞ [0, 1]`, showing that `p ≠ ∞` in
`continuous_ofProbabilityMeasure` and `homeomorphProbabilityMeasure` cannot be dropped. -/
theorem not_continuous_ofProbabilityMeasure_top_unitIcc :
    ¬ Continuous (ofProbabilityMeasure (X := Set.Icc (0 : ℝ) 1) ∞) := by
  intro hcont
  have : CompactSpace (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure.mp inferInstance
  have himg : IsCompact (ofProbabilityMeasure (X := Set.Icc (0 : ℝ) 1) ∞ '' Set.univ) :=
    isCompact_univ.image hcont
  have hsurj : (ofProbabilityMeasure (X := Set.Icc (0 : ℝ) 1) ∞) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun μ ↦ ⟨(μ : ProbabilityMeasure _),
      ofProbabilityMeasure_toProbabilityMeasure ∞ μ⟩
  rw [hsurj] at himg
  exact not_isCompact_univ_wassersteinSpace_top_unitIcc himg

end WitnessesAndSharpness

end OptimalTransport
