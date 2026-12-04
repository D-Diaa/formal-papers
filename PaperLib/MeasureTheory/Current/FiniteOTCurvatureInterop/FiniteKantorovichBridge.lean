module

public import PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Measure.Support

/-!
# Finite Kantorovich Optimal Transport, Convex Channels, and Curvature-Dimension Bridges

This module bridges the finite $1$-Wasserstein space `OptimalTransport.FiniteProbMeasure`
(`PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich`) with the synthetic metric-measure
and Lott--Sturm--Villani curvature-dimension framework `TauCeti.MetricMeasureSpace`
(`TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic` and
`TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic`).

## Main constructions and results

Inside `PaperLib.MeasureTheory.Current.FiniteOTCurvatureInterop`:

1. **Finite-support metric-measure embedding (`metricMeasureOfFinite`)**:
   embeds `μ : OptimalTransport.FiniteProbMeasure X` as `TauCeti.MetricMeasureSpace.ofFinite
   μ.toPMF.toMeasure` on any complete separable Borel metric space `X`, establishes
   probability-measure properties on both `reference` and `supportMeasure`, identifies
   `(metricMeasureOfFinite μ).support` with `(μ.support : Set X)`, proves compatibility with
   `finsetConvexComb`, and lifts any `Isometry` to a `TauCeti.MeasurePreservingIsometry`.
2. **Curvature-dimension obstructions and Bonnet--Myers TV bounds**:
   proves that no finitely supported probability measure with `2 ≤ μ.support.card` can satisfy
   `CurvatureDimensionInfinity K` for any `K : ℝ`
   (`not_curvatureDimensionInfinity_metricMeasureOfFinite_of_nontrivial_support`), and bridges
   `CurvatureDimension.dist_le` on an arbitrary `M : TauCeti.MetricMeasureSpace X` with
   `FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist` to derive the Bonnet--Myers
   total-variation and diameter upper bounds (`finiteKantorovich_dist_le_bonnetMyers_mul_tvDist`,
   `finiteKantorovich_dist_le_bonnetMyers`) for finitely supported laws supported in `M.support`.
3. **Convex-combination and monadic calculus**:
   establishes left and right convexity of finite $1$-Wasserstein distance under
   `finsetConvexComb`, functorial compatibility with `map`, `bind`, and `prodWithLp`, Lipschitz
   contraction under monadic bind, and Dirac-mixture decomposition `finsetConvexComb_eq_sum_dirac`.
4. **Permutation-channel equivariance, idempotence, and $\ell^1$-equivalence bridges**:
   proves coordinate-permutation equivariance, pointwise and measure-level idempotence, uniform
   convex-combination decomposition, and i.i.d. `piFinLp` invariance for `permChannel`, lifts
   `zipPiLpEquiv` and `appendPiLpEquiv` to `TauCeti.MeasurePreservingIsometry` and
   $W_1$-tensorization identities, and proves block-permutation absorption
   `bind_permChannel_appendPiLpEquiv_blockPerm`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory OptimalTransport
open scoped BigOperators ENNReal NNReal

namespace PaperLib.MeasureTheory.Current.FiniteOTCurvatureInterop

/-! ### 1. Finite-Support Metric-Measure Embedding -/

section MetricMeasureEmbedding

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma ennreal_tsum_finset_sum {α ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑' x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∑' x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

private lemma support_toPMF_eq {X : Type*} (μ : FiniteProbMeasure X) :
    μ.toPMF.support = (μ.support : Set X) := by
  ext x
  simp only [PMF.mem_support_iff, FiniteProbMeasure.toPMF_apply, Finset.mem_coe,
    FiniteProbMeasure.mem_support_iff, ne_eq, ENNReal.ofReal_eq_zero]
  constructor
  · intro h hx
    exact h (by simp [hx])
  · intro h hle
    exact h (le_antisymm hle (μ.nonneg x))

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Embed a finitely supported probability measure `μ : OptimalTransport.FiniteProbMeasure X`
as a `TauCeti.MetricMeasureSpace X` with reference measure `μ.toPMF.toMeasure`. -/
def metricMeasureOfFinite (μ : FiniteProbMeasure X) : TauCeti.MetricMeasureSpace X :=
  TauCeti.MetricMeasureSpace.ofFinite μ.toPMF.toMeasure

/-- Definitional unfolding of `metricMeasureOfFinite`. -/
theorem metricMeasureOfFinite_def (μ : FiniteProbMeasure X) :
    metricMeasureOfFinite μ = TauCeti.MetricMeasureSpace.ofFinite μ.toPMF.toMeasure := by
  rfl

/-- The reference measure of `metricMeasureOfFinite μ` is `μ.toPMF.toMeasure`. -/
@[simp, grind =]
theorem reference_metricMeasureOfFinite (μ : FiniteProbMeasure X) :
    (metricMeasureOfFinite μ).reference = μ.toPMF.toMeasure := by
  rw [metricMeasureOfFinite_def, TauCeti.MetricMeasureSpace.reference_ofFinite]

/-- The reference measure of `metricMeasureOfFinite μ` is a probability measure. -/
scoped instance instIsProbabilityMeasure_metricMeasureOfFinite (μ : FiniteProbMeasure X) :
    IsProbabilityMeasure (metricMeasureOfFinite μ).reference :=
  (reference_metricMeasureOfFinite μ).symm ▸ PMF.toMeasure.isProbabilityMeasure μ.toPMF

/-- The topological support of `metricMeasureOfFinite μ` equals `(μ.support : Set X)`. -/
@[simp, grind =]
theorem support_metricMeasureOfFinite (μ : FiniteProbMeasure X) :
    (metricMeasureOfFinite μ).support = (μ.support : Set X) := by
  rw [TauCeti.MetricMeasureSpace.support_def, reference_metricMeasureOfFinite]
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed μ.support.finite_toSet.isClosed ?_
    refine (PMF.toMeasure_apply_eq_zero_iff μ.toPMF
      μ.support.finite_toSet.isClosed.measurableSet.compl).2 ?_
    rw [support_toPMF_eq]
    exact disjoint_compl_right
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hxU : x ∈ U := mem_of_mem_nhds hU
    have hpos : (0 : ℝ≥0∞) < μ.toPMF x := by
      rw [FiniteProbMeasure.toPMF_apply, ENNReal.ofReal_pos]
      exact μ.pos_of_mem_support hx
    have hle : μ.toPMF x ≤ μ.toPMF.toMeasure U := by
      rw [PMF.toMeasure_apply_eq_tsum]
      refine le_trans ?_ (le_tsum _ x)
      simp [Set.indicator_of_mem hxU]
    exact lt_of_lt_of_le hpos hle

/-- The restricted measure `(metricMeasureOfFinite μ).supportMeasure` is a probability measure. -/
theorem metricMeasureOfFinite_supportMeasure_prob (μ : FiniteProbMeasure X) :
    IsProbabilityMeasure (metricMeasureOfFinite μ).supportMeasure := by
  have : IsProbabilityMeasure (metricMeasureOfFinite μ).reference :=
    instIsProbabilityMeasure_metricMeasureOfFinite μ
  refine ⟨?_⟩
  have hmap := (metricMeasureOfFinite μ).map_supportMeasure
  have hmeas := congrArg (fun m : Measure X ↦ m Set.univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at hmeas
  simpa using hmeas

/-- The reference measure of `(metricMeasureOfFinite μ).supportSpace` is a probability measure. -/
theorem supportSpace_reference_prob (μ : FiniteProbMeasure X) :
    IsProbabilityMeasure (metricMeasureOfFinite μ).supportSpace.reference := by
  rw [TauCeti.MetricMeasureSpace.reference_supportSpace]
  exact metricMeasureOfFinite_supportMeasure_prob μ

/-- Compatibility of `metricMeasureOfFinite` with finite-sum convex combinations: the induced
reference measure decomposes as
`∑ i ∈ s, ENNReal.ofReal (r i) • (metricMeasureOfFinite (μ i)).reference`. -/
theorem metricMeasureOfFinite_finsetConvexComb {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    (metricMeasureOfFinite (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1)).reference =
      ∑ i ∈ s, ENNReal.ofReal (r i) • (metricMeasureOfFinite (μ i)).reference := by
  classical
  ext S hS
  rw [reference_metricMeasureOfFinite, PMF.toMeasure_apply _ hS, measure_finset_sum_apply]
  have hpt : ∀ x : X,
      S.indicator (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).toPMF x =
        ∑ i ∈ s, ENNReal.ofReal (r i) * S.indicator (μ i).toPMF x := by
    intro x
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, FiniteProbMeasure.toPMF_apply,
        FiniteProbMeasure.finsetConvexComb_apply]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ mul_nonneg (hr0 i hi) ((μ i).nonneg x))]
      exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_mul (hr0 i hi)
    · simp [hxS]
  simp_rw [hpt]
  rw [ennreal_tsum_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.tsum_mul_left, smul_apply, smul_eq_mul, reference_metricMeasureOfFinite,
    PMF.toMeasure_apply _ hS]

/-- An isometry `f : X → Y` lifts to a `TauCeti.MeasurePreservingIsometry` from
`metricMeasureOfFinite μ` to `metricMeasureOfFinite (μ.map f)`. -/
def metricMeasureOfFiniteIsometry
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y]
    (μ : FiniteProbMeasure X) {f : X → Y} (hf : Isometry f) :
    TauCeti.MeasurePreservingIsometry (metricMeasureOfFinite μ)
      (metricMeasureOfFinite (μ.map f)) where
  toFun := f
  isometry := hf
  measurePreserving := by
    refine ⟨hf.continuous.measurable, ?_⟩
    rw [reference_metricMeasureOfFinite, reference_metricMeasureOfFinite,
      PMF.toMeasure_map f μ.toPMF hf.continuous.measurable]
    congr 1
    rw [FiniteProbMeasure.toPMF_def, FiniteProbMeasure.toPMF_def]
    simpa only [FiniteProbMeasure.map_toFun] using (μ.isProbMeasure_toFun.toPMF_mapDomain f).symm

/-- Definitional unfolding of `metricMeasureOfFiniteIsometry`. -/
theorem metricMeasureOfFiniteIsometry_def
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y]
    (μ : FiniteProbMeasure X) {f : X → Y} (hf : Isometry f) :
    (metricMeasureOfFiniteIsometry μ hf : X → Y) = f := by
  rfl

/-- Pointwise evaluation of `metricMeasureOfFiniteIsometry`. -/
@[simp, grind =]
theorem metricMeasureOfFiniteIsometry_apply
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y]
    (μ : FiniteProbMeasure X) {f : X → Y} (hf : Isometry f) (x : X) :
    metricMeasureOfFiniteIsometry μ hf x = f x := by
  rfl

end MetricMeasureEmbedding

/-! ### 2. Finite-Support Curvature-Dimension Obstructions & Bonnet--Myers TV Bridge -/

section CurvatureDimensionBridge

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- **Impossibility of `CD(K, ∞)` on finite nontrivial support**: if `2 ≤ μ.support.card`, then
`metricMeasureOfFinite μ` fails `CurvatureDimensionInfinity K` for every `K : ℝ`. -/
theorem not_curvatureDimensionInfinity_metricMeasureOfFinite_of_nontrivial_support
    {μ : FiniteProbMeasure X} (hcard : 2 ≤ μ.support.card) (K : ℝ) :
    ¬ (metricMeasureOfFinite μ).CurvatureDimensionInfinity K := by
  classical
  intro hCD
  have huniv : (μ.support : Set X) = Set.univ := by
    rw [← support_metricMeasureOfFinite μ]
    exact hCD.support_eq_univ
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by norm_num) hcard)
  let P : Finset (X × X) := (μ.support ×ˢ μ.support).filter fun p : X × X ↦ p.1 ≠ p.2
  have hPne : P.Nonempty := ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩
  obtain ⟨⟨x₀, x₁⟩, hmem, hmin⟩ :=
    P.exists_min_image (fun p : X × X ↦ dist p.1 p.2) hPne
  have hx₀₁ : x₀ ≠ x₁ := (Finset.mem_filter.1 hmem).2
  have hx₀ : x₀ ∈ μ.support := (Finset.mem_product.1 (Finset.mem_filter.1 hmem).1).1
  have hx₁ : x₁ ∈ μ.support := (Finset.mem_product.1 (Finset.mem_filter.1 hmem).1).2
  have hd : 0 < dist x₀ x₁ := dist_pos.2 hx₀₁
  obtain ⟨z, hzle⟩ := hCD.exists_dist_sq_add_dist_sq_le x₀ x₁ (ε := dist x₀ x₁ ^ 2 / 4)
    (by positivity)
  have hzsupp : z ∈ μ.support := by
    rw [← Finset.mem_coe, huniv]
    exact Set.mem_univ z
  by_cases hz0 : z = x₀
  · subst hz0
    simp only [dist_self] at hzle
    nlinarith
  · by_cases hz1 : z = x₁
    · subst hz1
      simp only [dist_self] at hzle
      nlinarith
    · have h0z : dist x₀ x₁ ≤ dist x₀ z :=
        hmin (x₀, z) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx₀, hzsupp⟩, Ne.symm hz0⟩)
      have hz1' : dist x₀ x₁ ≤ dist z x₁ :=
        hmin (z, x₁) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hzsupp, hx₁⟩, hz1⟩)
      nlinarith

/-- **Bonnet--Myers total-variation bound**: in any metric-measure space `M` satisfying
`M.CurvatureDimension K N` with `0 < K` and `1 ≤ N`, any finitely supported probability measures
`ν₁, ν₂` whose supports lie in `M.support` satisfy
`dist ν₁ ν₂ ≤ (Real.pi * √((N - 1) / K)) * ν₁.tvDist ν₂`. -/
theorem finiteKantorovich_dist_le_bonnetMyers_mul_tvDist
    {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) (hK : 0 < K) (hN : 1 ≤ N)
    {ν₁ ν₂ : FiniteProbMeasure X}
    (hν₁ : (ν₁.support : Set X) ⊆ M.support) (hν₂ : (ν₂.support : Set X) ⊆ M.support) :
    dist ν₁ ν₂ ≤ (Real.pi * √((N - 1) / K)) * ν₁.tvDist ν₂ := by
  refine FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist ν₁ ν₂
    (Real.pi * √((N - 1) / K)) fun x hx y hy ↦
    hCD.dist_le hK hN (hν₁ hx) (hν₂ hy)

/-- **Bonnet--Myers diameter bound for finite laws**: in any metric-measure space `M` satisfying
`M.CurvatureDimension K N` with `0 < K` and `1 ≤ N`, any finitely supported probability measures
`ν₁, ν₂` whose supports lie in `M.support` satisfy `dist ν₁ ν₂ ≤ Real.pi * √((N - 1) / K)`. -/
theorem finiteKantorovich_dist_le_bonnetMyers
    {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) (hK : 0 < K) (hN : 1 ≤ N)
    {ν₁ ν₂ : FiniteProbMeasure X}
    (hν₁ : (ν₁.support : Set X) ⊆ M.support) (hν₂ : (ν₂.support : Set X) ⊆ M.support) :
    dist ν₁ ν₂ ≤ Real.pi * √((N - 1) / K) := by
  have htv := finiteKantorovich_dist_le_bonnetMyers_mul_tvDist hCD hK hN hν₁ hν₂
  have hpi : 0 ≤ Real.pi * √((N - 1) / K) := by positivity
  exact htv.trans (mul_le_of_le_one_right hpi (ν₁.tvDist_le_one ν₂))

end CurvatureDimensionBridge

/-! ### 3. Joint Convexity & Monadic Compatibility Under `finsetConvexComb` -/

section FinsetConvexCombCalculus

variable {X Y : Type*}

/-- Constant finite-sum convex combination recovers the constant probability measure. -/
@[simp]
theorem finsetConvexComb_const {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    FiniteProbMeasure.finsetConvexComb s r (fun _ ↦ μ) hr0 hr1 = μ := by
  ext x
  rw [FiniteProbMeasure.finsetConvexComb_apply, ← Finset.sum_mul, hr1, one_mul]

/-- Left convexity of the finite $1$-Wasserstein distance under `finsetConvexComb`. -/
theorem finiteKantorovich_convexComb_left_convex [MetricSpace X]
    {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ : ι → FiniteProbMeasure X)
    (ν : FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    dist (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1) ν ≤
      ∑ i ∈ s, r i * dist (μ i) ν := by
  calc dist (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1) ν
      = dist (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1)
          (FiniteProbMeasure.finsetConvexComb s r (fun _ ↦ ν) hr0 hr1) := by
        rw [finsetConvexComb_const]
    _ ≤ ∑ i ∈ s, r i * dist (μ i) ν :=
        FiniteProbMeasure.dist_finsetConvexComb_le s r μ (fun _ ↦ ν) hr0 hr1

/-- Right convexity of the finite $1$-Wasserstein distance under `finsetConvexComb`. -/
theorem finiteKantorovich_convexComb_right_convex [MetricSpace X]
    {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ : FiniteProbMeasure X)
    (ν : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    dist μ (FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1) ≤
      ∑ i ∈ s, r i * dist μ (ν i) := by
  calc dist μ (FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1)
      = dist (FiniteProbMeasure.finsetConvexComb s r (fun _ ↦ μ) hr0 hr1)
          (FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1) := by
        rw [finsetConvexComb_const]
    _ ≤ ∑ i ∈ s, r i * dist μ (ν i) :=
        FiniteProbMeasure.dist_finsetConvexComb_le s r (fun _ ↦ μ) ν hr0 hr1

/-- Pushforward `map f` commutes with finite-sum convex combinations `finsetConvexComb`. -/
theorem finsetConvexComb_map {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1)
    (f : X → Y) :
    (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).map f =
      FiniteProbMeasure.finsetConvexComb s r (fun i ↦ (μ i).map f) hr0 hr1 := by
  apply FiniteProbMeasure.ext
  rw [FiniteProbMeasure.map_toFun, FiniteProbMeasure.finsetConvexComb_def,
    FiniteProbMeasure.finsetConvexComb_def]
  simp only [FiniteProbMeasure.map_toFun]
  change (Finsupp.mapDomain.addMonoidHom f : (X →₀ ℝ) →+ Y →₀ ℝ)
      (∑ i ∈ s, r i • (μ i).toFun) =
    ∑ i ∈ s, r i • Finsupp.mapDomain f (μ i).toFun
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.mapDomain_smul _ _

/-- Monadic bind in the measure argument commutes with `finsetConvexComb`. -/
theorem finsetConvexComb_bind {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : ι → FiniteProbMeasure X) (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1)
    (c : X → FiniteProbMeasure Y) :
    (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).bind c =
      FiniteProbMeasure.finsetConvexComb s r (fun i ↦ (μ i).bind c) hr0 hr1 := by
  apply FiniteProbMeasure.ext
  rw [FiniteProbMeasure.bind_def, FiniteProbMeasure.finsetConvexComb_def,
    FiniteProbMeasure.finsetConvexComb_def]
  simp only [FiniteProbMeasure.bind_def]
  change Finsupp.linearCombination ℝ (fun x ↦ (c x).toFun)
      (∑ i ∈ s, r i • (μ i).toFun) =
    ∑ i ∈ s, r i • Finsupp.linearCombination ℝ (fun x ↦ (c x).toFun) (μ i).toFun
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.map_smul _ _ _

/-- Monadic bind in the kernel argument commutes with `finsetConvexComb`. -/
theorem bind_finsetConvexComb {ι : Type*} (μ : FiniteProbMeasure X)
    (s : Finset ι) (r : ι → ℝ) (c : ι → X → FiniteProbMeasure Y)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    μ.bind (fun x ↦ FiniteProbMeasure.finsetConvexComb s r (fun i ↦ c i x) hr0 hr1) =
      FiniteProbMeasure.finsetConvexComb s r (fun i ↦ μ.bind (c i)) hr0 hr1 := by
  ext y
  rw [FiniteProbMeasure.bind_apply, FiniteProbMeasure.finsetConvexComb_apply]
  simp_rw [FiniteProbMeasure.finsetConvexComb_apply, FiniteProbMeasure.bind_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Product `prodWithLp` is affine in its left argument under `finsetConvexComb`. -/
theorem finsetConvexComb_prodWithLp_left {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (μ : ι → FiniteProbMeasure X) (ν : FiniteProbMeasure Y)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).prodWithLp ν =
      FiniteProbMeasure.finsetConvexComb s r (fun i ↦ (μ i).prodWithLp ν) hr0 hr1 := by
  ext p
  simp only [FiniteProbMeasure.prodWithLp_apply, FiniteProbMeasure.finsetConvexComb_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Product `prodWithLp` is affine in its right argument under `finsetConvexComb`. -/
theorem finsetConvexComb_prodWithLp_right {ι : Type*} (μ : FiniteProbMeasure X)
    (s : Finset ι) (r : ι → ℝ) (ν : ι → FiniteProbMeasure Y)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1) :
    μ.prodWithLp (FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1) =
      FiniteProbMeasure.finsetConvexComb s r (fun i ↦ μ.prodWithLp (ν i)) hr0 hr1 := by
  ext p
  simp only [FiniteProbMeasure.prodWithLp_apply, FiniteProbMeasure.finsetConvexComb_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Contraction bound for binding an `M`-Lipschitz Markov kernel `c` onto two finite-sum convex
combinations. -/
theorem dist_finsetConvexComb_bind_le [MetricSpace X] [MetricSpace Y]
    {ι : Type*} (s : Finset ι) (r : ι → ℝ) (μ ν : ι → FiniteProbMeasure X)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∑ i ∈ s, r i = 1)
    {M : ℝ≥0} {c : X → FiniteProbMeasure Y} (hc : LipschitzWith M c) :
    dist ((FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).bind c)
        ((FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1).bind c) ≤
      (M : ℝ) * ∑ i ∈ s, r i * dist (μ i) (ν i) := by
  calc dist ((FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1).bind c)
        ((FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1).bind c)
      ≤ (M : ℝ) * dist (FiniteProbMeasure.finsetConvexComb s r μ hr0 hr1)
          (FiniteProbMeasure.finsetConvexComb s r ν hr0 hr1) :=
        (FiniteProbMeasure.lipschitzWith_bind hc).dist_le_mul _ _
    _ ≤ (M : ℝ) * ∑ i ∈ s, r i * dist (μ i) (ν i) :=
        mul_le_mul_of_nonneg_left
          (FiniteProbMeasure.dist_finsetConvexComb_le s r μ ν hr0 hr1) M.coe_nonneg

/-- Any `μ : FiniteProbMeasure X` decomposes as the finite-sum convex combination of Dirac
measures over its support `μ.support` with weights `μ.toFun`. -/
theorem finsetConvexComb_eq_sum_dirac (μ : FiniteProbMeasure X) :
    μ = FiniteProbMeasure.finsetConvexComb μ.support μ.toFun
      FiniteProbMeasure.dirac (fun x _ ↦ μ.nonneg x) μ.sum_support_eq_one := by
  classical
  ext x
  rw [FiniteProbMeasure.finsetConvexComb_apply]
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single_of_mem x hx]
    · rw [FiniteProbMeasure.dirac_apply_same, mul_one]
    · intro y _ hyx
      rw [FiniteProbMeasure.dirac_apply_of_ne hyx, mul_zero]
  · rw [Finset.sum_eq_zero, (μ.notMem_support_iff x).1 hx]
    intro y hy
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    rw [FiniteProbMeasure.dirac_apply_of_ne hyx, mul_zero]

end FinsetConvexCombCalculus

/-! ### 4. Permutation-Channel Contraction and $\ell^1$-Equivalence Bridges -/

section PermChannelAndEquivs

variable {X Y : Type*}

private def permAct (X : Type*) (K : ℕ) (σ : Equiv.Perm (Fin K)) :
    PiLp 1 (fun _ : Fin K ↦ X) ≃ PiLp 1 (fun _ : Fin K ↦ X) where
  toFun x := WithLp.toLp 1 (fun i ↦ x (σ i))
  invFun y := WithLp.toLp 1 (fun i ↦ y (σ⁻¹ i))
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp

/-- Sum of uniform inverse permutation weights over `Equiv.Perm (Fin K)` equals `1`. -/
theorem inv_card_perm_sum (K : ℕ) :
    ∑ _σ : Equiv.Perm (Fin K), (Fintype.card (Equiv.Perm (Fin K)) : ℝ)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private lemma uniformOfFinset_univ_map_equiv {α : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) :
    (FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset α)
      Finset.univ_nonempty).map e =
      FiniteProbMeasure.uniformOfFinset (Finset.univ : Finset α) Finset.univ_nonempty := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [FiniteProbMeasure.map_apply_of_injective _ e.injective,
    FiniteProbMeasure.uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ _),
    FiniteProbMeasure.uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ _)]

/-- Equivariance of `permChannel X K` under coordinate permutations `σ : Equiv.Perm (Fin K)`. -/
theorem permChannel_permMap_eq (X : Type*) (K : ℕ) (σ : Equiv.Perm (Fin K))
    (x : PiLp 1 (fun _ : Fin K ↦ X)) :
    FiniteProbMeasure.permChannel X K (WithLp.toLp 1 (fun i ↦ x (σ i))) =
      FiniteProbMeasure.permChannel X K x := by
  rw [FiniteProbMeasure.permChannel_def, FiniteProbMeasure.permChannel_def]
  have hcomp :
      (fun τ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ (WithLp.toLp 1 (fun j ↦ x (σ j))) (τ i))) =
        (fun ρ : Equiv.Perm (Fin K) ↦ WithLp.toLp 1 (fun i ↦ x (ρ i))) ∘
          (Equiv.mulLeft σ) := by
    funext τ
    ext i
    rfl
  rw [hcomp, ← FiniteProbMeasure.map_comp, uniformOfFinset_univ_map_equiv (Equiv.mulLeft σ)]

/-- Pointwise idempotence of `permChannel X K` under monadic bind. -/
theorem finiteKantorovich_permChannel_idempotent (X : Type*) (K : ℕ)
    (x : PiLp 1 (fun _ : Fin K ↦ X)) :
    (FiniteProbMeasure.permChannel X K x).bind (FiniteProbMeasure.permChannel X K) =
      FiniteProbMeasure.permChannel X K x := by
  rw [FiniteProbMeasure.permChannel_def, FiniteProbMeasure.bind_map]
  have hconst :
      (FiniteProbMeasure.permChannel X K ∘
        fun σ : Equiv.Perm (Fin K) ↦ WithLp.toLp 1 (fun i ↦ x (σ i))) =
        fun _ ↦ FiniteProbMeasure.permChannel X K x := by
    funext σ
    exact permChannel_permMap_eq X K σ x
  rw [hconst]
  ext y
  rw [FiniteProbMeasure.bind_apply, ← Finset.sum_mul,
    FiniteProbMeasure.sum_support_eq_one, one_mul, ← FiniteProbMeasure.permChannel_def]

/-- Measure-level idempotence of `permChannel X K` under monadic bind. -/
theorem finiteKantorovich_permChannel_bind_idempotent (X : Type*) (K : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X))) :
    (μ.bind (FiniteProbMeasure.permChannel X K)).bind (FiniteProbMeasure.permChannel X K) =
      μ.bind (FiniteProbMeasure.permChannel X K) := by
  rw [FiniteProbMeasure.bind_assoc]
  congr 1
  funext x
  exact finiteKantorovich_permChannel_idempotent X K x

/-- Decomposition of `μ.bind (permChannel X K)` as the uniform finite-sum convex combination of
coordinate-permuted pushforwards `μ.map (fun x ↦ WithLp.toLp 1 (fun i ↦ x (σ i)))`. -/
theorem bind_permChannel_eq_finsetConvexComb_map (X : Type*) (K : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X))) :
    μ.bind (FiniteProbMeasure.permChannel X K) =
      FiniteProbMeasure.finsetConvexComb Finset.univ
        (fun _ : Equiv.Perm (Fin K) ↦ (Fintype.card (Equiv.Perm (Fin K)) : ℝ)⁻¹)
        (fun σ ↦ μ.map (fun x ↦ WithLp.toLp 1 (fun i ↦ x (σ i))))
        (fun _ _ ↦ by positivity) (inv_card_perm_sum K) := by
  classical
  ext y
  rw [FiniteProbMeasure.bind_apply, FiniteProbMeasure.finsetConvexComb_apply]
  simp_rw [FiniteProbMeasure.permChannel_apply, FiniteProbMeasure.map_apply]
  calc ∑ x ∈ μ.support, μ.toFun x *
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin K) ↦
          WithLp.toLp 1 (fun i ↦ x (σ i)) = y).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin K)) : ℝ))
      = (Fintype.card (Equiv.Perm (Fin K)) : ℝ)⁻¹ *
          ∑ x ∈ μ.support, ∑ σ : Equiv.Perm (Fin K),
            if WithLp.toLp 1 (fun i ↦ x (σ i)) = y then μ.toFun x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs <;> ring
    _ = (Fintype.card (Equiv.Perm (Fin K)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin K), ∑ x ∈ μ.support with
            WithLp.toLp 1 (fun i ↦ x (σ i)) = y, μ.toFun x := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ σ : Equiv.Perm (Fin K), (Fintype.card (Equiv.Perm (Fin K)) : ℝ)⁻¹ *
          ∑ x ∈ μ.support with WithLp.toLp 1 (fun i ↦ x (σ i)) = y, μ.toFun x := by
        rw [Finset.mul_sum]

/-- Every i.i.d. product measure `piFinLp K μ` is a fixed point of `permChannel X K`. -/
theorem finiteKantorovich_permChannel_piFinLp_fixed (X : Type*) (K : ℕ)
    (μ : FiniteProbMeasure X) :
    (FiniteProbMeasure.piFinLp K μ).bind (FiniteProbMeasure.permChannel X K) =
      FiniteProbMeasure.piFinLp K μ := by
  rw [bind_permChannel_eq_finsetConvexComb_map]
  have hinv : ∀ σ : Equiv.Perm (Fin K),
      (FiniteProbMeasure.piFinLp K μ).map (fun x ↦ WithLp.toLp 1 (fun i ↦ x (σ i))) =
        FiniteProbMeasure.piFinLp K μ := by
    intro σ
    ext y
    obtain ⟨x, rfl⟩ := (permAct X K σ).surjective y
    change ((FiniteProbMeasure.piFinLp K μ).map (permAct X K σ)).toFun (permAct X K σ x) = _
    rw [FiniteProbMeasure.map_apply_of_injective _ (permAct X K σ).injective,
      FiniteProbMeasure.piFinLp_apply, FiniteProbMeasure.piFinLp_apply]
    exact (Equiv.prod_comp σ (fun i ↦ μ.toFun (x i))).symm
  simp_rw [hinv]
  exact finsetConvexComb_const _ _ _ _ _

/-- Tensorization distance identity under `zipPiLpEquiv`. -/
theorem dist_map_zipPiLpEquiv_prodWithLp [MetricSpace X] [MetricSpace Y] (K : ℕ)
    (μ₁ ν₁ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (μ₂ ν₂ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ Y))) :
    dist ((μ₁.prodWithLp μ₂).map (OptimalTransport.zipPiLpEquiv X Y K))
        ((ν₁.prodWithLp ν₂).map (OptimalTransport.zipPiLpEquiv X Y K)) =
      dist μ₁ ν₁ + dist μ₂ ν₂ := by
  rw [(FiniteProbMeasure.isometry_map (OptimalTransport.zipPiLpEquiv X Y K).isometry).dist_eq,
    FiniteProbMeasure.dist_prodWithLp]

/-- Pushforward along `zipPiLpEquiv` identifies the product of i.i.d. laws `(piFinLp K μ).prodWithLp
(piFinLp K ν)` with `piFinLp K (μ.prodWithLp ν)`. -/
theorem map_zipPiLpEquiv_piFinLp_prodWithLp [MetricSpace X] [MetricSpace Y] (K : ℕ)
    (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    ((FiniteProbMeasure.piFinLp K μ).prodWithLp (FiniteProbMeasure.piFinLp K ν)).map
        (OptimalTransport.zipPiLpEquiv X Y K) =
      FiniteProbMeasure.piFinLp K (μ.prodWithLp ν) := by
  ext z
  obtain ⟨p, rfl⟩ := (OptimalTransport.zipPiLpEquiv X Y K).surjective z
  rw [FiniteProbMeasure.map_apply_of_injective _ (OptimalTransport.zipPiLpEquiv X Y K).injective,
    FiniteProbMeasure.prodWithLp_apply, FiniteProbMeasure.piFinLp_apply,
    FiniteProbMeasure.piFinLp_apply, FiniteProbMeasure.piFinLp_apply]
  simp only [OptimalTransport.zipPiLpEquiv_apply, FiniteProbMeasure.prodWithLp_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  exact Finset.prod_mul_distrib.symm

/-- Lifting `zipPiLpEquiv X Y K` to a `TauCeti.MeasurePreservingIsometry` between finite-support
metric-measure spaces. -/
def zipPiLpMeasurePreservingIsometry
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y]
    (K : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (ν : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ Y))) :
    TauCeti.MeasurePreservingIsometry
      (metricMeasureOfFinite (μ.prodWithLp ν))
      (metricMeasureOfFinite ((μ.prodWithLp ν).map (OptimalTransport.zipPiLpEquiv X Y K))) :=
  metricMeasureOfFiniteIsometry (μ.prodWithLp ν)
    (OptimalTransport.zipPiLpEquiv X Y K).isometry

/-- Pointwise evaluation of `zipPiLpMeasurePreservingIsometry`. -/
@[simp, grind =]
theorem zipPiLpMeasurePreservingIsometry_apply
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y]
    (K : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (ν : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ Y)))
    (p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y))) :
    zipPiLpMeasurePreservingIsometry K μ ν p = OptimalTransport.zipPiLpEquiv X Y K p := by
  rw [zipPiLpMeasurePreservingIsometry, metricMeasureOfFiniteIsometry_apply]

/-- Tensorization distance identity under `appendPiLpEquiv`. -/
theorem dist_map_appendPiLpEquiv_prodWithLp [MetricSpace X] (K L : ℕ)
    (μ₁ ν₁ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (μ₂ ν₂ : FiniteProbMeasure (PiLp 1 (fun _ : Fin L ↦ X))) :
    dist ((μ₁.prodWithLp μ₂).map (OptimalTransport.appendPiLpEquiv X K L))
        ((ν₁.prodWithLp ν₂).map (OptimalTransport.appendPiLpEquiv X K L)) =
      dist μ₁ ν₁ + dist μ₂ ν₂ := by
  rw [(FiniteProbMeasure.isometry_map (OptimalTransport.appendPiLpEquiv X K L).isometry).dist_eq,
    FiniteProbMeasure.dist_prodWithLp]

/-- Pushforward along `appendPiLpEquiv` identifies `(piFinLp K μ).prodWithLp (piFinLp L μ)` with
`piFinLp (K + L) μ`. -/
theorem map_appendPiLpEquiv_piFinLp_prodWithLp [MetricSpace X] (K L : ℕ)
    (μ : FiniteProbMeasure X) :
    ((FiniteProbMeasure.piFinLp K μ).prodWithLp (FiniteProbMeasure.piFinLp L μ)).map
        (OptimalTransport.appendPiLpEquiv X K L) =
      FiniteProbMeasure.piFinLp (K + L) μ := by
  ext z
  obtain ⟨p, rfl⟩ := (OptimalTransport.appendPiLpEquiv X K L).surjective z
  rw [FiniteProbMeasure.map_apply_of_injective _
      (OptimalTransport.appendPiLpEquiv X K L).injective,
    FiniteProbMeasure.prodWithLp_apply, FiniteProbMeasure.piFinLp_apply,
    FiniteProbMeasure.piFinLp_apply, FiniteProbMeasure.piFinLp_apply]
  simpa using (Fin.prod_univ_add (fun k ↦ μ.toFun (Fin.append p.fst p.snd k))).symm

/-- Lifting `appendPiLpEquiv X K L` to a `TauCeti.MeasurePreservingIsometry` between finite-support
metric-measure spaces. -/
def appendPiLpMeasurePreservingIsometry
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (K L : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (ν : FiniteProbMeasure (PiLp 1 (fun _ : Fin L ↦ X))) :
    TauCeti.MeasurePreservingIsometry
      (metricMeasureOfFinite (μ.prodWithLp ν))
      (metricMeasureOfFinite ((μ.prodWithLp ν).map (OptimalTransport.appendPiLpEquiv X K L))) :=
  metricMeasureOfFiniteIsometry (μ.prodWithLp ν)
    (OptimalTransport.appendPiLpEquiv X K L).isometry

/-- Pointwise evaluation of `appendPiLpMeasurePreservingIsometry`. -/
@[simp, grind =]
theorem appendPiLpMeasurePreservingIsometry_apply
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (K L : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (ν : FiniteProbMeasure (PiLp 1 (fun _ : Fin L ↦ X)))
    (p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin L ↦ X))) :
    appendPiLpMeasurePreservingIsometry K L μ ν p =
      OptimalTransport.appendPiLpEquiv X K L p := by
  rw [appendPiLpMeasurePreservingIsometry, metricMeasureOfFiniteIsometry_apply]

private def blockPerm {K L : ℕ} (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin L)) :
    Equiv.Perm (Fin (K + L)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv

private lemma prodWithLp_map_map {A B A' B' : Type*}
    (μ : FiniteProbMeasure A) (ν : FiniteProbMeasure B) (f : A → A') (g : B → B') :
    (μ.map f).prodWithLp (ν.map g) =
      (μ.prodWithLp ν).map (fun p : WithLp 1 (A × B) ↦ WithLp.toLp 1 (f p.fst, g p.snd)) := by
  rw [FiniteProbMeasure.prodWithLp_def, FiniteProbMeasure.prodWithLp_def,
    ← FiniteProbMeasure.map_prod_map, FiniteProbMeasure.map_comp, FiniteProbMeasure.map_comp]
  rfl

/-- **Block-permutation absorption**: independent block permutations `permChannel X K` and
`permChannel X L` on the two blocks of `appendPiLpEquiv X K L` are absorbed by the full
`(K + L)`-coordinate permutation channel `permChannel X (K + L)`. -/
theorem bind_permChannel_appendPiLpEquiv_blockPerm [MetricSpace X] (K L : ℕ)
    (μ : FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)))
    (ν : FiniteProbMeasure (PiLp 1 (fun _ : Fin L ↦ X))) :
    (((μ.bind (FiniteProbMeasure.permChannel X K)).prodWithLp
        (ν.bind (FiniteProbMeasure.permChannel X L))).map
        (OptimalTransport.appendPiLpEquiv X K L)).bind
        (FiniteProbMeasure.permChannel X (K + L)) =
      ((μ.prodWithLp ν).map (OptimalTransport.appendPiLpEquiv X K L)).bind
        (FiniteProbMeasure.permChannel X (K + L)) := by
  rw [bind_permChannel_eq_finsetConvexComb_map X K μ,
    bind_permChannel_eq_finsetConvexComb_map X L ν,
    finsetConvexComb_prodWithLp_left, finsetConvexComb_map, finsetConvexComb_bind]
  have hinner : ∀ σ : Equiv.Perm (Fin K),
      ((((μ.map (fun x ↦ WithLp.toLp 1 (fun i ↦ x (σ i)))).prodWithLp
        (FiniteProbMeasure.finsetConvexComb Finset.univ
          (fun _ : Equiv.Perm (Fin L) ↦ (Fintype.card (Equiv.Perm (Fin L)) : ℝ)⁻¹)
          (fun τ ↦ ν.map (fun y ↦ WithLp.toLp 1 (fun j ↦ y (τ j))))
          (fun _ _ ↦ by positivity) (inv_card_perm_sum L))).map
        (OptimalTransport.appendPiLpEquiv X K L)).bind
        (FiniteProbMeasure.permChannel X (K + L))) =
      ((μ.prodWithLp ν).map (OptimalTransport.appendPiLpEquiv X K L)).bind
        (FiniteProbMeasure.permChannel X (K + L)) := by
    intro σ
    rw [finsetConvexComb_prodWithLp_right, finsetConvexComb_map, finsetConvexComb_bind]
    have hpair : ∀ τ : Equiv.Perm (Fin L),
        (((μ.map (fun x ↦ WithLp.toLp 1 (fun i ↦ x (σ i)))).prodWithLp
          (ν.map (fun y ↦ WithLp.toLp 1 (fun j ↦ y (τ j))))).map
          (OptimalTransport.appendPiLpEquiv X K L)).bind
          (FiniteProbMeasure.permChannel X (K + L)) =
        ((μ.prodWithLp ν).map (OptimalTransport.appendPiLpEquiv X K L)).bind
          (FiniteProbMeasure.permChannel X (K + L)) := by
      intro τ
      have hcomm :
          (OptimalTransport.appendPiLpEquiv X K L ∘
            fun p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin L ↦ X)) ↦
              WithLp.toLp 1 (WithLp.toLp 1 (fun i ↦ p.fst (σ i)),
                WithLp.toLp 1 (fun j ↦ p.snd (τ j)))) =
            (fun q : PiLp 1 (fun _ : Fin (K + L) ↦ X) ↦
              WithLp.toLp 1 (fun k ↦ q (blockPerm σ τ k))) ∘
              OptimalTransport.appendPiLpEquiv X K L := by
        funext p
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simp [blockPerm, finSumFinEquiv]
        · simp [blockPerm, finSumFinEquiv]
      rw [prodWithLp_map_map, FiniteProbMeasure.map_comp, hcomm,
        ← FiniteProbMeasure.map_comp, FiniteProbMeasure.bind_map]
      congr 1
      funext q
      exact permChannel_permMap_eq X (K + L) (blockPerm σ τ) q
    simp_rw [hpair]
    exact finsetConvexComb_const Finset.univ _ _ _ (inv_card_perm_sum L)
  simp_rw [hinner]
  exact finsetConvexComb_const Finset.univ _ _ _ (inv_card_perm_sum K)

end PermChannelAndEquivs

/-! ### 5. Non-Vacuity and Sharpness Examples on `ℝ` -/

section RealExamples

/- Concrete two-point midpoint witness on `ℝ`: `μ = (1/2) δ_0 + (1/2) δ_2` has probability
`supportMeasure`, support `{0, 2}`, fails `CD(K, ∞)` for every `K : ℝ`, and has
`dist μ (dirac 0) = 1`. -/
example :
    let μ : FiniteProbMeasure ℝ :=
      (FiniteProbMeasure.dirac (0 : ℝ)).convexComb (FiniteProbMeasure.dirac 2)
        (t := 1 / 2) (by norm_num) (by norm_num)
    IsProbabilityMeasure (metricMeasureOfFinite μ).supportMeasure ∧
      (metricMeasureOfFinite μ).support = {(0 : ℝ), 2} ∧
      (∀ K : ℝ, ¬ (metricMeasureOfFinite μ).CurvatureDimensionInfinity K) ∧
      dist μ (FiniteProbMeasure.dirac (0 : ℝ)) = 1 := by
  intro μ
  have hsupp : μ.support = ({0, 2} : Finset ℝ) := by
    ext x
    rw [FiniteProbMeasure.mem_support_iff, FiniteProbMeasure.convexComb_apply,
      FiniteProbMeasure.dirac_apply, FiniteProbMeasure.dirac_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx0 : x = 0
    · subst hx0; norm_num
    · by_cases hx2 : x = 2
      · subst hx2; norm_num
      · simp [hx0, hx2, Ne.symm hx0, Ne.symm hx2]
  have hcard : 2 ≤ μ.support.card := by
    rw [hsupp, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 2)]
  refine ⟨metricMeasureOfFinite_supportMeasure_prob μ, ?_, ?_, ?_⟩
  · rw [support_metricMeasureOfFinite, hsupp]
    simp
  · intro K
    exact not_curvatureDimensionInfinity_metricMeasureOfFinite_of_nontrivial_support hcard K
  · rw [FiniteProbMeasure.dist_convexComb_dirac_real (by norm_num) (by norm_num) 0 2]
    norm_num

/- Strict contraction witness for `permChannel ℝ 2` on `![0, 2]` versus `![2, 0]`:
`dist x y = 4` while `dist (permChannel ℝ 2 x) (permChannel ℝ 2 y) = 0 < dist x y`. -/
example :
    let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 2]
    let y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![2, 0]
    dist x y = 4 ∧
      dist (FiniteProbMeasure.permChannel ℝ 2 x) (FiniteProbMeasure.permChannel ℝ 2 y) = 0 ∧
      dist (FiniteProbMeasure.permChannel ℝ 2 x) (FiniteProbMeasure.permChannel ℝ 2 y) <
        dist x y := by
  intro x y
  have hdist_xy : dist x y = 4 := by
    rw [PiLp.dist_eq_sum (by simp)]
    simp [x, y, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  have hy_perm : y = WithLp.toLp 1 (fun i ↦ x (Equiv.swap (0 : Fin 2) 1 i)) := by
    ext i
    fin_cases i <;> rfl
  have hch : FiniteProbMeasure.permChannel ℝ 2 x = FiniteProbMeasure.permChannel ℝ 2 y := by
    rw [hy_perm, permChannel_permMap_eq]
  have hdist_ch :
      dist (FiniteProbMeasure.permChannel ℝ 2 x) (FiniteProbMeasure.permChannel ℝ 2 y) = 0 := by
    rw [hch, dist_self]
  refine ⟨hdist_xy, hdist_ch, by linarith⟩

/- Non-vacuous witness for `zipPiLpEquiv`, `appendPiLpEquiv`, and block-permutation absorption on
`ℝ` and `Fin 2`. -/
example :
    let μ : FiniteProbMeasure ℝ :=
      (FiniteProbMeasure.dirac (0 : ℝ)).convexComb (FiniteProbMeasure.dirac 2)
        (t := 1 / 2) (by norm_num) (by norm_num)
    let ν : FiniteProbMeasure ℝ := FiniteProbMeasure.dirac 0
    dist (((μ.piFinLp 2).prodWithLp (ν.piFinLp 2)).map (OptimalTransport.zipPiLpEquiv ℝ ℝ 2))
        (((ν.piFinLp 2).prodWithLp (μ.piFinLp 2)).map (OptimalTransport.zipPiLpEquiv ℝ ℝ 2)) =
      4 ∧
      ((μ.piFinLp 1).prodWithLp (μ.piFinLp 1)).map (OptimalTransport.appendPiLpEquiv ℝ 1 1) =
        μ.piFinLp 2 ∧
      ((((FiniteProbMeasure.dirac (WithLp.toLp 1 ![(0 : ℝ)])).bind
          (FiniteProbMeasure.permChannel ℝ 1)).prodWithLp
          ((FiniteProbMeasure.dirac (WithLp.toLp 1 ![(2 : ℝ)])).bind
            (FiniteProbMeasure.permChannel ℝ 1))).map
          (OptimalTransport.appendPiLpEquiv ℝ 1 1)).bind
          (FiniteProbMeasure.permChannel ℝ 2) =
        (((FiniteProbMeasure.dirac (WithLp.toLp 1 ![(0 : ℝ)])).prodWithLp
          (FiniteProbMeasure.dirac (WithLp.toLp 1 ![(2 : ℝ)]))).map
          (OptimalTransport.appendPiLpEquiv ℝ 1 1)).bind
          (FiniteProbMeasure.permChannel ℝ 2) := by
  intro μ ν
  have hzip :
      dist (((μ.piFinLp 2).prodWithLp (ν.piFinLp 2)).map (OptimalTransport.zipPiLpEquiv ℝ ℝ 2))
          (((ν.piFinLp 2).prodWithLp (μ.piFinLp 2)).map (OptimalTransport.zipPiLpEquiv ℝ ℝ 2)) =
        4 := by
    rw [dist_map_zipPiLpEquiv_prodWithLp, FiniteProbMeasure.dist_piFinLp,
      FiniteProbMeasure.dist_piFinLp, dist_comm ν μ,
      FiniteProbMeasure.dist_convexComb_dirac_real (by norm_num) (by norm_num) 0 2]
    norm_num
  refine ⟨hzip, map_appendPiLpEquiv_piFinLp_prodWithLp 1 1 μ, ?_⟩
  exact bind_permChannel_appendPiLpEquiv_blockPerm 1 1
    (FiniteProbMeasure.dirac (WithLp.toLp 1 ![(0 : ℝ)]))
    (FiniteProbMeasure.dirac (WithLp.toLp 1 ![(2 : ℝ)]))

end RealExamples

end PaperLib.MeasureTheory.Current.FiniteOTCurvatureInterop

end
end
