module

public import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
public import PaperLib.Probability.MarkovChain.Kemeny.TwoForest

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Forest Formulas for Hitting Times and Kemeny's Constant

For a finite connected simple graph `G = (V, E)` equipped with strictly positive edge weights
`ω : Sym2 V → ℝ`, this module formalizes the weighted conductance random walk `P_G`, its
stationary distribution `π_G`, mean hitting times `H_G(u, v)`, the average hitting time `α(G, ω)`,
and Kemeny's constant `κ(G, ω)`, and proves the spanning `2`-forest formulas expressing `H_G(u, v)`,
`α(G, ω)`, and `κ_u(G, ω)` in terms of `SpanningTwoForest G`, `S(F)`, and `V_G(F)`.

As consequences, `κ_u(G, ω)` is independent of the starting vertex `u`, both `α(G, ω)` and
`κ(G, ω)` specialize cleanly on trees via `PaperLib.SimpleGraph.IsTree.edgeEquivSpanningTwoForest`,
and concrete evaluations are verified on `K_2` and `P_3`.

## Main declarations

- `PaperLib.SimpleGraph.vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree`,
  `PaperLib.SimpleGraph.totalConductance_weightedResistorNetwork_eq_totalEdgeWeightVolume`,
  `PaperLib.SimpleGraph.isIrreducible_conductanceKernel_weightedResistorNetwork`,
  `PaperLib.SimpleGraph.meanHittingTime_weightedResistorNetwork_ne_top`,
  `PaperLib.SimpleGraph.measurableSpace_eq_top_of_finite`: conductance bridges from
  `weightedResistorNetwork`, irreducibility and almost-sure finite hitting times, and
  measurable-space uniqueness.
- `PaperLib.SimpleGraph.weightStationaryDist`,
  `PaperLib.SimpleGraph.sum_weightStationaryDist_eq_one`,
  `PaperLib.SimpleGraph.weightStationaryDist_reversible`,
  `PaperLib.SimpleGraph.weightStationaryDist_invariant`,
  `PaperLib.SimpleGraph.meanHittingTimeReal`,
  `PaperLib.SimpleGraph.meanHittingTimeReal_eq_one_add_sum`,
  `PaperLib.SimpleGraph.averageHittingTime`, `PaperLib.SimpleGraph.kemenySum`,
  `PaperLib.SimpleGraph.weightedKemenyConstant`: stationary distribution, real-valued mean hitting
  times, average hitting time, Kemeny sums, and Kemeny's constant.
- `PaperLib.SimpleGraph.meanHittingTimeReal_eq_forest_sum`: spanning `2`-forest formula for
  pointwise mean hitting times `H_G(u, v)`.
- `PaperLib.SimpleGraph.averageHittingTime_eq_forest_sum`,
  `PaperLib.SimpleGraph.averageHittingTime_eq_mul_forest_sum`,
  `PaperLib.SimpleGraph.kemenySum_eq_forest_sum`,
  `PaperLib.SimpleGraph.kemenySum_eq_of_connected`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_eq_kemenySum`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_eq_forest_sum`:
  spanning `2`-forest formulas for `α(G, ω)`, `κ_u(G, ω)`, starting-vertex independence, and
  `κ(G, ω)`.
- `PaperLib.SimpleGraph.averageHittingTime_isTree_eq`,
  `PaperLib.SimpleGraph.averageHittingTime_isTree_eq_sum_edgeSide`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_isTree_eq`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_isTree_eq_sum_edgeSide`: tree specializations of
  `α(T, ω)` and `κ(T, ω)`.
- `PaperLib.SimpleGraph.averageHittingTime_top_fin_two`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_top_fin_two`,
  `PaperLib.SimpleGraph.averageHittingTime_pathGraph_three`,
  `PaperLib.SimpleGraph.weightedKemenyConstant_pathGraph_three`: concrete evaluations on `K_2` and
  `P_3`.

## References

- J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant of a Markov
  chain*, Bernoulli **24** (2018), 1942–1972, DOI `10.3150/16-bej916`.
- M. Levene and G. D. Loizou, *Kemeny's Constant and the Random Surfer*, Amer. Math. Monthly
  **109** (2002), 741–745, DOI `10.1080/00029890.2002.11919905`.
- D. A. Bini, J. J. Hunter, G. Latouche, B. Meini, and P. Taylor, *Why is Kemeny's constant a
  constant?*, J. Appl. Probab. **55** (2018), 1025–1036, DOI `10.1017/jpr.2018.68`.
- D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2009,
  DOI `10.1090/mbk/058`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix ENNReal NNReal

namespace PaperLib.SimpleGraph

/-! ### 1. Conductance Bridges, Irreducibility, and Hitting Finiteness -/

section Bridges

variable {V : Type*}

/-- Vertex conductance of `(weightedResistorNetwork G ω).toConductance` coincides with
`edgeWeightDegree G ω` whenever `0 ≤ ω e` on `G.edgeSet`. -/
theorem vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree [Fintype V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (u : V) :
    vertexConductance (weightedResistorNetwork G ω).toConductance u = edgeWeightDegree G ω u := by
  classical
  rw [vertexConductance_def, edgeWeightDegree_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ElectricalNetwork.ResistorNetwork.coe_toConductance]
  by_cases hadj : G.Adj u v
  · rw [weightedResistorNetwork_conductance_of_adj hadj, ite_eq_left hadj,
      max_eq_right (hω _ (G.mem_edgeSet.mpr hadj))]
  · rw [weightedResistorNetwork_conductance_of_not_adj ω hadj, ite_eq_right hadj]

/-- Total conductance of `(weightedResistorNetwork G ω).toConductance` coincides with
`totalEdgeWeightVolume G ω` whenever `0 ≤ ω e` on `G.edgeSet`. -/
theorem totalConductance_weightedResistorNetwork_eq_totalEdgeWeightVolume [Fintype V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    totalConductance (weightedResistorNetwork G ω).toConductance = totalEdgeWeightVolume G ω := by
  rw [totalConductance_def, totalEdgeWeightVolume_def, edgeWeightVolume_def]
  exact Finset.sum_congr rfl fun u _ ↦
    vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree hω u

private lemma reaches_weightedResistorNetwork_of_adj [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) {x y : V} (hxy : G.Adj x y) :
    (conductanceKernel (weightedResistorNetwork G ω).toConductance).Reaches x y := by
  apply Kernel.reaches_of_pos
  have hωpos : 0 < ω s(x, y) := hω _ (G.mem_edgeSet.mpr hxy)
  have hcxy : ((weightedResistorNetwork G ω).toConductance x y : ℝ) = ω s(x, y) := by
    rw [ElectricalNetwork.ResistorNetwork.coe_toConductance,
      weightedResistorNetwork_conductance_of_adj hxy, max_eq_right hωpos.le]
  have hdeg : 0 < vertexConductance (weightedResistorNetwork G ω).toConductance x := by
    have hle := le_vertexConductance (weightedResistorNetwork G ω).toConductance x y
    rw [hcxy] at hle
    linarith
  rw [conductanceKernel_apply_singleton_of_pos hdeg, hcxy, ENNReal.ofReal_pos]
  exact div_pos hωpos hdeg

/-- The conductance walk on `(weightedResistorNetwork G ω).toConductance` is
`Measure.count`-irreducible whenever `G` is connected and `0 < ω e` on `G.edgeSet`. -/
theorem isIrreducible_conductanceKernel_weightedResistorNetwork [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    Kernel.IsIrreducible Measure.count
      (conductanceKernel (weightedResistorNetwork G ω).toConductance) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => exact Kernel.Reaches.refl _
  | cons hadj _ ih => exact (reaches_weightedResistorNetwork_of_adj hω hadj).trans ih

/-- On a connected finite simple graph with strictly positive edge weights on `G.edgeSet`, all
pairwise mean hitting times of the conductance walk on `(weightedResistorNetwork G ω).toConductance`
are finite (`≠ ⊤`). -/
theorem meanHittingTime_weightedResistorNetwork_ne_top [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u v : V) :
    (conductanceKernel (weightedResistorNetwork G ω).toConductance).meanHittingTime u v ≠ ⊤ := by
  have hirr := isIrreducible_conductanceKernel_weightedResistorNetwork hG hω
  exact (conductanceKernel
    (weightedResistorNetwork G ω).toConductance).meanHittingTime_ne_top_of_isIrreducible u v

/-- Any measurable space structure on a finite type with measurable singletons coincides with the
discrete `σ`-algebra `⊤`. -/
theorem measurableSpace_eq_top_of_finite [Finite V] [m : MeasurableSpace V]
    [MeasurableSingletonClass V] : m = ⊤ :=
  le_antisymm le_top fun s _ ↦ (Set.to_countable s).measurableSet

end Bridges

/-! ### 2. Stationary Distribution, Hitting Times, AHT, and Kemeny's Constant -/

section KemenyDefinitions

variable {V : Type*}

/-- Stationary probability distribution `π_G` of the conductance walk on `(G, ω)`: given by
`edgeWeightDegree G ω v / totalEdgeWeightVolume G ω` when `|V| ≥ 2` and `1` when `|V| ≤ 1`. -/
noncomputable def weightStationaryDist [Fintype V] (G : SimpleGraph V) (ω : Sym2 V → ℝ)
    (v : V) : ℝ :=
  if Fintype.card V ≤ 1 then 1 else edgeWeightDegree G ω v / totalEdgeWeightVolume G ω

/-- Definitional expansion of `SimpleGraph.weightStationaryDist`. -/
theorem weightStationaryDist_def [Fintype V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (v : V) :
    weightStationaryDist G ω v =
      if Fintype.card V ≤ 1 then 1
      else edgeWeightDegree G ω v / totalEdgeWeightVolume G ω := by rfl

/-- On a nontrivial vertex type (`|V| ≥ 2`), `weightStationaryDist G ω v` equals
`edgeWeightDegree G ω v / totalEdgeWeightVolume G ω`. -/
@[simp, grind =] theorem weightStationaryDist_of_nontrivial [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (v : V) :
    weightStationaryDist G ω v = edgeWeightDegree G ω v / totalEdgeWeightVolume G ω := by
  rw [weightStationaryDist_def, ite_eq_right_iff]
  intro hle
  exact absurd hle (not_le.mpr Fintype.one_lt_card)

/-- On a subsingleton vertex type (`|V| ≤ 1`), `weightStationaryDist G ω v` equals `1`. -/
@[simp, grind =] theorem weightStationaryDist_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (v : V) :
    weightStationaryDist G ω v = 1 := by
  rw [weightStationaryDist_def, ite_eq_left_iff]
  intro hgt
  exact absurd (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) hgt

/-- Nonnegativity of `weightStationaryDist G ω v` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem weightStationaryDist_nonneg [Fintype V] {G : SimpleGraph V} {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (v : V) : 0 ≤ weightStationaryDist G ω v := by
  rw [weightStationaryDist_def]
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (edgeWeightDegree_nonneg hω v) (totalEdgeWeightVolume_nonneg hω)

/-- On a connected finite simple graph with strictly positive edge weights on `G.edgeSet`, the
stationary distribution `weightStationaryDist G ω` sums to `1`. -/
theorem sum_weightStationaryDist_eq_one [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    ∑ v : V, weightStationaryDist G ω v = 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have : Nonempty V := hG.nonempty
    have hcard : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr
      ⟨Classical.arbitrary V, fun x ↦ Subsingleton.elim x _⟩
    simp [hcard]
  · simp_rw [weightStationaryDist_of_nontrivial, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← edgeWeightVolume_def, ← totalEdgeWeightVolume_def,
      mul_inv_cancel₀ (totalEdgeWeightVolume_pos hG hω).ne']

/-- Detailed balance (reversibility) of `weightStationaryDist G ω` with respect to
`conductanceKernel (weightedResistorNetwork G ω).toConductance` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem weightStationaryDist_reversible [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (u v : V) :
    weightStationaryDist G ω u *
        (conductanceKernel (weightedResistorNetwork G ω).toConductance u).real {v} =
      weightStationaryDist G ω v *
        (conductanceKernel (weightedResistorNetwork G ω).toConductance v).real {u} := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · rw [Subsingleton.elim u v]
  · simp_rw [weightStationaryDist_of_nontrivial]
    rw [← vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree hω u,
      ← vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree hω v,
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      detailed_balance_conductanceKernel
        (weightedResistorNetwork G ω).isConductanceNetwork_toConductance u v]

/-- Stationarity (invariance) of `weightStationaryDist G ω` under
`conductanceKernel (weightedResistorNetwork G ω).toConductance` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem weightStationaryDist_invariant [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (v : V) :
    ∑ u : V, weightStationaryDist G ω u *
        (conductanceKernel (weightedResistorNetwork G ω).toConductance u).real {v} =
      weightStationaryDist G ω v := by
  simp_rw [weightStationaryDist_reversible hω _ v, ← Finset.mul_sum]
  have hprob : ∑ u : V,
      (conductanceKernel (weightedResistorNetwork G ω).toConductance v).real {u} = 1 := by
    rw [(by simp : (1 : ℝ) =
        ∫ _ : V, (1 : ℝ) ∂(conductanceKernel (weightedResistorNetwork G ω).toConductance v)),
      integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [hprob, mul_one]

/-- Real-valued mean hitting time `H_G(u, v)` from `u` to `v` under the weighted conductance walk
`conductanceKernel (weightedResistorNetwork G ω).toConductance`. -/
noncomputable def meanHittingTimeReal [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u v : V) : ℝ :=
  ((conductanceKernel (weightedResistorNetwork G ω).toConductance).meanHittingTime u v).toReal

/-- Definitional expansion of `PaperLib.SimpleGraph.meanHittingTimeReal`. -/
theorem meanHittingTimeReal_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u v : V) :
    meanHittingTimeReal G ω u v =
      ((conductanceKernel
        (weightedResistorNetwork G ω).toConductance).meanHittingTime u v).toReal := by
  rfl

/-- The real-valued mean hitting time from any vertex to itself is `0`. -/
@[simp, grind =] theorem meanHittingTimeReal_self [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u : V) :
    meanHittingTimeReal G ω u u = 0 := by
  rw [meanHittingTimeReal_def, Kernel.meanHittingTime_self, ENNReal.toReal_zero]

/-- Nonnegativity of `meanHittingTimeReal G ω u v`. -/
theorem meanHittingTimeReal_nonneg [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u v : V) :
    0 ≤ meanHittingTimeReal G ω u v :=
  ENNReal.toReal_nonneg

/-- For a connected finite graph with positive edge weights and distinct vertices `u ≠ v`,
`1 ≤ meanHittingTimeReal G ω u v`. -/
theorem one_le_meanHittingTimeReal_of_ne [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) {u v : V} (huv : u ≠ v) :
    1 ≤ meanHittingTimeReal G ω u v := by
  rw [meanHittingTimeReal_def]
  have h1 :=
    (conductanceKernel (weightedResistorNetwork G ω).toConductance).one_le_meanHittingTime_of_ne huv
  have hne := meanHittingTime_weightedResistorNetwork_ne_top hG hω u v
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hne h1

/-- First-step Poisson equation for `meanHittingTimeReal G ω` on a connected finite simple graph
with strictly positive edge weights on `G.edgeSet`: for `u ≠ v`,
`H_G(u, v) = 1 + ∑ z, P_G(u, {z}) * H_G(z, v)`. -/
theorem meanHittingTimeReal_eq_one_add_sum [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) {u v : V} (huv : u ≠ v) :
    meanHittingTimeReal G ω u v =
      1 + ∑ z : V, (conductanceKernel (weightedResistorNetwork G ω).toConductance u).real {z} *
        meanHittingTimeReal G ω z v := by
  let κ := conductanceKernel (weightedResistorNetwork G ω).toConductance
  have hstep := κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton v)
    (Set.mem_singleton_iff.not.mpr huv)
  rw [← κ.meanHittingTime_def u v] at hstep
  simp_rw [← κ.meanHittingTime_def _ v] at hstep
  rw [lintegral_fintype] at hstep
  have hfin : ∀ z : V, κ.meanHittingTime z v ≠ ⊤ := fun z ↦
    meanHittingTime_weightedResistorNetwork_ne_top hG hω z v
  have hfin_sum : (∑ z : V, κ.meanHittingTime z v * κ u {z}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun z _ ↦ ENNReal.mul_ne_top (hfin z) (measure_ne_top _ _)
  rw [meanHittingTimeReal_def, hstep, ENNReal.toReal_add ENNReal.one_ne_top hfin_sum,
    ENNReal.toReal_one,
    ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (hfin z) (measure_ne_top _ _)]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [ENNReal.toReal_mul, mul_comm, Measure.real, meanHittingTimeReal_def]

/-- Average hitting time `α(G, ω) = |V|⁻² ∑ u, ∑ v, H_G(u, v)` of `(G, ω)`. -/
noncomputable def averageHittingTime [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v) / (Fintype.card V : ℝ) ^ 2

/-- Definitional expansion of `PaperLib.SimpleGraph.averageHittingTime`. -/
theorem averageHittingTime_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    averageHittingTime G ω =
      (∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v) / (Fintype.card V : ℝ) ^ 2 := by rfl

/-- On a subsingleton vertex type (`|V| ≤ 1`), `averageHittingTime G ω = 0`. -/
@[simp, grind =] theorem averageHittingTime_subsingleton [Fintype V] [Subsingleton V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    averageHittingTime G ω = 0 := by
  rw [averageHittingTime_def]
  have hzero : ∀ u v : V, meanHittingTimeReal G ω u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, meanHittingTimeReal_self]
  simp [hzero]

/-- Nonnegativity of `averageHittingTime G ω`. -/
theorem averageHittingTime_nonneg [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    0 ≤ averageHittingTime G ω := by
  rw [averageHittingTime_def]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ meanHittingTimeReal_nonneg G ω _ _)
    (sq_nonneg _)

/-- Kemeny sum `κ_u(G, ω) = ∑ v, H_G(u, v) * π_G(v)` started at vertex `u`. -/
noncomputable def kemenySum [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u : V) : ℝ :=
  ∑ v : V, meanHittingTimeReal G ω u v * weightStationaryDist G ω v

/-- Definitional expansion of `PaperLib.SimpleGraph.kemenySum`. -/
theorem kemenySum_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u : V) :
    kemenySum G ω u = ∑ v : V, meanHittingTimeReal G ω u v * weightStationaryDist G ω v := by
  rfl

/-- On a subsingleton vertex type (`|V| ≤ 1`), `kemenySum G ω u = 0`. -/
@[simp, grind =] theorem kemenySum_subsingleton [Fintype V] [Subsingleton V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u : V) :
    kemenySum G ω u = 0 := by
  rw [kemenySum_def]
  exact Finset.sum_eq_zero fun v _ ↦ by
    rw [Subsingleton.elim u v, meanHittingTimeReal_self, zero_mul]

/-- Nonnegativity of `kemenySum G ω u` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem kemenySum_nonneg [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (u : V) :
    0 ≤ kemenySum G ω u := by
  rw [kemenySum_def]
  exact Finset.sum_nonneg fun v _ ↦
    mul_nonneg (meanHittingTimeReal_nonneg G ω u v) (weightStationaryDist_nonneg hω v)

/-- Kemeny's constant `κ(G, ω)`, defined as `kemenySum G ω u` at a canonical starting vertex `u`
(independent of `u` when `G` is connected with positive edge weights), and `0` when `V` is empty.
-/
noncomputable def weightedKemenyConstant [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) : ℝ := by
  classical exact if h : Nonempty V then kemenySum G ω (Classical.choice h) else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.weightedKemenyConstant`. -/
theorem weightedKemenyConstant_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    weightedKemenyConstant G ω =
      @dite ℝ (Nonempty V) (Classical.propDecidable _)
        (fun h ↦ kemenySum G ω (Classical.choice h)) (fun _ ↦ 0) := by rfl

/-- On a nonempty vertex type, `weightedKemenyConstant G ω` equals
`kemenySum G ω (Classical.choice h)`. -/
theorem weightedKemenyConstant_of_nonempty [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) (h : Nonempty V) :
    weightedKemenyConstant G ω = kemenySum G ω (Classical.choice h) := by
  rw [weightedKemenyConstant_def]
  split_ifs
  rfl

/-- On a subsingleton vertex type (`|V| ≤ 1`), `weightedKemenyConstant G ω = 0`. -/
@[simp, grind =] theorem weightedKemenyConstant_subsingleton [Fintype V] [Subsingleton V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    weightedKemenyConstant G ω = 0 := by
  rw [weightedKemenyConstant_def]
  split_ifs with h
  · exact kemenySum_subsingleton G ω _
  · rfl

/-- Nonnegativity of `weightedKemenyConstant G ω` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem weightedKemenyConstant_nonneg [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    0 ≤ weightedKemenyConstant G ω := by
  rw [weightedKemenyConstant_def]
  split_ifs with h
  · exact kemenySum_nonneg hω _
  · exact le_rfl

/-- Independence of `meanHittingTimeReal G ω u v` from the choice of `[MeasurableSingletonClass V]`
measurable space structure on a finite vertex type. -/
theorem meanHittingTimeReal_congr_measurableSpace [Fintype V] (m₁ m₂ : MeasurableSpace V)
    [@MeasurableSingletonClass V m₁] [@MeasurableSingletonClass V m₂]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u v : V) :
    @meanHittingTimeReal V _ m₁ _ G ω u v = @meanHittingTimeReal V _ m₂ _ G ω u v := by
  have hm₁ : m₁ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₁ _
  have hm₂ : m₂ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₂ _
  subst hm₁ hm₂
  rfl

/-- Independence of `averageHittingTime G ω` from the choice of `[MeasurableSingletonClass V]`
measurable space structure on a finite vertex type. -/
theorem averageHittingTime_congr_measurableSpace [Fintype V] (m₁ m₂ : MeasurableSpace V)
    [@MeasurableSingletonClass V m₁] [@MeasurableSingletonClass V m₂]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    @averageHittingTime V _ m₁ _ G ω = @averageHittingTime V _ m₂ _ G ω := by
  have hm₁ : m₁ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₁ _
  have hm₂ : m₂ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₂ _
  subst hm₁ hm₂
  rfl

/-- Independence of `kemenySum G ω u` from the choice of `[MeasurableSingletonClass V]` measurable
space structure on a finite vertex type. -/
theorem kemenySum_congr_measurableSpace [Fintype V] (m₁ m₂ : MeasurableSpace V)
    [@MeasurableSingletonClass V m₁] [@MeasurableSingletonClass V m₂]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) (u : V) :
    @kemenySum V _ m₁ _ G ω u = @kemenySum V _ m₂ _ G ω u := by
  have hm₁ : m₁ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₁ _
  have hm₂ : m₂ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₂ _
  subst hm₁ hm₂
  rfl

/-- Independence of `weightedKemenyConstant G ω` from the choice of `[MeasurableSingletonClass V]`
measurable space structure on a finite vertex type. -/
theorem weightedKemenyConstant_congr_measurableSpace [Fintype V] (m₁ m₂ : MeasurableSpace V)
    [@MeasurableSingletonClass V m₁] [@MeasurableSingletonClass V m₂]
    (G : SimpleGraph V) (ω : Sym2 V → ℝ) :
    @weightedKemenyConstant V _ m₁ _ G ω = @weightedKemenyConstant V _ m₂ _ G ω := by
  have hm₁ : m₁ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₁ _
  have hm₂ : m₂ = ⊤ := @measurableSpace_eq_top_of_finite V _ m₂ _
  subst hm₁ hm₂
  rfl

end KemenyDefinitions

/-! ### 3. Forest Formula for Pointwise Mean Hitting Times (`thm:kemeny-hitting-forest`) -/

section PointwiseForestFormula

variable {V : Type*}

private lemma weightLapMatrix_mulVec_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (h : V → ℝ) (x : V) :
    ((weightLapMatrix G (fun i j ↦ ω s(i, j))).mulVec h) x =
      edgeWeightDegree G ω x * h x -
        ∑ z : V, (if G.Adj x z then ω s(x, z) else 0) * h z := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    weightLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k x then ω s(k, x) else 0) = edgeWeightDegree G ω x := by
    rw [edgeWeightDegree_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [G.adj_comm, Sym2.eq_swap]
  have hoff : (∑ z ∈ Finset.univ.erase x,
      weightLapMatrix G (fun i j ↦ ω s(i, j)) x z * h z) =
      -∑ z : V, (if G.Adj x z then ω s(x, z) else 0) * h z := by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hirr : -((if G.Adj x x then ω s(x, x) else 0) * h x) = 0 := by simp
    rw [hirr, zero_add]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [weightLapMatrix_apply_of_ne G _ (Finset.mem_erase.mp hz).1.symm]
    split_ifs <;> ring
  rw [hdiag, hoff, sub_eq_add_neg]

private lemma vertexGroundedLapMatrix_mulVec_meanHittingTimeReal [Fintype V] [DecidableEq V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (v : V) :
    (vertexGroundedLapMatrix G (fun i j ↦ ω s(i, j)) v).mulVec
        (fun u ↦ meanHittingTimeReal G ω u v) =
      edgeWeightDegree G ω - totalEdgeWeightVolume G ω • Pi.single v (1 : ℝ) := by
  classical
  let L := weightLapMatrix G (fun i j ↦ ω s(i, j))
  let h : V → ℝ := fun u ↦ meanHittingTimeReal G ω u v
  have hω0 : ∀ e ∈ G.edgeSet, 0 ≤ ω e := fun e he ↦ (hω e he).le
  have hLx_ne : ∀ x ≠ v, (L.mulVec h) x = edgeWeightDegree G ω x := fun x hxv ↦ by
    have hdeg_pos : 0 < edgeWeightDegree G ω x := edgeWeightDegree_pos hG hω x
    have hcond_pos : 0 < vertexConductance (weightedResistorNetwork G ω).toConductance x := by
      rwa [vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree hω0 x]
    have hkern : ∀ z : V,
        edgeWeightDegree G ω x *
            (conductanceKernel (weightedResistorNetwork G ω).toConductance x).real {z} =
          if G.Adj x z then ω s(x, z) else 0 := fun z ↦ by
      rw [conductanceKernel_real_singleton_of_pos hcond_pos,
        vertexConductance_weightedResistorNetwork_eq_edgeWeightDegree hω0 x,
        mul_div_cancel₀ _ hdeg_pos.ne', ElectricalNetwork.ResistorNetwork.coe_toConductance]
      by_cases hadj : G.Adj x z
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn,
          weightedResistorNetwork_conductance_of_adj hadj,
          max_eq_right (hω0 _ (G.mem_edgeSet.mpr hadj))]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hadj,
          weightedResistorNetwork_conductance_of_not_adj ω hadj]
    rw [weightLapMatrix_mulVec_apply]
    calc edgeWeightDegree G ω x * h x - ∑ z : V, (if G.Adj x z then ω s(x, z) else 0) * h z
        = edgeWeightDegree G ω x * h x -
            ∑ z : V, edgeWeightDegree G ω x *
              ((conductanceKernel (weightedResistorNetwork G ω).toConductance x).real {z} *
                h z) := by
          congr 1; refine Finset.sum_congr rfl fun z _ ↦ by rw [← hkern z, mul_assoc]
      _ = edgeWeightDegree G ω x *
            (h x - ∑ z : V,
              (conductanceKernel (weightedResistorNetwork G ω).toConductance x).real {z} *
                h z) := by
          rw [← Finset.mul_sum, ← mul_sub]
      _ = edgeWeightDegree G ω x * 1 := by
          congr 1; linarith [meanHittingTimeReal_eq_one_add_sum hG hω hxv]
      _ = edgeWeightDegree G ω x := mul_one _
  have hsumL : ∑ u : V, (L.mulVec h) u = 0 := by
    simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun z _ ↦ by
      rw [← Finset.sum_mul, sum_col_weightLapMatrix_eq_zero G _ z, zero_mul]
  have hLv : (L.mulVec h) v = edgeWeightDegree G ω v - totalEdgeWeightVolume G ω := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsumL
    have hrest : ∑ u ∈ Finset.univ.erase v, (L.mulVec h) u =
        totalEdgeWeightVolume G ω - edgeWeightDegree G ω v := by
      have hcongr : ∑ u ∈ Finset.univ.erase v, (L.mulVec h) u =
          ∑ u ∈ Finset.univ.erase v, edgeWeightDegree G ω u :=
        Finset.sum_congr rfl fun u hu ↦ hLx_ne u (Finset.mem_erase.mp hu).1
      rw [hcongr, eq_sub_iff_add_eq', totalEdgeWeightVolume_def, edgeWeightVolume_def,
        Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    linarith
  ext x
  rw [vertexGroundedLapMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hxv : x = v
  · subst hxv
    have hv0 : h x = 0 := meanHittingTimeReal_self G ω x
    change (L.mulVec h) x + (Pi.single x (1 : ℝ) : V → ℝ) x * h x =
      edgeWeightDegree G ω x - totalEdgeWeightVolume G ω * (Pi.single x (1 : ℝ) : V → ℝ) x
    simp [hLv, hv0]
  · change (L.mulVec h) x + (Pi.single v (1 : ℝ) : V → ℝ) x * h x =
      edgeWeightDegree G ω x - totalEdgeWeightVolume G ω * (Pi.single v (1 : ℝ) : V → ℝ) x
    simp [hLx_ne x hxv, hxv]

/-- **Forest formula for pointwise mean hitting times**: on a nontrivial connected finite simple
graph with strictly positive edge weights on `G.edgeSet`, `τ(G, ω) > 0` and for all `u, v : V`,
`H_G(u, v) = τ(G, ω)⁻¹ ∑_{y ∈ V} d_G(y) ∑_{F ∈ F₂(G), u ~_F y ≁_F v} ω(F)`. -/
theorem meanHittingTimeReal_eq_forest_sum [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u v : V) :
    meanHittingTimeReal G ω u v =
      (spanningTreeSum G ω)⁻¹ *
        ∑ y : V, edgeWeightDegree G ω y *
          ∑ F ∈ @Finset.filter (SpanningTwoForest G)
              (fun F ↦ F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
              (Classical.decPred _) Finset.univ,
            subgraphWeight F.toSimpleGraph ω := by
  classical
  let M := vertexGroundedLapMatrix G (fun i j ↦ ω s(i, j)) v
  let h : V → ℝ := fun x ↦ meanHittingTimeReal G ω x v
  have hτ_pos : 0 < spanningTreeSum G ω := spanningTreeSum_pos hG hω
  have hdet : M.det = spanningTreeSum G ω := det_vertexGroundedLapMatrix_sym2 G ω v
  have hdet_unit : IsUnit M.det := hdet ▸ isUnit_iff_ne_zero.mpr hτ_pos.ne'
  have hM_mul_h : M.mulVec h = edgeWeightDegree G ω - totalEdgeWeightVolume G ω • Pi.single v 1 :=
    vertexGroundedLapMatrix_mulVec_meanHittingTimeReal hG hω v
  have hM_mul_one : M.mulVec (fun _ ↦ (1 : ℝ)) = Pi.single v 1 :=
    vertexGroundedLapMatrix_mulVec_const_one G (fun _ _ ↦ congrArg ω Sym2.eq_swap) v
  have h_eq : h = M⁻¹.mulVec (edgeWeightDegree G ω) -
      totalEdgeWeightVolume G ω • M⁻¹.mulVec (Pi.single v 1) := by
    calc h = (1 : Matrix V V ℝ).mulVec h := (Matrix.one_mulVec h).symm
      _ = (M⁻¹ * M).mulVec h := by rw [Matrix.nonsing_inv_mul M hdet_unit]
      _ = M⁻¹.mulVec (M.mulVec h) := (Matrix.mulVec_mulVec h M⁻¹ M).symm
      _ = M⁻¹.mulVec (edgeWeightDegree G ω - totalEdgeWeightVolume G ω • Pi.single v 1) := by
          rw [hM_mul_h]
      _ = M⁻¹.mulVec (edgeWeightDegree G ω) -
            totalEdgeWeightVolume G ω • M⁻¹.mulVec (Pi.single v 1) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hinv_e : M⁻¹.mulVec (Pi.single v 1) = fun _ ↦ 1 := by
    calc M⁻¹.mulVec (Pi.single v 1) = M⁻¹.mulVec (M.mulVec (fun _ ↦ 1)) := by rw [hM_mul_one]
      _ = (M⁻¹ * M).mulVec (fun _ ↦ 1) := Matrix.mulVec_mulVec _ M⁻¹ M
      _ = (1 : Matrix V V ℝ).mulVec (fun _ ↦ 1) := by rw [Matrix.nonsing_inv_mul M hdet_unit]
      _ = fun _ ↦ 1 := Matrix.one_mulVec _
  have hu_eq : meanHittingTimeReal G ω u v =
      ∑ y : V, (M⁻¹ u y - 1) * edgeWeightDegree G ω y := by
    have hval := congrFun h_eq u
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hinv_e, mul_one, Matrix.mulVec, dotProduct,
      totalEdgeWeightVolume_def, edgeWeightVolume_def, ← Finset.sum_sub_distrib] at hval
    refine hval.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    ring
  have hinv_entry : ∀ y : V, M⁻¹ u y = (spanningTreeSum G ω)⁻¹ * M.adjugate u y := fun y ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet, Matrix.smul_apply, smul_eq_mul]
  rw [hu_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hadj := adjugate_vertexGroundedLapMatrix G ω v u y
  rw [hinv_entry y, hadj]
  have hmul : ((spanningTreeSum G ω)⁻¹ *
        (spanningTreeSum G ω +
          ∑ F ∈ @Finset.filter (SpanningTwoForest G)
              (fun F ↦ F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
              (Classical.decPred _) Finset.univ,
            subgraphWeight F.toSimpleGraph ω) - 1) * edgeWeightDegree G ω y =
      (spanningTreeSum G ω)⁻¹ * (edgeWeightDegree G ω y *
        ∑ F ∈ @Finset.filter (SpanningTwoForest G)
            (fun F ↦ F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
            (Classical.decPred _) Finset.univ,
          subgraphWeight F.toSimpleGraph ω) := by
    rw [mul_add, inv_mul_cancel₀ hτ_pos.ne', add_sub_cancel_left]
    ring
  refine Eq.trans ?_ hmul
  exact congrArg
    (fun S ↦ ((spanningTreeSum G ω)⁻¹ * (spanningTreeSum G ω + S) - 1) * edgeWeightDegree G ω y)
    (by simp only [Finset.sum_filter]; exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> rfl)

end PointwiseForestFormula

/-! ### 4. Forest Formulas for AHT, Kemeny's Constant, and Tree Specializations -/

section GlobalForestFormulas

variable {V : Type*}

private lemma twoForest_condition_iff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (u v y : V) :
    (H.Reachable u y ∧ ¬H.Reachable y v) ↔
      y ∈ componentFinset H u ∧ v ∈ (componentFinset H u)ᶜ := by
  rw [Finset.mem_compl, mem_componentFinset, mem_componentFinset]
  exact ⟨fun ⟨huy, hnyv⟩ ↦ ⟨huy, fun huv ↦ hnyv (huy.symm.trans huv)⟩,
    fun ⟨huy, hnuv⟩ ↦ ⟨huy, fun hyv ↦ hnuv (huy.trans hyv)⟩⟩

private lemma inner_sum_twoForest_aht [Fintype V] {G : SimpleGraph V}
    (ω : Sym2 V → ℝ) (F : SpanningTwoForest G) :
    (∑ u : V, ∑ v : V, ∑ y : V,
        @ite ℝ (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
          (Classical.propDecidable _) (edgeWeightDegree G ω y) 0) =
      (componentSizeProd F : ℝ) * totalEdgeWeightVolume G ω := by
  classical
  obtain ⟨u₀⟩ := F.nonempty
  let C₀ : Finset V := componentFinset F.toSimpleGraph u₀
  have hsingle : ∀ u : V,
      (∑ v : V, ∑ y : V,
        @ite ℝ (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
          (Classical.propDecidable _) (edgeWeightDegree G ω y) 0) =
      ((componentFinset F.toSimpleGraph u)ᶜ.card : ℝ) *
        edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) := fun u ↦ by
    have hsplit : ∀ v : V,
        (∑ y : V,
          @ite ℝ (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
            (Classical.propDecidable _) (edgeWeightDegree G ω y) 0) =
        if v ∈ (componentFinset F.toSimpleGraph u)ᶜ then
          edgeWeightVolume G ω (componentFinset F.toSimpleGraph u)
        else 0 := fun v ↦ by
      simp_rw [twoForest_condition_iff F.toSimpleGraph u v]
      by_cases hv : v ∈ (componentFinset F.toSimpleGraph u)ᶜ
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv hn, edgeWeightVolume_def,
          ← Finset.univ_inter (componentFinset F.toSimpleGraph u), ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ componentFinset F.toSimpleGraph u <;> simp [hy, hv]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hv]
        exact Finset.sum_eq_zero fun y _ ↦ by simp [hv]
    simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hsingle]
  rw [← Finset.sum_add_sum_compl C₀]
  have hC₀ : ∑ u ∈ C₀,
      ((componentFinset F.toSimpleGraph u)ᶜ.card : ℝ) *
        edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) =
      (componentSizeProd F : ℝ) * edgeWeightVolume G ω C₀ := by
    have hcongr : ∀ u ∈ C₀,
        ((componentFinset F.toSimpleGraph u)ᶜ.card : ℝ) *
          edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) =
        (C₀ᶜ.card : ℝ) * edgeWeightVolume G ω C₀ := fun u hu ↦ by
      have hreach : F.toSimpleGraph.Reachable u₀ u := (mem_componentFinset _ _ _).mp hu
      have heq : componentFinset F.toSimpleGraph u = C₀ :=
        (componentFinset_eq_iff _ u u₀).mpr hreach.symm
      rw [heq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul, ← componentSizeProd_eq_card_mul_compl F u₀]
  have hC₀c : ∑ u ∈ C₀ᶜ,
      ((componentFinset F.toSimpleGraph u)ᶜ.card : ℝ) *
        edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) =
      (componentSizeProd F : ℝ) * edgeWeightVolume G ω C₀ᶜ := by
    have hcongr : ∀ u ∈ C₀ᶜ,
        ((componentFinset F.toSimpleGraph u)ᶜ.card : ℝ) *
          edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) =
        (C₀.card : ℝ) * edgeWeightVolume G ω C₀ᶜ := fun u hu ↦ by
      have hnr : ¬F.toSimpleGraph.Reachable u₀ u := by
        simpa [C₀, Finset.mem_compl, mem_componentFinset] using hu
      have heq1 : componentFinset F.toSimpleGraph u = C₀ᶜ :=
        (componentFinset_compl_of_not_reachable F hnr).symm
      have heq2 : (componentFinset F.toSimpleGraph u)ᶜ = C₀ := by rw [heq1, compl_compl]
      rw [heq2, heq1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul, mul_comm C₀ᶜ.card C₀.card, ← componentSizeProd_eq_card_mul_compl F u₀]
  rw [hC₀, hC₀c, ← mul_add, edgeWeightVolume_add_compl]

/-- **Forest formula for average hitting time**: for a nontrivial connected finite simple graph
with strictly positive edge weights on `G.edgeSet`,
`(|V| / vol_G(G)) * α(G, ω) = (|V| * τ(G, ω))⁻¹ * ∑_{F ∈ F₂(G)} S(F) * ω(F)`. -/
theorem averageHittingTime_eq_forest_sum [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume G ω) * averageHittingTime G ω =
      ((Fintype.card V : ℝ) * spanningTreeSum G ω)⁻¹ *
        ∑ F : SpanningTwoForest G,
          (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω := by
  classical
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hvol_pos : 0 < totalEdgeWeightVolume G ω := totalEdgeWeightVolume_pos hG hω
  have hτ_pos : 0 < spanningTreeSum G ω := spanningTreeSum_pos hG hω
  have hsum : (∑ u : V, ∑ v : V, meanHittingTimeReal G ω u v) =
      (spanningTreeSum G ω)⁻¹ *
        ∑ F : SpanningTwoForest G,
          ((componentSizeProd F : ℝ) * totalEdgeWeightVolume G ω) *
            subgraphWeight F.toSimpleGraph ω := by
    simp_rw [meanHittingTimeReal_eq_forest_sum hG hω, ← Finset.mul_sum]
    congr 1
    have hswap1 : ∀ u v : V,
        (∑ y : V, edgeWeightDegree G ω y *
          ∑ F ∈ @Finset.filter (SpanningTwoForest G)
              (fun F ↦ F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
              (Classical.decPred _) Finset.univ,
            subgraphWeight F.toSimpleGraph ω) =
        ∑ F : SpanningTwoForest G, ∑ y : V,
          @ite ℝ (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
            (Classical.propDecidable _) (edgeWeightDegree G ω y) 0 *
            subgraphWeight F.toSimpleGraph ω := fun u v ↦ by
      simp_rw [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (SpanningTwoForest G)))]
      refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v <;>
        simp [h, mul_comm]
    simp_rw [hswap1]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (SpanningTwoForest G)))]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    rw [inner_sum_twoForest_aht ω F]
  rw [averageHittingTime_def, hsum]
  have hfactor :
      (∑ F : SpanningTwoForest G,
          ((componentSizeProd F : ℝ) * totalEdgeWeightVolume G ω) *
            subgraphWeight F.toSimpleGraph ω) =
        totalEdgeWeightVolume G ω *
          ∑ F : SpanningTwoForest G,
            (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun F _ ↦ by ring
  rw [hfactor]
  field_simp [hV_pos.ne', hvol_pos.ne', hτ_pos.ne']

/-- Explicit forest formula for `averageHittingTime G ω`:
`α(G, ω) = (vol_G(G) / (|V|² * τ(G, ω))) * ∑_{F ∈ F₂(G)} S(F) * ω(F)`. -/
theorem averageHittingTime_eq_mul_forest_sum [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    averageHittingTime G ω =
      (totalEdgeWeightVolume G ω / ((Fintype.card V : ℝ) ^ 2 * spanningTreeSum G ω)) *
        ∑ F : SpanningTwoForest G,
          (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω := by
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hvol_pos : 0 < totalEdgeWeightVolume G ω := totalEdgeWeightVolume_pos hG hω
  have hτ_pos : 0 < spanningTreeSum G ω := spanningTreeSum_pos hG hω
  have h := averageHittingTime_eq_forest_sum hG hω
  have hmul := congrArg ((totalEdgeWeightVolume G ω / (Fintype.card V : ℝ)) * ·) h
  have hneV : (Fintype.card V : ℝ) ≠ 0 := hV_pos.ne'
  have hnevol : totalEdgeWeightVolume G ω ≠ 0 := hvol_pos.ne'
  have hneτ : spanningTreeSum G ω ≠ 0 := hτ_pos.ne'
  calc averageHittingTime G ω
      = (totalEdgeWeightVolume G ω / (Fintype.card V : ℝ)) *
          (((Fintype.card V : ℝ) / totalEdgeWeightVolume G ω) * averageHittingTime G ω) := by
        field_simp [hneV, hnevol]
    _ = (totalEdgeWeightVolume G ω / (Fintype.card V : ℝ)) *
          (((Fintype.card V : ℝ) * spanningTreeSum G ω)⁻¹ *
            ∑ F : SpanningTwoForest G,
              (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω) := hmul
    _ = (totalEdgeWeightVolume G ω / ((Fintype.card V : ℝ) ^ 2 * spanningTreeSum G ω)) *
          ∑ F : SpanningTwoForest G,
            (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω := by
        field_simp [hneV, hnevol, hneτ]

/-- **Forest formula for the Kemeny sum `κ_u(G, ω)`**: on a nontrivial connected finite simple
graph with strictly positive edge weights on `G.edgeSet`,
`κ_u(G, ω) = (vol_G(G) * τ(G, ω))⁻¹ * ∑_{F ∈ F₂(G)} V_G(F) * ω(F)`. -/
theorem kemenySum_eq_forest_sum [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u : V) :
    kemenySum G ω u =
      (totalEdgeWeightVolume G ω * spanningTreeSum G ω)⁻¹ *
        ∑ F : SpanningTwoForest G,
          componentVolumeProd G ω F * subgraphWeight F.toSimpleGraph ω := by
  classical
  rw [kemenySum_def]
  simp_rw [weightStationaryDist_of_nontrivial, meanHittingTimeReal_eq_forest_sum hG hω]
  have hrewrite :
      (∑ v : V,
        ((spanningTreeSum G ω)⁻¹ *
          ∑ y : V, edgeWeightDegree G ω y *
            ∑ F ∈ @Finset.filter (SpanningTwoForest G)
                (fun F ↦ F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
                (Classical.decPred _) Finset.univ,
              subgraphWeight F.toSimpleGraph ω) *
          (edgeWeightDegree G ω v / totalEdgeWeightVolume G ω)) =
      (totalEdgeWeightVolume G ω * spanningTreeSum G ω)⁻¹ *
        ∑ v : V, ∑ y : V, ∑ F : SpanningTwoForest G,
          (@ite ℝ (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v)
            (Classical.propDecidable _)
            (edgeWeightDegree G ω y * edgeWeightDegree G ω v) 0) *
            subgraphWeight F.toSimpleGraph ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs
    · rw [mul_inv, div_eq_mul_inv]; ring
    · simp
  rw [hrewrite]
  congr 1
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (SpanningTwoForest G)))]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)),
    componentVolumeProd_eq_volume_mul_compl G ω F u, edgeWeightVolume_def, edgeWeightVolume_def]
  set C := componentFinset F.toSimpleGraph u
  rw [← Finset.univ_inter Cᶜ, ← Finset.sum_ite_mem, ← Finset.univ_inter C, ← Finset.sum_ite_mem,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [twoForest_condition_iff]
  by_cases hy : y ∈ C <;> by_cases hv : v ∈ Cᶜ <;> simp [C, hy, hv]

/-- **Starting-vertex independence of the Kemeny sum** on any connected finite simple graph with
strictly positive edge weights on `G.edgeSet`. -/
theorem kemenySum_eq_of_connected [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ G.edgeSet, 0 < ω e)
    (u₁ u₂ : V) :
    kemenySum G ω u₁ = kemenySum G ω u₂ := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · rw [Subsingleton.elim u₁ u₂]
  · rw [kemenySum_eq_forest_sum hG hω u₁, kemenySum_eq_forest_sum hG hω u₂]

/-- On a connected finite simple graph with strictly positive edge weights on `G.edgeSet`,
`weightedKemenyConstant G ω` equals `kemenySum G ω u` for every starting vertex `u : V`. -/
theorem weightedKemenyConstant_eq_kemenySum [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u : V) :
    weightedKemenyConstant G ω = kemenySum G ω u := by
  rw [weightedKemenyConstant_of_nonempty G ω hG.nonempty]
  exact kemenySum_eq_of_connected hG hω _ u

/-- **Forest formula for Kemeny's constant**: on a nontrivial connected finite simple graph with
strictly positive edge weights on `G.edgeSet`,
`κ(G, ω) = (vol_G(G) * τ(G, ω))⁻¹ * ∑_{F ∈ F₂(G)} V_G(F) * ω(F)`. -/
theorem weightedKemenyConstant_eq_forest_sum [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → ℝ}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    weightedKemenyConstant G ω =
      (totalEdgeWeightVolume G ω * spanningTreeSum G ω)⁻¹ *
        ∑ F : SpanningTwoForest G,
          componentVolumeProd G ω F * subgraphWeight F.toSimpleGraph ω := by
  obtain ⟨u⟩ := hG.nonempty
  rw [weightedKemenyConstant_eq_kemenySum hG hω u, kemenySum_eq_forest_sum hG hω u]

/-! ### 5. Tree Specializations -/

/-- **Tree specialization of the average hitting time formula**: for a nontrivial finite tree `T`
with strictly positive edge weights on `T.edgeSet`,
`(|V| / vol_T(T)) * α(T, ω) = |V|⁻¹ * ∑ e ∈ E(T), S(T \ {e}) / ω(e)`. -/
theorem averageHittingTime_isTree_eq [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ T.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume T ω) * averageHittingTime T ω =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ e : T.edgeSet,
          (componentSizeProd (IsTree.edgeEquivSpanningTwoForest hT e) : ℝ) / ω e.1 := by
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hwt_pos : 0 < subgraphWeight T ω := subgraphWeight_pos hω
  rw [averageHittingTime_eq_forest_sum hT.connected hω, spanningTreeSum_isTree hT ω,
    ← Fintype.sum_equiv (IsTree.edgeEquivSpanningTwoForest hT)
      (fun e ↦ (componentSizeProd (IsTree.edgeEquivSpanningTwoForest hT e) : ℝ) *
        (subgraphWeight T ω / ω e.1))
      _
      fun e ↦ by
        rw [IsTree.edgeEquivSpanningTwoForest_apply hT,
          subgraphWeight_deleteEdges_eq_div T ω e.2 (hω e.1 e.2).ne']]
  have hfactor :
      (∑ e : T.edgeSet,
          (componentSizeProd (IsTree.edgeEquivSpanningTwoForest hT e) : ℝ) *
            (subgraphWeight T ω / ω e.1)) =
        subgraphWeight T ω *
          ∑ e : T.edgeSet,
            (componentSizeProd (IsTree.edgeEquivSpanningTwoForest hT e) : ℝ) / ω e.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfactor]
  field_simp [hV_pos.ne', hwt_pos.ne']

/-- **Edge-side form of `averageHittingTime_isTree_eq`** over `e : T.edgeSet` via `e.1.out`:
`(|V| / vol_T(T)) * α(T, ω) = |V|⁻¹ * ∑ e ∈ E(T), |T_x| · |T_y| / ω(e)`. -/
theorem averageHittingTime_isTree_eq_sum_edgeSet_edgeSide [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {ω : Sym2 V → ℝ} (hω : ∀ e ∈ T.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume T ω) * averageHittingTime T ω =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ e : T.edgeSet,
          (((T.edgeSide e.1.out.1 e.1.out.2).card *
            (T.edgeSide e.1.out.2 e.1.out.1).card : ℕ) : ℝ) / ω e.1 := by
  rw [averageHittingTime_isTree_eq hT hω]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he : s(e.1.out.1, e.1.out.2) ∈ T.edgeSet := by
    rw [Sym2.mk_fst_out_snd_out]; exact e.2
  have hprod := IsTree.componentSizeProd_edgeEquivSpanningTwoForest hT he
  have he_sub : (⟨s(e.1.out.1, e.1.out.2), he⟩ : T.edgeSet) = e :=
    Subtype.ext (Sym2.mk_fst_out_snd_out e.1)
  rw [he_sub] at hprod
  rw [hprod, Nat.cast_mul]

private lemma sum_edgeSet_eq_half_sum_adj [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    [DecidableRel T.Adj] (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    (∑ e : T.edgeSet, f e.1.out.1 e.1.out.2) =
      2⁻¹ * ∑ x : V, ∑ y : V, if T.Adj x y then f x y else 0 := by
  classical
  have hsum_adj :
      (∑ x : V, ∑ y : V, if T.Adj x y then f x y else 0) =
        2 * ∑ e : T.edgeSet, f e.1.out.1 e.1.out.2 := by
    have hprod :
        (∑ x : V, ∑ y : V, if T.Adj x y then f x y else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ T.Adj p.1 p.2), f p.1 p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hprod]
    let S := Finset.univ.filter (fun p : V × V ↦ T.Adj p.1 p.2)
    have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ T.edgeSet.toFinset := fun p hp ↦
      Set.mem_toFinset.mpr (T.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_coe_sort T.edgeSet.toFinset]
    have hcongr :
        (∑ e : T.edgeSet.toFinset, ∑ p ∈ S with s(p.1, p.2) = e.1, f p.1 p.2) =
          ∑ e : T.edgeSet, 2 * f e.1.out.1 e.1.out.2 := by
      refine Fintype.sum_equiv
        { toFun := fun e ↦ ⟨e.1, Set.mem_toFinset.mp e.2⟩
          invFun := fun e ↦ ⟨e.1, Set.mem_toFinset.mpr e.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun e ↦ ?_
      have he_mem : e.1 ∈ T.edgeSet := Set.mem_toFinset.mp e.2
      have hadj : T.Adj e.1.out.1 e.1.out.2 := by
        rw [← T.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact he_mem
      have hfilt : S.filter (fun p : V × V ↦ s(p.1, p.2) = e.1) =
          {(e.1.out.1, e.1.out.2), (e.1.out.2, e.1.out.1)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, heq⟩
          rw [← Sym2.mk_fst_out_snd_out e.1, Sym2.eq_iff] at heq
          exact heq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, Sym2.mk_fst_out_snd_out e.1⟩
          · exact ⟨hadj.symm, (Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out e.1))⟩
      have hne : (e.1.out.1, e.1.out.2) ≠ (e.1.out.2, e.1.out.1) := fun h ↦
        hadj.ne (congrArg Prod.fst h)
      rw [hfilt, Finset.sum_pair hne]
      change f e.1.out.1 e.1.out.2 + f e.1.out.2 e.1.out.1 =
        2 * f e.1.out.1 e.1.out.2
      rw [hf e.1.out.2 e.1.out.1, two_mul]
    rw [hcongr, ← Finset.mul_sum]
  rw [hsum_adj, inv_mul_cancel_left₀ two_ne_zero]

/-- **Double-sum edge-side form of `averageHittingTime_isTree_eq`**:
`(|V| / vol_T(T)) * α(T, ω) = (2 * |V|)⁻¹ * ∑_{x ~ y in T} |T_x| · |T_y| / ω(xy)`. -/
theorem averageHittingTime_isTree_eq_sum_edgeSide [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ T.edgeSet, 0 < ω e) :
    ((Fintype.card V : ℝ) / totalEdgeWeightVolume T ω) * averageHittingTime T ω =
      (2 * (Fintype.card V : ℝ))⁻¹ *
        ∑ x : V, ∑ y : V,
          if T.Adj x y then
            (((T.edgeSide x y).card * (T.edgeSide y x).card : ℕ) : ℝ) / ω s(x, y)
          else 0 := by
  let _ : Fintype T.edgeSet := by classical exact Fintype.ofFinite T.edgeSet
  let f : V → V → ℝ := fun x y ↦
    (((T.edgeSide x y).card * (T.edgeSide y x).card : ℕ) : ℝ) / ω s(x, y)
  have hf : ∀ x y, f x y = f y x := fun x y ↦ by
    simp only [f, mul_comm (T.edgeSide x y).card, Sym2.eq_swap]
  rw [averageHittingTime_isTree_eq_sum_edgeSet_edgeSide hT hω]
  have hcongr :
      (∑ e : T.edgeSet,
        (((T.edgeSide e.1.out.1 e.1.out.2).card *
          (T.edgeSide e.1.out.2 e.1.out.1).card : ℕ) : ℝ) / ω e.1) =
      ∑ e : T.edgeSet, f e.1.out.1 e.1.out.2 :=
    Finset.sum_congr rfl fun e _ ↦ by
      dsimp only [f]
      rw [Sym2.mk_fst_out_snd_out]
  rw [hcongr, sum_edgeSet_eq_half_sum_adj f hf]
  ring

/-- **Tree specialization of Kemeny's constant**: for a nontrivial finite tree `T` with strictly
positive edge weights on `T.edgeSet`,
`κ(T, ω) = vol_T(T)⁻¹ * ∑ e ∈ E(T), V_T(T \ {e}) / ω(e)`. -/
theorem weightedKemenyConstant_isTree_eq [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ T.edgeSet, 0 < ω e) :
    weightedKemenyConstant T ω =
      (totalEdgeWeightVolume T ω)⁻¹ *
        ∑ e : T.edgeSet,
          componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT e) / ω e.1 := by
  have hvol_pos : 0 < totalEdgeWeightVolume T ω := totalEdgeWeightVolume_pos hT.connected hω
  have hwt_pos : 0 < subgraphWeight T ω := subgraphWeight_pos hω
  rw [weightedKemenyConstant_eq_forest_sum hT.connected hω, spanningTreeSum_isTree hT ω,
    ← Fintype.sum_equiv (IsTree.edgeEquivSpanningTwoForest hT)
      (fun e ↦ componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT e) *
        (subgraphWeight T ω / ω e.1))
      _
      fun e ↦ by
        rw [IsTree.edgeEquivSpanningTwoForest_apply hT,
          subgraphWeight_deleteEdges_eq_div T ω e.2 (hω e.1 e.2).ne']]
  have hfactor :
      (∑ e : T.edgeSet,
          componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT e) *
            (subgraphWeight T ω / ω e.1)) =
        subgraphWeight T ω *
          ∑ e : T.edgeSet,
            componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT e) / ω e.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hfactor]
  field_simp [hvol_pos.ne', hwt_pos.ne']

/-- **Double-sum edge-side form of `weightedKemenyConstant_isTree_eq`**:
`κ(T, ω) = (2 * vol_T(T))⁻¹ * ∑_{x ~ y in T} vol_T(T_x) · vol_T(T_y) / ω(xy)`. -/
theorem weightedKemenyConstant_isTree_eq_sum_edgeSide [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {ω : Sym2 V → ℝ} (hω : ∀ e ∈ T.edgeSet, 0 < ω e) :
    weightedKemenyConstant T ω =
      (2 * totalEdgeWeightVolume T ω)⁻¹ *
        ∑ x : V, ∑ y : V,
          if T.Adj x y then
            (edgeWeightVolume T ω (T.edgeSide x y) *
              edgeWeightVolume T ω (T.edgeSide y x)) / ω s(x, y)
          else 0 := by
  let _ : Fintype T.edgeSet := by classical exact Fintype.ofFinite T.edgeSet
  let f : V → V → ℝ := fun x y ↦
    (edgeWeightVolume T ω (T.edgeSide x y) * edgeWeightVolume T ω (T.edgeSide y x)) / ω s(x, y)
  have hf : ∀ x y, f x y = f y x := fun x y ↦ by
    simp only [f, mul_comm (edgeWeightVolume T ω (T.edgeSide x y)), Sym2.eq_swap]
  rw [weightedKemenyConstant_isTree_eq hT hω]
  have hcongr :
      (∑ e : T.edgeSet, componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT e) / ω e.1) =
        ∑ e : T.edgeSet, f e.1.out.1 e.1.out.2 :=
    Finset.sum_congr rfl fun e _ ↦ by
      have he : s(e.1.out.1, e.1.out.2) ∈ T.edgeSet := by
        rw [Sym2.mk_fst_out_snd_out]; exact e.2
      have hprod := IsTree.componentVolumeProd_edgeEquivSpanningTwoForest ω hT he
      have he_sub : (⟨s(e.1.out.1, e.1.out.2), he⟩ : T.edgeSet) = e :=
        Subtype.ext (Sym2.mk_fst_out_snd_out e.1)
      rw [he_sub] at hprod
      dsimp only [f]
      rw [hprod, Sym2.mk_fst_out_snd_out]
  rw [hcongr, sum_edgeSet_eq_half_sum_adj f hf]
  ring

end GlobalForestFormulas

/-! ### 6. Concrete Witnesses (`K_2`, `P_3`, and `K_1`) -/

section Witnesses

private lemma isTree_completeGraph_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_top, ?_⟩
  have hedg : (⊤ : SimpleGraph (Fin 2)).edgeSet.toFinset = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  have hncard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card', hedg, Finset.card_singleton]
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin, hncard]

private lemma pos_on_edgeSet_top_fin_two {ω : Sym2 (Fin 2) → ℝ} (hω : 0 < ω s(0, 1)) :
    ∀ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet, 0 < ω e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b
    · exact absurd ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp he)
        ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 0)
    · exact hω
    · rwa [Sym2.eq_swap]
    · exact absurd ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp he)
        ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 1)

private lemma top_fin_two_weights (ω : Sym2 (Fin 2) → ℝ) :
    edgeWeightDegree (⊤ : SimpleGraph (Fin 2)) ω 0 = ω s(0, 1) ∧
    edgeWeightDegree (⊤ : SimpleGraph (Fin 2)) ω 1 = ω s(0, 1) ∧
    totalEdgeWeightVolume (⊤ : SimpleGraph (Fin 2)) ω = 2 * ω s(0, 1) ∧
    spanningTreeSum (⊤ : SimpleGraph (Fin 2)) ω = ω s(0, 1) := by
  classical
  have hdeg0 : edgeWeightDegree (⊤ : SimpleGraph (Fin 2)) ω 0 = ω s(0, 1) := by
    rw [edgeWeightDegree_def, Fin.sum_univ_two]; simp
  have hdeg1 : edgeWeightDegree (⊤ : SimpleGraph (Fin 2)) ω 1 = ω s(0, 1) := by
    rw [edgeWeightDegree_def, Fin.sum_univ_two]; simp [Sym2.eq_swap]
  have hvol : totalEdgeWeightVolume (⊤ : SimpleGraph (Fin 2)) ω = 2 * ω s(0, 1) := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def, Fin.sum_univ_two, hdeg0, hdeg1, two_mul]
  have hτ : spanningTreeSum (⊤ : SimpleGraph (Fin 2)) ω = ω s(0, 1) := by
    rw [spanningTreeSum_isTree isTree_completeGraph_fin_two ω, subgraphWeight_def]
    have hedg : (⊤ : SimpleGraph (Fin 2)).edgeSet.toFinset = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
    rw [hedg, Finset.prod_singleton]
  exact ⟨hdeg0, hdeg1, hvol, hτ⟩

/-- Concrete `K_2` witness for average hitting time: for any positive edge weight
`w = ω s(0, 1) > 0`, `averageHittingTime (⊤ : SimpleGraph (Fin 2)) ω = 1 / 2`. -/
theorem averageHittingTime_top_fin_two {ω : Sym2 (Fin 2) → ℝ} (hω : 0 < ω s(0, 1)) :
    averageHittingTime (⊤ : SimpleGraph (Fin 2)) ω = 1 / 2 := by
  have hω' := pos_on_edgeSet_top_fin_two hω
  have hfor := averageHittingTime_eq_mul_forest_sum (G := (⊤ : SimpleGraph (Fin 2)))
    connected_top hω'
  obtain ⟨-, -, hvol, hτ⟩ := top_fin_two_weights ω
  have hF_bot : ∀ F : (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))), F.toSimpleGraph = ⊥ :=
    (spanningTwoForest_top_fin_two ω).2.1
  obtain ⟨F₀, hF₀⟩ := Fintype.card_eq_one_iff.mp (spanningTwoForest_top_fin_two ω).1
  have hF_sum : (∑ F : (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))),
      (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω) = 1 := by
    rw [Finset.sum_eq_single F₀ (fun F _ hne ↦ absurd (hF₀ F) hne)
      (fun hm ↦ absurd (Finset.mem_univ F₀) hm)]
    have hS : componentSizeProd F₀ = 1 := by
      rw [componentSizeProd_eq_card_mul_compl F₀ 0, hF_bot F₀]
      have hc : componentFinset (⊥ : SimpleGraph (Fin 2)) 0 = {0} := by
        ext x; fin_cases x <;> simp [mem_componentFinset]
      rw [hc]
      decide
    rw [hS, hF_bot F₀, subgraphWeight_bot, Nat.cast_one, one_mul]
  rw [hfor, hvol, hτ, hF_sum, Fintype.card_fin]
  field_simp [hω.ne']
  norm_num

/-- Concrete `K_2` witness for Kemeny's constant: for any positive edge weight `w = ω s(0, 1) > 0`,
`weightedKemenyConstant (⊤ : SimpleGraph (Fin 2)) ω = 1 / 2`. -/
theorem weightedKemenyConstant_top_fin_two {ω : Sym2 (Fin 2) → ℝ} (hω : 0 < ω s(0, 1)) :
    weightedKemenyConstant (⊤ : SimpleGraph (Fin 2)) ω = 1 / 2 := by
  have hω' := pos_on_edgeSet_top_fin_two hω
  have hfor :=
    weightedKemenyConstant_eq_forest_sum (G := (⊤ : SimpleGraph (Fin 2))) connected_top hω'
  obtain ⟨hdeg0, hdeg1, hvol, hτ⟩ := top_fin_two_weights ω
  have hF_bot : ∀ F : (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))), F.toSimpleGraph = ⊥ :=
    (spanningTwoForest_top_fin_two ω).2.1
  obtain ⟨F₀, hF₀⟩ := Fintype.card_eq_one_iff.mp (spanningTwoForest_top_fin_two ω).1
  have hF_sum : (∑ F : (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))),
      componentVolumeProd (⊤ : SimpleGraph (Fin 2)) ω F *
        subgraphWeight F.toSimpleGraph ω) = (ω s(0, 1)) ^ 2 := by
    rw [Finset.sum_eq_single F₀ (fun F _ hne ↦ absurd (hF₀ F) hne)
      (fun hm ↦ absurd (Finset.mem_univ F₀) hm)]
    have hV : componentVolumeProd (⊤ : SimpleGraph (Fin 2)) ω F₀ = (ω s(0, 1)) ^ 2 := by
      rw [componentVolumeProd_eq_volume_mul_compl _ ω F₀ 0, hF_bot F₀]
      have hc : componentFinset (⊥ : SimpleGraph (Fin 2)) 0 = {0} := by
        ext x; fin_cases x <;> simp [mem_componentFinset]
      have hcc : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
      rw [hc, hcc, edgeWeightVolume_def, edgeWeightVolume_def, Finset.sum_singleton,
        Finset.sum_singleton, hdeg0, hdeg1, sq]
    rw [hV, hF_bot F₀, subgraphWeight_bot, mul_one]
  rw [hfor, hvol, hτ, hF_sum]
  field_simp [hω.ne']

private lemma pathGraph_three_unit_invariants :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
    let ω : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let F₁ := IsTree.deleteEdgeSpanningTwoForest hT (show s(0, 1) ∈ (pathGraph 3).edgeSet by decide)
    let F₂ := IsTree.deleteEdgeSpanningTwoForest hT (show s(1, 2) ∈ (pathGraph 3).edgeSet by decide)
    edgeWeightDegree (pathGraph 3) ω 0 = 1 ∧
    edgeWeightDegree (pathGraph 3) ω 1 = 2 ∧
    edgeWeightDegree (pathGraph 3) ω 2 = 1 ∧
    totalEdgeWeightVolume (pathGraph 3) ω = 4 ∧
    spanningTreeSum (pathGraph 3) ω = 1 ∧
    F₁ ≠ F₂ ∧
    ∀ F : (SpanningTwoForest (pathGraph 3)), F = F₁ ∨ F = F₂ := by
  classical
  intro hT ω F₁ F₂
  have hdeg0 : edgeWeightDegree (pathGraph 3) ω 0 = 1 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]; simp [ω, pathGraph_adj]
  have hdeg1 : edgeWeightDegree (pathGraph 3) ω 1 = 2 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]; simp [ω, pathGraph_adj]; norm_num
  have hdeg2 : edgeWeightDegree (pathGraph 3) ω 2 = 1 := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]; simp [ω, pathGraph_adj]
  have hvol : totalEdgeWeightVolume (pathGraph 3) ω = 4 := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def, Fin.sum_univ_three, hdeg0, hdeg1, hdeg2]
    norm_num
  have hτ : spanningTreeSum (pathGraph 3) ω = 1 := by
    rw [spanningTreeSum_isTree hT ω, subgraphWeight_one]
  have hFne : F₁ ≠ F₂ := fun h ↦ by
    have hmem : s(0, 1) ∈ F₁.toSimpleGraph.edgeSet := by
      rw [h]
      simp only [F₂, IsTree.deleteEdgeSpanningTwoForest_toSimpleGraph, edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨by decide, by decide⟩
    simp [F₁, edgeSet_deleteEdges] at hmem
  have hFuniv : (Finset.univ : Finset (SpanningTwoForest (pathGraph 3))) = {F₁, F₂} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair hFne, (spanningTwoForest_pathGraph_three (1 : ℝ) 1).1]
  refine ⟨hdeg0, hdeg1, hdeg2, hvol, hτ, hFne, fun F ↦ ?_⟩
  have hmem : F ∈ ({F₁, F₂} : Finset (SpanningTwoForest (pathGraph 3))) :=
    hFuniv ▸ Finset.mem_univ F
  simpa using hmem

/-- Concrete `P_3` (`pathGraph 3`) witness: with unit weights `fun _ ↦ 1`,
`averageHittingTime (pathGraph 3) (fun _ ↦ 1) = 16 / 9`. -/
theorem averageHittingTime_pathGraph_three :
    averageHittingTime (pathGraph 3) (fun _ ↦ 1) = 16 / 9 := by
  classical
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  let ω : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  have hω : ∀ e ∈ (pathGraph 3).edgeSet, 0 < ω e := fun _ _ ↦ zero_lt_one
  have hfor := averageHittingTime_eq_mul_forest_sum hT.connected hω
  obtain ⟨-, -, -, hvol, hτ, hFne, hFall⟩ := pathGraph_three_unit_invariants
  let F₁ := IsTree.deleteEdgeSpanningTwoForest hT (show s(0, 1) ∈ (pathGraph 3).edgeSet by decide)
  let F₂ := IsTree.deleteEdgeSpanningTwoForest hT (show s(1, 2) ∈ (pathGraph 3).edgeSet by decide)
  have hFuniv : (Finset.univ : Finset (SpanningTwoForest (pathGraph 3))) = {F₁, F₂} := by
    ext F
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hFall F
  have hS1 : componentSizeProd F₁ = 2 := (spanningTwoForest_pathGraph_three (1 : ℝ) 1).2.1
  have hS2 : componentSizeProd F₂ = 2 := (spanningTwoForest_pathGraph_three (1 : ℝ) 1).2.2.1
  have hF_sum : (∑ F : (SpanningTwoForest (pathGraph 3)),
      (componentSizeProd F : ℝ) * subgraphWeight F.toSimpleGraph ω) = 4 := by
    rw [hFuniv, Finset.sum_pair hFne, subgraphWeight_one, subgraphWeight_one, hS1, hS2]
    norm_num
  rw [hfor, hvol, hτ, hF_sum, Fintype.card_fin]
  norm_num

/-- Concrete `P_3` (`pathGraph 3`) witness: with unit weights `fun _ ↦ 1`,
`weightedKemenyConstant (pathGraph 3) (fun _ ↦ 1) = 3 / 2`. -/
theorem weightedKemenyConstant_pathGraph_three :
    weightedKemenyConstant (pathGraph 3) (fun _ ↦ 1) = 3 / 2 := by
  classical
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  let ω : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  have hω : ∀ e ∈ (pathGraph 3).edgeSet, 0 < ω e := fun _ _ ↦ zero_lt_one
  have hfor := weightedKemenyConstant_eq_forest_sum hT.connected hω
  obtain ⟨hdeg0, hdeg1, hdeg2, hvol, hτ, hFne, hFall⟩ := pathGraph_three_unit_invariants
  let ω₀ : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 1 else 0
  have hdeg_eq : edgeWeightDegree (pathGraph 3) ω = edgeWeightDegree (pathGraph 3) ω₀ := by
    funext x
    fin_cases x
    · dsimp; rw [hdeg0, edgeWeightDegree_def, Fin.sum_univ_three]; simp [ω₀, pathGraph_adj]
    · dsimp; rw [hdeg1, edgeWeightDegree_def, Fin.sum_univ_three]
      simp [ω₀, pathGraph_adj]; norm_num
    · dsimp; rw [hdeg2, edgeWeightDegree_def, Fin.sum_univ_three]
      simp [ω₀, pathGraph_adj, Sym2.eq_swap]
  have hV_eq : ∀ F : (SpanningTwoForest (pathGraph 3)),
      componentVolumeProd (pathGraph 3) ω F = componentVolumeProd (pathGraph 3) ω₀ F := fun F ↦ by
    rw [componentVolumeProd_eq_volume_mul_compl (pathGraph 3) ω F 0,
      componentVolumeProd_eq_volume_mul_compl (pathGraph 3) ω₀ F 0,
      edgeWeightVolume_def, edgeWeightVolume_def, edgeWeightVolume_def, edgeWeightVolume_def,
      hdeg_eq]
  let F₁ := IsTree.deleteEdgeSpanningTwoForest hT (show s(0, 1) ∈ (pathGraph 3).edgeSet by decide)
  let F₂ := IsTree.deleteEdgeSpanningTwoForest hT (show s(1, 2) ∈ (pathGraph 3).edgeSet by decide)
  have hFuniv : (Finset.univ : Finset (SpanningTwoForest (pathGraph 3))) = {F₁, F₂} := by
    ext F
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hFall F
  have hV1 : componentVolumeProd (pathGraph 3) ω₀ F₁ = 3 := by
    calc componentVolumeProd (pathGraph 3) ω₀ F₁
        = (1 : ℝ) * (1 + 2 * 1) := (spanningTwoForest_pathGraph_three (1 : ℝ) 1).2.2.2.1
      _ = 3 := by norm_num
  have hV2 : componentVolumeProd (pathGraph 3) ω₀ F₂ = 3 := by
    calc componentVolumeProd (pathGraph 3) ω₀ F₂
        = (2 * (1 : ℝ) + 1) * 1 := (spanningTwoForest_pathGraph_three (1 : ℝ) 1).2.2.2.2.1
      _ = 3 := by norm_num
  have hF_sum : (∑ F : (SpanningTwoForest (pathGraph 3)),
      componentVolumeProd (pathGraph 3) ω F * subgraphWeight F.toSimpleGraph ω) = 6 := by
    rw [hFuniv, Finset.sum_pair hFne, subgraphWeight_one, subgraphWeight_one, hV_eq F₁, hV_eq F₂,
      hV1, hV2]
    norm_num
  rw [hfor, hvol, hτ, hF_sum]
  norm_num

/-- Concrete single-vertex `K_1` (`⊤ : SimpleGraph (Fin 1)`) witness: stationary distribution is
`1`, total weighted volume is `0`, `averageHittingTime = 0`, and `weightedKemenyConstant = 0`. -/
private theorem witness_k1_kemeny (ω : Sym2 (Fin 1) → ℝ) :
    weightStationaryDist (⊤ : SimpleGraph (Fin 1)) ω 0 = 1 ∧
    totalEdgeWeightVolume (⊤ : SimpleGraph (Fin 1)) ω = 0 ∧
    averageHittingTime (⊤ : SimpleGraph (Fin 1)) ω = 0 ∧
    weightedKemenyConstant (⊤ : SimpleGraph (Fin 1)) ω = 0 := by
  refine ⟨weightStationaryDist_subsingleton _ ω 0, ?_, averageHittingTime_subsingleton _ ω,
    weightedKemenyConstant_subsingleton _ ω⟩
  rw [totalEdgeWeightVolume_def, edgeWeightVolume_def, Fin.sum_univ_one, edgeWeightDegree_def,
    Fin.sum_univ_one]
  simp

end Witnesses

end PaperLib.SimpleGraph

end
