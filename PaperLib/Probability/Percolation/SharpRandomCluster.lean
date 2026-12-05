module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.CorrelationInequality
public import PaperLib.Probability.Percolation.DisjointOccurrence
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.PivotalRusso
public import PaperLib.Probability.Percolation.Sharpness
public import PaperLib.Probability.StatisticalMechanics.FortuinKasteleyn
public import PaperLib.Probability.StatisticalMechanics.WeightedFK
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.UnitInterval

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarPeierls
import PaperLib.Probability.Percolation.QuasiTransitiveSharpness
import PaperLib.Probability.Percolation.SubcriticalDecay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unified Random-Cluster Model, Grimmett's Bernoulli Sandwich, FK Russo's Formula, and
Duminil-Copin–Tassion Sharpness on $\mathbb{Z}^d$

This module develops the $[0, 1]$-parameterized Fortuin–Kasteleyn (FK) random-cluster model,
stochastic comparison inequalities, differential formulas, and sharp phase-transition results on
$\mathbb{Z}^d$, proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms:

1. **Unified FK random-cluster measure (`SimpleGraph.fkClusterMeasure`)**: parameterizes FK weights
   $W_{G, p, q}(\omega) = \bigl(\prod_e p^{\omega_e} (1 - p)^{1 - \omega_e}\bigr) q^{k(\omega)}$
   over $p \in [0, 1]$ and $q \in \mathbb{R}$, bridging to `SimpleGraph.fkMeasure` at
   $w = p / (1 - p)$ for $p < 1$, to `ProbabilityTheory.weightedFKMeasure` for general $p$, and to
   `SimpleGraph.bondMeasure p` at $q = 1$ for every $p \in [0, 1]$.
2. **FKG, Holley, Grimmett's Bernoulli sandwich, BK, and Russo's formula**: proves Holley
   monotonicity, FKG positive association ($q \ge 1$), Grimmett's stochastic sandwich
   $\mathbb{P}_{G, p_{\mathrm{low}}}^{\mathrm{bond}} \le_{\mathrm{st}} \phi_{G, p, q}
   \le_{\mathrm{st}} \mathbb{P}_{G, p}^{\mathrm{bond}}$ with
   $p_{\mathrm{low}} = p / (p + q(1 - p))$, unified Bernoulli BK and Russo's pivotal formula, and
   the FK random-cluster Russo covariance derivative formula.
3. **Duminil-Copin–Tassion sharpness on $\mathbb{Z}^d$ ($d \ge 2$)**: establishes vertex- and
   quasi-transitivity of `intLatticeGraph d`, non-triviality
   $1 / (2d - 1) \le p_c(\mathbb{Z}^d) \le 7 / 8 < 1$, subcritical exponential decay of two-point
   and box-boundary connection probabilities, supercritical sharpness with the quantitative linear
   lower bound $(p - p_c) / (1 - p_c) \le \theta_{\mathbb{Z}^d}(p, 0)$, and finite-volume FK
   subcritical exponential decay and supercritical box-crossing lower bounds.
4. **Concrete witnesses and sharpness counterexamples**: exact $K_2$ FK Russo derivative
   calculation, $1/3 \le p_c(\mathbb{Z}^2) \le 7/8$, explicit subcritical exponential decay at
   $p = 1/4$ on $\mathbb{Z}^2$, strict Grimmett sandwich on $K_3$, failure of FKG for $q = 1/2 < 1$
   and for non-monotone events, and failure of the BK bound for non-disjoint intersections.
-/

public section

open Combinatorics.Grid Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SimpleGraph

/-! ### 1. Unified $[0, 1]$-Parameterized Fortuin–Kasteleyn Random-Cluster Model -/

section FKClusterWeight

variable {V : Type*}

private lemma multiOpenGraph_edgeSet_eq_bondOpenGraph (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    multiOpenGraph (fun e : G.edgeSet ↦ e.1) ω = G.bondOpenGraph ω := by
  ext u v; simp only [multiOpenGraph_adj, bondOpenGraph_adj]
  exact ⟨fun ⟨_, ⟨e, he⟩, h1, hω⟩ ↦ ⟨G.mem_edgeSet.mp (h1 ▸ he),
      by rwa [show (⟨s(u, v), G.mem_edgeSet.mpr (G.mem_edgeSet.mp (h1 ▸ he))⟩ : G.edgeSet) =
        ⟨e, he⟩ from Subtype.ext h1.symm]⟩,
    fun ⟨hadj, hω⟩ ↦ ⟨G.ne_of_adj hadj, ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, rfl, hω⟩⟩

private lemma multiComponentCount_edgeSet_eq_openComponentCount (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) :
    multiComponentCount (fun e : G.edgeSet ↦ e.1) ω = G.openComponentCount ω := by
  rw [multiComponentCount_def, openComponentCount_def, multiOpenGraph_edgeSet_eq_bondOpenGraph]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unnormalized $[0, 1]$-parameterized Fortuin–Kasteleyn random-cluster weight. -/
@[expose] noncomputable def fkClusterWeight (p : unitInterval) (q : ℝ)
    (ω : G.edgeSet → Bool) : ℝ :=
  (∏ e : G.edgeSet, if ω e then (p : ℝ) else 1 - (p : ℝ)) * q ^ G.openComponentCount ω

/-- Definitional unfolding of `SimpleGraph.fkClusterWeight`. -/
theorem fkClusterWeight_def (p : unitInterval) (q : ℝ) (ω : G.edgeSet → Bool) :
    G.fkClusterWeight p q ω =
      (∏ e : G.edgeSet, if ω e then (p : ℝ) else 1 - (p : ℝ)) * q ^ G.openComponentCount ω := rfl

/-- Bridge identifying `SimpleGraph.fkClusterWeight` with `ProbabilityTheory.weightedFKWeight`. -/
theorem fkClusterWeight_eq_weightedFKWeight (p : unitInterval) (q : ℝ) :
    G.fkClusterWeight p q = weightedFKWeight (fun e : G.edgeSet ↦ e.1) q (fun _ ↦ (p : ℝ)) := by
  ext ω; rw [fkClusterWeight_def, weightedFKWeight_def,
    multiComponentCount_edgeSet_eq_openComponentCount]

/-- Nonnegativity of `SimpleGraph.fkClusterWeight` for $q \ge 0$. -/
theorem fkClusterWeight_nonneg (p : unitInterval) {q : ℝ} (hq : 0 ≤ q) (ω : G.edgeSet → Bool) :
    0 ≤ G.fkClusterWeight p q ω :=
  G.fkClusterWeight_eq_weightedFKWeight p q ▸ weightedFKWeight_nonneg _ hq (fun _ ↦ p.2) ω

/-- Strict positivity of `SimpleGraph.fkClusterWeight` for $p \in (0, 1)$ and $q > 0$. -/
theorem fkClusterWeight_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 < q) (ω : G.edgeSet → Bool) : 0 < G.fkClusterWeight p q ω :=
  G.fkClusterWeight_eq_weightedFKWeight p q ▸ weightedFKWeight_pos _ hq (fun _ ↦ ⟨hp0, hp1⟩) ω

@[simp, grind =]
theorem fkClusterWeight_one_q (p : unitInterval) (ω : G.edgeSet → Bool) :
    G.fkClusterWeight p 1 ω = ∏ e : G.edgeSet, if ω e then (p : ℝ) else 1 - (p : ℝ) := by
  simp [fkClusterWeight_def]

private lemma prod_ite_eq_pow_mul_pow (s : ℝ) (ω : G.edgeSet → Bool) :
    (∏ e : G.edgeSet, if ω e then s else 1 - s) =
      s ^ G.openEdgeCount ω * (1 - s) ^ (Fintype.card G.edgeSet - G.openEdgeCount ω) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, openEdgeCount_def]; congr 2
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G.edgeSet))
    (p := fun e ↦ ω e = true)
  rw [Finset.card_univ] at hcard; omega

/-- Relation between `SimpleGraph.fkClusterWeight` at $p < 1$ and `SimpleGraph.fkWeight`. -/
theorem fkClusterWeight_eq_mul_fkWeight {p : unitInterval} (hp : (p : ℝ) < 1) (q : ℝ)
    (ω : G.edgeSet → Bool) :
    G.fkClusterWeight p q ω =
      (1 - (p : ℝ)) ^ Fintype.card G.edgeSet * G.fkWeight q ((p : ℝ) / (1 - (p : ℝ))) ω := by
  rw [fkClusterWeight_def, fkWeight_def, prod_ite_eq_pow_mul_pow,
    pow_sub₀ _ (sub_ne_zero.mpr hp.ne') (G.openEdgeCount_le_card_edgeSet ω), div_pow]; ring

end FKClusterWeight

section FKClusterMeasure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Partition function of the $[0, 1]$-parameterized FK random-cluster model. -/
@[expose] noncomputable def fkClusterPartition (p : unitInterval) (q : ℝ) : ℝ :=
  ∑ ω : G.edgeSet → Bool, G.fkClusterWeight p q ω

/-- Definitional unfolding of `SimpleGraph.fkClusterPartition`. -/
theorem fkClusterPartition_def (p : unitInterval) (q : ℝ) :
    G.fkClusterPartition p q = ∑ ω : G.edgeSet → Bool, G.fkClusterWeight p q ω := rfl

/-- Bridge identifying `SimpleGraph.fkClusterPartition` with
`ProbabilityTheory.weightedFKPartition`. -/
theorem fkClusterPartition_eq_weightedFKPartition (p : unitInterval) (q : ℝ) :
    G.fkClusterPartition p q =
      weightedFKPartition (fun e : G.edgeSet ↦ e.1) q (fun _ ↦ (p : ℝ)) :=
  Finset.sum_congr rfl fun _ _ ↦ G.fkClusterWeight_eq_weightedFKWeight p q ▸ rfl

/-- Positivity of `SimpleGraph.fkClusterPartition` whenever $q > 0$. -/
theorem fkClusterPartition_pos (p : unitInterval) {q : ℝ} (hq : 0 < q) :
    0 < G.fkClusterPartition p q :=
  G.fkClusterPartition_eq_weightedFKPartition p q ▸ weightedFKPartition_pos _ hq (fun _ ↦ p.2)

@[simp, grind =]
theorem fkClusterPartition_one_q (p : unitInterval) : G.fkClusterPartition p 1 = 1 := by
  rw [fkClusterPartition_def]; simp_rw [fkClusterWeight_one_q]
  rw [← Fintype.prod_sum (fun (_ : G.edgeSet) (b : Bool) ↦ if b then (p : ℝ) else 1 - (p : ℝ))]
  simp [Fintype.univ_bool]

/-- Relation between `SimpleGraph.fkClusterPartition` at $p < 1$ and `SimpleGraph.fkPartition`. -/
theorem fkClusterPartition_eq_mul_fkPartition {p : unitInterval} (hp : (p : ℝ) < 1) (q : ℝ) :
    G.fkClusterPartition p q =
      (1 - (p : ℝ)) ^ Fintype.card G.edgeSet * G.fkPartition q ((p : ℝ) / (1 - (p : ℝ))) := by
  rw [fkClusterPartition_def, fkPartition_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ G.fkClusterWeight_eq_mul_fkWeight hp q ω

/-- Unified $[0, 1]$-parameterized Fortuin–Kasteleyn random-cluster probability measure. -/
@[expose] noncomputable def fkClusterMeasure (p : unitInterval) (q : ℝ) :
    Measure (G.edgeSet → Bool) :=
  latticeGibbsMeasure (G.fkClusterWeight p q)

/-- Definitional unfolding of `SimpleGraph.fkClusterMeasure`. -/
theorem fkClusterMeasure_def (p : unitInterval) (q : ℝ) :
    G.fkClusterMeasure p q = latticeGibbsMeasure (G.fkClusterWeight p q) := rfl

/-- Bridge identifying `SimpleGraph.fkClusterMeasure` with `ProbabilityTheory.weightedFKMeasure`. -/
theorem fkClusterMeasure_eq_weightedFKMeasure (p : unitInterval) (q : ℝ) :
    G.fkClusterMeasure p q = weightedFKMeasure (fun e : G.edgeSet ↦ e.1) q (fun _ ↦ (p : ℝ)) := by
  rw [fkClusterMeasure_def, weightedFKMeasure_def, fkClusterWeight_eq_weightedFKWeight]

/-- For $q > 0$ and any $p \in [0, 1]$, `G.fkClusterMeasure p q` is a probability measure. -/
theorem isProbabilityMeasure_fkClusterMeasure (p : unitInterval) {q : ℝ} (hq : 0 < q) :
    IsProbabilityMeasure (G.fkClusterMeasure p q) :=
  G.fkClusterMeasure_eq_weightedFKMeasure p q ▸
    _root_.ProbabilityTheory.isProbabilityMeasure_weightedFKMeasure _ hq (fun _ ↦ p.2)

/-- Typeclass `IsProbabilityMeasure` instance for `G.fkClusterMeasure p q` when `0 < q`. -/
instance instIsProbabilityMeasureFkClusterMeasure (p : unitInterval) (q : ℝ) [Fact (0 < q)] :
    IsProbabilityMeasure (G.fkClusterMeasure p q) :=
  G.isProbabilityMeasure_fkClusterMeasure p Fact.out

@[simp, grind =]
theorem fkClusterMeasure_singleton (p : unitInterval) (q : ℝ) (ω : G.edgeSet → Bool) :
    G.fkClusterMeasure p q {ω} =
      ENNReal.ofReal (G.fkClusterWeight p q ω / G.fkClusterPartition p q) := by
  rw [fkClusterMeasure_def, latticeGibbsMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton ω),
    Set.indicator_singleton, Pi.one_apply, smul_eq_mul, fkClusterPartition_def,
    Pi.single_apply, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =]
theorem fkClusterMeasure_real_singleton (p : unitInterval) {q : ℝ} (hq : 0 < q)
    (ω : G.edgeSet → Bool) :
    (G.fkClusterMeasure p q).real {ω} = G.fkClusterWeight p q ω / G.fkClusterPartition p q := by
  rw [measureReal_def, fkClusterMeasure_singleton]
  exact ENNReal.toReal_ofReal (div_nonneg (G.fkClusterWeight_nonneg p hq.le ω)
    (G.fkClusterPartition_pos p hq).le)

/-- Real-valued probability of an event under `SimpleGraph.fkClusterMeasure`. -/
theorem fkClusterMeasure_real_apply (p : unitInterval) {q : ℝ} (hq : 0 ≤ q)
    (s : Set (G.edgeSet → Bool)) :
    (G.fkClusterMeasure p q).real s =
      (∑ ω, s.indicator (G.fkClusterWeight p q) ω) / G.fkClusterPartition p q :=
  latticeGibbsMeasure_real_apply (G.fkClusterWeight_nonneg p hq) s

/-- Bochner expectation under `SimpleGraph.fkClusterMeasure`. -/
theorem integral_fkClusterMeasure (p : unitInterval) {q : ℝ} (hq : 0 ≤ q)
    (f : (G.edgeSet → Bool) → ℝ) :
    ∫ ω, f ω ∂G.fkClusterMeasure p q =
      (∑ ω, G.fkClusterWeight p q ω * f ω) / G.fkClusterPartition p q :=
  integral_latticeGibbsMeasure (G.fkClusterWeight_nonneg p hq) f

/-- **Bridge to `SimpleGraph.fkMeasure`**: `G.fkClusterMeasure p q = G.fkMeasure q (p / (1 - p))`
for $p < 1$. -/
theorem fkClusterMeasure_eq_fkMeasure {p : unitInterval} (hp : (p : ℝ) < 1) (q : ℝ) :
    G.fkClusterMeasure p q = G.fkMeasure q ((p : ℝ) / (1 - (p : ℝ))) := by
  have hc : (1 - (p : ℝ)) ^ Fintype.card G.edgeSet ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp.ne')
  rw [fkClusterMeasure_def, fkMeasure_eq_latticeGibbsMeasure, latticeGibbsMeasure_def,
    latticeGibbsMeasure_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hsum := G.fkClusterPartition_eq_mul_fkPartition hp q
  rw [fkClusterPartition_def, fkPartition_def] at hsum
  rw [G.fkClusterWeight_eq_mul_fkWeight hp q ω, hsum, mul_div_mul_left _ _ hc]

/-- Converse bridge from `SimpleGraph.fkMeasure q w` to `SimpleGraph.fkClusterMeasure`. -/
theorem fkMeasure_eq_fkClusterMeasure (q : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    G.fkMeasure q w =
      G.fkClusterMeasure ⟨w / (1 + w), div_nonneg hw (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩ q := by
  have h1w : (0 : ℝ) < 1 + w := by linarith
  have hw_eq : (w / (1 + w)) / (1 - w / (1 + w)) = w := by field_simp [h1w.ne']; ring
  rw [G.fkClusterMeasure_eq_fkMeasure ((div_lt_one h1w).mpr (by linarith)) q]; simp [hw_eq]

private lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  have hsum (ρ : Measure α) : ρ s = ∑ x ∈ s.toFinset, ρ {x} := by
    conv_lhs => rw [show s = ⋃ x ∈ s.toFinset, ({x} : Set α) by ext x; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun x _ ↦ measurableSet_singleton x
  rw [hsum μ, hsum ν]; exact Finset.sum_congr rfl fun x _ ↦ h x

/-- **Exact $q = 1$ Bernoulli percolation bridge for all $p \in [0, 1]$**. -/
@[simp]
theorem fkClusterMeasure_one_q_eq_bondMeasure (p : unitInterval) :
    G.fkClusterMeasure p 1 = G.bondMeasure p := by
  refine measure_eq_of_singleton fun ω ↦ ?_
  rw [fkClusterMeasure_singleton, fkClusterPartition_one_q, div_one, fkClusterWeight_one_q,
    bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  have hfac (e : G.edgeSet) : (if ω e then (unitInterval.toNNReal p : ℝ≥0∞)
      else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) =
      ENNReal.ofReal (if ω e then (p : ℝ) else 1 - (p : ℝ)) := by
    cases ω e <;> simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_nnreal_eq,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  simp_rw [hfac]
  exact ENNReal.ofReal_prod_of_nonneg fun e _ ↦ by
    split_ifs <;> [exact p.2.1; exact sub_nonneg.mpr p.2.2]

/-- Endpoint evaluation at $p = 1$: `G.fkClusterMeasure 1 q` concentrates on all-open. -/
@[simp]
theorem fkClusterMeasure_one_p {q : ℝ} (hq : 0 < q) :
    G.fkClusterMeasure 1 q = Measure.dirac (fun _ ↦ true) := by
  refine measure_eq_of_singleton fun ω ↦ ?_
  have hwt (η : G.edgeSet → Bool) : G.fkClusterWeight 1 q η =
      if η = (fun _ ↦ true) then q ^ Nat.card G.ConnectedComponent else 0 := by
    rw [fkClusterWeight_def]; split_ifs with hη
    · subst hη; simp
    · obtain ⟨e₀, he₀⟩ : ∃ e : G.edgeSet, η e = false := by
        by_contra! hall; exact hη (funext fun e ↦ Bool.eq_true_of_not_eq_false (hall e))
      rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀]), zero_mul]
  have hZ : G.fkClusterPartition 1 q = q ^ Nat.card G.ConnectedComponent := by
    rw [fkClusterPartition_def]; simp_rw [hwt]; simp
  rw [fkClusterMeasure_singleton, hwt ω, hZ, Measure.dirac_apply' _ (measurableSet_singleton ω)]
  split_ifs with hω
  · subst hω; simp [hq.ne']
  · simp [Set.indicator_of_notMem (fun h ↦ hω (Set.mem_singleton_iff.mp h).symm)]

/-- **Deletion identity** for `SimpleGraph.fkClusterMeasure` ($p < 1$). -/
theorem fkClusterMeasure_cond_allClosed_eq_delete {p : unitInterval} (hp : (p : ℝ) < 1)
    {q : ℝ} (hq : 0 < q) (S : Finset G.edgeSet) :
    Measure.map (fun (ω : G.edgeSet → Bool) (e : {e : G.edgeSet // e ∉ S}) ↦ ω e.1)
        ((G.fkClusterMeasure p q)[|{ω | ∀ e ∈ S, ω e = false}]) =
      weightedFKMeasure (fun e : {e : G.edgeSet // e ∉ S} ↦ e.1.1) q (fun _ ↦ (p : ℝ)) :=
  G.fkClusterMeasure_eq_weightedFKMeasure p q ▸
    weightedFKMeasure_cond_allClosed_eq_delete _ hq (fun _ ↦ p.2) S (fun _ _ ↦ hp)

/-- **Contraction identity** for `SimpleGraph.fkClusterMeasure` ($0 < p$). -/
theorem fkClusterMeasure_cond_allOpen_eq_contract {p : unitInterval} (hp : 0 < (p : ℝ))
    {q : ℝ} (hq : 0 < q) (S : Finset G.edgeSet) :
    Measure.map (fun (ω : G.edgeSet → Bool) (e : {e : G.edgeSet // e ∉ S}) ↦ ω e.1)
        ((G.fkClusterMeasure p q)[|{ω | ∀ e ∈ S, ω e = true}]) =
      weightedFKMeasure (fun e : {e : G.edgeSet // e ∉ S} ↦ Sym2.map
        (multiOpenGraph (fun e' : G.edgeSet ↦ e'.1)
          (fun e' ↦ decide (e' ∈ S))).connectedComponentMk e.1.1) q (fun _ ↦ (p : ℝ)) :=
  G.fkClusterMeasure_eq_weightedFKMeasure p q ▸
    weightedFKMeasure_cond_allOpen_eq_contract _ hq (fun _ ↦ p.2) S (fun _ _ ↦ hp)

end FKClusterMeasure

/-! ### 2. FKG, Holley, Grimmett's Bernoulli Sandwich, BK, and Russo's Formula -/

section FKGAndHolley

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Holley domination for `SimpleGraph.fkClusterWeight`**. -/
theorem holleyDominates_fkClusterWeight {p₁ p₂ : unitInterval} {q₁ q₂ : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₂ ≤ q₁) (hp : p₁ ≤ p₂) :
    HolleyDominates (G.fkClusterWeight p₁ q₁) (G.fkClusterWeight p₂ q₂) := by
  rw [fkClusterWeight_eq_weightedFKWeight, fkClusterWeight_eq_weightedFKWeight]
  exact holleyDominates_weightedFKWeight _ hq₁ hq₂ hq (fun _ ↦ p₁.2) (fun _ ↦ p₂.2) (fun _ ↦ hp)

/-- **Log-supermodularity of `SimpleGraph.fkClusterWeight`** for $q \ge 1$ and $p \in [0, 1]$. -/
theorem isLogSupermodular_fkClusterWeight (p : unitInterval) {q : ℝ} (hq : 1 ≤ q) :
    IsLogSupermodular (G.fkClusterWeight p q) :=
  G.fkClusterWeight_eq_weightedFKWeight p q ▸ isLogSupermodular_weightedFKWeight _ hq (fun _ ↦ p.2)

variable [DecidableEq V]

/-- **Holley stochastic comparison for `SimpleGraph.fkClusterMeasure`**. -/
theorem holley_integral_fkClusterMeasure {p₁ p₂ : unitInterval} {q₁ q₂ : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 0 < q₂) (hq : q₂ ≤ q₁) (hp : p₁ ≤ p₂)
    {f : (G.edgeSet → Bool) → ℝ} (hf : Monotone f) :
    ∫ ω, f ω ∂G.fkClusterMeasure p₁ q₁ ≤ ∫ ω, f ω ∂G.fkClusterMeasure p₂ q₂ := by
  rw [fkClusterMeasure_eq_weightedFKMeasure, fkClusterMeasure_eq_weightedFKMeasure]
  exact holley_integral_weightedFKMeasure _ hq₁ hq₂ hq (fun _ ↦ p₁.2) (fun _ ↦ p₂.2) (fun _ ↦ hp) hf

private lemma monotone_indicator_one_of_isUpperSet {α : Type*} [Preorder α] {U : Set α}
    (hU : IsUpperSet U) : Monotone (U.indicator (1 : α → ℝ)) := fun x y hxy ↦ by
  by_cases hx : x ∈ U <;> [simp [hx, hU hxy hx]; by_cases hy : y ∈ U <;> simp [hx, hy]]

/-- **Holley stochastic comparison for increasing events** under `SimpleGraph.fkClusterMeasure`. -/
theorem holley_fkClusterMeasure_real_of_isUpperSet {p₁ p₂ : unitInterval} {q₁ q₂ : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 0 < q₂) (hq : q₂ ≤ q₁) (hp : p₁ ≤ p₂)
    {U : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) :
    (G.fkClusterMeasure p₁ q₁).real U ≤ (G.fkClusterMeasure p₂ q₂).real U := by
  have hmU : MeasurableSet U := (measurableSpace_pi_bool_eq_top (ι := G.edgeSet)).symm ▸ trivial
  simpa only [integral_indicator_one hmU] using G.holley_integral_fkClusterMeasure hq₁ hq₂ hq hp
    (monotone_indicator_one_of_isUpperSet hU)

/-- **FKG expectation inequality** for `SimpleGraph.fkClusterMeasure` ($q \ge 1$). -/
theorem fkg_integral_fkClusterMeasure (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {f g : (G.edgeSet → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f ω ∂G.fkClusterMeasure p q) * (∫ ω, g ω ∂G.fkClusterMeasure p q) ≤
      ∫ ω, f ω * g ω ∂G.fkClusterMeasure p q :=
  G.fkClusterMeasure_eq_weightedFKMeasure p q ▸
    fkg_integral_weightedFKMeasure _ hq (fun _ ↦ p.2) hf hg

/-- **FKG positive association for increasing events** under `SimpleGraph.fkClusterMeasure`. -/
theorem fkg_fkClusterMeasure_real_inter_isUpperSet (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {U W : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) (hW : IsUpperSet W) :
    (G.fkClusterMeasure p q).real U * (G.fkClusterMeasure p q).real W ≤
      (G.fkClusterMeasure p q).real (U ∩ W) :=
  G.fkClusterMeasure_eq_weightedFKMeasure p q ▸
    fkg_weightedFKMeasure_real_inter_isUpperSet _ hq (fun _ ↦ p.2) hU hW

/-- `ENNReal` measure version of FKG positive association for `SimpleGraph.fkClusterMeasure`. -/
theorem fkg_fkClusterMeasure_inter_isUpperSet (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {U W : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) (hW : IsUpperSet W) :
    G.fkClusterMeasure p q U * G.fkClusterMeasure p q W ≤ G.fkClusterMeasure p q (U ∩ W) := by
  have _ : IsProbabilityMeasure (G.fkClusterMeasure p q) :=
    G.isProbabilityMeasure_fkClusterMeasure p (zero_lt_one.trans_le hq)
  have hreal := G.fkg_fkClusterMeasure_real_inter_isUpperSet p hq hU hW
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at hreal
  exact (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _)).mp hreal

end FKGAndHolley

section GrimmettSandwich

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower Bernoulli comparison parameter $p_{\mathrm{low}}(p, q) = p / (p + q(1 - p))$. -/
@[expose] noncomputable def fkLowerBernoulliParam (p : unitInterval) (q : ℝ)
    (hq : 1 ≤ q) : unitInterval :=
  ⟨(p : ℝ) / ((p : ℝ) + q * (1 - (p : ℝ))), by
    have h1mp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hden : 1 ≤ (p : ℝ) + q * (1 - (p : ℝ)) := by nlinarith
    exact ⟨div_nonneg p.2.1 (zero_le_one.trans hden),
      (div_le_one (zero_lt_one.trans_le hden)).mpr (by nlinarith)⟩⟩

/-- Definitional unfolding of `SimpleGraph.fkLowerBernoulliParam`. -/
theorem fkLowerBernoulliParam_def (p : unitInterval) (q : ℝ) (hq : 1 ≤ q) :
    fkLowerBernoulliParam p q hq =
      ⟨(p : ℝ) / ((p : ℝ) + q * (1 - (p : ℝ))), (fkLowerBernoulliParam p q hq).2⟩ := rfl

@[simp, grind =]
theorem coe_fkLowerBernoulliParam (p : unitInterval) (q : ℝ) (hq : 1 ≤ q) :
    (fkLowerBernoulliParam p q hq : ℝ) = (p : ℝ) / ((p : ℝ) + q * (1 - (p : ℝ))) := rfl

@[simp, grind =]
theorem fkLowerBernoulliParam_one_q (p : unitInterval) :
    fkLowerBernoulliParam p 1 le_rfl = p := by ext; simp

theorem fkLowerBernoulliParam_le (p : unitInterval) {q : ℝ} (hq : 1 ≤ q) :
    fkLowerBernoulliParam p q hq ≤ p := div_le_self p.2.1 (by nlinarith [sub_nonneg.mpr p.2.2])

private lemma openComponentCount_le_add_card_of_le {W E : Type*} [Finite W]
    (ends : E → Sym2 W) (T : Finset E) :
    ∀ η₁ η₂ : E → Bool, η₁ ≤ η₂ → (∀ e, η₁ e = false → η₂ e = true → e ∈ T) →
      multiComponentCount ends η₁ ≤ multiComponentCount ends η₂ + T.card := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro η₁ η₂ hle hT; suffices heq : η₁ = η₂ by subst heq; simp
    ext e; cases h1 : η₁ e <;> cases h2 : η₂ e <;>
      first | rfl | exact absurd (hT e h1 h2) (Finset.notMem_empty e) |
        exact absurd (hle e) (by simp [h1, h2])
  | @insert e₀ T he₀ ih =>
    intro η₁ η₂ hle hT; let η₁' : E → Bool := setCoord η₁ e₀ (η₂ e₀)
    have hle' : η₁' ≤ η₂ := fun e ↦ by
      by_cases he : e = e₀ <;> simp [η₁', he, setCoord_of_ne, hle e]
    have hT' : ∀ e, η₁' e = false → η₂ e = true → e ∈ T := fun e h1 h2 ↦ by
      have hne : e ≠ e₀ := by rintro rfl; simp [η₁', h2] at h1
      exact Finset.mem_of_mem_insert_of_ne
        (hT e (by simpa [η₁', setCoord_of_ne _ _ hne] using h1) h2) hne
    have hih := ih η₁' η₂ hle' hT'; rw [Finset.card_insert_of_notMem he₀]
    by_cases heq : η₁ e₀ = η₂ e₀
    · rw [show η₁' = η₁ by ext e; by_cases he : e = e₀ <;> simp [η₁', he, heq, setCoord_of_ne]]
        at hih; omega
    · cases h1 : η₁ e₀ <;> cases h2 : η₂ e₀
      · exact (heq (h1.trans h2.symm)).elim
      · have hstep := multiComponentCount_setCoord_false_le_true_add_one ends η₁ e₀
        rw [show setCoord η₁ e₀ false = η₁ by
            ext e; by_cases he : e = e₀ <;> simp [he, h1, setCoord_of_ne],
          show setCoord η₁ e₀ true = η₁' by simp [η₁', h2]] at hstep; omega
      · exact absurd (hle e₀) (by simp [h1, h2])
      · exact (heq (h1.trans h2.symm)).elim

/-- **Holley domination for Grimmett's lower Bernoulli comparison**. -/
theorem holleyDominates_bondWeight_fkClusterWeight (p : unitInterval) {q : ℝ} (hq : 1 ≤ q) :
    HolleyDominates (G.fkClusterWeight (fkLowerBernoulliParam p q hq) 1)
      (G.fkClusterWeight p q) := by
  classical
  have hq_nn : 0 ≤ q := zero_le_one.trans hq; set pL := fkLowerBernoulliParam p q hq
  refine ⟨G.fkClusterWeight_nonneg pL zero_le_one, G.fkClusterWeight_nonneg p hq_nn, fun ω ω' ↦ ?_⟩
  simp only [fkClusterWeight_def, one_pow, mul_one]
  set S : Finset G.edgeSet := Finset.univ.filter fun e ↦ ω e = true ∧ ω' e = false
  have hk_diff : G.openComponentCount ω' ≤ G.openComponentCount (ω ⊔ ω') + S.card := by
    simp only [← multiComponentCount_edgeSet_eq_openComponentCount]
    refine openComponentCount_le_add_card_of_le _ S ω' (ω ⊔ ω') le_sup_right fun e h1 h2 ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h1, and_true]
    cases hω : ω e <;> simp_all
  have hq_ineq : q ^ G.openComponentCount ω' ≤ q ^ G.openComponentCount (ω ⊔ ω') * q ^ S.card := by
    by_cases hle_k : G.openComponentCount (ω ⊔ ω') ≤ G.openComponentCount ω'
    · rw [show G.openComponentCount ω' = G.openComponentCount (ω ⊔ ω') +
        (G.openComponentCount ω' - G.openComponentCount (ω ⊔ ω')) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (Nat.sub_le_of_le_add (hk_diff.trans_eq (add_comm _ _))))
        (pow_nonneg hq_nn _)
    · exact (pow_le_pow_right₀ hq (by omega)).trans
        (le_mul_of_one_le_right (pow_nonneg hq_nn _) (one_le_pow₀ hq))
  have h1mp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hden : 1 ≤ (p : ℝ) + q * (1 - (p : ℝ)) := by nlinarith
  have h1mpL : 1 - (pL : ℝ) = q * (1 - (p : ℝ)) / ((p : ℝ) + q * (1 - (p : ℝ))) := by
    simp only [pL, coe_fkLowerBernoulliParam]; field_simp [(zero_lt_one.trans_le hden).ne']; ring
  let lhsE : G.edgeSet → ℝ := fun e ↦
    (if ω e then (pL : ℝ) else 1 - (pL : ℝ)) * (if ω' e then (p : ℝ) else 1 - (p : ℝ))
  let rhsE : G.edgeSet → ℝ := fun e ↦
    (if (ω ⊔ ω') e then (p : ℝ) else 1 - (p : ℝ)) *
      (if (ω ⊓ ω') e then (pL : ℝ) else 1 - (pL : ℝ))
  have hrhs_eq : ∀ e : G.edgeSet, rhsE e = (if e ∈ S then q else 1) * lhsE e := fun e ↦ by
    cases h1 : ω e <;> cases h2 : ω' e <;> simp only [lhsE, rhsE, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Pi.sup_apply, Pi.inf_apply, h1, h2] <;> try (simp; ring; done)
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (true ⊔ false : Bool) = true from rfl, show (true ⊓ false : Bool) = false from rfl]
    simp only [↓reduceIte, Bool.false_eq_true, h1mpL]
    dsimp only [pL]; rw [coe_fkLowerBernoulliParam]; field_simp [(zero_lt_one.trans_le hden).ne']
  have hprod_eq : (∏ e : G.edgeSet, rhsE e) = q ^ S.card * ∏ e : G.edgeSet, lhsE e := by
    rw [Finset.prod_congr rfl fun e _ ↦ hrhs_eq e, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hlhs_prod_nn : 0 ≤ ∏ e : G.edgeSet, lhsE e := Finset.prod_nonneg fun e _ ↦ mul_nonneg
    (by cases ω e <;> [exact sub_nonneg.mpr pL.2.2; exact pL.2.1])
    (by cases ω' e <;> [exact sub_nonneg.mpr p.2.2; exact p.2.1])
  rw [show (∏ e : G.edgeSet, if ω e then (pL : ℝ) else 1 - (pL : ℝ)) *
      ((∏ e : G.edgeSet, if ω' e then (p : ℝ) else 1 - (p : ℝ)) * q ^ G.openComponentCount ω') =
      (∏ e : G.edgeSet, lhsE e) * q ^ G.openComponentCount ω' by
      rw [← mul_assoc, Finset.prod_mul_distrib],
    show ((∏ e : G.edgeSet, if (ω ⊔ ω') e then (p : ℝ) else 1 - (p : ℝ)) *
        q ^ G.openComponentCount (ω ⊔ ω')) *
      (∏ e : G.edgeSet, if (ω ⊓ ω') e then (pL : ℝ) else 1 - (pL : ℝ)) =
      (∏ e : G.edgeSet, lhsE e) * (q ^ G.openComponentCount (ω ⊔ ω') * q ^ S.card) by
      rw [mul_right_comm, ← Finset.prod_mul_distrib,
        show (∏ e : G.edgeSet, rhsE e) = _ from hprod_eq]; ring]
  exact mul_le_mul_of_nonneg_left hq_ineq hlhs_prod_nn

variable [DecidableEq V]

/-- **Grimmett's Bernoulli Sandwich for expectations** ($q \ge 1$). -/
theorem grimmett_bernoulli_sandwich_integral (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {f : (G.edgeSet → Bool) → ℝ} (hf : Monotone f) :
    ∫ ω, f ω ∂G.bondMeasure (fkLowerBernoulliParam p q hq) ≤
        ∫ ω, f ω ∂G.fkClusterMeasure p q ∧
      ∫ ω, f ω ∂G.fkClusterMeasure p q ≤ ∫ ω, f ω ∂G.bondMeasure p := by
  rw [← G.fkClusterMeasure_one_q_eq_bondMeasure (fkLowerBernoulliParam p q hq),
    ← G.fkClusterMeasure_one_q_eq_bondMeasure p]
  refine ⟨holley_integral_latticeGibbsMeasure (G.holleyDominates_bondWeight_fkClusterWeight p hq)
    (G.fkClusterPartition_pos _ zero_lt_one) (G.fkClusterPartition_pos p (zero_lt_one.trans_le hq))
    hf, G.holley_integral_fkClusterMeasure hq zero_lt_one hq le_rfl hf⟩

/-- **Grimmett's Bernoulli Sandwich for increasing events** ($q \ge 1$). -/
theorem grimmett_bernoulli_sandwich_real_of_isUpperSet (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {U : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) :
    (G.bondMeasure (fkLowerBernoulliParam p q hq)).real U ≤ (G.fkClusterMeasure p q).real U ∧
      (G.fkClusterMeasure p q).real U ≤ (G.bondMeasure p).real U := by
  have hmU : MeasurableSet U := (measurableSpace_pi_bool_eq_top (ι := G.edgeSet)).symm ▸ trivial
  simpa only [integral_indicator_one hmU] using
    G.grimmett_bernoulli_sandwich_integral p hq (monotone_indicator_one_of_isUpperSet hU)

/-- `ENNReal` measure version of Grimmett's Bernoulli sandwich for increasing events. -/
theorem grimmett_bernoulli_sandwich_of_isUpperSet (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {U : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) :
    G.bondMeasure (fkLowerBernoulliParam p q hq) U ≤ G.fkClusterMeasure p q U ∧
      G.fkClusterMeasure p q U ≤ G.bondMeasure p U := by
  have _ : IsProbabilityMeasure (G.fkClusterMeasure p q) :=
    G.isProbabilityMeasure_fkClusterMeasure p (zero_lt_one.trans_le hq)
  obtain ⟨h1, h2⟩ := G.grimmett_bernoulli_sandwich_real_of_isUpperSet p hq hU
  simp only [measureReal_def] at h1 h2
  exact ⟨(ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h1,
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h2⟩

end GrimmettSandwich

section UnifiedBKAndRusso

variable {V : Type*} (G : SimpleGraph V)

/-- **Bernoulli van den Berg–Kesten (BK) inequality** (real probability form). -/
theorem bondMeasure_real_disjointOccur_le [Finite G.edgeSet] (p : unitInterval)
    {A B : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (G.bondMeasure p).real (disjointOccur A B) ≤
      (G.bondMeasure p).real A * (G.bondMeasure p).real B :=
  G.bondMeasure_def p ▸ bernoulliHomMeasure_real_disjointOccur_le p hA hB

/-- **Bernoulli van den Berg–Kesten (BK) inequality** (`ENNReal` measure form). -/
theorem bondMeasure_disjointOccur_le [Finite G.edgeSet] (p : unitInterval)
    {A B : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    G.bondMeasure p (disjointOccur A B) ≤ G.bondMeasure p A * G.bondMeasure p B :=
  G.bondMeasure_def p ▸ bernoulliHomMeasure_disjointOccur_le p hA hB

/-- **Multi-event Bernoulli BK inequality** for finite families of increasing events. -/
theorem bondMeasure_real_disjointOccurFin_le [Finite G.edgeSet] (p : unitInterval) {m : ℕ}
    {A : Fin m → Set (G.edgeSet → Bool)} (hA : ∀ r, IsUpperSet (A r)) :
    (G.bondMeasure p).real (disjointOccurFin m A) ≤
      ∏ r : Fin m, (G.bondMeasure p).real (A r) :=
  G.bondMeasure_def p ▸ bernoulliHomMeasure_real_disjointOccurFin_le p hA

/-- **Bernoulli Russo's pivotal formula** (`HasDerivAt` form on $(0, 1)$). -/
theorem hasDerivAt_bondMeasure_real_of_isUpperSet [Fintype G.edgeSet] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {A : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) :
    HasDerivAt (fun s : ℝ ↦ (G.bondMeasure (Set.projIcc 0 1 zero_le_one s)).real A)
      (totalInfluence (fun _ : G.edgeSet ↦ ⟨p, hp.1.le, hp.2.le⟩) A) p := by
  let p₀ : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
  have hd := (hasDerivAt_multilinearExt_const_of_isUpperSet hA p₀).congr_deriv
    (Finset.sum_congr rfl fun e _ ↦ (coordInfluence_def _ A e).symm)
  refine hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp)
    fun s hs ↦ ?_)
  rw [Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩, bondMeasure_def,
    ← multilinearExt_const_coe_eq_bernoulliHomMeasure_real]

/-- **Bernoulli Russo's pivotal formula** (`deriv` form on $(0, 1)$). -/
theorem deriv_bondMeasure_real_eq_totalInfluence_of_isUpperSet [Fintype G.edgeSet] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {A : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) :
    deriv (fun s : ℝ ↦ (G.bondMeasure (Set.projIcc 0 1 zero_le_one s)).real A) p =
      totalInfluence (fun _ : G.edgeSet ↦ ⟨p, hp.1.le, hp.2.le⟩) A :=
  (G.hasDerivAt_bondMeasure_real_of_isUpperSet hp hA).deriv

/-- **Integral Russo formula** for finite bond percolation. -/
theorem bondMeasure_real_sub_eq_integral_pivotalSet [Fintype G.edgeSet]
    {A : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) (p₁ p₂ : unitInterval) :
    (G.bondMeasure p₂).real A - (G.bondMeasure p₁).real A =
      ∫ t in (p₁ : ℝ)..(p₂ : ℝ),
        ∑ e : G.edgeSet, (G.bondMeasure (Set.projIcc 0 1 zero_le_one t)).real (pivotalSet A e) := by
  rw [bondMeasure_def, bondMeasure_def, bernoulliHomMeasure_real_sub_eq_integral_pivotalSet hA]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := (Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht)).elim
    (fun h ↦ ⟨p₁.2.1.trans h.1, h.2.trans p₂.2.2⟩) (fun h ↦ ⟨p₂.2.1.trans h.1, h.2.trans p₁.2.2⟩)
  simp only [Set.projIcc_of_mem zero_le_one ht_icc, bondMeasure_def]

end UnifiedBKAndRusso

section FKRussoFormula

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def fkRawWeight (s q : ℝ) (ω : G.edgeSet → Bool) : ℝ :=
  s ^ G.openEdgeCount ω * (1 - s) ^ (Fintype.card G.edgeSet - G.openEdgeCount ω) *
    q ^ G.openComponentCount ω

private lemma fkRawWeight_eq_fkClusterWeight (p : unitInterval) (q : ℝ) (ω : G.edgeSet → Bool) :
    G.fkRawWeight (p : ℝ) q ω = G.fkClusterWeight p q ω := by
  rw [fkRawWeight, fkClusterWeight_def, prod_ite_eq_pow_mul_pow]

private lemma hasDerivAt_fkRawWeight {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (q : ℝ)
    (ω : G.edgeSet → Bool) :
    HasDerivAt (fun s : ℝ ↦ G.fkRawWeight s q ω)
      ((((G.openEdgeCount ω : ℝ) - (Fintype.card G.edgeSet : ℝ) * p) / (p * (1 - p))) *
        G.fkRawWeight p q ω) p := by
  set o := G.openEdgeCount ω; set m := Fintype.card G.edgeSet
  have ho : o ≤ m := G.openEdgeCount_le_card_edgeSet ω
  have hf2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m - o))
      (((m - o : ℕ) : ℝ) * (1 - p) ^ (m - o - 1) * (-1)) p :=
    (hasDerivAt_pow (m - o) (1 - p)).comp p ((hasDerivAt_id p).const_sub (1 : ℝ))
  have hterm1 : (o : ℝ) * p ^ (o - 1) = ((o : ℝ) / p) * p ^ o := by
    cases o with | zero => simp | succ k => simp only [Nat.add_sub_cancel, pow_succ']; field_simp
  have hterm2 : ((m - o : ℕ) : ℝ) * (1 - p) ^ (m - o - 1) =
      (((m : ℝ) - (o : ℝ)) / (1 - p)) * (1 - p) ^ (m - o) := by
    rw [Nat.cast_sub ho]; cases hmo : m - o with
    | zero => rw [show (m : ℝ) - (o : ℝ) = 0 from by rw [show m = o by omega, sub_self]]; simp
    | succ k => simp only [Nat.add_sub_cancel, pow_succ']; field_simp
  refine (((hasDerivAt_pow o p).mul hf2).mul_const (q ^ G.openComponentCount ω)).congr_deriv ?_
  dsimp only [fkRawWeight]; rw [hterm1, hterm2]; field_simp [hp0, hp1]; ring

variable [DecidableEq V]

/-- Covariance of two observables under `SimpleGraph.fkClusterMeasure p q`. -/
@[expose] noncomputable def fkClusterCov (p : unitInterval) (q : ℝ)
    (f g : (G.edgeSet → Bool) → ℝ) : ℝ :=
  (∫ ω, f ω * g ω ∂G.fkClusterMeasure p q) -
    (∫ ω, f ω ∂G.fkClusterMeasure p q) * (∫ ω, g ω ∂G.fkClusterMeasure p q)

/-- Definitional unfolding of `SimpleGraph.fkClusterCov`. -/
theorem fkClusterCov_def (p : unitInterval) (q : ℝ) (f g : (G.edgeSet → Bool) → ℝ) :
    G.fkClusterCov p q f g =
      (∫ ω, f ω * g ω ∂G.fkClusterMeasure p q) -
        (∫ ω, f ω ∂G.fkClusterMeasure p q) * (∫ ω, g ω ∂G.fkClusterMeasure p q) := rfl

/-- Centered product identity for `SimpleGraph.fkClusterCov` when $q > 0$. -/
theorem fkClusterCov_eq_integral_centered (p : unitInterval) {q : ℝ} (hq : 0 < q)
    (f g : (G.edgeSet → Bool) → ℝ) :
    G.fkClusterCov p q f g =
      ∫ ω, (f ω - ∫ x, f x ∂G.fkClusterMeasure p q) *
        (g ω - ∫ x, g x ∂G.fkClusterMeasure p q) ∂G.fkClusterMeasure p q := by
  have _ : IsProbabilityMeasure (G.fkClusterMeasure p q) :=
    G.isProbabilityMeasure_fkClusterMeasure p hq
  set μ := G.fkClusterMeasure p q; set mf := ∫ x, f x ∂μ; set mg := ∫ x, g x ∂μ
  have h12 : Integrable (fun ω ↦ f ω * g ω - f ω * mg) μ :=
    Integrable.of_finite.sub Integrable.of_finite
  have h123 : Integrable (fun ω ↦ f ω * g ω - f ω * mg - mf * g ω) μ :=
    h12.sub Integrable.of_finite
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      show (f ω - mf) * (g ω - mg) = f ω * g ω - f ω * mg - mf * g ω + mf * mg by ring),
    integral_add h123 Integrable.of_finite, integral_sub h12 Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const, integral_const_mul,
    show (∫ _ : G.edgeSet → Bool, mf * mg ∂μ) = mf * mg from by simp, fkClusterCov_def]; ring

/-- Nonnegativity of `SimpleGraph.fkClusterCov` for monotone observables when $q \ge 1$. -/
theorem fkClusterCov_nonneg_of_monotone (p : unitInterval) {q : ℝ} (hq : 1 ≤ q)
    {f g : (G.edgeSet → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ G.fkClusterCov p q f g :=
  sub_nonneg.mpr (G.fkg_integral_fkClusterMeasure p hq hf hg)

/-- **FK Random-Cluster Russo's Formula** (expectation form). -/
theorem hasDerivAt_integral_fkClusterMeasure {q : ℝ} (hq : 0 < q) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : (G.edgeSet → Bool) → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, f ω ∂G.fkClusterMeasure (Set.projIcc 0 1 zero_le_one s) q)
      ((p * (1 - p))⁻¹ *
        G.fkClusterCov ⟨p, hp.1.le, hp.2.le⟩ q f (fun ω ↦ (G.openEdgeCount ω : ℝ))) p := by
  let p₀ : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
  have hp0 : p ≠ 0 := hp.1.ne'; have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  let D : (G.edgeSet → Bool) → ℝ := fun ω ↦
    ((G.openEdgeCount ω : ℝ) - (Fintype.card G.edgeSet : ℝ) * p) / (p * (1 - p))
  have hN : HasDerivAt (fun s : ℝ ↦ ∑ ω, G.fkRawWeight s q ω * f ω)
      (∑ ω, D ω * G.fkRawWeight p q ω * f ω) p := by
    convert HasDerivAt.sum fun ω (_ : ω ∈ Finset.univ) ↦
      (G.hasDerivAt_fkRawWeight hp0 hp1 q ω).mul_const (f ω); simp
  have hZ : HasDerivAt (fun s : ℝ ↦ ∑ ω, G.fkRawWeight s q ω)
      (∑ ω, D ω * G.fkRawWeight p q ω) p := by
    convert HasDerivAt.sum fun ω (_ : ω ∈ Finset.univ) ↦ G.hasDerivAt_fkRawWeight hp0 hp1 q ω
    simp
  have hZ_eq : (∑ ω, G.fkRawWeight p q ω) = G.fkClusterPartition p₀ q :=
    Finset.sum_congr rfl fun ω _ ↦ G.fkRawWeight_eq_fkClusterWeight p₀ q ω
  have hZ_pos : 0 < ∑ ω, G.fkRawWeight p q ω := hZ_eq ▸ G.fkClusterPartition_pos p₀ hq
  have hQ := hN.div hZ hZ_pos.ne'
  have hderiv_eq :
      ((∑ ω, D ω * G.fkRawWeight p q ω * f ω) * (∑ ω, G.fkRawWeight p q ω) -
        (∑ ω, G.fkRawWeight p q ω * f ω) * (∑ ω, D ω * G.fkRawWeight p q ω)) /
          (∑ ω, G.fkRawWeight p q ω) ^ 2 =
        (p * (1 - p))⁻¹ * G.fkClusterCov p₀ q f (fun ω ↦ (G.openEdgeCount ω : ℝ)) := by
    let Z : ℝ := ∑ ω, G.fkRawWeight p q ω; let m : ℝ := (Fintype.card G.edgeSet : ℝ)
    let o : (G.edgeSet → Bool) → ℝ := fun ω ↦ (G.openEdgeCount ω : ℝ)
    have hD_sum (g : (G.edgeSet → Bool) → ℝ) :
        (∑ ω, D ω * G.fkRawWeight p q ω * g ω) = (p * (1 - p))⁻¹ *
          ((∑ ω, G.fkRawWeight p q ω * (g ω * o ω)) -
            m * p * (∑ ω, G.fkRawWeight p q ω * g ω)) := by
      rw [Finset.mul_sum Finset.univ _ (m * p), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_; dsimp only [D, o, m]; field_simp [hp0, hp1]
    have hD2 : (∑ ω, D ω * G.fkRawWeight p q ω) =
        (p * (1 - p))⁻¹ * ((∑ ω, G.fkRawWeight p q ω * o ω) - m * p * Z) := by
      simpa using hD_sum (fun _ ↦ 1)
    have hsum_w (g : (G.edgeSet → Bool) → ℝ) :
        (∑ ω, G.fkClusterWeight p₀ q ω * g ω) = ∑ ω, G.fkRawWeight p q ω * g ω :=
      Finset.sum_congr rfl fun ω _ ↦ by rw [← G.fkRawWeight_eq_fkClusterWeight p₀ q ω]
    change ((∑ ω, D ω * G.fkRawWeight p q ω * f ω) * Z -
        (∑ ω, G.fkRawWeight p q ω * f ω) * (∑ ω, D ω * G.fkRawWeight p q ω)) / Z ^ 2 =
      (p * (1 - p))⁻¹ * G.fkClusterCov p₀ q f o
    rw [hD_sum f, hD2, fkClusterCov_def]; simp_rw [G.integral_fkClusterMeasure p₀ hq.le, hsum_w]
    rw [← hZ_eq]; have hZ_ne : Z ≠ 0 := hZ_pos.ne'; field_simp [hZ_ne]; ring
  rw [hderiv_eq] at hQ
  refine hQ.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp)
    fun s hs ↦ ?_)
  have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩; set qs : unitInterval := ⟨s, hs_icc⟩
  rw [Set.projIcc_of_mem zero_le_one hs_icc, G.integral_fkClusterMeasure qs hq.le f]; congr 1
  · exact Finset.sum_congr rfl fun ω _ ↦ by rw [← G.fkRawWeight_eq_fkClusterWeight qs q ω]
  · exact Finset.sum_congr rfl fun ω _ ↦ (G.fkRawWeight_eq_fkClusterWeight qs q ω).symm

/-- **FK Random-Cluster Russo's Formula** (event probability form). -/
theorem hasDerivAt_fkClusterMeasure_real {q : ℝ} (hq : 0 < q) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (A : Set (G.edgeSet → Bool)) :
    HasDerivAt (fun s : ℝ ↦ (G.fkClusterMeasure (Set.projIcc 0 1 zero_le_one s) q).real A)
      ((p * (1 - p))⁻¹ * G.fkClusterCov ⟨p, hp.1.le, hp.2.le⟩ q (A.indicator 1)
        (fun ω ↦ (G.openEdgeCount ω : ℝ))) p := by
  have hmA : MeasurableSet A := (measurableSpace_pi_bool_eq_top (ι := G.edgeSet)).symm ▸ trivial
  simpa only [integral_indicator_one hmA] using
    G.hasDerivAt_integral_fkClusterMeasure hq hp (A.indicator 1)

/-- **Monotonicity of FK event probabilities for $q \ge 1$**. -/
theorem deriv_fkClusterMeasure_real_nonneg_of_isUpperSet {q : ℝ} (hq : 1 ≤ q) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {A : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) :
    0 ≤ deriv (fun s : ℝ ↦ (G.fkClusterMeasure (Set.projIcc 0 1 zero_le_one s) q).real A) p := by
  rw [(G.hasDerivAt_fkClusterMeasure_real (zero_lt_one.trans_le hq) hp A).deriv]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)))
    (G.fkClusterCov_nonneg_of_monotone ⟨p, hp.1.le, hp.2.le⟩ hq
      (monotone_indicator_one_of_isUpperSet hA)
      fun _ _ h ↦ Nat.cast_le.mpr (G.openEdgeCount_mono h))

/-- Equivalence between total pivotal influence and normalized covariance with `openEdgeCount`. -/
theorem totalInfluence_eq_inv_mul_cov_bondMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (G.edgeSet → Bool)} (hA : IsUpperSet A) :
    totalInfluence (fun _ : G.edgeSet ↦ ⟨p, hp.1.le, hp.2.le⟩) A =
      (p * (1 - p))⁻¹ * G.fkClusterCov ⟨p, hp.1.le, hp.2.le⟩ 1 (A.indicator 1)
        (fun ω ↦ (G.openEdgeCount ω : ℝ)) := by
  have hd1 := G.hasDerivAt_bondMeasure_real_of_isUpperSet hp hA
  have hd2 := G.hasDerivAt_fkClusterMeasure_real zero_lt_one hp A
  simp only [fkClusterMeasure_one_q_eq_bondMeasure] at hd2; exact hd1.unique hd2

end FKRussoFormula

/-! ### 3. Duminil-Copin–Tassion Sharpness & Exponential Subcritical Decay on $\mathbb{Z}^d$ -/

section IntLatticeSharpness

/-- `SimpleGraph.intLatticeGraph d` is vertex-transitive via `intLatticeTranslateIso`. -/
theorem intLatticeGraph_isVertexTransitive (d : ℕ) : (intLatticeGraph d).IsVertexTransitive :=
  fun u v ↦ ⟨intLatticeTranslateIso (v - u), by simp [intLatticeTranslateIso_apply]⟩

/-- `SimpleGraph.intLatticeGraph d` is quasi-transitive for every dimension $d \in \mathbb{N}$. -/
theorem intLatticeGraph_isQuasiTransitive (d : ℕ) : (intLatticeGraph d).IsQuasiTransitive :=
  (intLatticeGraph_isVertexTransitive d).isQuasiTransitive

/-- `SimpleGraph.intLatticeGraph d` is connected for every dimension $d \in \mathbb{N}$. -/
theorem intLatticeGraph_connected (d : ℕ) : (intLatticeGraph d).Connected :=
    connected_intLatticeGraph d

/-- Non-triviality of the bond percolation critical probability on $\mathbb{Z}^d$ ($d \ge 2$). -/
theorem intLatticeGraph_bondCritProb_nontrivial {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    0 < (1 : ℝ) / (2 * (d : ℝ) - 1) ∧
      (1 : ℝ) / (2 * (d : ℝ) - 1) ≤ (intLatticeGraph d).bondCritProb x ∧
      (intLatticeGraph d).bondCritProb x ≤ 7 / 8 ∧ (7 : ℝ) / 8 < 1 :=
  broadbent_hammersley_bondCritProb_bounds hd x

/-- **Subcritical exponential decay of two-point connectivity on $\mathbb{Z}^d$**. -/
theorem exists_subcritical_bondTwoPoint_exp_decay_intLatticeGraph (d : ℕ) {p : unitInterval}
    (hp : (p : ℝ) < (intLatticeGraph d).bondCritProb 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Fin d → ℤ,
      (intLatticeGraph d).bondTwoPoint p x y ≤ Real.exp (-c * ((intLatticeGraph d).dist x y : ℝ)) :=
  exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive (intLatticeGraph d)
    (connected_intLatticeGraph d) (intLatticeGraph_isQuasiTransitive d) 0 hp

private lemma bondReachSetEvent_subset_edist_of_le_intLInfDist {d : ℕ} (x : Fin d → ℤ) (r : ℕ)
    {T : Set (Fin d → ℤ)} (hT : ∀ y ∈ T, r ≤ intLInfDist x y) :
    (intLatticeGraph d).bondReachSetEvent x T ⊆
      (intLatticeGraph d).bondReachSetEvent x
        {y : Fin d → ℤ | (r : ℕ∞) ≤ (intLatticeGraph d).edist x y} := by
  rintro ω ⟨y, hy, hreach⟩; refine ⟨y, ?_, hreach⟩
  change (r : ℕ∞) ≤ (intLatticeGraph d).edist x y
  rw [← (connected_intLatticeGraph d x y).coe_dist_eq_edist, intLatticeGraph_dist_eq_intL1Dist]
  exact Nat.cast_le.mpr ((hT y hy).trans (intLInfDist_le_intL1Dist x y))

/-- **Subcritical exponential decay of $\ell_\infty$-box boundary connection probabilities**. -/
theorem exists_subcritical_boxBoundary_exp_decay_intLatticeGraph (d : ℕ) {p : unitInterval}
    (hp : (p : ℝ) < (intLatticeGraph d).bondCritProb 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin d → ℤ) (r : ℕ),
      ((intLatticeGraph d).bondMeasure p).real
          ((intLatticeGraph d).bondReachSetEvent x (intLInfSphere x r : Set (Fin d → ℤ))) ≤
        Real.exp (-c * (r : ℝ)) := by
  obtain ⟨c, hc, hdec⟩ := exists_subcritical_exp_decay_of_isQuasiTransitive
    (intLatticeGraph d) (connected_intLatticeGraph d) (intLatticeGraph_isQuasiTransitive d) 0 hp
  exact ⟨c, hc, fun x r ↦ (measureReal_mono (bondReachSetEvent_subset_edist_of_le_intLInfDist x r
    fun y hy ↦ (mem_intLInfSphere.mp (Finset.mem_coe.mp hy)).ge)).trans (hdec x r)⟩

/-- **Subcritical exponential decay of outside-box connection probabilities on $\mathbb{Z}^d$**. -/
theorem exists_subcritical_outsideBox_exp_decay_intLatticeGraph (d : ℕ) {p : unitInterval}
    (hp : (p : ℝ) < (intLatticeGraph d).bondCritProb 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin d → ℤ) (r : ℕ),
      ((intLatticeGraph d).bondMeasure p).real
          ((intLatticeGraph d).bondReachSetEvent x (intLInfBall x r : Set (Fin d → ℤ))ᶜ) ≤
        Real.exp (-c * (r : ℝ)) := by
  obtain ⟨c, hc, hdec⟩ := exists_subcritical_exp_decay_of_isQuasiTransitive
    (intLatticeGraph d) (connected_intLatticeGraph d) (intLatticeGraph_isQuasiTransitive d) 0 hp
  exact ⟨c, hc, fun x r ↦ (measureReal_mono (bondReachSetEvent_subset_edist_of_le_intLInfDist x r
    fun y hy ↦ (Nat.lt_of_not_ge (by simpa [mem_intLInfBall] using hy)).le)).trans (hdec x r)⟩

private lemma one_le_dctPhi_of_bondCritProb_lt {d : ℕ} {q : unitInterval}
    (hq : (intLatticeGraph d).bondCritProb 0 < (q : ℝ)) (S : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∈ S) : 1 ≤ dctPhi d q S := by
  by_contra! hlt; let L : ℕ := S.sup intL1Norm + 1
  have hS : ∀ x ∈ S, intL1Norm x < L := fun x hx ↦ Nat.lt_succ_of_le (Finset.le_sup hx)
  have hle_pow : ∀ k : ℕ, (intLatticeGraph d).bondTheta q 0 ≤ (dctPhi d q S) ^ k := fun k ↦ by
    have hsub : (intLatticeGraph d).bondInfClusterEvent 0 ⊆
        (intLatticeGraph d).bondReachSetEvent 0 {z : Fin d → ℤ | k * L ≤ intL1Norm z} := by
      intro ω hinf; by_contra hnot
      simp only [Set.mem_ofPred_eq, mem_bondReachSetEvent, not_exists, not_and] at hnot
      refine hinf ((intL1Ball (0 : Fin d → ℤ) (k * L)).finite_toSet.subset fun z hz ↦ ?_)
      rw [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
      by_contra! hgt; exact hnot z hgt.le hz
    exact (bondTheta_def (intLatticeGraph d) q 0 ▸ measureReal_mono hsub).trans
      (bondMeasure_real_intLatticeGraph_reachOutside_le_dctPhi_pow d q S h0 hS k)
  have htheta_eq : (intLatticeGraph d).bondTheta q 0 = 0 := le_antisymm (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (dctPhi_nonneg d q S) hlt)
    (Filter.Eventually.of_forall hle_pow)) measureReal_nonneg
  have hle_pc :=
    le_csSup ((intLatticeGraph d).bddAbove_image_bondTheta_eq_zero 0) ⟨q, htheta_eq, rfl⟩
  rw [bondCritProb_def] at hq; linarith

/-- **Duminil-Copin–Tassion Quantitative Supercritical Mean-Field Lower Bound** on
$\mathbb{Z}^d$. -/
theorem sub_div_one_sub_critProb_le_bondTheta_intLatticeGraph {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ((p : ℝ) - (intLatticeGraph d).bondCritProb 0) /
        (1 - (intLatticeGraph d).bondCritProb 0) ≤
      (intLatticeGraph d).bondTheta p 0 := by
  set pc := (intLatticeGraph d).bondCritProb 0
  have hpc_nn : 0 ≤ pc := ((intLatticeGraph d).bondCritProb_mem_Icc 0).1
  have hpc_lt1 : pc < 1 :=
    (broadbent_hammersley_bondCritProb_bounds hd 0).2.2.1.trans_lt
      (broadbent_hammersley_bondCritProb_bounds hd 0).2.2.2
  let q_seq : ℕ → unitInterval := fun n ↦ ⟨pc + ((p : ℝ) - pc) / (n + 2 : ℝ), by positivity, by
    linarith [div_le_self (sub_nonneg.mpr hp.le) (by linarith : (1 : ℝ) ≤ n + 2), p.2.2]⟩
  have hbound : ∀ n : ℕ, ((p : ℝ) - (q_seq n : ℝ)) / (1 - (q_seq n : ℝ)) ≤
      (intLatticeGraph d).bondTheta p 0 := fun n ↦ by
    have hqn_gt : pc < (q_seq n : ℝ) :=
      lt_add_of_pos_right _ (div_pos (sub_pos.mpr hp) (by positivity))
    have hqn_lt_p : (q_seq n : ℝ) < (p : ℝ) := by
      dsimp [q_seq]; linarith [div_lt_self (sub_pos.mpr hp) (by linarith : (1 : ℝ) < n + 2)]
    exact sub_div_one_sub_le_bondTheta_intLatticeGraph (by omega : 1 ≤ d)
      (hqn_lt_p.trans_le p.2.2) hqn_lt_p.le (one_le_dctPhi_of_bondCritProb_lt hqn_gt)
  have htend_q : Filter.Tendsto (fun n : ℕ ↦ (q_seq n : ℝ)) Filter.atTop (nhds pc) := by
    simpa [q_seq, div_eq_mul_inv] using (tendsto_const_nhds (x := pc)).add
      ((tendsto_const_nhds (x := (p : ℝ) - pc)).mul
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop))
  exact le_of_tendsto ((tendsto_const_nhds.sub htend_q).div (tendsto_const_nhds.sub htend_q)
    (sub_ne_zero.mpr hpc_lt1.ne')) (Filter.Eventually.of_forall hbound)

/-- **Supercritical positivity on $\mathbb{Z}^d$**. -/
theorem bondTheta_pos_of_critProb_lt_intLatticeGraph (d : ℕ) {p : unitInterval}
    (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    0 < (intLatticeGraph d).bondTheta p 0 :=
  (intLatticeGraph d).bondTheta_pos_of_bondCritProb_lt (connected_intLatticeGraph d) hp 0

/-- **Full Duminil-Copin–Tassion Sharpness Dichotomy on $\mathbb{Z}^d$ ($d \ge 2$)**:
non-trivial critical point, subcritical exponential decay, and supercritical mean-field lower
bound. -/
theorem duminil_copin_tassion_sharpness_intLatticeGraph {d : ℕ} (hd : 2 ≤ d) :
    ((1 : ℝ) / (2 * (d : ℝ) - 1) ≤ (intLatticeGraph d).bondCritProb 0 ∧
      (intLatticeGraph d).bondCritProb 0 ≤ 7 / 8 ∧ (7 : ℝ) / 8 < 1) ∧
    (∀ p : unitInterval, (p : ℝ) < (intLatticeGraph d).bondCritProb 0 →
      ∃ c : ℝ, 0 < c ∧
        (∀ x y : Fin d → ℤ, (intLatticeGraph d).bondTwoPoint p x y ≤
          Real.exp (-c * ((intLatticeGraph d).dist x y : ℝ))) ∧
        (∀ (x : Fin d → ℤ) (r : ℕ),
          ((intLatticeGraph d).bondMeasure p).real
              ((intLatticeGraph d).bondReachSetEvent x (intLInfSphere x r : Set (Fin d → ℤ))) ≤
            Real.exp (-c * (r : ℝ)))) ∧
    (∀ p : unitInterval, (intLatticeGraph d).bondCritProb 0 < (p : ℝ) →
      ((p : ℝ) - (intLatticeGraph d).bondCritProb 0) /
          (1 - (intLatticeGraph d).bondCritProb 0) ≤
        (intLatticeGraph d).bondTheta p 0 ∧
      0 < (intLatticeGraph d).bondTheta p 0) := by
  have hnt := broadbent_hammersley_bondCritProb_bounds hd 0
  refine ⟨⟨hnt.2.1, hnt.2.2.1, hnt.2.2.2⟩, fun p hp ↦ ?_, fun p hp ↦
    ⟨sub_div_one_sub_critProb_le_bondTheta_intLatticeGraph hd hp,
      bondTheta_pos_of_critProb_lt_intLatticeGraph d hp⟩⟩
  obtain ⟨c₁, hc₁, h2pt⟩ := exists_subcritical_bondTwoPoint_exp_decay_intLatticeGraph d hp
  obtain ⟨c₂, hc₂, hbox⟩ := exists_subcritical_boxBoundary_exp_decay_intLatticeGraph d hp
  exact ⟨min c₁ c₂, lt_min hc₁ hc₂,
    fun x y ↦ (h2pt x y).trans (Real.exp_le_exp.mpr (by gcongr; exact min_le_left _ _)),
    fun x r ↦ (hbox x r).trans (Real.exp_le_exp.mpr (by gcongr; exact min_le_right _ _))⟩

/-- **Finite-volume FK random-cluster subcritical exponential decay and Bernoulli sandwich on
$\mathbb{Z}^d$ boxes**. -/
theorem fkClusterMeasure_intLatticeBox_subcritical_exp_decay (d : ℕ) {q : ℝ} (hq : 1 ≤ q)
    {p : unitInterval} (hp : (p : ℝ) < (intLatticeGraph d).bondCritProb 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ)
      (x y : (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))),
      let B := (intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))
      (B.bondMeasure (fkLowerBernoulliParam p q hq)).real (B.bondConnEvent x y) ≤
          (B.fkClusterMeasure p q).real (B.bondConnEvent x y) ∧
        (B.fkClusterMeasure p q).real (B.bondConnEvent x y) ≤
          Real.exp (-c * ((intLatticeGraph d).dist x.1 y.1 : ℝ)) := by
  classical
  obtain ⟨c, hc_pos, hdecay⟩ := exists_subcritical_bondTwoPoint_exp_decay_intLatticeGraph d hp
  refine ⟨c, hc_pos, fun N x y ↦ ?_⟩; dsimp only
  set B := (intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))
  obtain ⟨hs_lo, hs_hi⟩ :=
    B.grimmett_bernoulli_sandwich_real_of_isUpperSet p hq (B.isUpperSet_bondConnEvent x y)
  exact ⟨hs_lo, hs_hi.trans (((SimpleGraph.Embedding.induce
    (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))).bondTwoPoint_le p x y).trans
    (hdecay x.1 y.1))⟩

private lemma exists_prefix_walk_mem_intLInfSphere {d N : ℕ} {H : SimpleGraph (Fin d → ℤ)}
    (hH : H ≤ intLatticeGraph d) {u v : Fin d → ℤ} (w : H.Walk u v)
    (hu : intLInfDist (0 : Fin d → ℤ) u ≤ N) (hv : N < intLInfDist (0 : Fin d → ℤ) v) :
    ∃ (y : Fin d → ℤ) (w' : H.Walk u y),
      y ∈ intLInfSphere (0 : Fin d → ℤ) N ∧
      ∀ z ∈ w'.support, z ∈ intLInfBall (0 : Fin d → ℤ) N := by
  induction w with
  | nil => omega
  | @cons a b c hab _ ih =>
    by_cases ha : intLInfDist (0 : Fin d → ℤ) a = N
    · exact ⟨a, Walk.nil, mem_intLInfSphere.mpr ha, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ mem_intLInfBall.mpr hu⟩
    · have htri := intLInfDist_triangle (0 : Fin d → ℤ) a b
      have h1 : intLInfDist a b ≤ 1 := (intLInfDist_le_intL1Dist a b).trans
        (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (hH hab)).le
      obtain ⟨y, w', hy, hsupp⟩ := ih (by omega) hv
      exact ⟨y, Walk.cons hab w', hy, fun z hz ↦ (List.mem_cons.mp hz).elim
        (fun h ↦ h ▸ mem_intLInfBall.mpr hu) (hsupp z)⟩

private lemma bondTheta_le_boxCross_intLatticeGraph (d N : ℕ) (p : unitInterval) :
    (intLatticeGraph d).bondTheta p 0 ≤
      (((intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))).bondMeasure
        p).real
        (((intLatticeGraph d).induce
          (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))).bondReachSetEvent
            ⟨0, self_mem_intLInfBall 0 N⟩ {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N}) := by
  classical
  set S : Set (Fin d → ℤ) := (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))
  set B := (intLatticeGraph d).induce S
  let g : B.edgeSet → (intLatticeGraph d).edgeSet :=
    fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by induction e using Sym2.ind with | _ a b => exact he⟩
  have hg_inj : Function.Injective g := fun ⟨e₁, _⟩ ⟨e₂, _⟩ heq ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
  let A_B : Set (B.edgeSet → Bool) :=
    B.bondReachSetEvent ⟨0, self_mem_intLInfBall 0 N⟩ {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N}
  have hmA : MeasurableSet A_B := (measurableSpace_pi_bool_eq_top (ι := B.edgeSet)).symm ▸ trivial
  have hsub : (intLatticeGraph d).bondInfClusterEvent 0 ⊆ (fun η e ↦ η (g e)) ⁻¹' A_B := by
    intro ω hinf
    obtain ⟨v, hvC, hvS⟩ := Set.not_subset.mp fun hsubS ↦
      hinf ((intLInfBall (0 : Fin d → ℤ) N).finite_toSet.subset hsubS)
    obtain ⟨w⟩ := ((intLatticeGraph d).mem_bondCluster ω 0 v).mp hvC
    obtain ⟨y, w', hy_sph, hsupp⟩ := exists_prefix_walk_mem_intLInfSphere
      ((intLatticeGraph d).bondOpenGraph_le ω) w (by simp)
      (by by_contra! hle; exact hvS (mem_intLInfBall.mpr hle))
    have hyS : y ∈ S := intLInfSphere_subset_intLInfBall 0 N hy_sph
    refine ⟨⟨y, hyS⟩, hy_sph, ?_⟩
    have hwalk_B : ∀ {a b : Fin d → ℤ} (wa : ((intLatticeGraph d).bondOpenGraph ω).Walk a b),
        (∀ z ∈ wa.support, z ∈ S) → ∀ (ha : a ∈ S) (hb : b ∈ S),
        (B.bondOpenGraph (fun e ↦ ω (g e))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b wa hwa ha hb; induction wa with
      | nil => exact Reachable.refl _
      | @cons x₁ x₂ x₃ hx₁₂ prest ih =>
        have hx₂S : x₂ ∈ S := hwa x₂ (List.mem_cons_of_mem x₁ (Walk.start_mem_support prest))
        exact (show (B.bondOpenGraph (fun e ↦ ω (g e))).Adj ⟨x₁, ha⟩ ⟨x₂, hx₂S⟩ from
          ⟨hx₁₂.1, hx₁₂.2⟩).reachable.trans
          (ih (fun z hz ↦ hwa z (List.mem_cons_of_mem x₁ hz)) hx₂S hb)
    exact hwalk_B w' hsupp (self_mem_intLInfBall 0 N) hyS
  rw [bondTheta_def, SimpleGraph.bondMeasure_def (intLatticeGraph d) p,
    SimpleGraph.bondMeasure_def B p, ← map_precomp_bernoulliHomMeasure hg_inj p]
  simp only [measureReal_def]
  rw [Measure.map_apply (Measurable.of_eval fun e ↦ measurable_pi_apply (g e)) hmA]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- **Finite-volume FK random-cluster supercritical box-crossing lower bound on $\mathbb{Z}^d$**
($p_{\mathrm{low}} \ge 7/8$). -/
theorem fkClusterMeasure_intLatticeBox_supercritical_cross_ge {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    {q : ℝ} (hq : 1 ≤ q) {p : unitInterval}
    (hp_low : (7 : ℝ) / 8 ≤ (fkLowerBernoulliParam p q hq : ℝ)) :
    let B := (intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))
    (27 : ℝ) / 32 ≤ (B.fkClusterMeasure p q).real
      (B.bondReachSetEvent ⟨0, self_mem_intLInfBall 0 N⟩
        {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N}) := by
  classical
  intro B
  exact (bondTheta_intLatticeGraph_ge_of_seven_eighths_le hd hp_low 0).trans
    ((bondTheta_le_boxCross_intLatticeGraph d N (fkLowerBernoulliParam p q hq)).trans
      (B.grimmett_bernoulli_sandwich_real_of_isUpperSet p hq (B.isUpperSet_bondReachSetEvent
        ⟨0, self_mem_intLInfBall 0 N⟩ {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N})).1)

/-- **Quantitative supercritical box-crossing lower bound** for FK random-cluster on
$\mathbb{Z}^d$. -/
theorem fkClusterMeasure_intLatticeBox_supercritical_meanField_ge {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    {q : ℝ} (hq : 1 ≤ q) {p : unitInterval}
    (hp_low : (intLatticeGraph d).bondCritProb 0 < (fkLowerBernoulliParam p q hq : ℝ)) :
    let B := (intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) N : Set (Fin d → ℤ))
    0 < ((fkLowerBernoulliParam p q hq : ℝ) - (intLatticeGraph d).bondCritProb 0) /
          (1 - (intLatticeGraph d).bondCritProb 0) ∧
      ((fkLowerBernoulliParam p q hq : ℝ) - (intLatticeGraph d).bondCritProb 0) /
          (1 - (intLatticeGraph d).bondCritProb 0) ≤
        (B.fkClusterMeasure p q).real
          (B.bondReachSetEvent ⟨0, self_mem_intLInfBall 0 N⟩
            {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N}) := by
  classical
  intro B
  have hpc_lt1 : (intLatticeGraph d).bondCritProb 0 < 1 :=
    (broadbent_hammersley_bondCritProb_bounds hd 0).2.2.1.trans_lt
      (broadbent_hammersley_bondCritProb_bounds hd 0).2.2.2
  refine ⟨div_pos (sub_pos.mpr hp_low) (sub_pos.mpr hpc_lt1),
    (sub_div_one_sub_critProb_le_bondTheta_intLatticeGraph hd hp_low).trans
      ((bondTheta_le_boxCross_intLatticeGraph d N (fkLowerBernoulliParam p q hq)).trans
        (B.grimmett_bernoulli_sandwich_real_of_isUpperSet p hq (B.isUpperSet_bondReachSetEvent
          ⟨0, self_mem_intLInfBall 0 N⟩ {y | y.1 ∈ intLInfSphere (0 : Fin d → ℤ) N})).1)⟩

end IntLatticeSharpness

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section ConcreteWitnesses

private lemma finTwo_edge_eq (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) :
    e = ⟨s(0, 1), by decide⟩ := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  have huv : u ≠ v := (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp he₀
  fin_cases u <;> fin_cases v <;>
    first | exact (huv rfl).elim | rfl | exact Subtype.ext Sym2.eq_swap

private lemma reachable_finTwo_iff (ω : (⊤ : SimpleGraph (Fin 2)).edgeSet → Bool) :
    ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1 ↔ ω = (fun _ ↦ true) := by
  rcases (by cases h : ω ⟨s(0, 1), by decide⟩ <;> [left; right] <;>
    (ext e; rw [finTwo_edge_eq e, h]) : ω = (fun _ ↦ false) ∨ ω = (fun _ ↦ true)) with
    rfl | rfl
  · rw [bondOpenGraph_false, reachable_bot]; decide
  · simp [bondOpenGraph_true]

/-- Exact $K_2$ two-point FK connection probability $\phi_{K_2, p, q}(0 \leftrightarrow 1)$. -/
theorem fkClusterMeasure_top_finTwo_reach_eq (p : unitInterval) {q : ℝ} (hq : 0 < q) :
    ((⊤ : SimpleGraph (Fin 2)).fkClusterMeasure p q).real
        {ω | ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1} =
      (p : ℝ) / ((p : ℝ) + q * (1 - (p : ℝ))) := by
  have h1e : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by decide
  have hwf : (⊤ : SimpleGraph (Fin 2)).fkClusterWeight p q (fun _ ↦ false) =
      (1 - (p : ℝ)) * q ^ 2 := by
    rw [fkClusterWeight_def, Finset.prod_const, Finset.card_univ, h1e, openComponentCount_false,
      Fintype.card_fin]; norm_num
  have hwt : (⊤ : SimpleGraph (Fin 2)).fkClusterWeight p q (fun _ ↦ true) = (p : ℝ) * q := by
    rw [fkClusterWeight_def, Finset.prod_const, Finset.card_univ, h1e, openComponentCount_true,
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr connected_top]; norm_num
  let eqv : Bool ≃ ((⊤ : SimpleGraph (Fin 2)).edgeSet → Bool) :=
    { toFun := fun b _ ↦ b, invFun := fun ω ↦ ω ⟨s(0, 1), by decide⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun ω ↦ by ext e; rw [finTwo_edge_eq e] }
  have hZ : (⊤ : SimpleGraph (Fin 2)).fkClusterPartition p q =
      (1 - (p : ℝ)) * q ^ 2 + (p : ℝ) * q := by
    rw [fkClusterPartition_def, ← Equiv.sum_comp eqv, Fintype.sum_bool]
    change (⊤ : SimpleGraph (Fin 2)).fkClusterWeight p q (fun _ ↦ true) +
      (⊤ : SimpleGraph (Fin 2)).fkClusterWeight p q (fun _ ↦ false) = _; rw [hwt, hwf]; ring
  rw [show {ω : (⊤ : SimpleGraph (Fin 2)).edgeSet → Bool |
      ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1} = {fun _ ↦ true} by
      ext ω; exact reachable_finTwo_iff ω,
    fkClusterMeasure_real_singleton _ p hq (fun _ ↦ true), hwt, hZ]
  have hden : (p : ℝ) + q * (1 - (p : ℝ)) ≠ 0 := by nlinarith [p.2.1, sub_nonneg.mpr p.2.2]
  rw [show (1 - (p : ℝ)) * q ^ 2 + (p : ℝ) * q = q * ((p : ℝ) + q * (1 - (p : ℝ))) by ring]
  field_simp [hq.ne', hden]

/-- **Exact $K_2$ FK Russo derivative witness**. -/
theorem hasDerivAt_fkClusterMeasure_top_finTwo_reach {q : ℝ} (hq : 0 < q) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
        (fun s : ℝ ↦ ((⊤ : SimpleGraph (Fin 2)).fkClusterMeasure
          (Set.projIcc 0 1 zero_le_one s) q).real
          {ω | ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1})
        (q / (p + q * (1 - p)) ^ 2) p ∧
      (p * (1 - p))⁻¹ * (⊤ : SimpleGraph (Fin 2)).fkClusterCov ⟨p, hp.1.le, hp.2.le⟩ q
          ({ω : (⊤ : SimpleGraph (Fin 2)).edgeSet → Bool |
            ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1}.indicator 1)
          (fun ω ↦ ((⊤ : SimpleGraph (Fin 2)).openEdgeCount ω : ℝ)) =
        q / (p + q * (1 - p)) ^ 2 := by
  let A : Set ((⊤ : SimpleGraph (Fin 2)).edgeSet → Bool) :=
    {ω | ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1}
  have hden : p + q * (1 - p) ≠ 0 := by nlinarith [hp.1, sub_pos.mpr hp.2]
  have hd_den : HasDerivAt (fun s : ℝ ↦ s + q * (1 - s)) (1 - q) p :=
    ((hasDerivAt_id p).add (((hasDerivAt_id p).const_sub (1 : ℝ)).const_mul q)).congr_deriv
      (by ring)
  have hd_alg : HasDerivAt (fun s : ℝ ↦ s / (s + q * (1 - s))) (q / (p + q * (1 - p)) ^ 2) p := by
    refine ((hasDerivAt_id p).div hd_den hden).congr_deriv ?_; dsimp only [id_eq]; field_simp; ring
  have hd_fk : HasDerivAt (fun s : ℝ ↦ ((⊤ : SimpleGraph (Fin 2)).fkClusterMeasure
      (Set.projIcc 0 1 zero_le_one s) q).real A) (q / (p + q * (1 - p)) ^ 2) p :=
    hd_alg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp) fun s hs ↦ by
      rw [Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩,
        fkClusterMeasure_top_finTwo_reach_eq ⟨s, ⟨hs.1.le, hs.2.le⟩⟩ hq])
  exact ⟨hd_fk, ((⊤ : SimpleGraph (Fin 2)).hasDerivAt_fkClusterMeasure_real hq hp A).unique hd_fk⟩

/-- Concrete `[Nontrivial]` FK Russo derivative witness on $K_2$ at $p = 1/2, q = 2$. -/
theorem exists_nontrivial_fk_russo_witness :
    ∃ (p : unitInterval) (q : ℝ) (_ : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (_ : 1 ≤ q),
      HasDerivAt
        (fun s : ℝ ↦ ((⊤ : SimpleGraph (Fin 2)).fkClusterMeasure
          (Set.projIcc 0 1 zero_le_one s) q).real
          {ω | ((⊤ : SimpleGraph (Fin 2)).bondOpenGraph ω).Reachable 0 1})
        (8 / 9) (p : ℝ) ∧
      0 < (8 / 9 : ℝ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  obtain ⟨hd, _⟩ := hasDerivAt_fkClusterMeasure_top_finTwo_reach (q := 2) (by norm_num) hp
  exact ⟨p, 2, hp, by norm_num,
    (show (2 : ℝ) / ((p : ℝ) + 2 * (1 - (p : ℝ))) ^ 2 = 8 / 9 by norm_num [p]) ▸ hd, by norm_num⟩

/-- Explicit Broadbent–Hammersley / Peierls critical probability bounds on $\mathbb{Z}^2$. -/
theorem intLatticeGraph_two_bondCritProb_bounds :
    (1 : ℝ) / 3 ≤ (intLatticeGraph 2).bondCritProb 0 ∧
      (intLatticeGraph 2).bondCritProb 0 ≤ 7 / 8 := by
  rcases intLatticeGraph_bondCritProb_nontrivial (d := 2) le_rfl 0 with ⟨_, h1, h2, _⟩
  norm_num at h1 h2; exact ⟨h1, h2⟩

/-- Explicit subcritical exponential decay witness at $p = 1/4$ on $\mathbb{Z}^2$. -/
theorem exists_subcritical_exp_decay_intLatticeGraph_two_quarter :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    0 < (intLatticeGraph 2).bondTwoPoint p 0 (intAxisPoint 2 0 1) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y : Fin 2 → ℤ,
        (intLatticeGraph 2).bondTwoPoint p x y ≤
          Real.exp (-c * ((intLatticeGraph 2).dist x y : ℝ)) := by
  intro p
  have hpow := (intLatticeGraph 2).pow_dist_le_bondTwoPoint p
    (connected_intLatticeGraph 2 0 (intAxisPoint 2 0 1))
  rw [intLatticeGraph_dist_eq_intL1Dist,
    show intL1Dist (0 : Fin 2 → ℤ) (intAxisPoint 2 0 1) = 1 by decide] at hpow
  exact ⟨by norm_num [p] at hpow; linarith,
    exists_subcritical_bondTwoPoint_exp_decay_intLatticeGraph 2
      ((rfl : (p : ℝ) = 1 / 4) ▸ lt_of_lt_of_le (by norm_num)
        intLatticeGraph_two_bondCritProb_bounds.1)⟩

/-! #### Concrete $K_3$ Evaluators for Grimmett Sandwich and FKG/BK Counterexamples -/

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private def e01Fin3 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩

private def e12Fin3 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩

private def e02Fin3 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩

private lemma finThree_edge_cases (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    e = e01Fin3 ∨ e = e12Fin3 ∨ e = e02Fin3 := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  have huv : u ≠ v := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he₀
  simp only [e01Fin3, e12Fin3, e02Fin3, Subtype.ext_iff]
  fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | decide

private def finThreeConfigEquiv :
    (Bool × Bool × Bool) ≃ ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) where
  toFun | (a, b, c) => fun e ↦ if e = e01Fin3 then a else if e = e12Fin3 then b else c
  invFun ω := (ω e01Fin3, ω e12Fin3, ω e02Fin3)
  left_inv := fun ⟨a, b, c⟩ ↦ by
    simp [show e12Fin3 ≠ e01Fin3 by decide, show e02Fin3 ≠ e01Fin3 by decide,
      show e02Fin3 ≠ e12Fin3 by decide]
  right_inv ω := by
    ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
      simp [show e12Fin3 ≠ e01Fin3 by decide, show e02Fin3 ≠ e01Fin3 by decide,
        show e02Fin3 ≠ e12Fin3 by decide]

private lemma finThreeConfigEquiv_e01 (a b c : Bool) :
    finThreeConfigEquiv (a, b, c) e01Fin3 = a := rfl

private lemma finThreeConfigEquiv_e12 (a b c : Bool) :
    finThreeConfigEquiv (a, b, c) e12Fin3 = b := by
  simp [finThreeConfigEquiv, show e12Fin3 ≠ e01Fin3 by decide]

private lemma finThreeConfigEquiv_e02 (a b c : Bool) :
    finThreeConfigEquiv (a, b, c) e02Fin3 = c := by
  simp [finThreeConfigEquiv, show e02Fin3 ≠ e01Fin3 by decide, show e02Fin3 ≠ e12Fin3 by decide]

private lemma openComponentCount_finThreeConfigEquiv (a b c : Bool) :
    (⊤ : SimpleGraph (Fin 3)).openComponentCount (finThreeConfigEquiv (a, b, c)) =
      if !a && !b && !c then 3 else if (!a && !b) || (!b && !c) || (!a && !c) then 2 else 1 := by
  let K : SimpleGraph (Fin 3) := ⊤
  have hstar (ω : K.edgeSet → Bool) (x y z : Fin 3)
      (hxy : (K.bondOpenGraph ω).Adj x y) (hxz : (K.bondOpenGraph ω).Adj x z)
      (hcov : ∀ v : Fin 3, v = x ∨ v = y ∨ v = z) : K.openComponentCount ω = 1 := by
    have hrc (v : Fin 3) : (K.bondOpenGraph ω).Reachable v x := by
      rcases hcov v with rfl | rfl | rfl <;>
        [exact Reachable.refl _; exact hxy.symm.reachable; exact hxz.symm.reachable]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr
      (Connected.mk fun u v ↦ (hrc u).trans (hrc v).symm)
  have hone (e : K.edgeSet) : K.openComponentCount (setCoord (fun _ ↦ false) e true) = 2 := by
    rcases e with ⟨⟨u, v⟩, he⟩
    have hf : setCoord (fun _ : K.edgeSet ↦ false) ⟨s(u, v), he⟩ false = fun _ ↦ false := by
      ext x; by_cases hx : x = ⟨s(u, v), he⟩ <;> simp [hx, setCoord_of_ne]
    have hstep := K.openComponentCount_setCoord_true_add_one_eq_of_not_reachable
      (fun _ ↦ false) he (by rw [hf, bondOpenGraph_false, reachable_bot]; exact he)
    rw [hf, openComponentCount_false] at hstep; norm_num at hstep ⊢; omega
  have hne1 : e12Fin3 ≠ e01Fin3 := by decide
  have hne2 : e02Fin3 ≠ e01Fin3 := by decide
  have hne3 : e02Fin3 ≠ e12Fin3 := by decide
  cases a <;> cases b <;> cases c
  · rw [show finThreeConfigEquiv (false, false, false) = fun _ ↦ false by
      ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;> rfl,
      openComponentCount_false]; decide
  · rw [show finThreeConfigEquiv (false, false, true) = setCoord (fun _ ↦ false) e02Fin3 true by
      ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
        simp [finThreeConfigEquiv, setCoord_def, hne2, hne3, hne2.symm, hne3.symm],
      hone e02Fin3]; decide
  · rw [show finThreeConfigEquiv (false, true, false) = setCoord (fun _ ↦ false) e12Fin3 true by
      ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
        simp [finThreeConfigEquiv, setCoord_def, hne1, hne2, hne3, hne1.symm],
      hone e12Fin3]; decide
  · exact hstar _ 2 0 1 (show (K.bondOpenGraph _).Adj 0 2 from ⟨by decide, rfl⟩).symm
      (show (K.bondOpenGraph _).Adj 1 2 from ⟨by decide, rfl⟩).symm (by decide)
  · rw [show finThreeConfigEquiv (true, false, false) = setCoord (fun _ ↦ false) e01Fin3 true by
      ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
        simp [finThreeConfigEquiv, setCoord_def, hne1, hne2], hone e01Fin3]; decide
  · exact hstar _ 0 1 2 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ (by decide)
  · exact hstar _ 1 0 2 (show (K.bondOpenGraph _).Adj 0 1 from ⟨by decide, rfl⟩).symm
      ⟨by decide, rfl⟩ (by decide)
  · exact hstar _ 0 1 2 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ (by decide)

private lemma reach_mem_of_closed_set {V : Type*} {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) {u v : V} (hu : u ∈ S)
    (hreach : H.Reachable u v) : v ∈ S := by
  rcases hreach with ⟨w⟩
  induction w with | nil => exact hu | @cons a b c hab _ ih => exact ih (hclosed a hu b hab)

private lemma reachable_top_finThree_iff {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (ω : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :
    ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Reachable a c ↔
      ω ⟨s(a, c), hac⟩ = true ∨ (ω ⟨s(a, b), hab⟩ = true ∧ ω ⟨s(b, c), hbc⟩ = true) := by
  set H := (⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω; constructor
  · intro hreach; by_contra hnot
    simp only [not_or, not_and, Bool.not_eq_true] at hnot; rcases hnot with ⟨hacF, habcF⟩
    let S : Set (Fin 3) := {v | v = a ∨ (v = b ∧ ω ⟨s(a, b), hab⟩ = true)}
    have hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S := by
      intro x hx y hxy
      rcases ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph_adj ω x y).mp hxy with ⟨hxy, hωxy⟩
      have hy3 : y = a ∨ y = b ∨ y = c := by omega
      rcases hx with rfl | ⟨rfl, habT⟩ <;> rcases hy3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hωxy⟩
      · exact absurd hωxy (by simp [hacF])
      · exact Or.inl rfl
      · exact (hxy rfl).elim
      · exact absurd hωxy (by simp [habcF habT])
    rcases reach_mem_of_closed_set hclosed (Or.inl rfl) hreach with hca | ⟨hcb, _⟩ <;>
      [exact hac hca.symm; exact hbc hcb.symm]
  · rintro (hacT | ⟨habT, hbcT⟩)
    · exact (show H.Adj a c from ⟨hac, hacT⟩).reachable
    · exact (show H.Adj a b from ⟨hab, habT⟩).reachable.trans
        (show H.Adj b c from ⟨hbc, hbcT⟩).reachable

private lemma reachable_top_finThree_zero_two_iff (ω : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :
    ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Reachable 0 2 ↔
      ω e02Fin3 = true ∨ (ω e01Fin3 = true ∧ ω e12Fin3 = true) :=
  reachable_top_finThree_iff (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) ω

private lemma reachable_top_finThree_zero_one_iff (ω : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :
    ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Reachable 0 1 ↔
      ω e01Fin3 = true ∨ (ω e02Fin3 = true ∧ ω e12Fin3 = true) := by
  have h := reachable_top_finThree_iff (a := 0) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) ω
  rwa [show (⟨s((2 : Fin 3), 1), by decide⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e12Fin3 from
    Subtype.ext Sym2.eq_swap] at h

private lemma fkClusterWeight_top_finThree_eval (p : unitInterval) (q : ℝ) (a b c : Bool) :
    (⊤ : SimpleGraph (Fin 3)).fkClusterWeight p q (finThreeConfigEquiv (a, b, c)) =
      (if a then (p : ℝ) else 1 - (p : ℝ)) * (if b then (p : ℝ) else 1 - (p : ℝ)) *
        (if c then (p : ℝ) else 1 - (p : ℝ)) *
        q ^ (if !a && !b && !c then 3 else if (!a && !b) || (!b && !c) || (!a && !c) then 2
          else 1) := by
  have hprod : (∏ e : (⊤ : SimpleGraph (Fin 3)).edgeSet,
      if finThreeConfigEquiv (a, b, c) e then (p : ℝ) else 1 - (p : ℝ)) =
      (if a then (p : ℝ) else 1 - (p : ℝ)) * (if b then (p : ℝ) else 1 - (p : ℝ)) *
        (if c then (p : ℝ) else 1 - (p : ℝ)) := by
    rw [show (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet) =
      {e01Fin3, e12Fin3, e02Fin3} by ext e; simpa using finThree_edge_cases e,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      finThreeConfigEquiv_e01, finThreeConfigEquiv_e12, finThreeConfigEquiv_e02, mul_assoc]
  rw [fkClusterWeight_def, hprod, openComponentCount_finThreeConfigEquiv]

private lemma fkClusterMeasure_real_top_finThree_eq (p : unitInterval) {q : ℝ} (hq : 0 ≤ q)
    (P : Bool × Bool × Bool → Prop) [DecidablePred P]
    (S : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool))
    (hS : ∀ a b c, finThreeConfigEquiv (a, b, c) ∈ S ↔ P (a, b, c)) :
    ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real S =
      ((if P (true, true, true) then (p : ℝ) ^ 3 * q else 0) +
       (if P (true, true, false) then (p : ℝ) ^ 2 * (1 - (p : ℝ)) * q else 0) +
       (if P (true, false, true) then (p : ℝ) ^ 2 * (1 - (p : ℝ)) * q else 0) +
       (if P (true, false, false) then (p : ℝ) * (1 - (p : ℝ)) ^ 2 * q ^ 2 else 0) +
       (if P (false, true, true) then (p : ℝ) ^ 2 * (1 - (p : ℝ)) * q else 0) +
       (if P (false, true, false) then (p : ℝ) * (1 - (p : ℝ)) ^ 2 * q ^ 2 else 0) +
       (if P (false, false, true) then (p : ℝ) * (1 - (p : ℝ)) ^ 2 * q ^ 2 else 0) +
       (if P (false, false, false) then (1 - (p : ℝ)) ^ 3 * q ^ 3 else 0)) /
        (⊤ : SimpleGraph (Fin 3)).fkClusterPartition p q := by
  rw [fkClusterMeasure_real_apply _ p hq S, ← Equiv.sum_comp finThreeConfigEquiv]; congr 1
  rw [Finset.sum_congr (g := fun x ↦ if P x then
      (⊤ : SimpleGraph (Fin 3)).fkClusterWeight p q (finThreeConfigEquiv x) else 0) rfl
    fun ⟨a, b, c⟩ _ ↦ by
      by_cases h : P (a, b, c) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hS a b c,
        h]]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fkClusterWeight_top_finThree_eval]; norm_num
  ring

/-- Exact partition function of `SimpleGraph.fkClusterMeasure` on $K_3$. -/
theorem fkClusterPartition_top_finThree (p : unitInterval) (q : ℝ) :
    (⊤ : SimpleGraph (Fin 3)).fkClusterPartition p q =
      (1 - (p : ℝ)) ^ 3 * q ^ 3 + 3 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 * q ^ 2 +
        3 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) * q + (p : ℝ) ^ 3 * q := by
  rw [fkClusterPartition_def, ← Equiv.sum_comp finThreeConfigEquiv]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fkClusterWeight_top_finThree_eval]
  norm_num; ring

/-- **Positive Grimmett Bernoulli sandwich witness on $K_3$** ($p = 1/2, q = 2$). -/
theorem exists_strict_grimmett_sandwich_top_finThree :
    ∃ (p : unitInterval) (q : ℝ) (hq : 1 ≤ q)
      (U : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool)),
      IsUpperSet U ∧
      0 < ((⊤ : SimpleGraph (Fin 3)).bondMeasure (fkLowerBernoulliParam p q hq)).real U ∧
      ((⊤ : SimpleGraph (Fin 3)).bondMeasure (fkLowerBernoulliParam p q hq)).real U <
        ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real U ∧
      ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real U <
        ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real U ∧
      ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real U < 1 := by
  have hq : (1 : ℝ) ≤ 2 := by norm_num
  let U := (⊤ : SimpleGraph (Fin 3)).bondConnEvent 0 2
  have hU : ∀ (r : unitInterval) (s : ℝ) (hs : 0 < s),
      ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure r s).real U =
        ((1 - (r : ℝ)) ^ 2 * (r : ℝ) * s ^ 2 + 3 * (1 - (r : ℝ)) * (r : ℝ) ^ 2 * s +
          (r : ℝ) ^ 3 * s) / (⊤ : SimpleGraph (Fin 3)).fkClusterPartition r s := fun r s hs ↦ by
    rw [fkClusterMeasure_real_top_finThree_eq r hs.le
      (fun x ↦ x.2.2 = true ∨ (x.1 = true ∧ x.2.1 = true)) U (fun a b c ↦ by
        simp [U, bondConnEvent_def, reachable_top_finThree_zero_two_iff,
          finThreeConfigEquiv_e01, finThreeConfigEquiv_e12, finThreeConfigEquiv_e02])]
    norm_num; ring_nf
  refine ⟨halfUnit, 2, hq, U, (⊤ : SimpleGraph (Fin 3)).isUpperSet_bondConnEvent 0 2, ?_⟩
  rw [← fkClusterMeasure_one_q_eq_bondMeasure _ halfUnit, ← fkClusterMeasure_one_q_eq_bondMeasure,
    hU halfUnit 2 (by norm_num), hU halfUnit 1 zero_lt_one, hU _ 1 zero_lt_one]
  simp_rw [fkClusterPartition_top_finThree]
  norm_num [halfUnit, coe_fkLowerBernoulliParam]

/-- **Sharpness counterexample for FKG below $q = 1$** on $K_3$ ($q = 1/2, p = 1/2$). -/
theorem exists_fkg_violation_fkClusterMeasure_top_finThree_half :
    ∃ (p : unitInterval) (A B : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool)),
      IsUpperSet A ∧ IsUpperSet B ∧
      ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p (1 / 2)).real (A ∩ B) <
        ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p (1 / 2)).real A *
          ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p (1 / 2)).real B := by
  let A : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) := {ω | ω e01Fin3 = true}
  let B : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) := {ω | ω e12Fin3 = true}
  refine ⟨halfUnit, A, B, fun _ _ hle hω ↦ Bool.le_iff_imp.mp (hle e01Fin3) hω,
    fun _ _ hle hω ↦ Bool.le_iff_imp.mp (hle e12Fin3) hω, ?_⟩
  rw [fkClusterMeasure_real_top_finThree_eq halfUnit (by norm_num) (fun x ↦ x.1 = true) A
      (fun a b c ↦ by simp [A, finThreeConfigEquiv_e01]),
    fkClusterMeasure_real_top_finThree_eq halfUnit (by norm_num) (fun x ↦ x.2.1 = true) B
      (fun a b c ↦ by simp [B, finThreeConfigEquiv_e12]),
    fkClusterMeasure_real_top_finThree_eq halfUnit (by norm_num)
      (fun x ↦ x.1 = true ∧ x.2.1 = true) (A ∩ B)
      (fun a b c ↦ by simp [A, B, finThreeConfigEquiv_e01, finThreeConfigEquiv_e12]),
    fkClusterPartition_top_finThree]
  norm_num [halfUnit]

/-- **Sharpness counterexample for FKG on non-monotone events** on $K_3$ ($p = 1/2, q = 2$). -/
theorem exists_non_monotone_fkg_violation_fkClusterMeasure :
    ∃ (p : unitInterval) (q : ℝ) (_hq : 1 ≤ q)
      (A C : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool)),
      IsUpperSet A ∧ ¬IsUpperSet C ∧ ¬IsLowerSet C ∧
      ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real (A ∩ C) <
        ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real A *
          ((⊤ : SimpleGraph (Fin 3)).fkClusterMeasure p q).real C := by
  let A : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) := {ω | ω e01Fin3 = true}
  let C : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :=
    {ω | ω e01Fin3 = false ∧ ω e12Fin3 = true}
  have hω_mem : (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ decide (e = e12Fin3)) ∈ C :=
    ⟨by decide, by decide⟩
  have hAC : A ∩ C = ∅ := by
    ext ω; simp only [A, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]; intro h1 h2; rw [h1] at h2; cases h2
  refine ⟨halfUnit, 2, by norm_num, A, C, fun _ _ hle hω ↦ Bool.le_iff_imp.mp (hle e01Fin3) hω,
    fun hup ↦ by have htop := hup (fun _ ↦ Bool.le_true _) hω_mem; simp [C] at htop,
    fun hlo ↦ by have hbot := hlo (fun _ ↦ Bool.false_le _) hω_mem; simp [C] at hbot, ?_⟩
  rw [hAC, measureReal_empty,
    fkClusterMeasure_real_top_finThree_eq halfUnit (by norm_num) (fun x ↦ x.1 = true) A
      (fun a b c ↦ by simp [A, finThreeConfigEquiv_e01]),
    fkClusterMeasure_real_top_finThree_eq halfUnit (by norm_num)
      (fun x ↦ x.1 = false ∧ x.2.1 = true) C
      (fun a b c ↦ by simp [C, finThreeConfigEquiv_e01, finThreeConfigEquiv_e12]),
    fkClusterPartition_top_finThree]
  norm_num [halfUnit]

/-- **Sharpness counterexample for BK on non-disjoint intersections** on $K_3$ ($p = 1/2$). -/
theorem exists_non_disjoint_bk_violation_bondMeasure :
    ∃ (p : unitInterval) (A B : Set ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool)),
      IsUpperSet A ∧ IsUpperSet B ∧ (disjointOccur A B).Nonempty ∧
      ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real (disjointOccur A B) <
        ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real A *
          ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real B ∧
      ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real A *
          ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real B <
        ((⊤ : SimpleGraph (Fin 3)).bondMeasure p).real (A ∩ B) := by
  let A := (⊤ : SimpleGraph (Fin 3)).bondConnEvent 0 1
  let B := (⊤ : SimpleGraph (Fin 3)).bondConnEvent 0 2
  have hA : IsUpperSet A := (⊤ : SimpleGraph (Fin 3)).isUpperSet_bondConnEvent 0 1
  have hB : IsUpperSet B := (⊤ : SimpleGraph (Fin 3)).isUpperSet_bondConnEvent 0 2
  have hdisj_eq : disjointOccur A B = {ω | ω e01Fin3 = true ∧ ω e02Fin3 = true} := by
    ext ω; rw [mem_disjointOccur_iff_of_isUpperSet hA hB]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨{e01Fin3}, {e02Fin3},
      Set.singleton_subset_iff.mpr (mem_openCoords.mpr h1),
      Set.singleton_subset_iff.mpr (mem_openCoords.mpr h2), Set.disjoint_singleton.mpr (by decide),
      (show ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph (indicatorConfig {e01Fin3})).Adj 0 1 from
        ⟨by decide, indicatorConfig_apply_eq_true.mpr (Set.mem_singleton e01Fin3)⟩).reachable,
      (show ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph (indicatorConfig {e02Fin3})).Adj 0 2 from
        ⟨by decide, indicatorConfig_apply_eq_true.mpr (Set.mem_singleton e02Fin3)⟩).reachable⟩⟩
    rintro ⟨K, L, hK, hL, hKL, hKA, hLB⟩
    simp only [A, B, bondConnEvent_def, Set.mem_ofPred_eq, reachable_top_finThree_zero_one_iff,
      reachable_top_finThree_zero_two_iff, indicatorConfig_def, decide_eq_true_eq] at hKA hLB
    have he01K : e01Fin3 ∈ K := hKA.elim id fun ⟨h2, h12⟩ ↦ by
      have := Set.disjoint_left.mp hKL h2; have := Set.disjoint_left.mp hKL h12
      rcases hLB with h | ⟨_, h⟩ <;> contradiction
    have he02L : e02Fin3 ∈ L := hLB.elim id fun ⟨h1, _⟩ ↦
      False.elim (Set.disjoint_left.mp hKL he01K h1)
    exact ⟨mem_openCoords.mp (hK he01K), mem_openCoords.mp (hL he02L)⟩
  have hmemA : ∀ a b c, finThreeConfigEquiv (a, b, c) ∈ A ↔
      (a = true ∨ (c = true ∧ b = true)) := fun a b c ↦ by
    simp [A, bondConnEvent_def, reachable_top_finThree_zero_one_iff,
      finThreeConfigEquiv_e01, finThreeConfigEquiv_e12, finThreeConfigEquiv_e02]
  have hmemB : ∀ a b c, finThreeConfigEquiv (a, b, c) ∈ B ↔
      (c = true ∨ (a = true ∧ b = true)) := fun a b c ↦ by
    simp [B, bondConnEvent_def, reachable_top_finThree_zero_two_iff,
      finThreeConfigEquiv_e01, finThreeConfigEquiv_e12, finThreeConfigEquiv_e02]
  refine ⟨halfUnit, A, B, hA, hB, ⟨fun _ ↦ true, by rw [hdisj_eq]; simp⟩, ?_⟩
  rw [hdisj_eq, ← fkClusterMeasure_one_q_eq_bondMeasure,
    fkClusterMeasure_real_top_finThree_eq halfUnit zero_le_one
      (fun x ↦ x.1 = true ∨ (x.2.2 = true ∧ x.2.1 = true)) A hmemA,
    fkClusterMeasure_real_top_finThree_eq halfUnit zero_le_one
      (fun x ↦ x.2.2 = true ∨ (x.1 = true ∧ x.2.1 = true)) B hmemB,
    fkClusterMeasure_real_top_finThree_eq halfUnit zero_le_one
      (fun x ↦ x.1 = true ∧ x.2.2 = true) _ (fun a b c ↦ by
        simp [finThreeConfigEquiv_e01, finThreeConfigEquiv_e02]),
    fkClusterMeasure_real_top_finThree_eq halfUnit zero_le_one
      (fun x ↦ (x.1 = true ∨ (x.2.2 = true ∧ x.2.1 = true)) ∧
        (x.2.2 = true ∨ (x.1 = true ∧ x.2.1 = true))) (A ∩ B)
      (fun a b c ↦ and_congr (hmemA a b c) (hmemB a b c)), fkClusterPartition_one_q]
  norm_num [halfUnit]

end ConcreteWitnesses

end SimpleGraph

end
