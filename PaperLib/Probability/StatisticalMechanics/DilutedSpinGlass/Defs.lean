module

public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.Probability.ConditionalProbability

/-!
# Diluted Spin-Glass Gibbs Measures, Broadcasting Tensors, and Reconstruction Thresholds

Foundational definitions and unconditional structural properties for indicator spin-glass Gibbs
distributions on finite graphs, random-matrix broadcasting, Kesten–Stigum thresholds, Ulam–Harris
finite tree spin glasses, Galton–Watson tree spin-glass reconstruction, and the diluted
Edwards–Anderson model on binomial random graphs $G(n, p)$.

## Main declarations

- `ProbabilityTheory.sym2EdgeMatrix`, `ProbabilityTheory.spinGlassIndEnergy`,
  `ProbabilityTheory.spinGlassIndWeight`, `ProbabilityTheory.spinGlassIndPartition`,
  `ProbabilityTheory.spinGlassGibbsMeasure`,
  `ProbabilityTheory.spinGlassIndEnergy_eq_sum_edgeFinset`,
  `ProbabilityTheory.spinGlassGibbsMeasure_eq_isingGibbsMeasure`,
  `ProbabilityTheory.spinGlassGibbsMeasure_eval_eq_half`.
- `ProbabilityTheory.spinGlassSphereFinset`, `ProbabilityTheory.spinGlassCondSphereLaw`,
  `ProbabilityTheory.spinGlassSphereTV`, `ProbabilityTheory.spinGlassSphereTV_eq_half_sum`,
  `ProbabilityTheory.spinGlassSphereTV_eq_half_tvDist`,
  `ProbabilityTheory.spinGlassSphereTV_eq_half_totalVariation_signedSub`.
- `ProbabilityTheory.spinGlassMatrix`, `ProbabilityTheory.ksTensor`,
  `ProbabilityTheory.ksOrthoSubspace`, `ProbabilityTheory.ksThreshold`,
  `ProbabilityTheory.eaThreshold`, `ProbabilityTheory.ksIntegrand_nonneg`,
  `ProbabilityTheory.ksIntegrand_lt_one`, `ProbabilityTheory.integrable_ksIntegrand`,
  `ProbabilityTheory.one_le_ksThreshold`, `ProbabilityTheory.ksThreshold_zero_beta`,
  `ProbabilityTheory.ksThreshold_dirac_zero`, `ProbabilityTheory.one_lt_eaThreshold`,
  `ProbabilityTheory.eaThreshold_lt_top`.
- `ProbabilityTheory.ulamHarrisTreeRoot`, `ProbabilityTheory.ulamHarrisTreeGraph`,
  `ProbabilityTheory.isTree_ulamHarrisTreeGraph`, `ProbabilityTheory.treeSpinGlassMeasure`,
  `ProbabilityTheory.DeltaArySpinGlassReconstruction`, `ProbabilityTheory.gwSpinGlassExpectedTV`,
  `ProbabilityTheory.GWSpinGlassReconstruction`, `ProbabilityTheory.eaGraphExpectedSphereTV`,
  `ProbabilityTheory.EAGraphReconstruction`, `ProbabilityTheory.eaGraphReconThreshold`,
  `ProbabilityTheory.eaQuenchedFreeEnergy`, `ProbabilityTheory.eaCondThreshold`.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Matrix MeasureTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Symmetric edge-coupling matrices and indicator spin-glass Gibbs measures -/

section IndicatorSpinGlass

/-- Symmetric $V \times V$ coupling matrix placing $J(\{u, v\})$ on adjacent pairs of $G$. -/
noncomputable def sym2EdgeMatrix {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ @ite ℝ (G.Adj u v) (Classical.propDecidable _) (J s(u, v)) 0

/-- Definitional unfolding of `ProbabilityTheory.sym2EdgeMatrix`. -/
theorem sym2EdgeMatrix_def {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ) : sym2EdgeMatrix G J =
    Matrix.of fun u v ↦ @ite ℝ (G.Adj u v) (Classical.propDecidable _) (J s(u, v)) 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.sym2EdgeMatrix` under decidable adjacency. -/
@[simp, grind =]
theorem sym2EdgeMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Sym2 V → ℝ) (u v : V) :
    sym2EdgeMatrix G J u v = if G.Adj u v then J s(u, v) else 0 := by
  classical simp only [sym2EdgeMatrix_def, Matrix.of_apply]; split_ifs <;> rfl

/-- `ProbabilityTheory.sym2EdgeMatrix` is symmetric for every graph $G$ and coupling $J$. -/
theorem sym2EdgeMatrix_symmetric {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ) :
    (sym2EdgeMatrix G J).IsSymm := by
  classical
  ext u v; simp only [Matrix.transpose_apply, sym2EdgeMatrix_apply, G.adj_comm u v, Sym2.eq_swap]

private lemma sum_adj_ite_eq_two_mul_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    (∑ u : V, ∑ v : V, @ite ℝ (G.Adj u v) (Classical.propDecidable _) (f u v) 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  classical
  have hprod : (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), f p.1 p.2 := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ if G.Adj p.1 p.2 then f p.1 p.2 else 0),
      Finset.sum_filter]
  have hdart : (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), f p.1 p.2) =
      ∑ d : G.Dart, Sym2.lift ⟨f, hf⟩ d.edge :=
    Finset.sum_bij' (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) (fun d _ ↦ (d.fst, d.snd))
      (fun _ _ ↦ Finset.mem_univ _) (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hfib : (∑ d : G.Dart, Sym2.lift ⟨f, hf⟩ d.edge) = ∑ e ∈ G.edgeFinset,
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), Sym2.lift ⟨f, hf⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun d hd ↦
      by rw [(Finset.mem_filter.mp hd).2]
  rw [show (∑ u : V, ∑ v : V, @ite ℝ (G.Adj u v) (Classical.propDecidable _) (f u v) 0) =
      ∑ e ∈ G.edgeFinset, ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
        Sym2.lift ⟨f, hf⟩ e by convert hprod.trans (hdart.trans hfib), Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he ↦ by
    rw [Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_ofNat]

/-- Indicator spin-glass edge coupling sum $\sum_{\{u, v\} \in E(G)} \mathbf{1}\{\sigma(u) =
\sigma(v)\} J_{\{u, v\}}$. -/
noncomputable def spinGlassIndEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    @ite ℝ (G.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0

/-- Definitional unfolding of `ProbabilityTheory.spinGlassIndEnergy`. -/
theorem spinGlassIndEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (σ : V → Bool) : spinGlassIndEnergy G J σ = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      @ite ℝ (G.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0 := rfl

/-- Exact edge-finset sum formula for `ProbabilityTheory.spinGlassIndEnergy`. -/
theorem spinGlassIndEnergy_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : Sym2 V → ℝ) (σ : V → Bool) :
    spinGlassIndEnergy G J σ =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ if σ u = σ v then J s(u, v) else 0,
        fun u v ↦ by by_cases huv : σ u = σ v <;> simp [huv, Sym2.eq_swap, eq_comm]⟩ e := by
  have hsum := sum_adj_ite_eq_two_mul_sum_edgeFinset G
    (fun u v ↦ if σ u = σ v then J s(u, v) else 0)
    (fun u v ↦ by by_cases huv : σ u = σ v <;> simp [huv, Sym2.eq_swap, eq_comm])
  classical
  rw [spinGlassIndEnergy_def, show (∑ u : V, ∑ v : V,
      @ite ℝ (G.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0) =
      ∑ u : V, ∑ v : V, @ite ℝ (G.Adj u v) (Classical.propDecidable _)
        (if σ u = σ v then J s(u, v) else 0) 0 from
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases hadj : G.Adj u v <;> by_cases hspin : σ u = σ v <;> simp [hadj, hspin], hsum]
  ring

/-- Global spin flip `flipConfig` preserves `ProbabilityTheory.spinGlassIndEnergy`. -/
@[simp, grind =]
theorem spinGlassIndEnergy_flipConfig {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (σ : V → Bool) :
    spinGlassIndEnergy G J (flipConfig σ) = spinGlassIndEnergy G J σ := by
  classical
  simp only [spinGlassIndEnergy_def]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    by_cases hadj : G.Adj u v <;> by_cases huv : σ u = σ v <;> simp [hadj, huv, flipConfig_apply]

/-- Unnormalized indicator spin-glass Boltzmann weight
$\exp(\beta H^{\mathrm{ind}}_{G, J}(\sigma))$. -/
noncomputable def spinGlassIndWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (σ : V → Bool) : ℝ := Real.exp (β * spinGlassIndEnergy G J σ)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassIndWeight`. -/
theorem spinGlassIndWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (σ : V → Bool) :
    spinGlassIndWeight G J β σ = Real.exp (β * spinGlassIndEnergy G J σ) := rfl

/-- Every indicator spin-glass Boltzmann weight is strictly positive. -/
theorem spinGlassIndWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (σ : V → Bool) : 0 < spinGlassIndWeight G J β σ := Real.exp_pos _

/-- Finite-volume indicator spin-glass partition function $Z^{\mathrm{ind}}_{G, J, \beta}$. -/
noncomputable def spinGlassIndPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (spinGlassIndWeight G J β)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassIndPartition`. -/
theorem spinGlassIndPartition_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) : spinGlassIndPartition G J β = @Finset.sum (V → Bool) ℝ _
      (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool))) (spinGlassIndWeight G J β) := rfl

/-- The indicator spin-glass partition function is strictly positive on every finite graph. -/
theorem spinGlassIndPartition_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : 0 < spinGlassIndPartition G J β := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact Finset.sum_pos (fun σ _ ↦ spinGlassIndWeight_pos G J β σ) Finset.univ_nonempty

/-- At $\beta = 0$, the indicator spin-glass partition function equals $2^{|V|}$. -/
@[simp, grind =]
theorem spinGlassIndPartition_zero_beta {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) : spinGlassIndPartition G J 0 = (2 : ℝ) ^ Fintype.card V := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hw : ∀ σ : V → Bool, spinGlassIndWeight G J 0 σ = 1 :=
    fun σ ↦ by simp [spinGlassIndWeight_def]
  rw [spinGlassIndPartition_def, Finset.sum_congr rfl fun σ _ ↦ hw σ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card, Nat.card_fun,
    show Nat.card Bool = 2 from by simp, ← Fintype.card_eq_nat_card, Nat.cast_pow, Nat.cast_ofNat]

/-- Finite-volume indicator spin-glass Gibbs probability measure
$\mu^{\mathrm{ind}}_{G, J, \beta}$. -/
noncomputable def spinGlassGibbsMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ (spinGlassIndWeight G J β)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassGibbsMeasure`. -/
theorem spinGlassGibbsMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) : spinGlassGibbsMeasure G J β = @latticeGibbsMeasure (V → Bool)
      (Fintype.ofFinite (V → Bool)) _ (spinGlassIndWeight G J β) := rfl

/-- The indicator spin-glass Gibbs measure is a probability measure on `V → Bool`. -/
instance instIsProbabilityMeasureSpinGlassGibbsMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) :
    IsProbabilityMeasure (spinGlassGibbsMeasure G J β) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  exact isProbabilityMeasure_latticeGibbsMeasure
    (fun σ ↦ (spinGlassIndWeight_pos G J β σ).le) (spinGlassIndPartition_pos G J β)

/-- Real singleton probability under `ProbabilityTheory.spinGlassGibbsMeasure`. -/
@[simp, grind =]
theorem spinGlassGibbsMeasure_real_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (σ : V → Bool) :
    (spinGlassGibbsMeasure G J β).real {σ} =
      spinGlassIndWeight G J β σ / spinGlassIndPartition G J β := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  classical change (latticeGibbsMeasure (spinGlassIndWeight G J β)).real {σ} = _
  rw [latticeGibbsMeasure_real_apply (fun η ↦ (spinGlassIndWeight_pos G J β η).le)]
  simp [spinGlassIndPartition_def]

/-- `ℝ≥0∞`-valued singleton probability under `ProbabilityTheory.spinGlassGibbsMeasure`. -/
@[simp, grind =]
theorem spinGlassGibbsMeasure_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (σ : V → Bool) : spinGlassGibbsMeasure G J β {σ} =
      ENNReal.ofReal (spinGlassIndWeight G J β σ / spinGlassIndPartition G J β) := by
  rw [← spinGlassGibbsMeasure_real_singleton G J β σ, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma isingBoltzmannWeight_half_sym2EdgeMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (σ : V → Bool) :
    isingBoltzmannWeight (β / 2) (sym2EdgeMatrix G J) 0 σ =
      Real.exp (-β * ((1 / 4 : ℝ) * ∑ u : V, ∑ v : V, sym2EdgeMatrix G J u v)) *
        spinGlassIndWeight G J β σ := by
  classical
  rw [isingBoltzmannWeight_def, isingHamiltonian_def, spinGlassIndWeight_def,
    spinGlassIndEnergy_def, ← Real.exp_add]
  congr 1; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hpoint : (∑ u : V, ∑ v : V, sym2EdgeMatrix G J u v * isingSpin (σ u) * isingSpin (σ v)) =
      2 * (∑ u : V, ∑ v : V,
        @ite ℝ (G.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0) -
        ∑ u : V, ∑ v : V, sym2EdgeMatrix G J u v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [sym2EdgeMatrix_def, Matrix.of_apply]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, true_and]; cases σ u <;> cases σ v <;> simp <;> ring
    · simp only [hadj, ↓reduceIte, false_and, mul_zero, zero_mul, sub_self]
  rw [hpoint]; ring

/-- **Indicator-to-product spin-glass correspondence**: `spinGlassGibbsMeasure G J β` equals
`isingGibbsMeasure (β / 2) (sym2EdgeMatrix G J) 0`. -/
theorem spinGlassGibbsMeasure_eq_isingGibbsMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) :
    spinGlassGibbsMeasure G J β = isingGibbsMeasure (β / 2) (sym2EdgeMatrix G J) 0 := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  set c : ℝ := Real.exp (-β * ((1 / 4 : ℝ) * ∑ u : V, ∑ v : V, sym2EdgeMatrix G J u v))
  have hpart :
      isingPartition (β / 2) (sym2EdgeMatrix G J) 0 = c * spinGlassIndPartition G J β := by
    rw [isingPartition_def, spinGlassIndPartition_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ isingBoltzmannWeight_half_sym2EdgeMatrix G J β σ
  refine Measure.ext_iff_singleton.mpr fun σ ↦ ?_
  rw [spinGlassGibbsMeasure_singleton, isingGibbsMeasure_singleton,
    isingBoltzmannWeight_half_sym2EdgeMatrix G J β σ, hpart,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **Zero-field single-site spin symmetry** (real-valued form). -/
@[simp]
theorem spinGlassGibbsMeasure_real_eval_eq_half {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s : Bool) :
    (spinGlassGibbsMeasure G J β).real {σ : V → Bool | σ r = s} = 1 / 2 := by
  let A : Set (V → Bool) := {σ | σ r = s}; let B : Set (V → Bool) := {σ | σ r = !s}
  have hA : MeasurableSet A := (measurable_pi_apply r (measurableSet_singleton s) :
    MeasurableSet ((fun σ : V → Bool ↦ σ r) ⁻¹' {s}))
  have hB : MeasurableSet B := (measurable_pi_apply r (measurableSet_singleton !s) :
    MeasurableSet ((fun σ : V → Bool ↦ σ r) ⁻¹' {!s}))
  have hmap : (spinGlassGibbsMeasure G J β).map flipConfig = spinGlassGibbsMeasure G J β := by
    rw [spinGlassGibbsMeasure_eq_isingGibbsMeasure, map_flipConfig_isingGibbsMeasure_zero]
  have hAB : (spinGlassGibbsMeasure G J β).real A = (spinGlassGibbsMeasure G J β).real B := by
    simp only [measureReal_def]; rw [← show flipConfig ⁻¹' A = B from Set.ext fun σ ↦ by
      simp [A, B, flipConfig_apply, Bool.not_eq_eq_eq_not],
      ← Measure.map_apply measurable_flipConfig hA, hmap]
  have hadd :
      (spinGlassGibbsMeasure G J β).real A + (spinGlassGibbsMeasure G J β).real B = 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun σ h1 h2 ↦
        (by cases s <;> decide : s ≠ !s) (Eq.symm h1 |>.trans h2)) hB,
      show A ∪ B = Set.univ from Set.ext fun σ ↦ by
        simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        cases σ r <;> cases s <;> decide, probReal_univ]
  linarith

/-- **Zero-field single-site spin symmetry** (`ℝ≥0∞`-valued form). -/
@[simp]
theorem spinGlassGibbsMeasure_eval_eq_half {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (s : Bool) :
    spinGlassGibbsMeasure G J β {σ : V → Bool | σ r = s} = 1 / 2 := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    spinGlassGibbsMeasure_real_eval_eq_half, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end IndicatorSpinGlass

/-! ### 2. Conditional spin-glass sphere marginals and total variation distance -/

section SphereMarginalTV

/-- The finite sphere $S_G(r, h) = \{v \in V : \mathrm{edist}_G(r, v) = h\}$
at graph distance $h$. -/
noncomputable def spinGlassSphereFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V) (h : ℕ) : Finset V :=
  @Set.toFinset V {v : V | G.edist r v = h} (Fintype.ofFinite _)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassSphereFinset`. -/
theorem spinGlassSphereFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (h : ℕ) :
    spinGlassSphereFinset G r h =
      @Set.toFinset V {v : V | G.edist r v = h} (Fintype.ofFinite _) := rfl

/-- Membership characterization for `ProbabilityTheory.spinGlassSphereFinset`. -/
@[simp, grind =]
theorem mem_spinGlassSphereFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {r v : V} {h : ℕ} :
    v ∈ spinGlassSphereFinset G r h ↔ G.edist r v = h := by
  classical simp [spinGlassSphereFinset_def]

/-- Reachability-and-distance characterization of `ProbabilityTheory.spinGlassSphereFinset`. -/
theorem mem_spinGlassSphereFinset_iff_reachable_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r v : V} {h : ℕ} :
    v ∈ spinGlassSphereFinset G r h ↔ G.Reachable r v ∧ G.dist r v = h := by
  rw [mem_spinGlassSphereFinset]; refine ⟨fun hed ↦ ?_, fun ⟨hr, hd⟩ ↦ ?_⟩
  · have hr : G.Reachable r v := G.edist_ne_top_iff_reachable.mp (hed ▸ ENat.natCast_ne_top h)
    exact ⟨hr, by rw [← ENat.natCast_inj, hr.coe_dist_eq_edist, hed]⟩
  · rw [← hr.coe_dist_eq_edist, hd]

/-- At radius $h = 0$, `spinGlassSphereFinset G r 0` is the singleton `{r}`. -/
@[simp, grind =]
theorem spinGlassSphereFinset_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    spinGlassSphereFinset G r 0 = {r} := by
  ext v; rw [mem_spinGlassSphereFinset, Finset.mem_singleton, Nat.cast_zero,
    SimpleGraph.edist_eq_zero_iff, eq_comm]

private lemma measurable_restrictSphere {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V) (h : ℕ) :
    Measurable (fun (σ : V → Bool) (v : spinGlassSphereFinset G r h) ↦ σ v.1) :=
  measurable_pi_iff.mpr fun (v : spinGlassSphereFinset G r h) ↦ measurable_pi_apply v.1

/-- Conditional marginal law of spins on `spinGlassSphereFinset G r h` given $\sigma(r) = s$. -/
noncomputable def spinGlassCondSphereLaw {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool) :
    Measure (spinGlassSphereFinset G r h → Bool) :=
  ((spinGlassGibbsMeasure G J β)[|{σ : V → Bool | σ r = s}]).map
    (fun (σ : V → Bool) (v : spinGlassSphereFinset G r h) ↦ σ v.1)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassCondSphereLaw`. -/
theorem spinGlassCondSphereLaw_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) (s : Bool) : spinGlassCondSphereLaw G J β r h s =
      ((spinGlassGibbsMeasure G J β)[|{σ : V → Bool | σ r = s}]).map
        (fun (σ : V → Bool) (v : spinGlassSphereFinset G r h) ↦ σ v.1) := rfl

/-- `ProbabilityTheory.spinGlassCondSphereLaw` is a probability measure. -/
instance instIsProbabilityMeasureSpinGlassCondSphereLaw {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool) :
    IsProbabilityMeasure (spinGlassCondSphereLaw G J β r h s) := by
  have hcond : IsProbabilityMeasure ((spinGlassGibbsMeasure G J β)[|{σ : V → Bool | σ r = s}]) :=
    cond_isProbabilityMeasure (by simp)
  rw [spinGlassCondSphereLaw_def]; infer_instance

/-- Singleton probability under `ProbabilityTheory.spinGlassCondSphereLaw`. -/
theorem spinGlassCondSphereLaw_real_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool)
    (τ : spinGlassSphereFinset G r h → Bool) :
    (spinGlassCondSphereLaw G J β r h s).real {τ} = 2 * (spinGlassGibbsMeasure G J β).real
      {σ : V → Bool | σ r = s ∧ ∀ v : spinGlassSphereFinset G r h, σ v.1 = τ v} := by
  have hm : MeasurableSet
      ((fun (σ : V → Bool) (v : spinGlassSphereFinset G r h) ↦ σ v.1) ⁻¹' {τ}) :=
    (measurable_restrictSphere G r h) (measurableSet_singleton τ)
  rw [spinGlassCondSphereLaw_def, measureReal_def,
    Measure.map_apply (measurable_restrictSphere G r h) (measurableSet_singleton τ), cond,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.restrict_apply hm,
    ← measureReal_def, ← measureReal_def, spinGlassGibbsMeasure_real_eval_eq_half,
    show ((fun (σ : V → Bool) (v : spinGlassSphereFinset G r h) ↦ σ v.1) ⁻¹' {τ} ∩
      {σ : V → Bool | σ r = s}) =
      {σ : V → Bool | σ r = s ∧ ∀ v : spinGlassSphereFinset G r h, σ v.1 = τ v} from
    Set.ext fun σ ↦ by simp [funext_iff, and_comm]]
  norm_num

/-- Total variation distance between `spinGlassCondSphereLaw G J β r h true` and
`spinGlassCondSphereLaw G J β r h false`, normalized to $[0, 1]$. -/
noncomputable def spinGlassSphereTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) : ℝ :=
  ((spinGlassCondSphereLaw G J β r h true -
    spinGlassCondSphereLaw G J β r h false).toSignedMeasure.totalVariation Set.univ).toReal

/-- Definitional unfolding of `ProbabilityTheory.spinGlassSphereTV`. -/
theorem spinGlassSphereTV_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (r : V) (h : ℕ) :
    spinGlassSphereTV G J β r h = ((spinGlassCondSphereLaw G J β r h true -
      spinGlassCondSphereLaw G J β r h false).toSignedMeasure.totalVariation
        Set.univ).toReal := rfl

private lemma measure_le_of_singleton_le {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ ν : Measure α) (h : ∀ x : α, μ {x} ≤ ν {x}) : μ ≤ ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.le_iff.mpr fun t _ ↦ ?_
  let _ : DecidablePred (· ∈ t) := Classical.decPred _
  have ht : t = ⋃ x ∈ Finset.univ.filter (· ∈ t), ({x} : Set α) := by ext x; simp
  nth_rw 1 2 [ht]; rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun x _ ↦ measurableSet_singleton x), measure_biUnion_finset
    (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun x _ ↦ measurableSet_singleton x)]
  exact Finset.sum_le_sum fun x _ ↦ h x

private lemma tvDist_eq_sum_abs_of_finite {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν = ∑ x : α, |μ.real {x} - ν.real {x}| := by
  classical
  let s : Set α := {x | ν {x} ≤ μ {x}}
  have hle : ν.restrict s ≤ μ.restrict s := measure_le_of_singleton_le _ _ fun x ↦ by
    by_cases hx : x ∈ s
    · simp only [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_mem hx]
      exact hx
    · simp [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_notMem hx]
  have hge : μ.restrict sᶜ ≤ ν.restrict sᶜ := measure_le_of_singleton_le _ _ fun x ↦ by
    by_cases hx : x ∈ s
    · simp [Measure.restrict_apply (measurableSet_singleton x),
        Set.singleton_inter_of_notMem (Set.notMem_compl_iff.mpr hx)]
    · simp only [Measure.restrict_apply (measurableSet_singleton x),
        Set.singleton_inter_of_mem (Set.mem_compl hx)]
      exact le_of_not_ge hx
  have hhahn : IsHahnDecomposition ν μ s := ⟨(Set.toFinite _).measurableSet, hle, hge⟩
  rw [tvDist_comm, hhahn.tvDist_eq]
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidablePred (· ∈ sᶜ) := Classical.decPred _
  have hsum (ρ : Measure α) [IsFiniteMeasure ρ] (A : Set α) [DecidablePred (· ∈ A)] :
      ρ.real A = ∑ x ∈ Finset.univ.filter (· ∈ A), ρ.real {x} := by
    have hA : A = ⋃ x ∈ Finset.univ.filter (· ∈ A), ({x} : Set α) := by ext x; simp
    nth_rw 1 [hA]; exact measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun x _ ↦ measurableSet_singleton x)
  rw [hsum μ s, hsum ν s, hsum ν sᶜ, hsum μ sᶜ,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ Finset.univ.filter (· ∈ s), (μ.real {x} - ν.real {x})) =
      ∑ x ∈ Finset.univ.filter (· ∈ s), |μ.real {x} - ν.real {x}| :=
    Finset.sum_congr rfl fun x hx ↦ (abs_of_nonneg (sub_nonneg.mpr
      (ENNReal.toReal_mono (measure_ne_top _ _) (Finset.mem_filter.mp hx).2))).symm
  have h2 : (∑ x ∈ Finset.univ.filter (· ∈ sᶜ), (ν.real {x} - μ.real {x})) =
      ∑ x ∈ Finset.univ.filter (· ∉ s), |μ.real {x} - ν.real {x}| := by
    refine Finset.sum_congr (by ext x; simp) fun x hx ↦ ?_
    have hlt : μ.real {x} < ν.real {x} :=
      ENNReal.toReal_strict_mono (measure_ne_top _ _) (lt_of_not_ge (Finset.mem_filter.mp hx).2)
    rw [abs_of_neg (sub_neg.mpr hlt)]; ring
  convert (congrArg₂ (· + ·) h1 h2).trans (Finset.sum_filter_add_sum_filter_not _ _ _)

private lemma totalVariation_toSignedMeasure_univ {α : Type*} [MeasurableSpace α]
    (τ : Measure α) [IsFiniteMeasure τ] :
    (τ.toSignedMeasure.totalVariation Set.univ).toReal = τ.real Set.univ := by
  rw [SignedMeasure.totalVariation_eq_variation, show τ.toSignedMeasure.variation Set.univ =
      VectorMeasure.etvDist τ.toSignedMeasure (0 : Measure α).toSignedMeasure by
    simp [VectorMeasure.etvDist_zero_right], ← etvDist_eq_etvDist_toSignedMeasure, ← tvDist,
    tvDist_zero_right]

private lemma sub_measure_real_univ_eq_half_tvDist_of_finite {α : Type*} [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ - ν).real Set.univ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let τ : Measure α := Measure.sum fun x : α ↦ (μ {x} - ν {x}) • Measure.dirac x
  have hτ : ∀ x : α, τ {x} = μ {x} - ν {x} := fun x ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton x),
      tsum_eq_single x (fun y hy ↦ by simp [hy])]; simp
  have hsub : μ - ν = τ := le_antisymm
    (Measure.sub_le_of_le_add (measure_le_of_singleton_le _ _ fun x ↦ by
      simp only [add_apply, hτ, le_tsub_add]))
    (le_sInf fun d hd ↦ measure_le_of_singleton_le _ _ fun x ↦ by
      rw [hτ]; exact tsub_le_iff_right.mpr (by simpa using hd {x}))
  have hpt : ∀ x : α, (μ {x} - ν {x}).toReal =
      (1 / 2 : ℝ) * ((μ.real {x} - ν.real {x}) + |μ.real {x} - ν.real {x}|) := fun x ↦ by
    by_cases hle : ν {x} ≤ μ {x}
    · have hle' : ν.real {x} ≤ μ.real {x} := ENNReal.toReal_mono (measure_ne_top _ _) hle
      rw [ENNReal.toReal_sub_of_le hle (measure_ne_top _ _), abs_of_nonneg (sub_nonneg.mpr hle')]
      simp only [measureReal_def]; ring
    · have hlt : μ {x} < ν {x} := lt_of_not_ge hle
      have hlt' : μ.real {x} < ν.real {x} := ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt
      rw [tsub_eq_zero_of_le hlt.le, ENNReal.toReal_zero, abs_of_neg (sub_neg.mpr hlt')]; ring
  have hprob : ∀ ρ : Measure α, [IsProbabilityMeasure ρ] → (∑ x : α, ρ.real {x}) = 1 :=
    fun ρ _ ↦ by
      have huniv : (Set.univ : Set α) = ⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α) := by
        ext x; simp
      have hbi : ρ.real (⋃ x ∈ (Finset.univ : Finset α), ({x} : Set α)) =
          ∑ x ∈ (Finset.univ : Finset α), ρ.real {x} :=
        measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun x _ ↦ measurableSet_singleton x)
      rw [← probReal_univ (μ := ρ), huniv, hbi]
  rw [show (μ - ν).real Set.univ = ∑ x : α, (μ {x} - ν {x}).toReal from by
    rw [hsub, measureReal_def, Measure.sum_apply _ MeasurableSet.univ,
      ENNReal.tsum_toReal_eq (fun _ ↦ by simp [measure_ne_top]), tsum_fintype]; simp,
    tvDist_eq_sum_abs_of_finite]
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hprob μ, hprob ν, sub_self, zero_add]

/-- Equivalence between `ProbabilityTheory.spinGlassSphereTV` and half of
`MeasureTheory.tvDist`. -/
theorem spinGlassSphereTV_eq_half_tvDist {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) :
    spinGlassSphereTV G J β r h = (1 / 2 : ℝ) * MeasureTheory.tvDist
      (spinGlassCondSphereLaw G J β r h true) (spinGlassCondSphereLaw G J β r h false) := by
  rw [spinGlassSphereTV_def, totalVariation_toSignedMeasure_univ,
    sub_measure_real_univ_eq_half_tvDist_of_finite]

/-- Equivalence between `ProbabilityTheory.spinGlassSphereTV` and half the signed-measure total
variation of `μ⁺.toSignedMeasure - μ⁻.toSignedMeasure`. -/
theorem spinGlassSphereTV_eq_half_totalVariation_signedSub {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) :
    spinGlassSphereTV G J β r h = (1 / 2 : ℝ) *
      (((spinGlassCondSphereLaw G J β r h true).toSignedMeasure -
        (spinGlassCondSphereLaw G J β r h false).toSignedMeasure).totalVariation
          Set.univ).toReal := by
  rw [spinGlassSphereTV_eq_half_tvDist, tvDist, etvDist_eq_etvDist_toSignedMeasure,
    VectorMeasure.etvDist, SignedMeasure.totalVariation_eq_variation]

/-- Equivalence between `ProbabilityTheory.spinGlassSphereTV` and the $\ell^1$ half-sum. -/
theorem spinGlassSphereTV_eq_half_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) [Fintype (spinGlassSphereFinset G r h → Bool)] :
    spinGlassSphereTV G J β r h = (1 / 2 : ℝ) * ∑ τ : spinGlassSphereFinset G r h → Bool,
      |(spinGlassCondSphereLaw G J β r h true).real {τ} -
        (spinGlassCondSphereLaw G J β r h false).real {τ}| := by
  rw [spinGlassSphereTV_eq_half_tvDist, tvDist_eq_sum_abs_of_finite]

/-- Nonnegativity of `ProbabilityTheory.spinGlassSphereTV`. -/
theorem spinGlassSphereTV_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) : 0 ≤ spinGlassSphereTV G J β r h := by
  rw [spinGlassSphereTV_eq_half_tvDist]; exact mul_nonneg (by norm_num) tvDist_nonneg

/-- Upper bound `spinGlassSphereTV G J β r h ≤ 1`. -/
theorem spinGlassSphereTV_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) : spinGlassSphereTV G J β r h ≤ 1 := by
  rw [spinGlassSphereTV_eq_half_tvDist]
  linarith [(tvDist_le_add (μ := spinGlassCondSphereLaw G J β r h true)
    (ν := spinGlassCondSphereLaw G J β r h false)).trans (by rw [probReal_univ, probReal_univ])]

private lemma spinGlassSphereTV_eq_zero_of_uniform {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (hconst : ∀ σ : V → Bool, spinGlassIndWeight G J β σ = 1) :
    spinGlassSphereTV G J β r (h + 1) = 0 := by
  classical
  rw [spinGlassSphereTV_eq_half_tvDist]
  have hnot_mem : r ∉ spinGlassSphereFinset G r (h + 1) := by
    rw [mem_spinGlassSphereFinset, SimpleGraph.edist_self]
    exact fun heq ↦ Nat.succ_ne_zero h (Nat.cast_injective heq.symm)
  let flipAt : (V → Bool) → (V → Bool) := fun σ ↦ Function.update σ r (!σ r)
  have hinv : Function.Involutive flipAt := fun η ↦ by
    ext u; by_cases hur : u = r <;> simp [flipAt, hur]
  have hmap : (spinGlassGibbsMeasure G J β).map flipAt = spinGlassGibbsMeasure G J β :=
    Measure.ext_iff_singleton.mpr fun σ ↦ by
      have hpre : flipAt ⁻¹' {σ} = {flipAt σ} := by
        ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, hinv η], fun h ↦ by rw [h, hinv σ]⟩
      rw [Measure.map_apply (measurable_of_countable flipAt) (measurableSet_singleton σ), hpre,
        spinGlassGibbsMeasure_singleton, spinGlassGibbsMeasure_singleton,
        hconst (flipAt σ), hconst σ]
  have hlaw : spinGlassCondSphereLaw G J β r (h + 1) true =
      spinGlassCondSphereLaw G J β r (h + 1) false := by
    ext s hs
    have hmr : MeasurableSet {σ : V → Bool | σ r = true} :=
      (measurable_pi_apply r (measurableSet_singleton true) :
        MeasurableSet ((fun σ : V → Bool ↦ σ r) ⁻¹' {true}))
    have hmf : MeasurableSet {σ : V → Bool | σ r = false} :=
      (measurable_pi_apply r (measurableSet_singleton false) :
        MeasurableSet ((fun σ : V → Bool ↦ σ r) ⁻¹' {false}))
    rw [spinGlassCondSphereLaw_def, spinGlassCondSphereLaw_def,
      Measure.map_apply (measurable_restrictSphere G r (h + 1)) hs,
      Measure.map_apply (measurable_restrictSphere G r (h + 1)) hs, cond_apply hmr,
      cond_apply hmf, spinGlassGibbsMeasure_eval_eq_half, spinGlassGibbsMeasure_eval_eq_half]
    congr 1; nth_rw 1 [← hmap]
    rw [Measure.map_apply (measurable_of_countable flipAt)
        (hmr.inter ((measurable_restrictSphere G r (h + 1)) hs)),
      Set.preimage_inter, show flipAt ⁻¹' {σ : V → Bool | σ r = true} =
        {σ : V → Bool | σ r = false} from Set.ext fun σ ↦ by simp [flipAt],
      ← Set.preimage_comp, show (fun (σ : V → Bool) (v : spinGlassSphereFinset G r (h + 1)) ↦
        σ v.1) ∘ flipAt = fun (σ : V → Bool) (v : spinGlassSphereFinset G r (h + 1)) ↦ σ v.1 from
      funext fun σ ↦ funext fun v ↦ by
        have hv : v.1 ≠ r := fun heq ↦ hnot_mem (Eq.subst heq v.2)
        simp [flipAt, hv]]
  rw [hlaw, tvDist_self, mul_zero]

/-- At $\beta = 0$, the conditional $(h + 1)$-sphere total variation distance vanishes. -/
@[simp, grind =]
theorem spinGlassSphereTV_zero_beta_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (r : V) (h : ℕ) : spinGlassSphereTV G J 0 r (h + 1) = 0 :=
  spinGlassSphereTV_eq_zero_of_uniform G J 0 r h fun σ ↦ by simp [spinGlassIndWeight_def]

/-- At $J = 0$, the conditional $(h + 1)$-sphere total variation distance vanishes. -/
@[simp, grind =]
theorem spinGlassSphereTV_zero_coupling_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) : spinGlassSphereTV G 0 β r (h + 1) = 0 :=
  spinGlassSphereTV_eq_zero_of_uniform G 0 β r h fun σ ↦ by
    classical simp [spinGlassIndWeight_def, spinGlassIndEnergy_def]

end SphereMarginalTV

/-! ### 3. Random-matrix broadcasting and Kesten–Stigum thresholds -/

section KestenStigum

/-- Symmetric $2 \times 2$ broadcasting channel matrix on `Bool`. -/
noncomputable def spinGlassMatrix (β J : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦ (if a = b then Real.exp (β * J) else 1) / (Real.exp (β * J) + 1)

/-- Definitional unfolding of `ProbabilityTheory.spinGlassMatrix`. -/
theorem spinGlassMatrix_def (β J : ℝ) : spinGlassMatrix β J =
    Matrix.of fun a b ↦ (if a = b then Real.exp (β * J) else 1) / (Real.exp (β * J) + 1) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.spinGlassMatrix`. -/
@[simp, grind =]
theorem spinGlassMatrix_apply (β J : ℝ) (a b : Bool) : spinGlassMatrix β J a b =
    (if a = b then Real.exp (β * J) else 1) / (Real.exp (β * J) + 1) := rfl

/-- `ProbabilityTheory.spinGlassMatrix` is symmetric. -/
theorem spinGlassMatrix_symmetric (β J : ℝ) : (spinGlassMatrix β J).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, spinGlassMatrix_apply, eq_comm]

private lemma spinGlassMatrix_nonneg (β J : ℝ) (a b : Bool) : 0 ≤ spinGlassMatrix β J a b := by
  rw [spinGlassMatrix_apply]; split_ifs <;> positivity

private lemma spinGlassMatrix_le_one (β J : ℝ) (a b : Bool) : spinGlassMatrix β J a b ≤ 1 := by
  rw [spinGlassMatrix_apply]; have hpos : 0 < Real.exp (β * J) + 1 := by positivity
  split_ifs
  · exact (div_le_one hpos).mpr (by linarith)
  · exact (div_le_one hpos).mpr (by linarith [Real.exp_pos (β * J)])

/-- `ProbabilityTheory.spinGlassMatrix` is row-stochastic: every row sums to $1$. -/
@[grind =]
theorem spinGlassMatrix_row_sum (β J : ℝ) (a : Bool) :
    ∑ b : Bool, spinGlassMatrix β J a b = 1 := by
  have hpos : Real.exp (β * J) + 1 ≠ 0 := by positivity
  cases a <;> simp <;> field_simp [hpos] ; ring

/-- Measurability of $J \mapsto M(\beta, J)$. -/
@[fun_prop]
theorem measurable_spinGlassMatrix (β : ℝ) : Measurable (spinGlassMatrix β) :=
  Matrix.measurable_iff.mpr fun a b ↦ by simp only [spinGlassMatrix_apply]; fun_prop

/-- Second-moment broadcasting tensor $\Xi(\psi) = \mathbb{E}_{M \sim \psi}[M \otimes M]$. -/
noncomputable def ksTensor (ψ : Measure (Matrix Bool Bool ℝ)) :
    Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun p q ↦ ∫ M : Matrix Bool Bool ℝ, M p.1 q.1 * M p.2 q.2 ∂ψ

/-- Definitional unfolding of `ProbabilityTheory.ksTensor`. -/
theorem ksTensor_def (ψ : Measure (Matrix Bool Bool ℝ)) : ksTensor ψ =
    Matrix.of fun p q ↦ ∫ M : Matrix Bool Bool ℝ, M p.1 q.1 * M p.2 q.2 ∂ψ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.ksTensor`. -/
@[simp, grind =]
theorem ksTensor_apply (ψ : Measure (Matrix Bool Bool ℝ)) (p q : Bool × Bool) :
    ksTensor ψ p q = ∫ M : Matrix Bool Bool ℝ, M p.1 q.1 * M p.2 q.2 ∂ψ := rfl

/-- Orthogonal-to-marginals subspace $\mathcal{E} = \{z \in \mathbb{R}^{\mathrm{Bool} \times
\mathrm{Bool}} : \forall y,\ \langle z, \mathbf{1} \otimes y \rangle =
\langle z, y \otimes \mathbf{1} \rangle = 0\}$. -/
noncomputable def ksOrthoSubspace : Submodule ℝ (EuclideanSpace ℝ (Bool × Bool)) where
  carrier := {z | ∀ y : Bool → ℝ, inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.2)) = 0 ∧
    inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.1)) = 0}
  add_mem' ha hb y := by
    simp only [inner_add_left, (ha y).1, (hb y).1, (ha y).2, (hb y).2, add_zero, and_self]
  zero_mem' y := by simp
  smul_mem' c x hx y := by
    simp only [inner_smul_left, starRingEnd_apply, star_trivial, (hx y).1, (hx y).2,
      mul_zero, and_self]

/-- Definitional unfolding of `ProbabilityTheory.ksOrthoSubspace`. -/
theorem ksOrthoSubspace_def : (ksOrthoSubspace : Set (EuclideanSpace ℝ (Bool × Bool))) =
    {z | ∀ y : Bool → ℝ, inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.2)) = 0 ∧
      inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.1)) = 0} := rfl

/-- Membership characterization for `ProbabilityTheory.ksOrthoSubspace`. -/
@[simp, grind =]
theorem mem_ksOrthoSubspace {z : EuclideanSpace ℝ (Bool × Bool)} : z ∈ ksOrthoSubspace ↔
    ∀ y : Bool → ℝ, inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.2)) = 0 ∧
      inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.1)) = 0 := Iff.rfl

/-- Explicit four-coordinate characterization of `ProbabilityTheory.ksOrthoSubspace`. -/
theorem mem_ksOrthoSubspace_iff_coords {z : EuclideanSpace ℝ (Bool × Bool)} :
    z ∈ ksOrthoSubspace ↔ z (true, false) = -z (true, true) ∧
      z (false, true) = -z (true, true) ∧ z (false, false) = z (true, true) := by
  rw [mem_ksOrthoSubspace]
  have hr (y : Bool → ℝ) : inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.2)) =
      (z (true, true) + z (false, true)) * y true +
        (z (true, false) + z (false, false)) * y false := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, RCLike.inner_apply, conj_trivial]; ring
  have hl (y : Bool → ℝ) : inner ℝ z (WithLp.toLp 2 (fun p : Bool × Bool ↦ y p.1)) =
      (z (true, true) + z (true, false)) * y true +
        (z (false, true) + z (false, false)) * y false := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, RCLike.inner_apply, conj_trivial]; ring
  refine ⟨fun hz ↦ ?_, fun ⟨htf, hft, hff⟩ y ↦ ?_⟩
  · let δt : Bool → ℝ := fun b ↦ if b = true then 1 else 0
    let δf : Bool → ℝ := fun b ↦ if b = true then 0 else 1
    have h1 := (hz δt).1; have h2 := (hz δt).2; have h3 := (hz δf).1
    rw [hr δt] at h1; rw [hl δt] at h2; rw [hr δf] at h3
    simp only [δt, δf, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero, zero_add]
      at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [hr, hl, htf, hft, hff]; exact ⟨by ring, by ring⟩

/-- Nonnegativity of the Kesten–Stigum integrand. -/
theorem ksIntegrand_nonneg (β x : ℝ) : 0 ≤ ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 :=
  sq_nonneg _

/-- Strict upper bound $g_\beta(x) < 1$ on the Kesten–Stigum integrand. -/
theorem ksIntegrand_lt_one (β x : ℝ) :
    ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 < 1 := by
  have hexp : 0 < Real.exp (β * x) := Real.exp_pos _
  rw [div_pow, div_lt_one (by positivity)]; nlinarith

/-- Non-strict upper bound $g_\beta(x) \le 1$ on the Kesten–Stigum integrand. -/
theorem ksIntegrand_le_one (β x : ℝ) : ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ≤ 1 :=
  (ksIntegrand_lt_one β x).le

private lemma measurable_ksIntegrand (β : ℝ) :
    Measurable fun x : ℝ ↦ ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 := by fun_prop

/-- Integrability of the Kesten–Stigum integrand against any finite Borel measure $\phi$. -/
theorem integrable_ksIntegrand (β : ℝ) (φ : Measure ℝ) [IsFiniteMeasure φ] :
    Integrable (fun x : ℝ ↦ ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2) φ :=
  Integrable.of_bound (measurable_ksIntegrand β).aestronglyMeasurable 1 (ae_of_all φ fun x ↦ by
    rw [Real.norm_of_nonneg (ksIntegrand_nonneg β x)]; exact ksIntegrand_le_one β x)

/-- Quadratic form identity connecting `ksTensor (φ.map (spinGlassMatrix β))` on
`ksOrthoSubspace` to the Kesten–Stigum integral. -/
theorem ksTensor_map_spinGlassMatrix_inner (β : ℝ) (φ : Measure ℝ) [IsFiniteMeasure φ]
    {z : EuclideanSpace ℝ (Bool × Bool)} (hz : z ∈ ksOrthoSubspace) :
    (∑ p : Bool × Bool, ∑ q : Bool × Bool,
        z p * ksTensor (φ.map (spinGlassMatrix β)) p q * z q) =
      ‖z‖ ^ 2 * ∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ := by
  rcases mem_ksOrthoSubspace_iff_coords.mp hz with ⟨htf, hft, hff⟩
  have hint : ∀ p q : Bool × Bool,
      Integrable (fun x : ℝ ↦ spinGlassMatrix β x p.1 q.1 * spinGlassMatrix β x p.2 q.2) φ :=
    fun p q ↦ Integrable.of_bound (by simp only [spinGlassMatrix_apply]; fun_prop) 1
      (ae_of_all φ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (spinGlassMatrix_nonneg _ _ _ _),
          Real.norm_of_nonneg (spinGlassMatrix_nonneg _ _ _ _)]
        simpa using mul_le_mul (spinGlassMatrix_le_one _ _ _ _) (spinGlassMatrix_le_one _ _ _ _)
          (spinGlassMatrix_nonneg _ _ _ _) zero_le_one)
  have hentry : ∀ p q : Bool × Bool, ksTensor (φ.map (spinGlassMatrix β)) p q =
      ∫ x : ℝ, spinGlassMatrix β x p.1 q.1 * spinGlassMatrix β x p.2 q.2 ∂φ := fun p q ↦ by
    rw [ksTensor_apply, integral_map (measurable_spinGlassMatrix β).aemeasurable]
    exact ((Matrix.measurable_apply (i := p.1) (j := q.1)).mul
      (Matrix.measurable_apply (i := p.2) (j := q.2))).aestronglyMeasurable
  let f : ℝ → ℝ := fun x ↦ ∑ p : Bool × Bool, ∑ q : Bool × Bool,
    z p * (spinGlassMatrix β x p.1 q.1 * spinGlassMatrix β x p.2 q.2) * z q
  rw [show (∑ p : Bool × Bool, ∑ q : Bool × Bool,
        z p * ksTensor (φ.map (spinGlassMatrix β)) p q * z q) = ∫ x : ℝ, f x ∂φ from by
      simp_rw [hentry, ← integral_const_mul, ← integral_mul_const]
      simp_rw [fun p ↦ (integral_finsetSum Finset.univ fun q _ ↦
        ((hint p q).const_mul (z p)).mul_const (z q)).symm]
      exact (integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
        ((hint p q).const_mul (z p)).mul_const (z q)).symm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all φ fun x ↦ ?_)
  dsimp only [f]; rw [show ‖z‖ ^ 2 = 4 * z (true, true) ^ 2 from by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Real.norm_eq_abs, sq_abs, htf, hft, hff]
    ring]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, spinGlassMatrix_apply, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, htf, hft, hff]
  have hpos : Real.exp (β * x) + 1 ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Spin-glass Kesten–Stigum threshold in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def ksThreshold (β : ℝ) (φ : Measure ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ))⁻¹

/-- Definitional unfolding of `ProbabilityTheory.ksThreshold`. -/
theorem ksThreshold_def (β : ℝ) (φ : Measure ℝ) : ksThreshold β φ =
    (ENNReal.ofReal (∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ))⁻¹ := rfl

/-- Edwards–Anderson Kesten–Stigum threshold $\Delta_{\mathrm{EA}}(\beta) =
\Delta_{\mathrm{KS}}(\beta, \mathcal{N}(0, 1))$. -/
noncomputable def eaThreshold (β : ℝ) : ℝ≥0∞ := ksThreshold β (gaussianReal 0 1)

/-- Definitional unfolding of `ProbabilityTheory.eaThreshold`. -/
theorem eaThreshold_def (β : ℝ) : eaThreshold β = ksThreshold β (gaussianReal 0 1) := rfl

/-- For every $\beta \in \mathbb{R}$ and probability measure $\phi$,
$\Delta_{\mathrm{KS}}(\beta, \phi) \ge 1$. -/
theorem one_le_ksThreshold (β : ℝ) (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    1 ≤ ksThreshold β φ := by
  rw [ksThreshold_def, ENNReal.one_le_inv, ENNReal.ofReal_le_one]
  exact (integral_mono (integrable_ksIntegrand β φ) (integrable_const 1)
    (ksIntegrand_le_one β)).trans (by simp)

/-- At $\beta = 0$, $\Delta_{\mathrm{KS}}(0, \phi) = \top$. -/
@[simp, grind =]
theorem ksThreshold_zero_beta (φ : Measure ℝ) : ksThreshold 0 φ = ⊤ := by simp [ksThreshold_def]

/-- For the Dirac point mass $\delta_0$, $\Delta_{\mathrm{KS}}(\beta, \delta_0) = \top$. -/
@[simp, grind =]
theorem ksThreshold_dirac_zero (β : ℝ) : ksThreshold β (Measure.dirac 0) = ⊤ := by
  rw [ksThreshold_def, integral_dirac _ 0]; simp

/-- For every $\beta \in \mathbb{R}$, $\Delta_{\mathrm{EA}}(\beta) > 1$. -/
theorem one_lt_eaThreshold (β : ℝ) : 1 < eaThreshold β := by
  rw [eaThreshold_def, ksThreshold_def, ENNReal.one_lt_inv, ENNReal.ofReal_lt_one]
  set f : ℝ → ℝ := fun x ↦ ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2
  have hf : Integrable f (gaussianReal 0 1) := integrable_ksIntegrand β (gaussianReal 0 1)
  have hpos : 0 < ∫ x : ℝ, (1 - f x) ∂gaussianReal 0 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x ↦ (sub_pos.mpr (ksIntegrand_lt_one β x)).le)
        ((integrable_const 1).sub hf), Set.eq_univ_iff_forall.mpr fun x ↦
        Function.mem_support.mpr (sub_pos.mpr (ksIntegrand_lt_one β x)).ne', measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const 1) hf, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- For every $\beta > 0$, $\Delta_{\mathrm{EA}}(\beta) < \top$. -/
theorem eaThreshold_lt_top {β : ℝ} (hβ : 0 < β) : eaThreshold β < ⊤ := by
  rw [eaThreshold_def, ksThreshold_def, ENNReal.inv_lt_top, ENNReal.ofReal_pos]
  set f : ℝ → ℝ := fun x ↦ ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2
  have hsupp : Function.support f = ({0} : Set ℝ)ᶜ := by
    ext x; simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Set.mem_singleton_iff, f]
    have hden : 1 + Real.exp (β * x) ≠ 0 := by positivity
    rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, eq_comm,
      Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hβ.ne']
  have h0 : (gaussianReal 0 (1 : ℝ≥0)) {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero {0} _ Real.volume_singleton
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (ksIntegrand_nonneg β))
      (integrable_ksIntegrand β _), hsupp,
    measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ, tsub_zero]
  exact zero_lt_one

end KestenStigum

/-! ### 4. Finite Ulam–Harris trees, tree spin glasses, reconstruction, and condensation -/

section TreeAndGraphReconstruction

/-- Root vertex `[]` of the height-$h$ Ulam–Harris ball `ulamHarrisBallFinset ω h`. -/
def ulamHarrisTreeRoot (ω : List ℕ → ℕ) (h : ℕ) : ulamHarrisBallFinset ω h :=
  ⟨[], mem_ulamHarrisBallFinset.mpr ⟨Nat.zero_le h, ulamHarrisAlive_nil ω⟩⟩

/-- Underlying word of `ProbabilityTheory.ulamHarrisTreeRoot` is `[]`. -/
theorem ulamHarrisTreeRoot_coe (ω : List ℕ → ℕ) (h : ℕ) :
    (ulamHarrisTreeRoot ω h : List ℕ) = [] := rfl

/-- Finite simple graph induced by `configTreeGraph ω` on `ulamHarrisBallFinset ω h`. -/
def ulamHarrisTreeGraph (ω : List ℕ → ℕ) (h : ℕ) : SimpleGraph (ulamHarrisBallFinset ω h) :=
  (configTreeGraph ω).induce (ulamHarrisBallFinset ω h : Set (List ℕ))

/-- Definitional unfolding of `ProbabilityTheory.ulamHarrisTreeGraph`. -/
theorem ulamHarrisTreeGraph_def (ω : List ℕ → ℕ) (h : ℕ) : ulamHarrisTreeGraph ω h =
    (configTreeGraph ω).induce (ulamHarrisBallFinset ω h : Set (List ℕ)) := rfl

/-- Adjacency in `ProbabilityTheory.ulamHarrisTreeGraph` coincides with `ulamHarrisGraph`. -/
@[simp, grind =]
theorem ulamHarrisTreeGraph_adj {ω : List ℕ → ℕ} {h : ℕ} {u v : ulamHarrisBallFinset ω h} :
    (ulamHarrisTreeGraph ω h).Adj u v ↔ ulamHarrisGraph.Adj u.1 v.1 := by
  rw [ulamHarrisTreeGraph_def, SimpleGraph.induce_adj, configTreeGraph_adj]
  exact ⟨fun hadj ↦ hadj.2.2,
    fun hadj ↦ ⟨(mem_ulamHarrisBallFinset.mp u.2).2, (mem_ulamHarrisBallFinset.mp v.2).2, hadj⟩⟩

/-- Computable decidability of adjacency in `ProbabilityTheory.ulamHarrisTreeGraph`. -/
@[instance_reducible]
def instDecidableRelUlamHarrisTreeGraphAdj (ω : List ℕ → ℕ) (h : ℕ) :
    DecidableRel (ulamHarrisTreeGraph ω h).Adj :=
  fun u v ↦ decidable_of_iff (ulamHarrisGraph.Adj u.1 v.1) ulamHarrisTreeGraph_adj.symm

attribute [instance] instDecidableRelUlamHarrisTreeGraphAdj

private def ulamHarrisBallRootWalkAux (ω : List ℕ → ℕ) (h : ℕ) :
    ∀ u : ulamHarrisBallFinset ω h,
      {p : (ulamHarrisTreeGraph ω h).Walk (ulamHarrisTreeRoot ω h) u // p.length = u.1.length}
  | ⟨w, hw⟩ => List.reverseRecOn w
      (motive := fun x ↦ ∀ hx : x ∈ ulamHarrisBallFinset ω h, {p :
        (ulamHarrisTreeGraph ω h).Walk (ulamHarrisTreeRoot ω h) ⟨x, hx⟩ // p.length = x.length})
      (fun _ ↦ ⟨SimpleGraph.Walk.nil, rfl⟩)
      (fun v i ih hvi ↦ by
        have hvi' := mem_ulamHarrisBallFinset.mp hvi
        have hv : v ∈ ulamHarrisBallFinset ω h := mem_ulamHarrisBallFinset.mpr
          ⟨le_trans (by simp) hvi'.1, ulamHarrisAlive_of_prefix ⟨[i], rfl⟩ hvi'.2⟩
        exact ⟨(ih hv).1.append (SimpleGraph.Walk.cons
          (ulamHarrisTreeGraph_adj.mpr (ulamHarrisGraph_adj_snoc v i)) SimpleGraph.Walk.nil),
          by simp [(ih hv).2]⟩) hw

private lemma walk_length_ge_of_le_ulamHarrisGraph {G : SimpleGraph (List ℕ)}
    (hle : G ≤ ulamHarrisGraph) {u v : List ℕ} (p : G.Walk u v) :
    v.length ≤ u.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hab : b.length ≤ a.length + 1 := by
      rcases ulamHarrisGraph_adj.mp (hle hadj) with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp ; omega
    rw [SimpleGraph.Walk.length_cons]; omega

/-- `ProbabilityTheory.ulamHarrisTreeGraph ω h` is a tree for all $\omega$ and $h$. -/
theorem isTree_ulamHarrisTreeGraph (ω : List ℕ → ℕ) (h : ℕ) :
    (ulamHarrisTreeGraph ω h).IsTree :=
  ⟨{ preconnected := fun u v ↦ ((ulamHarrisBallRootWalkAux ω h u).1.reverse.append
        (ulamHarrisBallRootWalkAux ω h v).1).reachable
     nonempty := ⟨ulamHarrisTreeRoot ω h⟩ }, (isAcyclic_configTreeGraph ω).induce _⟩

/-- Exact extended geodesic distance from `ulamHarrisTreeRoot ω h` to $u$. -/
@[simp, grind =]
theorem edist_ulamHarrisTreeRoot (ω : List ℕ → ℕ) (h : ℕ) (u : ulamHarrisBallFinset ω h) :
    (ulamHarrisTreeGraph ω h).edist (ulamHarrisTreeRoot ω h) u = u.1.length := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · simpa only [(ulamHarrisBallRootWalkAux ω h u).2] using
      SimpleGraph.edist_le (ulamHarrisBallRootWalkAux ω h u).1
  · let q : (configTreeGraph ω).Walk [] u.1 :=
      p.map (SimpleGraph.Embedding.induce (ulamHarrisBallFinset ω h : Set (List ℕ))).toHom
    have hwalk := walk_length_ge_of_le_ulamHarrisGraph (configTreeGraph_le_ulamHarrisGraph ω) q
    have hlen : q.length = p.length := SimpleGraph.Walk.length_map _ _
    rw [List.length_nil, zero_add, hlen] at hwalk
    exact Nat.cast_le.mpr hwalk

/-- Exact geodesic distance from `ulamHarrisTreeRoot ω h` to $u$. -/
@[simp, grind =]
theorem dist_ulamHarrisTreeRoot (ω : List ℕ → ℕ) (h : ℕ) (u : ulamHarrisBallFinset ω h) :
    (ulamHarrisTreeGraph ω h).dist (ulamHarrisTreeRoot ω h) u = u.1.length := by
  rw [SimpleGraph.dist, edist_ulamHarrisTreeRoot, ENat.toNat_natCast]

/-- Product coupling measure $\bigotimes_{e \in \mathrm{Sym}^2(V)} \phi$. -/
noncomputable def treeSpinGlassMeasure (V : Type*) [Fintype (Sym2 V)] (φ : Measure ℝ) :
    Measure (Sym2 V → ℝ) := Measure.pi (fun _ : Sym2 V ↦ φ)

/-- Definitional unfolding of `ProbabilityTheory.treeSpinGlassMeasure`. -/
theorem treeSpinGlassMeasure_def (V : Type*) [Fintype (Sym2 V)] (φ : Measure ℝ) :
    treeSpinGlassMeasure V φ = Measure.pi (fun _ : Sym2 V ↦ φ) := rfl

/-- `ProbabilityTheory.treeSpinGlassMeasure` is a probability measure when $\phi$ is. -/
instance instIsProbabilityMeasureTreeSpinGlassMeasure (V : Type*) [Fintype (Sym2 V)]
    (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (treeSpinGlassMeasure V φ) := by
  rw [treeSpinGlassMeasure_def]; infer_instance

private lemma integral_le_one_of_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (ae_of_all μ hf0) (integrable_const 1) (ae_of_all μ hf1)).trans (by simp)

/-- Expected height-$h$ sphere total variation distance on the regular $\Delta$-ary tree. -/
noncomputable def deltaArySpinGlassExpectedTV (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) : ℝ :=
  ∫ J : Sym2 (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) → ℝ,
    spinGlassSphereTV (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h) J β
      (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) h
    ∂treeSpinGlassMeasure (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) φ

/-- Definitional unfolding of `ProbabilityTheory.deltaArySpinGlassExpectedTV`. -/
theorem deltaArySpinGlassExpectedTV_def (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) :
    deltaArySpinGlassExpectedTV Δ β φ h = ∫ J : Sym2 (ulamHarrisBallFinset
      (fun _ : List ℕ ↦ Δ) h) → ℝ, spinGlassSphereTV (ulamHarrisTreeGraph
        (fun _ : List ℕ ↦ Δ) h) J β (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) φ := rfl

/-- Reconstruction predicate for the disordered spin-glass model on the $\Delta$-ary tree. -/
def DeltaArySpinGlassReconstruction (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) : Prop :=
  0 < Filter.limsup (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop

/-- Definitional unfolding of `ProbabilityTheory.DeltaArySpinGlassReconstruction`. -/
theorem deltaArySpinGlassReconstruction_def (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) :
    DeltaArySpinGlassReconstruction Δ β φ = (0 < Filter.limsup
      (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop) := rfl

/-- Characterization of `ProbabilityTheory.DeltaArySpinGlassReconstruction`. -/
@[simp, grind =]
theorem deltaArySpinGlassReconstruction_iff (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) :
    DeltaArySpinGlassReconstruction Δ β φ ↔ 0 < Filter.limsup
      (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop := Iff.rfl

/-- Expected height-$h$ sphere total variation distance on a Galton–Watson tree. -/
noncomputable def gwSpinGlassExpectedTV (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) : ℝ :=
  ∫ ω : List ℕ → ℕ, (∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
    spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
    ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) ∂gwTreeMeasure ζ

/-- Definitional unfolding of `ProbabilityTheory.gwSpinGlassExpectedTV`. -/
theorem gwSpinGlassExpectedTV_def (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) :
    gwSpinGlassExpectedTV ζ β φ h = ∫ ω : List ℕ → ℕ, (∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
      spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) ∂gwTreeMeasure ζ := rfl

private lemma measurableSet_ulamHarrisAlive (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | ulamHarrisAlive ω u = true} := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v _ ih =>
    simp_rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq]
    exact ih.inter (measurableSet_lt measurable_const (measurable_pi_apply v))

private lemma measurable_ulamHarrisBallFinset (h : ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ulamHarrisBallFinset ω h := by
  rw [measurable_finset_iff]; intro u
  change Measurable (· ∈ {ω : List ℕ → ℕ | u ∈ ulamHarrisBallFinset ω h})
  rw [measurable_mem]; simp_rw [mem_ulamHarrisBallFinset]
  exact (by by_cases hu : u.length ≤ h <;> simp [hu] :
    MeasurableSet {ω : List ℕ → ℕ | u.length ≤ h}).inter (measurableSet_ulamHarrisAlive u)

private lemma measurableSingletonClass_finset_list_nat :
    MeasurableSingletonClass (Finset (List ℕ)) where
  measurableSet_singleton S := by
    rw [show ({S} : Set (Finset (List ℕ))) = (⋂ u ∈ S, {s : Finset (List ℕ) | u ∈ s}) ∩
        (⋂ u ∈ (Set.univ \ (S : Set (List ℕ))), {s : Finset (List ℕ) | u ∉ s}) from by
      ext s; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe,
        Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and]; rw [Finset.ext_iff]
      exact ⟨fun hs ↦ ⟨fun u hu ↦ (hs u).mpr hu, fun u hu ↦ mt (hs u).mp hu⟩,
        fun ⟨h1, h2⟩ u ↦ ⟨fun hu ↦ by_contra fun huS ↦ h2 u huS hu, fun hu ↦ h1 u hu⟩⟩]
    exact MeasurableSet.inter
      (MeasurableSet.biInter S.countable_toSet fun u _ ↦ measurableSet_mem_finset u)
      (MeasurableSet.biInter (Set.to_countable _) fun u _ ↦ (measurableSet_mem_finset u).compl)

/-- Measurability of the tree-quenched sphere TV integrand in $\omega : \mathrm{List}\;\mathbb{N}
\to \mathbb{N}$. -/
@[fun_prop]
theorem measurable_gwSpinGlassExpectedTV_integrand (β : ℝ) (φ : Measure ℝ) (h : ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
      spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ := by
  classical
  have : MeasurableSingletonClass (Finset (List ℕ)) := measurableSingletonClass_finset_list_nat
  let F : Finset (List ℕ) → ℝ := fun S ↦ if h0 : [] ∈ S then ∫ J : Sym2 S → ℝ,
    spinGlassSphereTV (ulamHarrisGraph.induce (S : Set (List ℕ))) J β ⟨[], h0⟩ h
    ∂treeSpinGlassMeasure S φ else 0
  rw [show (fun ω : List ℕ → ℕ ↦ ∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
      spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) =
      F ∘ (fun ω ↦ ulamHarrisBallFinset ω h) from funext fun ω ↦ by
    simp only [Function.comp_apply, F, dite_eq_left
      (mem_ulamHarrisBallFinset.mpr ⟨Nat.zero_le h, ulamHarrisAlive_nil ω⟩),
      show ulamHarrisTreeGraph ω h = ulamHarrisGraph.induce
        (ulamHarrisBallFinset ω h : Set (List ℕ)) from by ext u v; simp, ulamHarrisTreeRoot]]
  exact (measurable_of_countable F).comp (measurable_ulamHarrisBallFinset h)

/-- Integrability of the tree-quenched sphere TV integrand against `gwTreeMeasure ζ`. -/
theorem integrable_gwSpinGlassExpectedTV_integrand (ζ : Measure ℕ) [IsProbabilityMeasure ζ]
    (β : ℝ) (φ : Measure ℝ) [IsProbabilityMeasure φ] (h : ℕ) :
    Integrable (fun ω : List ℕ → ℕ ↦ ∫ J : Sym2 (ulamHarrisBallFinset ω h) → ℝ,
      spinGlassSphereTV (ulamHarrisTreeGraph ω h) J β (ulamHarrisTreeRoot ω h) h
      ∂treeSpinGlassMeasure (ulamHarrisBallFinset ω h) φ) (gwTreeMeasure ζ) :=
  Integrable.of_bound (measurable_gwSpinGlassExpectedTV_integrand β φ h).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h)]
      exact integral_le_one_of_le_one _
        (fun J ↦ spinGlassSphereTV_nonneg _ J β _ h) (fun J ↦ spinGlassSphereTV_le_one _ J β _ h))

/-- Nonnegativity of `ProbabilityTheory.gwSpinGlassExpectedTV`. -/
theorem gwSpinGlassExpectedTV_nonneg (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) :
    0 ≤ gwSpinGlassExpectedTV ζ β φ h :=
  integral_nonneg fun _ ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h

/-- Upper bound `gwSpinGlassExpectedTV ζ β φ h ≤ 1` for probability measures $\zeta$ and
$\phi$. -/
theorem gwSpinGlassExpectedTV_le_one (ζ : Measure ℕ) [IsProbabilityMeasure ζ]
    (β : ℝ) (φ : Measure ℝ) [IsProbabilityMeasure φ] (h : ℕ) :
    gwSpinGlassExpectedTV ζ β φ h ≤ 1 :=
  integral_le_one_of_le_one _ (fun _ ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β _ h)
    (fun _ ↦ integral_le_one_of_le_one _
      (fun J ↦ spinGlassSphereTV_nonneg _ J β _ h) (fun J ↦ spinGlassSphereTV_le_one _ J β _ h))

/-- Reconstruction predicate for the disordered spin-glass model on a Galton–Watson tree. -/
def GWSpinGlassReconstruction (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) : Prop :=
  0 < Filter.limsup (gwSpinGlassExpectedTV ζ β φ) Filter.atTop

/-- Definitional unfolding of `ProbabilityTheory.GWSpinGlassReconstruction`. -/
theorem gwSpinGlassReconstruction_def (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) :
    GWSpinGlassReconstruction ζ β φ =
      (0 < Filter.limsup (gwSpinGlassExpectedTV ζ β φ) Filter.atTop) := rfl

/-- Characterization of `ProbabilityTheory.GWSpinGlassReconstruction`. -/
@[simp, grind =]
theorem gwSpinGlassReconstruction_iff (ζ : Measure ℕ) (β : ℝ) (φ : Measure ℝ) :
    GWSpinGlassReconstruction ζ β φ ↔
      0 < Filter.limsup (gwSpinGlassExpectedTV ζ β φ) Filter.atTop := Iff.rfl

/-- Clamped edge probability $p_n(d) = \max(0, \min(d / n, 1)) \in [0, 1]$ for $G(n, d/n)$. -/
noncomputable def eaEdgeProb (d : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min (d / (n : ℝ)) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Coercion of `ProbabilityTheory.eaEdgeProb` to $\mathbb{R}$. -/
@[simp, grind =]
theorem eaEdgeProb_coe (d : ℝ) (n : ℕ) : (eaEdgeProb d n : ℝ) = max 0 (min (d / (n : ℝ)) 1) := rfl

/-- Expected conditional $h$-sphere total variation distance of the diluted Edwards–Anderson model
on $G(n, p_n)$ averaged over a uniformly chosen vertex $x \in \mathrm{Fin}\;n$. -/
noncomputable def eaGraphExpectedSphereTV (d β : ℝ) (n h : ℕ) : ℝ := (1 / (n : ℝ)) *
  ∑ x : Fin n, ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ, spinGlassSphereTV G J β x h
    ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
    ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)

/-- Definitional unfolding of `ProbabilityTheory.eaGraphExpectedSphereTV`. -/
theorem eaGraphExpectedSphereTV_def (d β : ℝ) (n h : ℕ) : eaGraphExpectedSphereTV d β n h =
    (1 / (n : ℝ)) * ∑ x : Fin n, ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
      spinGlassSphereTV G J β x h ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) := rfl

/-- Nonnegativity of `ProbabilityTheory.eaGraphExpectedSphereTV`. -/
theorem eaGraphExpectedSphereTV_nonneg (d β : ℝ) (n h : ℕ) :
    0 ≤ eaGraphExpectedSphereTV d β n h :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg _ J β x h)

/-- Upper bound `eaGraphExpectedSphereTV d β n h ≤ 1` for all parameters. -/
theorem eaGraphExpectedSphereTV_le_one (d β : ℝ) (n h : ℕ) :
    eaGraphExpectedSphereTV d β n h ≤ 1 := by
  rw [eaGraphExpectedSphereTV_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_one]
    exact (Finset.sum_le_sum fun x _ ↦ integral_le_one_of_le_one _
      (fun G ↦ integral_nonneg fun J ↦ spinGlassSphereTV_nonneg G J β x h)
      (fun G ↦ integral_le_one_of_le_one _ (fun J ↦ spinGlassSphereTV_nonneg G J β x h)
        (fun J ↦ spinGlassSphereTV_le_one G J β x h))).trans (by simp)

/-- Asymptotic sphere reconstruction predicate for the diluted Edwards–Anderson model on
$G(n, d/n)$: $\limsup_{h \to \infty} \liminf_{n \to \infty} T_{n, h}(d, \beta) > 0$. -/
def EAGraphReconstruction (d β : ℝ) : Prop := 0 < Filter.limsup (fun h : ℕ ↦
  Filter.liminf (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop) Filter.atTop

/-- Definitional unfolding of `ProbabilityTheory.EAGraphReconstruction`. -/
theorem eaGraphReconstruction_def (d β : ℝ) : EAGraphReconstruction d β = (0 < Filter.limsup
    (fun h : ℕ ↦ Filter.liminf (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop)
      Filter.atTop) := rfl

/-- Characterization of `ProbabilityTheory.EAGraphReconstruction`. -/
@[simp, grind =]
theorem eaGraphReconstruction_iff (d β : ℝ) : EAGraphReconstruction d β ↔ 0 < Filter.limsup
    (fun h : ℕ ↦ Filter.liminf (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop)
      Filter.atTop := Iff.rfl

/-- Reconstruction threshold $d_{\mathrm{recon}}(\beta) \in \mathbb{R}_{\ge 0}^\infty$ for the
diluted Edwards–Anderson model on $G(n, d/n)$. -/
noncomputable def eaGraphReconThreshold (β : ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ) (_ : 0 < d) (_ : EAGraphReconstruction d β), ENNReal.ofReal d

/-- Definitional unfolding of `ProbabilityTheory.eaGraphReconThreshold`. -/
theorem eaGraphReconThreshold_def (β : ℝ) : eaGraphReconThreshold β =
    ⨅ (d : ℝ) (_ : 0 < d) (_ : EAGraphReconstruction d β), ENNReal.ofReal d := rfl

/-- Quenched free energy density of the diluted Edwards–Anderson model on $G(n, d/n)$. -/
noncomputable def eaQuenchedFreeEnergy (β d : ℝ) : ℝ := Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
  ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassIndPartition G J β)
    ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
    ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)) Filter.atTop

/-- Definitional unfolding of `ProbabilityTheory.eaQuenchedFreeEnergy`. -/
theorem eaQuenchedFreeEnergy_def (β d : ℝ) : eaQuenchedFreeEnergy β d = Filter.limsup
    (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
      Real.log (spinGlassIndPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)) Filter.atTop := rfl

/-- Replica-symmetry-breaking condensation threshold $d_{\mathrm{cond}}(\beta) \in
\mathbb{R}_{\ge 0}^\infty$ of the diluted Edwards–Anderson model. -/
noncomputable def eaCondThreshold (β : ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ) (_ : 0 < d) (_ : ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) d), ENNReal.ofReal d

/-- Definitional unfolding of `ProbabilityTheory.eaCondThreshold`. -/
theorem eaCondThreshold_def (β : ℝ) : eaCondThreshold β = ⨅ (d : ℝ) (_ : 0 < d)
    (_ : ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) d), ENNReal.ofReal d := rfl

end TreeAndGraphReconstruction

end ProbabilityTheory
