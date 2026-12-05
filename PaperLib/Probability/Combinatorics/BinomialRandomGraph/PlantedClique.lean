module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# The Planted Clique Distribution, Bollobás–Erdős Uniqueness, and the Planted Clique Conjecture

This module formalizes the canonical Planted Clique probability model $\mathcal{G}(V, k, p)$
(Jerrum 1992; Kučera 1995), proves unconditional Bollobás–Erdős uniqueness of the planted
$k$-clique above the $2 \log_2 m$ clique threshold at edge probability $1 / 2$, and states the
canonical average-case `SimpleGraph.PlantedCliqueConjecture` over deterministic polynomial-time
multi-stack Turing machines (`Computability.ComputableInPolyTime`) under standard Lean axioms:

1. **Deterministic clique planting and conditional/joint/marginal laws**:
   `SimpleGraph.plantClique S G₀` adjoins all edges on a finite vertex subset `S` to `G₀`, yielding
   the conditional measure `SimpleGraph.plantedCliqueGiven V p S`, the uniform $k$-subset joint law
   `SimpleGraph.plantedCliqueJointMeasure V k p`, and its graph marginal
   `SimpleGraph.plantedCliqueMeasure V k p`, together with normalization, boundary reductions at
   `k = 0`, `k = 1`, and `k = Fintype.card V`, and almost-sure $k$-clique support.
2. **Unconditional Bollobás–Erdős uniqueness of the planted clique**:
   the fair edge parameter `SimpleGraph.halfProb`, the hard regime
   `SimpleGraph.IsPlantedCliqueRegime` ($k_m \ge (2 + \varepsilon)\log_2 m$ and
   $k_m / \sqrt{m} \to 0$) with explicit schedule witness `SimpleGraph.plantedCliqueLogSchedule`,
   and first-moment union bounds proving that the planted $k_m$-clique is asymptotically almost
   surely the unique $k_m$-clique of the sampled graph
   (`SimpleGraph.tendsto_plantedClique_unique_one` and
   `SimpleGraph.tendsto_plantedCliqueMeasure_unique_one`).
3. **Canonical Planted Clique Conjecture, equivalences, truncation, and boundary sharpness**:
   `SimpleGraph.PlantedCliqueConjectureAt` and `SimpleGraph.PlantedCliqueConjecture`, equivalence
   with exact recovery of the planted subset
   (`SimpleGraph.plantedCliqueConjectureAt_iff_recover_planted`), deterministic polynomial-time
   bit-list truncation (`SimpleGraph.truncateTrueBits`) reducing exact-$k$ recovery to size-$\ge k$
   clique output (`SimpleGraph.plantedCliqueConjectureAt_iff_isClique_le_card`), refutation by any
   deterministic polynomial-time promise clique finder
   (`SimpleGraph.not_plantedCliqueConjecture_of_promise_finder`), and unconditional polynomial-time
   recovery at the degenerate boundaries `k = 0` and `k = m`.

## Main declarations

- **Clique planting & measures**: `SimpleGraph.plantClique`, `SimpleGraph.plantedCliqueGiven`,
  `SimpleGraph.plantedCliqueJointMeasure`, `SimpleGraph.plantedCliqueMeasure`,
  `SimpleGraph.isProbabilityMeasure_plantedCliqueJointMeasure`,
  `SimpleGraph.isProbabilityMeasure_plantedCliqueMeasure`,
  `SimpleGraph.plantedCliqueMeasure_exists_isNClique_eq_one`,
  `SimpleGraph.plantedCliqueMeasure_zero_eq_binomialRandomMeasure`,
  `SimpleGraph.plantedCliqueMeasure_card_eq_dirac_top`.
- **Hard regime & Bollobás–Erdős uniqueness**: `SimpleGraph.halfProb`,
  `SimpleGraph.IsPlantedCliqueRegime`, `SimpleGraph.plantedCliqueLogSchedule`,
  `SimpleGraph.isPlantedCliqueRegime_plantedCliqueLogSchedule`,
  `SimpleGraph.tendsto_plantedClique_unique_one`,
  `SimpleGraph.tendsto_plantedCliqueMeasure_unique_one`.
- **Planted Clique Conjecture & polynomial-time reductions**:
  `SimpleGraph.PlantedCliqueConjectureAt`, `SimpleGraph.PlantedCliqueConjecture`,
  `SimpleGraph.plantedCliqueConjectureAt_iff_recover_planted`, `SimpleGraph.truncateTrueBits`,
  `SimpleGraph.computableInPolyTime_truncateTrueBits`,
  `SimpleGraph.plantedCliqueConjectureAt_iff_isClique_le_card`,
  `SimpleGraph.not_plantedCliqueConjecture_of_promise_clique_ge`,
  `SimpleGraph.not_plantedCliqueConjecture_of_promise_finder`,
  `SimpleGraph.plantedCliqueConjecture_implies_not_pEqNP`,
  `SimpleGraph.not_plantedCliqueConjectureAt_zero`,
  `SimpleGraph.not_plantedCliqueConjectureAt_id`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Deterministic Clique Planting and Canonical Planted Clique Measures -/

section PlantedModel

/-- Plant a clique on a finite vertex subset `S : Finset V` into a base graph `G₀ : SimpleGraph V`,
joining all pairs of distinct vertices in `S` while retaining all existing edges of `G₀`. -/
def plantClique {V : Type*} (S : Finset V) (G₀ : SimpleGraph V) : SimpleGraph V where
  Adj u v := G₀.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h ↦
    h.elim (fun h₀ ↦ Or.inl h₀.symm) fun ⟨hne, hu, hv⟩ ↦ Or.inr ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun v h ↦ h.elim (G₀.loopless.irrefl v) fun ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.plantClique`. -/
theorem plantClique_def {V : Type*} (S : Finset V) (G₀ : SimpleGraph V) :
    plantClique S G₀ =
      { Adj := fun u v ↦ G₀.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
        symm := ⟨fun _ _ h ↦
          h.elim (fun h₀ ↦ Or.inl h₀.symm) fun ⟨hne, hu, hv⟩ ↦ Or.inr ⟨hne.symm, hv, hu⟩⟩
        loopless := ⟨fun v h ↦ h.elim (G₀.loopless.irrefl v) fun ⟨hne, _, _⟩ ↦ hne rfl⟩ } := rfl

/-- Decidability of adjacency in `plantClique S G₀` from decidability on `V` and `G₀.Adj`. -/
instance instDecidableRelPlantCliqueAdj {V : Type*} [DecidableEq V] (S : Finset V)
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] : DecidableRel (plantClique S G₀).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G₀.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)))

@[simp, grind =]
lemma plantClique_adj {V : Type*} (S : Finset V) (G₀ : SimpleGraph V) (u v : V) :
    (plantClique S G₀).Adj u v ↔ G₀.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S) := Iff.rfl

/-- Planting a clique `S` on `G₀` yields a spanning supergraph of `G₀`. -/
theorem le_plantClique {V : Type*} (S : Finset V) (G₀ : SimpleGraph V) :
    G₀ ≤ plantClique S G₀ :=
  fun _ _ h ↦ Or.inl h

/-- The planted subset `S` forms a clique in `plantClique S G₀`. -/
theorem isClique_plantClique {V : Type*} (S : Finset V) (G₀ : SimpleGraph V) :
    (plantClique S G₀).IsClique (S : Set V) :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, hu, hv⟩

/-- When `S.card = k`, `S` forms a `k`-clique in `plantClique S G₀`. -/
theorem isNClique_plantClique {V : Type*} {S : Finset V} {k : ℕ} (G₀ : SimpleGraph V)
    (hS : S.card = k) : (plantClique S G₀).IsNClique k S :=
  ⟨isClique_plantClique S G₀, hS⟩

/-- Planting the empty subset leaves any base graph unchanged. -/
@[simp, grind =]
theorem plantClique_empty {V : Type*} (G₀ : SimpleGraph V) :
    plantClique ∅ G₀ = G₀ := by
  ext u v; simp

/-- Planting a subset `S` of cardinality at most `1` adds no edges and leaves `G₀` unchanged. -/
theorem plantClique_eq_self_of_card_le_one {V : Type*} {S : Finset V} (hS : S.card ≤ 1)
    (G₀ : SimpleGraph V) : plantClique S G₀ = G₀ := by
  ext u v
  simp only [plantClique_adj, or_iff_left_iff_imp]
  rintro ⟨hne, hu, hv⟩
  exact (hne (Finset.card_le_one.mp hS u hu v hv)).elim

/-- Planting `Finset.univ` on a finite vertex type produces the complete graph `⊤`. -/
@[simp, grind =]
theorem plantClique_univ {V : Type*} [Fintype V] (G₀ : SimpleGraph V) :
    plantClique Finset.univ G₀ = ⊤ := by
  ext u v
  simp only [plantClique_adj, Finset.mem_univ, and_self, and_true, top_adj]
  exact ⟨fun h ↦ h.elim G₀.ne_of_adj id, fun h ↦ Or.inr h⟩

/-- `plantClique S` is measurable with respect to the canonical cylinder $\sigma$-algebra on
`SimpleGraph V`. -/
@[fun_prop]
theorem measurable_plantClique {V : Type*} (S : Finset V) :
    Measurable (plantClique S : SimpleGraph V → SimpleGraph V) :=
  measurable_iff_adj.mpr fun u v ↦ by
    simp only [plantClique_adj]
    exact (measurable_iff_adj.mp measurable_id u v).or measurable_const

/-- Conditional planted-clique distribution given a fixed planted subset `S : Finset V`: sample
`G₀` from `binomialRandomMeasure V p` and output `plantClique S G₀`. -/
noncomputable def plantedCliqueGiven (V : Type*) (p : unitInterval) (S : Finset V) :
    Measure (SimpleGraph V) :=
  (binomialRandomMeasure V p).map (plantClique S)

/-- Definitional unfolding of `SimpleGraph.plantedCliqueGiven`. -/
theorem plantedCliqueGiven_def (V : Type*) (p : unitInterval) (S : Finset V) :
    plantedCliqueGiven V p S = (binomialRandomMeasure V p).map (plantClique S) := rfl

/-- Evaluation of `plantedCliqueGiven V p S` on a measurable graph event `A`. -/
theorem plantedCliqueGiven_apply {V : Type*} (p : unitInterval) (S : Finset V)
    {A : Set (SimpleGraph V)} (hA : MeasurableSet A) :
    plantedCliqueGiven V p S A = binomialRandomMeasure V p (plantClique S ⁻¹' A) :=
  Measure.map_apply (measurable_plantClique S) hA

/-- `plantedCliqueGiven V p S` is a probability measure over any vertex type `V`. -/
instance instIsProbabilityMeasurePlantedCliqueGiven (V : Type*) (p : unitInterval) (S : Finset V) :
    IsProbabilityMeasure (plantedCliqueGiven V p S) :=
  ⟨by rw [plantedCliqueGiven_apply p S .univ, Set.preimage_univ, measure_univ]⟩

/-- When `S.card ≤ 1`, planting `S` adds no edges, so `plantedCliqueGiven V p S` coincides with
`binomialRandomMeasure V p`. -/
theorem plantedCliqueGiven_eq_binomialRandomMeasure {V : Type*} (p : unitInterval) {S : Finset V}
    (hS : S.card ≤ 1) : plantedCliqueGiven V p S = binomialRandomMeasure V p := by
  have hid : (plantClique S : SimpleGraph V → SimpleGraph V) = id :=
    funext (plantClique_eq_self_of_card_le_one hS)
  rw [plantedCliqueGiven_def, hid, Measure.map_id]

@[simp, grind =]
lemma plantedCliqueGiven_empty (V : Type*) (p : unitInterval) :
    plantedCliqueGiven V p ∅ = binomialRandomMeasure V p :=
  plantedCliqueGiven_eq_binomialRandomMeasure p (by simp)

@[simp, grind =]
lemma plantedCliqueGiven_univ (V : Type*) [Fintype V] (p : unitInterval) :
    plantedCliqueGiven V p Finset.univ = Measure.dirac ⊤ := by
  have hconst : (plantClique (Finset.univ : Finset V) : SimpleGraph V → SimpleGraph V) =
      fun _ ↦ ⊤ := funext plantClique_univ
  rw [plantedCliqueGiven_def, hconst, Measure.map_const, measure_univ, one_smul]

/-- Canonical joint planted-clique measure on `Finset V × SimpleGraph V`: chooses a uniform
`k`-element subset `S ∈ (Finset.univ : Finset V).powersetCard k` and samples `G` from
`plantedCliqueGiven V p S` (vanishing when `Fintype.card V < k`). -/
noncomputable def plantedCliqueJointMeasure (V : Type*) [Fintype V] (k : ℕ) (p : unitInterval) :
    Measure (Finset V × SimpleGraph V) :=
  ((Fintype.card V).choose k : ℝ≥0∞)⁻¹ •
    ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
      (Measure.dirac S).prod (plantedCliqueGiven V p S)

/-- Definitional unfolding of `SimpleGraph.plantedCliqueJointMeasure`. -/
theorem plantedCliqueJointMeasure_def (V : Type*) [Fintype V] (k : ℕ) (p : unitInterval) :
    plantedCliqueJointMeasure V k p =
      ((Fintype.card V).choose k : ℝ≥0∞)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          (Measure.dirac S).prod (plantedCliqueGiven V p S) := rfl

/-- Exact `ℝ≥0∞` evaluation of `plantedCliqueJointMeasure V k p` on any event `E`. -/
theorem plantedCliqueJointMeasure_apply {V : Type*} [Fintype V] (k : ℕ) (p : unitInterval)
    (E : Set (Finset V × SimpleGraph V)) :
    plantedCliqueJointMeasure V k p E =
      ((Fintype.card V).choose k : ℝ≥0∞)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          plantedCliqueGiven V p S {G : SimpleGraph V | (S, G) ∈ E} := by
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [plantedCliqueJointMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hmE]
  rfl

/-- Exact real evaluation of `plantedCliqueJointMeasure V k p` on any event `E`. -/
theorem plantedCliqueJointMeasure_real_apply {V : Type*} [Fintype V] (k : ℕ) (p : unitInterval)
    (E : Set (Finset V × SimpleGraph V)) :
    (plantedCliqueJointMeasure V k p).real E =
      (((Fintype.card V).choose k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          (plantedCliqueGiven V p S).real {G : SimpleGraph V | (S, G) ∈ E} := by
  rw [measureReal_def, plantedCliqueJointMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun S _ ↦ measure_ne_top _ _)]
  rfl

/-- When `Fintype.card V < k`, no `k`-element subset of `V` exists and
`plantedCliqueJointMeasure V k p = 0`. -/
theorem plantedCliqueJointMeasure_eq_zero_of_lt {V : Type*} [Fintype V] {k : ℕ}
    (hk : Fintype.card V < k) (p : unitInterval) :
    plantedCliqueJointMeasure V k p = 0 := by
  have hemp : (Finset.univ : Finset V).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hk)
  simp [plantedCliqueJointMeasure_def, hemp]

/-- Whenever `k ≤ Fintype.card V`, `plantedCliqueJointMeasure V k p` is a probability measure. -/
theorem isProbabilityMeasure_plantedCliqueJointMeasure {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    IsProbabilityMeasure (plantedCliqueJointMeasure V k p) := by
  refine ⟨?_⟩
  rw [plantedCliqueJointMeasure_apply]
  have hpos : ((Fintype.card V).choose k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hfin : ((Fintype.card V).choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [Set.mem_univ, Set.ofPred_true, measure_univ, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hpos hfin

/-- Typeclass wrapper: `plantedCliqueJointMeasure V k p` is a probability measure under
`[Fact (k ≤ Fintype.card V)]`. -/
instance instIsProbabilityMeasurePlantedCliqueJointMeasure (V : Type*) [Fintype V] (k : ℕ)
    [hk : Fact (k ≤ Fintype.card V)] (p : unitInterval) :
    IsProbabilityMeasure (plantedCliqueJointMeasure V k p) :=
  isProbabilityMeasure_plantedCliqueJointMeasure hk.out p

/-- Canonical planted-clique graph distribution $\mathcal{G}(V, k, p)$ on `SimpleGraph V`, defined
as the second marginal of `plantedCliqueJointMeasure V k p`. -/
noncomputable def plantedCliqueMeasure (V : Type*) [Fintype V] (k : ℕ) (p : unitInterval) :
    Measure (SimpleGraph V) :=
  (plantedCliqueJointMeasure V k p).map Prod.snd

/-- Definitional unfolding of `SimpleGraph.plantedCliqueMeasure`. -/
theorem plantedCliqueMeasure_def (V : Type*) [Fintype V] (k : ℕ) (p : unitInterval) :
    plantedCliqueMeasure V k p = (plantedCliqueJointMeasure V k p).map Prod.snd := rfl

/-- Mixture decomposition of `plantedCliqueMeasure V k p` as the uniform average of
`plantedCliqueGiven V p S` over all `k`-subsets `S` of `V`. -/
theorem plantedCliqueMeasure_eq_sum (V : Type*) [Fintype V] (k : ℕ) (p : unitInterval) :
    plantedCliqueMeasure V k p =
      ((Fintype.card V).choose k : ℝ≥0∞)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, plantedCliqueGiven V p S := by
  ext A hA
  rw [plantedCliqueMeasure_def, Measure.map_apply measurable_snd hA,
    plantedCliqueJointMeasure_apply, smul_apply, smul_eq_mul, sum_apply]
  rfl

/-- Exact `ℝ≥0∞` evaluation of `plantedCliqueMeasure V k p` on any event `A`. -/
theorem plantedCliqueMeasure_apply {V : Type*} [Fintype V] (k : ℕ) (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    plantedCliqueMeasure V k p A =
      ((Fintype.card V).choose k : ℝ≥0∞)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, plantedCliqueGiven V p S A := by
  rw [plantedCliqueMeasure_eq_sum, smul_apply, smul_eq_mul, sum_apply]

/-- Exact real evaluation of `plantedCliqueMeasure V k p` on any event `A`. -/
theorem plantedCliqueMeasure_real_apply {V : Type*} [Fintype V] (k : ℕ) (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    (plantedCliqueMeasure V k p).real A =
      (((Fintype.card V).choose k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (plantedCliqueGiven V p S).real A := by
  rw [measureReal_def, plantedCliqueMeasure_def,
    Measure.map_apply measurable_snd (Set.toFinite A).measurableSet, ← measureReal_def,
    plantedCliqueJointMeasure_real_apply]
  rfl

/-- When `Fintype.card V < k`, `plantedCliqueMeasure V k p = 0`. -/
theorem plantedCliqueMeasure_eq_zero_of_lt {V : Type*} [Fintype V] {k : ℕ}
    (hk : Fintype.card V < k) (p : unitInterval) :
    plantedCliqueMeasure V k p = 0 := by
  rw [plantedCliqueMeasure_def, plantedCliqueJointMeasure_eq_zero_of_lt hk, Measure.map_zero]

/-- Whenever `k ≤ Fintype.card V`, `plantedCliqueMeasure V k p` is a probability measure. -/
theorem isProbabilityMeasure_plantedCliqueMeasure {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    IsProbabilityMeasure (plantedCliqueMeasure V k p) := by
  let _ := isProbabilityMeasure_plantedCliqueJointMeasure hk p
  exact ⟨by rw [plantedCliqueMeasure_def, Measure.map_apply measurable_snd .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Typeclass wrapper: `plantedCliqueMeasure V k p` is a probability measure under
`[Fact (k ≤ Fintype.card V)]`. -/
instance instIsProbabilityMeasurePlantedCliqueMeasure (V : Type*) [Fintype V] (k : ℕ)
    [hk : Fact (k ≤ Fintype.card V)] (p : unitInterval) :
    IsProbabilityMeasure (plantedCliqueMeasure V k p) :=
  isProbabilityMeasure_plantedCliqueMeasure hk.out p

/-- Under `plantedCliqueJointMeasure V k p` (`k ≤ Fintype.card V`), the planted vertex set `q.1` is
almost surely a `k`-clique of the sampled graph `q.2`. -/
theorem plantedCliqueJointMeasure_isNClique_eq_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    plantedCliqueJointMeasure V k p
        {q : Finset V × SimpleGraph V | q.2.IsNClique k q.1} = 1 := by
  rw [plantedCliqueJointMeasure_apply]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      plantedCliqueGiven V p S
        {G : SimpleGraph V | (S, G) ∈ {q : Finset V × SimpleGraph V | q.2.IsNClique k q.1}} =
        1 := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [plantedCliqueGiven_apply p S (Set.toFinite _).measurableSet]
    have huniv : plantClique S ⁻¹'
        {G : SimpleGraph V | (S, G) ∈ {q : Finset V × SimpleGraph V | q.2.IsNClique k q.1}} =
        Set.univ :=
      Set.eq_univ_of_forall fun G₀ ↦ isNClique_plantClique G₀ hcard
    rw [huniv, measure_univ]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (ENNReal.natCast_ne_top _)

/-- Real-valued form of `plantedCliqueJointMeasure_isNClique_eq_one`. -/
theorem plantedCliqueJointMeasure_real_isNClique_eq_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    (plantedCliqueJointMeasure V k p).real
        {q : Finset V × SimpleGraph V | q.2.IsNClique k q.1} = 1 := by
  rw [measureReal_def, plantedCliqueJointMeasure_isNClique_eq_one hk p, ENNReal.toReal_one]

/-- Support theorem for `plantedCliqueMeasure`: whenever `k ≤ Fintype.card V`, a graph sampled from
`plantedCliqueMeasure V k p` contains a `k`-clique with probability `1`. -/
theorem plantedCliqueMeasure_exists_isNClique_eq_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    plantedCliqueMeasure V k p {G : SimpleGraph V | ∃ S : Finset V, G.IsNClique k S} = 1 := by
  let _ := isProbabilityMeasure_plantedCliqueMeasure hk p
  refine le_antisymm prob_le_one ?_
  rw [plantedCliqueMeasure_def, Measure.map_apply measurable_snd (Set.toFinite _).measurableSet,
    ← plantedCliqueJointMeasure_isNClique_eq_one hk p]
  exact measure_mono fun q hq ↦ ⟨q.1, hq⟩

/-- Real-valued support theorem for `plantedCliqueMeasure`: whenever `k ≤ Fintype.card V`,
`(plantedCliqueMeasure V k p).real {G | ∃ S, G.IsNClique k S} = 1`. -/
theorem plantedCliqueMeasure_real_exists_isNClique_eq_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (p : unitInterval) :
    (plantedCliqueMeasure V k p).real
        {G : SimpleGraph V | ∃ S : Finset V, G.IsNClique k S} = 1 := by
  rw [measureReal_def, plantedCliqueMeasure_exists_isNClique_eq_one hk p, ENNReal.toReal_one]

/-- At `k = 0`, `plantedCliqueMeasure V 0 p` reduces to the unplanted `binomialRandomMeasure V p`.
-/
@[simp, grind =]
theorem plantedCliqueMeasure_zero_eq_binomialRandomMeasure (V : Type*) [Fintype V]
    (p : unitInterval) :
    plantedCliqueMeasure V 0 p = binomialRandomMeasure V p := by
  rw [plantedCliqueMeasure_eq_sum]
  simp

/-- At `k = 1` on a nonempty finite vertex type `V`, `plantedCliqueMeasure V 1 p` reduces to the
unplanted `binomialRandomMeasure V p`. -/
theorem plantedCliqueMeasure_one_eq_binomialRandomMeasure (V : Type*) [Fintype V] [Nonempty V]
    (p : unitInterval) :
    plantedCliqueMeasure V 1 p = binomialRandomMeasure V p := by
  ext A _
  rw [plantedCliqueMeasure_apply]
  have hsum : ∀ S ∈ (Finset.univ : Finset V).powersetCard 1,
      plantedCliqueGiven V p S A = binomialRandomMeasure V p A := fun S hS ↦ by
    rw [plantedCliqueGiven_eq_binomialRandomMeasure p (Finset.mem_powersetCard.mp hS).2.le]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos Fintype.card_pos).ne')
      (ENNReal.natCast_ne_top _),
    one_mul]

/-- At `k = Fintype.card V`, `plantedCliqueMeasure V (Fintype.card V) p` is the Dirac point mass at
the complete graph `⊤`. -/
@[simp, grind =]
theorem plantedCliqueMeasure_card_eq_dirac_top (V : Type*) [Fintype V] (p : unitInterval) :
    plantedCliqueMeasure V (Fintype.card V) p = Measure.dirac ⊤ := by
  rw [plantedCliqueMeasure_eq_sum]
  have hpow : (Finset.univ : Finset V).powersetCard (Fintype.card V) = {Finset.univ} := by
    rw [← Finset.card_univ]
    exact Finset.powersetCard_self Finset.univ
  rw [hpow, Nat.choose_self, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton,
    plantedCliqueGiven_univ]

end PlantedModel

/-! ### 2. Unconditional Bollobás–Erdős Uniqueness of the Planted Clique -/

section Uniqueness

/-- Fair edge probability `1 / 2` in `unitInterval` for the standard Planted Clique model. -/
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `SimpleGraph.halfProb`. -/
theorem halfProb_def : halfProb = (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := rfl

@[simp, grind =]
lemma coe_halfProb : (halfProb : ℝ) = 1 / 2 := rfl

/-- The canonical Planted Clique statistical-computational hard regime for a clique-size schedule
`k : ℕ → ℕ`: eventually `1 ≤ k m ≤ m`, eventually `(2 + ε) * log₂ m ≤ k m` for some `ε > 0`
(strictly above the `2 log₂ m` clique threshold of $G(m, 1 / 2)$), and `k m / √m → 0` (strictly
below the spectral/degree-counting recovery threshold $\Theta(\sqrt{m})$). -/
def IsPlantedCliqueRegime (k : ℕ → ℕ) : Prop :=
  (∀ᶠ m in Filter.atTop, 1 ≤ k m ∧ k m ≤ m) ∧
  (∃ ε > (0 : ℝ), ∀ᶠ (m : ℕ) in Filter.atTop, (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ)) ∧
  Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `SimpleGraph.IsPlantedCliqueRegime`. -/
theorem isPlantedCliqueRegime_def (k : ℕ → ℕ) :
    IsPlantedCliqueRegime k =
      ((∀ᶠ m in Filter.atTop, 1 ≤ k m ∧ k m ≤ m) ∧
       (∃ ε > (0 : ℝ), ∀ᶠ (m : ℕ) in Filter.atTop, (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ)) ∧
       Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0)) := rfl

@[simp, grind =]
lemma isPlantedCliqueRegime_iff {k : ℕ → ℕ} :
    IsPlantedCliqueRegime k ↔
      (∀ᶠ m in Filter.atTop, 1 ≤ k m ∧ k m ≤ m) ∧
      (∃ ε > (0 : ℝ), ∀ᶠ (m : ℕ) in Filter.atTop, (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ)) ∧
      Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := Iff.rfl

/-- Explicit logarithmic clique-size schedule `m ↦ max 1 ⌈3 * log₂ m⌉₊` lying inside
`IsPlantedCliqueRegime`. -/
noncomputable def plantedCliqueLogSchedule (m : ℕ) : ℕ :=
  max 1 ⌈3 * Real.logb 2 (m : ℝ)⌉₊

/-- Definitional unfolding of `SimpleGraph.plantedCliqueLogSchedule`. -/
theorem plantedCliqueLogSchedule_def :
    plantedCliqueLogSchedule = fun m : ℕ ↦ max 1 ⌈3 * Real.logb 2 (m : ℝ)⌉₊ := rfl

@[simp, grind =]
lemma plantedCliqueLogSchedule_apply (m : ℕ) :
    plantedCliqueLogSchedule m = max 1 ⌈3 * Real.logb 2 (m : ℝ)⌉₊ := rfl

/-- `plantedCliqueLogSchedule` satisfies `IsPlantedCliqueRegime`. -/
theorem isPlantedCliqueRegime_plantedCliqueLogSchedule :
    IsPlantedCliqueRegime plantedCliqueLogSchedule := by
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueLogSchedule m : ℝ) / Real.sqrt (m : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto
        (fun m : ℕ ↦ Real.log (m : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := by
      have h1 := ((isLittleO_log_rpow_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      refine h1.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      simp [Real.sqrt_eq_rpow]
    have hinv_sqrt : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / Real.sqrt (m : ℝ))
        Filter.atTop (nhds 0) := by
      have hsq := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
      refine hsq.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg m),
        ← Real.sqrt_eq_rpow, one_div]
    have hupper : Filter.Tendsto
        (fun m : ℕ ↦ (3 / Real.log 2) * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) +
          2 * ((1 : ℝ) / Real.sqrt (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (hlog_div.const_mul (3 / Real.log 2)).add (hinv_sqrt.const_mul 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlog_nn : 0 ≤ 3 * Real.logb 2 (m : ℝ) :=
      mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hm1)
    have hceil : (⌈3 * Real.logb 2 (m : ℝ)⌉₊ : ℝ) ≤ 3 * Real.logb 2 (m : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hlog_nn).le
    have hk_le : (plantedCliqueLogSchedule m : ℝ) ≤ 3 * Real.logb 2 (m : ℝ) + 2 := by
      simp only [plantedCliqueLogSchedule_apply, Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
    calc (plantedCliqueLogSchedule m : ℝ) / Real.sqrt (m : ℝ)
        ≤ (3 * Real.logb 2 (m : ℝ) + 2) / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right hk_le hsqrt_pos.le
      _ = (3 / Real.log 2) * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) +
            2 * ((1 : ℝ) / Real.sqrt (m : ℝ)) := by
          rw [Real.logb]; ring
  refine ⟨?_, ⟨1, zero_lt_one, Filter.Eventually.of_forall fun m : ℕ ↦ ?_⟩, htend⟩
  · have hlt1 : ∀ᶠ m in Filter.atTop,
        (plantedCliqueLogSchedule m : ℝ) / Real.sqrt (m : ℝ) < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 1, hlt1] with m hm1 hlt
    refine ⟨le_max_left 1 _, ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ)]
    have hkr : (plantedCliqueLogSchedule m : ℝ) < (m : ℝ) := by
      have := (div_lt_one hsqrt_pos).mp hlt
      linarith
    exact (Nat.cast_lt.mp hkr).le
  · calc (2 + 1 : ℝ) * Real.logb 2 (m : ℝ)
        = 3 * Real.logb 2 (m : ℝ) := by ring
      _ ≤ (⌈3 * Real.logb 2 (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (plantedCliqueLogSchedule m : ℝ) := by
          simp only [plantedCliqueLogSchedule_apply, Nat.cast_max]
          exact le_max_right _ _

/-- Non-vacuity of `IsPlantedCliqueRegime`: there exists a schedule `k : ℕ → ℕ` in the Planted
Clique hard regime. -/
theorem exists_isPlantedCliqueRegime : ∃ k : ℕ → ℕ, IsPlantedCliqueRegime k :=
  ⟨plantedCliqueLogSchedule, isPlantedCliqueRegime_plantedCliqueLogSchedule⟩

private def unplantedCliqueEdges {V : Type*} (S T : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ T ∧ v ∈ T ∧ (u ∉ S ∨ v ∉ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma unplantedCliqueEdges_le_of_isClique_plantClique {V : Type*} {S T : Finset V}
    {G₀ : SimpleGraph V} (hcl : (plantClique S G₀).IsClique (T : Set V)) :
    unplantedCliqueEdges S T ≤ G₀ := by
  intro u v ⟨hne, huT, hvT, hnotS⟩
  rcases hcl huT hvT hne with hadj | ⟨_, huS, hvS⟩
  · exact hadj
  · exact (hnotS.elim (fun h ↦ h huS) (fun h ↦ h hvS)).elim

private lemma card_offDiag_sym2 {V : Type*} (A : Finset V) :
    {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A}.ncard = A.card.choose 2 := by
  classical
  have heq : {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A} =
      ((A.offDiag.image Sym2.mk.uncurry : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Prod.exists,
      Function.uncurry_apply_pair, Sym2.eq_iff]
    refine ⟨fun ⟨hne, hu, hv⟩ ↦ ⟨u, v, ⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨hab, ha, hb⟩, ⟨hab.symm, hb, ha⟩]
  rw [heq, Set.ncard_coe_finset, Sym2.card_image_offDiag]

private lemma edgeSet_unplantedCliqueEdges_ncard {V : Type*} [Finite V] [DecidableEq V]
    {S T : Finset V} {k r : ℕ} (hT : T.card = k) (hr : (T \ S).card = r) :
    (unplantedCliqueEdges S T).edgeSet.ncard = k.choose 2 - (k - r).choose 2 := by
  let _ := Fintype.ofFinite V
  let ET : Set (Sym2 V) := {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ T}
  let ETS : Set (Sym2 V) := {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ T ∩ S}
  have hunion : ET = ETS ∪ (unplantedCliqueEdges S T).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [ET, ETS, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, Finset.mem_inter, Set.mem_union, mem_edgeSet, unplantedCliqueEdges]
    tauto
  have hdisj : Disjoint ETS (unplantedCliqueEdges S T).edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    simp only [ETS, Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      Finset.mem_inter] at he1
    simp only [mem_edgeSet, unplantedCliqueEdges] at he2
    rcases he2.2.2.2 with hu | hv
    · exact hu he1.2.1.2
    · exact hv he1.2.2.2
  have hcard_inter : (T ∩ S).card = k - r := by
    have hadd := Finset.card_inter_add_card_sdiff T S
    omega
  have hncard := Set.ncard_union_eq hdisj (Set.toFinite ETS) (Set.toFinite _)
  rw [← hunion, card_offDiag_sym2 T, card_offDiag_sym2 (T ∩ S), hT, hcard_inter] at hncard
  omega

private lemma card_powersetCard_sdiff_eq_le {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} {k r : ℕ} (hS : S.card = k) :
    (((Finset.univ : Finset V).powersetCard k).filter (fun T ↦ (T \ S).card = r)).card ≤
      k.choose r * (Fintype.card V - k).choose r := by
  let φ : Finset V → Finset V × Finset V := fun T ↦ (S \ T, T \ S)
  have hmaps : ∀ T ∈ ((Finset.univ : Finset V).powersetCard k).filter (fun T ↦ (T \ S).card = r),
      φ T ∈ S.powersetCard r ×ˢ (Finset.univ \ S).powersetCard r := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTk, hTSr⟩
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTk).2
    have hST_card : (S \ T).card = r := by
      have h1 := Finset.card_inter_add_card_sdiff S T
      have h2 := Finset.card_inter_add_card_sdiff T S
      rw [Finset.inter_comm] at h1
      omega
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hST_card⟩,
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hTSr⟩⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have hinj : Set.InjOn φ
      (((Finset.univ : Finset V).powersetCard k).filter (fun T ↦ (T \ S).card = r)) := by
    intro T₁ _ T₂ _ hEq
    have h1 : S \ T₁ = S \ T₂ := congrArg Prod.fst hEq
    have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd hEq
    have hrec : ∀ T : Finset V, (S \ (S \ T)) ∪ (T \ S) = T := fun T ↦ by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [← hrec T₁, ← hrec T₂, h1, h2]
  calc (((Finset.univ : Finset V).powersetCard k).filter (fun T ↦ (T \ S).card = r)).card
      ≤ (S.powersetCard r ×ˢ (Finset.univ \ S).powersetCard r).card :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = k.choose r * (Fintype.card V - k).choose r := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS]

private lemma two_mul_choose_two_cast (n : ℕ) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · have h2 : 2 * (n + 1).choose 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hcast := congrArg (Nat.cast (R := ℝ)) h2
    push_cast at hcast ⊢
    linarith

private lemma cast_choose_two_sub_choose_two {k r : ℕ} (hrk : r ≤ k) :
    ((k.choose 2 - (k - r).choose 2 : ℕ) : ℝ) =
      (r : ℝ) * (2 * (k : ℝ) - (r : ℝ) - 1) / 2 := by
  have hle : (k - r).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le k r)
  rw [Nat.cast_sub hle]
  have h1 := two_mul_choose_two_cast k
  have h2 := two_mul_choose_two_cast (k - r)
  rw [Nat.cast_sub hrk] at h2
  linarith

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  calc n.choose r
      ≤ n.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    _ = n.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

private lemma sum_Icc_pow_le_two_mul {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, η ^ r ≤ 2 * η := by
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have hmul : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, pow_zero]
      linarith
  have himg : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hk⟩ ↦ ⟨r - 1, by omega, by omega⟩,
      fun ⟨i, hi, hri⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  calc ∑ i ∈ Finset.range k, η ^ (i + 1)
      = η * ∑ i ∈ Finset.range k, η ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ η * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hη0 hη i) hη0
    _ ≤ η * 2 := mul_le_mul_of_nonneg_left (hgeom k) hη0
    _ = 2 * η := by ring

private lemma rpow_two_mul_logb_eq {m : ℝ} (hm : 0 < m) (c : ℝ) :
    (2 : ℝ) ^ (c * Real.logb 2 m) = m ^ c := by
  rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hm]

private lemma term_le_rpow_of_logb_le {m k r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm2 : 2 ≤ m) (hkm : k ≤ m) (hlog : (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k : ℝ))
    (hrk : r ≤ k) :
    (k.choose r : ℝ) * ((m - k).choose r : ℝ) *
        (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2) ≤
      (((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2)) ^ r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hhalf_pow : (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2) =
      ((2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2)) ^ r := by
    have h1 : (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2) =
        ((2 : ℝ) ^ ((k.choose 2 - (k - r).choose 2 : ℕ) : ℝ))⁻¹ := by
      rw [one_div, inv_pow, Real.rpow_natCast]
    rw [h1, ← Real.rpow_neg zero_le_two, cast_choose_two_sub_choose_two hrk, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rw [hhalf_pow]
  let δ : ℝ := ε / 8
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h2_8ε_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (8 / ε) :=
    Real.one_le_rpow one_le_two (by positivity)
  by_cases hsmall : (r : ℝ) ≤ δ * (k : ℝ)
  · have hch : (k.choose r : ℝ) * ((m - k).choose r : ℝ) ≤ ((m : ℝ) ^ 2) ^ r := by
      have h1 : k.choose r ≤ m ^ r := (choose_le_pow k r).trans (Nat.pow_le_pow_left hkm r)
      have h2 : (m - k).choose r ≤ m ^ r :=
        (choose_le_pow (m - k) r).trans (Nat.pow_le_pow_left (Nat.sub_le m k) r)
      calc (k.choose r : ℝ) * ((m - k).choose r : ℝ)
          ≤ ((m ^ r : ℕ) : ℝ) * ((m ^ r : ℕ) : ℝ) := by gcongr
        _ = ((m : ℝ) ^ 2) ^ r := by push_cast; ring
    have hexp1 : -(2 * (k : ℝ) - (r : ℝ) - 1) / 2 ≤ 1 / 2 - (1 - δ / 2) * (k : ℝ) := by linarith
    have hexp2 : (2 + ε / 2) * Real.logb 2 (m : ℝ) ≤ (1 - δ / 2) * (k : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm1
      have hcoef : 2 + ε / 2 ≤ (1 - δ / 2) * (2 + ε) := by
        dsimp only [δ]; nlinarith
      calc (2 + ε / 2) * Real.logb 2 (m : ℝ)
          ≤ (1 - δ / 2) * (2 + ε) * Real.logb 2 (m : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hlog_nn
        _ = (1 - δ / 2) * ((2 + ε) * Real.logb 2 (m : ℝ)) := by ring
        _ ≤ (1 - δ / 2) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hlog (by dsimp only [δ]; linarith)
    have hrpow : (2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(2 + ε / 2)) := by
      calc (2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2)
          ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 + (-(1 - δ / 2) * (k : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 - δ / 2) * (k : ℝ)) :=
            Real.rpow_add zero_lt_two _ _
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(2 + ε / 2) * Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(2 + ε / 2)) := by
            rw [rpow_two_mul_logb_eq hm_pos]
    have hbase : (m : ℝ) ^ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(2 + ε / 2))) =
        (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-ε / 2) := by
      have hm2r : (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) := by norm_num
      calc (m : ℝ) ^ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(2 + ε / 2)))
          = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (-(2 + ε / 2))) := by
            rw [hm2r]; ring
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-ε / 2) := by
            rw [← Real.rpow_add hm_pos]; congr 2; ring
    calc (k.choose r : ℝ) * ((m - k).choose r : ℝ) *
          ((2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2)) ^ r
        ≤ ((m : ℝ) ^ 2) ^ r * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(2 + ε / 2))) ^ r :=
          mul_le_mul hch (pow_le_pow_left₀ (by positivity) hrpow r)
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-ε / 2)) ^ r := by rw [← mul_pow, hbase]
      _ ≤ (((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2)) ^ r :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) h2_8ε_ge_one) (by positivity)) r
  · have hlarge : δ * (k : ℝ) < (r : ℝ) := lt_of_not_ge hsmall
    have hk_le_r : (k : ℝ) ≤ (8 / ε) * (r : ℝ) := by
      have h1 : (k : ℝ) ≤ (r : ℝ) / δ :=
        (le_div_iff₀ hδ_pos).mpr ((mul_comm (k : ℝ) δ).trans_le hlarge.le)
      have h2 : (r : ℝ) / δ = (8 / ε) * (r : ℝ) := by dsimp only [δ]; field_simp
      linarith
    have hch : (k.choose r : ℝ) * ((m - k).choose r : ℝ) ≤
        ((2 : ℝ) ^ (8 / ε)) ^ r * (m : ℝ) ^ r := by
      have h1 : (k.choose r : ℝ) ≤ ((2 : ℝ) ^ (8 / ε)) ^ r := by
        calc (k.choose r : ℝ)
            ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow k r
          _ = (2 : ℝ) ^ (k : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ ((8 / ε) * (r : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hk_le_r
          _ = ((2 : ℝ) ^ (8 / ε)) ^ r := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have h2 : ((m - k).choose r : ℝ) ≤ (m : ℝ) ^ r := by
        exact_mod_cast (choose_le_pow (m - k) r).trans (Nat.pow_le_pow_left (Nat.sub_le m k) r)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hrk_r : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hrpow : (2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 + ε / 2)) := by
      have hk2 : (1 + ε / 2) * Real.logb 2 (m : ℝ) ≤ (k : ℝ) / 2 := by linarith
      calc (2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2)
          ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 + (-(k : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) :=
            Real.rpow_add zero_lt_two _ _
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 + ε / 2) * Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 + ε / 2)) := by
            rw [rpow_two_mul_logb_eq hm_pos]
    have hbase : (2 : ℝ) ^ (8 / ε) * (m : ℝ) *
        ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 + ε / 2))) =
        ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2) := by
      have hm1r : (m : ℝ) ^ (1 : ℝ) = (m : ℝ) := Real.rpow_one _
      calc (2 : ℝ) ^ (8 / ε) * (m : ℝ) *
            ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 + ε / 2)))
          = ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) *
              ((m : ℝ) * (m : ℝ) ^ (-(1 + ε / 2))) := by ring
        _ = ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) *
              ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 + ε / 2))) := by rw [hm1r]
        _ = ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2) := by
            rw [← Real.rpow_add hm_pos]; congr 2; ring
    calc (k.choose r : ℝ) * ((m - k).choose r : ℝ) *
          ((2 : ℝ) ^ (-(2 * (k : ℝ) - (r : ℝ) - 1) / 2)) ^ r
        ≤ (((2 : ℝ) ^ (8 / ε)) ^ r * (m : ℝ) ^ r) *
            ((2 : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 + ε / 2))) ^ r :=
          mul_le_mul hch (pow_le_pow_left₀ (by positivity) hrpow r)
            (by positivity) (by positivity)
      _ = (((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2)) ^ r := by
          rw [← mul_pow, ← mul_pow, hbase]

private lemma binomialRandomMeasure_real_le_of_fintype {V : Type*} [Finite V]
    (p : unitInterval) (H : SimpleGraph V) :
    (binomialRandomMeasure V p).real {G : SimpleGraph V | H ≤ G} = (p : ℝ) ^ H.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let A : Finset (Sym2 V) := (Set.toFinite H.edgeSet).toFinset
  have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦
    H.not_isDiag_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he)
  have heq : {G : SimpleGraph V | H ≤ G} =
      {G : SimpleGraph V |
        (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet)} := by
    ext G
    simp only [A, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true, ← edgeSet_subset_edgeSet, Set.subset_def]
  rw [measureReal_def, ← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure, heq,
    inhomogeneousRandomMeasure_cylinder (fun _ ↦ p) hA (by simp) (by simp),
    Finset.prod_empty, mul_one, Finset.prod_const,
    ← Set.ncard_eq_toFinset_card H.edgeSet (Set.toFinite H.edgeSet),
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 _)]

private lemma plantedCliqueGiven_real_not_unique_le {m k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm2 : 2 ≤ m) (hkm : k ≤ m)
    (hlog : (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k : ℝ))
    (hη : ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2) ≤ 1 / 2)
    {S : Finset (Fin m)} (hS : S.card = k) :
    (plantedCliqueGiven (Fin m) halfProb S).real
        {G : SimpleGraph (Fin m) | ∃ T : Finset (Fin m), T ≠ S ∧ G.IsNClique k T} ≤
      2 * (((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2)) := by
  let η : ℝ := ((2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (m : ℝ) ^ (-ε / 2)
  have hη0 : 0 ≤ η := by positivity
  rw [measureReal_def, plantedCliqueGiven_apply halfProb S (Set.toFinite _).measurableSet,
    ← measureReal_def]
  let Fr : ℕ → Finset (Finset (Fin m)) := fun r ↦
    ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun T ↦ (T \ S).card = r)
  have hsub : plantClique S ⁻¹'
      {G : SimpleGraph (Fin m) | ∃ T : Finset (Fin m), T ≠ S ∧ G.IsNClique k T} ⊆
      ⋃ r ∈ Finset.Icc 1 k, ⋃ T ∈ Fr r,
        {G₀ : SimpleGraph (Fin m) | unplantedCliqueEdges S T ≤ G₀} := by
    rintro G₀ ⟨T, hTS, hTcl⟩
    have hTcard : T.card = k := hTcl.card_eq
    have hr1 : 1 ≤ (T \ S).card := by
      by_contra h0
      have hemp : T \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsubTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact hTS (Finset.eq_of_subset_of_card_le hsubTS (by omega))
    have hrk : (T \ S).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans_eq hTcard
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hr1, hrk⟩)
      (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, rfl⟩)
        (unplantedCliqueEdges_le_of_isClique_plantClique hTcl.isClique))
  calc (binomialRandomMeasure (Fin m) halfProb).real
        (plantClique S ⁻¹' {G | ∃ T, T ≠ S ∧ G.IsNClique k T})
      ≤ (binomialRandomMeasure (Fin m) halfProb).real
          (⋃ r ∈ Finset.Icc 1 k, ⋃ T ∈ Fr r, {G₀ | unplantedCliqueEdges S T ≤ G₀}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.Icc 1 k, (binomialRandomMeasure (Fin m) halfProb).real
          (⋃ T ∈ Fr r, {G₀ | unplantedCliqueEdges S T ≤ G₀}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 k, ∑ T ∈ Fr r,
          (binomialRandomMeasure (Fin m) halfProb).real {G₀ | unplantedCliqueEdges S T ≤ G₀} :=
        Finset.sum_le_sum fun r _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 k, η ^ r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hterm_eq : ∀ T ∈ Fr r,
            (binomialRandomMeasure (Fin m) halfProb).real
              {G₀ : SimpleGraph (Fin m) | unplantedCliqueEdges S T ≤ G₀} =
            (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2) := by
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTk, hTSr⟩
          rw [binomialRandomMeasure_real_le_of_fintype halfProb _, coe_halfProb,
            edgeSet_unplantedCliqueEdges_ncard (Finset.mem_powersetCard.mp hTk).2 hTSr]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Fr r).card : ℝ) ≤ (k.choose r : ℝ) * ((m - k).choose r : ℝ) := by
          have := card_powersetCard_sdiff_eq_le (V := Fin m) (r := r) hS
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        calc ((Fr r).card : ℝ) * (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2)
            ≤ (k.choose r : ℝ) * ((m - k).choose r : ℝ) *
                (1 / 2 : ℝ) ^ (k.choose 2 - (k - r).choose 2) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ ≤ η ^ r := term_le_rpow_of_logb_le hε0 hε1 hm2 hkm hlog (Finset.mem_Icc.mp hr).2
    _ ≤ 2 * η := sum_Icc_pow_le_two_mul hη0 hη k

/-- **Bollobás–Erdős Uniqueness of the Planted Clique (Joint Form, General Threshold)**: for any
schedule `k : ℕ → ℕ` with eventually `k m ≤ m` and `(2 + ε) * log₂ m ≤ k m` (`ε > 0`), under
`plantedCliqueJointMeasure (Fin m) (k m) halfProb` the planted subset `p.1` is asymptotically
almost surely the unique `(k m)`-clique of the sampled graph `p.2`. -/
theorem tendsto_plantedCliqueJointMeasure_unique_of_logb_le {k : ℕ → ℕ}
    (hkm : ∀ᶠ m in Filter.atTop, k m ≤ m)
    (hlog : ∃ ε > (0 : ℝ), ∀ᶠ (m : ℕ) in Filter.atTop, (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueJointMeasure (Fin m) (k m) halfProb).real
        {p : Finset (Fin m) × SimpleGraph (Fin m) |
          ∀ T : Finset (Fin m), p.2.IsNClique (k m) T ↔ T = p.1})
      Filter.atTop (nhds 1) := by
  rcases hlog with ⟨ε₀, hε₀, hlog₀⟩
  let ε : ℝ := min ε₀ 1
  have hε0 : 0 < ε := lt_min hε₀ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right ε₀ 1
  let C : ℝ := (2 : ℝ) ^ (8 / ε) * (2 : ℝ) ^ ((1 : ℝ) / 2)
  let η : ℕ → ℝ := fun m ↦ C * (m : ℝ) ^ (-ε / 2)
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-ε / 2)) Filter.atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
      exact this.congr' (Filter.Eventually.of_forall fun m ↦ by dsimp; ring_nf)
    simpa [η] using hrpow.const_mul C
  have hlow_tendsto : Filter.Tendsto (fun m : ℕ ↦ 1 - 2 * η m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hη_tendsto.const_mul 2)
  have hη_small : ∀ᶠ m in Filter.atTop, η m ≤ 1 / 2 :=
    hη_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2, hkm, hlog₀, hη_small] with m hm2 hk_le hlog_m hηm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlog_ε : (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ) := by
      have hnn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm1
      have hle : 2 + ε ≤ 2 + ε₀ := add_le_add_right (min_le_left ε₀ 1) 2
      exact (mul_le_mul_of_nonneg_right hle hnn).trans hlog_m
    rw [plantedCliqueJointMeasure_real_apply]
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k m),
        1 - 2 * η m ≤ (plantedCliqueGiven (Fin m) halfProb S).real
          {G : SimpleGraph (Fin m) | ∀ T : Finset (Fin m), G.IsNClique (k m) T ↔ T = S} := by
      intro S hS
      have hScard : S.card = k m := (Finset.mem_powersetCard.mp hS).2
      let Bad : Set (SimpleGraph (Fin m)) :=
        {G : SimpleGraph (Fin m) | ∃ T : Finset (Fin m), T ≠ S ∧ G.IsNClique (k m) T}
      have hbad_le : (plantedCliqueGiven (Fin m) halfProb S).real Bad ≤ 2 * η m :=
        plantedCliqueGiven_real_not_unique_le hε0 hε1 hm2 hk_le hlog_ε hηm hScard
      have hgood_compl : ∀ G₀ : SimpleGraph (Fin m),
          plantClique S G₀ ∈ Badᶜ →
            (∀ T : Finset (Fin m), (plantClique S G₀).IsNClique (k m) T ↔ T = S) := by
        intro G₀ hG₀ T
        refine ⟨fun hT ↦ by_contra fun hne ↦ hG₀ ⟨T, hne, hT⟩, ?_⟩
        rintro rfl
        exact isNClique_plantClique G₀ hScard
      have hcompl_le : (plantedCliqueGiven (Fin m) halfProb S).real Badᶜ ≤
          (plantedCliqueGiven (Fin m) halfProb S).real
            {G : SimpleGraph (Fin m) | ∀ T : Finset (Fin m), G.IsNClique (k m) T ↔ T = S} := by
        rw [measureReal_def, plantedCliqueGiven_apply halfProb S (Set.toFinite _).measurableSet,
          measureReal_def, plantedCliqueGiven_apply halfProb S (Set.toFinite _).measurableSet,
          ← measureReal_def, ← measureReal_def]
        exact measureReal_mono (fun G₀ hG₀ ↦ hgood_compl G₀ hG₀) (measure_ne_top _ _)
      rw [probReal_compl_eq_one_sub (Set.toFinite Bad).measurableSet] at hcompl_le
      linarith
    have hchoose_pos : (0 : ℝ) < ((m.choose (k m) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk_le)
    calc 1 - 2 * η m
        = (((Fintype.card (Fin m)).choose (k m) : ℝ))⁻¹ *
            ∑ _ ∈ (Finset.univ : Finset (Fin m)).powersetCard (k m), (1 - 2 * η m) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, inv_mul_cancel_left₀ hchoose_pos.ne']
      _ ≤ (((Fintype.card (Fin m)).choose (k m) : ℝ))⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (k m),
              (plantedCliqueGiven (Fin m) halfProb S).real
                {G | ∀ T, G.IsNClique (k m) T ↔ T = S} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_bound) (by positivity)
  · filter_upwards [hkm] with m hk_le
    let _ := isProbabilityMeasure_plantedCliqueJointMeasure
      (V := Fin m) (by simpa using hk_le) halfProb
    exact measureReal_le_one

/-- **Bollobás–Erdős Uniqueness of the Planted Clique (Marginal Form, General Threshold)**: for any
schedule `k : ℕ → ℕ` with eventually `k m ≤ m` and `(2 + ε) * log₂ m ≤ k m` (`ε > 0`), under
`plantedCliqueMeasure (Fin m) (k m) halfProb` the sampled graph contains a unique `(k m)`-clique
with probability tending to `1`. -/
theorem tendsto_plantedCliqueMeasure_unique_of_logb_le {k : ℕ → ℕ}
    (hkm : ∀ᶠ m in Filter.atTop, k m ≤ m)
    (hlog : ∃ ε > (0 : ℝ), ∀ᶠ (m : ℕ) in Filter.atTop, (2 + ε) * Real.logb 2 (m : ℝ) ≤ (k m : ℝ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
        {G : SimpleGraph (Fin m) | ∃! T : Finset (Fin m), G.IsNClique (k m) T})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_plantedCliqueJointMeasure_unique_of_logb_le hkm hlog) tendsto_const_nhds ?_ ?_
  · filter_upwards [hkm] with m hk_le
    let _ := isProbabilityMeasure_plantedCliqueJointMeasure
      (V := Fin m) (by simpa using hk_le) halfProb
    have hmap : (plantedCliqueMeasure (Fin m) (k m) halfProb).real
        {G : SimpleGraph (Fin m) | ∃! T : Finset (Fin m), G.IsNClique (k m) T} =
        (plantedCliqueJointMeasure (Fin m) (k m) halfProb).real
          (Prod.snd ⁻¹'
            {G : SimpleGraph (Fin m) | ∃! T : Finset (Fin m), G.IsNClique (k m) T}) := by
      rw [measureReal_def, plantedCliqueMeasure_def,
        Measure.map_apply measurable_snd (Set.toFinite _).measurableSet, ← measureReal_def]
    rw [hmap]
    exact measureReal_mono (fun p hp ↦ ⟨p.1, (hp p.1).mpr rfl, fun T hT ↦ (hp T).mp hT⟩)
      (measure_ne_top _ _)
  · filter_upwards [hkm] with m hk_le
    let _ := isProbabilityMeasure_plantedCliqueMeasure
      (V := Fin m) (by simpa using hk_le) halfProb
    exact measureReal_le_one

/-- **Bollobás–Erdős Uniqueness in the Planted Clique Hard Regime (Joint Law)**: for every schedule
`k` satisfying `IsPlantedCliqueRegime k`, the planted subset `p.1` is asymptotically almost surely
the unique `(k m)`-clique of `p.2` under `plantedCliqueJointMeasure (Fin m) (k m) halfProb`. -/
theorem tendsto_plantedClique_unique_one {k : ℕ → ℕ} (hk : IsPlantedCliqueRegime k) :
    Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueJointMeasure (Fin m) (k m) halfProb).real
        {p : Finset (Fin m) × SimpleGraph (Fin m) |
          ∀ T : Finset (Fin m), p.2.IsNClique (k m) T ↔ T = p.1})
      Filter.atTop (nhds 1) :=
  tendsto_plantedCliqueJointMeasure_unique_of_logb_le (hk.1.mono fun _ h ↦ h.2) hk.2.1

/-- **Bollobás–Erdős Uniqueness in the Planted Clique Hard Regime (Graph Marginal)**: for every
schedule `k` satisfying `IsPlantedCliqueRegime k`, a graph sampled from
`plantedCliqueMeasure (Fin m) (k m) halfProb` admits a unique `(k m)`-clique with probability
tending to `1`. -/
theorem tendsto_plantedCliqueMeasure_unique_one {k : ℕ → ℕ} (hk : IsPlantedCliqueRegime k) :
    Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
        {G : SimpleGraph (Fin m) | ∃! T : Finset (Fin m), G.IsNClique (k m) T})
      Filter.atTop (nhds 1) :=
  tendsto_plantedCliqueMeasure_unique_of_logb_le (hk.1.mono fun _ h ↦ h.2) hk.2.1

end Uniqueness

/-! ### 3. Canonical Planted Clique Conjecture, Truncation, and Promise Refutation -/

section Conjecture

/-- Average-case hardness of Planted Clique at a specific clique-size schedule `k : ℕ → ℕ`: no
deterministic polynomial-time algorithm `alg : FinGraph × ℕ → List Bool` (under the canonical
adjacency-matrix plus unary size encoding) outputs the indicator bit-vector of a `(k m)`-clique in
`G` with probability tending to `1` under `plantedCliqueMeasure (Fin m) (k m) halfProb`. -/
def PlantedCliqueConjectureAt (k : ℕ → ℕ) : Prop :=
  ¬ ∃ alg : FinGraph × ℕ → List Bool,
    Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
      (id : List Bool → List Bool) alg ∧
    Filter.Tendsto
      (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
        {G : SimpleGraph (Fin m) |
          G.IsNClique (k m)
            (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k m)).getD v.1 false = true)})
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `SimpleGraph.PlantedCliqueConjectureAt`. -/
theorem plantedCliqueConjectureAt_def (k : ℕ → ℕ) :
    PlantedCliqueConjectureAt k =
      (¬ ∃ alg : FinGraph × ℕ → List Bool,
        Computability.ComputableInPolyTime
          (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
          (id : List Bool → List Bool) alg ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
            {G : SimpleGraph (Fin m) |
              G.IsNClique (k m)
                (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k m)).getD v.1 false = true)})
          Filter.atTop (nhds 1)) := rfl

@[simp, grind =]
lemma plantedCliqueConjectureAt_iff {k : ℕ → ℕ} :
    PlantedCliqueConjectureAt k ↔
      ¬ ∃ alg : FinGraph × ℕ → List Bool,
        Computability.ComputableInPolyTime
          (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
          (id : List Bool → List Bool) alg ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
            {G : SimpleGraph (Fin m) |
              G.IsNClique (k m)
                (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k m)).getD v.1 false = true)})
          Filter.atTop (nhds 1) := Iff.rfl

/-- **The Canonical Planted Clique Conjecture** (Jerrum 1992; Alon–Krivelevich–Sudakov 1998): for
every clique-size schedule `k : ℕ → ℕ` in `IsPlantedCliqueRegime` (`(2 + ε) log₂ m ≤ k m` and
`k m = o(√m)`), `PlantedCliqueConjectureAt k` holds. -/
def PlantedCliqueConjecture : Prop :=
  ∀ k : ℕ → ℕ, IsPlantedCliqueRegime k → PlantedCliqueConjectureAt k

/-- Definitional unfolding of `SimpleGraph.PlantedCliqueConjecture`. -/
theorem plantedCliqueConjecture_def :
    PlantedCliqueConjecture =
      (∀ k : ℕ → ℕ, IsPlantedCliqueRegime k → PlantedCliqueConjectureAt k) := rfl

@[simp, grind =]
lemma plantedCliqueConjecture_iff :
    PlantedCliqueConjecture ↔
      ∀ k : ℕ → ℕ, IsPlantedCliqueRegime k → PlantedCliqueConjectureAt k := Iff.rfl

private lemma tendsto_probReal_eq_one_iff_of_inter_eq {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    (hprob : ∀ᶠ m in Filter.atTop, IsProbabilityMeasure (μ m))
    {A B U : ∀ m, Set (Ω m)} (hU : ∀ m, MeasurableSet (U m))
    (hU1 : Filter.Tendsto (fun m ↦ (μ m).real (U m)) Filter.atTop (nhds 1))
    (hinter : ∀ m, A m ∩ U m = B m ∩ U m) :
    Filter.Tendsto (fun m ↦ (μ m).real (A m)) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun m ↦ (μ m).real (B m)) Filter.atTop (nhds 1) := by
  have transfer : ∀ {X Y : ∀ m, Set (Ω m)}, (∀ m, X m ∩ U m ⊆ Y m) →
      Filter.Tendsto (fun m ↦ (μ m).real (X m)) Filter.atTop (nhds 1) →
      Filter.Tendsto (fun m ↦ (μ m).real (Y m)) Filter.atTop (nhds 1) := by
    intro X Y hsub hX1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (hX1.add hU1).sub_const 1) tendsto_const_nhds ?_ ?_
    · filter_upwards [hprob] with m hm
      let _ := hm
      have hunion : (μ m).real (X m ∪ U m) ≤ 1 := measureReal_le_one
      have hinc : (μ m).real (X m) + (μ m).real (U m) =
          (μ m).real (X m ∪ U m) + (μ m).real (X m ∩ U m) :=
        (measureReal_union_add_inter (hU m) (measure_ne_top _ _) (measure_ne_top _ _)).symm
      have hmono : (μ m).real (X m ∩ U m) ≤ (μ m).real (Y m) :=
        measureReal_mono (hsub m) (measure_ne_top _ _)
      linarith
    · filter_upwards [hprob] with m hm
      let _ := hm
      exact measureReal_le_one
  exact ⟨transfer fun m x hx ↦ ((hinter m ▸ hx).1),
    transfer fun m x hx ↦ ((hinter m).symm ▸ hx).1⟩

/-- **Exact-planted-set equivalence**: in `IsPlantedCliqueRegime`, finding any `(k m)`-clique with
probability tending to `1` is equivalent to recovering the exact planted subset `p.1` under
`plantedCliqueJointMeasure (Fin m) (k m) halfProb` with probability tending to `1`. -/
theorem plantedCliqueConjectureAt_iff_recover_planted {k : ℕ → ℕ}
    (hk : IsPlantedCliqueRegime k) :
    PlantedCliqueConjectureAt k ↔
      ¬ ∃ alg : FinGraph × ℕ → List Bool,
        Computability.ComputableInPolyTime
          (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
          (id : List Bool → List Bool) alg ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (plantedCliqueJointMeasure (Fin m) (k m) halfProb).real
            {p : Finset (Fin m) × SimpleGraph (Fin m) |
              (Finset.univ.filter fun v : Fin m ↦
                (alg (⟨m, p.2⟩, k m)).getD v.1 false = true) = p.1})
          Filter.atTop (nhds 1) := by
  rw [plantedCliqueConjectureAt_iff]
  refine not_congr (exists_congr fun alg ↦ and_congr_right fun _ ↦ ?_)
  have hprob : ∀ᶠ m in Filter.atTop,
      IsProbabilityMeasure (plantedCliqueJointMeasure (Fin m) (k m) halfProb) :=
    hk.1.mono fun m hm ↦ isProbabilityMeasure_plantedCliqueJointMeasure (by simpa using hm.2) _
  let A : ∀ m, Set (Finset (Fin m) × SimpleGraph (Fin m)) := fun m ↦
    {p | p.2.IsNClique (k m)
      (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, p.2⟩, k m)).getD v.1 false = true)}
  let B : ∀ m, Set (Finset (Fin m) × SimpleGraph (Fin m)) := fun m ↦
    {p | (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, p.2⟩, k m)).getD v.1 false = true) = p.1}
  let U : ∀ m, Set (Finset (Fin m) × SimpleGraph (Fin m)) := fun m ↦
    {p | ∀ T : Finset (Fin m), p.2.IsNClique (k m) T ↔ T = p.1}
  have hmap : ∀ m, (plantedCliqueMeasure (Fin m) (k m) halfProb).real
      {G : SimpleGraph (Fin m) |
        G.IsNClique (k m)
          (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k m)).getD v.1 false = true)} =
      (plantedCliqueJointMeasure (Fin m) (k m) halfProb).real (A m) := fun m ↦ by
    rw [measureReal_def, plantedCliqueMeasure_def,
      Measure.map_apply measurable_snd (Set.toFinite _).measurableSet, ← measureReal_def]
    rfl
  simp_rw [hmap]
  exact tendsto_probReal_eq_one_iff_of_inter_eq hprob
    (fun _ ↦ (Set.toFinite _).measurableSet) (tendsto_plantedClique_unique_one hk) fun m ↦ by
      ext p
      dsimp only [A, B, U]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hA, hU⟩ ↦ ⟨(hU _).mp hA, hU⟩, fun ⟨hB, hU⟩ ↦ ⟨(hU _).mpr hB, hU⟩⟩

/-- Deterministic bit-list truncation: retains only the first `k` `true` entries among indices
`0, ..., m - 1` of `L : List Bool` and zeroes out all remaining positions. -/
def truncateTrueBits (L : List Bool) (m k : ℕ) : List Bool :=
  (List.range m).map fun i ↦
    L.getD i false && decide (((List.range i).filter (fun j ↦ L.getD j false)).length < k)

/-- Definitional unfolding of `SimpleGraph.truncateTrueBits`. -/
theorem truncateTrueBits_def (L : List Bool) (m k : ℕ) :
    truncateTrueBits L m k =
      (List.range m).map fun i ↦
        L.getD i false &&
          decide (((List.range i).filter (fun j ↦ L.getD j false)).length < k) := rfl

private lemma count_range_finset_filter_fin (m : ℕ) (f : ℕ → Bool) :
    ((List.range m).filter f).length =
      ((Finset.univ : Finset (Fin m)).filter (fun v ↦ f v.1 = true)).card := by
  have hlen : ((List.finRange m).filter (fun v ↦ f v.1)).length =
      ((Finset.univ : Finset (Fin m)).filter (fun v ↦ f v.1 = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext v; simp
  rw [← hlen]
  have hmap : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]; rfl

private lemma length_filter_truncate_aux (L : List Bool) (k : ℕ) :
    ∀ n : ℕ,
      ((List.range n).filter (fun i ↦
        L.getD i false &&
          decide (((List.range i).filter (fun j ↦ L.getD j false)).length < k))).length =
      min k ((List.range n).filter (fun j ↦ L.getD j false)).length
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append, length_filter_truncate_aux L k n]
    cases hbit : L.getD n false
    · simp only [List.filter_cons, hbit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.length_nil, add_zero]
    · by_cases hlt : ((List.range n).filter (fun j ↦ L.getD j false)).length < k
      · simp only [List.filter_cons, hbit, hlt, decide_true, Bool.and_self, ↓reduceIte,
          List.filter_nil, List.length_singleton]; omega
      · simp only [List.filter_cons, hbit, hlt, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.length_nil]; omega

/-- Filtering `Fin m` by `truncateTrueBits L m k` yields a subset of cardinality
`min k #(Finset.univ.filter (fun v : Fin m ↦ L.getD v.1 false = true))`. -/
theorem card_filter_truncateTrueBits (L : List Bool) (m k : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter
      (fun v ↦ (truncateTrueBits L m k).getD v.1 false = true)).card =
    min k ((Finset.univ : Finset (Fin m)).filter (fun v ↦ L.getD v.1 false = true)).card := by
  have hget : ∀ v : Fin m, (truncateTrueBits L m k).getD v.1 false =
      (L.getD v.1 false &&
        decide (((List.range v.1).filter (fun j ↦ L.getD j false)).length < k)) := fun v ↦ by
    simp [truncateTrueBits_def, List.getD_eq_getElem?_getD]
  have hflt : ((Finset.univ : Finset (Fin m)).filter
      (fun v ↦ (truncateTrueBits L m k).getD v.1 false = true)) =
      (Finset.univ : Finset (Fin m)).filter (fun v ↦
        (L.getD v.1 false &&
          decide (((List.range v.1).filter (fun j ↦ L.getD j false)).length < k)) = true) :=
    Finset.filter_congr fun v _ ↦ by rw [hget v]
  rw [hflt,
    ← count_range_finset_filter_fin m (fun i ↦
      L.getD i false && decide (((List.range i).filter (fun j ↦ L.getD j false)).length < k)),
    ← count_range_finset_filter_fin m (fun j ↦ L.getD j false)]
  exact length_filter_truncate_aux L k m

/-- Whenever `L` encodes a clique of `G : SimpleGraph (Fin m)` of cardinality at least `k`,
`truncateTrueBits L m k` encodes an exact `k`-clique of `G`. -/
theorem isNClique_filter_truncateTrueBits {m k : ℕ} {G : SimpleGraph (Fin m)} {L : List Bool}
    (hcl : G.IsClique
      (((Finset.univ : Finset (Fin m)).filter (fun v ↦ L.getD v.1 false = true) :
        Finset (Fin m)) : Set (Fin m)))
    (hcard : k ≤ ((Finset.univ : Finset (Fin m)).filter (fun v ↦ L.getD v.1 false = true)).card) :
    G.IsNClique k
      ((Finset.univ : Finset (Fin m)).filter
        fun v ↦ (truncateTrueBits L m k).getD v.1 false = true) := by
  have hsub : ((Finset.univ : Finset (Fin m)).filter
      fun v ↦ (truncateTrueBits L m k).getD v.1 false = true) ⊆
      (Finset.univ : Finset (Fin m)).filter (fun v ↦ L.getD v.1 false = true) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, truncateTrueBits_def,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2, Option.map_some,
      Option.getD_some, Bool.and_eq_true] at hv ⊢
    exact hv.1
  exact ⟨hcl.subset (Finset.coe_subset.mpr hsub),
    by rw [card_filter_truncateTrueBits, min_eq_left hcard]⟩

section PolyTimeTruncation
open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- `truncateTrueBits` is computable in polynomial time under
`encodeProdList (encodeProdList id unaryUnit) unaryUnit`. -/
theorem computableInPolyTime_truncateTrueBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun p : (List Bool × ℕ) × ℕ ↦ truncateTrueBits p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hm : ComputableInPolyTime enc0 unaryUnit (fun p : (List Bool × ℕ) × ℕ ↦ p.1.2) :=
    pfst.comp psnd
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hk1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hi1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) := pfst.comp hL1
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have hcnt : ComputableInPolyTime enc1 unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦
        ((List.range q.2).filter (fun j ↦ q.1.1.1.getD j false)).length) :=
    hi1.count_lt (pgetD hL2 hj2)
  exact hm.build_bool_list ((pgetD hL1 hi1).and (plt hcnt hk1))

private lemma computableInPolyTime_numVertices_finGraph_prod :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit) unaryUnit
      (fun x : FinGraph × ℕ ↦ x.1.1) :=
  ((pfst.comp (computableInPolyTime_length encodeFinGraph)).comp
    computableInPolyTime_isqrt_unary).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_wrap_truncate {alg : FinGraph × ℕ → List Bool}
    (halg : ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit)
      (id : List Bool → List Bool) alg) :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit)
      (id : List Bool → List Bool)
      (fun x : FinGraph × ℕ ↦ truncateTrueBits (alg x) x.1.1 x.2) :=
  (((halg.prodMk computableInPolyTime_numVertices_finGraph_prod).prodMk psnd).comp
    computableInPolyTime_truncateTrueBits).of_eq fun _ ↦ rfl

end PolyTimeTruncation

/-- Equivalence between `PlantedCliqueConjectureAt k` and average-case hardness of outputting any
clique of cardinality at least `k m` (via polynomial-time `truncateTrueBits`). -/
theorem plantedCliqueConjectureAt_iff_isClique_le_card {k : ℕ → ℕ}
    (hk : ∀ᶠ m in Filter.atTop, k m ≤ m) :
    PlantedCliqueConjectureAt k ↔
      ¬ ∃ alg : FinGraph × ℕ → List Bool,
        Computability.ComputableInPolyTime
          (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
          (id : List Bool → List Bool) alg ∧
        Filter.Tendsto
          (fun m : ℕ ↦ (plantedCliqueMeasure (Fin m) (k m) halfProb).real
            {G : SimpleGraph (Fin m) |
              let S := Finset.univ.filter fun v : Fin m ↦
                (alg (⟨m, G⟩, k m)).getD v.1 false = true
              G.IsClique (S : Set (Fin m)) ∧ k m ≤ S.card})
          Filter.atTop (nhds 1) := by
  rw [plantedCliqueConjectureAt_iff]
  refine not_congr ⟨fun ⟨alg, halg, htend⟩ ↦ ⟨alg, halg, ?_⟩,
    fun ⟨alg, halg, htend⟩ ↦ ⟨fun x ↦ truncateTrueBits (alg x) x.1.1 x.2,
      computableInPolyTime_wrap_truncate halg, ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_ ?_
    · filter_upwards [hk] with m hkm
      let _ := isProbabilityMeasure_plantedCliqueMeasure
        (V := Fin m) (by simpa using hkm) halfProb
      exact measureReal_mono (fun _ hG ↦ ⟨hG.isClique, hG.card_eq.ge⟩) (measure_ne_top _ _)
    · filter_upwards [hk] with m hkm
      let _ := isProbabilityMeasure_plantedCliqueMeasure
        (V := Fin m) (by simpa using hkm) halfProb
      exact measureReal_le_one
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_ ?_
    · filter_upwards [hk] with m hkm
      let _ := isProbabilityMeasure_plantedCliqueMeasure
        (V := Fin m) (by simpa using hkm) halfProb
      exact measureReal_mono (fun _ ⟨hcl, hcard⟩ ↦ isNClique_filter_truncateTrueBits hcl hcard)
        (measure_ne_top _ _)
    · filter_upwards [hk] with m hkm
      let _ := isProbabilityMeasure_plantedCliqueMeasure
        (V := Fin m) (by simpa using hkm) halfProb
      exact measureReal_le_one

/-- **Promise-clique-finder refutation (size-$\ge k$ variant)**: any deterministic polynomial-time
algorithm that outputs a clique of size at least `k` on every finite graph `G` containing a
`k`-clique (`1 ≤ k ≤ m`) refutes `SimpleGraph.PlantedCliqueConjecture`. -/
theorem not_plantedCliqueConjecture_of_promise_clique_ge
    (hfinder : ∃ alg : FinGraph × ℕ → List Bool,
      Computability.ComputableInPolyTime
        (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
        (id : List Bool → List Bool) alg ∧
      ∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ G : SimpleGraph (Fin m),
        (∃ S : Finset (Fin m), G.IsNClique k S) →
          let T := Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k)).getD v.1 false = true
          G.IsClique (T : Set (Fin m)) ∧ k ≤ T.card) :
    ¬ PlantedCliqueConjecture := by
  rcases hfinder with ⟨alg, halg, hspec⟩
  intro hconj
  have hAt := hconj plantedCliqueLogSchedule isPlantedCliqueRegime_plantedCliqueLogSchedule
  rw [plantedCliqueConjectureAt_iff_isClique_le_card
    (isPlantedCliqueRegime_plantedCliqueLogSchedule.1.mono fun _ h ↦ h.2)] at hAt
  refine hAt ⟨alg, halg, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [isPlantedCliqueRegime_plantedCliqueLogSchedule.1] with m ⟨hk1, hkm⟩
  have hkm_card : plantedCliqueLogSchedule m ≤ Fintype.card (Fin m) :=
    (Fintype.card_fin m).symm ▸ hkm
  let _ := isProbabilityMeasure_plantedCliqueMeasure (V := Fin m) hkm_card halfProb
  symm
  refine le_antisymm measureReal_le_one ?_
  rw [← plantedCliqueMeasure_real_exists_isNClique_eq_one (V := Fin m) hkm_card halfProb]
  exact measureReal_mono (fun G hG ↦ hspec m (plantedCliqueLogSchedule m) hk1 hkm G hG)
    (measure_ne_top _ _)

/-- **Promise-clique-finder refutation (exact-$k$ variant)**: any deterministic polynomial-time
algorithm that outputs an exact `k`-clique on every finite graph `G` containing a `k`-clique
(`1 ≤ k ≤ m`) refutes `SimpleGraph.PlantedCliqueConjecture`. -/
theorem not_plantedCliqueConjecture_of_promise_finder
    (hfinder : ∃ alg : FinGraph × ℕ → List Bool,
      Computability.ComputableInPolyTime
        (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
        (id : List Bool → List Bool) alg ∧
      ∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ G : SimpleGraph (Fin m),
        (∃ S : Finset (Fin m), G.IsNClique k S) →
          G.IsNClique k
            (Finset.univ.filter fun v : Fin m ↦ (alg (⟨m, G⟩, k)).getD v.1 false = true)) :
    ¬ PlantedCliqueConjecture := by
  rcases hfinder with ⟨alg, halg, hspec⟩
  exact not_plantedCliqueConjecture_of_promise_clique_ge ⟨alg, halg, fun m k hk1 hkm G hG ↦
    let h := hspec m k hk1 hkm G hG; ⟨h.isClique, h.card_eq.ge⟩⟩

/-- Boundary sharpness at `k = 0`: the constant empty-list algorithm recovers a `0`-clique with
probability `1` for every `m`, so `¬ PlantedCliqueConjectureAt (fun _ ↦ 0)`. -/
theorem not_plantedCliqueConjectureAt_zero : ¬ PlantedCliqueConjectureAt (fun _ ↦ 0) := by
  rw [plantedCliqueConjectureAt_iff, not_not]
  refine ⟨fun _ ↦ [], pconst [], ?_⟩
  refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  symm
  dsimp only
  have huniv : {G : SimpleGraph (Fin m) |
      G.IsNClique 0 (Finset.univ.filter fun v : Fin m ↦ ([] : List Bool).getD v.1 false = true)} =
      Set.univ := by
    ext G; simp [isNClique_iff]
  let _ := isProbabilityMeasure_plantedCliqueMeasure (V := Fin m) (Nat.zero_le _) halfProb
  rw [huniv, probReal_univ]

/-- Boundary sharpness at `k m = m`: outputting `List.replicate k true` in polynomial time recovers
the complete `m`-clique with probability `1` for every `m`, so `¬ PlantedCliqueConjectureAt id`. -/
theorem not_plantedCliqueConjectureAt_id : ¬ PlantedCliqueConjectureAt id := by
  rw [plantedCliqueConjectureAt_iff, not_not]
  have halg : Computability.ComputableInPolyTime
      (Computability.encodeProdList encodeFinGraph Computability.unaryUnit)
      (id : List Bool → List Bool) (fun x : FinGraph × ℕ ↦ List.replicate x.2 true) :=
    ((psnd.prodMk (pconst true)).comp Computability.computableInPolyTime_list_replicate).of_eq
      fun _ ↦ rfl
  refine ⟨fun x ↦ List.replicate x.2 true, halg, ?_⟩
  refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  symm
  dsimp only [id_eq]
  have hflt : (Finset.univ.filter fun v : Fin m ↦ (List.replicate m true).getD v.1 false = true) =
      Finset.univ := by
    ext v; simp [List.getD_eq_getElem?_getD]
  have htop : (⊤ : SimpleGraph (Fin m)).IsNClique m Finset.univ :=
    ⟨fun _ _ _ _ hne ↦ hne, by simp⟩
  have hdir : plantedCliqueMeasure (Fin m) m halfProb = Measure.dirac ⊤ := by
    simpa using plantedCliqueMeasure_card_eq_dirac_top (Fin m) halfProb
  simp_rw [hflt]
  rw [hdir, measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    Set.indicator_of_mem htop, Pi.one_apply, ENNReal.toReal_one]

/-- **Average-case vs. worst-case bridge**: `SimpleGraph.PlantedCliqueConjecture` implies
`¬ PaperLib.Computability.Complexity.PEqNP`, since under
`PaperLib.Computability.Complexity.PEqNP` self-reducibility
of `Clique` yields a deterministic polynomial-time exact `k`-clique finder on every
yes-instance. -/
theorem plantedCliqueConjecture_implies_not_pEqNP (h : PlantedCliqueConjecture) :
    ¬ PaperLib.Computability.Complexity.PEqNP := fun hp ↦ by
  obtain ⟨finder, hpoly, hspec⟩ := Computability.exists_polyTime_clique_finder_of_pEqNP hp
  exact not_plantedCliqueConjecture_of_promise_finder
    ⟨finder, hpoly, fun m k _ _ G hG ↦ (hspec (⟨m, G⟩, k) hG).2⟩ h

end Conjecture

end SimpleGraph
