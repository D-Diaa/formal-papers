module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Combinatorics.HypergraphRegularity.RamseyContainers
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Asymmetric Ramsey Thresholds in Binomial Random Graphs

This module formalizes the (under standard Lean axioms) probabilistic threshold theory for symmetric
and asymmetric
multicolor edge-Ramsey properties of `SimpleGraph.binomialRandomMeasure (Fin n) (p n)` around
`-1 / m₂(H₀, H₁)`:

1. **Canonical definitions, self-density identity, and universe-polymorphic transfers**:
   `SimpleGraph.HasAsymmetricRamseyThreshold`, `SimpleGraph.DeterministicAsymmetricRamseyCondition`,
   `SimpleGraph.KohayakawaKreuterStatement`, target-isomorphism invariance, universe-polymorphic
   transfer lemmas via `Fintype.equivFin`, and `SimpleGraph.mixedTwoDensity_self`.
2. **Boundary laws and hypothesis-sharpness counterexamples**:
   exact `0`-probability and asymptotic `0`-limit at `p = 0` when every `H i` has an edge;
   eventual `1`-probability and `1`-limit at `p = 1` via `SimpleGraph.exists_top_isEdgeRamsey`;
   failure of `HasAsymmetricRamseyThreshold` whenever some `H i` is edgeless (`(K_4, K_3, K_1)`).
3. **Unconditional Rödl–Ruciński random Ramsey `1`-statement**:
   `SimpleGraph.rodlRucinski_one_statement`, proved unconditionally under standard Lean axioms for
   every finite
   non-acyclic graph `H` and every `r ≥ 2` by converting `H` to a `2`-uniform hypergraph and
   applying the Balogh–Morris–Samotij container theorem
   (`TauCeti.UniformHypergraph.tendsto_ramsey_bernoulli_of_density`).
4. **Bollobás second-moment lower bound and threshold-to-density necessity**:
   `SimpleGraph.exists_pos_le_binomialRandomMeasure_isContained`,
   `SimpleGraph.mixedTwoDensity_lt_maximalDensity_of_hasAsymmetricRamseyThreshold`, and its
   symmetric specialization
   `SimpleGraph.maximalTwoDensity_lt_maximalDensity_of_hasSymmetricRamseyThreshold`.

## Main declarations

- `SimpleGraph.HasAsymmetricRamseyThreshold`, `SimpleGraph.hasAsymmetricRamseyThreshold_def`,
  `SimpleGraph.hasAsymmetricRamseyThreshold_iff`,
  `SimpleGraph.hasAsymmetricRamseyThreshold_iff_of_target_iso`.
- `SimpleGraph.DeterministicAsymmetricRamseyCondition`,
  `SimpleGraph.deterministicAsymmetricRamseyCondition_def`,
  `SimpleGraph.deterministicAsymmetricRamseyCondition_iff`,
  `SimpleGraph.DeterministicAsymmetricRamseyCondition.mixedTwoDensity_lt_maximalDensity`.
- `SimpleGraph.KohayakawaKreuterStatement`, `SimpleGraph.kohayakawaKreuterStatement_def`,
  `SimpleGraph.kohayakawaKreuterStatement_iff`,
  `SimpleGraph.KohayakawaKreuterStatement.hasAsymmetricRamseyThreshold`.
- `SimpleGraph.mixedTwoDensity_self`.
- `SimpleGraph.binomialRandomMeasure_isEdgeRamsey_zero_eq_zero`,
  `SimpleGraph.tendsto_binomialRandomMeasure_isEdgeRamsey_zero`,
  `SimpleGraph.binomialRandomMeasure_isEdgeRamsey_one_eventually_one`,
  `SimpleGraph.tendsto_binomialRandomMeasure_isEdgeRamsey_one`,
  `SimpleGraph.binomialRandomMeasure_isEdgeRamsey_eq_one_of_empty_edgeSet`,
  `SimpleGraph.not_hasAsymmetricRamseyThreshold_of_exists_empty_edgeSet`,
  `SimpleGraph.not_hasAsymmetricRamseyThreshold_completeGraph_four_three_one`.
- `SimpleGraph.rodlRucinski_one_statement`.
- `SimpleGraph.exists_pos_le_binomialRandomMeasure_isContained`,
  `SimpleGraph.mixedTwoDensity_lt_maximalDensity_of_hasAsymmetricRamseyThreshold`,
  `SimpleGraph.maximalTwoDensity_lt_maximalDensity_of_hasSymmetricRamseyThreshold`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-! ### 1. Threshold Definitions, Self-Density, and Universe Transfers -/

section Definitions

/-- A finite tuple of simple graphs `H : ∀ i : Fin r, SimpleGraph (W i)` (`2 ≤ r`) has an
*asymmetric Ramsey threshold* at exponent `-1 / m₂(H₀, H₁)` if there exist constants `0 < c < C`
such that `binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}` tends to `1` whenever
eventually `C * n ^ (-1 / m₂(H₀, H₁)) ≤ p n`, and tends to `0` whenever eventually
`p n ≤ c * n ^ (-1 / m₂(H₀, H₁))`. -/
def HasAsymmetricRamseyThreshold {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧
    (∀ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop,
        C * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩))) ≤ (p n : ℝ)) →
      Filter.Tendsto
        (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
        Filter.atTop (nhds 1)) ∧
    (∀ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop,
        (p n : ℝ) ≤ c * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩)))) →
      Filter.Tendsto
        (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
        Filter.atTop (nhds 0))

/-- Definitional unfolding of `SimpleGraph.HasAsymmetricRamseyThreshold`. -/
theorem hasAsymmetricRamseyThreshold_def {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i)) :
    HasAsymmetricRamseyThreshold hr H =
      (∃ c C : ℝ, 0 < c ∧ c < C ∧
        (∀ p : ℕ → unitInterval,
          (∀ᶠ n : ℕ in Filter.atTop,
            C * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩))) ≤
              (p n : ℝ)) →
          Filter.Tendsto
            (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
            Filter.atTop (nhds 1)) ∧
        (∀ p : ℕ → unitInterval,
          (∀ᶠ n : ℕ in Filter.atTop,
            (p n : ℝ) ≤
              c * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩)))) →
          Filter.Tendsto
            (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
            Filter.atTop (nhds 0))) := rfl

@[simp]
theorem hasAsymmetricRamseyThreshold_iff {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i)) :
    HasAsymmetricRamseyThreshold hr H ↔
      ∃ c C : ℝ, 0 < c ∧ c < C ∧
        (∀ p : ℕ → unitInterval,
          (∀ᶠ n : ℕ in Filter.atTop,
            C * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩))) ≤
              (p n : ℝ)) →
          Filter.Tendsto
            (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
            Filter.atTop (nhds 1)) ∧
        (∀ p : ℕ → unitInterval,
          (∀ᶠ n : ℕ in Filter.atTop,
            (p n : ℝ) ≤
              c * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩)))) →
          Filter.Tendsto
            (fun n ↦ (binomialRandomMeasure (Fin n) (p n) {G | G.IsEdgeRamsey H}).toReal)
            Filter.atTop (nhds 0)) := Iff.rfl

private def isoComapSymm {V W : Type*} (φ : V ≃ W) (G : SimpleGraph V) : G ≃g G.comap φ.symm where
  toEquiv := φ
  map_rel_iff' := by simp

private lemma edgeSet_nonempty_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hne : G.edgeSet.Nonempty) : H.edgeSet.Nonempty := by
  obtain ⟨s, hs⟩ := hne
  induction s using Sym2.ind with | _ u v =>
  exact ⟨s(e u, e v), (mem_edgeSet _).mpr (e.map_rel_iff.mpr ((mem_edgeSet _).mp hs))⟩

/-- Invariance of `SimpleGraph.HasAsymmetricRamseyThreshold` under componentwise graph
isomorphisms of the target family across arbitrary universes. -/
theorem hasAsymmetricRamseyThreshold_iff_of_target_iso {r : ℕ} (hr : 2 ≤ r)
    {W : Fin r → Type*} {W' : Fin r → Type*} [∀ i, Fintype (W i)] [∀ i, Fintype (W' i)]
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)}
    (e : ∀ i, H i ≃g H' i) :
    HasAsymmetricRamseyThreshold hr H ↔ HasAsymmetricRamseyThreshold hr H' := by
  have hm : mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩) =
      mixedTwoDensity (H' ⟨0, by omega⟩) (H' ⟨1, hr⟩) :=
    (e ⟨0, by omega⟩).mixedTwoDensity_eq (e ⟨1, hr⟩)
  have hev : ∀ n : ℕ, {G : SimpleGraph (Fin n) | G.IsEdgeRamsey H} =
      {G : SimpleGraph (Fin n) | G.IsEdgeRamsey H'} := fun n ↦ by
    ext G; exact isEdgeRamsey_iff_of_target_iso e
  simp only [hasAsymmetricRamseyThreshold_iff, hm, hev]

/-- The deterministic asymmetric Ramsey condition: for any pair of finite simple graphs `H₁, H₂`
with `1 < m₂(H₂) < m₂(H₁)`, every finite graph `G` satisfying `G.IsEdgeRamsey₂ H₁ H₂` has
maximal subgraph density strictly exceeding `m₂(H₁, H₂)`. -/
def DeterministicAsymmetricRamseyCondition : Prop :=
  ∀ (W₁ W₂ V : Type) [Fintype W₁] [Fintype W₂] [Fintype V]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (G : SimpleGraph V),
    1 < H₂.maximalTwoDensity → H₂.maximalTwoDensity < H₁.maximalTwoDensity →
    G.IsEdgeRamsey₂ H₁ H₂ → mixedTwoDensity H₁ H₂ < G.maximalDensity

/-- Definitional unfolding of `SimpleGraph.DeterministicAsymmetricRamseyCondition`. -/
theorem deterministicAsymmetricRamseyCondition_def :
    DeterministicAsymmetricRamseyCondition =
      (∀ (W₁ W₂ V : Type) [Fintype W₁] [Fintype W₂] [Fintype V]
        (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (G : SimpleGraph V),
        1 < H₂.maximalTwoDensity → H₂.maximalTwoDensity < H₁.maximalTwoDensity →
        G.IsEdgeRamsey₂ H₁ H₂ → mixedTwoDensity H₁ H₂ < G.maximalDensity) := rfl

/-- Equivalence characterization of `SimpleGraph.DeterministicAsymmetricRamseyCondition`. -/
theorem deterministicAsymmetricRamseyCondition_iff :
    DeterministicAsymmetricRamseyCondition ↔
      ∀ (W₁ W₂ V : Type) [Fintype W₁] [Fintype W₂] [Fintype V]
        (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (G : SimpleGraph V),
        1 < H₂.maximalTwoDensity → H₂.maximalTwoDensity < H₁.maximalTwoDensity →
        G.IsEdgeRamsey₂ H₁ H₂ → mixedTwoDensity H₁ H₂ < G.maximalDensity := Iff.rfl

/-- Under standard Lean axioms, universe-polymorphic transfer of
`DeterministicAsymmetricRamseyCondition` to finite
graphs over arbitrary universes. -/
theorem DeterministicAsymmetricRamseyCondition.mixedTwoDensity_lt_maximalDensity
    (hdet : DeterministicAsymmetricRamseyCondition)
    {W₁ W₂ V : Type*} [Finite W₁] [Finite W₂] [Finite V]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G : SimpleGraph V}
    (h1 : 1 < H₂.maximalTwoDensity) (hlt : H₂.maximalTwoDensity < H₁.maximalTwoDensity)
    (hR : G.IsEdgeRamsey₂ H₁ H₂) :
    mixedTwoDensity H₁ H₂ < G.maximalDensity := by
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  cases nonempty_fintype V
  let e₁ := isoComapSymm (Fintype.equivFin W₁) H₁
  let e₂ := isoComapSymm (Fintype.equivFin W₂) H₂
  let eG := isoComapSymm (Fintype.equivFin V) G
  have hres := hdet (Fin (Fintype.card W₁)) (Fin (Fintype.card W₂)) (Fin (Fintype.card V))
    (H₁.comap (Fintype.equivFin W₁).symm)
    (H₂.comap (Fintype.equivFin W₂).symm)
    (G.comap (Fintype.equivFin V).symm)
    (e₂.maximalTwoDensity_eq ▸ h1)
    (e₁.maximalTwoDensity_eq ▸ e₂.maximalTwoDensity_eq ▸ hlt)
    ((eG.isEdgeRamsey₂_iff).mp ((isEdgeRamsey₂_iff_of_target_iso e₁ e₂).mp hR))
  rwa [← e₁.mixedTwoDensity_eq e₂, ← eG.maximalDensity_eq] at hres

/-- The Kohayakawa–Kreuter threshold statement: every finite tuple `H` of `r ≥ 2` nonempty-edge
graphs ordered by nonincreasing maximal `2`-density with `1 < m₂(H₁)` admits an asymmetric Ramsey
threshold at `n ^ (-1 / m₂(H₀, H₁))`. -/
def KohayakawaKreuterStatement : Prop :=
  ∀ (r : ℕ) (hr : 2 ≤ r) (W : Fin r → Type) [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)),
    Antitone (fun i ↦ (H i).maximalTwoDensity) →
    1 < (H ⟨1, hr⟩).maximalTwoDensity →
    (∀ i, (H i).edgeSet.Nonempty) →
    HasAsymmetricRamseyThreshold hr H

/-- Definitional unfolding of `SimpleGraph.KohayakawaKreuterStatement`. -/
theorem kohayakawaKreuterStatement_def :
    KohayakawaKreuterStatement =
      (∀ (r : ℕ) (hr : 2 ≤ r) (W : Fin r → Type) [∀ i, Fintype (W i)]
        (H : ∀ i, SimpleGraph (W i)),
        Antitone (fun i ↦ (H i).maximalTwoDensity) →
        1 < (H ⟨1, hr⟩).maximalTwoDensity →
        (∀ i, (H i).edgeSet.Nonempty) →
        HasAsymmetricRamseyThreshold hr H) := rfl

/-- Equivalence characterization of `SimpleGraph.KohayakawaKreuterStatement`. -/
theorem kohayakawaKreuterStatement_iff :
    KohayakawaKreuterStatement ↔
      ∀ (r : ℕ) (hr : 2 ≤ r) (W : Fin r → Type) [∀ i, Fintype (W i)]
        (H : ∀ i, SimpleGraph (W i)),
        Antitone (fun i ↦ (H i).maximalTwoDensity) →
        1 < (H ⟨1, hr⟩).maximalTwoDensity →
        (∀ i, (H i).edgeSet.Nonempty) →
        HasAsymmetricRamseyThreshold hr H := Iff.rfl

/-- Under standard Lean axioms, universe-polymorphic transfer of `KohayakawaKreuterStatement` to
target families
over an arbitrary universe. -/
theorem KohayakawaKreuterStatement.hasAsymmetricRamseyThreshold
    (hkk : KohayakawaKreuterStatement)
    {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i))
    (hmono : Antitone (fun i ↦ (H i).maximalTwoDensity))
    (hgt : 1 < (H ⟨1, hr⟩).maximalTwoDensity)
    (hne : ∀ i, (H i).edgeSet.Nonempty) :
    HasAsymmetricRamseyThreshold hr H := by
  let W' : Fin r → Type := fun i ↦ Fin (Fintype.card (W i))
  let H' : ∀ i, SimpleGraph (W' i) := fun i ↦ (H i).comap (Fintype.equivFin (W i)).symm
  let e : ∀ i, H i ≃g H' i := fun i ↦ isoComapSymm (Fintype.equivFin (W i)) (H i)
  have hmono' : Antitone (fun i ↦ (H' i).maximalTwoDensity) := by
    intro i j hij
    dsimp only
    rw [← (e i).maximalTwoDensity_eq, ← (e j).maximalTwoDensity_eq]
    exact hmono hij
  have hgt' : 1 < (H' ⟨1, hr⟩).maximalTwoDensity := by
    rwa [← (e ⟨1, hr⟩).maximalTwoDensity_eq]
  have hne' : ∀ i, (H' i).edgeSet.Nonempty := fun i ↦ edgeSet_nonempty_of_iso (e i) (hne i)
  exact (hasAsymmetricRamseyThreshold_iff_of_target_iso hr e).mpr
    (hkk r hr W' H' hmono' hgt' hne')

/-- For any finite graph `H` with `0 < H.maximalTwoDensity`,
`mixedTwoDensity H H = H.maximalTwoDensity`. -/
theorem mixedTwoDensity_self {W : Type*} [Finite W] {H : SimpleGraph W}
    (hpos : 0 < H.maximalTwoDensity) :
    mixedTwoDensity H H = H.maximalTwoDensity :=
  le_antisymm (mixedTwoDensity_le_maximalTwoDensity hpos le_rfl)
    (maximalTwoDensity_le_mixedTwoDensity hpos le_rfl)

end Definitions

/-! ### 2. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- At `p = 0`, if every target graph `H i` has at least one edge, then
`binomialRandomMeasure (Fin n) 0` assigns probability `0` to `{G | G.IsEdgeRamsey H}` for every
`n : ℕ`. -/
theorem binomialRandomMeasure_isEdgeRamsey_zero_eq_zero {r : ℕ} {W : Fin r → Type*}
    (H : ∀ i, SimpleGraph (W i)) (hne : ∀ i, (H i).edgeSet.Nonempty) (n : ℕ) :
    (binomialRandomMeasure (Fin n) 0 {G | G.IsEdgeRamsey H}).toReal = 0 := by
  have hnot : ¬ (⊥ : SimpleGraph (Fin n)).IsEdgeRamsey H := by
    intro hR
    let C : (⊥ : SimpleGraph (Fin n)).EdgeLabeling (Fin r) :=
      fun e ↦ False.elim (by simpa using e.2)
    obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
    obtain ⟨e, he⟩ := hne i
    induction e using Sym2.ind with | _ u v =>
    have hadj : (C.labelGraph i).Adj (f u) (f v) := f.toHom.map_adj ((mem_edgeSet _).mp he)
    exact EdgeLabeling.labelGraph_le C hadj
  have hm : MeasurableSet {G : SimpleGraph (Fin n) | G.IsEdgeRamsey H} :=
    (Set.toFinite _).measurableSet
  rw [binomialRandomMeasure_zero, Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot,
    ENNReal.toReal_zero]

/-- At constant `p = 0`, if every `H i` has at least one edge, the Ramsey probability under
`binomialRandomMeasure (Fin n) 0` tends to `0` as `n → ∞`. -/
theorem tendsto_binomialRandomMeasure_isEdgeRamsey_zero {r : ℕ} {W : Fin r → Type*}
    (H : ∀ i, SimpleGraph (W i)) (hne : ∀ i, (H i).edgeSet.Nonempty) :
    Filter.Tendsto
      (fun n ↦ (binomialRandomMeasure (Fin n) 0 {G | G.IsEdgeRamsey H}).toReal)
      Filter.atTop (nhds 0) := by
  simp_rw [binomialRandomMeasure_isEdgeRamsey_zero_eq_zero H hne]
  exact tendsto_const_nhds

/-- At `p = 1`, for any finite family `H` on `Fin r`, eventually as `n → ∞` the complete graph
`⊤ : SimpleGraph (Fin n)` is edge-Ramsey for `H`, so `binomialRandomMeasure (Fin n) 1` assigns
probability `1` to `{G | G.IsEdgeRamsey H}`. -/
theorem binomialRandomMeasure_isEdgeRamsey_one_eventually_one {r : ℕ} {W : Fin r → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (binomialRandomMeasure (Fin n) 1 {G | G.IsEdgeRamsey H}).toReal = 1 := by
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey H
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have htop : (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey H :=
    (isContained_top_iff.mpr ⟨Fin.castLEEmb hn⟩).isEdgeRamsey hN
  have hm : MeasurableSet {G : SimpleGraph (Fin n) | G.IsEdgeRamsey H} :=
    (Set.toFinite _).measurableSet
  rw [binomialRandomMeasure_one, Measure.dirac_apply' _ hm, Set.indicator_of_mem htop,
    Pi.one_apply, ENNReal.toReal_one]

/-- At constant `p = 1`, for any finite family `H` on `Fin r`, the Ramsey probability under
`binomialRandomMeasure (Fin n) 1` tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandomMeasure_isEdgeRamsey_one {r : ℕ} {W : Fin r → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    Filter.Tendsto
      (fun n ↦ (binomialRandomMeasure (Fin n) 1 {G | G.IsEdgeRamsey H}).toReal)
      Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr'
    ((binomialRandomMeasure_isEdgeRamsey_one_eventually_one H).mono fun _ h ↦ h.symm)

/-- If some target graph `H i` has no edges (`(H i).edgeSet = ∅`), then for every `n ≥ |W i|` and
every `p : unitInterval`, every graph on `Fin n` is edge-Ramsey for `H`, so
`(binomialRandomMeasure (Fin n) p {G | G.IsEdgeRamsey H}).toReal = 1`. -/
theorem binomialRandomMeasure_isEdgeRamsey_eq_one_of_empty_edgeSet {r : ℕ}
    {W : Fin r → Type*} [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i))
    {i : Fin r} (hi : (H i).edgeSet = ∅) {n : ℕ} (hn : Fintype.card (W i) ≤ n)
    (p : unitInterval) :
    (binomialRandomMeasure (Fin n) p {G | G.IsEdgeRamsey H}).toReal = 1 := by
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hn :
    Fintype.card (W i) ≤ Fintype.card (Fin n))
  have hall : {G : SimpleGraph (Fin n) | G.IsEdgeRamsey H} = Set.univ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [isEdgeRamsey_iff]
    intro C
    refine ⟨i, ⟨⟨emb, fun {u v} huv ↦ ?_⟩, emb.injective⟩⟩
    have hmem : s(u, v) ∈ (H i).edgeSet := (mem_edgeSet _).mpr huv
    rw [hi] at hmem
    exact False.elim hmem
  rw [hall, measure_univ, ENNReal.toReal_one]

/-- **Sharpness of the nonempty-edge hypothesis**: if `∃ i, (H i).edgeSet = ∅`, then the threshold
property `HasAsymmetricRamseyThreshold hr H` fails (since the `0`-statement fails at `p = 0`). -/
theorem not_hasAsymmetricRamseyThreshold_of_exists_empty_edgeSet {r : ℕ} (hr : 2 ≤ r)
    {W : Fin r → Type*} [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i))
    (h_empty : ∃ i, (H i).edgeSet = ∅) :
    ¬ HasAsymmetricRamseyThreshold hr H := by
  intro hthr
  obtain ⟨i, hi⟩ := h_empty
  obtain ⟨c, C, hc0, _, _, h0⟩ := (hasAsymmetricRamseyThreshold_iff hr H).mp hthr
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ((0 : unitInterval) : ℝ) ≤
        c * (n : ℝ) ^ (-(1 / mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩))) :=
    Filter.Eventually.of_forall fun n ↦ by
      simpa using mul_nonneg hc0.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have ht0 := h0 (fun _ ↦ 0) hbound
  have ht1 : Filter.Tendsto
      (fun n ↦ (binomialRandomMeasure (Fin n) 0 {G | G.IsEdgeRamsey H}).toReal)
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Fintype.card (W i), fun n hn ↦
      (binomialRandomMeasure_isEdgeRamsey_eq_one_of_empty_edgeSet H hi hn 0).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-- **Concrete sharpness witness `(K_4, K_3, K_1)`**: the triple
`H = (completeGraph (Fin 4), completeGraph (Fin 3), completeGraph (Fin 1))` satisfies
`m₂(K_4) = 5 / 2 ≥ m₂(K_3) = 2 > 1 ≥ m₂(K_1) = 0` (so `Antitone (fun i ↦ (H i).maximalTwoDensity)`
and `1 < (H ⟨1, _⟩).maximalTwoDensity` hold), yet `HasAsymmetricRamseyThreshold` fails because
`K_1` has empty edge set. -/
theorem not_hasAsymmetricRamseyThreshold_completeGraph_four_three_one :
    let H : ∀ i : Fin 3, SimpleGraph (Fin (![4, 3, 1] i)) :=
      fun i ↦ completeGraph (Fin (![4, 3, 1] i))
    Antitone (fun i ↦ (H i).maximalTwoDensity) ∧
      1 < (H ⟨1, by decide⟩).maximalTwoDensity ∧
      (H ⟨0, by decide⟩).maximalTwoDensity = 5 / 2 ∧
      (H ⟨1, by decide⟩).maximalTwoDensity = 2 ∧
      (H ⟨2, by decide⟩).maximalTwoDensity = 0 ∧
      ¬ HasAsymmetricRamseyThreshold (by decide : 2 ≤ 3) H := by
  intro H
  have h0 : (H ⟨0, by decide⟩).maximalTwoDensity = 5 / 2 :=
    maximalTwoDensity_completeGraph_fin_four
  have h1 : (H ⟨1, by decide⟩).maximalTwoDensity = 2 :=
    maximalTwoDensity_completeGraph_fin_three
  have hempty : (H ⟨2, by decide⟩).edgeSet = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have hu : u.val < 1 := u.isLt
    have hv : v.val < 1 := v.isLt
    exact ((mem_edgeSet _).mp he).ne (Fin.ext (by omega))
  have h2 : (H ⟨2, by decide⟩).maximalTwoDensity = 0 :=
    maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero (by rw [hempty, Set.ncard_empty])
  have hmono : Antitone (fun i ↦ (H i).maximalTwoDensity) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.isValue] at hij ⊢
    all_goals first | exact absurd hij (by decide) | linarith [h0, h1, h2]
  exact ⟨hmono, by linarith, h0, h1, h2,
    not_hasAsymmetricRamseyThreshold_of_exists_empty_edgeSet (by decide : 2 ≤ 3) H
      ⟨⟨2, by decide⟩, hempty⟩⟩

end BaseCasesAndSharpness

/-! ### 3. Unconditional Rödl–Ruciński Random Ramsey 1-Statement -/

section RodlRucinskiOneStatement

open scoped Finset ProbabilityTheory

private lemma sym2_toFinset_injective {α : Type*} [DecidableEq α] :
    Function.Injective (Sym2.toFinset : Sym2 α → Finset α) := by
  intro s t h
  induction s using Sym2.ind with | _ a b =>
  induction t using Sym2.ind with | _ c d =>
  simp only [Sym2.toFinset_mk_eq] at h
  have ha : a = c ∨ a = d := by simpa using (Finset.ext_iff.mp h a).mp (by simp)
  have hb : b = c ∨ b = d := by simpa using (Finset.ext_iff.mp h b).mp (by simp)
  have hc : c = a ∨ c = b := by simpa using (Finset.ext_iff.mp h c).mpr (by simp)
  have hd : d = a ∨ d = b := by simpa using (Finset.ext_iff.mp h d).mpr (by simp)
  rcases ha with rfl | rfl <;> rcases hb with h2 | h2
  · subst h2; rcases hd with rfl | rfl <;> rfl
  · subst h2; rfl
  · subst h2; exact Sym2.eq_swap
  · subst h2; rcases hc with rfl | rfl <;> rfl

private noncomputable def toTwoUniform {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) : TauCeti.UniformHypergraph 2 W := by
  classical
  refine ⟨H.edgeFinset.image Sym2.toFinset, fun e he ↦ ?_⟩
  rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
  exact Sym2.card_toFinset_of_not_isDiag s (H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hs))

private lemma mem_toTwoUniform_edges_iff {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {u v : W} :
    ({u, v} : Finset W) ∈ (toTwoUniform H).edges ↔ H.Adj u v := by
  classical
  change ({u, v} : Finset W) ∈ H.edgeFinset.image Sym2.toFinset ↔ H.Adj u v
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨s, hs, hEq⟩
    have hsEq : s = s(u, v) := sym2_toFinset_injective (hEq.trans Sym2.toFinset_mk_eq.symm)
    subst hsEq
    exact (mem_edgeSet _).mp (mem_edgeFinset.mp hs)
  · intro huv
    exact Finset.mem_image.mpr
      ⟨s(u, v), mem_edgeFinset.mpr ((mem_edgeSet _).mpr huv), Sym2.toFinset_mk_eq⟩

private lemma exists_two_le_degree_toTwoUniform {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hacyc : ¬ H.IsAcyclic) :
    ∃ v : W, 2 ≤ (toTwoUniform H).degree v := by
  classical
  have hm2 : 1 < H.maximalTwoDensity := one_lt_maximalTwoDensity_iff_not_isAcyclic.mpr hacyc
  obtain ⟨J, hbal, hconn, hJeq⟩ := exists_isStrictlyTwoBalanced_subgraph_of_one_lt hm2
  let _ : Fintype J.verts := Fintype.ofFinite J.verts
  obtain ⟨v⟩ := hconn.nonempty
  have hdeg := hbal.two_le_degree (hJeq.symm ▸ hm2) v
  have hcard : 2 ≤ #(J.coe.neighborFinset v) := by
    rw [card_neighborFinset_eq_degree]
    convert hdeg
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(J.coe.neighborFinset v))
  have hadj₁ : H.Adj v.1 w₁.1 := J.adj_sub ((mem_neighborFinset _ _ _).mp hw₁)
  have hadj₂ : H.Adj v.1 w₂.1 := J.adj_sub ((mem_neighborFinset _ _ _).mp hw₂)
  have hne' : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
  have hmem₁ : ({v.1, w₁.1} : Finset W) ∈ (toTwoUniform H).incEdges v.1 := by
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff]
    exact ⟨mem_toTwoUniform_edges_iff.mpr hadj₁, Finset.mem_insert_self _ _⟩
  have hmem₂ : ({v.1, w₂.1} : Finset W) ∈ (toTwoUniform H).incEdges v.1 := by
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff]
    exact ⟨mem_toTwoUniform_edges_iff.mpr hadj₂, Finset.mem_insert_self _ _⟩
  have hne_e : ({v.1, w₁.1} : Finset W) ≠ {v.1, w₂.1} := by
    intro hEq
    have hw₁_in : w₁.1 ∈ ({v.1, w₂.1} : Finset W) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hw₁_in with h1 | h2
    · exact (H.ne_of_adj hadj₁).symm h1
    · exact hne' (Finset.mem_singleton.mp h2)
  refine ⟨v.1, ?_⟩
  rw [TauCeti.UniformHypergraph.degree_def]
  calc 2 = #({({v.1, w₁.1} : Finset W), {v.1, w₂.1}} : Finset (Finset W)) :=
        (Finset.card_pair hne_e).symm
    _ ≤ #((toTwoUniform H).incEdges v.1) :=
        Finset.card_le_card (Finset.insert_subset hmem₁ (Finset.singleton_subset_iff.mpr hmem₂))

private lemma twoUniform_density_le_maximalTwoDensity {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {E' : Finset (Finset W)} (hsub : E' ⊆ (toTwoUniform H).edges)
    (h2 : 2 ≤ #E') :
    ((#E' : ℝ) - 1) / ((#(E'.biUnion id) : ℝ) - (2 : ℝ)) ≤ H.maximalTwoDensity := by
  classical
  set S : Finset W := E'.biUnion id
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #E')
  have hc₁ : #e₁ = 2 := (toTwoUniform H).edge_card e₁ (hsub he₁)
  have hc₂ : #e₂ = 2 := (toTwoUniform H).edge_card e₂ (hsub he₂)
  have hnsub : ¬ e₂ ⊆ e₁ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨x, hx₂, hx₁⟩ := Finset.not_subset.mp hnsub
  have hins : insert x e₁ ⊆ S := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy₁
    · exact Finset.mem_biUnion.mpr ⟨e₂, he₂, hx₂⟩
    · exact Finset.mem_biUnion.mpr ⟨e₁, he₁, hy₁⟩
  have hS3 : 3 ≤ #S := by
    calc 3 = #(insert x e₁) := by rw [Finset.card_insert_of_notMem hx₁, hc₁]
      _ ≤ #S := Finset.card_le_card hins
  have hsub_ind : E' ⊆ (H.induce (S : Set W)).edgeFinset.image
      (fun s ↦ (Sym2.map (Subtype.val : ↥(S : Set W) → W) s).toFinset) := by
    intro e he
    have heF : e ∈ H.edgeFinset.image Sym2.toFinset := hsub he
    rcases Finset.mem_image.mp heF with ⟨s, hs, rfl⟩
    induction s using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := (mem_edgeSet _).mp (mem_edgeFinset.mp hs)
    have hu : u ∈ S := Finset.mem_biUnion.mpr
      ⟨s(u, v).toFinset, he, by rw [Sym2.toFinset_mk_eq]; exact Finset.mem_insert_self _ _⟩
    have hv : v ∈ S := Finset.mem_biUnion.mpr
      ⟨s(u, v).toFinset, he, by
        rw [Sym2.toFinset_mk_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact Finset.mem_image.mpr
      ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr ((mem_edgeSet _).mpr huv), rfl⟩
  have hcard_le : #E' ≤ (H.induce (S : Set W)).edgeSet.ncard := by
    calc #E' ≤ #((H.induce (S : Set W)).edgeFinset.image
          (fun s ↦ (Sym2.map (Subtype.val : ↥(S : Set W) → W) s).toFinset)) :=
          Finset.card_le_card hsub_ind
      _ ≤ #(H.induce (S : Set W)).edgeFinset := Finset.card_image_le
      _ = (H.induce (S : Set W)).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hden_pos : (0 : ℝ) < (#S : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS3
    linarith
  have hnum_le : (#E' : ℝ) - 1 ≤ ((H.induce (S : Set W)).edgeSet.ncard : ℝ) - 1 := by
    have : (#E' : ℝ) ≤ ((H.induce (S : Set W)).edgeSet.ncard : ℝ) := by exact_mod_cast hcard_le
    linarith
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
    (H.induced_twoDensity_le_maximalTwoDensity hS3)

private lemma isEdgeRamsey_const_iff_twoUniform {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {r n : ℕ} (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) :
    G.IsEdgeRamsey (fun _ : Fin r ↦ H) ↔
      ∀ χ : Finset (Fin n) → Fin r, ∃ c : Fin r,
        ∃ f : W → Fin n, Function.Injective f ∧
          ∀ e ∈ (toTwoUniform H).edges, e.image f ∈ (toTwoUniform G).edges ∧ χ (e.image f) = c := by
  classical
  rw [isEdgeRamsey_iff]
  constructor
  · intro hR χ
    let C : G.EdgeLabeling (Fin r) := fun e ↦ χ e.1.toFinset
    obtain ⟨c, ⟨f⟩⟩ := hR C
    refine ⟨c, f, f.injective, fun e he ↦ ?_⟩
    have he' : e ∈ H.edgeFinset.image Sym2.toFinset := he
    rcases Finset.mem_image.mp he' with ⟨s, hs, rfl⟩
    induction s using Sym2.ind with | _ u v =>
    have huv : H.Adj u v := (mem_edgeSet _).mp (mem_edgeFinset.mp hs)
    have hlab : (C.labelGraph c).Adj (f u) (f v) := f.toHom.map_adj huv
    obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj (f u) (f v)).mp hlab
    have himg : s(u, v).toFinset.image f = {f u, f v} := by
      rw [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton]
    rw [himg]
    refine ⟨mem_toTwoUniform_edges_iff.mpr hadj, ?_⟩
    simpa [C, Sym2.toFinset_mk_eq] using hcol
  · intro hR C
    let χ : Finset (Fin n) → Fin r := fun e ↦
      if h : ∃ s : G.edgeSet, s.1.toFinset = e then C h.choose else ⟨0, by omega⟩
    have hχ : ∀ s : G.edgeSet, χ s.1.toFinset = C s := fun s ↦ by
      have hex : ∃ s' : G.edgeSet, s'.1.toFinset = s.1.toFinset := ⟨s, rfl⟩
      dsimp only [χ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      congr 1
      exact Subtype.ext (sym2_toFinset_injective hex.choose_spec)
    obtain ⟨c, f, hfinj, hf⟩ := hR χ
    refine ⟨c, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hfinj⟩⟩⟩
    have he_mem : ({u, v} : Finset W) ∈ (toTwoUniform H).edges :=
      mem_toTwoUniform_edges_iff.mpr huv
    obtain ⟨hmem, hcol⟩ := hf {u, v} he_mem
    have himg : ({u, v} : Finset W).image f = {f u, f v} := by
      rw [Finset.image_insert, Finset.image_singleton]
    rw [himg] at hmem hcol
    have hadj : G.Adj (f u) (f v) := mem_toTwoUniform_edges_iff.mp hmem
    refine (EdgeLabeling.labelGraph_adj (f u) (f v)).mpr ⟨hadj, ?_⟩
    have hs := hχ ⟨s(f u, f v), (mem_edgeSet _).mpr hadj⟩
    rw [Sym2.toFinset_mk_eq] at hs
    exact hs.symm.trans hcol

private lemma binomialRandomMeasure_isEdgeRamsey_toReal_eq_bernoulliSum
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) {r : ℕ} (hr : 2 ≤ r)
    (n : ℕ) (q : unitInterval) :
    (binomialRandomMeasure (Fin n) q {G | G.IsEdgeRamsey (fun _ : Fin r ↦ H)}).toReal =
      ∑ E ∈ (TauCeti.UniformHypergraph.complete 2 (Fin n)).edges.powerset,
        Set.indicator
          {E | ∀ χ : Finset (Fin n) → Fin r, ∃ c : Fin r,
            ∃ f : W → Fin n, Function.Injective f ∧
              ∀ e ∈ (toTwoUniform H).edges, e.image f ∈ E ∧ χ (e.image f) = c}
          (Finset.bernoulliWeight (q : ℝ) (TauCeti.UniformHypergraph.complete 2 (Fin n)).edges)
          E := by
  classical
  set A : Set (SimpleGraph (Fin n)) := {G | G.IsEdgeRamsey (fun _ : Fin r ↦ H)}
  have hA_eq : A = ((Finset.univ.filter (· ∈ A) : Finset (SimpleGraph (Fin n))) :
      Set (SimpleGraph (Fin n))) := by
    ext G; simp
  have hlhs : (binomialRandomMeasure (Fin n) q A).toReal =
      ∑ G : SimpleGraph (Fin n), Set.indicator A (fun G ↦ (G(Fin n, q)).real {G}) G := by
    rw [binomialRandomMeasure_eq_binomialRandom, hA_eq, ← MeasureTheory.sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    by_cases hG : G ∈ A
    · simp [hG, measureReal_def]
    · simp [hG]
  rw [hlhs]
  refine Finset.sum_bij (fun G _ ↦ (toTwoUniform G).edges) ?_ ?_ ?_ ?_
  · intro G _
    refine Finset.mem_powerset.mpr fun e he ↦ ?_
    exact TauCeti.UniformHypergraph.mem_edges_complete.mpr ((toTwoUniform G).edge_card e he)
  · intro G₁ _ G₂ _ hEq
    ext u v
    rw [← mem_toTwoUniform_edges_iff, ← mem_toTwoUniform_edges_iff, hEq]
  · intro E hE
    have hEsub : E ⊆ (TauCeti.UniformHypergraph.complete 2 (Fin n)).edges :=
      Finset.mem_powerset.mp hE
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ ({u, v} : Finset (Fin n)) ∈ E
        symm := ⟨fun u v h ↦ by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun u h ↦ by
          have hcard : #({u, u} : Finset (Fin n)) = 2 :=
            TauCeti.UniformHypergraph.mem_edges_complete.mp (hEsub h)
          simp at hcard⟩ }
    refine ⟨G, Finset.mem_univ G, ?_⟩
    ext e
    constructor
    · intro he
      have hcard : #e = 2 := (toTwoUniform G).edge_card e he
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcard
      exact mem_toTwoUniform_edges_iff.mp he
    · intro he
      have hcard : #e = 2 := TauCeti.UniformHypergraph.mem_edges_complete.mp (hEsub he)
      obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcard
      exact mem_toTwoUniform_edges_iff.mpr he
  · intro G _
    have hsub : (toTwoUniform G).edges ⊆ (TauCeti.UniformHypergraph.complete 2 (Fin n)).edges :=
      fun e he ↦ TauCeti.UniformHypergraph.mem_edges_complete.mpr ((toTwoUniform G).edge_card e he)
    have hcard_edges : #(toTwoUniform G).edges = G.edgeSet.ncard := by
      change #(G.edgeFinset.image Sym2.toFinset) = G.edgeSet.ncard
      rw [Finset.card_image_of_injective _ sym2_toFinset_injective,
        ← Set.ncard_coe_finset, coe_edgeFinset]
    have hweight : (G(Fin n, q)).real {G} =
        Finset.bernoulliWeight (q : ℝ)
          (TauCeti.UniformHypergraph.complete 2 (Fin n)).edges (toTwoUniform G).edges := by
      rw [binomialRandom_real_singleton, Finset.bernoulliWeight_def,
        Finset.card_sdiff_of_subset hsub, TauCeti.UniformHypergraph.card_edges_complete,
        Fintype.card_fin, hcard_edges]
    have hiff := isEdgeRamsey_const_iff_twoUniform (H := H) hr G
    by_cases hG : G ∈ A
    · rw [Set.indicator_of_mem hG, Set.indicator_of_mem (hiff.mp hG), hweight]
    · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem (fun h ↦ hG (hiff.mpr h))]

/-- **Unconditional Rödl–Ruciński random Ramsey `1`-statement**: for every finite non-acyclic simple
graph `H` (`¬ H.IsAcyclic`, equivalently `1 < H.maximalTwoDensity`) and every `r ≥ 2`, there exists
a constant `C > 0` such that whenever `p : ℕ → unitInterval` eventually satisfies
`C * n ^ (-1 / H.maximalTwoDensity) ≤ p n`, the probability that
`binomialRandomMeasure (Fin n) (p n)` is `r`-color edge-Ramsey for `H` converges to `1`. -/
theorem rodlRucinski_one_statement {W : Type*} [Finite W] {H : SimpleGraph W}
    (hacyc : ¬ H.IsAcyclic) {r : ℕ} (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℕ → unitInterval,
        (∀ᶠ n : ℕ in Filter.atTop,
          C * (n : ℝ) ^ (-(1 / H.maximalTwoDensity)) ≤ (p n : ℝ)) →
        Filter.Tendsto
          (fun n ↦ (binomialRandomMeasure (Fin n) (p n)
            {G | G.IsEdgeRamsey (fun _ : Fin r ↦ H)}).toReal)
          Filter.atTop (nhds 1) := by
  cases nonempty_fintype W
  classical
  obtain ⟨C, hC, hlim⟩ := TauCeti.UniformHypergraph.tendsto_ramsey_bernoulli_of_density
    (k := 2) (by decide) hr (toTwoUniform H) (exists_two_le_degree_toTwoUniform hacyc)
    (fun E' hsub h2 ↦ twoUniform_density_le_maximalTwoDensity H hsub h2)
  refine ⟨C, hC, fun p hp ↦ ?_⟩
  exact (hlim (fun n ↦ (p n : ℝ)) (fun n ↦ (p n).2) hp).congr fun n ↦
    (binomialRandomMeasure_isEdgeRamsey_toReal_eq_bernoulliSum H hr n (p n)).symm

end RodlRucinskiOneStatement

/-! ### 4. Bollobás Second-Moment Subgraph Lower Bound and Threshold-to-Density Necessity -/

section BollobasAndDensityNecessity

open scoped Finset

private lemma pow_le_two_pow_mul_descFactorial (n : ℕ) :
    ∀ k : ℕ, 2 * k ≤ n → n ^ k ≤ 2 ^ k * n.descFactorial k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pow_le_two_pow_mul_descFactorial n k (by omega)
    have hfac : n ≤ 2 * (n - k) := by omega
    calc n ^ (k + 1) = n * n ^ k := by rw [pow_succ']
      _ ≤ (2 * (n - k)) * (2 ^ k * n.descFactorial k) := Nat.mul_le_mul hfac ih
      _ = 2 ^ (k + 1) * ((n - k) * n.descFactorial k) := by rw [pow_succ']; ring
      _ = 2 ^ (k + 1) * n.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

private lemma ncard_edgeSet_map {V W : Type*} (G : SimpleGraph V) (φ : V ↪ W) :
    (G.map φ).edgeSet.ncard = G.edgeSet.ncard := by
  have heq : (G.map φ).edgeSet = Sym2.map φ '' G.edgeSet := by
    ext s
    induction s using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, map_adj, Set.mem_image]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact ⟨s(u, v), (mem_edgeSet _).mpr huv, rfl⟩
    · rintro ⟨e, he, hmap⟩
      induction e using Sym2.ind with | _ u v =>
      have hmap' : (φ u = a ∧ φ v = b) ∨ (φ u = b ∧ φ v = a) := by simpa using hmap
      rcases hmap' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, v, (mem_edgeSet _).mp he, rfl, rfl⟩
      · exact ⟨v, u, ((mem_edgeSet _).mp he).symm, rfl, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

private lemma ncard_edgeSet_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  have hsub : Sym2.map (Subtype.val : ↥(S : Set V) → V) '' (G.induce (S : Set V)).edgeSet ⊆
      G.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ u v =>
    simpa [mem_edgeSet] using (mem_edgeSet _).mp he
  calc (G.induce (S : Set V)).edgeSet.ncard
      = (Sym2.map (Subtype.val : ↥(S : Set V) → V) '' (G.induce (S : Set V)).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma ncard_edgeSet_map_sup_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (φ ψ : V ↪ Fin n) {S : Finset V}
    (hS : ∀ x : V, x ∈ S ↔ φ x ∈ Set.range ψ) :
    2 * G.edgeSet.ncard - (G.induce (S : Set V)).edgeSet.ncard ≤
      (G.map φ ⊔ G.map ψ).edgeSet.ncard := by
  have hunion : (G.map φ ⊔ G.map ψ).edgeSet.ncard +
      ((G.map φ).edgeSet ∩ (G.map ψ).edgeSet).ncard = 2 * G.edgeSet.ncard := by
    rw [edgeSet_sup, Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _),
      ncard_edgeSet_map, ncard_edgeSet_map, two_mul]
  have hinter : ((G.map φ).edgeSet ∩ (G.map ψ).edgeSet).ncard ≤
      (G.induce (S : Set V)).edgeSet.ncard := by
    let f : ↥(S : Set V) → Fin n := fun x ↦ φ x.1
    have hsub : (G.map φ).edgeSet ∩ (G.map ψ).edgeSet ⊆
        Sym2.map f '' (G.induce (S : Set V)).edgeSet := by
      rintro e ⟨heφ, heψ⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, map_adj] at heφ heψ
      obtain ⟨u, v, huv, rfl, rfl⟩ := heφ
      obtain ⟨x, y, _, h1, h2⟩ := heψ
      have hu : u ∈ S := (hS u).mpr ⟨x, h1⟩
      have hv : v ∈ S := (hS v).mpr ⟨y, h2⟩
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (mem_edgeSet _).mpr huv, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  omega

private lemma card_compl_image_eq {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {f : S → V} (hf : Function.Injective f) :
    Fintype.card {y : V // y ∉ Finset.univ.image f} = Fintype.card V - #S := by
  classical
  have himg : #(Finset.univ.image f) = #S := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  rw [Fintype.card_subtype, ← himg]
  have hfilt : (Finset.univ : Finset V).filter (fun y ↦ y ∉ Finset.univ.image f) =
      Finset.univ \ Finset.univ.image f := by
    ext y; simp
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

private lemma eq_of_comp_equivFinOfCardEq {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {n : ℕ} {f₁ f₂ : S → V} (hf : f₁ = f₂)
    (h₁ : Fintype.card {y : V // y ∉ Finset.univ.image f₁} = Fintype.card V - #S)
    (h₂ : Fintype.card {y : V // y ∉ Finset.univ.image f₂} = Fintype.card V - #S)
    {ψ₁ ψ₂ : V → Fin n}
    (hg : (fun i : Fin (Fintype.card V - #S) ↦ ψ₁ ((Fintype.equivFinOfCardEq h₁).symm i).1) =
      (fun i : Fin (Fintype.card V - #S) ↦ ψ₂ ((Fintype.equivFinOfCardEq h₂).symm i).1))
    {y : V} (hy : y ∉ Finset.univ.image f₁) : ψ₁ y = ψ₂ y := by
  subst hf
  have hval := congr_fun hg (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)
  change ψ₁ ((Fintype.equivFinOfCardEq h₁).symm (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)).1 =
    ψ₂ ((Fintype.equivFinOfCardEq h₁).symm (Fintype.equivFinOfCardEq h₁ ⟨y, hy⟩)).1 at hval
  rw [Equiv.symm_apply_apply] at hval
  exact hval

private lemma card_overlap_fiber_le {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    (S : Finset V) :
    #((Finset.univ : Finset ((V ↪ Fin n) × (V ↪ Fin n))).filter
        fun q ↦ (Finset.univ.filter fun x : V ↦ q.1 x ∈ Set.range q.2) = S) ≤
      (Fintype.card V) ^ #S * n ^ (Fintype.card V + (Fintype.card V - #S)) := by
  classical
  let F := (Finset.univ : Finset ((V ↪ Fin n) × (V ↪ Fin n))).filter
    fun q ↦ (Finset.univ.filter fun x : V ↦ q.1 x ∈ Set.range q.2) = S
  have hmatch : ∀ q : {q // q ∈ F}, ∀ x : S, q.1.1 x.1 ∈ Set.range q.1.2 := fun q x ↦ by
    have hq : (Finset.univ.filter fun u : V ↦ q.1.1 u ∈ Set.range q.1.2) = S :=
      (Finset.mem_filter.mp q.2).2
    have hx : x.1 ∈ Finset.univ.filter fun u : V ↦ q.1.1 u ∈ Set.range q.1.2 := by
      rw [hq]; exact x.2
    exact (Finset.mem_filter.mp hx).2
  let fOf : {q // q ∈ F} → (S → V) := fun q x ↦ Classical.choose (hmatch q x)
  have hfOf_spec : ∀ (q : {q // q ∈ F}) (x : S), q.1.2 (fOf q x) = q.1.1 x.1 :=
    fun q x ↦ Classical.choose_spec (hmatch q x)
  have hfOf_inj : ∀ q : {q // q ∈ F}, Function.Injective (fOf q) := fun q x₁ x₂ h ↦ by
    apply Subtype.ext
    apply q.1.1.injective
    rw [← hfOf_spec q x₁, ← hfOf_spec q x₂, h]
  let Φ : {q // q ∈ F} → (V → Fin n) × (S → V) × (Fin (Fintype.card V - #S) → Fin n) :=
    fun q ↦
      (q.1.1, fOf q, fun i ↦
        q.1.2 ((Fintype.equivFinOfCardEq (card_compl_image_eq (hfOf_inj q))).symm i).1)
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ hΦ
    have h1 : (q₁.1.1 : V → Fin n) = (q₂.1.1 : V → Fin n) := congrArg Prod.fst hΦ
    have h2 : fOf q₁ = fOf q₂ := congrArg (fun t ↦ t.2.1) hΦ
    have h3 : (fun i ↦ q₁.1.2
        ((Fintype.equivFinOfCardEq (card_compl_image_eq (hfOf_inj q₁))).symm i).1) =
        (fun i ↦ q₂.1.2
        ((Fintype.equivFinOfCardEq (card_compl_image_eq (hfOf_inj q₂))).symm i).1) :=
      congrArg (fun t ↦ t.2.2) hΦ
    apply Subtype.ext
    apply Prod.ext (DFunLike.ext' h1)
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ Finset.univ.image (fOf q₁)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hfOf_spec q₁ x, h2, hfOf_spec q₂ x]
      exact congr_fun h1 x.1
    · exact eq_of_comp_equivFinOfCardEq h2 _ _ h3 hy
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  calc #F ≤ n ^ Fintype.card V * (Fintype.card V ^ #S * n ^ (Fintype.card V - #S)) := hcard
    _ = Fintype.card V ^ #S * n ^ (Fintype.card V + (Fintype.card V - #S)) := by
        rw [pow_add]; ring

private lemma maximalDensity_pos_of_edgeSet_nonempty {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) : 0 < G.maximalDensity := by
  cases nonempty_fintype V
  obtain ⟨s, hs⟩ := hG
  induction s using Sym2.ind with | _ u v =>
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
  have he_pos : 0 < (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard := by
    rw [Set.ncard_pos (Set.toFinite _)]
    exact ⟨s(⟨u, by simp⟩, ⟨v, by simp⟩), (mem_edgeSet _).mpr ((mem_edgeSet _).mp hs)⟩
  have hcard_pos : (0 : ℝ) < (#(Finset.univ : Finset V) : ℝ) := by
    exact_mod_cast hne.card_pos
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast he_pos) hcard_pos)
    (G.ncard_edgeSet_induce_div_le_maximalDensity hne)

private lemma ncard_edgeSet_induce_le_mul_card {V : Type*} [Finite V] {G : SimpleGraph V}
    {α : ℝ} (hα : G.maximalDensity ≤ α) (S : Finset V) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ α * (#S : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ a _ => exact False.elim (by simpa using a.2)
    rw [hempty, Set.ncard_empty]
    simp
  · have hpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS.card_pos
    exact (div_le_iff₀ hpos).mp ((G.ncard_edgeSet_induce_div_le_maximalDensity hS).trans hα)

private lemma pow_le_pow_mul_rpow_pow {n k eS : ℕ} (hn : 1 ≤ n) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hke : (eS : ℝ) ≤ α * (k : ℝ)) :
    c ^ eS ≤ (n : ℝ) ^ k * (c * (n : ℝ) ^ (-(1 / α))) ^ eS := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_nn : 0 ≤ (k : ℝ) + -(1 / α) * (eS : ℝ) := by
    have h1 : (eS : ℝ) / α ≤ (k : ℝ) := (div_le_iff₀ hα).mpr (by linarith)
    have h2 : -(1 / α) * (eS : ℝ) = -((eS : ℝ) / α) := by ring
    linarith
  have hrpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) + -(1 / α) * (eS : ℝ)) :=
    Real.one_le_rpow hn_one hexp_nn
  have hrw : (n : ℝ) ^ k * (c * (n : ℝ) ^ (-(1 / α))) ^ eS =
      c ^ eS * (n : ℝ) ^ ((k : ℝ) + -(1 / α) * (eS : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_natCast ((n : ℝ) ^ _) eS,
      ← Real.rpow_mul hn_pos.le, ← mul_assoc, mul_comm ((n : ℝ) ^ (k : ℝ)) (c ^ eS),
      mul_assoc, ← Real.rpow_add hn_pos]
  rw [hrw]
  nlinarith [pow_pos hc eS]

private noncomputable def copyIndicatorSum {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (K : SimpleGraph (Fin n)) : ℝ :=
  ∑ φ : V ↪ Fin n,
    ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} : Set (SimpleGraph (Fin n))).indicator
      (1 : SimpleGraph (Fin n) → ℝ) K

private lemma setOf_copyIndicatorSum_pos_eq_isContained {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) :
    {K : SimpleGraph (Fin n) | 0 < copyIndicatorSum G n K} =
      {K : SimpleGraph (Fin n) | G ⊑ K} := by
  ext K
  simp only [Set.mem_ofPred_eq, copyIndicatorSum]
  constructor
  · intro hpos
    have hex : ∃ φ ∈ (Finset.univ : Finset (V ↪ Fin n)),
        (0 : ℝ) < ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) K := by
      by_contra hall
      push Not at hall
      have hle : ∑ φ : V ↪ Fin n,
          ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} : Set (SimpleGraph (Fin n))).indicator
            (1 : SimpleGraph (Fin n) → ℝ) K ≤ 0 :=
        Finset.sum_nonpos fun φ hφ ↦ hall φ hφ
      linarith
    obtain ⟨φ, _, hφ⟩ := hex
    have hmem : G.map φ ≤ K := by
      by_contra hnot
      simp [hnot] at hφ
    refine ⟨⟨⟨φ, fun {u v} huv ↦ hmem ?_⟩, φ.injective⟩⟩
    exact (map_adj φ G (φ u) (φ v)).mpr ⟨u, v, huv, rfl, rfl⟩
  · rintro ⟨f⟩
    have hle : G.map f.toEmbedding ≤ K := by
      intro a b hab
      obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj f.toEmbedding G a b).mp hab
      exact f.toHom.map_rel huv
    have h1 : (1 : ℝ) ≤ ∑ φ : V ↪ Fin n,
        ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} : Set (SimpleGraph (Fin n))).indicator
          (1 : SimpleGraph (Fin n) → ℝ) K := by
      have hterm : ({K' : SimpleGraph (Fin n) | G.map f.toEmbedding ≤ K'} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) K = 1 := by
        simp [hle]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun φ : V ↪ Fin n ↦
          ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} : Set (SimpleGraph (Fin n))).indicator
            (1 : SimpleGraph (Fin n) → ℝ) K)
        (fun φ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) K)
        (Finset.mem_univ f.toEmbedding)
    linarith

private lemma integral_copyIndicatorSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) (p : unitInterval) :
    ∫ K, copyIndicatorSum G n K ∂binomialRandomMeasure (Fin n) p =
      (n.descFactorial (Fintype.card V) : ℝ) * (p : ℝ) ^ G.edgeSet.ncard := by
  unfold copyIndicatorSum
  rw [ProbabilityTheory.integral_sum_indicator_one (binomialRandomMeasure (Fin n) p)
    Finset.univ _ (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ φ : V ↪ Fin n,
      (binomialRandomMeasure (Fin n) p).real {K' : SimpleGraph (Fin n) | G.map φ ≤ K'} =
        (p : ℝ) ^ G.edgeSet.ncard := fun φ ↦ by
    rw [binomialRandomMeasure_real_le p (Set.toFinite _), ncard_edgeSet_map]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul]

private lemma integral_sq_copyIndicatorSum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {n : ℕ} (hn1 : 1 ≤ n) (h2v : 2 * Fintype.card V ≤ n)
    {α c : ℝ} (hα_pos : 0 < α) (hα : G.maximalDensity ≤ α) (hc : 0 < c)
    (p : unitInterval) (hp : (p : ℝ) = c * (n : ℝ) ^ (-(1 / α))) :
    ∫ K, copyIndicatorSum G n K ^ 2 ∂binomialRandomMeasure (Fin n) p ≤
      (∑ S : Finset V, (Fintype.card V : ℝ) ^ #S * ((2 : ℝ) ^ Fintype.card V) ^ 2 *
        (c ^ (G.induce (S : Set V)).edgeSet.ncard)⁻¹) *
      (∫ K, copyIndicatorSum G n K ∂binomialRandomMeasure (Fin n) p) ^ 2 := by
  classical
  set v := Fintype.card V
  set e := G.edgeSet.ncard
  set μ := binomialRandomMeasure (Fin n) p
  have hp_pos : 0 < (p : ℝ) := by
    rw [hp]
    exact mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
  have hsq : ∫ K, copyIndicatorSum G n K ^ 2 ∂μ =
      ∑ q : (V ↪ Fin n) × (V ↪ Fin n), (p : ℝ) ^ (G.map q.1 ⊔ G.map q.2).edgeSet.ncard := by
    unfold copyIndicatorSum
    rw [ProbabilityTheory.integral_sq_sum_indicator_one μ Finset.univ _
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    have hpair : ∀ φ ψ : V ↪ Fin n,
        μ.real ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} ∩
          {K' : SimpleGraph (Fin n) | G.map ψ ≤ K'}) =
          (p : ℝ) ^ (G.map φ ⊔ G.map ψ).edgeSet.ncard := fun φ ψ ↦ by
      have hinter : ({K' : SimpleGraph (Fin n) | G.map φ ≤ K'} ∩
          {K' : SimpleGraph (Fin n) | G.map ψ ≤ K'}) =
          {K' : SimpleGraph (Fin n) | G.map φ ⊔ G.map ψ ≤ K'} := by
        ext K'; simp [sup_le_iff]
      rw [hinter, binomialRandomMeasure_real_le p (Set.toFinite _)]
    simp_rw [hpair]
    rw [← Finset.sum_product', Finset.univ_product_univ]
  let overlap : (V ↪ Fin n) × (V ↪ Fin n) → Finset V :=
    fun q ↦ Finset.univ.filter fun x : V ↦ q.1 x ∈ Set.range q.2
  rw [hsq, ← Finset.sum_fiberwise_of_maps_to (g := overlap)
    (t := (Finset.univ : Finset (Finset V))) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  set eS := (G.induce (S : Set V)).edgeSet.ncard
  have heS_le : eS ≤ 2 * e := (ncard_edgeSet_induce_le G S).trans (by omega)
  have hpow_eq : (p : ℝ) ^ (2 * e - eS) = ((p : ℝ) ^ e) ^ 2 / (p : ℝ) ^ eS := by
    rw [eq_div_iff (pow_pos hp_pos _).ne', ← pow_add, Nat.sub_add_cancel heS_le, two_mul, pow_add,
      sq]
  have hfib_le : ∑ q ∈ Finset.univ.filter (fun q ↦ overlap q = S),
      (p : ℝ) ^ (G.map q.1 ⊔ G.map q.2).edgeSet.ncard ≤
      (#(Finset.univ.filter (fun q ↦ overlap q = S)) : ℝ) * (((p : ℝ) ^ e) ^ 2 / (p : ℝ) ^ eS) := by
    rw [← hpow_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hqS : overlap q = S := (Finset.mem_filter.mp hq).2
    have hge : 2 * e - eS ≤ (G.map q.1 ⊔ G.map q.2).edgeSet.ncard :=
      ncard_edgeSet_map_sup_ge G q.1 q.2 fun x ↦ by rw [← hqS]; simp [overlap]
    exact pow_le_pow_of_le_one p.2.1 p.2.2 hge
  have hcard_le : (#(Finset.univ.filter (fun q ↦ overlap q = S)) : ℝ) ≤
      (v : ℝ) ^ #S * (n : ℝ) ^ (v + (v - #S)) := by
    exact_mod_cast card_overlap_fiber_le n S
  have hS_le_v : #S ≤ v := S.card_le_univ
  have hn_pow : (n : ℝ) ^ (v + (v - #S)) * (n : ℝ) ^ #S = ((n : ℝ) ^ v) ^ 2 := by
    rw [← pow_add, show v + (v - #S) + #S = 2 * v by omega, two_mul, pow_add, sq]
  have hrew : (v : ℝ) ^ #S * (n : ℝ) ^ (v + (v - #S)) * (((p : ℝ) ^ e) ^ 2 / (p : ℝ) ^ eS) =
      (v : ℝ) ^ #S * (((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2 / ((n : ℝ) ^ #S * (p : ℝ) ^ eS)) := by
    have hpS_ne : (p : ℝ) ^ eS ≠ 0 := (pow_pos hp_pos _).ne'
    have hnS_ne : (n : ℝ) ^ #S ≠ 0 := (pow_pos (by exact_mod_cast hn1 : (0 : ℝ) < n) _).ne'
    rw [mul_assoc]; congr 1
    field_simp [hpS_ne, hnS_ne]
    exact hn_pow
  have hnum_le : ((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2 ≤
      ((2 : ℝ) ^ v) ^ 2 * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2 := by
    rw [integral_copyIndicatorSum]
    have hnv : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (n.descFactorial v : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_descFactorial n v h2v
    calc ((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2
        = ((n : ℝ) ^ v) ^ 2 * ((p : ℝ) ^ e) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ v * (n.descFactorial v : ℝ)) ^ 2 * ((p : ℝ) ^ e) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg n) _) hnv 2) (sq_nonneg _)
      _ = ((2 : ℝ) ^ v) ^ 2 * ((n.descFactorial v : ℝ) * (p : ℝ) ^ e) ^ 2 := by ring
  have hden_ge : c ^ eS ≤ (n : ℝ) ^ #S * (p : ℝ) ^ eS := by
    rw [hp]
    exact pow_le_pow_mul_rpow_pow hn1 hα_pos hc (ncard_edgeSet_induce_le_mul_card hα S)
  have hdiv_le : ((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2 / ((n : ℝ) ^ #S * (p : ℝ) ^ eS) ≤
      ((2 : ℝ) ^ v) ^ 2 * (c ^ eS)⁻¹ * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2 := by
    calc ((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2 / ((n : ℝ) ^ #S * (p : ℝ) ^ eS)
        ≤ (((2 : ℝ) ^ v) ^ 2 * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2) / (c ^ eS) :=
          div_le_div₀ (by positivity) hnum_le (pow_pos hc _) hden_ge
      _ = ((2 : ℝ) ^ v) ^ 2 * (c ^ eS)⁻¹ * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2 := by
          rw [div_eq_mul_inv]; ring
  calc ∑ q ∈ Finset.univ.filter (fun q ↦ overlap q = S),
          (p : ℝ) ^ (G.map q.1 ⊔ G.map q.2).edgeSet.ncard
      ≤ (#(Finset.univ.filter (fun q ↦ overlap q = S)) : ℝ) *
          (((p : ℝ) ^ e) ^ 2 / (p : ℝ) ^ eS) := hfib_le
    _ ≤ (v : ℝ) ^ #S * (n : ℝ) ^ (v + (v - #S)) * (((p : ℝ) ^ e) ^ 2 / (p : ℝ) ^ eS) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (v : ℝ) ^ #S * (((n : ℝ) ^ v * (p : ℝ) ^ e) ^ 2 / ((n : ℝ) ^ #S * (p : ℝ) ^ eS)) := hrew
    _ ≤ (v : ℝ) ^ #S * (((2 : ℝ) ^ v) ^ 2 * (c ^ eS)⁻¹ * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = (v : ℝ) ^ #S * ((2 : ℝ) ^ v) ^ 2 * (c ^ eS)⁻¹ * (∫ K, copyIndicatorSum G n K ∂μ) ^ 2 := by
        ring

/-- **Bollobás subgraph-appearance lower bound**: for any finite simple graph `G` with at least one
edge, any real exponent `α ≥ G.maximalDensity`, and any constant `c > 0`, the probability that
`G(Fin n, min 1 (c * n ^ (-1 / α)))` contains a copy of `G` is bounded away from `0` for all
sufficiently large `n`. -/
theorem exists_pos_le_binomialRandomMeasure_isContained
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.edgeSet.Nonempty)
    {α c : ℝ} (hα : G.maximalDensity ≤ α) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        δ ≤ (binomialRandomMeasure (Fin n)
          ⟨min 1 (c * (n : ℝ) ^ (-(1 / α))), by
            refine ⟨le_min zero_le_one (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
              min_le_left _ _⟩⟩
          {K | G ⊑ K}).toReal := by
  cases nonempty_fintype V
  classical
  have hα_pos : 0 < α := lt_of_lt_of_le (maximalDensity_pos_of_edgeSet_nonempty hG) hα
  set v := Fintype.card V
  set C₀ : ℝ := ∑ S : Finset V, (v : ℝ) ^ #S * ((2 : ℝ) ^ v) ^ 2 *
    (c ^ (G.induce (S : Set V)).edgeSet.ncard)⁻¹
  have hC₀_pos : 0 < C₀ := by
    have h0 : (0 : ℝ) < (v : ℝ) ^ #(∅ : Finset V) * ((2 : ℝ) ^ v) ^ 2 *
        (c ^ (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard)⁻¹ := by
      simp only [Finset.card_empty, pow_zero, one_mul]
      positivity
    refine lt_of_lt_of_le h0 ?_
    exact Finset.single_le_sum
      (f := fun S : Finset V ↦ (v : ℝ) ^ #S * ((2 : ℝ) ^ v) ^ 2 *
        (c ^ (G.induce (S : Set V)).edgeSet.ncard)⁻¹)
      (fun S _ ↦ by positivity) (Finset.mem_univ ∅)
  refine ⟨C₀⁻¹, inv_pos.mpr hC₀_pos, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-(1 / α))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / α))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hα_pos)).comp tendsto_natCast_atTop_atTop
    simpa using h0.const_mul c
  have hle1 : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ (-(1 / α)) ≤ 1 :=
    (hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hge : ∀ᶠ n : ℕ in Filter.atTop, max 1 (2 * v) ≤ n := Filter.eventually_ge_atTop _
  filter_upwards [hle1, hge] with n hn_le1 hn_ge
  have hn1 : 1 ≤ n := (le_max_left 1 (2 * v)).trans hn_ge
  have h2v : 2 * v ≤ n := (le_max_right 1 (2 * v)).trans hn_ge
  let pn : unitInterval := ⟨min 1 (c * (n : ℝ) ^ (-(1 / α))),
    ⟨le_min zero_le_one (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
      min_le_left _ _⟩⟩
  have hpn : (pn : ℝ) = c * (n : ℝ) ^ (-(1 / α)) := min_eq_right hn_le1
  have hpn_pos : 0 < (pn : ℝ) := by
    rw [hpn]
    exact mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
  set μ := binomialRandomMeasure (Fin n) pn
  let X : SimpleGraph (Fin n) → ℝ := copyIndicatorSum G n
  have hX_Lp : MemLp X 2 μ :=
    memLp_finsetSum Finset.univ fun _ _ ↦
      (memLp_const (μ := μ) (p := 2) (1 : ℝ)).indicator
        (Set.toFinite _).measurableSet.nullMeasurableSet
  have hX_nn : 0 ≤ᵐ[μ] X := Filter.Eventually.of_forall fun K ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) K
  have hEX_pos : 0 < ∫ K, X K ∂μ := by
    rw [integral_copyIndicatorSum]
    have hdesc_pos : 0 < n.descFactorial v := by
      have hnv : 0 < n ^ v := pow_pos (by omega) v
      have hle := pow_le_two_pow_mul_descFactorial n v h2v
      by_contra h0
      have heq0 : n.descFactorial v = 0 := by omega
      simp [heq0] at hle
      omega
    exact mul_pos (by exact_mod_cast hdesc_pos) (pow_pos hpn_pos _)
  have hEX2_pos : 0 < ∫ K, X K ^ 2 ∂μ :=
    ProbabilityTheory.integral_sq_pos_of_integral_pos hX_Lp hEX_pos
  have hEX2_le : ∫ K, X K ^ 2 ∂μ ≤ C₀ * (∫ K, X K ∂μ) ^ 2 :=
    integral_sq_copyIndicatorSum_le G hn1 h2v hα_pos hα hc pn hpn
  have hpz := ProbabilityTheory.paley_zygmund_pos hX_Lp hX_nn hEX_pos
  rw [setOf_copyIndicatorSum_pos_eq_isContained, measureReal_def] at hpz
  have hinv_le : C₀⁻¹ ≤ (∫ K, X K ∂μ) ^ 2 / (∫ K, X K ^ 2 ∂μ) := by
    rw [le_div_iff₀ hEX2_pos, inv_mul_le_iff₀ hC₀_pos]
    linarith
  exact hinv_le.trans hpz

/-- Any finite graph `G` that is edge-Ramsey for a tuple `H` admitting an asymmetric Ramsey
threshold at `mixedTwoDensity (H 0) (H 1)` must satisfy
`mixedTwoDensity (H 0) (H 1) < G.maximalDensity`. -/
theorem mixedTwoDensity_lt_maximalDensity_of_hasAsymmetricRamseyThreshold
    {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*} [∀ i, Fintype (W i)]
    {H : ∀ i, SimpleGraph (W i)} (hne : ∀ i, (H i).edgeSet.Nonempty)
    (hth : HasAsymmetricRamseyThreshold hr H)
    {V : Type*} [Finite V] {G : SimpleGraph V} (hR : G.IsEdgeRamsey H) :
    mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩) < G.maximalDensity := by
  by_contra hle
  push Not at hle
  have hG : G.edgeSet.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let C : G.EdgeLabeling (Fin r) := fun e ↦ False.elim (by simpa [hempty] using e.2)
    obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
    obtain ⟨s, hs⟩ := hne i
    induction s using Sym2.ind with | _ u v =>
    have hadj : G.Adj (f u) (f v) :=
      EdgeLabeling.labelGraph_le C (f.toHom.map_adj ((mem_edgeSet _).mp hs))
    have hmem : s(f u, f v) ∈ G.edgeSet := (mem_edgeSet _).mpr hadj
    rw [hempty] at hmem
    exact hmem
  obtain ⟨c, _, hc0, _, _, h0⟩ := (hasAsymmetricRamseyThreshold_iff hr H).mp hth
  set α := mixedTwoDensity (H ⟨0, by omega⟩) (H ⟨1, hr⟩)
  let p : ℕ → unitInterval := fun n ↦
    ⟨min 1 (c * (n : ℝ) ^ (-(1 / α))),
      ⟨le_min zero_le_one (mul_nonneg hc0.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
        min_le_left _ _⟩⟩
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := exists_pos_le_binomialRandomMeasure_isContained G hG hle hc0
  have hδ_ramsey : ∀ᶠ n : ℕ in Filter.atTop,
      δ ≤ (binomialRandomMeasure (Fin n) (p n) {K | K.IsEdgeRamsey H}).toReal := by
    filter_upwards [hδ_ev] with n hn
    have hsub : {K : SimpleGraph (Fin n) | G ⊑ K} ⊆ {K : SimpleGraph (Fin n) | K.IsEdgeRamsey H} :=
      fun _ hGK ↦ hGK.isEdgeRamsey hR
    exact hn.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  have ht0 := h0 p (Filter.Eventually.of_forall fun n ↦ min_le_right _ _)
  obtain ⟨n, hge, hlt⟩ := (hδ_ramsey.and (ht0.eventually (Iio_mem_nhds hδ_pos))).exists
  linarith

/-- Any finite graph `G` that is edge-Ramsey for a symmetric `r`-tuple `(H, …, H)` (`2 ≤ r`) of a
non-acyclic finite graph `H` admitting a Ramsey threshold at `H.maximalTwoDensity` must satisfy
`H.maximalTwoDensity < G.maximalDensity`. -/
theorem maximalTwoDensity_lt_maximalDensity_of_hasSymmetricRamseyThreshold
    {W V : Type*} [Fintype W] [Finite V] {H : SimpleGraph W} (hacyc : ¬ H.IsAcyclic)
    {r : ℕ} (hr : 2 ≤ r) (hth : HasAsymmetricRamseyThreshold hr (fun _ : Fin r ↦ H))
    {G : SimpleGraph V} (hR : G.IsEdgeRamsey (fun _ : Fin r ↦ H)) :
    H.maximalTwoDensity < G.maximalDensity := by
  have hm2 : 1 < H.maximalTwoDensity := one_lt_maximalTwoDensity_iff_not_isAcyclic.mpr hacyc
  have hpos : 0 < H.maximalTwoDensity := by linarith
  have hne : H.edgeSet.Nonempty :=
    (Set.ncard_pos (Set.toFinite H.edgeSet)).mp (maximalTwoDensity_pos_iff.mp hpos)
  have hlt := mixedTwoDensity_lt_maximalDensity_of_hasAsymmetricRamseyThreshold hr
    (fun _ ↦ hne) hth hR
  simpa [mixedTwoDensity_self hpos] using hlt

end BollobasAndDensityNecessity

end SimpleGraph
