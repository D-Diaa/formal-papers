module

public import PaperLib.SetTheory.Descriptive.AnalyticComplete
public import PaperLib.SetTheory.Descriptive.BorelChromatic
public import PaperLib.SetTheory.Descriptive.BorelUniformization
public import PaperLib.SetTheory.Descriptive.Hypersmooth
public import PaperLib.SetTheory.Descriptive.IllFoundedTree

import PaperLib.SetTheory.Descriptive.ArseninKunugui.Corollaries
import PaperLib.SetTheory.Descriptive.ArseninKunugui.ProperSelection
import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.GlimmEffros
import PaperLib.SetTheory.Descriptive.SacksTree
import PaperLib.SetTheory.Descriptive.TreeTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import TauCeti.SetTheory.Descriptive.Antichain
import TauCeti.SetTheory.Descriptive.BorelColoring
import TauCeti.SetTheory.Descriptive.BorelReducibility
import TauCeti.SetTheory.Descriptive.ClosedEquivalence
import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.GSGraph
import TauCeti.SetTheory.Descriptive.GZeroDichotomy
import TauCeti.SetTheory.Descriptive.Silver
import TauCeti.SetTheory.Descriptive.Tree
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Interoperability Bridges for Borel Selection, Trees, $G_0$, Silver, and Arsenin–Kunugui

This module establishes cross-hierarchy interoperability bridges connecting descriptive graph
colorings, perfect descriptive trees, analytic completeness, closed and $\sigma$-compact
equivalence relations, and Borel uniformization:

1. **Borel chromatic dichotomy and $G_S / G_0$ obstruction bridges**:
   connecting `TauCeti.gSGraph`, `TauCeti.DenseWords`, `TauCeti.SparseWords`, `TauCeti.orientedGS`,
   and `TauCeti.gZero` with `SimpleGraph.borelChromaticNumber`, continuous graph homomorphisms,
   and equivalence-relation incompressibility (`gsGraph_denseWords_chromatic_gt_aleph0`,
   `gsGraph_finiteLengths_twoColorable`, `gsGraph_borelChromatic_dichotomyBridge`,
   `gZero_uncountableQuotient_hom`, `gZero_dichotomy_not_countable_quotient_bridge`).
2. **Descriptive trees, Sacks perfect subtrees, Kunen–Martin rank boundedness, and
   $\boldsymbol{\Sigma}^1_1$-hardness bridges**:
   connecting `Descriptive.Tree.ChildRel`, `Descriptive.Tree.IsWellFounded`,
   `Descriptive.Tree.rank`, `Descriptive.Tree.IsSacksTree`, and `Descriptive.Tree.body` with
   continuous Cantor embeddings (`descriptiveTree_perfectSubtree_givesCantorEmbed`,
   `descriptiveTree_sacks_cantorAntichain_bot`), body emptiness
   (`descriptiveTree_isWellFounded_iff_emptyBody`), Kunen–Martin rank boundedness below $\omega_1$
   (`descriptiveTree_analyticBoundedness_rank_lt_omega_one`), and $\boldsymbol{\Sigma}^1_1$-hardness
   reductions (`analyticHard_illFoundedTree_reductionBridge`).
3. **Arsenin–Kunugui Borel selection and smoothness for equivalence relations with closed
   $\sigma$-compact or compact classes**:
   `sigmaCompactClasses_measurableSet_saturation`,
   `sigmaCompactClasses_smooth_via_arseninKunugui`,
   `sigmaCompactClasses_borelSelector_via_arseninKunugui`, and
   `compactClasses_smooth_via_arseninKunugui` (tagged `@[megatheorem_corollary]` via
   `Descriptive.exists_global_borel_selector_of_isSigmaCompact_sections`), establishing Borel
   measurability of open saturations, smoothness, Borel selectors, and Borel transversals.
4. **Unconditional closed equivalence, Silver, and Glimm–Effros bridges**:
   standard-Lean-axiom bridges unifying `Setoid.isSmooth_of_isClosed`,
   `Setoid.silver_dichotomy`, `Setoid.silver_dichotomy_standardBorel`, and
   `Setoid.IsCountableBorel.glimm_effros_dichotomy` (`closedEquivalence_isSmooth_and_not_eZero`,
   `silverDichotomy_polish_bridge`, `silverDichotomy_standardBorel_bridge`,
   `glimmEffros_countableBorel_bridge`).
5. **Non-degenerate witnesses and sharpness results under standard Lean axioms**:
   concrete witnesses `properClosedSelection_smooth_witness`,
   `baireClosedNonBorelProjection_witness`, `eZero_sigmaCompactClasses_notSmooth_sharpness`, and
   `gZero_and_sacksTree_witnesses`.

## Main declarations

- `SetTheory.BorelSelectionInterop.gsGraph_denseWords_chromatic_gt_aleph0`,
  `SetTheory.BorelSelectionInterop.gsGraph_finiteLengths_twoColorable`,
  `SetTheory.BorelSelectionInterop.gsGraph_borelChromatic_dichotomyBridge`,
  `SetTheory.BorelSelectionInterop.gZero_uncountableQuotient_hom`,
  `SetTheory.BorelSelectionInterop.gZero_dichotomy_not_countable_quotient_bridge`
- `SetTheory.BorelSelectionInterop.descriptiveTree_perfectSubtree_givesCantorEmbed`,
  `SetTheory.BorelSelectionInterop.descriptiveTree_sacks_cantorAntichain_bot`,
  `SetTheory.BorelSelectionInterop.descriptiveTree_isWellFounded_iff_emptyBody`,
  `SetTheory.BorelSelectionInterop.descriptiveTree_analyticBoundedness_rank_lt_omega_one`,
  `SetTheory.BorelSelectionInterop.analyticHard_illFoundedTree_reductionBridge`
- `SetTheory.BorelSelectionInterop.sigmaCompactClasses_measurableSet_saturation`,
  `SetTheory.BorelSelectionInterop.sigmaCompactClasses_smooth_via_arseninKunugui`,
  `SetTheory.BorelSelectionInterop.sigmaCompactClasses_borelSelector_via_arseninKunugui`,
  `SetTheory.BorelSelectionInterop.compactClasses_smooth_via_arseninKunugui`
- `SetTheory.BorelSelectionInterop.closedEquivalence_isSmooth_and_not_eZero`,
  `SetTheory.BorelSelectionInterop.silverDichotomy_polish_bridge`,
  `SetTheory.BorelSelectionInterop.silverDichotomy_standardBorel_bridge`,
  `SetTheory.BorelSelectionInterop.glimmEffros_countableBorel_bridge`
- `SetTheory.BorelSelectionInterop.properClosedSelection_smooth_witness`,
  `SetTheory.BorelSelectionInterop.baireClosedNonBorelProjection_witness`,
  `SetTheory.BorelSelectionInterop.eZero_sigmaCompactClasses_notSmooth_sharpness`,
  `SetTheory.BorelSelectionInterop.gZero_and_sacksTree_witnesses`.
-/

public section

namespace SetTheory.BorelSelectionInterop

open Cardinal Descriptive Filter Function MeasureTheory Ordinal Set TopologicalSpace Topology
open scoped Descriptive.Tree

/-! ### 1. Borel Chromatic Dichotomy and $G_S / G_0$ Obstruction Bridges -/

section GraphChromaticBridges

/-- When `S : Set (List Bool)` is dense under prefixes (`TauCeti.DenseWords S`), the graph
`TauCeti.gSGraph S` has uncountable Borel chromatic number
(`ℵ₀ < (TauCeti.gSGraph S).borelChromaticNumber`), and no measurable `ℕ`-coloring of
`TauCeti.gSGraph S` or countable Borel coloring of `TauCeti.orientedGS S` exists. -/
theorem gsGraph_denseWords_chromatic_gt_aleph0 {S : Set (List Bool)} (hS : TauCeti.DenseWords S) :
    ℵ₀ < (TauCeti.gSGraph S).borelChromaticNumber ∧
      (¬ ∃ c : (TauCeti.gSGraph S).Coloring ℕ, Measurable c) ∧
      ¬ SetRel.HasCountableBorelColoring (TauCeti.orientedGS S) := by
  have hnot_col : ¬ ∃ c : (TauCeti.gSGraph S).Coloring ℕ, Measurable c :=
    TauCeti.not_exists_measurable_coloring_gSGraph hS
  have hgt : ℵ₀ < (TauCeti.gSGraph S).borelChromaticNumber := by
    rw [lt_iff_not_ge, SimpleGraph.borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring]
    exact hnot_col
  exact ⟨hgt, hnot_col, TauCeti.not_hasCountableBorelColoring_orientedGS hS⟩

/-- When the set of lengths `List.length '' S` is finite, `TauCeti.gSGraph S` admits a continuous
`Bool`-coloring, so its Borel chromatic number is at most `2` and `TauCeti.orientedGS S` has a
countable Borel coloring. -/
theorem gsGraph_finiteLengths_twoColorable {S : Set (List Bool)}
    (hS : (List.length '' S).Finite) :
    (TauCeti.gSGraph S).borelChromaticNumber ≤ 2 ∧
      (∃ c : (TauCeti.gSGraph S).Coloring Bool, Continuous c) ∧
      SetRel.HasCountableBorelColoring (TauCeti.orientedGS S) := by
  obtain ⟨c, hc⟩ := TauCeti.exists_continuous_coloring_gSGraph hS
  have hle : (TauCeti.gSGraph S).borelChromaticNumber ≤ 2 := by
    rw [SimpleGraph.borelChromaticNumber_le_two_iff]
    refine ⟨fun x ↦ if c x then 1 else 0,
      Measurable.ite (hc.measurable (measurableSet_singleton true))
        measurable_const measurable_const, fun x y hadj ↦ ?_⟩
    have hne : c x ≠ c y := c.valid hadj
    cases hcx : c x <;> cases hcy : c y <;> simp_all
  exact ⟨hle, ⟨c, hc⟩, TauCeti.hasCountableBorelColoring_orientedGS hS⟩

/-- **Borel Chromatic Dichotomy and Sparse-$G_S$ Homomorphism Bridge**:
for any simple graph `G` on a Polish Borel space `X` whose edge relation is analytic:
1. Either `G.borelChromaticNumber ≤ ℵ₀` or `TauCeti.gZero.HasContinuousHom G`, and not both;
2. When `ℵ₀ < G.borelChromaticNumber`, every sparse word set `S` (`TauCeti.SparseWords S`) admits a
   continuous map `φ : (ℕ → Bool) → X` mapping every oriented edge of `TauCeti.orientedGS S` to an
   edge of `G`;
3. Conversely, if `G` receives a Borel homomorphism from `TauCeti.gSGraph S` for some dense `S`,
   then `ℵ₀ < G.borelChromaticNumber` and `TauCeti.gZero.HasContinuousHom G`. -/
theorem gsGraph_borelChromatic_dichotomyBridge
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (G : SimpleGraph X) (hG : AnalyticSet {p : X × X | G.Adj p.1 p.2}) :
    Xor (G.borelChromaticNumber ≤ ℵ₀) (TauCeti.gZero.HasContinuousHom G) ∧
      (∀ {S : Set (List Bool)}, TauCeti.SparseWords S →
        ℵ₀ < G.borelChromaticNumber →
          ∃ φ : (ℕ → Bool) → X, Continuous φ ∧
            ∀ ⦃y z⦄, (y, z) ∈ TauCeti.orientedGS S → G.Adj (φ y) (φ z)) ∧
      (∀ {S : Set (List Bool)}, TauCeti.DenseWords S →
        (TauCeti.gSGraph S).HasBorelHom G →
          ℵ₀ < G.borelChromaticNumber ∧ TauCeti.gZero.HasContinuousHom G) := by
  have hxor := G.borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero hG
  refine ⟨hxor, fun hS hgt ↦ ?_, fun hS hhom ↦ ?_⟩
  · have hnot : ¬ SetRel.HasCountableBorelColoring {p : X × X | G.Adj p.1 p.2} := by
      rw [G.hasCountableBorelColoring_adj_iff,
        ← G.borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring]
      exact not_le_of_gt hgt
    exact TauCeti.exists_continuous_orientedGS_hom hG hS hnot
  · have hgt : ℵ₀ < G.borelChromaticNumber :=
      lt_of_lt_of_le (gsGraph_denseWords_chromatic_gt_aleph0 hS).1
        (SimpleGraph.borelChromaticNumber_le_of_hasBorelHom hhom)
    refine ⟨hgt, ?_⟩
    rcases hxor with ⟨hle, _⟩ | ⟨hhom0, _⟩
    · exact False.elim (hgt.not_ge hle)
    · exact hhom0

/-- **Uncountable Quotient $G_0$ Homomorphism Bridge**: if `E : Setoid X` is a Borel equivalence
relation on a Polish Borel space `X` with uncountably many classes (`¬ Countable (Quotient E)`),
then the in-equivalence graph `G_E` (`G_E.Adj x y ↔ ¬ E x y`) receives a continuous homomorphism
from `TauCeti.gZero`, has `ℵ₀ < G_E.borelChromaticNumber`, and for every `TauCeti.SparseWords S`
admits a continuous map `φ : (ℕ → Bool) → X` sending `TauCeti.gSGraph S`-adjacent points to
`E`-inequivalent points. -/
theorem gZero_uncountableQuotient_hom
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) (hunc : ¬ Countable (Quotient E)) :
    let G : SimpleGraph X :=
      { Adj := fun x y ↦ ¬ E x y
        symm := ⟨fun _ _ h hxy ↦ h (E.symm hxy)⟩
        loopless := ⟨fun x h ↦ h (E.refl x)⟩ }
    TauCeti.gZero.HasContinuousHom G ∧
      ℵ₀ < G.borelChromaticNumber ∧
      ∀ {S : Set (List Bool)}, TauCeti.SparseWords S →
        ∃ φ : (ℕ → Bool) → X, Continuous φ ∧
          ∀ ⦃y z⦄, (TauCeti.gSGraph S).Adj y z → ¬ E (φ y) (φ z) := by
  intro G
  have hG_meas : MeasurableSet {p : X × X | G.Adj p.1 p.2} := hE.measurableSet_setOf.compl
  have hnot_col : ¬ SetRel.HasCountableBorelColoring {p : X × X | G.Adj p.1 p.2} :=
    fun h ↦ hunc (E.countable_quotient_of_hasCountableBorelColoring_not h)
  have hgt : ℵ₀ < G.borelChromaticNumber := by
    rw [lt_iff_not_ge, G.borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring,
      ← G.hasCountableBorelColoring_adj_iff]
    exact hnot_col
  rcases G.borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero hG_meas.analyticSet with
    ⟨hle, _⟩ | ⟨hhom, _⟩
  · exact False.elim (hgt.not_ge hle)
  · exact ⟨hhom, hgt, fun hS ↦
      E.exists_continuous_forall_gSGraph_adj_not hE.measurableSet_setOf hunc hS⟩

/-- **Equivalence-Relation Countable Quotient vs. $G_0$ / $G_S$ Dichotomy Bridge**:
for any Borel equivalence relation `E` on a Polish Borel space `X`, the following are equivalent:
1. `Countable (Quotient E)`;
2. The in-equivalence relation `{p : X × X | ¬ E p.1 p.2}` has a countable Borel coloring;
3. `¬ TauCeti.gZero.HasContinuousHom G_E`, where `G_E.Adj x y ↔ ¬ E x y`;
4. `¬ (⊥ : Setoid (ℕ → Bool)).BorelReducible E`.
Moreover, when `Countable (Quotient E)`, `E` is smooth (`E.IsSmooth`). -/
theorem gZero_dichotomy_not_countable_quotient_bridge
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) :
    let G : SimpleGraph X :=
      { Adj := fun x y ↦ ¬ E x y
        symm := ⟨fun _ _ h hxy ↦ h (E.symm hxy)⟩
        loopless := ⟨fun x h ↦ h (E.refl x)⟩ }
    (Countable (Quotient E) ↔ SetRel.HasCountableBorelColoring {p : X × X | ¬ E p.1 p.2}) ∧
      (Countable (Quotient E) ↔ ¬ TauCeti.gZero.HasContinuousHom G) ∧
      (Countable (Quotient E) ↔ ¬ (⊥ : Setoid (ℕ → Bool)).BorelReducible E) ∧
      (Countable (Quotient E) → E.IsSmooth) := by
  intro G
  have h1 : Countable (Quotient E) ↔ SetRel.HasCountableBorelColoring {p : X × X | ¬ E p.1 p.2} :=
    ⟨fun _ ↦ E.hasCountableBorelColoring_not_of_countable hE.measurableSet_equivClass,
      E.countable_quotient_of_hasCountableBorelColoring_not⟩
  have hG_meas : MeasurableSet {p : X × X | G.Adj p.1 p.2} := hE.measurableSet_setOf.compl
  have hxor := G.borelChromaticNumber_le_aleph0_xor_hasContinuousHom_gZero hG_meas.analyticSet
  have h2 : Countable (Quotient E) ↔ ¬ TauCeti.gZero.HasContinuousHom G := by
    rw [h1, G.hasCountableBorelColoring_adj_iff,
      ← G.borelChromaticNumber_le_aleph0_iff_exists_measurable_coloring]
    rcases hxor with ⟨hle, hnhom⟩ | ⟨hhom, hnle⟩
    · exact ⟨fun _ ↦ hnhom, fun _ ↦ hle⟩
    · exact ⟨fun hle ↦ False.elim (hnle hle), fun hnhom ↦ False.elim (hnhom hhom)⟩
  have h3 : Countable (Quotient E) ↔ ¬ (⊥ : Setoid (ℕ → Bool)).BorelReducible E := by
    rw [E.borelReducible_bot_iff_not_countable_quotient hE.measurableSet_setOf, not_not]
  exact ⟨h1, h2, h3, fun _ ↦ E.isSmooth_of_countable_quotient_isBorel hE⟩

end GraphChromaticBridges

/-! ### 2. Descriptive Trees, Sacks Subtrees, Kunen–Martin Ranks, and $\Sigma^1_1$-Hardness -/

section DescriptiveTreeBridges

/-- **Sacks Perfect Subtree to Cantor Embedding Bridge**:
for any discrete countable alphabet `A` endowed with its Borel measurable space, if
`T : Descriptive.tree A` is a Sacks tree (`Descriptive.Tree.IsSacksTree T`), then:
1. `Descriptive.Tree.body T` is nonempty, closed, and perfect in `ℕ → A`;
2. There exists a continuous injective map `f : (ℕ → Bool) → ℕ → A` with `range f ⊆ body T`;
3. For any equivalence relation `E : Setoid (ℕ → A)` whose graph on `body T` is the diagonal
   (every two distinct elements of `body T` are `E`-inequivalent), `E` admits both a Cantor
   antichain and a perfect antichain on `body T`, and `(⊥ : Setoid (ℕ → Bool))` Borel-embeds and
   Borel-reduces into `E`. -/
theorem descriptiveTree_perfectSubtree_givesCantorEmbed
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Countable A]
    [MeasurableSpace A] [BorelSpace A]
    (T : Descriptive.tree A) (hT : Descriptive.Tree.IsSacksTree T) :
    (Descriptive.Tree.body T).Nonempty ∧
      IsClosed (Descriptive.Tree.body T) ∧
      Perfect (Descriptive.Tree.body T) ∧
      (∃ f : (ℕ → Bool) → ℕ → A,
        Set.range f ⊆ Descriptive.Tree.body T ∧ Continuous f ∧ Function.Injective f) ∧
      ∀ E : Setoid (ℕ → A),
        (∀ x ∈ Descriptive.Tree.body T, ∀ y ∈ Descriptive.Tree.body T, E x y → x = y) →
          E.HasCantorAntichainOn (Descriptive.Tree.body T) ∧
            E.HasPerfectAntichainOn (Descriptive.Tree.body T) ∧
            (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E ∧
            (⊥ : Setoid (ℕ → Bool)).BorelReducible E := by
  have hne : (Descriptive.Tree.body T).Nonempty := hT.nonempty_body
  have hcl : IsClosed (Descriptive.Tree.body T) := Descriptive.Tree.isClosed_body T
  have hperf : Perfect (Descriptive.Tree.body T) := hT.perfect_body
  let _ : MetricSpace (ℕ → A) := PiNat.metricSpace
  let _ : CompleteSpace (ℕ → A) := PiNat.completeSpace
  obtain ⟨f, hfrange, hfcont, hfinj⟩ := hperf.exists_nat_bool_injection hne
  refine ⟨hne, hcl, hperf, ⟨f, hfrange, hfcont, hfinj⟩, fun E hanti ↦ ?_⟩
  have hcantor : E.HasCantorAntichainOn (Descriptive.Tree.body T) := by
    rw [Setoid.hasCantorAntichainOn_iff]
    refine ⟨f, hfcont, fun a ↦ hfrange ⟨a, rfl⟩, fun a b hab hEab ↦
      hab (hfinj (hanti (f a) (hfrange ⟨a, rfl⟩) (f b) (hfrange ⟨b, rfl⟩) hEab))⟩
  have hperfect : E.HasPerfectAntichainOn (Descriptive.Tree.body T) :=
    hcantor.hasPerfectAntichainOn
  have hembed : (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E := by
    rw [Setoid.borelEmbeddable_iff]
    refine ⟨f, hfcont.measurable, hfinj, fun a b ↦ ⟨?_, fun hEab ↦ ?_⟩⟩
    · rintro rfl
      exact E.refl _
    · exact hfinj (hanti (f a) (hfrange ⟨a, rfl⟩) (f b) (hfrange ⟨b, rfl⟩) hEab)
  exact ⟨hcantor, hperfect, hembed, hembed.borelReducible⟩

/-- **Sacks Tree Equivalence-Relation Reduction Bridge**:
if `X` is a Polish Borel space, `E : Setoid X` is an equivalence relation, and `g : (ℕ → A) → X`
is a continuous map sending the body of a Sacks tree `T : Descriptive.tree A` (over a discrete
space `A`) onto an `E`-antichain in `U ⊆ X` (`g '' body T ⊆ U` and `E (g x) (g y) → x = y`
for `x, y ∈ body T`), then `E` has both a Cantor antichain and a perfect antichain on `U`, and
`(⊥ : Setoid (ℕ → Bool))` Borel-embeds and Borel-reduces into `E`. -/
theorem descriptiveTree_sacks_cantorAntichain_bot
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : Descriptive.tree A) (hT : Descriptive.Tree.IsSacksTree T)
    (E : Setoid X) {U : Set X} {g : (ℕ → A) → X}
    (hg_cont : Continuous g) (hg_sub : g '' Descriptive.Tree.body T ⊆ U)
    (hg_anti : ∀ x ∈ Descriptive.Tree.body T, ∀ y ∈ Descriptive.Tree.body T,
      E (g x) (g y) → x = y) :
    E.HasCantorAntichainOn U ∧
      E.HasPerfectAntichainOn U ∧
      (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E ∧
      (⊥ : Setoid (ℕ → Bool)).BorelReducible E := by
  let _ : MetricSpace (ℕ → A) := PiNat.metricSpace
  let _ : CompleteSpace (ℕ → A) := PiNat.completeSpace
  obtain ⟨f, hfrange, hfcont, hfinj⟩ := hT.perfect_body.exists_nat_bool_injection hT.nonempty_body
  have hcantor : E.HasCantorAntichainOn U := by
    rw [Setoid.hasCantorAntichainOn_iff]
    refine ⟨g ∘ f, hg_cont.comp hfcont, fun a ↦ hg_sub ⟨f a, hfrange ⟨a, rfl⟩, rfl⟩,
      fun a b hab hEab ↦ hab (hfinj (hg_anti (f a) (hfrange ⟨a, rfl⟩)
        (f b) (hfrange ⟨b, rfl⟩) hEab))⟩
  have hperf : E.HasPerfectAntichainOn U := hcantor.hasPerfectAntichainOn
  have hembed : (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E := by
    rw [Setoid.borelEmbeddable_iff]
    refine ⟨g ∘ f, (hg_cont.comp hfcont).measurable, fun a b hab ↦ ?_, fun a b ↦ ⟨?_, ?_⟩⟩
    · have hab' : g (f a) = g (f b) := hab
      exact hfinj (hg_anti (f a) (hfrange ⟨a, rfl⟩) (f b) (hfrange ⟨b, rfl⟩)
        (hab' ▸ E.refl _))
    · rintro rfl
      exact E.refl _
    · intro hEab
      exact hfinj (hg_anti (f a) (hfrange ⟨a, rfl⟩) (f b) (hfrange ⟨b, rfl⟩) hEab)
  exact ⟨hcantor, hperf, hembed, hembed.borelReducible⟩

/-- **Descriptive Tree Well-Foundedness, Child Relation, and Body Emptiness Equivalence**:
for any tree `T : Descriptive.tree A`, well-foundedness of `Descriptive.Tree.ChildRel T`,
`Descriptive.Tree.IsWellFounded T`, emptiness of `Descriptive.Tree.body T`, and non-membership in
`Descriptive.Tree.illFoundedSet A` are all equivalent. -/
theorem descriptiveTree_isWellFounded_iff_emptyBody {A : Type*} (T : Descriptive.tree A) :
    WellFounded (Descriptive.Tree.ChildRel T) ↔
      Descriptive.Tree.IsWellFounded T ∧
        Descriptive.Tree.body T = ∅ ∧
        T ∉ Descriptive.Tree.illFoundedSet A := by
  rw [← Descriptive.Tree.isWellFounded_iff,
    Descriptive.Tree.mem_illFoundedSet_iff]
  constructor
  · intro h
    exact ⟨h, Descriptive.Tree.isWellFounded_iff_body_eq_empty.mp h, fun hn ↦ hn h⟩
  · rintro ⟨h, _, _⟩
    exact h

/-- **Kunen–Martin Boundedness Bridge for Analytic Families of Well-Founded Trees**:
let `X` be a topological space, let `A : Type u` be countable, let `s : Set X` be analytic
(`AnalyticSet s`), and let `F : X → Descriptive.tree A` satisfy
`∀ u : List A, IsClosed {x : X | u ∈ F x}`.
1. If every `F x` for `x ∈ s` is well-founded (`WellFounded (Descriptive.Tree.ChildRel (F x))`),
   then there exists `β : Ordinal.{u}` with `β < ω_ 1` such that
   `∀ x ∈ s, Descriptive.Tree.rank (F x) < β`.
2. Contrapositively, if for every `β < ω_ 1` there exists `x ∈ s` with
   `β ≤ Descriptive.Tree.rank (F x)`, then `s` meets the ill-founded locus:
   `∃ x ∈ s, ¬ Descriptive.Tree.IsWellFounded (F x) ∧ (Descriptive.Tree.body (F x)).Nonempty`. -/
theorem descriptiveTree_analyticBoundedness_rank_lt_omega_one
    {X : Type*} [TopologicalSpace X]
    {A : Type*} [Countable A] {s : Set X} (hs : AnalyticSet s)
    (F : X → Descriptive.tree A) (hcl : ∀ u : List A, IsClosed {x : X | u ∈ F x}) :
    ((∀ x ∈ s, WellFounded (Descriptive.Tree.ChildRel (F x))) →
      ∃ β : Ordinal, β < ω_ 1 ∧
        ∀ x ∈ s, Descriptive.Tree.rank (F x) < β) ∧
    ((∀ β : Ordinal, β < ω_ 1 →
        ∃ x ∈ s, β ≤ Descriptive.Tree.rank (F x)) →
      ∃ x ∈ s, ¬ Descriptive.Tree.IsWellFounded (F x) ∧
        (Descriptive.Tree.body (F x)).Nonempty) := by
  have h1 : (∀ x ∈ s, WellFounded (Descriptive.Tree.ChildRel (F x))) →
      ∃ β : Ordinal, β < ω_ 1 ∧
        ∀ x ∈ s, Descriptive.Tree.rank (F x) < β := by
    intro hwf
    exact hs.exists_treeRank_lt_omega_one_of_isClosed F
      (fun x hx ↦ Descriptive.Tree.isWellFounded_iff.mpr (hwf x hx)) hcl
  refine ⟨h1, fun hunb ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hwf : ∀ x ∈ s, WellFounded (Descriptive.Tree.ChildRel (F x)) := by
    intro x hx
    rw [← Descriptive.Tree.isWellFounded_iff]
    by_contra hnot
    exact (Descriptive.Tree.not_isWellFounded_iff_nonempty_body.mp hnot).ne_empty (hno x hx hnot)
  obtain ⟨β, hβ, hlt⟩ := h1 hwf
  obtain ⟨x, hx, hle⟩ := hunb β hβ
  exact (hlt x hx).not_ge hle

/-- **$\boldsymbol{\Sigma}^1_1$-Completeness and Ill-Founded Tree Borel Reduction Bridge**:
connecting `Descriptive.Tree.illFoundedSet ℕ`, `Descriptive.illFoundedTreeSet`,
`Descriptive.IsAnalyticHard`, and `Descriptive.IsSigma11Complete`:
1. Both `Descriptive.Tree.illFoundedSet ℕ` and `Descriptive.illFoundedTreeSet` are
   $\boldsymbol{\Sigma}^1_1$-complete (`Descriptive.IsAnalyticComplete`) and
   $\boldsymbol{\Sigma}^1_1$-hard (`Descriptive.IsAnalyticHard`), and neither is Borel measurable;
2. Every analytic subset `B` of any Polish space `Y` Borel-reduces to
   `Descriptive.Tree.illFoundedSet ℕ`;
3. For any subset `A` of a topological space `X`, `Descriptive.IsAnalyticHard A` holds iff
   `Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A`, and when `A` is analytic and
   `Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A` holds, `A` is
   $\boldsymbol{\Sigma}^1_1$-complete (`Descriptive.IsAnalyticComplete A`) and non-Borel. -/
theorem analyticHard_illFoundedTree_reductionBridge :
    (Descriptive.IsAnalyticComplete (Descriptive.Tree.illFoundedSet ℕ) ∧
      Descriptive.IsSigma11Complete Descriptive.illFoundedTreeSet ∧
      ¬ @MeasurableSet (Descriptive.tree ℕ) (borel (Descriptive.tree ℕ))
        (Descriptive.Tree.illFoundedSet ℕ) ∧
      ¬ MeasurableSet Descriptive.illFoundedTreeSet) ∧
    (∀ {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] {B : Set Y},
      AnalyticSet B → Set.BorelReducible B (Descriptive.Tree.illFoundedSet ℕ)) ∧
    (∀ {X : Type*} [TopologicalSpace X] (A : Set X),
      (Descriptive.IsAnalyticHard A ↔
        Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A) ∧
      (AnalyticSet A → Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A →
        Descriptive.IsAnalyticComplete A ∧ ¬ @MeasurableSet X (borel X) A)) := by
  have hcomp_nat := Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat
  have hcomp_bool := Descriptive.isSigma11Complete_illFoundedTreeSet
  refine ⟨⟨hcomp_nat, hcomp_bool, Descriptive.not_measurableSet_illFoundedSet_nat,
    Descriptive.not_measurableSet_illFoundedTreeSet⟩, fun hB ↦
      hcomp_nat.isAnalyticHard.borelReducible_of_polishSpace hB, fun A ↦ ?_⟩
  have hiff : Descriptive.IsAnalyticHard A ↔
      Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A :=
    ⟨fun hA ↦ hA (Descriptive.tree ℕ) (Descriptive.Tree.illFoundedSet ℕ)
      hcomp_nat.analyticSet, fun hred ↦ hcomp_nat.isAnalyticHard.of_borelReducible hred⟩
  refine ⟨hiff, fun hA hred ↦ ?_⟩
  have hhard : Descriptive.IsAnalyticHard A := hiff.mpr hred
  exact ⟨⟨hA, hhard⟩, hhard.not_borel⟩

end DescriptiveTreeBridges

/-! ### 3. Arsenin–Kunugui Borel Selection and Smoothness for Closed $\sigma$-Compact Equivalence -/

section ArseninKunuguiEquivalenceBridges

private lemma isSigmaCompact_inter_isClosed {X : Type*} [TopologicalSpace X]
    {S F : Set X} (hS : IsSigmaCompact S) (hF : IsClosed F) :
    IsSigmaCompact (S ∩ F) := by
  rcases hS with ⟨K, hKc, rfl⟩
  rw [Set.iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (hKc n).inter_right hF

/-- **Borel Saturation of Open Sets via Arsenin–Kunugui**:
if `X` is a Polish Borel space and `E : Setoid X` is a Borel equivalence relation
(`E.IsBorel`) whose equivalence classes `{y | E x y}` are $\sigma$-compact
(`∀ x, IsSigmaCompact {y | E x y}`), then for every closed set `F : Set X`, the saturation
`E.saturation F` is Borel measurable, and for every open set `U : Set X`, `E.saturation U` is
Borel measurable. -/
@[megatheorem_corollary]
theorem sigmaCompactClasses_measurableSet_saturation
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) (hsigma : ∀ x : X, IsSigmaCompact {y : X | E x y}) :
    (∀ F : Set X, IsClosed F → MeasurableSet (E.saturation F)) ∧
      (∀ U : Set X, IsOpen U → MeasurableSet (E.saturation U)) := by
  have hclosed : ∀ F : Set X, IsClosed F → MeasurableSet (E.saturation F) := by
    intro F hF
    let R : Set (X × X) := {p : X × X | E p.1 p.2 ∧ p.2 ∈ F}
    have hR_meas : MeasurableSet R :=
      hE.measurableSet_setOf.inter (measurable_snd hF.measurableSet)
    have hR_sec : ∀ x : X, IsSigmaCompact {y : X | (x, y) ∈ R} := by
      intro x
      have heq : {y : X | (x, y) ∈ R} = {y : X | E x y} ∩ F := by
        ext y
        simp [R]
      rw [heq]
      exact isSigmaCompact_inter_isClosed (hsigma x) hF
    have himg : Prod.fst '' R = E.saturation F := by
      ext x
      simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq,
        Setoid.mem_saturation_iff, R]
      exact ⟨fun ⟨y, hxy, hyF⟩ ↦ ⟨y, hyF, E.symm hxy⟩, fun ⟨y, hyF, hyx⟩ ↦ ⟨y, E.symm hyx, hyF⟩⟩
    rw [← himg]
    exact Descriptive.measurableSet_fst_image_of_isSigmaCompact_sections hR_meas hR_sec
  refine ⟨hclosed, fun U hU ↦ ?_⟩
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨F, hFcl, _, hFU, _⟩ := hU.exists_iUnion_isClosed
  have hsat : E.saturation U = ⋃ n : ℕ, E.saturation (F n) := by
    ext x
    simp only [Setoid.mem_saturation_iff, Set.mem_iUnion, ← hFU]
    exact ⟨fun ⟨y, ⟨n, hyn⟩, hyx⟩ ↦ ⟨n, y, hyn, hyx⟩, fun ⟨n, y, hyn, hyx⟩ ↦ ⟨y, ⟨n, hyn⟩, hyx⟩⟩
  rw [hsat]
  exact MeasurableSet.iUnion fun n ↦ hclosed (F n) (hFcl n)

/-- **Smoothness of Borel Equivalence Relations with Closed $\sigma$-Compact Classes via
Arsenin–Kunugui**:
if `X` is a Polish Borel space and `E : Setoid X` is a Borel equivalence relation (`E.IsBorel`)
whose equivalence classes are closed (`∀ x, IsClosed {y | E x y}`) and $\sigma$-compact
(`∀ x, IsSigmaCompact {y | E x y}`), then:
1. Every saturation `E.saturation U` of an open set `U` is Borel measurable;
2. `Quotient E` is countably separated (`MeasurableSpace.CountablySeparated (Quotient E)`);
3. `E` is smooth (`E.IsSmooth`);
4. `TauCeti.eZero` is not Borel reducible to `E` (`¬ TauCeti.eZero.BorelReducible E`). -/
@[megatheorem_corollary]
theorem sigmaCompactClasses_smooth_via_arseninKunugui
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel)
    (hclosed : ∀ x : X, IsClosed {y : X | E x y})
    (hsigma : ∀ x : X, IsSigmaCompact {y : X | E x y}) :
    (∀ U : Set X, IsOpen U → MeasurableSet (E.saturation U)) ∧
      MeasurableSpace.CountablySeparated (Quotient E) ∧
      E.IsSmooth ∧
      ¬ TauCeti.eZero.BorelReducible E := by
  have hsat_open := (sigmaCompactClasses_measurableSet_saturation E hE hsigma).2
  let ℬ := TopologicalSpace.countableBasis X
  have hℬ_cnt : ℬ.Countable := TopologicalSpace.countable_countableBasis X
  have hℬ_basis : IsTopologicalBasis ℬ := TopologicalSpace.isBasis_countableBasis X
  let 𝒞 : Set (Set (Quotient E)) := (fun U : Set X ↦ Quotient.mk E '' U) '' ℬ
  have h𝒞_cnt : 𝒞.Countable := hℬ_cnt.image _
  have h𝒞_meas : ∀ S ∈ 𝒞, MeasurableSet S := by
    rintro S ⟨U, hUℬ, rfl⟩
    rw [measurableSet_quotient, ← Setoid.saturation_eq_preimage_image_quotientMk]
    exact hsat_open U (TopologicalSpace.isOpen_of_mem_countableBasis hUℬ)
  have hsep : MeasurableSpace.CountablySeparated (Quotient E) := by
    refine ⟨⟨𝒞, h𝒞_cnt, h𝒞_meas, ?_⟩⟩
    intro a _ b _ hab
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    by_contra hne
    have hx_not : x ∈ {z : X | E y z}ᶜ := fun hyx ↦ hne (Quotient.sound (E.symm hyx))
    obtain ⟨U, hUℬ, hxU, hUsub⟩ :=
      hℬ_basis.exists_subset_of_mem_open hx_not (hclosed y).isOpen_compl
    have hmem : Quotient.mk E '' U ∈ 𝒞 := ⟨U, hUℬ, rfl⟩
    have ha_mem : Quotient.mk' x ∈ Quotient.mk E '' U := ⟨x, hxU, rfl⟩
    have hb_mem : Quotient.mk' y ∈ Quotient.mk E '' U := (hab _ hmem).mp ha_mem
    obtain ⟨z, hzU, hyz⟩ := hb_mem
    exact hUsub hzU (Quotient.exact hyz.symm)
  have hsmooth : E.IsSmooth := Setoid.isSmooth_iff_countablySeparated.mpr hsep
  refine ⟨hsat_open, hsep, hsmooth, fun hred ↦ ?_⟩
  exact TauCeti.not_isSmooth_of_borelReducible_eZero hred hsmooth

/-- **Global Borel Selector and Borel Transversal via Arsenin–Kunugui**:
if `X` is a Polish Borel space and `E : Setoid X` is a Borel equivalence relation (`E.IsBorel`)
whose equivalence classes are closed (`∀ x, IsClosed {y | E x y}`) and $\sigma$-compact
(`∀ x, IsSigmaCompact {y | E x y}`), then:
1. `E` admits a Borel measurable `E`-invariant selector `σ : X → X` satisfying
   `Measurable σ`, `∀ x, E x (σ x)`, and `∀ x y, E x y → σ x = σ y`;
2. `E` admits a Borel measurable transversal `T : Set X` satisfying
   `MeasurableSet T` and `E.IsTransversal T`. -/
@[megatheorem_corollary]
theorem sigmaCompactClasses_borelSelector_via_arseninKunugui
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel)
    (hclosed : ∀ x : X, IsClosed {y : X | E x y})
    (hsigma : ∀ x : X, IsSigmaCompact {y : X | E x y}) :
    (∃ σ : X → X, Measurable σ ∧ (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y) ∧
      (∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T) := by
  by_cases hempty : IsEmpty X
  · refine ⟨⟨id, measurable_id, fun x ↦ hempty.elim x, fun x ↦ hempty.elim x⟩,
      ⟨∅, MeasurableSet.empty, fun x ↦ hempty.elim x⟩⟩
  have : Nonempty X := not_isEmpty_iff.mp hempty
  have hsmooth : E.IsSmooth :=
    (sigmaCompactClasses_smooth_via_arseninKunugui E hE hclosed hsigma).2.2.1
  obtain ⟨f, hf_meas, hf_rel⟩ := Setoid.isSmooth_iff.mp hsmooth
  let R : Set ((ℕ → Bool) × X) := {p : (ℕ → Bool) × X | f p.2 = p.1}
  have hR_meas : MeasurableSet R :=
    measurableSet_eq_fun (hf_meas.comp measurable_snd) measurable_fst
  have hR_sec : ∀ u : ℕ → Bool, IsSigmaCompact {x : X | (u, x) ∈ R} := by
    intro u
    by_cases hu : ∃ x₀ : X, f x₀ = u
    · obtain ⟨x₀, rfl⟩ := hu
      have heq : {x : X | (f x₀, x) ∈ R} = {x : X | E x₀ x} := by
        ext x
        simp only [Set.mem_ofPred_eq, R]
        exact ⟨fun hfx ↦ (hf_rel x₀ x).mpr hfx.symm, fun hxx ↦ ((hf_rel x₀ x).mp hxx).symm⟩
      rw [heq]
      exact hsigma x₀
    · push Not at hu
      have heq : {x : X | (u, x) ∈ R} = ∅ := by
        ext x
        simp [R, hu x]
      rw [heq]
      exact isSigmaCompact_empty
  obtain ⟨ρ, hρ_meas, hρ_mem⟩ :=
    Descriptive.exists_global_borel_selector_of_isSigmaCompact_sections hR_meas hR_sec
  let σ : X → X := ρ ∘ f
  have hσ_meas : Measurable σ := hρ_meas.comp hf_meas
  have hσ_rel : ∀ x : X, E x (σ x) := by
    intro x
    have hx_img : f x ∈ Prod.fst '' R := ⟨(f x, x), rfl, rfl⟩
    have hfx : f (ρ (f x)) = f x := hρ_mem (f x) hx_img
    exact (hf_rel x (ρ (f x))).mpr hfx.symm
  have hσ_inv : ∀ x y : X, E x y → σ x = σ y := by
    intro x y hxy
    simp only [σ, Function.comp_apply, (hf_rel x y).mp hxy]
  let T : Set X := {x : X | σ x = x}
  have hT_meas : MeasurableSet T := measurableSet_eq_fun hσ_meas measurable_id
  have hT_trans : E.IsTransversal T := by
    rw [Setoid.isTransversal_iff]
    intro x
    refine ⟨σ x, ⟨?_, hσ_rel x⟩, fun y ⟨hyT, hxy⟩ ↦ ?_⟩
    · exact (hσ_inv x (σ x) (hσ_rel x)).symm
    · rw [← hyT]
      exact (hσ_inv x y hxy).symm
  exact ⟨⟨σ, hσ_meas, hσ_rel, hσ_inv⟩, ⟨T, hT_meas, hT_trans⟩⟩

/-- **Compact-Class Smoothness, Borel Selector, and Transversal via Arsenin–Kunugui**:
if `X` is a Polish Borel space and `E : Setoid X` is a Borel equivalence relation (`E.IsBorel`)
all of whose equivalence classes are compact (`∀ x, IsCompact {y | E x y}`), then every class is
closed and $\sigma$-compact, so:
1. Every saturation `E.saturation U` of an open set `U` is Borel measurable;
2. `E.IsSmooth` holds and `¬ TauCeti.eZero.BorelReducible E`;
3. `E` admits a Borel measurable `E`-invariant selector `σ : X → X`;
4. `E` admits a Borel measurable transversal `T : Set X`. -/
@[megatheorem_corollary]
theorem compactClasses_smooth_via_arseninKunugui
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) (hcomp : ∀ x : X, IsCompact {y : X | E x y}) :
    (∀ U : Set X, IsOpen U → MeasurableSet (E.saturation U)) ∧
      E.IsSmooth ∧
      ¬ TauCeti.eZero.BorelReducible E ∧
      (∃ σ : X → X, Measurable σ ∧ (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y) ∧
      (∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T) := by
  have hclosed : ∀ x : X, IsClosed {y : X | E x y} := fun x ↦ (hcomp x).isClosed
  have hsigma : ∀ x : X, IsSigmaCompact {y : X | E x y} := fun x ↦ (hcomp x).isSigmaCompact
  obtain ⟨hsat, _, hsmooth, hnot⟩ :=
    sigmaCompactClasses_smooth_via_arseninKunugui E hE hclosed hsigma
  obtain ⟨hsel, htrans⟩ :=
    sigmaCompactClasses_borelSelector_via_arseninKunugui E hE hclosed hsigma
  exact ⟨hsat, hsmooth, hnot, hsel, htrans⟩

end ArseninKunuguiEquivalenceBridges

/-! ### 4. Unconditional Closed Equivalence, Silver, and Glimm–Effros Bridges -/

section SilverAndGlimmEffrosBridges

/-- **Closed Equivalence Relation Smoothness and $E_0$-Incompressibility (Standard Lean Axioms)**:
for any closed equivalence relation `E : Setoid X` on a Polish Borel space `X`, under standard
Lean axioms alone:
1. `Quotient E` is countably separated and `E.IsSmooth`;
2. `E.IsBorel` holds and `E` is hypersmooth (`E.IsHypersmooth`);
3. `TauCeti.eZero` neither Borel-reduces nor Borel-embeds into `E`
   (`¬ TauCeti.eZero.BorelReducible E` and `¬ TauCeti.eZero.BorelEmbeddable E`). -/
theorem closedEquivalence_isSmooth_and_not_eZero
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : IsClosed {p : X × X | E p.1 p.2}) :
    MeasurableSpace.CountablySeparated (Quotient E) ∧
      E.IsSmooth ∧
      E.IsBorel ∧
      E.IsHypersmooth ∧
      ¬ TauCeti.eZero.BorelReducible E ∧
      ¬ TauCeti.eZero.BorelEmbeddable E := by
  have hsep : MeasurableSpace.CountablySeparated (Quotient E) :=
    E.countablySeparated_quotient_of_isClosed hE
  have hsmooth : E.IsSmooth := E.isSmooth_of_isClosed hE
  have hnot_red : ¬ TauCeti.eZero.BorelReducible E :=
    fun h ↦ TauCeti.not_isSmooth_of_borelReducible_eZero h hsmooth
  exact ⟨hsep, hsmooth, hsmooth.isBorel, hsmooth.isHypersmooth, hnot_red,
    fun h ↦ hnot_red h.borelReducible⟩

/-- **Silver Dichotomy Interoperability Bridge on Polish Borel Spaces**:
for any Borel equivalence relation `E : Setoid X` on a Polish Borel space `X`:
1. Either `Countable (Quotient E)` or `(⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E`
   (and `(⊥ : Setoid (ℕ → Bool)).BorelReducible E`, `E.HasCantorAntichainOn Set.univ`,
   `E.HasPerfectAntichainOn Set.univ`);
2. `¬ Countable (Quotient E)`, `E.HasCantorAntichainOn Set.univ`,
   `E.HasPerfectAntichainOn Set.univ`, `(⊥ : Setoid (ℕ → Bool)).BorelReducible E`,
   `(⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E`, and `#(Quotient E) = 𝔠` are all mutually
   equivalent;
3. If `E.IsSmooth`, then either `Countable (Quotient E)` or
   `E.BorelBireducible (⊥ : Setoid (ℕ → Bool))`. -/
theorem silverDichotomy_polish_bridge
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) :
    (Countable (Quotient E) ∨ (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E) ∧
      (¬ Countable (Quotient E) ↔ E.HasCantorAntichainOn Set.univ) ∧
      (E.HasCantorAntichainOn Set.univ ↔ E.HasPerfectAntichainOn Set.univ) ∧
      (E.HasCantorAntichainOn Set.univ ↔ (⊥ : Setoid (ℕ → Bool)).BorelReducible E) ∧
      ((⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔
        (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E) ∧
      (¬ Countable (Quotient E) ↔ #(Quotient E) = 𝔠) ∧
      (E.IsSmooth → Countable (Quotient E) ∨ E.BorelBireducible (⊥ : Setoid (ℕ → Bool))) := by
  have h1 : ¬ Countable (Quotient E) ↔ E.HasCantorAntichainOn Set.univ := by
    refine ⟨fun hunc ↦ (E.silver_dichotomy hE.measurableSet_setOf).resolve_left hunc,
      fun hca hc ↦ ?_⟩
    have hle : #(Quotient E) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc
    exact (lt_of_lt_of_le Cardinal.aleph0_lt_continuum hca.continuum_le_mk_quotient).not_ge hle
  have h2 : E.HasCantorAntichainOn Set.univ ↔ E.HasPerfectAntichainOn Set.univ :=
    Setoid.hasCantorAntichainOn_iff_hasPerfectAntichainOn
  have hred_iff : (⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔ ¬ Countable (Quotient E) :=
    E.borelReducible_bot_iff_not_countable_quotient hE.measurableSet_setOf
  have h3 : E.HasCantorAntichainOn Set.univ ↔ (⊥ : Setoid (ℕ → Bool)).BorelReducible E :=
    h1.symm.trans hred_iff.symm
  have h4 : (⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔
      (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E := by
    refine ⟨fun hred ↦ ?_, fun hemb ↦ hemb.borelReducible⟩
    have hunc : ¬ Countable (Quotient E) := hred_iff.mp hred
    obtain ⟨f, hfemb, hfE⟩ :=
      (E.silver_dichotomy_standardBorel hE.measurableSet_setOf).resolve_left hunc
    rw [Setoid.borelEmbeddable_iff]
    refine ⟨f, hfemb.measurable, hfemb.injective, fun a b ↦ ⟨fun h ↦ h ▸ E.refl _, fun h ↦ ?_⟩⟩
    by_contra hab
    exact hfE a b hab h
  have hdisj : Countable (Quotient E) ∨ (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E := by
    by_cases hc : Countable (Quotient E)
    · exact Or.inl hc
    · exact Or.inr (h4.mp (hred_iff.mpr hc))
  have hcard : ¬ Countable (Quotient E) ↔ #(Quotient E) = 𝔠 := by
    refine ⟨fun hunc ↦ (h1.mp hunc).mk_quotient_eq_continuum, fun heq hc ↦ ?_⟩
    have hle : #(Quotient E) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc
    rw [heq] at hle
    exact Cardinal.aleph0_lt_continuum.not_ge hle
  refine ⟨hdisj, h1, h2, h3, h4, hcard, fun hsm ↦ ?_⟩
  by_cases hc : Countable (Quotient E)
  · exact Or.inl hc
  · rw [Setoid.borelBireducible_iff]
    exact Or.inr ⟨Setoid.isSmooth_def.mp hsm, hred_iff.mpr hc⟩

/-- **Silver Dichotomy Bridge on Standard Borel Spaces**:
for any Borel equivalence relation `E : Setoid X` on a standard Borel space `X`:
1. Either `Countable (Quotient E)` or
   `∃ f : (ℕ → Bool) → X, MeasurableEmbedding f ∧ ∀ a b, a ≠ b → ¬ E (f a) (f b)`;
2. `(⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E ↔`
   `(⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔ ¬ Countable (Quotient E) ↔ #(Quotient E) = 𝔠`;
3. `E.IsSmooth → Countable (Quotient E) ∨ E.BorelBireducible (⊥ : Setoid (ℕ → Bool))`. -/
theorem silverDichotomy_standardBorel_bridge
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : E.IsBorel) :
    (Countable (Quotient E) ∨
      ∃ f : (ℕ → Bool) → X, MeasurableEmbedding f ∧ ∀ a b, a ≠ b → ¬ E (f a) (f b)) ∧
    ((⊥ : Setoid (ℕ → Bool)).BorelEmbeddable E ↔
      (⊥ : Setoid (ℕ → Bool)).BorelReducible E) ∧
    ((⊥ : Setoid (ℕ → Bool)).BorelReducible E ↔ ¬ Countable (Quotient E)) ∧
    (¬ Countable (Quotient E) ↔ #(Quotient E) = 𝔠) ∧
    (E.IsSmooth → Countable (Quotient E) ∨ E.BorelBireducible (⊥ : Setoid (ℕ → Bool))) := by
  let u := upgradeStandardBorel X
  let tX : TopologicalSpace X := u.toTopologicalSpace
  have pX : PolishSpace X := u.toPolishSpace
  have bX : BorelSpace X := ⟨eq_borel_upgradeStandardBorel X⟩
  obtain ⟨_, _, _, _, h4, hcard, hbire⟩ := silverDichotomy_polish_bridge E hE
  exact ⟨E.silver_dichotomy_standardBorel hE.measurableSet_setOf, h4.symm,
    E.borelReducible_bot_iff_not_countable_quotient hE.measurableSet_setOf, hcard, hbire⟩

/-- **Glimm–Effros Dichotomy Bridge for Countable Borel Equivalence Relations**:
for any countable Borel equivalence relation `E : Setoid X` on a standard Borel space `X`, under
standard Lean axioms:
1. Either `E.IsSmooth` or `TauCeti.eZero.BorelEmbeddable E` (with a `MeasurableEmbedding` witness);
2. `E.IsSmooth`, `¬ TauCeti.eZero.BorelReducible E`, `¬ TauCeti.eZero.BorelEmbeddable E`,
   `E.IsHyperfiniteBorel`, and `∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T` all satisfy
   the exact Glimm–Effros equivalences and implications;
3. If `¬ E.IsSmooth`, then `(⊥ : Setoid (ℕ → Bool)).BorelEmbeddable TauCeti.eZero`,
   `TauCeti.eZero.BorelEmbeddable E`, and `#(Quotient E) = 𝔠`. -/
theorem glimmEffros_countableBorel_bridge
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : E.IsCountableBorel) :
    (E.IsSmooth ∨ TauCeti.eZero.BorelEmbeddable E) ∧
      (E.IsSmooth ↔ ¬ TauCeti.eZero.BorelReducible E) ∧
      (E.IsSmooth ↔ ¬ TauCeti.eZero.BorelEmbeddable E) ∧
      (E.IsSmooth ↔ ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T) ∧
      (E.IsSmooth →
        E.IsHyperfiniteBorel ∧
        ∃ σ : X → X, Measurable σ ∧ (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y) ∧
      (¬ E.IsSmooth →
        (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable TauCeti.eZero ∧
          TauCeti.eZero.BorelEmbeddable E ∧
          #(Quotient E) = 𝔠) := by
  have hnot_emb : ¬ E.IsSmooth ↔ TauCeti.eZero.BorelEmbeddable E :=
    hE.not_isSmooth_iff_borelEmbeddable_eZero
  have hdisj : E.IsSmooth ∨ TauCeti.eZero.BorelEmbeddable E := by
    by_cases hsm : E.IsSmooth
    · exact Or.inl hsm
    · exact Or.inr (hnot_emb.mp hsm)
  have hemb_iff : E.IsSmooth ↔ ¬ TauCeti.eZero.BorelEmbeddable E :=
    (not_iff_comm.mp hnot_emb).symm
  refine ⟨hdisj, hE.isSmooth_iff_not_borelReducible_eZero, hemb_iff,
    hE.isSmooth_iff_exists_borel_isTransversal, fun hsm ↦ ?_, fun hns ↦ ?_⟩
  · exact ⟨hE.isHyperfiniteBorel_of_isSmooth hsm, hsm.exists_borel_selector hE⟩
  · have hemb : TauCeti.eZero.BorelEmbeddable E := hnot_emb.mp hns
    let u := upgradeStandardBorel X
    let tX : TopologicalSpace X := u.toTopologicalSpace
    have pX : PolishSpace X := u.toPolishSpace
    have bX : BorelSpace X := ⟨eq_borel_upgradeStandardBorel X⟩
    have hbot_ez : (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable TauCeti.eZero :=
      (silverDichotomy_polish_bridge TauCeti.eZero Setoid.isBorel_eZero).2.2.2.2.1.mp
        TauCeti.borelReducible_bot_eZero
    have hunc : ¬ Countable (Quotient E) := fun hc ↦
      hns (E.isSmooth_of_countable_quotient_isBorel hE.isBorel)
    have hcard : #(Quotient E) = 𝔠 :=
      (silverDichotomy_polish_bridge E hE.isBorel).2.2.2.2.2.1.mp hunc
    exact ⟨hbot_ez, hemb, hcard⟩

end SilverAndGlimmEffrosBridges

/-! ### 5. Non-Degenerate Witnesses and Sharpness Results (Standard Lean Axioms) -/

section WitnessesAndSharpness

/-- **Positive Witness for Proper Closed-Graph Selection and Smoothness on `[0, 1]`**:
the coordinate equivalence relation `E (x, y) (x', y') ↔ x = x'` on the compact Polish space
`unitInterval × unitInterval` (`Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1`) is closed, admits an explicit Borel
uniformization `S` and Borel selector `ρ` via
`Descriptive.exists_borel_selector_of_isClosed_compactSpace`, and is smooth (`E.IsSmooth`). -/
theorem properClosedSelection_smooth_witness :
    let K := Set.Icc (0 : ℝ) 1
    let E : Setoid (K × K) :=
      { r := fun p q ↦ p.1 = q.1
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
    IsClosed {p : (K × K) × (K × K) | E p.1 p.2} ∧
      E.IsSmooth ∧
      ¬ TauCeti.eZero.BorelReducible E ∧
      (∃ (S : Set ((K × K) × (K × K)))
        (ρ : ↥(Prod.fst '' {p : (K × K) × (K × K) | E p.1 p.2}) → K × K),
        MeasurableSet S ∧ Descriptive.IsUniformization S {p | E p.1 p.2} ∧
          Measurable ρ ∧ ∀ u, (u.1, ρ u) ∈ S ∧ E u.1 (ρ u)) := by
  intro K E
  have hK_comp : IsCompact K := ConditionallyCompleteLinearOrder.isCompact_Icc 0 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let _ : PolishSpace K := isClosed_Icc.polishSpace
  have hcl : IsClosed {p : (K × K) × (K × K) | E p.1 p.2} := by
    have hsub : {p : (K × K) × (K × K) | E p.1 p.2} =
        {p : (K × K) × (K × K) | (p.1.1 : ℝ) = (p.2.1 : ℝ)} := by
      ext p
      exact Subtype.ext_iff
    rw [hsub]
    exact isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  obtain ⟨_, hsm, _, _, hnot, _⟩ := closedEquivalence_isSmooth_and_not_eZero E hcl
  obtain ⟨S, ρ, hS_meas, hS_unif, _, hρ_meas, hρ_mem, _⟩ :=
    Descriptive.exists_borel_selector_of_isClosed_compactSpace hcl
  exact ⟨hcl, hsm, hnot, S, ρ, hS_meas, hS_unif, hρ_meas, hρ_mem⟩

/-- **Sharpness Witness for Fiberwise $\sigma$-Compactness in Arsenin–Kunugui**:
on Baire space `ℕ → ℕ`, there exists a closed relation `E ⊆ (ℕ → ℕ) × (ℕ → ℕ)` (whose vertical
sections are all closed) such that `Prod.fst '' E` is not Borel measurable, `E` admits no Borel
uniformization, and `ℕ → ℕ` is not compact (via
`Descriptive.exists_isClosed_not_measurableSet_fst_image_baire`). -/
theorem baireClosedNonBorelProjection_witness :
    ∃ E : Set ((ℕ → ℕ) × (ℕ → ℕ)),
      IsClosed E ∧
        (∀ u : ℕ → ℕ, IsClosed {v : ℕ → ℕ | (u, v) ∈ E}) ∧
        ¬ MeasurableSet (Prod.fst '' E) ∧
        (¬ ∃ S : Set ((ℕ → ℕ) × (ℕ → ℕ)), MeasurableSet S ∧ Descriptive.IsUniformization S E) ∧
        ¬ CompactSpace (ℕ → ℕ) := by
  obtain ⟨E, hEcl, hsec, hnot_meas, hnot_unif⟩ :=
    Descriptive.exists_isClosed_not_measurableSet_fst_image_baire
  refine ⟨E, hEcl, hsec, hnot_meas, hnot_unif, fun hc ↦ ?_⟩
  have hcomp : IsCompact (Descriptive.Tree.body (⊤ : Descriptive.tree ℕ)) := by
    rw [Descriptive.Tree.body_top]
    exact hc.isCompact_univ
  exact Descriptive.Tree.not_isCompact_body_top_nat hcomp

/-- **Sharpness Witness for Closedness of Classes in
`sigmaCompactClasses_smooth_via_arseninKunugui`**:
`TauCeti.eZero` is a Borel equivalence relation on the compact Polish space `ℕ → Bool` every
equivalence class of which is countable and hence $\sigma$-compact
(`∀ x, IsSigmaCompact {y | TauCeti.eZero x y}`), yet `TauCeti.eZero` fails to have closed classes
(its classes are dense proper subsets of `ℕ → Bool`), its graph is not closed in
`(ℕ → Bool) × (ℕ → Bool)`, `¬ TauCeti.eZero.IsSmooth`, and `TauCeti.eZero` admits no Borel
transversal. -/
theorem eZero_sigmaCompactClasses_notSmooth_sharpness :
    TauCeti.eZero.IsBorel ∧
      (∀ x : ℕ → Bool, IsSigmaCompact {y : ℕ → Bool | TauCeti.eZero x y}) ∧
      ¬ TauCeti.eZero.IsSmooth ∧
      (¬ ∃ T : Set (ℕ → Bool), MeasurableSet T ∧ TauCeti.eZero.IsTransversal T) ∧
      (∀ x : ℕ → Bool, ¬ IsClosed {y : ℕ → Bool | TauCeti.eZero x y}) ∧
      ¬ IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero p.1 p.2} := by
  have hBorel : TauCeti.eZero.IsBorel := Setoid.isBorel_eZero
  have hsigma : ∀ x : ℕ → Bool, IsSigmaCompact {y : ℕ → Bool | TauCeti.eZero x y} := by
    intro x
    have hcnt : {y : ℕ → Bool | TauCeti.eZero x y}.Countable := TauCeti.countable_setOf_eZero x
    have heq : {y : ℕ → Bool | TauCeti.eZero x y} =
        ⋃ y : {y : ℕ → Bool | TauCeti.eZero x y}, ({y.1} : Set (ℕ → Bool)) := by
      ext z
      simp
    have : Countable {y : ℕ → Bool | TauCeti.eZero x y} := hcnt.to_subtype
    rw [heq]
    exact isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_singleton
  have hns : ¬ TauCeti.eZero.IsSmooth := TauCeti.not_isSmooth_eZero
  have hnot_trans : ¬ ∃ T : Set (ℕ → Bool), MeasurableSet T ∧ TauCeti.eZero.IsTransversal T := by
    rintro ⟨T, hT_meas, hT_trans⟩
    exact hns (hBorel.isSmooth_of_isTransversal hT_meas hT_trans)
  have hnot_cl_class : ∀ x : ℕ → Bool, ¬ IsClosed {y : ℕ → Bool | TauCeti.eZero x y} := by
    intro x hcl
    have h_univ : {y : ℕ → Bool | TauCeti.eZero x y} = Set.univ := by
      rw [← hcl.closure_eq]
      exact (TauCeti.dense_setOf_eZero x).closure_eq
    let y : ℕ → Bool := fun n ↦ !(x n)
    have hy : TauCeti.eZero x y := by
      have : y ∈ ({y : ℕ → Bool | TauCeti.eZero x y} : Set (ℕ → Bool)) := by
        rw [h_univ]
        exact Set.mem_univ y
      exact this
    rw [TauCeti.eZero_iff_finite] at hy
    have h_eq_univ : {n : ℕ | x n ≠ y n} = Set.univ := by
      ext n
      simp [y]
    rw [h_eq_univ] at hy
    exact Set.infinite_univ hy
  have hnot_cl_graph : ¬ IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero p.1 p.2} := by
    intro hcl
    exact hns (TauCeti.eZero.isSmooth_of_isClosed hcl)
  exact ⟨hBorel, hsigma, hns, hnot_trans, hnot_cl_class, hnot_cl_graph⟩

/-- **Non-Vacuity Witnesses for $G_0$, Sacks Trees, and Well-Founded Trees**:
1. `TauCeti.canonicalWords` is both dense (`TauCeti.DenseWords`) and sparse (`TauCeti.SparseWords`),
   and `TauCeti.gZero` is a Borel graph with `ℵ₀ < TauCeti.gZero.borelChromaticNumber`;
2. On `Bool`, the full binary tree `⊤ : Descriptive.tree Bool` is a Sacks tree whose body
   admits a continuous Cantor antichain for `(⊥ : Setoid (ℕ → Bool))` and a Borel embedding;
3. `Descriptive.Tree.rootOnlyTree ℕ` is well-founded (`Descriptive.Tree.IsWellFounded`), has empty
   body, is not a Sacks tree, and lies outside `Descriptive.Tree.illFoundedSet ℕ`. -/
theorem gZero_and_sacksTree_witnesses :
    (TauCeti.DenseWords TauCeti.canonicalWords ∧
      TauCeti.SparseWords TauCeti.canonicalWords ∧
      TauCeti.gZero.IsBorelGraph ∧
      ℵ₀ < TauCeti.gZero.borelChromaticNumber) ∧
    (Descriptive.Tree.IsSacksTree (⊤ : Descriptive.tree Bool) ∧
      (⊥ : Setoid (ℕ → Bool)).HasCantorAntichainOn
        (Descriptive.Tree.body (⊤ : Descriptive.tree Bool)) ∧
      (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable (⊥ : Setoid (ℕ → Bool))) ∧
    (Descriptive.Tree.IsWellFounded (Descriptive.Tree.rootOnlyTree ℕ) ∧
      Descriptive.Tree.body (Descriptive.Tree.rootOnlyTree ℕ) = ∅ ∧
      ¬ Descriptive.Tree.IsSacksTree (Descriptive.Tree.rootOnlyTree ℕ) ∧
      Descriptive.Tree.rootOnlyTree ℕ ∉ Descriptive.Tree.illFoundedSet ℕ) := by
  have hg0 : TauCeti.DenseWords TauCeti.canonicalWords ∧
      TauCeti.SparseWords TauCeti.canonicalWords ∧
      TauCeti.gZero.IsBorelGraph ∧
      ℵ₀ < TauCeti.gZero.borelChromaticNumber :=
    ⟨TauCeti.denseWords_canonicalWords, TauCeti.sparseWords_canonicalWords,
      SimpleGraph.isBorelGraph_gZero, SimpleGraph.borelChromaticNumber_gZero_gt_aleph0⟩
  have hsacks : Descriptive.Tree.IsSacksTree (⊤ : Descriptive.tree Bool) ∧
      (⊥ : Setoid (ℕ → Bool)).HasCantorAntichainOn
        (Descriptive.Tree.body (⊤ : Descriptive.tree Bool)) ∧
      (⊥ : Setoid (ℕ → Bool)).BorelEmbeddable (⊥ : Setoid (ℕ → Bool)) := by
    have htop : Descriptive.Tree.IsSacksTree (⊤ : Descriptive.tree Bool) :=
      Descriptive.Tree.isSacksTree_top
    obtain ⟨_, _, _, _, hbot⟩ := descriptiveTree_perfectSubtree_givesCantorEmbed
      (⊤ : Descriptive.tree Bool) htop
    obtain ⟨hca, _, hemb, _⟩ := hbot (⊥ : Setoid (ℕ → Bool)) fun _ _ _ _ h ↦ h
    exact ⟨htop, hca, hemb⟩
  have hroot : Descriptive.Tree.IsWellFounded (Descriptive.Tree.rootOnlyTree ℕ) ∧
      Descriptive.Tree.body (Descriptive.Tree.rootOnlyTree ℕ) = ∅ ∧
      ¬ Descriptive.Tree.IsSacksTree (Descriptive.Tree.rootOnlyTree ℕ) ∧
      Descriptive.Tree.rootOnlyTree ℕ ∉ Descriptive.Tree.illFoundedSet ℕ := by
    have hbody : Descriptive.Tree.body (Descriptive.Tree.rootOnlyTree ℕ) = ∅ :=
      Descriptive.Tree.body_rootOnlyTree ℕ
    have hwf : Descriptive.Tree.IsWellFounded (Descriptive.Tree.rootOnlyTree ℕ) :=
      Descriptive.Tree.isWellFounded_iff_body_eq_empty.mpr hbody
    exact ⟨hwf, hbody, Descriptive.Tree.not_isSacksTree_rootOnlyTree ℕ,
      Descriptive.Tree.rootOnlyTree_notMem_illFoundedSet_nat⟩
  exact ⟨hg0, hsacks, hroot⟩

end WitnessesAndSharpness

end SetTheory.BorelSelectionInterop
