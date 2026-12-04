module

public import PaperLib.Analysis.Convex.KreinMilman
public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.GrundyDomination.Hypergraph
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Contextuality Scenarios, Extreme Probabilistic Models, Hypercycles, and KS Sets

This module develops the hypergraph framework for quantum contextuality scenarios on
`Hypergraph V`:

1. **Contextuality scenarios and probabilistic models**: finite isolated-free hypergraphs with
   nonempty hyperedges (`Hypergraph.IsContextualityScenario`), normalized nonnegative assignments
   (`Hypergraph.IsProbabilisticModel`, `Hypergraph.probabilisticModels`), deterministic models
   (`Hypergraph.IsDeterministic`), Kochen–Specker colourability and uncolourability
   (`Hypergraph.IsKSColourable`, `Hypergraph.IsKSUncolourable`), and isomorphism invariance
   (`Hypergraph.Iso.isProbabilisticModel_comp`, `Hypergraph.Iso.isKSColourable_iff`,
   `Hypergraph.Iso.isKSUncolourable_iff`).
2. **Induced subscenarios and model extension**: restriction `Hypergraph.subscenario`, vertex-cover
   characterization of nonempty edges, scenario heredity, and `Hypergraph.extendModel`.
3. **Polytope geometry and AFLS extreme-point characterization**: convexity, compactness,
   Minkowski–Carathéodory representation
   (`Hypergraph.convexHull_extremePoints_probabilisticModels_eq`), the AFLS
   unique-subscenario-model characterization
   (`Hypergraph.mem_extremePoints_probabilisticModels_iff`,
   `Hypergraph.mem_extremePoints_probabilisticModels_iff_subsingleton_support`), extremality of
   deterministic models (`Hypergraph.IsDeterministic.mem_extremePoints`), and
   `Hypergraph.IsKSColourable.iff_exists_extremePoint_isDeterministic`.
4. **Hypercycles**: canonical `n`-cycle hypergraphs `Hypergraph.cycleHypergraph`, hypercycle
   graphs and subscenarios (`Hypergraph.IsHypercycleGraph`, `Hypergraph.IsHypercycleSub`), and
   the odd/even KS colourability dichotomy.
5. **Kochen–Specker sets and quantum realizations**: `Hypergraph.IsKSSet` and Born-rule models
   (`Hypergraph.probabilisticModelOfKSSet`).
6. **Non-vacuity and sharpness witnesses**: separation witnesses on `cycleHypergraph 3` and
   `cycleHypergraph 4`.
-/

public section

noncomputable section

open scoped ComplexOrder Finset Matrix

namespace Hypergraph

/-! ### Section 1: Contextuality Scenarios, Probabilistic Models, and Isomorphism Invariance -/

section ScenariosAndModels

variable {V W : Type*}

/-- A hypergraph `H` is a *contextuality scenario* if its vertex set is finite, every hyperedge
is nonempty, and it has no isolated vertices (`⋃₀ E(H) = V(H)`). -/
def IsContextualityScenario (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ H.HasNonemptyEdges ∧ H.HasNoIsolated

/-- Definitional unfolding of `Hypergraph.IsContextualityScenario`. -/
theorem isContextualityScenario_def (H : Hypergraph V) :
    H.IsContextualityScenario = (V(H).Finite ∧ H.HasNonemptyEdges ∧ H.HasNoIsolated) := by rfl

/-- Characterization of `Hypergraph.IsContextualityScenario`. -/
@[simp, grind =]
theorem isContextualityScenario_iff {H : Hypergraph V} :
    H.IsContextualityScenario ↔ V(H).Finite ∧ H.HasNonemptyEdges ∧ H.HasNoIsolated := Iff.rfl

/-- Every contextuality scenario has a finite vertex set. -/
theorem IsContextualityScenario.finite_vertexSet {H : Hypergraph V}
    (hH : H.IsContextualityScenario) : V(H).Finite := hH.1

/-- Every contextuality scenario has a finite hyperedge set. -/
theorem IsContextualityScenario.finite_edgeSet {H : Hypergraph V}
    (hH : H.IsContextualityScenario) : E(H).Finite :=
  H.finite_edgeSet_of_finite_vertexSet hH.1

/-- Every hyperedge in a contextuality scenario is nonempty. -/
theorem IsContextualityScenario.hasNonemptyEdges {H : Hypergraph V}
    (hH : H.IsContextualityScenario) : H.HasNonemptyEdges := hH.2.1

/-- Every contextuality scenario has no isolated vertices. -/
theorem IsContextualityScenario.hasNoIsolated {H : Hypergraph V}
    (hH : H.IsContextualityScenario) : H.HasNoIsolated := hH.2.2

/-- The empty hypergraph `⊥` is a contextuality scenario. -/
theorem isContextualityScenario_bot : (⊥ : Hypergraph V).IsContextualityScenario := by
  refine ⟨Set.finite_empty, ?_, inferInstance⟩
  rw [hasNonemptyEdges_iff_empty_notMem]
  simp

/-- A vertex assignment `p : V → ℝ` is a *probabilistic model* on `H` if it is nonnegative,
vanishes outside `V(H)`, and sums to `1` over every hyperedge `f ∈ E(H)`. -/
def IsProbabilisticModel (H : Hypergraph V) (p : V → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ (∀ w ∉ V(H), p w = 0) ∧ ∀ f ∈ E(H), (∑ᶠ w ∈ f, p w) = 1

/-- Definitional unfolding of `Hypergraph.IsProbabilisticModel`. -/
theorem isProbabilisticModel_def (H : Hypergraph V) (p : V → ℝ) :
    H.IsProbabilisticModel p =
      ((∀ w, 0 ≤ p w) ∧ (∀ w ∉ V(H), p w = 0) ∧ ∀ f ∈ E(H), (∑ᶠ w ∈ f, p w) = 1) := by rfl

/-- Characterization of `Hypergraph.IsProbabilisticModel`. -/
@[simp, grind =]
theorem isProbabilisticModel_iff {H : Hypergraph V} {p : V → ℝ} :
    H.IsProbabilisticModel p ↔
      (∀ w, 0 ≤ p w) ∧ (∀ w ∉ V(H), p w = 0) ∧ ∀ f ∈ E(H), (∑ᶠ w ∈ f, p w) = 1 := Iff.rfl

/-- A probabilistic model is nonnegative at every vertex. -/
theorem IsProbabilisticModel.nonneg {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) (w : V) : 0 ≤ p w := hp.1 w

/-- A probabilistic model vanishes outside `V(H)`. -/
theorem IsProbabilisticModel.eq_zero_of_notMem {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) {w : V} (hw : w ∉ V(H)) : p w = 0 := hp.2.1 w hw

/-- A probabilistic model sums (`∑ᶠ`) to `1` over every hyperedge `f ∈ E(H)`. -/
theorem IsProbabilisticModel.finsum_eq_one {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) {f : Set V} (hf : f ∈ E(H)) : (∑ᶠ w ∈ f, p w) = 1 :=
  hp.2.2 f hf

/-- On a finite hyperedge `f ∈ E(H)`, a probabilistic model sums (`Finset.sum`) to `1`. -/
theorem IsProbabilisticModel.sum_eq_one {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) {f : Set V} (hf : f ∈ E(H)) (hfin : f.Finite) :
    ∑ w ∈ hfin.toFinset, p w = 1 := by
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact hp.finsum_eq_one hf

/-- When `H` has no isolated vertices, every probabilistic model satisfies `p w ≤ 1` for all
`w : V`. -/
theorem IsProbabilisticModel.le_one_of_hasNoIsolated {H : Hypergraph V} [H.HasNoIsolated]
    {p : V → ℝ} (hp : H.IsProbabilisticModel p) (w : V) : p w ≤ 1 := by
  by_cases hw : w ∈ V(H)
  · obtain ⟨f, hf, hwf⟩ := HasNoIsolated.exists_mem_edgeSet (H := H) hw
    have hsum : (∑ᶠ u ∈ f, p u) = 1 := hp.finsum_eq_one hf
    have hfin : (f.indicator p).HasFiniteSupport := by
      apply hasFiniteSupport_of_finsum_eq_one (R := ℝ)
      rw [← finsum_mem_def]
      exact hsum
    have hle : f.indicator p w ≤ ∑ᶠ u, f.indicator p u :=
      single_le_finsum w hfin fun u ↦ Set.indicator_apply_nonneg fun _ ↦ hp.nonneg u
    rw [Set.indicator_of_mem hwf, ← finsum_mem_def, hsum] at hle
    exact hle
  · rw [hp.eq_zero_of_notMem hw]
    norm_num

/-- When `H` has no isolated vertices, every value `p w` of a probabilistic model lies in
`Set.Icc 0 1`. -/
theorem IsProbabilisticModel.mem_Icc_of_hasNoIsolated {H : Hypergraph V} [H.HasNoIsolated]
    {p : V → ℝ} (hp : H.IsProbabilisticModel p) (w : V) : p w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg w, hp.le_one_of_hasNoIsolated w⟩

/-- The set `H.probabilisticModels : Set (V → ℝ)` of all probabilistic models on `H`. -/
def probabilisticModels (H : Hypergraph V) : Set (V → ℝ) := {p | H.IsProbabilisticModel p}

/-- Definitional unfolding of `Hypergraph.probabilisticModels`. -/
theorem probabilisticModels_def (H : Hypergraph V) :
    H.probabilisticModels = {p | H.IsProbabilisticModel p} := by rfl

/-- Membership characterization for `Hypergraph.probabilisticModels`. -/
@[simp, grind =]
theorem mem_probabilisticModels_iff {H : Hypergraph V} {p : V → ℝ} :
    p ∈ H.probabilisticModels ↔ H.IsProbabilisticModel p := Iff.rfl

/-- A vertex assignment `p : V → ℝ` is a *deterministic* model on `H` if it is a probabilistic
model taking values only in `{0, 1}`. -/
def IsDeterministic (H : Hypergraph V) (p : V → ℝ) : Prop :=
  H.IsProbabilisticModel p ∧ ∀ w, p w = 0 ∨ p w = 1

/-- Definitional unfolding of `Hypergraph.IsDeterministic`. -/
theorem isDeterministic_def (H : Hypergraph V) (p : V → ℝ) :
    H.IsDeterministic p = (H.IsProbabilisticModel p ∧ ∀ w, p w = 0 ∨ p w = 1) := by rfl

/-- Characterization of `Hypergraph.IsDeterministic`. -/
@[simp, grind =]
theorem isDeterministic_iff {H : Hypergraph V} {p : V → ℝ} :
    H.IsDeterministic p ↔ H.IsProbabilisticModel p ∧ ∀ w, p w = 0 ∨ p w = 1 := Iff.rfl

/-- Every deterministic model is a probabilistic model. -/
theorem IsDeterministic.isProbabilisticModel {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsDeterministic p) : H.IsProbabilisticModel p := hp.1

/-- Every deterministic model belongs to `H.probabilisticModels`. -/
theorem IsDeterministic.mem_probabilisticModels {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsDeterministic p) : p ∈ H.probabilisticModels := hp.1

/-- Every value of a deterministic model is either `0` or `1`. -/
theorem IsDeterministic.zero_or_one {H : Hypergraph V} {p : V → ℝ}
    (hp : H.IsDeterministic p) (w : V) : p w = 0 ∨ p w = 1 := hp.2 w

/-- A hypergraph `H` is *Kochen–Specker (KS) colourable* if it admits at least one deterministic
model. -/
def IsKSColourable (H : Hypergraph V) : Prop := ∃ p, H.IsDeterministic p

/-- Definitional unfolding of `Hypergraph.IsKSColourable`. -/
theorem isKSColourable_def (H : Hypergraph V) :
    H.IsKSColourable = ∃ p, H.IsDeterministic p := by rfl

/-- Characterization of `Hypergraph.IsKSColourable`. -/
@[simp, grind =]
theorem isKSColourable_iff {H : Hypergraph V} :
    H.IsKSColourable ↔ ∃ p, H.IsDeterministic p := Iff.rfl

/-- A hypergraph `H` is *Kochen–Specker (KS) uncolourable* if it admits no deterministic model. -/
def IsKSUncolourable (H : Hypergraph V) : Prop := ¬ H.IsKSColourable

/-- Definitional unfolding of `Hypergraph.IsKSUncolourable`. -/
theorem isKSUncolourable_def (H : Hypergraph V) :
    H.IsKSUncolourable = ¬ H.IsKSColourable := by rfl

/-- Characterization of `Hypergraph.IsKSUncolourable`. -/
@[simp, grind =]
theorem isKSUncolourable_iff {H : Hypergraph V} :
    H.IsKSUncolourable ↔ ¬ H.IsKSColourable := Iff.rfl

/-- Universal characterization of `Hypergraph.IsKSUncolourable`. -/
theorem isKSUncolourable_iff_forall_not_isDeterministic {H : Hypergraph V} :
    H.IsKSUncolourable ↔ ∀ p, ¬ H.IsDeterministic p := by
  rw [isKSUncolourable_iff, isKSColourable_iff, not_exists]

namespace Iso

/-- Hypergraph isomorphisms preserve `HasNoIsolated`. -/
theorem hasNoIsolated {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.HasNoIsolated) : H.HasNoIsolated := by
  rw [hasNoIsolated_iff_forall_not_isIsolated]
  intro w hw hiso
  obtain ⟨e, he, hmem⟩ := hG.exists_mem_edgeSet (φ.toEquiv.symm ⟨w, hw⟩).2
  exact hiso (φ.mapSet e) (φ.mapSet_mem_edgeSet he) (φ.mem_mapSet_iff.mpr ⟨hw, hmem⟩)

/-- Hypergraph isomorphisms preserve and reflect `HasNoIsolated`. -/
theorem hasNoIsolated_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.HasNoIsolated ↔ H.HasNoIsolated :=
  ⟨φ.hasNoIsolated, φ.symm.hasNoIsolated⟩

/-- Hypergraph isomorphisms preserve `IsContextualityScenario`. -/
theorem isContextualityScenario {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : G.IsContextualityScenario) : H.IsContextualityScenario :=
  ⟨φ.finite_vertexSet_iff.mp hG.finite_vertexSet, φ.hasNonemptyEdges hG.hasNonemptyEdges,
    φ.hasNoIsolated hG.hasNoIsolated⟩

/-- Hypergraph isomorphisms preserve and reflect `IsContextualityScenario`. -/
theorem isContextualityScenario_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsContextualityScenario ↔ H.IsContextualityScenario :=
  ⟨φ.isContextualityScenario, φ.symm.isContextualityScenario⟩

private lemma finsum_mapSet_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (q : W → ℝ) {e : Set V} (he : e ⊆ V(G)) :
    (∑ᶠ v ∈ e, by classical exact if hv : v ∈ V(G) then q (φ.apply ⟨v, hv⟩) else 0) =
      ∑ᶠ w ∈ φ.mapSet e, q w := by
  classical
  let e' : Set V(G) := Subtype.val ⁻¹' e
  have he_img : Subtype.val '' e' = e := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr he]
  have hL :
      (∑ᶠ v ∈ e, if hv : v ∈ V(G) then q (φ.apply ⟨v, hv⟩) else 0) =
        ∑ᶠ x ∈ e', q (φ.apply x) := by
    conv_lhs => rw [← he_img, finsum_mem_image Subtype.val_injective.injOn]
    exact finsum_mem_congr rfl fun x _ ↦ by simp [x.2]
  have hR : ∑ᶠ w ∈ φ.mapSet e, q w = ∑ᶠ x ∈ e', q (φ.apply x) := by
    change ∑ᶠ w ∈ Subtype.val '' (φ.toEquiv '' e'), q w = _
    rw [finsum_mem_image Subtype.val_injective.injOn, finsum_mem_image φ.toEquiv.injective.injOn]
    rfl
  exact hL.trans hR.symm

/-- Pulling back `q : W → ℝ` along `φ : G.Iso H` (extended by `0` outside `V(G)`) gives a
probabilistic model on `G` iff `q` is a probabilistic model on `H`, when `q` vanishes off `V(H)`.
-/
theorem isProbabilisticModel_comp_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {q : W → ℝ} (hq0 : ∀ w ∉ V(H), q w = 0) :
    G.IsProbabilisticModel
        (fun v ↦ by classical exact if hv : v ∈ V(G) then q (φ.apply ⟨v, hv⟩) else 0) ↔
      H.IsProbabilisticModel q := by
  classical
  simp only [isProbabilisticModel_iff]
  constructor
  · rintro ⟨hnn, -, hsum⟩
    refine ⟨fun w ↦ ?_, hq0, fun f hf ↦ ?_⟩
    · by_cases hw : w ∈ V(H)
      · have h := hnn (φ.toEquiv.symm ⟨w, hw⟩).1
        simpa [apply_def, (φ.toEquiv.symm ⟨w, hw⟩).2] using h
      · rw [hq0 w hw]
    · have hfG : φ.symm.mapSet f ∈ E(G) := φ.symm_mapSet_mem_edgeSet hf
      have heq := finsum_mapSet_eq φ q (G.subset_vertexSet_of_mem_edgeSet hfG)
      rw [φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf)] at heq
      rw [← heq]
      exact hsum (φ.symm.mapSet f) hfG
  · rintro ⟨hnn, -, hsum⟩
    refine ⟨fun v ↦ ?_, fun v hv ↦ by simp [hv], fun e he ↦ ?_⟩
    · split_ifs
      · exact hnn _
      · exact le_rfl
    · rw [finsum_mapSet_eq φ q (G.subset_vertexSet_of_mem_edgeSet he)]
      exact hsum (φ.mapSet e) (φ.mapSet_mem_edgeSet he)

/-- Pulling back a probabilistic model `q` on `H` along `φ : G.Iso H` yields a probabilistic model
on `G`. -/
theorem isProbabilisticModel_comp {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {q : W → ℝ} (hq : H.IsProbabilisticModel q) :
    G.IsProbabilisticModel
      (fun v ↦ by classical exact if hv : v ∈ V(G) then q (φ.apply ⟨v, hv⟩) else 0) :=
  (φ.isProbabilisticModel_comp_iff hq.2.1).mpr hq

/-- Pulling back a deterministic model `q` on `H` along `φ : G.Iso H` yields a deterministic
model on `G`. -/
theorem isDeterministic_comp {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {q : W → ℝ} (hq : H.IsDeterministic q) :
    G.IsDeterministic
      (fun v ↦ by classical exact if hv : v ∈ V(G) then q (φ.apply ⟨v, hv⟩) else 0) := by
  refine ⟨φ.isProbabilisticModel_comp hq.isProbabilisticModel, fun v ↦ ?_⟩
  by_cases hv : v ∈ V(G) <;> simp [hv, hq.zero_or_one]

/-- Hypergraph isomorphisms preserve KS colourability. -/
theorem isKSColourable {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hH : H.IsKSColourable) : G.IsKSColourable := by
  obtain ⟨q, hq⟩ := hH
  exact ⟨_, φ.isDeterministic_comp hq⟩

/-- Hypergraph isomorphisms preserve and reflect KS colourability. -/
theorem isKSColourable_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsKSColourable ↔ H.IsKSColourable :=
  ⟨φ.symm.isKSColourable, φ.isKSColourable⟩

/-- Hypergraph isomorphisms preserve and reflect KS uncolourability. -/
theorem isKSUncolourable_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.IsKSUncolourable ↔ H.IsKSUncolourable :=
  not_congr φ.isKSColourable_iff

end Iso

end ScenariosAndModels

/-! ### Section 2: Induced Subscenarios and Model Extension -/

section Subscenarios

variable {V : Type*}

/-- The *induced subscenario* `H.subscenario S` on `S : Set V`, with vertex set `V(H) ∩ S` and
hyperedge set `(· ∩ S) '' E(H)`. -/
def subscenario (H : Hypergraph V) (S : Set V) : Hypergraph V where
  vertexSet := V(H) ∩ S
  edgeSet := (· ∩ S) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact Set.inter_subset_inter_left S (H.subset_vertexSet_of_mem_edgeSet he)

/-- The vertex set of `H.subscenario S` equals `V(H) ∩ S`. -/
@[simp]
theorem subscenario_vertexSet (H : Hypergraph V) (S : Set V) :
    V(H.subscenario S) = V(H) ∩ S := by rfl

/-- The hyperedge set of `H.subscenario S` equals `(· ∩ S) '' E(H)`. -/
theorem subscenario_edgeSet (H : Hypergraph V) (S : Set V) :
    E(H.subscenario S) = (· ∩ S) '' E(H) := by rfl

/-- Membership characterization for the hyperedge set of `H.subscenario S`. -/
@[simp, grind =]
theorem mem_subscenario_edgeSet_iff {H : Hypergraph V} {S f : Set V} :
    f ∈ E(H.subscenario S) ↔ ∃ e ∈ E(H), e ∩ S = f := Iff.rfl

/-- Restricting `H` to `Set.univ` leaves `H` unchanged. -/
@[simp]
theorem subscenario_univ (H : Hypergraph V) : H.subscenario Set.univ = H := by
  ext <;> simp

/-- `H.subscenario S` has nonempty hyperedges if and only if `S` is a vertex cover of `H`. -/
theorem hasNonemptyEdges_subscenario_iff {H : Hypergraph V} {S : Set V} :
    (H.subscenario S).HasNonemptyEdges ↔ H.IsVertexCover S := by
  rw [hasNonemptyEdges_def, isVertexCover_iff]
  refine ⟨fun h e he ↦ h (e ∩ S) (mem_subscenario_edgeSet_iff.mpr ⟨e, he, rfl⟩), fun h f hf ↦ ?_⟩
  rcases mem_subscenario_edgeSet_iff.mp hf with ⟨e, he, rfl⟩
  exact h e he

/-- Every induced subscenario of an isolated-free hypergraph has no isolated vertices. -/
theorem HasNoIsolated.subscenario {H : Hypergraph V} [H.HasNoIsolated] (S : Set V) :
    (H.subscenario S).HasNoIsolated := by
  rw [hasNoIsolated_iff_forall_not_isIsolated]
  intro v ⟨hvH, hvS⟩ hiso
  obtain ⟨e, he, hve⟩ := HasNoIsolated.exists_mem_edgeSet (H := H) hvH
  exact hiso (e ∩ S) (mem_subscenario_edgeSet_iff.mpr ⟨e, he, rfl⟩) ⟨hve, hvS⟩

/-- If `H` is a contextuality scenario and `S` is a vertex cover of `H`, then `H.subscenario S`
is also a contextuality scenario. -/
theorem isContextualityScenario_subscenario_of_isVertexCover {H : Hypergraph V}
    (hH : H.IsContextualityScenario) {S : Set V} (hS : H.IsVertexCover S) :
    (H.subscenario S).IsContextualityScenario :=
  have := hH.hasNoIsolated
  ⟨hH.finite_vertexSet.subset Set.inter_subset_left,
    hasNonemptyEdges_subscenario_iff.mpr hS, HasNoIsolated.subscenario S⟩

/-- Zero extension `extendModel S p` of a function `p : V → ℝ` from `S : Set V` to `V`. -/
def extendModel (S : Set V) (p : V → ℝ) : V → ℝ :=
  fun w ↦ by classical exact if w ∈ S then p w else 0

/-- Definitional unfolding of `Hypergraph.extendModel`. -/
theorem extendModel_def (S : Set V) (p : V → ℝ) :
    extendModel S p = fun w ↦ by classical exact if w ∈ S then p w else 0 := by rfl

/-- Pointwise evaluation of `Hypergraph.extendModel`. -/
theorem extendModel_apply (S : Set V) (p : V → ℝ) (w : V) :
    extendModel S p w = by classical exact if w ∈ S then p w else 0 := by rfl

/-- Evaluation of `extendModel S p` at a vertex `w ∈ S`. -/
@[simp]
theorem extendModel_apply_of_mem {S : Set V} {p : V → ℝ} {w : V} (hw : w ∈ S) :
    extendModel S p w = p w := by
  classical
  rw [extendModel_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- Evaluation of `extendModel S p` at a vertex `w ∉ S`. -/
@[simp]
theorem extendModel_apply_of_notMem {S : Set V} {p : V → ℝ} {w : V} (hw : w ∉ S) :
    extendModel S p w = 0 := by
  classical
  rw [extendModel_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hw

/-- If `p` vanishes outside `S`, then `extendModel S p = p`. -/
theorem extendModel_eq_self {S : Set V} {p : V → ℝ} (hp : ∀ w ∉ S, p w = 0) :
    extendModel S p = p := by
  ext w; by_cases hw : w ∈ S <;> simp [hw, hp]

/-- Any probabilistic model on `H.subscenario S` already vanishes outside `S`, so
`extendModel S q = q`. -/
theorem extendModel_eq_self_of_isProbabilisticModel_subscenario {H : Hypergraph V} {S : Set V}
    {q : V → ℝ} (hq : (H.subscenario S).IsProbabilisticModel q) :
    extendModel S q = q :=
  extendModel_eq_self fun _ hw ↦ hq.eq_zero_of_notMem fun h ↦ hw h.2

/-- If `H.subscenario S` admits a probabilistic model `q`, then `S` must be a vertex cover of `H`.
-/
theorem IsProbabilisticModel.isVertexCover_of_subscenario {H : Hypergraph V} {S : Set V}
    {q : V → ℝ} (hq : (H.subscenario S).IsProbabilisticModel q) : H.IsVertexCover S := by
  intro f hf
  have hsum : (∑ᶠ w ∈ f ∩ S, q w) = 1 :=
    hq.finsum_eq_one (mem_subscenario_edgeSet_iff.mpr ⟨f, hf, rfl⟩)
  exact nonempty_of_finsum_mem_ne_zero (by rw [hsum]; norm_num)

private lemma finsum_mem_inter_eq_of_eq_zero_sdiff {f S : Set V} {g : V → ℝ}
    (hg : ∀ w ∈ f \ S, g w = 0) : (∑ᶠ w ∈ f ∩ S, g w) = ∑ᶠ w ∈ f, g w := by
  refine finsum_mem_inter_support_eq g (f ∩ S) f ?_
  ext w
  simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
  refine ⟨fun ⟨⟨hwf, _⟩, hgw⟩ ↦ ⟨hwf, hgw⟩, fun ⟨hwf, hgw⟩ ↦ ⟨⟨hwf, ?_⟩, hgw⟩⟩
  by_contra hwS
  exact hgw (hg w ⟨hwf, hwS⟩)

/-- Extending a probabilistic model `q` on `H.subscenario S` by `0` outside `S` yields a
probabilistic model on `H`. -/
theorem isProbabilisticModel_extendModel_of_subscenario {H : Hypergraph V} {S : Set V}
    {q : V → ℝ} (hq : (H.subscenario S).IsProbabilisticModel q) :
    H.IsProbabilisticModel (extendModel S q) := by
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, fun f hf ↦ ?_⟩
  · by_cases hw : w ∈ S <;> simp [hw, hq.nonneg]
  · by_cases hwS : w ∈ S
    · rw [extendModel_apply_of_mem hwS]
      exact hq.eq_zero_of_notMem fun h ↦ hw h.1
    · rw [extendModel_apply_of_notMem hwS]
  · rw [← finsum_mem_inter_eq_of_eq_zero_sdiff (S := S)
      fun w hw ↦ extendModel_apply_of_notMem hw.2]
    rw [finsum_mem_congr rfl fun w hw ↦ extendModel_apply_of_mem
      ((Set.mem_inter_iff _ _ _).mp hw).2]
    exact hq.finsum_eq_one (mem_subscenario_edgeSet_iff.mpr ⟨f, hf, rfl⟩)

/-- Any probabilistic model `q` on `H.subscenario S` is itself a probabilistic model on `H`. -/
theorem isProbabilisticModel_of_subscenario {H : Hypergraph V} {S : Set V} {q : V → ℝ}
    (hq : (H.subscenario S).IsProbabilisticModel q) : H.IsProbabilisticModel q := by
  rw [← extendModel_eq_self_of_isProbabilisticModel_subscenario hq]
  exact isProbabilisticModel_extendModel_of_subscenario hq

/-- If `p` is a probabilistic model on `H` supported inside `S`, then `extendModel S p` (which
equals `p`) is a probabilistic model on `H.subscenario S`. -/
theorem isProbabilisticModel_subscenario_extendModel {H : Hypergraph V} {S : Set V} {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) (hsupp : ∀ w ∉ S, p w = 0) :
    (H.subscenario S).IsProbabilisticModel (extendModel S p) := by
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, fun f' hf' ↦ ?_⟩
  · by_cases hw : w ∈ S <;> simp [hw, hp.nonneg]
  · rw [subscenario_vertexSet, Set.mem_inter_iff, not_and] at hw
    by_cases hwH : w ∈ V(H)
    · rw [extendModel_apply_of_notMem (hw hwH)]
    · by_cases hwS : w ∈ S
      · rw [extendModel_apply_of_mem hwS, hp.eq_zero_of_notMem hwH]
      · rw [extendModel_apply_of_notMem hwS]
  · rcases mem_subscenario_edgeSet_iff.mp hf' with ⟨f, hf, rfl⟩
    rw [finsum_mem_congr rfl fun w hw ↦ extendModel_apply_of_mem
        ((Set.mem_inter_iff _ _ _).mp hw).2,
      finsum_mem_inter_eq_of_eq_zero_sdiff fun w hw ↦ hsupp w hw.2]
    exact hp.finsum_eq_one hf

/-- When `q` vanishes outside `S`, `q` is a probabilistic model on `H.subscenario S` if and only
if `q` is a probabilistic model on `H`. -/
theorem isProbabilisticModel_subscenario_iff {H : Hypergraph V} {S : Set V} {q : V → ℝ}
    (hsupp : ∀ w ∉ S, q w = 0) :
    (H.subscenario S).IsProbabilisticModel q ↔ H.IsProbabilisticModel q :=
  ⟨isProbabilisticModel_of_subscenario, fun hq ↦ by
    simpa [extendModel_eq_self hsupp] using isProbabilisticModel_subscenario_extendModel hq hsupp⟩

end Subscenarios

/-! ### Section 3: Polytope Geometry and AFLS Extreme-Point Characterization -/

section PolytopeGeometry

variable {V : Type*}

/-- The set of probabilistic models `H.probabilisticModels` on any hypergraph `H` is convex. -/
theorem convex_probabilisticModels (H : Hypergraph V) : Convex ℝ H.probabilisticModels := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_probabilisticModels_iff] at hp₁ hp₂ ⊢
  refine ⟨fun w ↦ add_nonneg (mul_nonneg ha (hp₁.nonneg w)) (mul_nonneg hb (hp₂.nonneg w)),
    fun w hw ↦ by simp [hp₁.eq_zero_of_notMem hw, hp₂.eq_zero_of_notMem hw], fun f hf ↦ ?_⟩
  have hfin : ∀ c : ℝ, ∀ p : V → ℝ, H.IsProbabilisticModel p →
      (f ∩ Function.support (fun w ↦ c * p w)).Finite := by
    intro c p hp
    have hsupp : (f.indicator p).HasFiniteSupport := by
      apply hasFiniteSupport_of_finsum_eq_one (R := ℝ)
      rw [← finsum_mem_def]
      exact hp.finsum_eq_one hf
    refine hsupp.subset fun w ⟨hwf, hcw⟩ ↦ ?_
    rw [Function.mem_support, Set.indicator_of_mem hwf]
    exact fun hw0 ↦ hcw (by simp [hw0])
  change (∑ᶠ w ∈ f, (a * p₁ w + b * p₂ w)) = 1
  rw [finsum_mem_add_distrib' (hfin a p₁ hp₁) (hfin b p₂ hp₂), ← mul_finsum_mem p₁ a,
    ← mul_finsum_mem p₂ b, hp₁.finsum_eq_one hf, hp₂.finsum_eq_one hf, mul_one, mul_one, hab]

/-- On a finite ground type `V`, if `H` has no isolated vertices, then `H.probabilisticModels`
is compact. -/
theorem isCompact_probabilisticModels [Finite V] (H : Hypergraph V) [H.HasNoIsolated] :
    IsCompact H.probabilisticModels := by
  have := Fintype.ofFinite V
  have hsub : H.probabilisticModels ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ hp w _ ↦ hp.mem_Icc_of_hasNoIsolated w
  have hcomp : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed H.probabilisticModels := by
    have heq :
        H.probabilisticModels =
          (⋂ w : V, {p : V → ℝ | 0 ≤ p w}) ∩
            (⋂ w ∈ V(H)ᶜ, {p : V → ℝ | p w = 0}) ∩
            (⋂ f ∈ E(H), {p : V → ℝ | (∑ w ∈ (Set.toFinite f).toFinset, p w) = 1}) := by
      ext p
      simp only [mem_probabilisticModels_iff, isProbabilisticModel_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, and_assoc]
      refine and_congr_right' (and_congr_right' (forall₂_congr fun f _ ↦ ?_))
      rw [finsum_mem_eq_finite_toFinset_sum p (Set.toFinite f)]
    rw [heq]
    refine ((isClosed_iInter fun w ↦ isClosed_Ici.preimage (continuous_apply w)).inter
      (isClosed_biInter fun w _ ↦ isClosed_singleton.preimage (continuous_apply w))).inter
      (isClosed_biInter fun f _ ↦ isClosed_singleton.preimage (by fun_prop))
  exact IsCompact.of_isClosed_subset hcomp hclosed hsub

/-- **Minkowski–Carathéodory representation of probabilistic models**: on a finite ground type `V`
with `[H.HasNoIsolated]`, `H.probabilisticModels` equals the convex hull of its extreme points.
-/
theorem convexHull_extremePoints_probabilisticModels_eq [Finite V] (H : Hypergraph V)
    [H.HasNoIsolated] :
    convexHull ℝ (H.probabilisticModels.extremePoints ℝ) = H.probabilisticModels := by
  have := Fintype.ofFinite V
  exact Convex.convexHull_extremePoints (isCompact_probabilisticModels H)
    (convex_probabilisticModels H)

/-- Every deterministic model on an isolated-free hypergraph `H` is an extreme point of
`H.probabilisticModels`. -/
theorem IsDeterministic.mem_extremePoints {H : Hypergraph V} [H.HasNoIsolated] {p : V → ℝ}
    (hp : H.IsDeterministic p) : p ∈ H.probabilisticModels.extremePoints ℝ := by
  refine ⟨hp.mem_probabilisticModels, fun r₁ hr₁ r₂ hr₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  ext w
  have hr₁_nonneg := hr₁.nonneg w
  have hr₂_nonneg := hr₂.nonneg w
  have hr₁_le := hr₁.le_one_of_hasNoIsolated w
  have hr₂_le := hr₂.le_one_of_hasNoIsolated w
  have hpw : a * r₁ w + b * r₂ w = p w := congrFun hcomb w
  rcases hp.zero_or_one w with hp0 | hp1
  · rw [hp0] at hpw ⊢; nlinarith
  · rw [hp1] at hpw ⊢
    have hcomb1 : a * (1 - r₁ w) + b * (1 - r₂ w) = 0 := by linarith
    nlinarith

/-- On an isolated-free hypergraph `H`, `H` is KS-colourable if and only if `H.probabilisticModels`
admits a deterministic extreme point. -/
theorem isKSColourable_iff_exists_extremePoint_isDeterministic (H : Hypergraph V)
    [H.HasNoIsolated] :
    H.IsKSColourable ↔ ∃ p ∈ H.probabilisticModels.extremePoints ℝ, H.IsDeterministic p :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.mem_extremePoints, hp⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩

/-- Dot-notation characterization of KS colourability via deterministic extreme points. -/
theorem IsKSColourable.iff_exists_extremePoint_isDeterministic (H : Hypergraph V)
    [H.HasNoIsolated] :
    H.IsKSColourable ↔ ∃ p ∈ H.probabilisticModels.extremePoints ℝ, H.IsDeterministic p :=
  isKSColourable_iff_exists_extremePoint_isDeterministic H

/-- Every KS-colourable isolated-free hypergraph admits a deterministic extreme point. -/
theorem IsKSColourable.exists_extremePoint_isDeterministic {H : Hypergraph V} [H.HasNoIsolated]
    (hH : H.IsKSColourable) :
    ∃ p ∈ H.probabilisticModels.extremePoints ℝ, H.IsDeterministic p :=
  (isKSColourable_iff_exists_extremePoint_isDeterministic H).mp hH

/-- In a KS-uncolourable isolated-free hypergraph on a finite ground type `V`, if
`H.probabilisticModels` is nonempty, then it admits a non-deterministic extreme point. -/
theorem IsKSUncolourable.exists_extremePoint_not_isDeterministic [Finite V] {H : Hypergraph V}
    [H.HasNoIsolated] (hun : H.IsKSUncolourable) (hne : H.probabilisticModels.Nonempty) :
    ∃ p ∈ H.probabilisticModels.extremePoints ℝ, ¬ H.IsDeterministic p := by
  have hext_ne : (H.probabilisticModels.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hconv := convexHull_extremePoints_probabilisticModels_eq H
    rw [hemp, convexHull_empty] at hconv
    rcases hne with ⟨p, hp⟩
    rw [← hconv] at hp
    exact hp
  obtain ⟨p, hp⟩ := hext_ne
  exact ⟨p, hp, (isKSUncolourable_iff_forall_not_isDeterministic.mp hun) p⟩

private lemma extreme_of_unique_subscenario_model {H : Hypergraph V} {S : Set V} {p q : V → ℝ}
    (hq : (H.subscenario S).IsProbabilisticModel q)
    (huniq : ∀ q', (H.subscenario S).IsProbabilisticModel q' → q' = q)
    (hext : extendModel S q = p) :
    p ∈ H.probabilisticModels.extremePoints ℝ := by
  have hp_model : H.IsProbabilisticModel p :=
    hext ▸ isProbabilisticModel_extendModel_of_subscenario hq
  refine ⟨hp_model, fun r₁ hr₁ r₂ hr₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hr₁_supp : ∀ w ∉ S, r₁ w = 0 := fun w hw ↦ by
    have hp0 : p w = 0 := by rw [← hext, extendModel_apply_of_notMem hw]
    have hpw : a * r₁ w + b * r₂ w = 0 := by simpa [hp0] using congrFun hcomb w
    have hr₁_nn := hr₁.nonneg w; have hr₂_nn := hr₂.nonneg w; nlinarith
  have hr₁_sub : (H.subscenario S).IsProbabilisticModel r₁ :=
    (isProbabilisticModel_subscenario_iff hr₁_supp).mpr hr₁
  have hq_eq_p : q = p := by
    rw [← hext, extendModel_eq_self_of_isProbabilisticModel_subscenario hq]
  exact (huniq r₁ hr₁_sub).trans hq_eq_p

private lemma subsingleton_support_of_mem_extremePoints {H : Hypergraph V}
    (hH : H.IsContextualityScenario) {p : V → ℝ}
    (hp : p ∈ H.probabilisticModels.extremePoints ℝ) :
    Subsingleton ((H.subscenario {w ∈ V(H) | p w ≠ 0}).probabilisticModels) := by
  have := hH.hasNoIsolated
  have hp_model : H.IsProbabilisticModel p := hp.1
  let S : Set V := {w ∈ V(H) | p w ≠ 0}
  have hS_fin : S.Finite := hH.finite_vertexSet.subset fun _ hw ↦ hw.1
  suffices huniq : ∀ q : V → ℝ, (H.subscenario S).IsProbabilisticModel q → q = p from
    ⟨fun q₁ q₂ ↦ Subtype.ext ((huniq q₁.1 q₁.2).trans (huniq q₂.1 q₂.2).symm)⟩
  intro q hq
  by_cases hS_empty : S = ∅
  · have hq0 : q = 0 := by ext w; exact hq.eq_zero_of_notMem (by simp [hS_empty])
    have hp0 : p = 0 := by
      ext w
      by_cases hwV : w ∈ V(H)
      · by_contra hne
        have : w ∈ S := ⟨hwV, hne⟩
        rwa [hS_empty] at this
      · exact hp_model.eq_zero_of_notMem hwV
    exact hq0.trans hp0.symm
  · have hfin_ne : hS_fin.toFinset.Nonempty := by
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      exact ⟨w, hS_fin.mem_toFinset.mpr hw⟩
    let m : ℝ := hS_fin.toFinset.inf' hfin_ne p
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun w hw ↦
      lt_of_le_of_ne (hp_model.nonneg w) (hS_fin.mem_toFinset.mp hw).2.symm
    let ε : ℝ := m / 2
    have hε_pos : 0 < ε := half_pos hm_pos
    have hq_model : H.IsProbabilisticModel q := isProbabilisticModel_of_subscenario hq
    let r : V → ℝ := fun w ↦ (1 + ε) * p w - ε * q w
    have hr_model : H.IsProbabilisticModel r := by
      refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, fun f hf ↦ ?_⟩
      · by_cases hwS : w ∈ S
        · have hq_le : q w ≤ 1 := hq_model.le_one_of_hasNoIsolated w
          have hp_ge : 2 * ε ≤ p w := by
            dsimp [ε]; linarith [Finset.inf'_le p (hS_fin.mem_toFinset.mpr hwS)]
          have h1 : ε * q w ≤ ε := mul_le_of_le_one_right hε_pos.le hq_le
          have h2 : 0 ≤ ε * p w := mul_nonneg hε_pos.le (hp_model.nonneg w)
          dsimp [r]; linarith
        · have hp_zero : p w = 0 := by
            by_cases hwV : w ∈ V(H)
            · by_contra hne; exact hwS ⟨hwV, hne⟩
            · exact hp_model.eq_zero_of_notMem hwV
          have hq_zero : q w = 0 := hq.eq_zero_of_notMem fun hw' ↦ hwS hw'.2
          dsimp [r]; rw [hp_zero, hq_zero]; norm_num
      · dsimp [r]; rw [hp_model.eq_zero_of_notMem hw, hq_model.eq_zero_of_notMem hw]; norm_num
      · have hf_fin : f.Finite := H.finite_of_mem_edgeSet hH.finite_vertexSet hf
        rw [finsum_mem_eq_finite_toFinset_sum _ hf_fin]
        dsimp [r]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp_model.sum_eq_one hf hf_fin, hq_model.sum_eq_one hf hf_fin]
        ring
    have hseg : p ∈ openSegment ℝ r q := by
      refine ⟨1 / (1 + ε), ε / (1 + ε), by positivity, by positivity, ?_, ?_⟩
      · field_simp [show 1 + ε ≠ 0 by linarith]
      · ext w; dsimp [r]; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    exact (mem_extremePoints.mp hp).2 r hr_model q hq_model hseg |>.2

/-- **AFLS Theorem 2.5.3 (explicit support form)**: in a contextuality scenario `H`, a
probabilistic model `p` is an extreme point of `H.probabilisticModels` if and only if `p` is the
unique probabilistic model on the subscenario induced by its support `{w ∈ V(H) | p w ≠ 0}`. -/
theorem mem_extremePoints_probabilisticModels_iff_subsingleton_support {H : Hypergraph V}
    (hH : H.IsContextualityScenario) {p : V → ℝ} :
    p ∈ H.probabilisticModels.extremePoints ℝ ↔
      H.IsProbabilisticModel p ∧
        Subsingleton ((H.subscenario {w ∈ V(H) | p w ≠ 0}).probabilisticModels) := by
  refine ⟨fun hp ↦ ⟨hp.1, subsingleton_support_of_mem_extremePoints hH hp⟩, fun ⟨hp, hsub⟩ ↦ ?_⟩
  let S : Set V := {w ∈ V(H) | p w ≠ 0}
  have hp_supp : ∀ w ∉ S, p w = 0 := fun w hw ↦ by
    by_cases hwV : w ∈ V(H)
    · by_contra hne; exact hw ⟨hwV, hne⟩
    · exact hp.eq_zero_of_notMem hwV
  have hp_sub : (H.subscenario S).IsProbabilisticModel p :=
    (isProbabilisticModel_subscenario_iff hp_supp).mpr hp
  have huniq : ∀ q', (H.subscenario S).IsProbabilisticModel q' → q' = p := fun q' hq' ↦
    congrArg Subtype.val (hsub.elim ⟨q', hq'⟩ ⟨p, hp_sub⟩)
  exact extreme_of_unique_subscenario_model hp_sub huniq (extendModel_eq_self hp_supp)

/-- **AFLS Theorem 2.5.3**: in a contextuality scenario `H`, `p` is an extreme point of
`H.probabilisticModels` if and only if `p` is a probabilistic model obtained by zero extension
from a subscenario `H.subscenario S` (`S ⊆ V(H)`) that admits a unique probabilistic model. -/
theorem mem_extremePoints_probabilisticModels_iff {H : Hypergraph V}
    (hH : H.IsContextualityScenario) {p : V → ℝ} :
    p ∈ H.probabilisticModels.extremePoints ℝ ↔
      H.IsProbabilisticModel p ∧
        ∃ S ⊆ V(H), ∃ q : V → ℝ,
          (H.subscenario S).probabilisticModels = {q} ∧ extendModel S q = p := by
  constructor
  · intro hp
    have hsub := (mem_extremePoints_probabilisticModels_iff_subsingleton_support hH).mp hp
    let S : Set V := {w ∈ V(H) | p w ≠ 0}
    have hp_supp : ∀ w ∉ S, p w = 0 := fun w hw ↦ by
      by_cases hwV : w ∈ V(H)
      · by_contra hne; exact hw ⟨hwV, hne⟩
      · exact hp.1.eq_zero_of_notMem hwV
    have hp_sub : (H.subscenario S).IsProbabilisticModel p :=
      (isProbabilisticModel_subscenario_iff hp_supp).mpr hp.1
    refine ⟨hp.1, S, fun _ hw ↦ hw.1, p, ?_, extendModel_eq_self hp_supp⟩
    ext q'
    simp only [mem_probabilisticModels_iff, Set.mem_singleton_iff]
    exact ⟨fun hq' ↦ congrArg Subtype.val (hsub.2.elim ⟨q', hq'⟩ ⟨p, hp_sub⟩),
      fun hq' ↦ hq' ▸ hp_sub⟩
  · rintro ⟨_, S, _, q, hset, hext⟩
    have hq_mem : (H.subscenario S).IsProbabilisticModel q := by
      change q ∈ (H.subscenario S).probabilisticModels; rw [hset]; rfl
    have huniq : ∀ q', (H.subscenario S).IsProbabilisticModel q' → q' = q := fun q' hq' ↦ by
      change q' ∈ (H.subscenario S).probabilisticModels at hq'
      rwa [hset, Set.mem_singleton_iff] at hq'
    exact extreme_of_unique_subscenario_model hq_mem huniq hext

end PolytopeGeometry

/-! ### Section 4: Hypercycles and Parity Colourability Dichotomy -/

section Hypercycles

variable {V : Type*}

/-- The canonical `n`-cycle hypergraph on `Fin n`, with vertex set `Set.univ` and hyperedges
`{i, i + 1}` (with successor taken modulo `n`). -/
def cycleHypergraph (n : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet :=
    {e | ∃ i : Fin n, e = ({i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩} : Set (Fin n))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `cycleHypergraph n` is `Set.univ`. -/
@[simp]
theorem cycleHypergraph_vertexSet (n : ℕ) : V(cycleHypergraph n) = Set.univ := by rfl

private lemma fin_succ_mod_eq {n : ℕ} [NeZero n] (i : Fin n) :
    (⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i + 1 := by
  ext; simp [Fin.add_def]

private lemma fin_succ_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using h.symm
  have hval := congrArg Fin.val h1
  rw [Fin.val_one' n, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- The hyperedge set of `cycleHypergraph n` for `[NeZero n]` consists of `{i, i + 1}` for
`i : Fin n`. -/
theorem cycleHypergraph_edgeSet (n : ℕ) [NeZero n] :
    E(cycleHypergraph n) = {e | ∃ i : Fin n, e = ({i, i + 1} : Set (Fin n))} := by
  ext e; simp [cycleHypergraph, fin_succ_mod_eq]

/-- Membership characterization for `E(cycleHypergraph n)` when `[NeZero n]`. -/
@[simp, grind =]
theorem mem_cycleHypergraph_edgeSet_iff {n : ℕ} [NeZero n] {e : Set (Fin n)} :
    e ∈ E(cycleHypergraph n) ↔ ∃ i : Fin n, e = ({i, i + 1} : Set (Fin n)) := by
  rw [cycleHypergraph_edgeSet]; rfl

/-- `cycleHypergraph 0` is the empty hypergraph `⊥`. -/
@[simp]
theorem cycleHypergraph_zero : cycleHypergraph 0 = ⊥ := by
  ext x
  · exact x.elim0
  · simp [cycleHypergraph]

/-- `cycleHypergraph n` has nonempty hyperedges for every `n : ℕ`. -/
theorem hasNonemptyEdges_cycleHypergraph (n : ℕ) : (cycleHypergraph n).HasNonemptyEdges := by
  rintro _ ⟨i, rfl⟩; exact ⟨i, by simp⟩

/-- `cycleHypergraph n` has no isolated vertices for every `n : ℕ`. -/
theorem hasNoIsolated_cycleHypergraph (n : ℕ) : (cycleHypergraph n).HasNoIsolated := by
  rw [hasNoIsolated_iff_forall_not_isIsolated]
  intro i _ hiso
  exact hiso {i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩} ⟨i, rfl⟩ (by simp)

/-- `cycleHypergraph n` is a contextuality scenario for every `n : ℕ`. -/
theorem isContextualityScenario_cycleHypergraph (n : ℕ) :
    (cycleHypergraph n).IsContextualityScenario :=
  ⟨Set.toFinite _, hasNonemptyEdges_cycleHypergraph n, hasNoIsolated_cycleHypergraph n⟩

/-- When `2 ≤ n`, `cycleHypergraph n` is `2`-uniform. -/
theorem isUniform_cycleHypergraph {n : ℕ} (hn : 2 ≤ n) : (cycleHypergraph n).IsUniform 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [isUniform_def]
  rintro _ he
  rcases mem_cycleHypergraph_edgeSet_iff.mp he with ⟨i, rfl⟩
  exact ⟨Set.toFinite _, Set.ncard_pair (fin_succ_ne_self hn i)⟩

/-- The primal graph of `cycleHypergraph n` coincides with `SimpleGraph.cycleGraph n` for every
`n : ℕ`. -/
theorem primalGraph_cycleHypergraph (n : ℕ) :
    (cycleHypergraph n).primalGraph = SimpleGraph.cycleGraph n := by
  match n with
  | 0 => ext u; exact u.elim0
  | 1 => ext u v; have huv : u = v := Subsingleton.elim u v; subst huv; simp
  | m + 2 =>
    ext u v
    simp only [primalGraph_adj, Adj, mem_cycleHypergraph_edgeSet_iff, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro ⟨hne, -, ⟨i, rfl⟩, hu, hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · right; simp
      · left; simp
      · exact (hne rfl).elim
    · rintro (h | h)
      · have huv : u = v + 1 := sub_eq_iff_eq_add'.mp h
        refine ⟨fun heq ↦ fin_succ_ne_self (by omega) v (heq.symm.trans huv),
          ⟨{v, v + 1}, ⟨v, rfl⟩, by simp [huv], by simp⟩⟩
      · have hvu : v = u + 1 := sub_eq_iff_eq_add'.mp h
        refine ⟨fun heq ↦ fin_succ_ne_self (by omega) u (heq.trans hvu),
          ⟨{u, u + 1}, ⟨u, rfl⟩, by simp, by simp [hvu]⟩⟩

/-- When `2 ≤ n`, `p : Fin n → ℝ` is a probabilistic model on `cycleHypergraph n` if and only if
`0 ≤ p i` and `p i + p (i + 1) = 1` for all `i : Fin n`. -/
theorem isProbabilisticModel_cycleHypergraph_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (p : Fin n → ℝ) :
    (cycleHypergraph n).IsProbabilisticModel p ↔
      (∀ i, 0 ≤ p i) ∧ ∀ i : Fin n, p i + p (i + 1) = 1 := by
  simp only [isProbabilisticModel_iff, cycleHypergraph_vertexSet, Set.mem_univ,
    not_true_eq_false, false_implies, implies_true, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h e he ↦ ?_⟩
  · have hi := h {i, i + 1} (mem_cycleHypergraph_edgeSet_iff.mpr ⟨i, rfl⟩)
    rwa [finsum_mem_pair (fin_succ_ne_self hn i)] at hi
  · rcases mem_cycleHypergraph_edgeSet_iff.mp he with ⟨i, rfl⟩
    rw [finsum_mem_pair (fin_succ_ne_self hn i)]
    exact h i

private lemma fin_add_one_add_one {n : ℕ} [NeZero n] (i : Fin n) : i + 1 + 1 = i + 2 := by
  ext
  simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- When `3 ≤ n` and `n` is odd, the constant `1 / 2` function is the unique probabilistic model on
`cycleHypergraph n`. -/
theorem unique_probabilisticModel_cycleHypergraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∀ p : Fin n → ℝ, (cycleHypergraph n).IsProbabilisticModel p ↔ ∀ i, p i = 1 / 2 := by
  have : NeZero n := ⟨by omega⟩
  intro p
  rw [isProbabilisticModel_cycleHypergraph_iff (by omega) p]
  constructor
  · rintro ⟨_, hadd⟩
    have hstep2 : ∀ i : Fin n, p (i + 2) = p i := fun i ↦ by
      have h1 := hadd i; have h2 := hadd (i + 1)
      rw [fin_add_one_add_one] at h2; linarith
    let f : ℕ → Fin n := fun j ↦ ⟨j % n, Nat.mod_lt _ (by omega)⟩
    have hf0 : f 0 = 0 := by ext; simp [f]
    have hf_succ : ∀ j : ℕ, f (j + 1) = f j + 1 := fun j ↦ by
      ext; simp [f, Fin.add_def, Nat.add_mod]
    have hf2k : ∀ k : ℕ, p (f (2 * k)) = p 0 := fun k ↦ by
      induction k with
      | zero => simp [hf0]
      | succ k ih =>
        have h2 : f (2 * (k + 1)) = f (2 * k) + 2 := by
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, hf_succ, hf_succ, fin_add_one_add_one]
        rw [h2, hstep2, ih]
    rcases hodd with ⟨k, hk⟩
    have hlast : f (2 * k) + 1 = 0 := by rw [← hf_succ, ← hk]; ext; simp [f]
    have hp0 : p 0 = 1 / 2 := by
      have h := hadd (f (2 * k)); rw [hf2k k, hlast] at h; linarith
    have hfin : ∀ j : ℕ, (hj : j < n) → p ⟨j, hj⟩ = 1 / 2 := fun j ↦ by
      induction j with
      | zero => intro _; exact hp0
      | succ j ih =>
        intro hj
        have hj' : j < n := Nat.lt_of_succ_lt hj
        have haddj := hadd ⟨j, hj'⟩
        have hsucc : (⟨j, hj'⟩ : Fin n) + 1 = ⟨j + 1, hj⟩ := by
          ext; simp [Fin.add_def, Nat.mod_eq_of_lt hj]
        rw [hsucc, ih hj'] at haddj; linarith
    exact fun i ↦ hfin i.1 i.2
  · exact fun hp ↦ ⟨fun i ↦ by rw [hp]; norm_num, fun i ↦ by rw [hp, hp]; norm_num⟩

/-- Every odd hypercycle `cycleHypergraph n` (`3 ≤ n`) is KS-uncolourable. -/
theorem isKSUncolourable_cycleHypergraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleHypergraph n).IsKSUncolourable := by
  have : NeZero n := ⟨by omega⟩
  rw [isKSUncolourable_iff_forall_not_isDeterministic]
  intro p hp
  have hp_half := (unique_probabilisticModel_cycleHypergraph_of_odd hn hodd p).mp
    hp.isProbabilisticModel 0
  rcases hp.zero_or_one 0 with h0 | h1 <;> linarith

/-- Every even hypercycle `cycleHypergraph n` (`Even n`) is KS-colourable. -/
theorem isKSColourable_cycleHypergraph_of_even {n : ℕ} (heven : Even n) :
    (cycleHypergraph n).IsKSColourable := by
  rcases n with _ | _ | m
  · refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun e he ↦ ?_⟩, fun i ↦ i.elim0⟩
    simp at he
  · exact absurd heven (by decide)
  · let p : Fin (m + 2) → ℝ := fun i ↦ if Even i.1 then 1 else 0
    refine ⟨p, ?_, fun i ↦ ?_⟩
    · rw [isProbabilisticModel_cycleHypergraph_iff (by omega) p]
      refine ⟨fun i ↦ by dsimp [p]; split_ifs <;> norm_num, fun i ↦ ?_⟩
      have hdvd : 2 ∣ m + 2 := even_iff_two_dvd.mp heven
      have heven_succ : Even (i + 1).1 ↔ ¬ Even i.1 := by
        have hval : (i + 1).1 = (i.1 + 1) % (m + 2) := by simp [Fin.add_def]
        rw [hval, Nat.even_iff, Nat.mod_mod_of_dvd _ hdvd, ← Nat.even_iff, Nat.even_add_one]
      dsimp [p]
      by_cases hi : Even i.1
      · have his : ¬ Even (i + 1).1 := mt heven_succ.mp (not_not.mpr hi)
        simp [hi, his]
      · have his : Even (i + 1).1 := heven_succ.mpr hi
        simp [hi, his]
    · dsimp [p]; split_ifs <;> simp

/-- A hypergraph `H : Hypergraph V` is a *hypercycle graph* of length `n` if it is isomorphic to
`cycleHypergraph n`. -/
def IsHypercycleGraph (H : Hypergraph V) (n : ℕ) : Prop :=
  Nonempty (H.Iso (cycleHypergraph n))

/-- Definitional unfolding of `Hypergraph.IsHypercycleGraph`. -/
theorem isHypercycleGraph_def (H : Hypergraph V) (n : ℕ) :
    H.IsHypercycleGraph n = Nonempty (H.Iso (cycleHypergraph n)) := by rfl

/-- Characterization of `Hypergraph.IsHypercycleGraph`. -/
@[simp, grind =]
theorem isHypercycleGraph_iff {H : Hypergraph V} {n : ℕ} :
    H.IsHypercycleGraph n ↔ Nonempty (H.Iso (cycleHypergraph n)) := Iff.rfl

/-- Every hypercycle graph is a contextuality scenario. -/
theorem IsHypercycleGraph.isContextualityScenario {H : Hypergraph V} {n : ℕ}
    (hcyc : H.IsHypercycleGraph n) : H.IsContextualityScenario := by
  obtain ⟨φ⟩ := hcyc
  exact φ.symm.isContextualityScenario (isContextualityScenario_cycleHypergraph n)

/-- Every odd hypercycle graph (`3 ≤ n`) is KS-uncolourable. -/
theorem IsHypercycleGraph.isKSUncolourable_of_odd {H : Hypergraph V} {n : ℕ}
    (hcyc : H.IsHypercycleGraph n) (hn : 3 ≤ n) (hodd : Odd n) : H.IsKSUncolourable := by
  obtain ⟨φ⟩ := hcyc
  exact φ.isKSUncolourable_iff.mpr (isKSUncolourable_cycleHypergraph_of_odd hn hodd)

/-- Every even hypercycle graph is KS-colourable. -/
theorem IsHypercycleGraph.isKSColourable_of_even {H : Hypergraph V} {n : ℕ}
    (hcyc : H.IsHypercycleGraph n) (heven : Even n) : H.IsKSColourable := by
  obtain ⟨φ⟩ := hcyc
  exact φ.isKSColourable_iff.mpr (isKSColourable_cycleHypergraph_of_even heven)

/-- An injective map `w : Fin n ↪ V` (`3 ≤ n`) defines an *induced hypercycle subscenario* in `H`
if its range lies in `V(H)`, consecutive pairs `{w i, w (i + 1)}` lie in hyperedges of `H`, and
every subset `S ⊆ Set.range w` of cardinality `≥ 2` contained in a hyperedge of `H` is a
consecutive pair `{w i, w (i + 1)}`. -/
def IsHypercycleSub (H : Hypergraph V) {n : ℕ} (hn : 3 ≤ n) (w : Fin n ↪ V) : Prop :=
  have : NeZero n := ⟨by omega⟩
  Set.range w ⊆ V(H) ∧
    (∀ i : Fin n, ∃ f ∈ E(H), ({w i, w (i + 1)} : Set V) ⊆ f) ∧
    ∀ S : Set V, S ⊆ Set.range w → 2 ≤ S.ncard → (∃ f ∈ E(H), S ⊆ f) →
      ∃ i : Fin n, S = {w i, w (i + 1)}

/-- Definitional unfolding of `Hypergraph.IsHypercycleSub`. -/
theorem isHypercycleSub_def (H : Hypergraph V) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n ↪ V) :
    H.IsHypercycleSub hn w =
      (Set.range w ⊆ V(H) ∧
        (∀ i : Fin n, ∃ f ∈ E(H), ({w i, w (i + 1)} : Set V) ⊆ f) ∧
        ∀ S : Set V, S ⊆ Set.range w → 2 ≤ S.ncard → (∃ f ∈ E(H), S ⊆ f) →
          ∃ i : Fin n, S = {w i, w (i + 1)}) := by rfl

/-- Characterization of `Hypergraph.IsHypercycleSub`. -/
@[simp, grind =]
theorem isHypercycleSub_iff {H : Hypergraph V} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {w : Fin n ↪ V} :
    H.IsHypercycleSub hn w ↔
      Set.range w ⊆ V(H) ∧
        (∀ i : Fin n, ∃ f ∈ E(H), ({w i, w (i + 1)} : Set V) ⊆ f) ∧
        ∀ S : Set V, S ⊆ Set.range w → 2 ≤ S.ncard → (∃ f ∈ E(H), S ⊆ f) →
          ∃ i : Fin n, S = {w i, w (i + 1)} := Iff.rfl

/-- `cycleHypergraph n` (`3 ≤ n`) is an induced hypercycle subscenario of itself via
`Function.Embedding.refl (Fin n)`. -/
theorem IsHypercycleSub.cycleHypergraph_self {n : ℕ} (hn : 3 ≤ n) :
    (cycleHypergraph n).IsHypercycleSub hn (Function.Embedding.refl (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  rw [isHypercycleSub_iff]
  refine ⟨Set.subset_univ _, fun i ↦ ⟨{i, i + 1}, mem_cycleHypergraph_edgeSet_iff.mpr ⟨i, rfl⟩,
    Set.Subset.rfl⟩, fun S _ hcard ⟨f, hf, hSf⟩ ↦ ?_⟩
  rcases mem_cycleHypergraph_edgeSet_iff.mp hf with ⟨i, rfl⟩
  have hle : ({i, i + 1} : Set (Fin n)).ncard ≤ S.ncard := by
    rw [Set.ncard_pair (fin_succ_ne_self (by omega) i)]
    exact hcard
  exact ⟨i, Set.eq_of_subset_of_ncard_le hSf hle (Set.toFinite _)⟩

/-- An induced hypercycle subscenario `w : Fin n ↪ V` induces `SimpleGraph.cycleGraph n` inside
`H.primalGraph`. -/
theorem IsHypercycleSub.primalGraph_adj_iff {H : Hypergraph V} {n : ℕ} {hn : 3 ≤ n}
    {w : Fin n ↪ V} (hw : H.IsHypercycleSub hn w) (i j : Fin n) :
    H.primalGraph.Adj (w i) (w j) ↔ (SimpleGraph.cycleGraph n).Adj i j := by
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [isHypercycleSub_iff] at hw
    simp only [primalGraph_adj, Adj, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro ⟨hne, f, hf, hi, hj⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg w h)
      have hSsub : ({w i, w j} : Set V) ⊆ Set.range w := by
        rintro _ (rfl | rfl) <;> exact Set.mem_range_self _
      have hScard : 2 ≤ ({w i, w j} : Set V).ncard := by rw [Set.ncard_pair hne]
      have hSf : ({w i, w j} : Set V) ⊆ f := by
        rintro _ (rfl | rfl) <;> assumption
      obtain ⟨k, hk⟩ := hw.2.2 {w i, w j} hSsub hScard ⟨f, hf, hSf⟩
      have hi_mem : w i ∈ ({w k, w (k + 1)} : Set V) := hk ▸ Set.mem_insert (w i) _
      have hj_mem : w j ∈ ({w k, w (k + 1)} : Set V) := hk ▸ Set.mem_insert_of_mem _ rfl
      rcases hi_mem with hik | hik <;> rcases hj_mem with hjk | hjk
      · exact (hij (w.injective (hik.trans hjk.symm))).elim
      · right; rw [w.injective hik, w.injective hjk]; exact add_sub_cancel_left k 1
      · left; rw [w.injective hik, w.injective hjk]; exact add_sub_cancel_left k 1
      · exact (hij (w.injective (hik.trans hjk.symm))).elim
    · rintro (h | h)
      · have hi : i = j + 1 := sub_eq_iff_eq_add'.mp h
        obtain ⟨f, hf, hsub⟩ := hw.2.1 j
        refine ⟨w.injective.ne (hi ▸ (fin_succ_ne_self (by omega) j).symm),
          f, hf, hsub (by simp [hi]), hsub (by simp)⟩
      · have hj : j = i + 1 := sub_eq_iff_eq_add'.mp h
        obtain ⟨f, hf, hsub⟩ := hw.2.1 i
        refine ⟨w.injective.ne (hj ▸ fin_succ_ne_self (by omega) i),
          f, hf, hsub (by simp), hsub (by simp [hj])⟩

/-- Along any induced hypercycle subscenario `w : Fin n ↪ V`, every probabilistic model `p` on
`H` satisfies `∑ i, p (w i) ≤ n / 2`. -/
theorem IsHypercycleSub.sum_le_half_card {H : Hypergraph V} {n : ℕ} {hn : 3 ≤ n}
    {w : Fin n ↪ V} (hw : H.IsHypercycleSub hn w) {p : V → ℝ}
    (hp : H.IsProbabilisticModel p) :
    ∑ i : Fin n, p (w i) ≤ (n : ℝ) / 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [isHypercycleSub_iff] at hw
  have hpair : ∀ i : Fin n, p (w i) + p (w (i + 1)) ≤ 1 := by
    intro i
    obtain ⟨f, hf, hsub⟩ := hw.2.1 i
    have hsum : (∑ᶠ u ∈ f, p u) = 1 := hp.finsum_eq_one hf
    have hsupp : (Function.support (f.indicator p)).Finite := by
      apply hasFiniteSupport_of_finsum_eq_one (R := ℝ)
      rw [← finsum_mem_def]
      exact hsum
    have hwi_f : w i ∈ f := hsub (Set.mem_insert _ _)
    have hws_f : w (i + 1) ∈ f := hsub (Set.mem_insert_of_mem _ rfl)
    have hle1 : ∀ u ∈ f, p u ≤ 1 := fun u hu ↦ by
      have h := single_le_finsum u hsupp fun v ↦ Set.indicator_apply_nonneg fun _ ↦ hp.nonneg v
      rwa [Set.indicator_of_mem hu, ← finsum_mem_def, hsum] at h
    by_cases h1 : p (w i) = 0
    · rw [h1, zero_add]; exact hle1 _ hws_f
    · by_cases h2 : p (w (i + 1)) = 0
      · rw [h2, add_zero]; exact hle1 _ hwi_f
      · have hm1 : w i ∈ hsupp.toFinset := by
          rw [hsupp.mem_toFinset, Function.mem_support, Set.indicator_of_mem hwi_f]
          exact h1
        have hm2 : w (i + 1) ∈ hsupp.toFinset := by
          rw [hsupp.mem_toFinset, Function.mem_support, Set.indicator_of_mem hws_f]
          exact h2
        have hne : w i ≠ w (i + 1) := w.injective.ne (fin_succ_ne_self (by omega) i)
        have hadd := Finset.add_le_sum (f := f.indicator p)
          (fun u _ ↦ Set.indicator_apply_nonneg fun _ ↦ hp.nonneg u) hm1 hm2 hne
        rw [Set.indicator_of_mem hwi_f, Set.indicator_of_mem hws_f, ← finsum_eq_sum _ hsupp,
          ← finsum_mem_def, hsum] at hadd
        exact hadd
  have hshift : ∑ i : Fin n, p (w (i + 1)) = ∑ i : Fin n, p (w i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i ↦ p (w i)
  have hsum_le : ∑ i : Fin n, (p (w i) + p (w (i + 1))) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, (p (w i) + p (w (i + 1)))
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hpair i
      _ = (n : ℝ) := by simp
  rw [Finset.sum_add_distrib, hshift] at hsum_le
  linarith

/-- Along an odd induced hypercycle subscenario `w : Fin n ↪ V`, every deterministic model `p`
on `H` satisfies `∑ i, p (w i) ≤ (n - 1) / 2`. -/
theorem IsHypercycleSub.sum_le_div_two_of_isDeterministic_of_odd {H : Hypergraph V} {n : ℕ}
    {hn : 3 ≤ n} {w : Fin n ↪ V} (hw : H.IsHypercycleSub hn w) (hodd : Odd n)
    {p : V → ℝ} (hp : H.IsDeterministic p) :
    ∑ i : Fin n, p (w i) ≤ ((n : ℝ) - 1) / 2 := by
  let c : Fin n → ℕ := fun i ↦ by classical exact if p (w i) = 1 then 1 else 0
  have hc : ∀ i : Fin n, p (w i) = (c i : ℝ) := fun i ↦ by
    rcases hp.zero_or_one (w i) with h0 | h1
    · dsimp [c]; simp [h0]
    · dsimp [c]; simp [h1]
  have hsum_eq : ∑ i : Fin n, p (w i) = ((∑ i : Fin n, c i : ℕ) : ℝ) := by
    simp only [hc, Nat.cast_sum]
  have hle_real := hw.sum_le_half_card hp.isProbabilisticModel
  rw [hsum_eq] at hle_real
  have hle_nat : 2 * ∑ i : Fin n, c i ≤ n := by
    exact_mod_cast (by linarith : (2 : ℝ) * ((∑ i : Fin n, c i : ℕ) : ℝ) ≤ (n : ℝ))
  rcases hodd with ⟨k, hk⟩
  have hk_le : ∑ i : Fin n, c i ≤ k := by omega
  have hk_real : ((∑ i : Fin n, c i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_le
  have hn_real : (n : ℝ) = 2 * (k : ℝ) + 1 := by rw [hk]; push_cast; ring
  rw [hsum_eq, hn_real]
  linarith

end Hypercycles

/-! ### Section 5: Kochen–Specker Sets and Born-Rule Quantum Realizations -/

section KSSets

variable {V m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- A matrix family `P : V → Matrix m m 𝕜` is a *Kochen–Specker (KS) set* on `H` if each `P w`
(`w ∈ V(H)`) is a rank-`1` orthogonal projector, each hyperedge sums (`∑ᶠ`) to the identity
matrix `1`, and distinct vertices within the same hyperedge have orthogonal projectors. -/
def IsKSSet (H : Hypergraph V) (P : V → Matrix m m 𝕜) : Prop :=
  (∀ w ∈ V(H), (P w).IsHermitian ∧ P w * P w = P w ∧ (P w).trace = 1) ∧
    (∀ f ∈ E(H), (∑ᶠ w ∈ f, P w) = 1) ∧
    (∀ f ∈ E(H), ∀ w ∈ f, ∀ w' ∈ f, w ≠ w' → P w * P w' = 0)

/-- Definitional unfolding of `Hypergraph.IsKSSet`. -/
theorem isKSSet_def (H : Hypergraph V) (P : V → Matrix m m 𝕜) :
    H.IsKSSet P =
      ((∀ w ∈ V(H), (P w).IsHermitian ∧ P w * P w = P w ∧ (P w).trace = 1) ∧
        (∀ f ∈ E(H), (∑ᶠ w ∈ f, P w) = 1) ∧
        (∀ f ∈ E(H), ∀ w ∈ f, ∀ w' ∈ f, w ≠ w' → P w * P w' = 0)) := by rfl

/-- Characterization of `Hypergraph.IsKSSet`. -/
@[simp, grind =]
theorem isKSSet_iff {H : Hypergraph V} {P : V → Matrix m m 𝕜} :
    H.IsKSSet P ↔
      (∀ w ∈ V(H), (P w).IsHermitian ∧ P w * P w = P w ∧ (P w).trace = 1) ∧
        (∀ f ∈ E(H), (∑ᶠ w ∈ f, P w) = 1) ∧
        (∀ f ∈ E(H), ∀ w ∈ f, ∀ w' ∈ f, w ≠ w' → P w * P w' = 0) := Iff.rfl

/-- Every projector `P w` (`w ∈ V(H)`) in a KS set is Hermitian. -/
theorem IsKSSet.isHermitian {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {w : V} (hw : w ∈ V(H)) : (P w).IsHermitian :=
  (hP.1 w hw).1

/-- Every projector `P w` (`w ∈ V(H)`) in a KS set is idempotent. -/
theorem IsKSSet.mul_self {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {w : V} (hw : w ∈ V(H)) : P w * P w = P w :=
  (hP.1 w hw).2.1

/-- Every projector `P w` (`w ∈ V(H)`) in a KS set has trace `1`. -/
theorem IsKSSet.trace_eq_one {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {w : V} (hw : w ∈ V(H)) : (P w).trace = 1 :=
  (hP.1 w hw).2.2

/-- Every projector `P w` (`w ∈ V(H)`) in a KS set is positive semidefinite. -/
theorem IsKSSet.posSemidef {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {w : V} (hw : w ∈ V(H)) : (P w).PosSemidef := by
  have heq : P w = (P w)ᴴ * P w := by
    rw [(hP.isHermitian hw).eq, hP.mul_self hw]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (P w)

/-- Projectors in a KS set sum (`∑ᶠ`) to `1` over every hyperedge `f ∈ E(H)`. -/
theorem IsKSSet.finsum_eq_one {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {f : Set V} (hf : f ∈ E(H)) : (∑ᶠ w ∈ f, P w) = 1 :=
  hP.2.1 f hf

/-- Distinct vertices in the same hyperedge of a KS set have orthogonal projectors. -/
theorem IsKSSet.mul_eq_zero {H : Hypergraph V} {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P)
    {f : Set V} (hf : f ∈ E(H)) {w w' : V} (hw : w ∈ f) (hw' : w' ∈ f) (hne : w ≠ w') :
    P w * P w' = 0 :=
  hP.2.2 f hf w hw w' hw' hne

/-- **Born-rule probabilistic model from a KS set**: if `H` is a contextuality scenario, `P` is a
KS set on `H`, and `ρ` is a density matrix, then `w ↦ if w ∈ V(H) then RCLike.re (ρ * P w).trace
else 0` is a probabilistic model on `H`. -/
theorem probabilisticModelOfKSSet {H : Hypergraph V} (hH : H.IsContextualityScenario)
    {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    H.IsProbabilisticModel
      (fun w ↦ by classical exact if w ∈ V(H) then RCLike.re (ρ * P w).trace else 0) := by
  classical
  refine ⟨fun w ↦ ?_, fun w hw ↦ by simp [hw], fun f hf ↦ ?_⟩
  · dsimp only
    by_cases hw : w ∈ V(H)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      have hinner := Matrix.PosSemidef.re_frobenius_inner_nonneg hρ.posSemidef (hP.posSemidef hw)
      rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ.isHermitian.eq] at hinner
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
  · have hf_fin : f.Finite := H.finite_of_mem_edgeSet hH.finite_vertexSet hf
    rw [finsum_mem_eq_finite_toFinset_sum _ hf_fin]
    have hcongr :
        ∑ w ∈ hf_fin.toFinset, (if w ∈ V(H) then RCLike.re (ρ * P w).trace else 0) =
          ∑ w ∈ hf_fin.toFinset, RCLike.reLm (K := 𝕜) (ρ * P w).trace := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwV : w ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hf (hf_fin.mem_toFinset.mp hw)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hwV h, RCLike.reLm_coe]
    have hPsum : ∑ w ∈ hf_fin.toFinset, P w = 1 := by
      rw [← finsum_mem_eq_finite_toFinset_sum P hf_fin]
      exact hP.finsum_eq_one hf
    rw [hcongr, ← map_sum (RCLike.reLm (K := 𝕜)), ← Matrix.trace_sum, ← Finset.mul_sum, hPsum,
      mul_one, RCLike.reLm_coe]
    exact hρ.re_trace

/-- Any KS set on a contextuality scenario `H` in a nonempty finite-dimensional space guarantees
that `H.probabilisticModels` is nonempty. -/
theorem IsKSSet.probabilisticModels_nonempty {H : Hypergraph V} (hH : H.IsContextualityScenario)
    [Nonempty m] {P : V → Matrix m m 𝕜} (hP : H.IsKSSet P) :
    H.probabilisticModels.Nonempty :=
  ⟨_, probabilisticModelOfKSSet hH hP (Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := 𝕜) (m := m))⟩

end KSSets

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive AFLS and KS-uncolourability witness on `cycleHypergraph 3`: `cycleHypergraph 3` is a
KS-uncolourable contextuality scenario, and `fun _ ↦ 1 / 2` is an extreme point of its
probabilistic-model polytope realizing the unique-subscenario AFLS condition on
`V(cycleHypergraph 3)`. -/
theorem cycleHypergraph_three_witness :
    (cycleHypergraph 3).IsContextualityScenario ∧
      (cycleHypergraph 3).IsKSUncolourable ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
        (cycleHypergraph 3).probabilisticModels.extremePoints ℝ ∧
      ((cycleHypergraph 3).IsProbabilisticModel (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∧
        ∃ S ⊆ V(cycleHypergraph 3), ∃ q : Fin 3 → ℝ,
          ((cycleHypergraph 3).subscenario S).probabilisticModels = {q} ∧
          extendModel S q = fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
  have hscen : (cycleHypergraph 3).IsContextualityScenario :=
    isContextualityScenario_cycleHypergraph 3
  have hun : (cycleHypergraph 3).IsKSUncolourable :=
    isKSUncolourable_cycleHypergraph_of_odd (by omega) (by decide)
  have huniq :
      ∀ p : Fin 3 → ℝ, (cycleHypergraph 3).IsProbabilisticModel p ↔ p = fun _ ↦ (1 / 2 : ℝ) := by
    intro p
    rw [unique_probabilisticModel_cycleHypergraph_of_odd (by omega) (by decide) p, funext_iff]
  have hp : (cycleHypergraph 3).IsProbabilisticModel (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) :=
    (huniq _).mpr rfl
  have hsub_eq :
      ((cycleHypergraph 3).subscenario V(cycleHypergraph 3)).probabilisticModels =
        {fun _ : Fin 3 ↦ (1 / 2 : ℝ)} := by
    rw [cycleHypergraph_vertexSet, subscenario_univ]
    ext p
    rw [mem_probabilisticModels_iff, Set.mem_singleton_iff, huniq p]
  have hext_eq : extendModel V(cycleHypergraph 3) (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) =
      fun _ : Fin 3 ↦ (1 / 2 : ℝ) := by
    rw [cycleHypergraph_vertexSet]
    exact extendModel_eq_self fun _ hw ↦ (hw (Set.mem_univ _)).elim
  have hrhs :
      (cycleHypergraph 3).IsProbabilisticModel (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∧
        ∃ S ⊆ V(cycleHypergraph 3), ∃ q : Fin 3 → ℝ,
          ((cycleHypergraph 3).subscenario S).probabilisticModels = {q} ∧
          extendModel S q = fun _ : Fin 3 ↦ (1 / 2 : ℝ) :=
    ⟨hp, V(cycleHypergraph 3), Set.Subset.rfl, fun _ ↦ (1 / 2 : ℝ), hsub_eq, hext_eq⟩
  exact ⟨hscen, hun, (mem_extremePoints_probabilisticModels_iff hscen).mpr hrhs, hrhs⟩

/-- `cycleHypergraph 3` admits no Kochen–Specker set over `Matrix m m 𝕜` for any finite `m`. -/
theorem not_isKSSet_cycleHypergraph_three {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    (P : Fin 3 → Matrix m m 𝕜) : ¬ (cycleHypergraph 3).IsKSSet P := by
  intro hP
  have hedge : ∀ i : Fin 3, P i + P (i + 1) = 1 := fun i ↦ by
    have hsum := hP.finsum_eq_one (mem_cycleHypergraph_edgeSet_iff.mpr ⟨i, rfl⟩)
    rwa [finsum_mem_pair (fin_succ_ne_self (by omega) i)] at hsum
  have h01 : P 0 + P 1 = 1 := by simpa using hedge 0
  have h12 : P 1 + P 2 = 1 := by simpa using hedge 1
  have h20 : P 2 + P 0 = 1 := by simpa using hedge 2
  have hdouble : P 0 + P 0 = 1 := by
    have hcalc : (P 0 + P 1) + (P 2 + P 0) - (P 1 + P 2) = P 0 + P 0 := by abel
    rw [h01, h20, h12, add_sub_cancel_right] at hcalc
    exact hcalc.symm
  have hmul : (P 0 + P 0) * P 0 = 1 * P 0 := congrArg (· * P 0) hdouble
  rw [add_mul, one_mul, hP.mul_self (Set.mem_univ 0)] at hmul
  have hzero : P 0 = 0 := by simpa using congrArg (· - P 0) hmul
  have htr : (0 : Matrix m m 𝕜).trace = (1 : 𝕜) := by
    rw [← hzero, hP.trace_eq_one (Set.mem_univ 0)]
  rw [Matrix.trace_zero] at htr
  exact zero_ne_one htr

/-- Sharpness witness on `cycleHypergraph 4`: `cycleHypergraph 4` is a KS-colourable contextuality
scenario and `fun _ ↦ 1 / 2` is a probabilistic model that is not an extreme point of
`(cycleHypergraph 4).probabilisticModels`. -/
theorem cycleHypergraph_four_witness :
    (cycleHypergraph 4).IsContextualityScenario ∧
      (cycleHypergraph 4).IsKSColourable ∧
      (cycleHypergraph 4).IsProbabilisticModel (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) ∧
      (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) ∉ (cycleHypergraph 4).probabilisticModels.extremePoints ℝ := by
  have hscen : (cycleHypergraph 4).IsContextualityScenario :=
    isContextualityScenario_cycleHypergraph 4
  have hcol : (cycleHypergraph 4).IsKSColourable :=
    isKSColourable_cycleHypergraph_of_even (by decide)
  have hp : (cycleHypergraph 4).IsProbabilisticModel (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) :=
    (isProbabilisticModel_cycleHypergraph_iff (by decide) _).mpr
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  refine ⟨hscen, hcol, hp, fun hext ↦ ?_⟩
  let r₁ : Fin 4 → ℝ := ![1, 0, 1, 0]
  let r₂ : Fin 4 → ℝ := ![0, 1, 0, 1]
  have hr₁ : (cycleHypergraph 4).IsProbabilisticModel r₁ := by
    rw [isProbabilisticModel_cycleHypergraph_iff (by decide)]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [r₁]
  have hr₂ : (cycleHypergraph 4).IsProbabilisticModel r₂ := by
    rw [isProbabilisticModel_cycleHypergraph_iff (by decide)]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [r₂]
  have hseg : (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) ∈ openSegment ℝ r₁ r₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [r₁, r₂]
  have heq := (mem_extremePoints.mp hext).2 r₁ hr₁ r₂ hr₂ hseg
  have h0 := congrFun heq.1 0
  norm_num [r₁] at h0

/-- Quantum realization witness on `cycleHypergraph 4`: alternating the computational-basis
projectors `diag(1, 0)` and `diag(0, 1)` gives a KS set on `cycleHypergraph 4` whose Born-rule
probabilities in the maximally mixed state `(1 / 2) • 1` equal `1 / 2`. -/
theorem exists_isKSSet_cycleHypergraph_four (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (P : Fin 4 → Matrix (Fin 2) (Fin 2) 𝕜) (ρ : Matrix (Fin 2) (Fin 2) 𝕜),
      (cycleHypergraph 4).IsKSSet P ∧
      ρ.IsDensityMatrix ∧
      ∀ w : Fin 4,
        (by classical exact
          if w ∈ V(cycleHypergraph 4) then RCLike.re (ρ * P w).trace else 0) = (1 / 2 : ℝ) := by
  let E₀ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun j ↦ if j = 0 then 1 else 0
  let E₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal fun j ↦ if j = 1 then 1 else 0
  let P : Fin 4 → Matrix (Fin 2) (Fin 2) 𝕜 := ![E₀, E₁, E₀, E₁]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) 𝕜))
  have hE₀_herm : E₀.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₀]
  have hE₁_herm : E₁.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₁]
  have hE₀_idem : E₀ * E₀ = E₀ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₀]
  have hE₁_idem : E₁ * E₁ = E₁ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₁]
  have hE₀₁ : E₀ * E₁ = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₀, E₁]
  have hE₁₀ : E₁ * E₀ = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₀, E₁]
  have hE₀_tr : E₀.trace = 1 := by simp [E₀, Matrix.trace_diagonal]
  have hE₁_tr : E₁.trace = 1 := by simp [E₁, Matrix.trace_diagonal]
  have hE_sum : E₀ + E₁ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E₀, E₁]
  have hP : (cycleHypergraph 4).IsKSSet P := by
    refine ⟨fun w _ ↦ ?_, fun f hf ↦ ?_, fun f hf w hw w' hw' hne ↦ ?_⟩
    · fin_cases w
      · exact ⟨hE₀_herm, hE₀_idem, hE₀_tr⟩
      · exact ⟨hE₁_herm, hE₁_idem, hE₁_tr⟩
      · exact ⟨hE₀_herm, hE₀_idem, hE₀_tr⟩
      · exact ⟨hE₁_herm, hE₁_idem, hE₁_tr⟩
    · rcases mem_cycleHypergraph_edgeSet_iff.mp hf with ⟨i, rfl⟩
      rw [finsum_mem_pair (fin_succ_ne_self (by decide) i)]
      fin_cases i
      · exact hE_sum
      · rw [add_comm]; exact hE_sum
      · exact hE_sum
      · rw [add_comm]; exact hE_sum
    · rcases mem_cycleHypergraph_edgeSet_iff.mp hf with ⟨i, rfl⟩
      fin_cases i <;> rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
        first | exact (hne rfl).elim | simp [P, hE₀₁, hE₁₀]
  refine ⟨P, ρ, hP, Matrix.isDensityMatrix_inv_card_smul_one, fun w ↦ ?_⟩
  rw [cycleHypergraph_vertexSet]
  split_ifs with hmem
  · have hρ_eq : ρ = ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
      simp [ρ, Fintype.card_fin]
    rw [hρ_eq, Matrix.smul_mul, one_mul, Matrix.trace_smul, hP.trace_eq_one (Set.mem_univ w)]
    simp [RCLike.smul_re]
  · exact (hmem (Set.mem_univ w)).elim

end Witnesses

end Hypergraph
