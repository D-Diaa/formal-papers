module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Directed Graph Strong-Connectivity Augmentation, Tight Arcs, and Eswaran–Tarjan Theorem

This module develops strong-connectivity augmentation for finite directed graphs (`Digraph V`,
permitting self-loops), culminating in the Eswaran–Tarjan min-max theorem and tight-arc reduction
calculus, reusing `PaperLib.Combinatorics.Digraph.{Basic, Acyclic, Connectivity, Components,
Copy}`:

1. **Weak connectivity and four-way SCC classification (`WeakAndClassification`)**:
   `Digraph.IsWeaklyConnected` (`D.toSimpleGraphInclusive.Connected`), source strongly connected
   components `Digraph.SCC.IsSource` (`D.condensation.IsSource C`), and the four-way partition into
   strict source (`SCC.IsStrictSource`), strict sink (`SCC.IsStrictSink`), mixed (`SCC.IsMixed`),
   and isolated (`SCC.IsIsolated`) components with reverse duality via `sccReverseEquiv` and
   weakly-connected finite consequences.
2. **Augmentation invariants (`AugmentationInvariants`)**:
   `Digraph.sourceSCCCount` ($\alpha$), `Digraph.targetSCCCount` ($\beta$), and
   `Digraph.augmentationNumber` ($\gamma = \max(\alpha, \beta)$), with reverse duality, positivity
   when not strongly connected, and characterization of strong connectivity by $\gamma = 0$.
3. **Tight arcs and single-arc reduction (`TightArcs`)**:
   `Digraph.IsTightArc`, reverse symmetry, exact single-arc update formulas for `sourceSCCCount` and
   `targetSCCCount` in all four $(\alpha = 1 \lor \alpha > 1) \times (\beta = 1 \lor \beta > 1)$
   regimes, `IsTightArc.augmentationNumber_insertArc`, and existence
   `IsWeaklyConnected.exists_isTightArc` via bipartite reachability connectivity.
4. **Eswaran–Tarjan min-max theorem (`EswaranTarjan`)**:
   `Digraph.IsAugmentingArcSet`, `Digraph.IsMinAugmentation`, the cut lower bound
   `IsAugmentingArcSet.augmentationNumber_le_card`, optimal-set construction
   `IsWeaklyConnected.exists_isAugmentingArcSet_card_eq`, and exact min-max characterization
   `isMinAugmentation_iff_card_eq_augmentationNumber`.
5. **Sequential tightness vs. simultaneous tight sets and concrete witnesses (`TightSets`)**:
   `Digraph.IsSequentialTightList` with multi-step reduction
   `IsSequentialTightList.augmentationNumber_foldl_insertArc`, `Digraph.IsSimultaneousTightSet`,
   the `Fin 6` separation witness `exists_fin_six_isSimultaneousTightSet_augmentationNumber_ne`
   showing simultaneous insertion of pairwise disjoint tight arcs need not drop $\gamma$ by $|T|$,
   and the `Fin 4` positive sequential witness `exists_fin_four_isSequentialTightList`.

## Main declarations

- `Digraph.IsWeaklyConnected`, `Digraph.SCC.IsSource`, `Digraph.SCC.IsStrictSource`,
  `Digraph.SCC.IsStrictSink`, `Digraph.SCC.IsMixed`, `Digraph.SCC.IsIsolated`,
  `Digraph.SCC.isIsolated_iff_isStronglyConnected`,
  `Digraph.IsWeaklyConnected.exists_isStrictSource_and_isStrictSink`
- `Digraph.sourceSCCCount`, `Digraph.targetSCCCount`, `Digraph.augmentationNumber`,
  `Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected`
- `Digraph.IsTightArc`, `Digraph.IsTightArc.reverse`, `Digraph.IsTightArc.ne`,
  `Digraph.IsTightArc.augmentationNumber_insertArc`, `Digraph.IsWeaklyConnected.exists_isTightArc`
- `Digraph.IsAugmentingArcSet`, `Digraph.IsMinAugmentation`,
  `Digraph.IsAugmentingArcSet.augmentationNumber_le_card`,
  `Digraph.IsWeaklyConnected.exists_isAugmentingArcSet_card_eq`,
  `Digraph.isMinAugmentation_iff_card_eq_augmentationNumber`
- `Digraph.IsSequentialTightList`,
  `Digraph.IsSequentialTightList.augmentationNumber_foldl_insertArc`,
  `Digraph.IsSimultaneousTightSet`,
  `Digraph.exists_fin_six_isSimultaneousTightSet_augmentationNumber_ne`,
  `Digraph.exists_fin_four_isSequentialTightList`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section WeakAndClassification
variable {V : Type*}

/-- A digraph `D` is weakly connected if its inclusive underlying simple graph is connected. -/
def IsWeaklyConnected (D : Digraph V) : Prop := D.toSimpleGraphInclusive.Connected

/-- Definitional unfolding of `Digraph.IsWeaklyConnected`. -/
lemma isWeaklyConnected_def (D : Digraph V) :
    D.IsWeaklyConnected = D.toSimpleGraphInclusive.Connected := rfl

/-- Characterization of `Digraph.IsWeaklyConnected`. -/
@[grind =] theorem isWeaklyConnected_iff {D : Digraph V} :
    D.IsWeaklyConnected ↔ D.toSimpleGraphInclusive.Connected := .rfl

/-- Every weakly connected digraph has a nonempty vertex type. -/
theorem IsWeaklyConnected.nonempty {D : Digraph V} (h : D.IsWeaklyConnected) : Nonempty V :=
  SimpleGraph.Connected.nonempty h

/-- Weak connectivity implies preconnectivity of `D.toSimpleGraphInclusive`. -/
theorem IsWeaklyConnected.preconnected {D : Digraph V} (h : D.IsWeaklyConnected) :
    D.toSimpleGraphInclusive.Preconnected :=
  SimpleGraph.Connected.preconnected h

/-- Every strongly connected digraph on a nonempty vertex type is weakly connected. -/
theorem IsStronglyConnected.isWeaklyConnected [Nonempty V] {D : Digraph V}
    (h : D.IsStronglyConnected) : D.IsWeaklyConnected :=
  ⟨h.preconnected⟩

/-- Arc reversal preserves and reflects weak connectivity. -/
@[simp] theorem isWeaklyConnected_reverse_iff {D : Digraph V} :
    D.reverse.IsWeaklyConnected ↔ D.IsWeaklyConnected := by
  simp only [isWeaklyConnected_iff, toSimpleGraphInclusive_reverse]

/-- The converse `D.reverse` of a weakly connected digraph `D` is weakly connected. -/
theorem IsWeaklyConnected.reverse {D : Digraph V} (h : D.IsWeaklyConnected) :
    D.reverse.IsWeaklyConnected :=
  isWeaklyConnected_reverse_iff.mpr h

/-- Weak connectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsWeaklyConnected.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.IsWeaklyConnected) : D₂.IsWeaklyConnected := by
  refine SimpleGraph.Connected.mono ?_ h
  intro u v huv
  exact ⟨huv.1, huv.2.elim (fun h₁ ↦ .inl (hle h₁)) (fun h₂ ↦ .inr (hle h₂))⟩

/-- Digraph isomorphisms preserve and reflect weak connectivity. -/
theorem Iso.isWeaklyConnected_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsWeaklyConnected ↔ E.IsWeaklyConnected := by
  let ψ : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv,
          φ.injective.ne_iff, φ.map_rel_iff] }
  exact ψ.connected_iff

/-- A strongly connected component `C : D.SCC` is a source component if no condensation arc enters
`C`. -/
def SCC.IsSource {D : Digraph V} (C : D.SCC) : Prop := D.condensation.IsSource C

/-- Definitional unfolding of `Digraph.SCC.IsSource`. -/
lemma SCC.isSource_def {D : Digraph V} (C : D.SCC) : C.IsSource = D.condensation.IsSource C := rfl

/-- A strongly connected component `C` is a source iff its carrier is closed under incoming arcs.
-/
theorem SCC.isSource_iff_forall_adj {D : Digraph V} {C : D.SCC} :
    C.IsSource ↔ ∀ v ∈ C.carrier, ∀ u : V, D.Adj u v → u ∈ C.carrier := by
  constructor
  · intro h v hv u huv
    by_contra hnot
    exact h (D.toSCC u) ⟨fun heq ↦ hnot heq, u, v, rfl, hv, huv⟩
  · rintro h C' ⟨hne, u, v, hu, hv, huv⟩
    exact hne (hu.symm.trans (h v hv u huv))

/-- A strongly connected component `C` is a source iff its carrier is closed under backward
reachability. -/
theorem SCC.isSource_iff_forall_reflTransGen {D : Digraph V} {C : D.SCC} :
    C.IsSource ↔ ∀ v ∈ C.carrier, ∀ u : V, ReflTransGen D.Adj u v → u ∈ C.carrier := by
  rw [SCC.isSource_iff_forall_adj]
  refine ⟨fun h v hv u huv ↦ ?_, fun h v hv u huv ↦ h v hv u (.single huv)⟩
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hxy _ ih => exact h _ ih _ hxy

/-- A strongly connected component `C` is a source iff it is minimal in the reachability order. -/
theorem SCC.isSource_iff_minimal {D : Digraph V} {C : D.SCC} :
    C.IsSource ↔ ∀ C' : D.SCC, C' ≤ C → C' = C :=
  ⟨fun h _ hle ↦ h.eq_of_reflTransGen (reflTransGen_condensation_iff_le.mpr hle),
    fun h C' hadj ↦ hadj.1 (h C' (reflTransGen_condensation_iff_le.mp (.single hadj)))⟩

/-- A strongly connected component `C` is a source iff it satisfies `IsMin C`. -/
theorem SCC.isSource_iff_isMin {D : Digraph V} {C : D.SCC} : C.IsSource ↔ IsMin C := by
  rw [SCC.isSource_iff_minimal]
  exact ⟨fun h C' hle ↦ (h C' hle).ge, fun h C' hle ↦ le_antisymm hle (h hle)⟩

/-- If `C` is a source SCC and `D.Adj u v` with `v ∈ C.carrier`, then `u ∈ C.carrier`. -/
theorem SCC.IsSource.mem_carrier_of_adj {D : Digraph V} {C : D.SCC} (h : C.IsSource) {u v : V}
    (hv : v ∈ C.carrier) (huv : D.Adj u v) : u ∈ C.carrier :=
  SCC.isSource_iff_forall_adj.mp h v hv u huv

/-- If `C` is a source SCC and `ReflTransGen D.Adj u v` with `v ∈ C.carrier`, then
`u ∈ C.carrier`. -/
theorem SCC.IsSource.mem_carrier_of_reflTransGen {D : Digraph V} {C : D.SCC} (h : C.IsSource)
    {u v : V} (hv : v ∈ C.carrier) (huv : ReflTransGen D.Adj u v) : u ∈ C.carrier :=
  SCC.isSource_iff_forall_reflTransGen.mp h v hv u huv

/-- Any SCC `C' ≤ C` into a source SCC `C` equals `C`. -/
theorem SCC.IsSource.eq_of_le {D : Digraph V} {C C' : D.SCC} (h : C.IsSource) (hle : C' ≤ C) :
    C' = C :=
  SCC.isSource_iff_minimal.mp h C' hle

/-- A component `C` of `D.reverse` is a source iff `D.sccReverseEquiv C` is a sink of `D`. -/
theorem SCC.isSource_reverse_iff_isSink {D : Digraph V} (C : D.reverse.SCC) :
    C.IsSource ↔ (D.sccReverseEquiv C).IsSink := by
  rw [SCC.isSource_iff_minimal, SCC.isSink_iff_maximal]
  refine ⟨fun h C' hle ↦ ?_, fun h C' hle ↦ ?_⟩
  · have hle' : D.sccReverseEquiv.symm C' ≤ C :=
      (sccReverseEquiv_le_iff (D := D)).mp (by simpa using hle)
    simpa using congrArg D.sccReverseEquiv (h _ hle')
  · have hle' : D.sccReverseEquiv C ≤ D.sccReverseEquiv C' :=
      (sccReverseEquiv_le_iff (D := D)).mpr hle
    exact D.sccReverseEquiv.injective (h _ hle')

/-- A component `C` of `D.reverse` is a sink iff `D.sccReverseEquiv C` is a source of `D`. -/
theorem SCC.isSink_reverse_iff_isSource {D : Digraph V} (C : D.reverse.SCC) :
    C.IsSink ↔ (D.sccReverseEquiv C).IsSource := by
  rw [SCC.isSink_iff_maximal, SCC.isSource_iff_minimal]
  refine ⟨fun h C' hle ↦ ?_, fun h C' hle ↦ ?_⟩
  · have hle' : C ≤ D.sccReverseEquiv.symm C' :=
      (sccReverseEquiv_le_iff (D := D)).mp (by simpa using hle)
    simpa using congrArg D.sccReverseEquiv (h _ hle')
  · have hle' : D.sccReverseEquiv C' ≤ D.sccReverseEquiv C :=
      (sccReverseEquiv_le_iff (D := D)).mpr hle
    exact D.sccReverseEquiv.injective (h _ hle')

/-- On a finite vertex type, every SCC is reachable from some source SCC. -/
theorem exists_isSource_le [Finite V] (D : Digraph V) (C : D.SCC) :
    ∃ S : D.SCC, S.IsSource ∧ S ≤ C := by
  obtain ⟨S, hS, hle⟩ := D.reverse.exists_isSink_le (D.sccReverseEquiv.symm C)
  refine ⟨D.sccReverseEquiv S, (SCC.isSink_reverse_iff_isSource S).mp hS, ?_⟩
  simpa using (sccReverseEquiv_le_iff (D := D)).mpr hle

/-- A strongly connected component `C` is a strict source (`s`-SCC) if it is a source and not a
sink. -/
def SCC.IsStrictSource {D : Digraph V} (C : D.SCC) : Prop := C.IsSource ∧ ¬ C.IsSink

lemma SCC.isStrictSource_def {D : Digraph V} (C : D.SCC) :
    C.IsStrictSource = (C.IsSource ∧ ¬ C.IsSink) := rfl

@[grind =] theorem SCC.isStrictSource_iff {D : Digraph V} {C : D.SCC} :
    C.IsStrictSource ↔ C.IsSource ∧ ¬ C.IsSink := .rfl

/-- A strongly connected component `C` is a strict sink (`t`-SCC) if it is a sink and not a
source. -/
def SCC.IsStrictSink {D : Digraph V} (C : D.SCC) : Prop := C.IsSink ∧ ¬ C.IsSource

lemma SCC.isStrictSink_def {D : Digraph V} (C : D.SCC) :
    C.IsStrictSink = (C.IsSink ∧ ¬ C.IsSource) := rfl

@[grind =] theorem SCC.isStrictSink_iff {D : Digraph V} {C : D.SCC} :
    C.IsStrictSink ↔ C.IsSink ∧ ¬ C.IsSource := .rfl

/-- A strongly connected component `C` is mixed (`m`-SCC) if it is neither a source nor a sink. -/
def SCC.IsMixed {D : Digraph V} (C : D.SCC) : Prop := ¬ C.IsSource ∧ ¬ C.IsSink

lemma SCC.isMixed_def {D : Digraph V} (C : D.SCC) :
    C.IsMixed = (¬ C.IsSource ∧ ¬ C.IsSink) := rfl

@[grind =] theorem SCC.isMixed_iff {D : Digraph V} {C : D.SCC} :
    C.IsMixed ↔ ¬ C.IsSource ∧ ¬ C.IsSink := .rfl

/-- A strongly connected component `C` is isolated (`i`-SCC) if it is both a source and a sink. -/
def SCC.IsIsolated {D : Digraph V} (C : D.SCC) : Prop := C.IsSource ∧ C.IsSink

lemma SCC.isIsolated_def {D : Digraph V} (C : D.SCC) :
    C.IsIsolated = (C.IsSource ∧ C.IsSink) := rfl

@[grind =] theorem SCC.isIsolated_iff {D : Digraph V} {C : D.SCC} :
    C.IsIsolated ↔ C.IsSource ∧ C.IsSink := .rfl

/-- Four-way exhaustiveness of the SCC classification. -/
theorem SCC.classification_exhaustive {D : Digraph V} (C : D.SCC) :
    C.IsStrictSource ∨ C.IsStrictSink ∨ C.IsMixed ∨ C.IsIsolated := by
  by_cases h1 : C.IsSource <;> by_cases h2 : C.IsSink
  exacts [.inr (.inr (.inr ⟨h1, h2⟩)), .inl ⟨h1, h2⟩, .inr (.inl ⟨h2, h1⟩),
    .inr (.inr (.inl ⟨h1, h2⟩))]

/-- Mutual exclusivity of strict source and the remaining three classes. -/
theorem SCC.IsStrictSource.not_other {D : Digraph V} {C : D.SCC} (h : C.IsStrictSource) :
    ¬ C.IsStrictSink ∧ ¬ C.IsMixed ∧ ¬ C.IsIsolated :=
  ⟨fun h' ↦ h'.2 h.1, fun h' ↦ h'.1 h.1, fun h' ↦ h.2 h'.2⟩

/-- Mutual exclusivity of strict sink and the remaining three classes. -/
theorem SCC.IsStrictSink.not_other {D : Digraph V} {C : D.SCC} (h : C.IsStrictSink) :
    ¬ C.IsStrictSource ∧ ¬ C.IsMixed ∧ ¬ C.IsIsolated :=
  ⟨fun h' ↦ h.2 h'.1, fun h' ↦ h'.2 h.1, fun h' ↦ h.2 h'.1⟩

/-- Mutual exclusivity of mixed and isolated components. -/
theorem SCC.IsMixed.not_isIsolated {D : Digraph V} {C : D.SCC} (h : C.IsMixed) :
    ¬ C.IsIsolated := fun h' ↦ h.1 h'.1

/-- Under arc reversal, strict sources of `D.reverse` correspond to strict sinks of `D`. -/
theorem SCC.isStrictSource_reverse_iff_isStrictSink {D : Digraph V} (C : D.reverse.SCC) :
    C.IsStrictSource ↔ (D.sccReverseEquiv C).IsStrictSink := by
  rw [SCC.isStrictSource_iff, SCC.isStrictSink_iff, SCC.isSource_reverse_iff_isSink,
    SCC.isSink_reverse_iff_isSource]

/-- Under arc reversal, strict sinks of `D.reverse` correspond to strict sources of `D`. -/
theorem SCC.isStrictSink_reverse_iff_isStrictSource {D : Digraph V} (C : D.reverse.SCC) :
    C.IsStrictSink ↔ (D.sccReverseEquiv C).IsStrictSource := by
  rw [SCC.isStrictSink_iff, SCC.isStrictSource_iff, SCC.isSink_reverse_iff_isSource,
    SCC.isSource_reverse_iff_isSink]

/-- Under arc reversal, mixed SCCs are preserved. -/
theorem SCC.isMixed_reverse_iff {D : Digraph V} (C : D.reverse.SCC) :
    C.IsMixed ↔ (D.sccReverseEquiv C).IsMixed := by
  rw [SCC.isMixed_iff, SCC.isMixed_iff, SCC.isSource_reverse_iff_isSink,
    SCC.isSink_reverse_iff_isSource, and_comm]

/-- Under arc reversal, isolated SCCs are preserved. -/
theorem SCC.isIsolated_reverse_iff {D : Digraph V} (C : D.reverse.SCC) :
    C.IsIsolated ↔ (D.sccReverseEquiv C).IsIsolated := by
  rw [SCC.isIsolated_iff, SCC.isIsolated_iff, SCC.isSource_reverse_iff_isSink,
    SCC.isSink_reverse_iff_isSource, and_comm]

/-- In a weakly connected digraph, a component is isolated iff `D` is strongly connected. -/
theorem SCC.isIsolated_iff_isStronglyConnected {D : Digraph V} (hW : D.IsWeaklyConnected)
    (C : D.SCC) : C.IsIsolated ↔ D.IsStronglyConnected := by
  constructor
  · rintro ⟨hsrc, hsink⟩
    have huniv : C.carrier = Set.univ := by
      by_contra hne
      obtain ⟨u, hu, v, hv, huv | hvu⟩ :=
        exists_adj_mem_notMem_of_preconnected hW.preconnected C.carrier_nonempty hne
      · exact hv (hsink.mem_carrier_of_adj hu huv)
      · exact hv (hsrc.mem_carrier_of_adj hu hvu)
    intro x y
    have hx : x ∈ C.carrier := huniv ▸ Set.mem_univ x
    have hy : y ∈ C.carrier := huniv ▸ Set.mem_univ y
    exact SCC.reflTransGen_of_mem_carrier hx hy
  · intro hD
    have huniv : C.carrier = Set.univ := by
      ext x
      simp only [SCC.mem_carrier, Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := C.carrier_nonempty
      exact (toSCC_eq_iff.mpr ⟨hD x y, hD y x⟩).trans hy
    refine ⟨SCC.isSource_iff_forall_adj.mpr fun _ _ u _ ↦ huniv ▸ Set.mem_univ u,
      SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ huniv ▸ Set.mem_univ v⟩

/-- In a weakly connected digraph that is not strongly connected, every source SCC is a strict
source SCC. -/
theorem SCC.isStrictSource_iff_isSource_of_not_isStronglyConnected {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (C : D.SCC) :
    C.IsStrictSource ↔ C.IsSource := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hsink ↦ ?_⟩⟩
  exact hns ((SCC.isIsolated_iff_isStronglyConnected hW C).mp ⟨h, hsink⟩)

/-- In a weakly connected digraph that is not strongly connected, every sink SCC is a strict
sink SCC. -/
theorem SCC.isStrictSink_iff_isSink_of_not_isStronglyConnected {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (C : D.SCC) :
    C.IsStrictSink ↔ C.IsSink := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hsrc ↦ ?_⟩⟩
  exact hns ((SCC.isIsolated_iff_isStronglyConnected hW C).mp ⟨hsrc, h⟩)

/-- Every finite weakly connected digraph that is not strongly connected has at least one strict
source SCC and at least one strict sink SCC. -/
theorem IsWeaklyConnected.exists_isStrictSource_and_isStrictSink [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) :
    (∃ C : D.SCC, C.IsStrictSource) ∧ (∃ C : D.SCC, C.IsStrictSink) := by
  obtain ⟨v⟩ := hW.nonempty
  obtain ⟨S, hS, -⟩ := D.exists_isSource_le (D.toSCC v)
  obtain ⟨T, hT, -⟩ := D.exists_isSink_le (D.toSCC v)
  exact ⟨⟨S, (SCC.isStrictSource_iff_isSource_of_not_isStronglyConnected hW hns S).mpr hS⟩,
    ⟨T, (SCC.isStrictSink_iff_isSink_of_not_isStronglyConnected hW hns T).mpr hT⟩⟩

end WeakAndClassification

section AugmentationInvariants
variable {V : Type*}

/-- The number `α(D)` of strict source strongly connected components of `D`. -/
noncomputable def sourceSCCCount (D : Digraph V) : ℕ :=
  Nat.card {C : D.SCC // C.IsStrictSource}

lemma sourceSCCCount_def (D : Digraph V) :
    D.sourceSCCCount = Nat.card {C : D.SCC // C.IsStrictSource} := rfl

/-- The number `β(D)` of strict sink strongly connected components of `D`. -/
noncomputable def targetSCCCount (D : Digraph V) : ℕ :=
  Nat.card {C : D.SCC // C.IsStrictSink}

lemma targetSCCCount_def (D : Digraph V) :
    D.targetSCCCount = Nat.card {C : D.SCC // C.IsStrictSink} := rfl

/-- The augmentation number `γ(D) = max α(D) β(D)` of a digraph `D`. -/
noncomputable def augmentationNumber (D : Digraph V) : ℕ :=
  max D.sourceSCCCount D.targetSCCCount

lemma augmentationNumber_def (D : Digraph V) :
    D.augmentationNumber = max D.sourceSCCCount D.targetSCCCount := rfl

/-- Reversing all arcs swaps `sourceSCCCount` and `targetSCCCount`. -/
@[simp] theorem sourceSCCCount_reverse (D : Digraph V) :
    D.reverse.sourceSCCCount = D.targetSCCCount := by
  rw [sourceSCCCount_def, targetSCCCount_def]
  exact Nat.card_congr
    (Equiv.subtypeEquiv D.sccReverseEquiv fun C ↦ SCC.isStrictSource_reverse_iff_isStrictSink C)

/-- Reversing all arcs swaps `targetSCCCount` and `sourceSCCCount`. -/
@[simp] theorem targetSCCCount_reverse (D : Digraph V) :
    D.reverse.targetSCCCount = D.sourceSCCCount := by
  simpa using (sourceSCCCount_reverse D.reverse).symm

/-- Reversing all arcs preserves `augmentationNumber`. -/
@[simp] theorem augmentationNumber_reverse (D : Digraph V) :
    D.reverse.augmentationNumber = D.augmentationNumber := by
  rw [augmentationNumber_def, augmentationNumber_def, sourceSCCCount_reverse,
    targetSCCCount_reverse, max_comm]

/-- A finite weakly connected digraph that is not strongly connected has positive `sourceSCCCount`.
-/
theorem sourceSCCCount_pos_of_not_isStronglyConnected [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) : 0 < D.sourceSCCCount := by
  obtain ⟨⟨S, hS⟩, -⟩ := hW.exists_isStrictSource_and_isStrictSink hns
  have : Nonempty {C : D.SCC // C.IsStrictSource} := ⟨⟨S, hS⟩⟩
  rw [sourceSCCCount_def]; exact Nat.card_pos

/-- A finite weakly connected digraph that is not strongly connected has positive `targetSCCCount`.
-/
theorem targetSCCCount_pos_of_not_isStronglyConnected [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) : 0 < D.targetSCCCount := by
  obtain ⟨-, ⟨T, hT⟩⟩ := hW.exists_isStrictSource_and_isStrictSink hns
  have : Nonempty {C : D.SCC // C.IsStrictSink} := ⟨⟨T, hT⟩⟩
  rw [targetSCCCount_def]; exact Nat.card_pos

/-- A finite weakly connected digraph that is not strongly connected has positive
`augmentationNumber`. -/
theorem augmentationNumber_pos_of_not_isStronglyConnected [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) : 0 < D.augmentationNumber :=
  lt_of_lt_of_le (sourceSCCCount_pos_of_not_isStronglyConnected hW hns) (le_max_left _ _)

/-- A finite weakly connected digraph has `augmentationNumber = 0` iff it is strongly connected.
-/
theorem augmentationNumber_eq_zero_iff_isStronglyConnected [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) : D.augmentationNumber = 0 ↔ D.IsStronglyConnected := by
  constructor
  · intro h0; by_contra hns
    exact (augmentationNumber_pos_of_not_isStronglyConnected hW hns).ne' h0
  · intro hD
    have hnoSrc : IsEmpty {C : D.SCC // C.IsStrictSource} :=
      ⟨fun C ↦ ((SCC.isIsolated_iff_isStronglyConnected hW C.1).mpr hD).2 |> C.2.2⟩
    have hnoSink : IsEmpty {C : D.SCC // C.IsStrictSink} :=
      ⟨fun C ↦ ((SCC.isIsolated_iff_isStronglyConnected hW C.1).mpr hD).1 |> C.2.2⟩
    rw [augmentationNumber_def, sourceSCCCount_def, targetSCCCount_def,
      Nat.card_eq_zero.mpr (.inl hnoSrc), Nat.card_eq_zero.mpr (.inl hnoSink)]
    simp

end AugmentationInvariants

section TightArcs
variable {V : Type*}

/-- A pair `(t, s)` is a tight arc for `D` if `¬ D.Adj t s`, `D.toSCC s` is a strict source,
`D.toSCC t` is a strict sink, `t` is reachable from some other strict source (unless `α = 1`), and
some other strict sink is reachable from `s` (unless `β = 1`). -/
def IsTightArc (D : Digraph V) (t s : V) : Prop :=
  ¬ D.Adj t s ∧
    (D.toSCC s).IsStrictSource ∧
    (D.toSCC t).IsStrictSink ∧
    (D.sourceSCCCount = 1 ∨
      ∃ s' : V, (D.toSCC s').IsStrictSource ∧ D.toSCC s' ≠ D.toSCC s ∧
        ReflTransGen D.Adj s' t) ∧
    (D.targetSCCCount = 1 ∨
      ∃ t' : V, (D.toSCC t').IsStrictSink ∧ D.toSCC t' ≠ D.toSCC t ∧
        ReflTransGen D.Adj s t')

/-- Definitional unfolding of `Digraph.IsTightArc`. -/
lemma isTightArc_def (D : Digraph V) (t s : V) :
    D.IsTightArc t s =
      (¬ D.Adj t s ∧
        (D.toSCC s).IsStrictSource ∧
        (D.toSCC t).IsStrictSink ∧
        (D.sourceSCCCount = 1 ∨
          ∃ s' : V, (D.toSCC s').IsStrictSource ∧ D.toSCC s' ≠ D.toSCC s ∧
            ReflTransGen D.Adj s' t) ∧
        (D.targetSCCCount = 1 ∨
          ∃ t' : V, (D.toSCC t').IsStrictSink ∧ D.toSCC t' ≠ D.toSCC t ∧
            ReflTransGen D.Adj s t')) := rfl

/-- Characterization of `Digraph.IsTightArc`. -/
@[grind =] theorem isTightArc_iff {D : Digraph V} {t s : V} :
    D.IsTightArc t s ↔
      ¬ D.Adj t s ∧
        (D.toSCC s).IsStrictSource ∧
        (D.toSCC t).IsStrictSink ∧
        (D.sourceSCCCount = 1 ∨
          ∃ s' : V, (D.toSCC s').IsStrictSource ∧ D.toSCC s' ≠ D.toSCC s ∧
            ReflTransGen D.Adj s' t) ∧
        (D.targetSCCCount = 1 ∨
          ∃ t' : V, (D.toSCC t').IsStrictSink ∧ D.toSCC t' ≠ D.toSCC t ∧
            ReflTransGen D.Adj s t') := .rfl

/-- Endpoints of a tight arc lie in distinct strongly connected components. -/
theorem IsTightArc.toSCC_ne {D : Digraph V} {t s : V} (h : D.IsTightArc t s) :
    D.toSCC t ≠ D.toSCC s :=
  fun heq ↦ h.2.1.2 (heq ▸ h.2.2.1.1)

/-- Endpoints of a tight arc are distinct vertices. -/
theorem IsTightArc.ne {D : Digraph V} {t s : V} (h : D.IsTightArc t s) : t ≠ s :=
  fun heq ↦ h.toSCC_ne (congrArg D.toSCC heq)

/-- Reversing a tight arc `(t, s)` of `D` yields a tight arc `(s, t)` of `D.reverse`. -/
theorem IsTightArc.reverse {D : Digraph V} {t s : V} (h : D.IsTightArc t s) :
    D.reverse.IsTightArc s t := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · exact (SCC.isStrictSource_reverse_iff_isStrictSink (D.reverse.toSCC t)).mpr h.2.2.1
  · exact (SCC.isStrictSink_reverse_iff_isStrictSource (D.reverse.toSCC s)).mpr h.2.1
  · rw [sourceSCCCount_reverse]
    rcases h.2.2.2.2 with h1 | ⟨t', ht', hne, hst'⟩
    · exact .inl h1
    · exact .inr ⟨t', (SCC.isStrictSource_reverse_iff_isStrictSink (D.reverse.toSCC t')).mpr ht',
        fun heq ↦ hne (congrArg D.sccReverseEquiv heq), reflTransGen_reverse_iff.mpr hst'⟩
  · rw [targetSCCCount_reverse]
    rcases h.2.2.2.1 with h1 | ⟨s', hs', hne, hs't⟩
    · exact .inl h1
    · exact .inr ⟨s', (SCC.isStrictSink_reverse_iff_isStrictSource (D.reverse.toSCC s')).mpr hs',
        fun heq ↦ hne (congrArg D.sccReverseEquiv heq), reflTransGen_reverse_iff.mpr hs't⟩

/-- Inserting any arc preserves weak connectivity. -/
theorem isWeaklyConnected_insertArc {D : Digraph V} (hW : D.IsWeaklyConnected) (t s : V) :
    (D.insertArc t s).IsWeaklyConnected := hW.mono (D.le_insertArc t s)

private lemma reflTransGen_insertArc_iff {D : Digraph V} {t s u v : V} :
    ReflTransGen (D.insertArc t s).Adj u v ↔
      ReflTransGen D.Adj u v ∨ (ReflTransGen D.Adj u t ∧ ReflTransGen D.Adj s v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | @tail y z _ hyz ih =>
      rcases ih with huy | ⟨hut, hsy⟩
      · rcases hyz with hadj | ⟨rfl, rfl⟩
        exacts [.inl (huy.tail hadj), .inr ⟨huy, .refl⟩]
      · rcases hyz with hadj | ⟨rfl, rfl⟩
        exacts [.inr ⟨hut, hsy.tail hadj⟩, .inr ⟨hut, .refl⟩]
  · rintro (huv | ⟨hut, hsv⟩)
    · exact ReflTransGen.mono (D.le_insertArc t s) _ _ huv
    · exact ((ReflTransGen.mono (D.le_insertArc t s) _ _ hut).tail (.inr ⟨rfl, rfl⟩)).trans
        (ReflTransGen.mono (D.le_insertArc t s) _ _ hsv)

private lemma toSCC_isSource_iff_forall_reflTransGen {D : Digraph V} {v : V} :
    (D.toSCC v).IsSource ↔ ∀ u : V, ReflTransGen D.Adj u v → ReflTransGen D.Adj v u := by
  rw [SCC.isSource_iff_forall_reflTransGen]
  refine ⟨fun h u huv ↦ (toSCC_eq_iff.mp (h v rfl u huv)).2, fun h v' hv' u huv ↦ ?_⟩
  have huv' : ReflTransGen D.Adj u v := huv.trans (toSCC_eq_iff.mp hv').1
  exact toSCC_eq_iff.mpr ⟨huv', h u huv'⟩

private lemma toSCC_isSink_iff_forall_reflTransGen {D : Digraph V} {v : V} :
    (D.toSCC v).IsSink ↔ ∀ w : V, ReflTransGen D.Adj v w → ReflTransGen D.Adj w v := by
  rw [← isEssential_iff_isSink_toSCC, isEssential_iff]

private lemma toSCC_insertArc_carrier_of_isStrictSource_ne {D : Digraph V} {t s : V}
    {C : D.SCC} (hC : C.IsStrictSource) (hne : C ≠ D.toSCC s) {x : V} (hx : x ∈ C.carrier) :
    ((D.insertArc t s).toSCC x).carrier = C.carrier ∧
      ((D.insertArc t s).toSCC x).IsStrictSource := by
  let D' := D.insertArc t s
  have hnot_s_x : ¬ ReflTransGen D.Adj s x := fun hsx ↦
    hne ((hC.1.mem_carrier_of_reflTransGen hx hsx).symm.trans rfl)
  have hsub : ∀ u : V, ReflTransGen D'.Adj u x → u ∈ C.carrier := fun u hux ↦ by
    rcases reflTransGen_insertArc_iff.mp hux with hux' | ⟨-, hsx⟩
    exacts [hC.1.mem_carrier_of_reflTransGen hx hux', (hnot_s_x hsx).elim]
  have hcar : (D'.toSCC x).carrier = C.carrier := by
    ext u; simp only [SCC.mem_carrier, toSCC_eq_iff]
    exact ⟨fun ⟨hux, _⟩ ↦ hsub u hux, fun hu ↦
      ⟨ReflTransGen.mono (D.le_insertArc t s) _ _ (SCC.reflTransGen_of_mem_carrier hu hx),
       ReflTransGen.mono (D.le_insertArc t s) _ _ (SCC.reflTransGen_of_mem_carrier hx hu)⟩⟩
  have hsrc : (D'.toSCC x).IsSource := by
    rw [SCC.isSource_iff_forall_reflTransGen]; intro v hv u huv; rw [hcar] at hv ⊢
    rcases reflTransGen_insertArc_iff.mp huv with huv' | ⟨-, hsv⟩
    exacts [hC.1.mem_carrier_of_reflTransGen hv huv',
      (hnot_s_x (hsv.trans (SCC.reflTransGen_of_mem_carrier hv hx))).elim]
  have hnsink : ¬ (D'.toSCC x).IsSink := fun hsink ↦ hC.2 (SCC.isSink_iff_forall_reflTransGen.mpr
    fun u hu w huw ↦ hcar ▸ hsink.mem_carrier_of_reflTransGen (hcar ▸ hu)
      (ReflTransGen.mono (D.le_insertArc t s) _ _ huw))
  exact ⟨hcar, hsrc, hnsink⟩

private lemma exists_reflTransGen_from_unique_source [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (h1 : D.sourceSCCCount = 1)
    {s : V} (hs : (D.toSCC s).IsStrictSource) (u : V) : ReflTransGen D.Adj s u := by
  obtain ⟨S₀, hS₀, hle⟩ := D.exists_isSource_le (D.toSCC u)
  have hS₀_strict := (SCC.isStrictSource_iff_isSource_of_not_isStronglyConnected hW hns S₀).mpr hS₀
  have hsub : Subsingleton {C : D.SCC // C.IsStrictSource} :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [← sourceSCCCount_def, h1])
  have hS₀_eq : S₀ = D.toSCC s := congrArg Subtype.val (Subsingleton.elim
    (⟨S₀, hS₀_strict⟩ : {C : D.SCC // C.IsStrictSource}) ⟨D.toSCC s, hs⟩)
  exact toSCC_le_iff.mp (hS₀_eq ▸ hle)

private lemma exists_reflTransGen_to_unique_sink [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (h1 : D.targetSCCCount = 1)
    {t : V} (ht : (D.toSCC t).IsStrictSink) (u : V) : ReflTransGen D.Adj u t := by
  have hrev := exists_reflTransGen_from_unique_source hW.reverse
    (by rwa [isStronglyConnected_reverse_iff]) (by rwa [sourceSCCCount_reverse])
    ((SCC.isStrictSource_reverse_iff_isStrictSink (D.reverse.toSCC t)).mpr ht) u
  exact reflTransGen_reverse_iff.mp hrev

private lemma tight_insertArc_isStrictSource_cases [Finite V] {D : Digraph V} {t s : V}
    (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s) {x : V}
    (hx : ((D.insertArc t s).toSCC x).IsStrictSource) :
    ((D.toSCC x).IsStrictSource ∧ D.toSCC x ≠ D.toSCC s) ∨
      (D.sourceSCCCount = 1 ∧ 1 < D.targetSCCCount ∧
        (D.insertArc t s).toSCC x = (D.insertArc t s).toSCC s) := by
  let D' := D.insertArc t s
  have hns : ¬ D.IsStronglyConnected := fun hD ↦
    ((SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hD).2 |> ht.2.1.2
  have hxs_or : (D.toSCC x).IsSource ∨ D'.toSCC x = D'.toSCC s := by
    by_cases hsrc : (D.toSCC x).IsSource
    · exact .inl hsrc
    · obtain ⟨S₀, hS₀, hle⟩ := D.exists_isSource_le (D.toSCC x)
      obtain ⟨s₀, hs₀⟩ := S₀.carrier_nonempty
      have hs₀x : ReflTransGen D.Adj s₀ x := toSCC_le_iff.mp (hs₀.symm ▸ hle)
      have hnot_xs₀ : ¬ ReflTransGen D.Adj x s₀ := fun hxs₀ ↦ hsrc
        ((show D.toSCC x = S₀ from le_antisymm (hs₀ ▸ toSCC_le_iff.mpr hxs₀) hle) ▸ hS₀)
      have hxs₀' : ReflTransGen D'.Adj x s₀ := (toSCC_isSource_iff_forall_reflTransGen.mp hx.1)
        s₀ (ReflTransGen.mono (D.le_insertArc t s) _ _ hs₀x)
      rcases reflTransGen_insertArc_iff.mp hxs₀' with hxs₀ | ⟨hxt, hss₀⟩
      · exact (hnot_xs₀ hxs₀).elim
      · have hsx := (SCC.reflTransGen_of_mem_carrier
          (hS₀.mem_carrier_of_reflTransGen hs₀ hss₀) hs₀).trans hs₀x
        exact .inr (toSCC_eq_iff.mpr
          ⟨(ReflTransGen.mono (D.le_insertArc t s) _ _ hxt).tail (.inr ⟨rfl, rfl⟩),
           ReflTransGen.mono (D.le_insertArc t s) _ _ hsx⟩)
  by_cases hother : D.toSCC x ≠ D.toSCC s ∧ (D.toSCC x).IsStrictSource
  · exact .inl ⟨hother.2, hother.1⟩
  · have hEq_s : D'.toSCC x = D'.toSCC s := by
      rcases hxs_or with hsrc | hEq
      · have hstrict :=
          (SCC.isStrictSource_iff_isSource_of_not_isStronglyConnected hW hns (D.toSCC x)).mpr hsrc
        have hxs : D.toSCC x = D.toSCC s := by by_contra hne; exact hother ⟨hne, hstrict⟩
        exact toSCC_eq_iff.mpr ⟨ReflTransGen.mono (D.le_insertArc t s) _ _ (toSCC_eq_iff.mp hxs).1,
          ReflTransGen.mono (D.le_insertArc t s) _ _ (toSCC_eq_iff.mp hxs).2⟩
      · exact hEq
    have hsrc_s : (D'.toSCC s).IsSource := hEq_s ▸ hx.1
    have hnsink_s : ¬ (D'.toSCC s).IsSink := hEq_s ▸ hx.2
    have ha1 : D.sourceSCCCount = 1 := by
      rcases ht.2.2.2.1 with h1 | ⟨s', hs', hne, hs't⟩
      · exact h1
      · have hs's' := (ReflTransGen.mono (D.le_insertArc t s) _ _ hs't).tail (.inr ⟨rfl, rfl⟩)
        have hss'' := (toSCC_isSource_iff_forall_reflTransGen.mp hsrc_s) s' hs's'
        obtain ⟨hcar', -⟩ :=
          toSCC_insertArc_carrier_of_isStrictSource_ne (t := t) (s := s) hs' hne rfl
        have hs_mem : s ∈ (D'.toSCC s').carrier := by
          rw [SCC.mem_carrier, toSCC_eq_iff]; exact ⟨hss'', hs's'⟩
        rw [hcar', SCC.mem_carrier] at hs_mem; exact (hne hs_mem.symm).elim
    have hb1 : 1 < D.targetSCCCount := by
      have hpos := targetSCCCount_pos_of_not_isStronglyConnected hW hns
      by_contra hle
      have hb_eq : D.targetSCCCount = 1 := by omega
      exact hnsink_s (toSCC_isSink_iff_forall_reflTransGen.mpr fun w _ ↦
        (ReflTransGen.mono (D.le_insertArc t s) _ _
          (exists_reflTransGen_to_unique_sink hW hns hb_eq ht.2.2.1 w)).tail (.inr ⟨rfl, rfl⟩))
    exact .inr ⟨ha1, hb1, hEq_s⟩

/-- Exact update of `sourceSCCCount` and `targetSCCCount` when inserting a tight arc in the case
`α = 1` and `β = 1`: the resulting digraph is strongly connected. -/
theorem IsTightArc.isStronglyConnected_insertArc_of_eq_one_of_eq_one [Finite V] {D : Digraph V}
    {t s : V} (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s)
    (ha : D.sourceSCCCount = 1) (hb : D.targetSCCCount = 1) :
    (D.insertArc t s).IsStronglyConnected := by
  have hns : ¬ D.IsStronglyConnected := fun hD ↦
    ((SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hD).2 |> ht.2.1.2
  intro u v
  have hut : ReflTransGen D.Adj u t :=
    exists_reflTransGen_to_unique_sink hW hns hb ht.2.2.1 u
  have hsv : ReflTransGen D.Adj s v :=
    exists_reflTransGen_from_unique_source hW hns ha ht.2.1 v
  exact reflTransGen_insertArc_iff.mpr (.inr ⟨hut, hsv⟩)

/-- Exact update of `sourceSCCCount` when inserting a tight arc in the case `α > 1`. -/
theorem IsTightArc.sourceSCCCount_insertArc_of_one_lt [Finite V] {D : Digraph V} {t s : V}
    (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s) (ha : 1 < D.sourceSCCCount) :
    (D.insertArc t s).sourceSCCCount = D.sourceSCCCount - 1 := by
  classical
  let D' := D.insertArc t s
  have hfin₁ : Fintype {C : D.SCC // C.IsStrictSource} := Fintype.ofFinite _
  have hfin₂ : Fintype {C : D'.SCC // C.IsStrictSource} := Fintype.ofFinite _
  have hfin₃ : Fintype {C : D.SCC // C.IsStrictSource ∧ C ≠ D.toSCC s} := Fintype.ofFinite _
  let S : {C : D.SCC // C.IsStrictSource} := ⟨D.toSCC s, ht.2.1⟩
  let f : {C : D.SCC // C.IsStrictSource ∧ C ≠ D.toSCC s} →
      {C : D'.SCC // C.IsStrictSource} := fun C ↦
    ⟨D'.toSCC (Classical.choose C.1.carrier_nonempty),
      (toSCC_insertArc_carrier_of_isStrictSource_ne C.2.1 C.2.2
        (Classical.choose_spec C.1.carrier_nonempty)).2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨C₁, hC₁, hne₁⟩ ⟨C₂, hC₂, hne₂⟩ heq ↦ ?_, fun ⟨C', hC'⟩ ↦ ?_⟩
    · have h1 := (toSCC_insertArc_carrier_of_isStrictSource_ne (t := t) (s := s)
        hC₁ hne₁ (Classical.choose_spec C₁.carrier_nonempty)).1
      have h2 := (toSCC_insertArc_carrier_of_isStrictSource_ne (t := t) (s := s)
        hC₂ hne₂ (Classical.choose_spec C₂.carrier_nonempty)).1
      exact Subtype.ext (SCC.carrier_injective D (h1.symm.trans
        ((congrArg (fun x : {C : D'.SCC // C.IsStrictSource} ↦ x.1.carrier) heq).trans h2)))
    · obtain ⟨x, rfl⟩ := D'.toSCC_surjective C'
      rcases tight_insertArc_isStrictSource_cases hW ht hC' with ⟨hstrict, hne⟩ | ⟨ha1, -⟩
      · refine ⟨⟨D.toSCC x, hstrict, hne⟩, Subtype.ext ?_⟩
        have hcar := (toSCC_insertArc_carrier_of_isStrictSource_ne (t := t) (s := s)
          hstrict hne (Classical.choose_spec (D.toSCC x).carrier_nonempty)).1
        apply SCC.carrier_injective D'
        have hx_mem : x ∈ (D'.toSCC (Classical.choose (D.toSCC x).carrier_nonempty)).carrier := by
          rw [hcar]; exact rfl
        exact (congrArg SCC.carrier (show D'.toSCC x = _ from hx_mem)).symm
      · exact (ha.ne' ha1).elim
  have hcard₁ := (Nat.card_congr (Equiv.ofBijective f hbij)).symm
  have hcard₂ : Nat.card {C : D.SCC // C.IsStrictSource ∧ C ≠ D.toSCC s} + 1 =
      Nat.card {C : D.SCC // C.IsStrictSource} := by
    let e : {C : D.SCC // C.IsStrictSource} ≃
        Option {C : D.SCC // C.IsStrictSource ∧ C ≠ D.toSCC s} :=
      { toFun := fun C ↦ if h : C.1 = D.toSCC s then none else some ⟨C.1, C.2, h⟩
        invFun := fun o ↦ match o with | none => S | some C => ⟨C.1, C.2.1⟩
        left_inv := fun C ↦ by by_cases h : C.1 = D.toSCC s <;> simp [h, S, Subtype.ext_iff]
        right_inv := fun o ↦ by
          cases o with
          | none => simp [S]
          | some C => simp [C.2.2] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card (α := Option _), Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  rw [sourceSCCCount_def, sourceSCCCount_def, hcard₁]
  omega

/-- Exact update of `sourceSCCCount` when inserting a tight arc in the case `α = 1` and `β > 1`.
-/
theorem IsTightArc.sourceSCCCount_insertArc_of_eq_one_of_target_one_lt [Finite V] {D : Digraph V}
    {t s : V} (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s)
    (ha : D.sourceSCCCount = 1) (hb : 1 < D.targetSCCCount) :
    (D.insertArc t s).sourceSCCCount = 1 := by
  let D' := D.insertArc t s
  have hns : ¬ D.IsStronglyConnected := fun hD ↦
    ((SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hD).2 |> ht.2.1.2
  have hsrc_s : (D'.toSCC s).IsSource := by
    rw [toSCC_isSource_iff_forall_reflTransGen]
    intro u _
    exact ReflTransGen.mono (D.le_insertArc t s) _ _
      (exists_reflTransGen_from_unique_source hW hns ha ht.2.1 u)
  have hnsink_s : ¬ (D'.toSCC s).IsSink := by
    rcases ht.2.2.2.2 with h1 | ⟨t', ht', hne, hst'⟩
    · exact (hb.ne' h1).elim
    · intro hsink
      have ht's_D' : ReflTransGen D'.Adj t' s :=
        (toSCC_isSink_iff_forall_reflTransGen.mp hsink) t'
          (ReflTransGen.mono (D.le_insertArc t s) _ _ hst')
      rcases reflTransGen_insertArc_iff.mp ht's_D' with ht's | ⟨ht't, _⟩
      · exact ht.2.1.2 ((show D.toSCC s = D.toSCC t' from
          ht'.1.mem_carrier_of_reflTransGen rfl ht's) ▸ ht'.1)
      · exact hne (show D.toSCC t = D.toSCC t' from
          ht'.1.mem_carrier_of_reflTransGen rfl ht't).symm
  have hsub_D : Subsingleton {C : D.SCC // C.IsStrictSource} :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [← sourceSCCCount_def, ha])
  let _ : Unique {C : D'.SCC // C.IsStrictSource} :=
    { default := ⟨D'.toSCC s, hsrc_s, hnsink_s⟩
      uniq := fun ⟨C', hC'⟩ ↦ by
        obtain ⟨x, rfl⟩ := D'.toSCC_surjective C'
        rcases tight_insertArc_isStrictSource_cases hW ht hC' with ⟨hstrict_x, hne_x⟩ | ⟨_, _, hEq⟩
        · exact (hne_x (congrArg Subtype.val (Subsingleton.elim
            (⟨D.toSCC x, hstrict_x⟩ : {C : D.SCC // C.IsStrictSource})
            ⟨D.toSCC s, ht.2.1⟩))).elim
        · exact Subtype.ext hEq }
  rw [sourceSCCCount_def, Nat.card_unique]

/-- Exact update of `sourceSCCCount` when inserting a tight arc in the case `α = 1` and `β = 1`.
-/
theorem IsTightArc.sourceSCCCount_insertArc_of_eq_one_of_target_eq_one [Finite V] {D : Digraph V}
    {t s : V} (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s)
    (ha : D.sourceSCCCount = 1) (hb : D.targetSCCCount = 1) :
    (D.insertArc t s).sourceSCCCount = 0 := by
  have h0 := (augmentationNumber_eq_zero_iff_isStronglyConnected
    (isWeaklyConnected_insertArc hW t s)).mpr
    (ht.isStronglyConnected_insertArc_of_eq_one_of_eq_one hW ha hb)
  rw [augmentationNumber_def] at h0; omega

/-- Exact update of `targetSCCCount` when inserting a tight arc in the case `β > 1`. -/
theorem IsTightArc.targetSCCCount_insertArc_of_one_lt [Finite V] {D : Digraph V} {t s : V}
    (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s) (hb : 1 < D.targetSCCCount) :
    (D.insertArc t s).targetSCCCount = D.targetSCCCount - 1 := by
  have hrev := ht.reverse.sourceSCCCount_insertArc_of_one_lt hW.reverse
    (by rwa [sourceSCCCount_reverse])
  rw [← insertArc_reverse, sourceSCCCount_reverse, sourceSCCCount_reverse] at hrev; exact hrev

/-- Exact update of `targetSCCCount` when inserting a tight arc in the case `β = 1` and `α > 1`.
-/
theorem IsTightArc.targetSCCCount_insertArc_of_eq_one_of_source_one_lt [Finite V] {D : Digraph V}
    {t s : V} (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s)
    (ha : 1 < D.sourceSCCCount) (hb : D.targetSCCCount = 1) :
    (D.insertArc t s).targetSCCCount = 1 := by
  have hrev := ht.reverse.sourceSCCCount_insertArc_of_eq_one_of_target_one_lt hW.reverse
    (by rwa [sourceSCCCount_reverse]) (by rwa [targetSCCCount_reverse])
  rw [← insertArc_reverse, sourceSCCCount_reverse] at hrev; exact hrev

/-- Exact update of `targetSCCCount` when inserting a tight arc in the case `β = 1` and `α = 1`.
-/
theorem IsTightArc.targetSCCCount_insertArc_of_eq_one_of_source_eq_one [Finite V] {D : Digraph V}
    {t s : V} (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s)
    (ha : D.sourceSCCCount = 1) (hb : D.targetSCCCount = 1) :
    (D.insertArc t s).targetSCCCount = 0 := by
  have h0 := (augmentationNumber_eq_zero_iff_isStronglyConnected
    (isWeaklyConnected_insertArc hW t s)).mpr
    (ht.isStronglyConnected_insertArc_of_eq_one_of_eq_one hW ha hb)
  rw [augmentationNumber_def] at h0; omega

/-- **Single-arc tight reduction**: inserting a tight arc `(t, s)` into a finite weakly connected
digraph `D` decreases `augmentationNumber` by exactly `1`. -/
theorem IsTightArc.augmentationNumber_insertArc [Finite V] {D : Digraph V} {t s : V}
    (hW : D.IsWeaklyConnected) (ht : D.IsTightArc t s) :
    (D.insertArc t s).augmentationNumber = D.augmentationNumber - 1 := by
  have hns : ¬ D.IsStronglyConnected := fun hD ↦
    ((SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hD).2 |> ht.2.1.2
  have ha_pos := sourceSCCCount_pos_of_not_isStronglyConnected hW hns
  have hb_pos := targetSCCCount_pos_of_not_isStronglyConnected hW hns
  rw [augmentationNumber_def, augmentationNumber_def]
  rcases Nat.eq_or_lt_of_le ha_pos with ha1 | ha_gt <;>
    rcases Nat.eq_or_lt_of_le hb_pos with hb1 | hb_gt
  · rw [ht.sourceSCCCount_insertArc_of_eq_one_of_target_eq_one hW ha1.symm hb1.symm,
      ht.targetSCCCount_insertArc_of_eq_one_of_source_eq_one hW ha1.symm hb1.symm, ← ha1, ← hb1]
    rfl
  · rw [ht.sourceSCCCount_insertArc_of_eq_one_of_target_one_lt hW ha1.symm hb_gt,
      ht.targetSCCCount_insertArc_of_one_lt hW hb_gt, ← ha1]; omega
  · rw [ht.sourceSCCCount_insertArc_of_one_lt hW ha_gt,
      ht.targetSCCCount_insertArc_of_eq_one_of_source_one_lt hW ha_gt hb1.symm, ← hb1]; omega
  · rw [ht.sourceSCCCount_insertArc_of_one_lt hW ha_gt,
      ht.targetSCCCount_insertArc_of_one_lt hW hb_gt]; omega

private def bipGraph {A B : Type*} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj x y := match x, y with
    | .inl a, .inr b => R a b | .inr b, .inl a => R a b | _, _ => False
  symm := ⟨fun {x y} h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma bipGraph_exists_deg_ge_two {A B : Type*} [Nontrivial A] [Nontrivial B]
    {R : A → B → Prop} (hconn : (bipGraph R).Preconnected) :
    ∃ (a : A) (b : B), R a b ∧ (∃ a' : A, a' ≠ a ∧ R a' b) ∧ (∃ b' : B, b' ≠ b ∧ R a b') := by
  by_contra hnone
  push Not at hnone
  have hno_len_ge_three : ∀ {u v : A ⊕ B} (p : (bipGraph R).Walk u v), p.IsPath → p.length < 3 := by
    intro u v p hp; by_contra hlen; have hge : 3 ≤ p.length := by omega
    cases p with
    | nil => simp at hge
    | @cons _ v₁ _ hadj₀ p₁ => cases p₁ with
      | nil => simp at hge
      | @cons _ v₂ _ hadj₁ p₂ => cases p₂ with
        | nil => simp at hge
        | @cons _ v₃ _ hadj₂ p₃ =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
            not_or] at hnodup
          have hu_ne_v₂ : u ≠ v₂ := hnodup.1.2.1
          have hv₁_ne_v₃ : v₁ ≠ v₃ := fun h ↦ hnodup.2.1.2 (h ▸ p₃.start_mem_support)
          cases u with
          | inl a' => cases v₁ with
            | inl _ => exact hadj₀.elim
            | inr b => cases v₂ with
              | inr _ => exact hadj₁.elim
              | inl a => cases v₃ with
                | inl _ => exact hadj₂.elim
                | inr b' =>
                  exact hnone a b hadj₁ ⟨a', fun h ↦ hu_ne_v₂ (congrArg Sum.inl h), hadj₀⟩
                    b' (fun h ↦ hv₁_ne_v₃ (congrArg Sum.inr h.symm)) hadj₂
          | inr b' => cases v₁ with
            | inr _ => exact hadj₀.elim
            | inl a => cases v₂ with
              | inl _ => exact hadj₁.elim
              | inr b => cases v₃ with
                | inr _ => exact hadj₂.elim
                | inl a' =>
                  exact hnone a b hadj₁ ⟨a', fun h ↦ hv₁_ne_v₃ (congrArg Sum.inl h.symm), hadj₂⟩
                    b' (fun h ↦ hu_ne_v₂ (congrArg Sum.inr h)) hadj₀
  obtain ⟨a₁, a₂, ha_ne⟩ := exists_pair_ne A
  obtain ⟨p, hp⟩ := hconn.exists_isPath (.inl a₁) (.inl a₂)
  have hp_len := hno_len_ge_three p hp
  have hb₀ : ∃ b₀ : B, R a₁ b₀ ∧ R a₂ b₀ := by
    cases p with
    | nil => exact (ha_ne rfl).elim
    | @cons _ x _ hx q => cases q with
      | nil => exact hx.elim
      | @cons _ _ _ hy r => cases r with
        | nil => cases x with | inl _ => exact hx.elim | inr b₀ => exact ⟨b₀, hx, hy⟩
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hp_len; omega
  obtain ⟨b₀, hb₁, hb₂⟩ := hb₀
  obtain ⟨b', hb_ne⟩ := exists_ne b₀
  obtain ⟨q, hq⟩ := hconn.exists_isPath (.inr b₀) (.inr b')
  have hq_len := hno_len_ge_three q hq
  cases q with
  | nil => exact (hb_ne.symm rfl).elim
  | @cons _ x _ hx r => cases r with
    | nil => exact hx.elim
    | @cons _ _ _ hy s => cases s with
      | nil => cases x with
        | inr _ => exact hx.elim
        | inl a' =>
          by_cases ha'₁ : a' = a₁
          · exact hnone a' b₀ hx ⟨a₂, ha'₁ ▸ ha_ne.symm, hb₂⟩ b' hb_ne hy
          · exact hnone a' b₀ hx ⟨a₁, Ne.symm ha'₁, hb₁⟩ b' hb_ne hy
      | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hq_len; omega

private lemma exists_isTightArc_of_sourceSCCCount_eq_one [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (ha1 : D.sourceSCCCount = 1) :
    ∃ t s : V, D.IsTightArc t s := by
  obtain ⟨⟨S, hS⟩, ⟨T, hT⟩⟩ := hW.exists_isStrictSource_and_isStrictSink hns
  obtain ⟨s, hs⟩ := S.carrier_nonempty
  obtain ⟨t, ht⟩ := T.carrier_nonempty
  have hs_eq : D.toSCC s = S := hs
  have ht_eq : D.toSCC t = T := ht
  have hnadj : ¬ D.Adj t s := fun hts ↦
    hS.2 ((hs_eq.symm.trans (hT.1.mem_carrier_of_adj ht hts)) ▸ hT.1)
  refine ⟨t, s, hnadj, hs_eq ▸ hS, ht_eq ▸ hT, .inl ha1, ?_⟩
  by_cases hb1 : D.targetSCCCount = 1
  · exact .inl hb1
  · have hb_pos := targetSCCCount_pos_of_not_isStronglyConnected hW hns
    have hnt : Nontrivial {C : D.SCC // C.IsStrictSink} :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [← targetSCCCount_def]; omega)
    obtain ⟨⟨T', hT'⟩, hne⟩ := exists_ne (⟨T, hT⟩ : {C : D.SCC // C.IsStrictSink})
    obtain ⟨t', ht'⟩ := T'.carrier_nonempty
    have ht'_eq : D.toSCC t' = T' := ht'
    refine .inr ⟨t', ht'_eq ▸ hT',
      fun heq ↦ hne (Subtype.ext (ht'_eq.symm.trans (heq.trans ht_eq))),
      exists_reflTransGen_from_unique_source hW hns ha1 (hs_eq ▸ hS) t'⟩

/-- **Existence of a tight arc**: every finite weakly connected digraph that is not strongly
connected possesses at least one tight arc `(t, s)`. -/
theorem IsWeaklyConnected.exists_isTightArc [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) :
    ∃ t s : V, D.IsTightArc t s := by
  by_cases ha1 : D.sourceSCCCount = 1
  · exact exists_isTightArc_of_sourceSCCCount_eq_one hW hns ha1
  · by_cases hb1 : D.targetSCCCount = 1
    · obtain ⟨t, s, ht⟩ := exists_isTightArc_of_sourceSCCCount_eq_one hW.reverse
        (by rwa [isStronglyConnected_reverse_iff]) (by rwa [sourceSCCCount_reverse])
      exact ⟨s, t, by simpa using ht.reverse⟩
    · have ha_pos := sourceSCCCount_pos_of_not_isStronglyConnected hW hns
      have hb_pos := targetSCCCount_pos_of_not_isStronglyConnected hW hns
      have hntA : Nontrivial {C : D.SCC // C.IsStrictSource} :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [← sourceSCCCount_def]; omega)
      have hntB : Nontrivial {C : D.SCC // C.IsStrictSink} :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [← targetSCCCount_def]; omega)
      let A := {C : D.SCC // C.IsStrictSource}; let B := {C : D.SCC // C.IsStrictSink}
      let R : A → B → Prop := fun a b ↦ a.1 ≤ b.1
      have hexA : ∀ v : V, ∃ a : A, a.1 ≤ D.toSCC v := fun v ↦
        let ⟨S, hS, hle⟩ := D.exists_isSource_le (D.toSCC v)
        ⟨⟨S, (SCC.isStrictSource_iff_isSource_of_not_isStronglyConnected hW hns S).mpr hS⟩, hle⟩
      have hexB : ∀ v : V, ∃ b : B, D.toSCC v ≤ b.1 := fun v ↦
        let ⟨T, hT, hle⟩ := D.exists_isSink_le (D.toSCC v)
        ⟨⟨T, (SCC.isStrictSink_iff_isSink_of_not_isStronglyConnected hW hns T).mpr hT⟩, hle⟩
      let pickA : V → A := fun v ↦ Classical.choose (hexA v)
      let pickB : V → B := fun v ↦ Classical.choose (hexB v)
      have hpickA : ∀ v : V, (pickA v).1 ≤ D.toSCC v := fun v ↦ Classical.choose_spec (hexA v)
      have hpickB : ∀ v : V, D.toSCC v ≤ (pickB v).1 := fun v ↦ Classical.choose_spec (hexB v)
      have hreach_adj : ∀ {u v : V}, D.toSimpleGraphInclusive.Adj u v →
          (bipGraph R).Reachable (.inl (pickA u)) (.inl (pickA v)) := fun {u v} huv ↦ by
        rcases huv.2 with huv' | hvu'
        · have h1 : (bipGraph R).Adj (.inl (pickA u)) (.inr (pickB v)) :=
            (hpickA u).trans ((toSCC_le_of_adj huv').trans (hpickB v))
          have h2 : (bipGraph R).Adj (.inl (pickA v)) (.inr (pickB v)) :=
            (hpickA v).trans (hpickB v)
          exact h1.reachable.trans h2.reachable.symm
        · have h1 : (bipGraph R).Adj (.inl (pickA v)) (.inr (pickB u)) :=
            (hpickA v).trans ((toSCC_le_of_adj hvu').trans (hpickB u))
          have h2 : (bipGraph R).Adj (.inl (pickA u)) (.inr (pickB u)) :=
            (hpickA u).trans (hpickB u)
          exact h2.reachable.trans h1.reachable.symm
      have hreach_V : ∀ u v : V, (bipGraph R).Reachable (.inl (pickA u)) (.inl (pickA v)) := by
        intro u v; obtain ⟨w⟩ := hW.preconnected u v
        induction w with
        | nil => exact .rfl | @cons _ _ _ hxy _ ih => exact (hreach_adj hxy).trans ih
      let rep : A ⊕ B → V := fun x ↦ match x with
        | .inl a => Classical.choose a.1.carrier_nonempty
        | .inr b => Classical.choose b.1.carrier_nonempty
      have hreach_rep : ∀ x : A ⊕ B, (bipGraph R).Reachable x (.inl (pickA (rep x))) := fun x ↦ by
        cases x with
        | inl a =>
          have hmem : rep (.inl a) ∈ a.1.carrier := Classical.choose_spec a.1.carrier_nonempty
          have heq : pickA (rep (.inl a)) = a := Subtype.ext (a.2.1.eq_of_le
            ((show D.toSCC (rep (.inl a)) = a.1 from hmem) ▸ hpickA (rep (.inl a))))
          rw [heq]
        | inr b =>
          have hmem : rep (.inr b) ∈ b.1.carrier := Classical.choose_spec b.1.carrier_nonempty
          have hadj : (bipGraph R).Adj (.inl (pickA (rep (.inr b)))) (.inr b) :=
            (hpickA (rep (.inr b))).trans (show D.toSCC (rep (.inr b)) = b.1 from hmem).le
          exact hadj.reachable.symm
      have hconn : (bipGraph R).Preconnected := fun x y ↦
        (hreach_rep x).trans ((hreach_V (rep x) (rep y)).trans (hreach_rep y).symm)
      obtain ⟨a, b, -, ⟨a', ha', ha'b⟩, ⟨b', hb', hab'⟩⟩ := bipGraph_exists_deg_ge_two hconn
      obtain ⟨s, hs⟩ := a.1.carrier_nonempty; obtain ⟨t, ht⟩ := b.1.carrier_nonempty
      obtain ⟨s', hs'⟩ := a'.1.carrier_nonempty; obtain ⟨t', ht'⟩ := b'.1.carrier_nonempty
      have hs_eq : D.toSCC s = a.1 := hs; have ht_eq : D.toSCC t = b.1 := ht
      have hs'_eq : D.toSCC s' = a'.1 := hs'; have ht'_eq : D.toSCC t' = b'.1 := ht'
      have hnadj : ¬ D.Adj t s := fun hts ↦
        a.2.2 ((hs_eq.symm.trans (b.2.1.mem_carrier_of_adj ht hts)) ▸ b.2.1)
      refine ⟨t, s, hnadj, hs_eq ▸ a.2, ht_eq ▸ b.2,
        .inr ⟨s', hs'_eq ▸ a'.2, fun h ↦ ha' (Subtype.ext (hs'_eq.symm.trans (h.trans hs_eq))),
          toSCC_le_iff.mp (hs'_eq.symm ▸ ht_eq.symm ▸ ha'b)⟩,
        .inr ⟨t', ht'_eq ▸ b'.2, fun h ↦ hb' (Subtype.ext (ht'_eq.symm.trans (h.trans ht_eq))),
          toSCC_le_iff.mp (hs_eq.symm ▸ ht'_eq.symm ▸ hab')⟩⟩

end TightArcs

section EswaranTarjan
variable {V : Type*}

/-- An arc set `E' : Set (V × V)` is an augmenting arc set for `D` if `D ⊔ ofArcSet E'` is
strongly connected. -/
def IsAugmentingArcSet (D : Digraph V) (E' : Set (V × V)) : Prop :=
  (D ⊔ ofArcSet E').IsStronglyConnected

lemma isAugmentingArcSet_def (D : Digraph V) (E' : Set (V × V)) :
    D.IsAugmentingArcSet E' = (D ⊔ ofArcSet E').IsStronglyConnected := rfl

@[grind =] theorem isAugmentingArcSet_iff {D : Digraph V} {E' : Set (V × V)} :
    D.IsAugmentingArcSet E' ↔ (D ⊔ ofArcSet E').IsStronglyConnected := .rfl

/-- An augmenting arc set remains augmenting upon adding more arcs. -/
theorem IsAugmentingArcSet.mono {D : Digraph V} {E₁ E₂ : Set (V × V)} (hsub : E₁ ⊆ E₂)
    (h : D.IsAugmentingArcSet E₁) : D.IsAugmentingArcSet E₂ :=
  IsStronglyConnected.mono (sup_le_sup_left (fun _ _ hadj ↦ hsub hadj) D) h

/-- A finite arc set `E'` is a minimum augmenting arc set for `D` if it is augmenting and has
minimum cardinality among all finite augmenting arc sets. -/
def IsMinAugmentation (D : Digraph V) (E' : Finset (V × V)) : Prop :=
  D.IsAugmentingArcSet (E' : Set (V × V)) ∧
    ∀ F : Finset (V × V), D.IsAugmentingArcSet (F : Set (V × V)) → E'.card ≤ F.card

lemma isMinAugmentation_def (D : Digraph V) (E' : Finset (V × V)) :
    D.IsMinAugmentation E' =
      (D.IsAugmentingArcSet (E' : Set (V × V)) ∧
        ∀ F : Finset (V × V), D.IsAugmentingArcSet (F : Set (V × V)) → E'.card ≤ F.card) := rfl

@[grind =] theorem isMinAugmentation_iff {D : Digraph V} {E' : Finset (V × V)} :
    D.IsMinAugmentation E' ↔
      D.IsAugmentingArcSet (E' : Set (V × V)) ∧
        ∀ F : Finset (V × V), D.IsAugmentingArcSet (F : Set (V × V)) → E'.card ≤ F.card := .rfl

private lemma sourceSCCCount_le_card_of_isAugmentingArcSet [Finite V] {D : Digraph V}
    {E' : Finset (V × V)} (hE : D.IsAugmentingArcSet (E' : Set (V × V))) :
    D.sourceSCCCount ≤ E'.card := by
  classical
  have hch : ∀ C : {C : D.SCC // C.IsStrictSource},
      ∃ e : E', e.1.2 ∈ C.1.carrier := fun C ↦ by
    have hnu : (C.1.carrier)ᶜ ≠ Set.univ := fun heq ↦
      let ⟨v, hv⟩ := C.1.carrier_nonempty; (heq ▸ Set.mem_univ v : v ∈ (C.1.carrier)ᶜ) hv
    have hne : (C.1.carrier)ᶜ.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact C.2.2 (SCC.isSink_iff_forall_adj.mpr fun _ _ _ _ ↦ h ▸ Set.mem_univ _)
    obtain ⟨u, hu, v, hv, huv⟩ := hE.exists_adj_mem_notMem hne hnu
    have hv' : v ∈ C.1.carrier := by simpa using hv
    rcases huv with hD | hmem
    · exact (hu (C.2.1.mem_carrier_of_adj hv' hD)).elim
    · exact ⟨⟨(u, v), Finset.mem_coe.mp hmem⟩, hv'⟩
  choose f hf using hch
  have hinj : Injective f := fun C₁ C₂ heq ↦
    Subtype.ext ((hf C₁).symm.trans (heq ▸ hf C₂))
  rw [sourceSCCCount_def]
  have hfin : Fintype {C : D.SCC // C.IsStrictSource} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe E']
  exact Fintype.card_le_of_injective f hinj

/-- **Eswaran–Tarjan lower bound**: any finite augmenting arc set for a finite digraph `D` has
cardinality at least `D.augmentationNumber`. -/
theorem IsAugmentingArcSet.augmentationNumber_le_card [Finite V] {D : Digraph V}
    {E' : Finset (V × V)} (hE : D.IsAugmentingArcSet (E' : Set (V × V))) :
    D.augmentationNumber ≤ E'.card := by
  classical
  have h1 : D.sourceSCCCount ≤ E'.card := sourceSCCCount_le_card_of_isAugmentingArcSet hE
  let E'' : Finset (V × V) := E'.image Prod.swap
  have hE_rev : D.reverse.IsAugmentingArcSet (E'' : Set (V × V)) := by
    intro u v
    have hrev := isStronglyConnected_reverse_iff.mpr hE u v
    have hEq : (D ⊔ ofArcSet (E' : Set (V × V))).reverse =
        D.reverse ⊔ ofArcSet (E'' : Set (V × V)) := by
      ext x y
      simp only [reverse_adj, sup_adj, ofArcSet_adj, Finset.mem_coe, E'', Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact or_congr_right ⟨fun h ↦ ⟨y, x, h, rfl, rfl⟩, by rintro ⟨a, b, hab, rfl, rfl⟩; exact hab⟩
    rwa [← hEq]
  have h2 : D.targetSCCCount ≤ E'.card := calc
    D.targetSCCCount = D.reverse.sourceSCCCount := (sourceSCCCount_reverse D).symm
    _ ≤ E''.card := sourceSCCCount_le_card_of_isAugmentingArcSet hE_rev
    _ ≤ E'.card := Finset.card_image_le
  rw [augmentationNumber_def]
  exact max_le h1 h2

/-- **Eswaran–Tarjan upper bound (optimal realization)**: every finite weakly connected digraph `D`
admits a disjoint, loopless augmenting arc set `E'` of cardinality `D.augmentationNumber`. -/
theorem IsWeaklyConnected.exists_isAugmentingArcSet_card_eq [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) :
    ∃ E' : Finset (V × V),
      Disjoint (E' : Set (V × V)) D.arcSet ∧
      (∀ e ∈ E', e.1 ≠ e.2) ∧
      D.IsAugmentingArcSet (E' : Set (V × V)) ∧
      E'.card = D.augmentationNumber := by
  classical
  have aux : ∀ n : ℕ, ∀ D : Digraph V, D.IsWeaklyConnected → D.augmentationNumber = n →
      ∃ E' : Finset (V × V), Disjoint (E' : Set (V × V)) D.arcSet ∧ (∀ e ∈ E', e.1 ≠ e.2) ∧
        D.IsAugmentingArcSet (E' : Set (V × V)) ∧ E'.card = D.augmentationNumber := by
    intro n
    induction n with
    | zero =>
      intro D hW h0
      refine ⟨∅, by simp, by simp, ?_, by simp [h0]⟩
      simpa [IsAugmentingArcSet] using (augmentationNumber_eq_zero_iff_isStronglyConnected hW).mp h0
    | succ k ih =>
      intro D hW hk
      have hns : ¬ D.IsStronglyConnected := fun hsc ↦ by
        have h0 := (augmentationNumber_eq_zero_iff_isStronglyConnected hW).mpr hsc; omega
      obtain ⟨t, s, ht⟩ := hW.exists_isTightArc hns
      have hW' := isWeaklyConnected_insertArc hW t s
      have hk' : (D.insertArc t s).augmentationNumber = k := by
        rw [ht.augmentationNumber_insertArc hW, hk]; omega
      obtain ⟨E₀, hdisj₀, hne₀, haug₀, hcard₀⟩ := ih (D.insertArc t s) hW' hk'
      have hts_notMem : (t, s) ∉ E₀ := fun hmem ↦
        Set.disjoint_left.mp hdisj₀ (Finset.mem_coe.mpr hmem) (.inr ⟨rfl, rfl⟩)
      refine ⟨insert (t, s) E₀, ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.disjoint_insert_left]
        exact ⟨ht.1, Set.disjoint_of_subset_right (fun e he ↦ D.le_insertArc t s he) hdisj₀⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he₀
        exacts [ht.ne, hne₀ e he₀]
      · have hEq : D ⊔ ofArcSet ((insert (t, s) E₀ : Finset (V × V)) : Set (V × V)) =
            D.insertArc t s ⊔ ofArcSet (E₀ : Set (V × V)) := by
          ext x y
          simp only [sup_adj, ofArcSet_adj, Finset.coe_insert, Set.mem_insert_iff,
            Prod.mk.injEq, insertArc_adj, Finset.mem_coe]
          tauto
        rw [IsAugmentingArcSet, hEq]
        exact haug₀
      · rw [Finset.card_insert_of_notMem hts_notMem, hcard₀, hk', hk]
  exact aux D.augmentationNumber D hW rfl

/-- **Eswaran–Tarjan min-max theorem**: a finite arc set `E'` is a minimum augmenting arc set for
a finite weakly connected digraph `D` iff `E'` is augmenting and `E'.card = D.augmentationNumber`.
-/
theorem isMinAugmentation_iff_card_eq_augmentationNumber [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (E' : Finset (V × V)) :
    D.IsMinAugmentation E' ↔
      D.IsAugmentingArcSet (E' : Set (V × V)) ∧ E'.card = D.augmentationNumber := by
  constructor
  · rintro ⟨hE, hmin⟩
    obtain ⟨F, -, -, hF, _⟩ := hW.exists_isAugmentingArcSet_card_eq
    have hle := hmin F hF
    have hge := hE.augmentationNumber_le_card
    exact ⟨hE, by omega⟩
  · rintro ⟨hE, hcard⟩
    refine ⟨hE, fun F hF ↦ ?_⟩
    have hge := hF.augmentationNumber_le_card
    omega

end EswaranTarjan

section TightSets
variable {V : Type*}

/-- A list `L` of ordered pairs is sequentially tight for `D` if each consecutive arc `(t, s)`
is tight for the digraph obtained by inserting all preceding arcs of `L`. -/
def IsSequentialTightList : Digraph V → List (V × V) → Prop
  | _, [] => True
  | D, (t, s) :: rest => D.IsTightArc t s ∧ (D.insertArc t s).IsSequentialTightList rest

@[simp, grind =] theorem isSequentialTightList_nil (D : Digraph V) :
    D.IsSequentialTightList [] ↔ True := .rfl

@[simp, grind =] theorem isSequentialTightList_cons (D : Digraph V) (t s : V)
    (rest : List (V × V)) :
    D.IsSequentialTightList ((t, s) :: rest) ↔
      D.IsTightArc t s ∧ (D.insertArc t s).IsSequentialTightList rest := .rfl

/-- Inserting a sequentially tight list `L` into a finite weakly connected digraph `D` reduces
`augmentationNumber` by exactly `L.length`, and `L.length ≤ D.augmentationNumber`. -/
theorem IsSequentialTightList.augmentationNumber_foldl_insertArc [Finite V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) {L : List (V × V)} (hL : D.IsSequentialTightList L) :
    (L.foldl (fun H e ↦ H.insertArc e.1 e.2) D).augmentationNumber =
        D.augmentationNumber - L.length ∧
      L.length ≤ D.augmentationNumber := by
  induction L generalizing D with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨t, s⟩ := e
    rcases (isSequentialTightList_cons D t s rest).mp hL with ⟨ht, hrest⟩
    have hns : ¬ D.IsStronglyConnected := fun hD ↦
      ((SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hD).2 |> ht.2.1.2
    have hpos : 0 < D.augmentationNumber := augmentationNumber_pos_of_not_isStronglyConnected hW hns
    have hW' := isWeaklyConnected_insertArc hW t s
    have hred := ht.augmentationNumber_insertArc hW
    obtain ⟨hfold, hlen⟩ := ih hW' hrest
    simp only [List.foldl_cons, List.length_cons]
    rw [hfold, hred]
    omega

/-- A finite set `T` of arcs is a simultaneous tight set for `D` if every arc in `T` is tight for
`D`, each arc joins distinct SCCs, and distinct arcs in `T` have endpoints in pairwise distinct
SCCs of `D`. -/
def IsSimultaneousTightSet (D : Digraph V) (T : Finset (V × V)) : Prop :=
  (∀ e ∈ T, D.IsTightArc e.1 e.2) ∧
    (∀ e ∈ T, D.toSCC e.1 ≠ D.toSCC e.2) ∧
    Pairwise (fun e₁ e₂ : T ↦
      D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.1 ∧
        D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.2 ∧
        D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.1 ∧
        D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.2)

lemma isSimultaneousTightSet_def (D : Digraph V) (T : Finset (V × V)) :
    D.IsSimultaneousTightSet T =
      ((∀ e ∈ T, D.IsTightArc e.1 e.2) ∧
        (∀ e ∈ T, D.toSCC e.1 ≠ D.toSCC e.2) ∧
        Pairwise (fun e₁ e₂ : T ↦
          D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.1 ∧
            D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.2 ∧
            D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.1 ∧
            D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.2)) := rfl

@[grind =] theorem isSimultaneousTightSet_iff {D : Digraph V} {T : Finset (V × V)} :
    D.IsSimultaneousTightSet T ↔
      (∀ e ∈ T, D.IsTightArc e.1 e.2) ∧
        (∀ e ∈ T, D.toSCC e.1 ≠ D.toSCC e.2) ∧
        Pairwise (fun e₁ e₂ : T ↦
          D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.1 ∧
            D.toSCC e₁.1.1 ≠ D.toSCC e₂.1.2 ∧
            D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.1 ∧
            D.toSCC e₁.1.2 ≠ D.toSCC e₂.1.2) := .rfl

private lemma fin_toSCC_eq_iff_of_lt {n : ℕ} {D : Digraph (Fin n)}
    (hmono : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) (u v : Fin n) :
    D.toSCC u = D.toSCC v ↔ u = v := by
  have hle : ∀ ⦃a b : Fin n⦄, ReflTransGen D.Adj a b → a ≤ b := fun a b hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans (hmono hbc).le
  rw [toSCC_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (hle h1) (hle h2), fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

private lemma natCard_scc_subtype_eq {D : Digraph V} {P : D.SCC → Prop} {k : ℕ}
    (ι : Fin k → V) (hinj : Function.Injective (fun i ↦ D.toSCC (ι i)))
    (hmem : ∀ i, P (D.toSCC (ι i)))
    (hcov : ∀ v, P (D.toSCC v) → ∃ i, D.toSCC v = D.toSCC (ι i)) :
    Nat.card {C : D.SCC // P C} = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ (⟨D.toSCC (ι i), hmem i⟩ : {C : D.SCC // P C})) :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨C, hC⟩ ↦ by
      obtain ⟨v, hv⟩ := D.toSCC_surjective C
      obtain ⟨i, hi⟩ := hcov v (hv ▸ hC)
      exact ⟨i, Subtype.ext (hi.symm.trans hv)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

private lemma toSCC_carrier_eq_singleton_of_isSource {D : Digraph V} {u : V}
    (hsrc : D.IsSource u) : (D.toSCC u).carrier = {u} := by
  ext w; simp only [SCC.mem_carrier, toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hwu, _⟩ ↦ hsrc.eq_of_reflTransGen hwu, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

private lemma toSCC_carrier_eq_singleton_of_isSink {D : Digraph V} {v : V}
    (hsink : D.IsSink v) : (D.toSCC v).carrier = {v} := by
  ext w; simp only [SCC.mem_carrier, toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hvw⟩ ↦ hsink.eq_of_reflTransGen hvw, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

private lemma toSCC_isStrictSource_of_isSource_of_adj {D : Digraph V} {u v : V}
    (hsrc : D.IsSource u) (hadj : D.Adj u v) (hne : D.toSCC v ≠ D.toSCC u) :
    (D.toSCC u).IsStrictSource := by
  have hcar := toSCC_carrier_eq_singleton_of_isSource hsrc
  refine ⟨SCC.isSource_iff_forall_adj.mpr fun w hw x hxu ↦ ?_, fun hsink ↦ ?_⟩
  · rw [hcar, Set.mem_singleton_iff] at hw; subst hw; exact (hsrc.not_adj x hxu).elim
  · exact hne (hsink.mem_carrier_of_adj rfl hadj)

private lemma toSCC_isStrictSink_of_isSink_of_adj {D : Digraph V} {u v : V}
    (hsink : D.IsSink v) (hadj : D.Adj u v) (hne : D.toSCC u ≠ D.toSCC v) :
    (D.toSCC v).IsStrictSink := by
  have hcar := toSCC_carrier_eq_singleton_of_isSink hsink
  refine ⟨SCC.isSink_iff_forall_adj.mpr fun w hw x hwx ↦ ?_, fun hsrc ↦ ?_⟩
  · rw [hcar, Set.mem_singleton_iff] at hw; subst hw; exact (hsink.not_adj x hwx).elim
  · exact hne (hsrc.mem_carrier_of_adj rfl hadj)

/-- **Separation witness (simultaneous vs. sequential tightness)**: on `Fin 6` with arcs
`{(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 5)}` and `T = {(3, 0), (4, 1)}`, `D` is weakly
connected with `D.augmentationNumber = 3`, `T` is a simultaneous tight set of size `2`, yet
inserting `T` yields `augmentationNumber = 2 ≠ 3 - 2`. -/
theorem exists_fin_six_isSimultaneousTightSet_augmentationNumber_ne :
    ∃ (D : Digraph (Fin 6)) (T : Finset (Fin 6 × Fin 6)),
      D.IsWeaklyConnected ∧ D.IsSimultaneousTightSet T ∧ T.card = 2 ∧
        D.augmentationNumber = 3 ∧
        (D ⊔ ofArcSet (T : Set (Fin 6 × Fin 6))).augmentationNumber = 2 := by
  let D : Digraph (Fin 6) := ofArcSet {(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 5)}
  let T : Finset (Fin 6 × Fin 6) := {(3, 0), (4, 1)}
  have hD_adj : ∀ u v : Fin 6, D.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) ∨
        (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) := fun u v ↦ by
    simp [D, ofArcSet_adj, Prod.mk.injEq]
  have hmono : ∀ ⦃u v : Fin 6⦄, D.Adj u v → u < v := by
    intro u v huv; rw [hD_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
  have hW : D.IsWeaklyConnected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 6, D.toSimpleGraphInclusive.Reachable x 0 := by
      have h03 : D.toSimpleGraphInclusive.Adj 0 3 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h04 : D.toSimpleGraphInclusive.Adj 0 4 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h05 : D.toSimpleGraphInclusive.Adj 0 5 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h13 : D.toSimpleGraphInclusive.Adj 1 3 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h25 : D.toSimpleGraphInclusive.Adj 2 5 := ⟨by decide, .inl (by simp [hD_adj])⟩
      intro x; fin_cases x
      exacts [.rfl, h13.reachable.trans h03.reachable.symm, h25.reachable.trans h05.reachable.symm,
        h03.reachable.symm, h04.reachable.symm, h05.reachable.symm]
    exact (h0 u).trans (h0 v).symm
  have hscc_eq : ∀ u v : Fin 6, D.toSCC u = D.toSCC v ↔ u = v := fin_toSCC_eq_iff_of_lt hmono
  have hsrc_0 : (D.toSCC 0).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj
    (fun u hu ↦ by rw [hD_adj] at hu; fin_cases u <;> simp at hu)
    (by simp [hD_adj] : D.Adj 0 3) (by simp [hscc_eq])
  have hsrc_1 : (D.toSCC 1).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj
    (fun u hu ↦ by rw [hD_adj] at hu; fin_cases u <;> simp at hu)
    (by simp [hD_adj] : D.Adj 1 3) (by simp [hscc_eq])
  have hsrc_2 : (D.toSCC 2).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj
    (fun u hu ↦ by rw [hD_adj] at hu; fin_cases u <;> simp at hu)
    (by simp [hD_adj] : D.Adj 2 5) (by simp [hscc_eq])
  have hsink_3 : (D.toSCC 3).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hD_adj] at hw; fin_cases w <;> simp at hw)
    (by simp [hD_adj] : D.Adj 0 3) (by simp [hscc_eq])
  have hsink_4 : (D.toSCC 4).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hD_adj] at hw; fin_cases w <;> simp at hw)
    (by simp [hD_adj] : D.Adj 0 4) (by simp [hscc_eq])
  have hsink_5 : (D.toSCC 5).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hD_adj] at hw; fin_cases w <;> simp at hw)
    (by simp [hD_adj] : D.Adj 0 5) (by simp [hscc_eq])
  have htight30 : D.IsTightArc 3 0 := ⟨by simp [hD_adj], hsrc_0, hsink_3,
    .inr ⟨1, hsrc_1, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩,
    .inr ⟨4, hsink_4, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩⟩
  have htight41 : D.IsTightArc 4 1 := ⟨by simp [hD_adj], hsrc_1, hsink_4,
    .inr ⟨0, hsrc_0, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩,
    .inr ⟨3, hsink_3, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩⟩
  have hsim : D.IsSimultaneousTightSet T := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      exacts [htight30, (Finset.mem_singleton.mp he').symm ▸ htight41]
    · intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · simp [hscc_eq]
      · rw [Finset.mem_singleton.mp he']; simp [hscc_eq]
    · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · obtain rfl := Finset.mem_singleton.mp he₂'; simp [hscc_eq]
      · obtain rfl := Finset.mem_singleton.mp he₁'; simp [hscc_eq]
      · exact (hne (Subtype.ext ((Finset.mem_singleton.mp he₁').trans
          (Finset.mem_singleton.mp he₂').symm))).elim
  have hD_alpha : D.sourceSCCCount = 3 := natCard_scc_subtype_eq ![0, 1, 2]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> assumption) (fun v hv ↦ by
      fin_cases v; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩,
        (hv.2 hsink_3.1).elim, (hv.2 hsink_4.1).elim, (hv.2 hsink_5.1).elim])
  have hD_beta : D.targetSCCCount = 3 := natCard_scc_subtype_eq ![3, 4, 5]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> assumption) (fun v hv ↦ by
      fin_cases v; exacts [(hv.2 hsrc_0.1).elim, (hv.2 hsrc_1.1).elim, (hv.2 hsrc_2.1).elim,
        ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])
  have hD_aug : D.augmentationNumber = 3 := by rw [augmentationNumber_def, hD_alpha, hD_beta]; rfl
  let D' := D ⊔ ofArcSet (T : Set (Fin 6 × Fin 6))
  have hD'_adj : ∀ u v : Fin 6, D'.Adj u v ↔
      D.Adj u v ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) := fun u v ↦ by
    simp [D', T, ofArcSet_adj, Prod.mk.injEq]
  have hSCC_01 : D'.toSCC 1 = D'.toSCC 0 := toSCC_eq_iff.mpr
    ⟨(ReflTransGen.single (by simp [hD'_adj, hD_adj] : D'.Adj 1 3)).tail
        (by simp [hD'_adj] : D'.Adj 3 0),
      (ReflTransGen.single (by simp [hD'_adj, hD_adj] : D'.Adj 0 4)).tail
        (by simp [hD'_adj] : D'.Adj 4 1)⟩
  have hSCC_03 : D'.toSCC 3 = D'.toSCC 0 := toSCC_eq_iff.mpr
    ⟨ReflTransGen.single (by simp [hD'_adj] : D'.Adj 3 0),
      ReflTransGen.single (by simp [hD'_adj, hD_adj] : D'.Adj 0 3)⟩
  have hSCC_04 : D'.toSCC 4 = D'.toSCC 0 := toSCC_eq_iff.mpr
    ⟨((ReflTransGen.single (by simp [hD'_adj] : D'.Adj 4 1)).tail
        (by simp [hD'_adj, hD_adj] : D'.Adj 1 3)).tail (by simp [hD'_adj] : D'.Adj 3 0),
      ReflTransGen.single (by simp [hD'_adj, hD_adj] : D'.Adj 0 4)⟩
  have hno_in2 : D'.IsSource 2 := fun u hu ↦ by
    rw [hD'_adj, hD_adj] at hu; fin_cases u <;> simp at hu
  have hno_out5 : D'.IsSink 5 := fun w hw ↦ by
    rw [hD'_adj, hD_adj] at hw; fin_cases w <;> simp at hw
  have hSCC2 := toSCC_carrier_eq_singleton_of_isSource hno_in2
  have hSCC5 := toSCC_carrier_eq_singleton_of_isSink hno_out5
  have hsrc'0 : (D'.toSCC 0).IsStrictSource := by
    refine ⟨SCC.isSource_iff_forall_adj.mpr fun w hw u huw ↦ ?_, fun hsink ↦ ?_⟩
    · have hw_eq : w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 := by
        fin_cases w
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exfalso; have h20 : (0 : Fin 6) ∈ (D'.toSCC 2).carrier := hw.symm
          rw [hSCC2] at h20; simp at h20
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
        · exfalso; have h50 : (0 : Fin 6) ∈ (D'.toSCC 5).carrier := hw.symm
          rw [hSCC5] at h50; simp at h50
      rcases hw_eq with rfl | rfl | rfl | rfl <;>
        · rw [hD'_adj, hD_adj] at huw; fin_cases u <;> simp_all [SCC.mem_carrier]
    · have h05' : (0 : Fin 6) ∈ (D'.toSCC 5).carrier :=
        (hsink.mem_carrier_of_adj rfl (by simp [hD'_adj, hD_adj] : D'.Adj 0 5)).symm
      rw [hSCC5] at h05'; simp at h05'
  have hne02 : D'.toSCC 0 ≠ D'.toSCC 2 := fun h ↦ by
    have h0' : (0 : Fin 6) ∈ (D'.toSCC 2).carrier := h; rw [hSCC2] at h0'; simp at h0'
  have hsrc'2 : (D'.toSCC 2).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj hno_in2
    (by simp [hD'_adj, hD_adj] : D'.Adj 2 5)
    (fun h ↦ by have h5' : (5 : Fin 6) ∈ (D'.toSCC 2).carrier := h; rw [hSCC2] at h5'; simp at h5')
  have hsink'5 : (D'.toSCC 5).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj hno_out5
    (by simp [hD'_adj, hD_adj] : D'.Adj 0 5)
    (fun h ↦ by have h0' : (0 : Fin 6) ∈ (D'.toSCC 5).carrier := h; rw [hSCC5] at h0'; simp at h0')
  have hD'_alpha : D'.sourceSCCCount = 2 := natCard_scc_subtype_eq ![0, 2]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> assumption) (fun v hv ↦ by
      fin_cases v; exacts [⟨0, rfl⟩, ⟨0, hSCC_01⟩, ⟨1, rfl⟩, ⟨0, hSCC_03⟩,
        ⟨0, hSCC_04⟩, (hv.2 hsink'5.1).elim])
  have hD'_beta : D'.targetSCCCount = 1 := natCard_scc_subtype_eq ![5]
    (fun i j _ ↦ Subsingleton.elim i j) (fun i ↦ by fin_cases i; exact hsink'5) (fun v hv ↦ by
      fin_cases v; exacts [(hv.2 hsrc'0.1).elim, (hv.2 (hSCC_01 ▸ hsrc'0.1)).elim,
        (hv.2 hsrc'2.1).elim, (hv.2 (hSCC_03 ▸ hsrc'0.1)).elim,
        (hv.2 (hSCC_04 ▸ hsrc'0.1)).elim, ⟨0, rfl⟩])
  have hD'_aug : D'.augmentationNumber = 2 := by
    rw [augmentationNumber_def, hD'_alpha, hD'_beta]; rfl
  exact ⟨D, T, hW, hsim, by decide, hD_aug, hD'_aug⟩

/-- **Positive nontrivial sequential witness**: on `Fin 4` with arcs
`{(0, 2), (0, 3), (1, 2), (1, 3)}`, the list `[(2, 0), (3, 1)]` is sequentially tight and produces
a strongly connected digraph with `augmentationNumber = 0`. -/
theorem exists_fin_four_isSequentialTightList :
    ∃ (D : Digraph (Fin 4)) (L : List (Fin 4 × Fin 4)),
      D.IsWeaklyConnected ∧ D.augmentationNumber = 2 ∧ L.length = 2 ∧
        D.IsSequentialTightList L ∧
        (L.foldl (fun H e ↦ H.insertArc e.1 e.2) D).IsStronglyConnected ∧
        (L.foldl (fun H e ↦ H.insertArc e.1 e.2) D).augmentationNumber = 0 := by
  let D : Digraph (Fin 4) := ofArcSet {(0, 2), (0, 3), (1, 2), (1, 3)}
  let L : List (Fin 4 × Fin 4) := [(2, 0), (3, 1)]
  have hD_adj : ∀ u v : Fin 4, D.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) := fun u v ↦ by
    simp [D, ofArcSet_adj, Prod.mk.injEq]
  have hmono : ∀ ⦃u v : Fin 4⦄, D.Adj u v → u < v := by
    intro u v huv; rw [hD_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
  have hW : D.IsWeaklyConnected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, D.toSimpleGraphInclusive.Reachable x 0 := by
      have h02 : D.toSimpleGraphInclusive.Adj 0 2 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h03 : D.toSimpleGraphInclusive.Adj 0 3 := ⟨by decide, .inl (by simp [hD_adj])⟩
      have h12 : D.toSimpleGraphInclusive.Adj 1 2 := ⟨by decide, .inl (by simp [hD_adj])⟩
      intro x; fin_cases x
      exacts [.rfl, h12.reachable.trans h02.reachable.symm, h02.reachable.symm, h03.reachable.symm]
    exact (h0 u).trans (h0 v).symm
  have hscc_eq : ∀ u v : Fin 4, D.toSCC u = D.toSCC v ↔ u = v := fin_toSCC_eq_iff_of_lt hmono
  have hsrc_0 : (D.toSCC 0).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj
    (fun u hu ↦ by rw [hD_adj] at hu; fin_cases u <;> simp at hu)
    (by simp [hD_adj] : D.Adj 0 2) (by simp [hscc_eq])
  have hsrc_1 : (D.toSCC 1).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj
    (fun u hu ↦ by rw [hD_adj] at hu; fin_cases u <;> simp at hu)
    (by simp [hD_adj] : D.Adj 1 2) (by simp [hscc_eq])
  have hsink_2 : (D.toSCC 2).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hD_adj] at hw; fin_cases w <;> simp at hw)
    (by simp [hD_adj] : D.Adj 0 2) (by simp [hscc_eq])
  have hsink_3 : (D.toSCC 3).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hD_adj] at hw; fin_cases w <;> simp at hw)
    (by simp [hD_adj] : D.Adj 0 3) (by simp [hscc_eq])
  have hD_alpha : D.sourceSCCCount = 2 := natCard_scc_subtype_eq ![0, 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> assumption) (fun v hv ↦ by
      fin_cases v; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, (hv.2 hsink_2.1).elim, (hv.2 hsink_3.1).elim])
  have hD_beta : D.targetSCCCount = 2 := natCard_scc_subtype_eq ![2, 3]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> assumption) (fun v hv ↦ by
      fin_cases v; exacts [(hv.2 hsrc_0.1).elim, (hv.2 hsrc_1.1).elim, ⟨0, rfl⟩, ⟨1, rfl⟩])
  have hD_aug : D.augmentationNumber = 2 := by rw [augmentationNumber_def, hD_alpha, hD_beta]; rfl
  have htight20 : D.IsTightArc 2 0 := ⟨by simp [hD_adj], hsrc_0, hsink_2,
    .inr ⟨1, hsrc_1, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩,
    .inr ⟨3, hsink_3, by simp [hscc_eq], ReflTransGen.single (by simp [hD_adj])⟩⟩
  let D₁ := D.insertArc 2 0
  have hD₁_adj : ∀ u v : Fin 4, D₁.Adj u v ↔ D.Adj u v ∨ (u = 2 ∧ v = 0) := fun _ _ ↦ .rfl
  have hD₁_alpha : D₁.sourceSCCCount = 1 := by
    rw [htight20.sourceSCCCount_insertArc_of_one_lt hW (by rw [hD_alpha]; decide), hD_alpha]
  have hD₁_beta : D₁.targetSCCCount = 1 := by
    rw [htight20.targetSCCCount_insertArc_of_one_lt hW (by rw [hD_beta]; decide), hD_beta]
  have hno_in1 : D₁.IsSource 1 := fun u hu ↦ by
    rw [hD₁_adj, hD_adj] at hu; fin_cases u <;> simp at hu
  have hno_out3 : D₁.IsSink 3 := fun w hw ↦ by
    rw [hD₁_adj, hD_adj] at hw; fin_cases w <;> simp at hw
  have hSCC1 := toSCC_carrier_eq_singleton_of_isSource hno_in1
  have hSCC3 := toSCC_carrier_eq_singleton_of_isSink hno_out3
  have hsrc'1 : (D₁.toSCC 1).IsStrictSource := toSCC_isStrictSource_of_isSource_of_adj hno_in1
    (by simp [hD₁_adj, hD_adj] : D₁.Adj 1 2)
    (fun h ↦ by have h2' : (2 : Fin 4) ∈ (D₁.toSCC 1).carrier := h; rw [hSCC1] at h2'; simp at h2')
  have hsink'3 : (D₁.toSCC 3).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj hno_out3
    (by simp [hD₁_adj, hD_adj] : D₁.Adj 0 3)
    (fun h ↦ by have h0' : (0 : Fin 4) ∈ (D₁.toSCC 3).carrier := h; rw [hSCC3] at h0'; simp at h0')
  have htight31 : D₁.IsTightArc 3 1 :=
    ⟨by simp [hD₁_adj, hD_adj], hsrc'1, hsink'3, .inl hD₁_alpha, .inl hD₁_beta⟩
  have hL : D.IsSequentialTightList L :=
    (isSequentialTightList_cons D 2 0 [(3, 1)]).mpr
      ⟨htight20, (isSequentialTightList_cons D₁ 3 1 []).mpr ⟨htight31, trivial⟩⟩
  have hfold_sc : (L.foldl (fun H e ↦ H.insertArc e.1 e.2) D).IsStronglyConnected :=
    htight31.isStronglyConnected_insertArc_of_eq_one_of_eq_one
      (isWeaklyConnected_insertArc hW 2 0) hD₁_alpha hD₁_beta
  have hfold_aug : (L.foldl (fun H e ↦ H.insertArc e.1 e.2) D).augmentationNumber = 0 :=
    (hL.augmentationNumber_foldl_insertArc hW).1.trans (by rw [hD_aug]; rfl)
  exact ⟨D, L, hW, hD_aug, rfl, hL, hfold_sc, hfold_aug⟩

end TightSets

end Digraph
