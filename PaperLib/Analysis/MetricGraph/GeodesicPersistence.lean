module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.Geodesic
public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.Analysis.MetricGraph.OppositeFiltration

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vertex-Rooted Geodesic Extended Persistence Diagrams and Generic Chord Pairing

Develops vertex-rooted geodesic extended persistence diagrams of metric multigraphs in
`AlgebraicTopology.PlanarDiagramSpace` via opposite-filtration elder-rule pairing on binary cycle
spaces: submodule filtrations, 4-term multiplicities, $2\delta$ stability, `CombIso` invariance,
shortest-path spanning trees, generic/strictly generic chord-indexed diagram representations,
canonical graph computations, and nontrivial bridge-graph witnesses.

## Main declarations

- Submodules & diagram: `geodesicSublevel`, `geodesicStrictSublevel`, `geodesicSuperlevel`,
  `geodesicStrictSuperlevel`, `vertexGeodesicDiagram`,
  `count_offDiagMultiset_vertexGeodesicDiagram`, `card_offDiag_vertexGeodesicDiagram_eq_finrank`,
  `card_offDiag_vertexGeodesicDiagram_eq_bettiNumber`, `vertexGeodesicDiagram_eq_empty_iff`
- Stability & invariance: `dist_vertexGeodesicDiagram_le_two_mul_of_same_skeleton`,
  `dist_vertexGeodesicDiagram_le_two_mul_dist`, `CombIso.geodesicEdgeMax_bEdgeEquiv`,
  `CombIso.geodesicEdgeMin_bEdgeEquiv`, `CombIso.vertexGeodesicDiagram_eq`
- Spanning tree & chords: `isSpanningTree_shortestPathTree`,
  `geodesicEdgeMax_of_mem_shortestPathTree`,
  `geodesicEdgeMax_lt_of_mem_chainSupport_fundamentalCycle`,
  `chainLength_fundamentalCycle_le_two_mul_geodesicEdgeMax`, `chainGeodesicMax_fundamentalCycle`,
  `exists_chord_geodesicEdgeMax_eq`, `geodesicEdgeMax_lt_chainGeodesicMax_of_mem_shortestPathTree`
- Generic chord representation: `sortedChordEquiv`, `sortedChord`, `sortedChordThresholds`,
  `sortedChordBasis`, `genericChordFiltration`, `genericChordPairing`, `genericChordSlot`,
  `genericChordBirth`, `genericChordPoint`, `genericChordDiagram`,
  `vertexGeodesicDiagram_eq_genericChordDiagram`, `exists_cycle_realizing_genericChordPoint`,
  `exists_vertex_geodesicDist_eq_genericChordBirth`, `exists_genericChordPoint_of_ne_zero`,
  `strictMono_genericChordPoint_snd`, `existsUnique_chord_geodesicEdgeMax_eq`,
  `chainGeodesicMin_le_genericChordBirth_of_max_eq`
- Canonical graphs & witnesses: `vertexGeodesicDiagram_trivialTree`,
  `vertexGeodesicDiagram_segmentGraph`, `isGenericFrom_bouquetGraph`,
  `vertexGeodesicDiagram_bouquetGraph`, `vertexGeodesicDiagram_cycleGraph`,
  `exists_strictlyGeneric_vertexGeodesicDiagram_nontrivial`,
  `exists_generic_not_strictlyGeneric_vertexGeodesicDiagram_nontrivial`
-/

@[expose] public section

namespace MetricGraph

open AlgebraicTopology PlanarDiagramSpace Submodule

/-! ### Private opposite-filtration helpers -/

private lemma chainSupport_nonempty_of_ne_zero {V BEdge Ray : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Ray} {z : G.cycleSpace} (hz : z ≠ 0) :
    (chainSupport z.1).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hz (Subtype.ext ((chainSupport_eq_empty_iff _).mp h))

private lemma exists_sortedMaxThresholds_eq_aux {E : Type*} [Fintype E] (M : E → ℝ) (e : E) :
    ∃ i : Fin (Fintype.card E), sortedMaxThresholds M i = M e :=
  ⟨(Tuple.sort (M ∘ (Fintype.equivFin E).symm)).symm (Fintype.equivFin E e), by
    rw [sortedMaxThresholds_def]; simp⟩

private lemma exists_sortedMinThresholds_eq_aux {E : Type*} [Fintype E]
    (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (e : E) :
    ∃ q : Fin (Fintype.card E + 1), sortedMinThresholds m hm q = m e :=
  ⟨((Tuple.sort (m ∘ (Fintype.equivFin E).symm)).symm (Fintype.equivFin E e)).succ, by
    rw [sortedMinThresholds_def, Fin.cases_succ]; simp⟩

private lemma jumpSubmodule_weightSublevel_aux {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (M : E → ℝ) (P : ℝ → Prop)
    (hdown : ∀ {x y : ℝ}, x ≤ y → P y → P x) :
    (⨆ (i : Fin (Fintype.card E)) (_ : P (sortedMaxThresholds M i)),
        weightSublevelFiltration Z M i.succ) = supportFilterSubmodule Z (fun e ↦ P (M e)) := by
  classical
  refine le_antisymm (iSup₂_le fun i hi _ hz e he ↦ hdown (hz e he) hi) fun z hz ↦ ?_
  by_cases hz0 : z = 0; · exact hz0.symm ▸ Submodule.zero_mem _
  obtain ⟨e₀, he₀⟩ : ∃ e : E, z.1 e ≠ 0 := by by_contra! h; exact hz0 (Subtype.ext (funext h))
  let S : Finset E := Finset.univ.filter fun e ↦ z.1 e ≠ 0
  obtain ⟨eStar, heS, hmax⟩ :=
    S.exists_max_image M ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨i, hi⟩ := exists_sortedMaxThresholds_eq_aux M eStar
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
    (hi ▸ hz eStar (Finset.mem_filter.mp heS).2) ?_)
  rw [weightSublevelFiltration_succ, mem_sublevelSubmodule_iff]
  exact fun e he ↦ hi ▸ hmax e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

private lemma jumpSubmodule_weightSuperlevel_aux {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) (m : E → ℝ) (hm : ∀ e, 0 ≤ m e) (P : ℝ → Prop)
    (hup : ∀ {x y : ℝ}, x ≤ y → P x → P y) :
    (⨆ (q : Fin (Fintype.card E + 1)) (_ : P (sortedMinThresholds m hm q)),
        weightSuperlevelFamily Z m hm q) = supportFilterSubmodule Z (fun e ↦ P (m e)) := by
  classical
  refine le_antisymm (iSup₂_le fun q hq _ hz e he ↦ hup (hz e he) hq) fun z hz ↦ ?_
  by_cases hz0 : z = 0; · exact hz0.symm ▸ Submodule.zero_mem _
  obtain ⟨e₀, he₀⟩ : ∃ e : E, z.1 e ≠ 0 := by by_contra! h; exact hz0 (Subtype.ext (funext h))
  let S : Finset E := Finset.univ.filter fun e ↦ z.1 e ≠ 0
  obtain ⟨eStar, heS, hmin⟩ :=
    S.exists_min_image m ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨q, hq⟩ := exists_sortedMinThresholds_eq_aux m hm eStar
  refine Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem
    (hq ▸ hz eStar (Finset.mem_filter.mp heS).2) ?_)
  rw [weightSuperlevelFamily_apply, mem_superlevelSubmodule_iff]
  exact fun e he ↦ hq ▸ hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

private lemma weightDeathElderPairing_fst_lt_snd {K E : Type*} [DivisionRing K] [Fintype E]
    (Z : Submodule K (E → K)) {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e < M e)
    (s : (weightDeathElderPairing Z hm (fun e ↦ (hmM e).le)).filtration.StepSlot) :
    ((weightDeathElderPairing Z hm (fun e ↦ (hmM e).le)).pointFamily s).1 <
      ((weightDeathElderPairing Z hm (fun e ↦ (hmM e).le)).pointFamily s).2 := by
  let F := weightSublevelFiltration Z M; let D := weightSuperlevelFamily Z m hm
  let q := F.oppositePartnerIndex D (weightSuperlevelFamily_zero Z m hm) s
  have hpos : 0 < (F.restrict (D q)).stepMultiplicity s.1 :=
    (Nat.zero_le _).trans_lt
      (F.lt_stepMultiplicity_restrict_oppositePartnerIndex D (weightSuperlevelFamily_zero Z m hm) s)
  have hnot : ¬ (F.restrict (D q)) s.1.succ ≤ (F.restrict (D q)) s.1.castSucc := fun hle ↦ by
    have := Submodule.finrank_mono hle
    rw [FiniteFiltration.stepMultiplicity_def] at hpos; omega
  obtain ⟨z, hz_succ, hz_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hne : z.1.1 ≠ 0 := fun h0 ↦ hz_not (by
    rw [show z = 0 from Subtype.ext (Subtype.ext h0)]; exact Submodule.zero_mem _)
  obtain ⟨e, he⟩ : ∃ e : E, z.1.1 e ≠ 0 := by by_contra! h; exact hne (funext h)
  exact (z.2 e he).trans_lt ((hmM e).trans_le (hz_succ e he))

private lemma ofOppositeWeightPair_eq_of_submodule_eq {K E : Type*} [DivisionRing K] [Fintype E]
    {Z₁ Z₂ : Submodule K (E → K)} (hZ : Z₁ = Z₂)
    {M m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M e) :
    ofOppositeWeightPair Z₁ hm hmM = ofOppositeWeightPair Z₂ hm hmM := by subst hZ; rfl

/-! ### 1. Vertex-Rooted Geodesic Opposite-Filtration Submodules and Diagram -/

section VertexGeodesicDiagram

variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)
  [Fact G.IsPreconnected]

/-- Closed upward geodesic sublevel submodule $U_{\le d}(G, v_0) \le Z_1(G; \mathbb{F}_2)$. -/
noncomputable def geodesicSublevel (v₀ : V) (d : ℝ) : Submodule (ZMod 2) G.cycleSpace :=
  sublevelSubmodule G.cycleSpace (G.geodesicEdgeMax v₀) d
lemma geodesicSublevel_def (v₀ : V) (d : ℝ) :
    G.geodesicSublevel v₀ d = sublevelSubmodule G.cycleSpace (G.geodesicEdgeMax v₀) d := rfl
@[simp, grind =] lemma mem_geodesicSublevel_iff {v₀ : V} {d : ℝ} {z : G.cycleSpace} :
    z ∈ G.geodesicSublevel v₀ d ↔ ∀ e : BEdge, z.1 e ≠ 0 → G.geodesicEdgeMax v₀ e ≤ d :=
  mem_sublevelSubmodule_iff
lemma mem_geodesicSublevel_iff_chainGeodesicMax_le {v₀ : V} {d : ℝ} {z : G.cycleSpace}
    (hz : z ≠ 0) : z ∈ G.geodesicSublevel v₀ d ↔ G.chainGeodesicMax v₀ z.1 ≤ d := by
  have hne := chainSupport_nonempty_of_ne_zero hz
  refine ⟨fun h ↦ ?_, fun h e he ↦
    (G.geodesicEdgeMax_le_chainGeodesicMax v₀ (mem_chainSupport_iff.mpr he)).trans h⟩
  simp only [G.chainGeodesicMax_def, hne, ↓reduceDIte]
  exact Finset.sup'_le hne _ fun e he ↦ h e (mem_chainSupport_iff.mp he)
lemma geodesicSublevel_mono (v₀ : V) : Monotone (G.geodesicSublevel v₀) :=
  fun _ _ h _ hz e he ↦ (hz e he).trans h

/-- Strict upward geodesic sublevel submodule $U_{< d}(G, v_0) \le Z_1(G; \mathbb{F}_2)$. -/
noncomputable def geodesicStrictSublevel (v₀ : V) (d : ℝ) : Submodule (ZMod 2) G.cycleSpace :=
  strictSublevelSubmodule G.cycleSpace (G.geodesicEdgeMax v₀) d
lemma geodesicStrictSublevel_def (v₀ : V) (d : ℝ) :
    G.geodesicStrictSublevel v₀ d =
      strictSublevelSubmodule G.cycleSpace (G.geodesicEdgeMax v₀) d := rfl
@[simp, grind =] lemma mem_geodesicStrictSublevel_iff {v₀ : V} {d : ℝ} {z : G.cycleSpace} :
    z ∈ G.geodesicStrictSublevel v₀ d ↔ ∀ e : BEdge, z.1 e ≠ 0 → G.geodesicEdgeMax v₀ e < d :=
  mem_strictSublevelSubmodule_iff
lemma mem_geodesicStrictSublevel_iff_chainGeodesicMax_lt {v₀ : V} {d : ℝ} {z : G.cycleSpace}
    (hz : z ≠ 0) : z ∈ G.geodesicStrictSublevel v₀ d ↔ G.chainGeodesicMax v₀ z.1 < d := by
  have hne := chainSupport_nonempty_of_ne_zero hz
  refine ⟨fun h ↦ ?_, fun h e he ↦
    (G.geodesicEdgeMax_le_chainGeodesicMax v₀ (mem_chainSupport_iff.mpr he)).trans_lt h⟩
  simp only [G.chainGeodesicMax_def, hne, ↓reduceDIte]
  exact (Finset.sup'_lt_iff hne).mpr fun e he ↦ h e (mem_chainSupport_iff.mp he)
lemma geodesicStrictSublevel_le_geodesicSublevel (v₀ : V) (d : ℝ) :
    G.geodesicStrictSublevel v₀ d ≤ G.geodesicSublevel v₀ d := fun _ hz e he ↦ (hz e he).le
lemma geodesicStrictSublevel_mono (v₀ : V) : Monotone (G.geodesicStrictSublevel v₀) :=
  fun _ _ h _ hz e he ↦ (hz e he).trans_le h

/-- Closed downward geodesic superlevel submodule $W_{\ge b}(G, v_0) \le Z_1(G; \mathbb{F}_2)$. -/
noncomputable def geodesicSuperlevel (v₀ : V) (b : ℝ) : Submodule (ZMod 2) G.cycleSpace :=
  superlevelSubmodule G.cycleSpace (G.geodesicEdgeMin v₀) b
lemma geodesicSuperlevel_def (v₀ : V) (b : ℝ) :
    G.geodesicSuperlevel v₀ b = superlevelSubmodule G.cycleSpace (G.geodesicEdgeMin v₀) b := rfl
@[simp, grind =] lemma mem_geodesicSuperlevel_iff {v₀ : V} {b : ℝ} {z : G.cycleSpace} :
    z ∈ G.geodesicSuperlevel v₀ b ↔ ∀ e : BEdge, z.1 e ≠ 0 → b ≤ G.geodesicEdgeMin v₀ e :=
  mem_superlevelSubmodule_iff
lemma mem_geodesicSuperlevel_iff_le_chainGeodesicMin {v₀ : V} {b : ℝ} {z : G.cycleSpace}
    (hz : z ≠ 0) : z ∈ G.geodesicSuperlevel v₀ b ↔ b ≤ G.chainGeodesicMin v₀ z.1 := by
  have hne := chainSupport_nonempty_of_ne_zero hz
  refine ⟨fun h ↦ ?_, fun h e he ↦
    h.trans (G.chainGeodesicMin_le_geodesicEdgeMin v₀ (mem_chainSupport_iff.mpr he))⟩
  simp only [G.chainGeodesicMin_def, hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ fun e he ↦ h e (mem_chainSupport_iff.mp he)
lemma geodesicSuperlevel_anti (v₀ : V) : Antitone (G.geodesicSuperlevel v₀) :=
  fun _ _ h _ hz e he ↦ h.trans (hz e he)

/-- Strict downward geodesic superlevel submodule $W_{> b}(G, v_0) \le Z_1(G; \mathbb{F}_2)$. -/
noncomputable def geodesicStrictSuperlevel (v₀ : V) (b : ℝ) : Submodule (ZMod 2) G.cycleSpace :=
  strictSuperlevelSubmodule G.cycleSpace (G.geodesicEdgeMin v₀) b
lemma geodesicStrictSuperlevel_def (v₀ : V) (b : ℝ) :
    G.geodesicStrictSuperlevel v₀ b =
      strictSuperlevelSubmodule G.cycleSpace (G.geodesicEdgeMin v₀) b := rfl
@[simp, grind =] lemma mem_geodesicStrictSuperlevel_iff {v₀ : V} {b : ℝ} {z : G.cycleSpace} :
    z ∈ G.geodesicStrictSuperlevel v₀ b ↔ ∀ e : BEdge, z.1 e ≠ 0 → b < G.geodesicEdgeMin v₀ e :=
  mem_strictSuperlevelSubmodule_iff
lemma mem_geodesicStrictSuperlevel_iff_lt_chainGeodesicMin {v₀ : V} {b : ℝ} {z : G.cycleSpace}
    (hz : z ≠ 0) : z ∈ G.geodesicStrictSuperlevel v₀ b ↔ b < G.chainGeodesicMin v₀ z.1 := by
  have hne := chainSupport_nonempty_of_ne_zero hz
  refine ⟨fun h ↦ ?_, fun h e he ↦
    h.trans_le (G.chainGeodesicMin_le_geodesicEdgeMin v₀ (mem_chainSupport_iff.mpr he))⟩
  simp only [G.chainGeodesicMin_def, hne, ↓reduceDIte]
  exact (Finset.lt_inf'_iff hne).mpr fun e he ↦ h e (mem_chainSupport_iff.mp he)
lemma geodesicStrictSuperlevel_le_geodesicSuperlevel (v₀ : V) (b : ℝ) :
    G.geodesicStrictSuperlevel v₀ b ≤ G.geodesicSuperlevel v₀ b := fun _ hz e he ↦ (hz e he).le
lemma geodesicStrictSuperlevel_anti (v₀ : V) : Antitone (G.geodesicStrictSuperlevel v₀) :=
  fun _ _ h _ hz e he ↦ h.trans_lt (hz e he)

/-- Vertex-rooted geodesic extended persistence diagram $\mathrm{Dg}_1(G, v_0) \in \mathcal{D}_1$
defined via `ofOppositeWeightPair` from the geodesic edge extrema $(M_{v_0}, m_{v_0})$. -/
noncomputable def vertexGeodesicDiagram (v₀ : V) : PlanarDiagramSpace :=
  ofOppositeWeightPair G.cycleSpace
    (G.geodesicEdgeMin_nonneg v₀) (fun e ↦ (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).le)
lemma vertexGeodesicDiagram_def (v₀ : V) :
    G.vertexGeodesicDiagram v₀ = ofOppositeWeightPair G.cycleSpace
      (G.geodesicEdgeMin_nonneg v₀) (fun e ↦ (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).le) := rfl

/-- Exact 4-term inclusion-exclusion multiplicity formula for off-diagonal points `(b, d)`
(`b ≠ d`) of `G.vertexGeodesicDiagram v₀`. -/
theorem count_offDiagMultiset_vertexGeodesicDiagram [DecidableEq (ℝ × ℝ)]
    (v₀ : V) {b d : ℝ} (hbd : b ≠ d) :
    Multiset.count (b, d) (PlanarDiagramSpace.offDiagMultiset (G.vertexGeodesicDiagram v₀)) =
      (Module.finrank (ZMod 2) ↥(G.geodesicSublevel v₀ d ⊓ G.geodesicSuperlevel v₀ b) -
        Module.finrank (ZMod 2) ↥(G.geodesicStrictSublevel v₀ d ⊓ G.geodesicSuperlevel v₀ b)) -
      (Module.finrank (ZMod 2) ↥(G.geodesicSublevel v₀ d ⊓ G.geodesicStrictSuperlevel v₀ b) -
        Module.finrank (ZMod 2)
          ↥(G.geodesicStrictSublevel v₀ d ⊓ G.geodesicStrictSuperlevel v₀ b)) := by
  have hle : (weightSublevelFiltration G.cycleSpace (G.geodesicEdgeMax v₀)).jumpSubmoduleLE
      (sortedMaxThresholds (G.geodesicEdgeMax v₀)) d = G.geodesicSublevel v₀ d :=
    jumpSubmodule_weightSublevel_aux _ _ (· ≤ d) fun h1 h2 ↦ h1.trans h2
  have hlt : (weightSublevelFiltration G.cycleSpace (G.geodesicEdgeMax v₀)).jumpSubmoduleLT
      (sortedMaxThresholds (G.geodesicEdgeMax v₀)) d = G.geodesicStrictSublevel v₀ d :=
    jumpSubmodule_weightSublevel_aux _ _ (· < d) fun h1 h2 ↦ h1.trans_lt h2
  have hge : jumpSubmoduleGE (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
      (G.geodesicEdgeMin_nonneg v₀))
      (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)) b =
      G.geodesicSuperlevel v₀ b :=
    jumpSubmodule_weightSuperlevel_aux _ _ _ (b ≤ ·) fun h1 h2 ↦ h2.trans h1
  have hgt : jumpSubmoduleGT (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
      (G.geodesicEdgeMin_nonneg v₀))
      (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)) b =
      G.geodesicStrictSuperlevel v₀ b :=
    jumpSubmodule_weightSuperlevel_aux _ _ _ (b < ·) fun h1 h2 ↦ h2.trans_le h1
  rw [G.vertexGeodesicDiagram_def, ofOppositeWeightPair_def, offDiagMultiset_ofFamily,
    weightDeathElderPairing_def,
    DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq
      (weightSublevelFiltration G.cycleSpace (G.geodesicEdgeMax v₀))
      (sortedMaxThresholds (G.geodesicEdgeMax v₀))
      (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
      (weightSuperlevelFamily_zero _ _ _) (antitone_weightSuperlevelFamily _ _ _)
      (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
      (weightOppositeFiltration_compat G.cycleSpace (G.geodesicEdgeMin_nonneg v₀)
        (fun e ↦ (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).le)) hbd,
    hle, hlt, hge, hgt]

/-- Every paired point of `G.vertexGeodesicDiagram v₀` satisfies `b < d`, so its off-diagonal
multiset cardinality equals `Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem card_offDiag_vertexGeodesicDiagram_eq_finrank (v₀ : V) :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset (G.vertexGeodesicDiagram v₀)) =
      Module.finrank (ZMod 2) G.cycleSpace := by
  classical
  let P := weightDeathElderPairing G.cycleSpace (G.geodesicEdgeMin_nonneg v₀)
    (fun e ↦ (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).le)
  have hlt : ∀ s : P.filtration.StepSlot, (P.pointFamily s).1 ≠ (P.pointFamily s).2 := fun s ↦
    ne_of_lt (weightDeathElderPairing_fst_lt_snd G.cycleSpace (G.geodesicEdgeMin_nonneg v₀)
      (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀) s)
  rw [G.vertexGeodesicDiagram_def, ofOppositeWeightPair_def, offDiagMultiset_ofFamily,
    AlgebraicTopology.offDiagMultiset_def, Multiset.filter_eq_self.mpr fun p hp ↦ by
      obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hp; exact hlt s, Multiset.card_map]
  exact P.filtration.card_stepSlot

/-- On a finite-vertex preconnected graph, the off-diagonal cardinality equals `G.bettiNumber`. -/
theorem card_offDiag_vertexGeodesicDiagram_eq_bettiNumber [Fintype V] (v₀ : V) :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset (G.vertexGeodesicDiagram v₀)) =
      G.bettiNumber := by
  rw [G.card_offDiag_vertexGeodesicDiagram_eq_finrank v₀]
  exact G.finrank_cycleSpace_eq_bettiNumber ⟨⟨v₀⟩, Fact.out⟩

/-- `G.vertexGeodesicDiagram v₀` is the empty diagram if and only if `G.cycleSpace = ⊥`. -/
theorem vertexGeodesicDiagram_eq_empty_iff (v₀ : V) :
    G.vertexGeodesicDiagram v₀ = PlanarDiagramSpace.empty ↔ G.cycleSpace = ⊥ := by
  refine ⟨fun hemp ↦ ?_, fun hbot ↦ offDiagMultiset_injective ?_⟩
  · have hc : Multiset.card (PlanarDiagramSpace.offDiagMultiset (G.vertexGeodesicDiagram v₀)) = 0 :=
      by rw [hemp, offDiagMultiset_empty, Multiset.card_zero]
    rwa [G.card_offDiag_vertexGeodesicDiagram_eq_finrank v₀, Submodule.finrank_eq_zero] at hc
  · rw [offDiagMultiset_empty, ← Multiset.card_eq_zero,
      G.card_offDiag_vertexGeodesicDiagram_eq_finrank v₀, hbot, finrank_bot]

/-- Any graph with `G.cycleSpace = ⊥` has empty vertex geodesic diagram. -/
theorem vertexGeodesicDiagram_eq_empty_of_cycleSpace_eq_bot (v₀ : V) (hbot : G.cycleSpace = ⊥) :
    G.vertexGeodesicDiagram v₀ = PlanarDiagramSpace.empty :=
  (G.vertexGeodesicDiagram_eq_empty_iff v₀).mpr hbot

/-- Any finite-vertex preconnected graph with `G.bettiNumber = 0` has empty vertex diagram. -/
theorem vertexGeodesicDiagram_eq_empty_of_bettiNumber_eq_zero [Fintype V] (v₀ : V)
    (hβ : G.bettiNumber = 0) : G.vertexGeodesicDiagram v₀ = PlanarDiagramSpace.empty :=
  G.vertexGeodesicDiagram_eq_empty_of_cycleSpace_eq_bot v₀
    ((G.cycleSpace_eq_bot_iff_bettiNumber_eq_zero ⟨⟨v₀⟩, Fact.out⟩).mpr hβ)

end VertexGeodesicDiagram

/-! ### 2. Stability and `CombIso` Invariance -/

section StabilityAndCombIso

/-- Sharp $2\delta$ planar $\ell_1$ bottleneck stability on graphs sharing the same bounded-edge
incidence skeleton `(V, BEdge, src, tgt)`. -/
theorem dist_vertexGeodesicDiagram_le_two_mul_of_same_skeleton
    {V BEdge Ray : Type*} [Fintype BEdge]
    {G₁ G₂ : MetricGraph V BEdge Ray} [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (hsrc : G₁.src = G₂.src) (htgt : G₁.tgt = G₂.tgt) (v₁ v₂ : V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hMax : ∀ e : BEdge, |G₁.geodesicEdgeMax v₁ e - G₂.geodesicEdgeMax v₂ e| ≤ δ)
    (hMin : ∀ e : BEdge, |G₁.geodesicEdgeMin v₁ e - G₂.geodesicEdgeMin v₂ e| ≤ δ) :
    dist (G₁.vertexGeodesicDiagram v₁) (G₂.vertexGeodesicDiagram v₂) ≤ 2 * δ := by
  rw [G₁.vertexGeodesicDiagram_def, G₂.vertexGeodesicDiagram_def,
    ofOppositeWeightPair_eq_of_submodule_eq (cycleSpace_eq_of_src_tgt hsrc htgt).symm]
  exact dist_ofOppositeWeightPair_le_two_mul G₁.cycleSpace
    (G₁.geodesicEdgeMin_nonneg v₁) (fun e ↦ (G₁.geodesicEdgeMin_lt_geodesicEdgeMax v₁ e).le)
    (G₂.geodesicEdgeMin_nonneg v₂) (fun e ↦ (G₂.geodesicEdgeMin_lt_geodesicEdgeMax v₂ e).le)
    hδ hMax hMin

/-- Vertex-level $2$-Lipschitz bottleneck stability under moving the base vertex. -/
theorem dist_vertexGeodesicDiagram_le_two_mul_dist {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (v₁ v₂ : V) :
    dist (G.vertexGeodesicDiagram v₁) (G.vertexGeodesicDiagram v₂) ≤
      2 * dist (Point.vertex v₁ : G.Point) (.vertex v₂) :=
  dist_vertexGeodesicDiagram_le_two_mul_of_same_skeleton rfl rfl v₁ v₂ dist_nonneg
    (G.abs_geodesicEdgeMax_sub_le v₁ v₂) (G.abs_geodesicEdgeMin_sub_le v₁ v₂)

private lemma CombIso.map_supportFilterSubmodule {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) {P₁ : BEdge₁ → Prop} {P₂ : BEdge₂ → Prop}
    (hP : ∀ e : BEdge₁, P₂ (φ.bEdgeEquiv e) ↔ P₁ e) :
    Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
      (supportFilterSubmodule G₁.cycleSpace P₁) = supportFilterSubmodule G₂.cycleSpace P₂ := by
  ext z₂; rw [Submodule.mem_map, mem_supportFilterSubmodule_iff]
  refine ⟨?_, fun hz₂ ↦ ⟨φ.cycleSpaceEquiv.symm z₂, fun e₁ he₁ ↦ (hP e₁).mp
    (hz₂ (φ.bEdgeEquiv e₁) he₁), φ.cycleSpaceEquiv.apply_symm_apply z₂⟩⟩
  rintro ⟨z₁, hz₁, rfl⟩ e₂ he₂
  simpa [Equiv.apply_symm_apply] using (hP (φ.bEdgeEquiv.symm e₂)).mpr (hz₁ _ he₂)

section CombIsoInvariance

variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

private lemma CombIso.dist_vertex_eq (φ : G₁.CombIso G₂) (u v : V₁) :
    dist (Point.vertex (φ.vEquiv u) : G₂.Point) (.vertex (φ.vEquiv v)) =
      dist (Point.vertex u : G₁.Point) (.vertex v) := by
  rw [← φ.toIsometryEquiv_vertex u, ← φ.toIsometryEquiv_vertex v, φ.toIsometryEquiv.dist_eq]

/-- Combinatorial isomorphisms preserve `geodesicEdgeMax`. -/
@[simp, grind =] theorem CombIso.geodesicEdgeMax_bEdgeEquiv (φ : G₁.CombIso G₂) (v₀ : V₁)
    (e : BEdge₁) :
    G₂.geodesicEdgeMax (φ.vEquiv v₀) (φ.bEdgeEquiv e) = G₁.geodesicEdgeMax v₀ e := by
  rw [G₂.geodesicEdgeMax_def, G₁.geodesicEdgeMax_def, φ.edgeLen_bEdgeEquiv e]
  rcases φ.endpoints_or e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht, φ.dist_vertex_eq v₀ (G₁.src e), φ.dist_vertex_eq v₀ (G₁.tgt e)]
  · rw [hs, ht, φ.dist_vertex_eq v₀ (G₁.tgt e), φ.dist_vertex_eq v₀ (G₁.src e)]; ring

/-- Combinatorial isomorphisms preserve `geodesicEdgeMin`. -/
@[simp, grind =] theorem CombIso.geodesicEdgeMin_bEdgeEquiv (φ : G₁.CombIso G₂) (v₀ : V₁)
    (e : BEdge₁) :
    G₂.geodesicEdgeMin (φ.vEquiv v₀) (φ.bEdgeEquiv e) = G₁.geodesicEdgeMin v₀ e := by
  rw [G₂.geodesicEdgeMin_def, G₁.geodesicEdgeMin_def]
  rcases φ.endpoints_or e with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht, φ.dist_vertex_eq v₀ (G₁.src e), φ.dist_vertex_eq v₀ (G₁.tgt e)]
  · rw [hs, ht, φ.dist_vertex_eq v₀ (G₁.tgt e), φ.dist_vertex_eq v₀ (G₁.src e), min_comm]

/-- Combinatorial isomorphisms carry `geodesicSublevel` to `geodesicSublevel`. -/
theorem CombIso.map_geodesicSublevel [Fintype BEdge₁] [Fintype BEdge₂]
    (φ : G₁.CombIso G₂) (v₀ : V₁) (d : ℝ) :
    Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
      (G₁.geodesicSublevel v₀ d) = G₂.geodesicSublevel (φ.vEquiv v₀) d :=
  φ.map_supportFilterSubmodule fun e ↦ by rw [φ.geodesicEdgeMax_bEdgeEquiv v₀ e]

/-- Combinatorial isomorphisms carry `geodesicStrictSublevel` to `geodesicStrictSublevel`. -/
theorem CombIso.map_geodesicStrictSublevel [Fintype BEdge₁] [Fintype BEdge₂]
    (φ : G₁.CombIso G₂) (v₀ : V₁) (d : ℝ) :
    Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
      (G₁.geodesicStrictSublevel v₀ d) = G₂.geodesicStrictSublevel (φ.vEquiv v₀) d :=
  φ.map_supportFilterSubmodule fun e ↦ by rw [φ.geodesicEdgeMax_bEdgeEquiv v₀ e]

/-- Combinatorial isomorphisms carry `geodesicSuperlevel` to `geodesicSuperlevel`. -/
theorem CombIso.map_geodesicSuperlevel [Fintype BEdge₁] [Fintype BEdge₂]
    (φ : G₁.CombIso G₂) (v₀ : V₁) (b : ℝ) :
    Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
      (G₁.geodesicSuperlevel v₀ b) = G₂.geodesicSuperlevel (φ.vEquiv v₀) b :=
  φ.map_supportFilterSubmodule fun e ↦ by rw [φ.geodesicEdgeMin_bEdgeEquiv v₀ e]

/-- Combinatorial isomorphisms carry `geodesicStrictSuperlevel` to `geodesicStrictSuperlevel`. -/
theorem CombIso.map_geodesicStrictSuperlevel [Fintype BEdge₁] [Fintype BEdge₂]
    (φ : G₁.CombIso G₂) (v₀ : V₁) (b : ℝ) :
    Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
      (G₁.geodesicStrictSuperlevel v₀ b) = G₂.geodesicStrictSuperlevel (φ.vEquiv v₀) b :=
  φ.map_supportFilterSubmodule fun e ↦ by rw [φ.geodesicEdgeMin_bEdgeEquiv v₀ e]

/-- Exact invariance of `vertexGeodesicDiagram` under combinatorial metric-graph isomorphisms. -/
theorem CombIso.vertexGeodesicDiagram_eq [Fintype BEdge₁] [Fintype BEdge₂]
    (φ : G₁.CombIso G₂) (v₀ : V₁) :
    G₂.vertexGeodesicDiagram (φ.vEquiv v₀) = G₁.vertexGeodesicDiagram v₀ := by
  classical
  apply offDiagMultiset_injective; ext ⟨b, d⟩
  by_cases hbd : b ≠ d
  · rw [G₂.count_offDiagMultiset_vertexGeodesicDiagram (φ.vEquiv v₀) hbd,
      G₁.count_offDiagMultiset_vertexGeodesicDiagram v₀ hbd]
    have hdim : ∀ (U₁ W₁ : Submodule (ZMod 2) G₁.cycleSpace)
        (U₂ W₂ : Submodule (ZMod 2) G₂.cycleSpace),
        Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace) U₁ = U₂ →
        Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace) W₁ = W₂ →
        Module.finrank (ZMod 2) ↥(U₂ ⊓ W₂) = Module.finrank (ZMod 2) ↥(U₁ ⊓ W₁) := by
      intro U₁ W₁ U₂ W₂ hU hW
      have hinf : Submodule.map (φ.cycleSpaceEquiv : G₁.cycleSpace →ₗ[ZMod 2] G₂.cycleSpace)
          (U₁ ⊓ W₁) = U₂ ⊓ W₂ := by
        rw [← hU, ← hW]; ext x; simp only [Submodule.mem_map, Submodule.mem_inf]
        exact ⟨by rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨y, hy1, rfl⟩, ⟨y, hy2, rfl⟩⟩,
          by rintro ⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩
             have := φ.cycleSpaceEquiv.injective (h1.trans h2.symm); subst this
             exact ⟨y1, ⟨hy1, hy2⟩, h1⟩⟩
      rw [← hinf]; exact LinearEquiv.finrank_map_eq φ.cycleSpaceEquiv (U₁ ⊓ W₁)
    rw [hdim _ _ _ _ (φ.map_geodesicSublevel v₀ d) (φ.map_geodesicSuperlevel v₀ b),
      hdim _ _ _ _ (φ.map_geodesicStrictSublevel v₀ d) (φ.map_geodesicSuperlevel v₀ b),
      hdim _ _ _ _ (φ.map_geodesicSublevel v₀ d) (φ.map_geodesicStrictSuperlevel v₀ b),
      hdim _ _ _ _ (φ.map_geodesicStrictSublevel v₀ d) (φ.map_geodesicStrictSuperlevel v₀ b)]
  · rw [G₂.vertexGeodesicDiagram_def, G₁.vertexGeodesicDiagram_def,
      ofOppositeWeightPair_def, ofOppositeWeightPair_def, offDiagMultiset_ofFamily,
      offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_def,
      AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter, Multiset.count_filter,
      ite_eq_right hbd, ite_eq_right hbd]

end CombIsoInvariance
end StabilityAndCombIso

/-! ### 3. Shortest-Path Spanning Trees and Fundamental Cycle Geodesic Maxima -/

section ShortestPathTreeSpanning

private lemma walk_inEdgeSet_iff_mem_edges {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {T : Finset BEdge} {u v : V} (p : G.Walk u v) : p.InEdgeSet T ↔ ∀ e ∈ p.edges, e ∈ T := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

private lemma walk_endpoints_dist_le_of_rev {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {w z : V} (r : G.Walk w z) :
    r.length = dist (Point.vertex w : G.Point) (.vertex z) → ∀ e ∈ r.edges,
      dist (Point.vertex z : G.Point) (.vertex (G.src e)) ≤
        dist (Point.vertex z : G.Point) (.vertex w) ∧
      dist (Point.vertex z : G.Point) (.vertex (G.tgt e)) ≤
        dist (Point.vertex z : G.Point) (.vertex w) := by
  induction r with
  | nil _ => intro _ _ he; simp at he
  | @consFwd _ _ z' e hs ht q ih =>
    intro hr e' he'; subst hs ht; rw [Walk.length_consFwd] at hr
    have htri := dist_triangle (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) (.vertex z')
    have hle := G.dist_src_tgt_le_edgeLen e; have hqg := G.dist_vertex_le_walk_length q
    have hq : q.length = dist (Point.vertex (G.tgt e) : G.Point) (.vertex z') := by linarith
    have hd : dist (Point.vertex z' : G.Point) (.vertex (G.tgt e)) ≤
        dist (Point.vertex z' : G.Point) (.vertex (G.src e)) := by
      rw [dist_comm (.vertex z' : G.Point), dist_comm (.vertex z' : G.Point)]
      linarith [G.edgeLen_nonneg e]
    rcases List.mem_cons.mp he' with rfl | hm
    · exact ⟨le_rfl, hd⟩
    · have h := ih hq e' hm; exact ⟨h.1.trans hd, h.2.trans hd⟩
  | @consBwd _ _ z' e ht hs q ih =>
    intro hr e' he'; subst hs ht; rw [Walk.length_consBwd] at hr
    have htri := dist_triangle (Point.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) (.vertex z')
    have hle : dist (Point.vertex (G.tgt e) : G.Point) (.vertex (G.src e)) ≤ G.edgeLen e := by
      rw [dist_comm]; exact G.dist_src_tgt_le_edgeLen e
    have hqg := G.dist_vertex_le_walk_length q
    have hq : q.length = dist (Point.vertex (G.src e) : G.Point) (.vertex z') := by linarith
    have hd : dist (Point.vertex z' : G.Point) (.vertex (G.src e)) ≤
        dist (Point.vertex z' : G.Point) (.vertex (G.tgt e)) := by
      rw [dist_comm (.vertex z' : G.Point), dist_comm (.vertex z' : G.Point)]
      linarith [G.edgeLen_nonneg e]
    rcases List.mem_cons.mp he' with rfl | hm
    · exact ⟨hd, le_rfl⟩
    · have h := ih hq e' hm; exact ⟨h.1.trans hd, h.2.trans hd⟩

section FiniteSpanningTree

variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)
  [Fact G.IsPreconnected]

/-- For every tree edge `e ∈ G.shortestPathTree v₀`, `G.geodesicEdgeMax v₀ e` equals the maximum
of the geodesic distances of its two endpoints. -/
theorem geodesicEdgeMax_of_mem_shortestPathTree (v₀ : V) {e : BEdge}
    (he : e ∈ G.shortestPathTree v₀) :
    G.geodesicEdgeMax v₀ e =
      max (dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)))
        (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))) := by
  have habs := (G.mem_shortestPathTree_iff_abs_sub_eq v₀ e).mp he
  rw [G.geodesicEdgeMax_def, ← habs]
  set a := dist (Point.vertex v₀ : G.Point) (.vertex (G.src e))
  set b := dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e))
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring

/-- For every non-tree chord `e ∉ G.shortestPathTree v₀`, `dist (.vertex v₀) (.vertex (G.src e))`
is strictly less than `G.geodesicEdgeMax v₀ e`. -/
theorem dist_src_lt_geodesicEdgeMax_of_notMem (v₀ : V) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    dist (Point.vertex v₀ : G.Point) (.vertex (G.src e)) < G.geodesicEdgeMax v₀ e := by
  have := abs_lt.mp ((G.notMem_shortestPathTree_iff_abs_sub_lt v₀ e).mp he)
  rw [G.geodesicEdgeMax_def]; linarith

/-- For every non-tree chord `e ∉ G.shortestPathTree v₀`, `dist (.vertex v₀) (.vertex (G.tgt e))`
is strictly less than `G.geodesicEdgeMax v₀ e`. -/
theorem dist_tgt_lt_geodesicEdgeMax_of_notMem (v₀ : V) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt e)) < G.geodesicEdgeMax v₀ e := by
  have := abs_lt.mp ((G.notMem_shortestPathTree_iff_abs_sub_lt v₀ e).mp he)
  rw [G.geodesicEdgeMax_def]; linarith

section WithFintypeV
variable [Fintype V]

/-- On a finite generic vertex-rooted graph, `G.shortestPathTree v₀` is a spanning tree. -/
theorem isSpanningTree_shortestPathTree {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    G.IsSpanningTree (G.shortestPathTree v₀) := by
  refine ⟨⟨⟨v₀⟩, Fact.out⟩, fun u v ↦ ?_, G.card_shortestPathTree hgen⟩
  obtain ⟨pu, _, hpu⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ u
  obtain ⟨pv, _, hpv⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ v
  exact ⟨pu.reverse.append pv, by
    rw [Walk.inEdgeSet_append, Walk.inEdgeSet_reverse, walk_inEdgeSet_iff_mem_edges,
      walk_inEdgeSet_iff_mem_edges]; exact ⟨hpu, hpv⟩⟩

private lemma fundamentalCycle_eq_shortest_paths {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {e : BEdge} (he : e ∉ G.shortestPathTree v₀) :
    ∃ (ps : G.Walk v₀ (G.src e)) (pt : G.Walk v₀ (G.tgt e)),
      G.IsShortestWalk ps ∧ G.IsShortestWalk pt ∧
      (∀ e' ∈ ps.edges, e' ∈ G.shortestPathTree v₀) ∧
      (∀ e' ∈ pt.edges, e' ∈ G.shortestPathTree v₀) ∧
      G.fundamentalCycle (G.shortestPathTree v₀) (G.isSpanningTree_shortestPathTree hgen) e =
        ⟨(Walk.consFwd e rfl rfl (pt.reverse.append ps)).toChain,
          (Walk.consFwd e rfl rfl (pt.reverse.append ps)).toChain_mem_cycleSpace⟩ := by
  classical
  let T := G.shortestPathTree v₀; let hT := G.isSpanningTree_shortestPathTree hgen
  obtain ⟨ps, hps, hpsT⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ (G.src e)
  obtain ⟨pt, hpt, hptT⟩ := G.exists_walk_shortestPathTree_eq_dist v₀ (G.tgt e)
  have htree : (pt.reverse.append ps).InEdgeSet T := by
    rw [Walk.inEdgeSet_append, Walk.inEdgeSet_reverse, walk_inEdgeSet_iff_mem_edges,
      walk_inEdgeSet_iff_mem_edges]; exact ⟨hptT, hpsT⟩
  let c : G.cycleSpace := ⟨(Walk.consFwd e rfl rfl (pt.reverse.append ps)).toChain,
    (Walk.consFwd e rfl rfl (pt.reverse.append ps)).toChain_mem_cycleSpace⟩
  have hsupp : chainSupport c.1 ⊆ insert e T := fun e' he' ↦ by
    have hm := chainSupport_add_subset (pt.reverse.append ps).toChain (singleChain e) he'
    rw [Finset.mem_union, chainSupport_singleChain, Finset.mem_singleton] at hm
    exact hm.elim (fun h ↦ Finset.mem_insert_of_mem (Walk.chainSupport_toChain_subset htree h))
      (· ▸ Finset.mem_insert_self e T)
  have hce : c.1 e = 1 := by
    have h0 : (pt.reverse.append ps).toChain e = 0 := by
      by_contra hne
      exact he (Walk.chainSupport_toChain_subset htree (mem_chainSupport_iff.mpr hne))
    change ((pt.reverse.append ps).toChain + singleChain e) e = 1
    rw [Pi.add_apply, h0, zero_add, singleChain_self]
  exact ⟨ps, pt, hps, hpt, hpsT, hptT, (G.fundamentalCycle_unique hT he hsupp hce).symm⟩

/-- Every tree edge `e' ≠ e` in the support of the fundamental cycle of a chord
`e ∉ G.shortestPathTree v₀` satisfies `G.geodesicEdgeMax v₀ e' < G.geodesicEdgeMax v₀ e`. -/
theorem geodesicEdgeMax_lt_of_mem_chainSupport_fundamentalCycle {v₀ : V}
    (hgen : G.IsGenericFrom v₀) {e e' : BEdge} (he : e ∉ G.shortestPathTree v₀)
    (he' : e' ∈ chainSupport
      (G.fundamentalCycle (G.shortestPathTree v₀) (G.isSpanningTree_shortestPathTree hgen) e).1)
    (hne : e' ≠ e) :
    G.geodesicEdgeMax v₀ e' < G.geodesicEdgeMax v₀ e := by
  classical
  obtain ⟨ps, pt, hps, hpt, hpsT, hptT, hfc⟩ := G.fundamentalCycle_eq_shortest_paths hgen he
  rw [hfc] at he'
  have hsub := chainSupport_add_subset (pt.reverse.append ps).toChain (singleChain e) he'
  rw [Finset.mem_union, chainSupport_singleChain, Finset.mem_singleton] at hsub
  have hmem : e' ∈ chainSupport (pt.reverse.append ps).toChain := hsub.resolve_right hne
  rw [Walk.toChain_append] at hmem
  have hsub2 := chainSupport_add_subset pt.reverse.toChain ps.toChain hmem
  rw [Finset.mem_union, Walk.toChain_reverse] at hsub2
  have hwalk : ∀ {w : V} (p : G.Walk v₀ w), e' ∈ chainSupport p.toChain → e' ∈ p.edges := by
    intro _ p hp
    exact List.mem_toFinset.mp (Walk.chainSupport_toChain_subset
      ((walk_inEdgeSet_iff_mem_edges p).mpr fun _ hx ↦ List.mem_toFinset.mpr hx) hp)
  rcases hsub2.symm.imp (hwalk ps) (hwalk pt) with h1 | h2
  · have hend := walk_endpoints_dist_le_of_rev G ps.reverse
      (by rw [Walk.length_reverse, dist_comm]; exact hps) e'
      (by rw [Walk.edges_reverse]; exact List.mem_reverse.mpr h1)
    rw [G.geodesicEdgeMax_of_mem_shortestPathTree v₀ (hpsT e' h1)]
    exact (max_le hend.1 hend.2).trans_lt (G.dist_src_lt_geodesicEdgeMax_of_notMem v₀ he)
  · have hend := walk_endpoints_dist_le_of_rev G pt.reverse
      (by rw [Walk.length_reverse, dist_comm]; exact hpt) e'
      (by rw [Walk.edges_reverse]; exact List.mem_reverse.mpr h2)
    rw [G.geodesicEdgeMax_of_mem_shortestPathTree v₀ (hptT e' h2)]
    exact (max_le hend.1 hend.2).trans_lt (G.dist_tgt_lt_geodesicEdgeMax_of_notMem v₀ he)

/-- The metric length of the fundamental cycle of a non-tree chord `e ∉ G.shortestPathTree v₀`
is at most `2 * G.geodesicEdgeMax v₀ e`. -/
theorem chainLength_fundamentalCycle_le_two_mul_geodesicEdgeMax {v₀ : V}
    (hgen : G.IsGenericFrom v₀) {e : BEdge} (he : e ∉ G.shortestPathTree v₀) :
    G.chainLength
        (G.fundamentalCycle (G.shortestPathTree v₀) (G.isSpanningTree_shortestPathTree hgen) e).1 ≤
      2 * G.geodesicEdgeMax v₀ e := by
  obtain ⟨ps, pt, hps, hpt, _, _, hfc⟩ := G.fundamentalCycle_eq_shortest_paths hgen he
  rw [hfc]
  refine (G.chainLength_walk_toChain_le (Walk.consFwd e rfl rfl (pt.reverse.append ps))).trans ?_
  rw [Walk.length_consFwd, Walk.length_append, Walk.length_reverse,
    (G.isShortestWalk_iff pt).mp hpt, (G.isShortestWalk_iff ps).mp hps, G.geodesicEdgeMax_def]
  linarith

/-- The chain geodesic maximum of `G.fundamentalCycle (G.shortestPathTree v₀) _ e` equals
`G.geodesicEdgeMax v₀ e` for every non-tree chord `e`. -/
theorem chainGeodesicMax_fundamentalCycle {v₀ : V} (hgen : G.IsGenericFrom v₀) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    G.chainGeodesicMax v₀
      (G.fundamentalCycle (G.shortestPathTree v₀) (G.isSpanningTree_shortestPathTree hgen) e).1 =
      G.geodesicEdgeMax v₀ e := by
  classical
  let hT := G.isSpanningTree_shortestPathTree hgen
  have he_mem : e ∈ chainSupport (G.fundamentalCycle (G.shortestPathTree v₀) hT e).1 := by
    rw [mem_chainSupport_iff, G.fundamentalCycle_apply_self hT he]; exact one_ne_zero
  have hne : (chainSupport (G.fundamentalCycle (G.shortestPathTree v₀) hT e).1).Nonempty :=
    ⟨e, he_mem⟩
  refine le_antisymm ?_ (G.geodesicEdgeMax_le_chainGeodesicMax v₀ he_mem)
  simp only [G.chainGeodesicMax_def, hne, ↓reduceDIte]
  exact Finset.sup'_le hne _ fun e' he' ↦ if h : e' = e then h ▸ le_rfl else
    (G.geodesicEdgeMax_lt_of_mem_chainSupport_fundamentalCycle hgen he he' h).le

private lemma exists_chord_mem_fundamentalCycle_of_mem_chainSupport {v₀ : V}
    (hgen : G.IsGenericFrom v₀) {z : G.cycleSpace} {e' : BEdge} (he' : e' ∈ chainSupport z.1) :
    ∃ e : BEdge, e ∉ G.shortestPathTree v₀ ∧ z.1 e = 1 ∧
      e' ∈ chainSupport (G.fundamentalCycle (G.shortestPathTree v₀)
        (G.isSpanningTree_shortestPathTree hgen) e).1 := by
  classical
  let hT := G.isSpanningTree_shortestPathTree hgen
  have hsum : z.1 e' = ∑ e ∈ (G.shortestPathTree v₀)ᶜ.filter (fun e ↦ z.1 e = 1),
      (G.fundamentalCycle (G.shortestPathTree v₀) hT e).1 e' := by
    conv_lhs => rw [congrFun (congrArg Subtype.val (G.eq_sum_filter_fundamentalCycle hT z)) e']
    simp [Finset.sum_apply]
  have hne' : z.1 e' ≠ 0 := mem_chainSupport_iff.mp he'
  rw [hsum] at hne'
  obtain ⟨e, he_ch, he'_fc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  rcases Finset.mem_filter.mp he_ch with ⟨he_compl, he_val⟩
  exact ⟨e, Finset.mem_compl.mp he_compl, he_val, mem_chainSupport_iff.mpr he'_fc⟩

end WithFintypeV

/-- Every nonzero binary cycle `z : G.cycleSpace` on a finite generic vertex-rooted graph attains
its geodesic maximum `G.chainGeodesicMax v₀ z.1` at some non-tree chord `e ∈ chainSupport z.1`. -/
theorem exists_chord_geodesicEdgeMax_eq [Finite V] {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {z : G.cycleSpace} (hz : z ≠ 0) :
    ∃ e : BEdge, e ∈ chainSupport z.1 ∧ e ∉ G.shortestPathTree v₀ ∧
      G.geodesicEdgeMax v₀ e = G.chainGeodesicMax v₀ z.1 := by
  classical
  cases nonempty_fintype V
  let T := G.shortestPathTree v₀; let hT := G.isSpanningTree_shortestPathTree hgen
  let chords : Finset BEdge := (Tᶜ).filter fun e ↦ z.1 e = 1
  have hch_ne : chords.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply hz
    rw [G.eq_sum_filter_fundamentalCycle hT z]
    change ∑ e ∈ chords, G.fundamentalCycle T hT e = 0; rw [h, Finset.sum_empty]
  obtain ⟨eStar, heStar_mem, heStar_max⟩ :=
    chords.exists_max_image (G.geodesicEdgeMax v₀) hch_ne
  rcases Finset.mem_filter.mp heStar_mem with ⟨heStar_compl, heStar_val⟩
  have heStar_supp : eStar ∈ chainSupport z.1 :=
    mem_chainSupport_iff.mpr (by rw [heStar_val]; exact one_ne_zero)
  refine ⟨eStar, heStar_supp, Finset.mem_compl.mp heStar_compl, le_antisymm
    (G.geodesicEdgeMax_le_chainGeodesicMax v₀ heStar_supp) ?_⟩
  have hne_z : (chainSupport z.1).Nonempty := ⟨eStar, heStar_supp⟩
  simp only [G.chainGeodesicMax_def, hne_z, ↓reduceDIte]
  refine Finset.sup'_le hne_z _ fun e' he' ↦ ?_
  obtain ⟨e, he_notT, he_val, he'_fc⟩ :=
    G.exists_chord_mem_fundamentalCycle_of_mem_chainSupport hgen he'
  calc G.geodesicEdgeMax v₀ e'
      ≤ G.chainGeodesicMax v₀ (G.fundamentalCycle T hT e).1 :=
        G.geodesicEdgeMax_le_chainGeodesicMax v₀ he'_fc
    _ = G.geodesicEdgeMax v₀ e := G.chainGeodesicMax_fundamentalCycle hgen he_notT
    _ ≤ G.geodesicEdgeMax v₀ eStar :=
        heStar_max e (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr he_notT, he_val⟩)

/-- No tree edge `e' ∈ G.shortestPathTree v₀` in the support of a nonzero cycle `z` can attain
`G.chainGeodesicMax v₀ z.1`. -/
theorem geodesicEdgeMax_lt_chainGeodesicMax_of_mem_shortestPathTree [Finite V] {v₀ : V}
    (hgen : G.IsGenericFrom v₀) {z : G.cycleSpace} {e' : BEdge}
    (he' : e' ∈ chainSupport z.1) (he'T : e' ∈ G.shortestPathTree v₀) :
    G.geodesicEdgeMax v₀ e' < G.chainGeodesicMax v₀ z.1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨e, he_notT, he_val, he'_fc⟩ :=
    G.exists_chord_mem_fundamentalCycle_of_mem_chainSupport hgen he'
  exact (G.geodesicEdgeMax_lt_of_mem_chainSupport_fundamentalCycle hgen he_notT he'_fc
    (fun h ↦ he_notT (h ▸ he'T))).trans_le
    (G.geodesicEdgeMax_le_chainGeodesicMax v₀
      (mem_chainSupport_iff.mpr (by rw [he_val]; exact one_ne_zero)))

end FiniteSpanningTree
end ShortestPathTreeSpanning

/-! ### 4. Generic Chord-Indexed Diagram Representation -/

section GenericChordRepresentation

variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)
  [Fact G.IsPreconnected]

section WithFiniteV
variable [Finite V]

/-- Equivalence enumerating the non-tree chords `{e : BEdge // e ∉ G.shortestPathTree v₀}` by
`Fin (Module.finrank (ZMod 2) G.cycleSpace)` in non-decreasing order of `G.geodesicEdgeMax v₀`. -/
noncomputable def sortedChordEquiv {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Fin (Module.finrank (ZMod 2) G.cycleSpace) ≃ {e : BEdge // e ∉ G.shortestPathTree v₀} :=
  let _ : Fintype V := Fintype.ofFinite V
  let inst : Fintype {e : BEdge // e ∉ G.shortestPathTree v₀} := Fintype.ofFinite _
  have hcard : @Fintype.card _ inst = Module.finrank (ZMod 2) G.cycleSpace :=
    (@Module.finrank_eq_card_basis _ _ _ _ _ _ _ inst
      (G.fundamentalCycleBasis (G.isSpanningTree_shortestPathTree hgen))).symm
  let raw := (finCongr hcard.symm).trans (@Fintype.equivFin _ inst).symm
  (Tuple.sort (fun i ↦ G.geodesicEdgeMax v₀ (raw i).1)).trans raw

/-- The `i`-th non-tree chord outside `G.shortestPathTree v₀` sorted by non-decreasing
`G.geodesicEdgeMax v₀`. -/
noncomputable def sortedChord {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : BEdge := (G.sortedChordEquiv hgen i).1
lemma sortedChord_def {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.sortedChord hgen i = (G.sortedChordEquiv hgen i).1 := rfl
lemma sortedChord_notMem_shortestPathTree {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.sortedChord hgen i ∉ G.shortestPathTree v₀ := (G.sortedChordEquiv hgen i).2
/-- `G.sortedChord hgen` is injective. -/
theorem sortedChord_injective {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Function.Injective (G.sortedChord hgen) := fun _ _ h ↦
  (G.sortedChordEquiv hgen).injective (Subtype.ext h)
/-- Every non-tree chord `e ∉ G.shortestPathTree v₀` appears in the range of `sortedChord`. -/
theorem exists_sortedChord_eq {v₀ : V} (hgen : G.IsGenericFrom v₀) {e : BEdge}
    (he : e ∉ G.shortestPathTree v₀) :
    ∃ i : Fin (Module.finrank (ZMod 2) G.cycleSpace), G.sortedChord hgen i = e :=
  ⟨(G.sortedChordEquiv hgen).symm ⟨e, he⟩,
    congrArg Subtype.val ((G.sortedChordEquiv hgen).apply_symm_apply ⟨e, he⟩)⟩
/-- `i ↦ G.geodesicEdgeMax v₀ (G.sortedChord hgen i)` is monotone non-decreasing. -/
theorem monotone_geodesicEdgeMax_sortedChord {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Monotone (fun i ↦ G.geodesicEdgeMax v₀ (G.sortedChord hgen i)) := by
  let _ : Fintype V := Fintype.ofFinite V
  let inst : Fintype {e : BEdge // e ∉ G.shortestPathTree v₀} := Fintype.ofFinite _
  have hcard : @Fintype.card _ inst = Module.finrank (ZMod 2) G.cycleSpace :=
    (@Module.finrank_eq_card_basis _ _ _ _ _ _ _ inst
      (G.fundamentalCycleBasis (G.isSpanningTree_shortestPathTree hgen))).symm
  let raw := (finCongr hcard.symm).trans (@Fintype.equivFin _ inst).symm
  exact Tuple.monotone_sort (fun i ↦ G.geodesicEdgeMax v₀ (raw i).1)

/-- Ordered threshold map `i ↦ G.geodesicEdgeMax v₀ (G.sortedChord hgen i)`. -/
noncomputable def sortedChordThresholds {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Fin (Module.finrank (ZMod 2) G.cycleSpace) →o ℝ where
  toFun i := G.geodesicEdgeMax v₀ (G.sortedChord hgen i)
  monotone' := G.monotone_geodesicEdgeMax_sortedChord hgen
lemma sortedChordThresholds_def {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    (G.sortedChordThresholds hgen : Fin (Module.finrank (ZMod 2) G.cycleSpace) → ℝ) =
      fun i ↦ G.geodesicEdgeMax v₀ (G.sortedChord hgen i) := rfl
@[simp, grind =] lemma sortedChordThresholds_apply {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.sortedChordThresholds hgen i = G.geodesicEdgeMax v₀ (G.sortedChord hgen i) := rfl

/-- Ordered $\mathbb{F}_2$-basis of `G.cycleSpace` given by the sorted fundamental cycles. -/
noncomputable def sortedChordBasis {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace :=
  let _ : Fintype V := Fintype.ofFinite V
  (G.fundamentalCycleBasis (G.isSpanningTree_shortestPathTree hgen)).reindex
    (G.sortedChordEquiv hgen).symm

end WithFiniteV

@[simp, grind =] lemma sortedChordBasis_apply [Fintype V] {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.sortedChordBasis hgen i =
      G.fundamentalCycle (G.shortestPathTree v₀)
        (G.isSpanningTree_shortestPathTree hgen) (G.sortedChord hgen i) := by
  have hdef : G.sortedChordBasis hgen =
      (G.fundamentalCycleBasis (G.isSpanningTree_shortestPathTree hgen)).reindex
        (G.sortedChordEquiv hgen).symm := by
    dsimp [sortedChordBasis]; congr 1
  rw [hdef, Module.Basis.reindex_apply, Equiv.symm_symm, fundamentalCycleBasis_apply,
    sortedChord_def]

section WithFiniteVRest
variable [Finite V]

@[simp, grind =] lemma sortedChordBasis_repr_apply {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (z : G.cycleSpace) (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.sortedChordBasis hgen).repr z i = z.1 (G.sortedChord hgen i) := by
  let _ : Fintype V := Fintype.ofFinite V
  change ((G.fundamentalCycleBasis (G.isSpanningTree_shortestPathTree hgen)).reindex
    (G.sortedChordEquiv hgen).symm).repr z i = z.1 (G.sortedChord hgen i)
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  exact G.fundamentalCycleBasis_repr_apply (G.isSpanningTree_shortestPathTree hgen) z
    (G.sortedChordEquiv hgen i)

/-- Exhaustive finite filtration of `G.cycleSpace` by the prefixes of `G.sortedChordBasis hgen`. -/
noncomputable def genericChordFiltration {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    FiniteFiltration (ZMod 2) G.cycleSpace (Module.finrank (ZMod 2) G.cycleSpace) where
  toOrderHom :=
    { toFun := fun k ↦ Submodule.span (ZMod 2)
        ((G.sortedChordBasis hgen : Fin _ → G.cycleSpace) '' {j | j.castSucc < k})
      monotone' := fun _ _ hab ↦ Submodule.span_mono
        (Set.image_mono fun _ hj ↦ lt_of_lt_of_le hj hab) }
  bot_eq := by
    change Submodule.span (ZMod 2) ((G.sortedChordBasis hgen : Fin _ → G.cycleSpace) ''
      {j : Fin (Module.finrank (ZMod 2) G.cycleSpace) | j.castSucc < 0}) = ⊥
    rw [show {j : Fin (Module.finrank (ZMod 2) G.cycleSpace) | j.castSucc < 0} = ∅ by ext; simp,
      Set.image_empty, Submodule.span_empty]
  top_eq := by
    change Submodule.span (ZMod 2) ((G.sortedChordBasis hgen : Fin _ → G.cycleSpace) ''
      {j : Fin (Module.finrank (ZMod 2) G.cycleSpace) | j.castSucc < Fin.last _}) = ⊤
    rw [show {j : Fin (Module.finrank (ZMod 2) G.cycleSpace) | j.castSucc < Fin.last _} = Set.univ
      by ext j; exact ⟨fun _ ↦ trivial, fun _ ↦ Fin.castSucc_lt_last j⟩,
      Set.image_univ, (G.sortedChordBasis hgen).span_eq]

lemma genericChordFiltration_def {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (k : Fin (Module.finrank (ZMod 2) G.cycleSpace + 1)) :
    G.genericChordFiltration hgen k = Submodule.span (ZMod 2)
      ((G.sortedChordBasis hgen : Fin _ → G.cycleSpace) '' {j | j.castSucc < k}) := rfl

/-- Membership in `G.genericChordFiltration hgen k` holds iff `z` vanishes on all sorted chords
with index `j.castSucc ≥ k`. -/
theorem mem_genericChordFiltration_iff {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (k : Fin (Module.finrank (ZMod 2) G.cycleSpace + 1)) (z : G.cycleSpace) :
    z ∈ G.genericChordFiltration hgen k ↔
      ∀ j : Fin (Module.finrank (ZMod 2) G.cycleSpace), k ≤ j.castSucc →
        z.1 (G.sortedChord hgen j) = 0 := by
  let b := G.sortedChordBasis hgen
  rw [G.genericChordFiltration_def]
  refine ⟨fun hz j hj ↦ ?_, fun hzero ↦ ?_⟩
  · cases nonempty_fintype V
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, hi, rfl⟩
      rw [sortedChordBasis_apply]
      exact G.fundamentalCycle_apply_of_notMem (G.isSpanningTree_shortestPathTree hgen)
        (G.sortedChord_notMem_shortestPathTree hgen j)
        (fun h ↦ not_lt_of_ge hj ((G.sortedChord_injective hgen h).symm ▸ hi))
    | zero => rfl
    | add x y _ _ hx hy =>
      change x.1 (G.sortedChord hgen j) + y.1 (G.sortedChord hgen j) = 0; rw [hx, hy, add_zero]
    | smul a x _ hx => change a * x.1 (G.sortedChord hgen j) = 0; rw [hx, mul_zero]
  · rw [← b.sum_repr z]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.castSucc < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [G.sortedChordBasis_repr_apply hgen z j, hzero j (not_lt.mp hj), zero_smul]
      exact Submodule.zero_mem _

/-- Stage `k` of `G.genericChordFiltration hgen` has dimension `k.val`. -/
theorem finrank_genericChordFiltration {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (k : Fin (Module.finrank (ZMod 2) G.cycleSpace + 1)) :
    Module.finrank (ZMod 2) (G.genericChordFiltration hgen k) = k.val := by
  let β := Module.finrank (ZMod 2) G.cycleSpace; let b := G.sortedChordBasis hgen
  have hli := b.linearIndependent.comp
    (Subtype.val : {j : Fin β // j.castSucc < k} → Fin β) Subtype.val_injective
  have heq : {j : Fin β // j.castSucc < k} ≃ Fin k.val :=
    ⟨fun j ↦ ⟨j.1.val, j.2⟩,
     fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩, i.isLt⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrange : (b : Fin β → G.cycleSpace) '' {j : Fin β | j.castSucc < k} =
      Set.range (⇑b ∘ (Subtype.val : {j : Fin β // j.castSucc < k} → Fin β)) := by
    ext x; exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨⟨j, hj⟩, hx⟩ ↦ ⟨j, hj, hx⟩⟩
  rw [G.genericChordFiltration_def, hrange, finrank_span_eq_card hli, Fintype.card_congr heq,
    Fintype.card_fin]

/-- Every step of `G.genericChordFiltration hgen` has unit multiplicity `1`. -/
@[simp, grind =] theorem stepMultiplicity_genericChordFiltration {v₀ : V}
    (hgen : G.IsGenericFrom v₀) (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordFiltration hgen).stepMultiplicity i = 1 := by
  rw [FiniteFiltration.stepMultiplicity_def, G.finrank_genericChordFiltration hgen i.succ,
    G.finrank_genericChordFiltration hgen i.castSucc, Fin.val_succ, Fin.val_castSucc]; omega

private lemma genericChord_compat_strict {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) (q : Fin (Fintype.card BEdge + 1))
    (hpos : 0 < ((G.genericChordFiltration hgen).restrict
      (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
        (G.geodesicEdgeMin_nonneg v₀) q)).stepMultiplicity i) :
    ∃ z : G.cycleSpace,
      z ∈ G.genericChordFiltration hgen i.succ ∧
      z ∉ G.genericChordFiltration hgen i.castSucc ∧
      z ∈ weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
        (G.geodesicEdgeMin_nonneg v₀) q ∧
      z.1 (G.sortedChord hgen i) ≠ 0 ∧
      sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀) q <
        G.sortedChordThresholds hgen i := by
  have hnot_le : ¬ ((G.genericChordFiltration hgen).restrict
      (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
        (G.geodesicEdgeMin_nonneg v₀) q)) i.succ ≤
      ((G.genericChordFiltration hgen).restrict
        (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
          (G.geodesicEdgeMin_nonneg v₀) q)) i.castSucc := fun hle ↦ by
    have := Submodule.finrank_mono hle
    rw [FiniteFiltration.stepMultiplicity_def] at hpos; omega
  obtain ⟨z, hz_succ, hz_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hzi : z.1.1 (G.sortedChord hgen i) ≠ 0 := fun h0 ↦ hz_not (by
    rw [FiniteFiltration.restrict_apply, Submodule.mem_comap, G.mem_genericChordFiltration_iff]
    intro j hj
    rcases eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.mp hj) with rfl | hlt
    · exact h0
    · exact ((G.mem_genericChordFiltration_iff hgen i.succ z.1).mp hz_succ) j
        (Fin.succ_le_castSucc_iff.mpr hlt))
  exact ⟨z.1, hz_succ, hz_not, z.2, hzi, (z.2 (G.sortedChord hgen i) hzi).trans_lt
    (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ (G.sortedChord hgen i))⟩

/-- Compatibility bound between `sortedMinThresholds` and `sortedChordThresholds`. -/
theorem genericChordOppositeFiltration_compat {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) (q : Fin (Fintype.card BEdge + 1))
    (hpos : 0 < ((G.genericChordFiltration hgen).restrict
      (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
        (G.geodesicEdgeMin_nonneg v₀) q)).stepMultiplicity i) :
    sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀) q ≤
      G.sortedChordThresholds hgen i :=
  (G.genericChord_compat_strict hgen i q hpos).choose_spec.2.2.2.2.le

/-- Opposite-filtration elder-rule pairing on `G.genericChordFiltration hgen`. -/
noncomputable def genericChordPairing {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    DeathElderPairing (ZMod 2) G.cycleSpace (Module.finrank (ZMod 2) G.cycleSpace) :=
  DeathElderPairing.ofOppositeFiltration
    (G.genericChordFiltration hgen) (G.sortedChordThresholds hgen)
    (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
    (weightSuperlevelFamily_zero _ _ _)
    (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
    (G.genericChordOppositeFiltration_compat hgen)

lemma genericChordPairing_def {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    G.genericChordPairing hgen =
      DeathElderPairing.ofOppositeFiltration
        (G.genericChordFiltration hgen) (G.sortedChordThresholds hgen)
        (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
        (weightSuperlevelFamily_zero _ _ _)
        (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
        (G.genericChordOppositeFiltration_compat hgen) := rfl

/-- Canonical unique `StepSlot` at step `i` of `G.genericChordFiltration hgen`. -/
noncomputable def genericChordSlot {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordFiltration hgen).StepSlot :=
  ⟨i, ⟨0, by rw [G.stepMultiplicity_genericChordFiltration hgen i]; exact Nat.zero_lt_one⟩⟩
@[simp, grind =] lemma genericChordSlot_fst {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : (G.genericChordSlot hgen i).1 = i := rfl
@[simp, grind =] lemma genericChordSlot_snd_val {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : (G.genericChordSlot hgen i).2.val = 0 := rfl

private lemma stepSlot_eq_genericChordSlot {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {s : (G.genericChordFiltration hgen).StepSlot}
    {i : Fin (Module.finrank (ZMod 2) G.cycleSpace)} (h : s.1 = i) :
    s = G.genericChordSlot hgen i := by
  rcases s with ⟨j, r⟩; dsimp only at h; subst h
  have hr : (r : ℕ) < 1 := r.isLt.trans_eq (G.stepMultiplicity_genericChordFiltration hgen j)
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (show r.val = 0 by omega)))

private noncomputable def genericChordSlotEquiv {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    Fin (Module.finrank (ZMod 2) G.cycleSpace) ≃ (G.genericChordFiltration hgen).StepSlot :=
  ⟨G.genericChordSlot hgen, Sigma.fst, fun _ ↦ rfl,
   fun _ ↦ (G.stepSlot_eq_genericChordSlot hgen rfl).symm⟩

/-- Birth coordinate paired with the `i`-th sorted chord by the opposite-filtration elder rule. -/
noncomputable def genericChordBirth {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : ℝ :=
  (G.genericChordPairing hgen).partnerThreshold (G.genericChordSlot hgen i)
lemma genericChordBirth_def {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.genericChordBirth hgen i =
      (G.genericChordPairing hgen).partnerThreshold (G.genericChordSlot hgen i) := rfl

/-- Birth-death planar point `(b_i, d_i)` indexed by the `i`-th sorted chord. -/
noncomputable def genericChordPoint {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : ℝ × ℝ :=
  (G.genericChordBirth hgen i, G.geodesicEdgeMax v₀ (G.sortedChord hgen i))
lemma genericChordPoint_def {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.genericChordPoint hgen i =
      (G.genericChordBirth hgen i, G.geodesicEdgeMax v₀ (G.sortedChord hgen i)) := rfl
@[simp, grind =] lemma genericChordPoint_fst {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordPoint hgen i).1 = G.genericChordBirth hgen i := rfl
@[simp, grind =] lemma genericChordPoint_snd {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordPoint hgen i).2 = G.geodesicEdgeMax v₀ (G.sortedChord hgen i) := rfl
lemma genericChordPoint_snd_eq_geodesicDist_nonTreeMaxPoint {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordPoint hgen i).2 =
      G.geodesicDist (.vertex v₀) (G.nonTreeMaxPoint v₀ (G.sortedChord hgen i)) :=
  (G.geodesicDist_nonTreeMaxPoint v₀ (G.sortedChord hgen i)).symm

/-- Persistence diagram formed by the sorted chord family `G.genericChordPoint hgen`. -/
noncomputable def genericChordDiagram {v₀ : V} (hgen : G.IsGenericFrom v₀) : PlanarDiagramSpace :=
  ofFamily (G.genericChordPoint hgen)
lemma genericChordDiagram_def {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    G.genericChordDiagram hgen = ofFamily (G.genericChordPoint hgen) := rfl

private lemma jumpSubmodule_genericChordFiltration_aux {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (P : ℝ → Prop) (hdown : ∀ {x y}, x ≤ y → P y → P x) :
    (⨆ (i : Fin (Module.finrank (ZMod 2) G.cycleSpace))
      (_ : P (G.sortedChordThresholds hgen i)), G.genericChordFiltration hgen i.succ) =
      supportFilterSubmodule G.cycleSpace (fun e ↦ P (G.geodesicEdgeMax v₀ e)) := by
  cases nonempty_fintype V
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) fun z hz ↦ ?_
  · rw [G.genericChordFiltration_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change G.sortedChordBasis hgen j ∈ supportFilterSubmodule G.cycleSpace _
    rw [mem_supportFilterSubmodule_iff, sortedChordBasis_apply]
    intro e he
    have hle := G.geodesicEdgeMax_le_chainGeodesicMax v₀ (mem_chainSupport_iff.mpr he)
    rw [G.chainGeodesicMax_fundamentalCycle hgen
      (G.sortedChord_notMem_shortestPathTree hgen j)] at hle
    exact hdown (hle.trans ((G.sortedChordThresholds hgen).monotone
      (Fin.le_def.mpr (Nat.le_of_lt_succ hj)))) hi
  · rw [← (G.sortedChordBasis hgen).sum_repr z]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hzj : z.1 (G.sortedChord hgen j) = 0
    · rw [G.sortedChordBasis_repr_apply hgen z j, hzj, zero_smul]; exact Submodule.zero_mem _
    · have hmem : G.sortedChordBasis hgen j ∈ G.genericChordFiltration hgen j.succ := by
        rw [G.genericChordFiltration_def]
        exact Submodule.subset_span ⟨j, Fin.castSucc_lt_succ, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (hz (G.sortedChord hgen j) hzj) hmem))

/-- **Generic Chord-Indexed Diagram Representation**: on a finite generic vertex-rooted graph,
`G.vertexGeodesicDiagram v₀` equals `G.genericChordDiagram hgen =
ofFamily (G.genericChordPoint hgen)`. -/
theorem vertexGeodesicDiagram_eq_genericChordDiagram {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    G.vertexGeodesicDiagram v₀ = G.genericChordDiagram hgen := by
  have heq := ofOppositeFiltration_eq_ofOppositeWeightPair G.cycleSpace
    (G.geodesicEdgeMin_nonneg v₀) (fun e ↦ (G.geodesicEdgeMin_lt_geodesicEdgeMax v₀ e).le)
    (G.genericChordFiltration hgen) (G.sortedChordThresholds hgen)
    (weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
    (weightSuperlevelFamily_zero _ _ _) (antitone_weightSuperlevelFamily _ _ _)
    (sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀))
    (G.genericChordOppositeFiltration_compat hgen)
    (fun d ↦ G.jumpSubmodule_genericChordFiltration_aux hgen (· ≤ d) fun h1 h2 ↦ h1.trans h2)
    (fun d ↦ G.jumpSubmodule_genericChordFiltration_aux hgen (· < d) fun h1 h2 ↦ h1.trans_lt h2)
    (fun b ↦ jumpSubmodule_weightSuperlevel_aux _ _ _ (b ≤ ·) fun h1 h2 ↦ h2.trans h1)
    (fun b ↦ jumpSubmodule_weightSuperlevel_aux _ _ _ (b < ·) fun h1 h2 ↦ h2.trans_le h1)
  rw [G.vertexGeodesicDiagram_def, ← heq, G.genericChordDiagram_def]
  have hcomp : G.genericChordPoint hgen =
      (G.genericChordPairing hgen).pointFamily ∘ (G.genericChordSlotEquiv hgen) :=
    funext fun _ ↦ Prod.ext rfl rfl
  rw [hcomp]
  exact (ofFamily_comp_equiv (G.genericChordPairing hgen).pointFamily
    (G.genericChordSlotEquiv hgen)).symm

/-- Family form of `vertexGeodesicDiagram_eq_genericChordDiagram`. -/
theorem vertexGeodesicDiagram_eq_ofFamily_genericChordPoint {v₀ : V} (hgen : G.IsGenericFrom v₀) :
    G.vertexGeodesicDiagram v₀ = ofFamily (G.genericChordPoint hgen) :=
  G.vertexGeodesicDiagram_eq_genericChordDiagram hgen

private lemma chainGeodesicMax_eq_of_mem_succ_notMem_castSucc {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {i : Fin (Module.finrank (ZMod 2) G.cycleSpace)} {z : G.cycleSpace}
    (hsucc : z ∈ G.genericChordFiltration hgen i.succ)
    (hcast : z ∉ G.genericChordFiltration hgen i.castSucc) :
    z ≠ 0 ∧ z.1 (G.sortedChord hgen i) ≠ 0 ∧
      G.chainGeodesicMax v₀ z.1 = G.geodesicEdgeMax v₀ (G.sortedChord hgen i) := by
  have hz0 : z ≠ 0 := fun h ↦ hcast (h ▸ Submodule.zero_mem _)
  have hzi : z.1 (G.sortedChord hgen i) ≠ 0 := fun h0 ↦ hcast (by
    rw [G.mem_genericChordFiltration_iff hgen i.castSucc]
    intro j hj
    rcases eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.mp hj) with rfl | hlt
    · exact h0
    · exact ((G.mem_genericChordFiltration_iff hgen i.succ z).mp hsucc) j
        (Fin.succ_le_castSucc_iff.mpr hlt))
  refine ⟨hz0, hzi, le_antisymm ?_
    (G.geodesicEdgeMax_le_chainGeodesicMax v₀ (mem_chainSupport_iff.mpr hzi))⟩
  obtain ⟨e, he_supp, he_notT, he_eq⟩ := G.exists_chord_geodesicEdgeMax_eq hgen hz0
  obtain ⟨j, rfl⟩ := G.exists_sortedChord_eq hgen he_notT
  rw [← he_eq]
  have hji : j ≤ i := by
    by_contra! hij
    exact (mem_chainSupport_iff.mp he_supp)
      (((G.mem_genericChordFiltration_iff hgen i.succ z).mp hsucc) j
        (Fin.succ_le_castSucc_iff.mpr hij))
  exact G.monotone_geodesicEdgeMax_sortedChord hgen hji

omit [Finite V] in
private lemma exists_edge_chainGeodesicMin_eq {v₀ : V} {z : G.cycleSpace} (hz : z ≠ 0) :
    ∃ e : BEdge, G.chainGeodesicMin v₀ z.1 = G.geodesicEdgeMin v₀ e := by
  have hne := chainSupport_nonempty_of_ne_zero hz
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' hne (G.geodesicEdgeMin v₀)
  exact ⟨e, by simp only [G.chainGeodesicMin_def, hne, ↓reduceDIte, he]⟩

/-- Exact cycle realization of every point `(b_i, d_i)` of `G.genericChordPoint hgen`: there exists
a nonzero cycle `z : G.cycleSpace` with `M_{v₀}(z) = d_i` and `m_{v₀}(z) = b_i`. -/
theorem exists_cycle_realizing_genericChordPoint {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    ∃ z : G.cycleSpace, z ≠ 0 ∧
      G.chainGeodesicMax v₀ z.1 = (G.genericChordPoint hgen i).2 ∧
      G.chainGeodesicMin v₀ z.1 = (G.genericChordPoint hgen i).1 := by
  let F := G.genericChordFiltration hgen
  let D := weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)
  let hD0 := weightSuperlevelFamily_zero G.cycleSpace (G.geodesicEdgeMin v₀)
    (G.geodesicEdgeMin_nonneg v₀)
  let s := sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)
  let slot := G.genericChordSlot hgen i; let qStar := F.oppositePartnerIndex D hD0 slot
  have hpos : 0 < (F.restrict (D qStar)).stepMultiplicity i :=
    F.lt_stepMultiplicity_restrict_oppositePartnerIndex D hD0 slot
  obtain ⟨z, hz_succ, hz_not, hz_D, _, _⟩ := G.genericChord_compat_strict hgen i qStar hpos
  obtain ⟨hz0, _, hmax_eq⟩ := G.chainGeodesicMax_eq_of_mem_succ_notMem_castSucc hgen hz_succ hz_not
  have hmin_ge : s qStar ≤ G.chainGeodesicMin v₀ z.1 :=
    (G.mem_geodesicSuperlevel_iff_le_chainGeodesicMin hz0).mp hz_D
  have hmin_le : G.chainGeodesicMin v₀ z.1 ≤ s qStar := by
    by_contra! hgt
    obtain ⟨eMin, hval⟩ := G.exists_edge_chainGeodesicMin_eq hz0
    obtain ⟨q', hq'⟩ := exists_sortedMinThresholds_eq_aux
      (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀) eMin
    have hq_lt : qStar < q' := by
      by_contra! hle; have hsm := s.monotone hle; linarith [hq', hval]
    have hz_Dq' : z ∈ D q' :=
      (G.mem_geodesicSuperlevel_iff_le_chainGeodesicMin hz0).mpr (by rw [hq', hval])
    have hpos' : 0 < (F.restrict (D q')).stepMultiplicity i := by
      let z' : D q' := ⟨z, hz_Dq'⟩
      have hz'_ne : z' ≠ 0 := fun h ↦ hz0 (congrArg Subtype.val h)
      have hentry : (F.restrict (D q')).entryStep hz'_ne = i := by
        rw [FiniteFiltration.entryStep_restrict]
        exact (F.eq_entryStep_of_mem_succ_notMem_castSucc hz0 hz_succ hz_not).symm
      rw [← hentry]; exact (F.restrict (D q')).stepMultiplicity_entryStep_pos hz'_ne
    exact F.not_lt_stepMultiplicity_restrict_of_oppositePartnerIndex_lt D hD0 slot hq_lt hpos'
  have hb_eq : (G.genericChordPoint hgen i).1 = s qStar := rfl
  exact ⟨z, hz0, hmax_eq, hb_eq ▸ le_antisymm hmin_le hmin_ge⟩

/-- Every generic chord birth coordinate is nonnegative: `0 ≤ (G.genericChordPoint hgen i).1`. -/
theorem genericChordBirth_nonneg {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) : 0 ≤ (G.genericChordPoint hgen i).1 := by
  obtain ⟨z, _, _, hmin⟩ := G.exists_cycle_realizing_genericChordPoint hgen i
  rw [← hmin]; exact G.chainGeodesicMin_nonneg v₀ z.1

/-- Every generic chord point is strictly above the diagonal: `b_i < d_i`. -/
theorem genericChordBirth_lt_death {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    (G.genericChordPoint hgen i).1 < (G.genericChordPoint hgen i).2 := by
  obtain ⟨z, hz0, hmax, hmin⟩ := G.exists_cycle_realizing_genericChordPoint hgen i
  rw [← hmin, ← hmax]
  exact G.chainGeodesicMin_lt_chainGeodesicMax_of_ne_zero v₀ (fun h ↦ hz0 (Subtype.ext h))

/-- Every generic chord birth coordinate equals `G.geodesicDist (.vertex v₀) (.vertex w)` for some
vertex `w : V`. -/
theorem exists_vertex_geodesicDist_eq_genericChordBirth {v₀ : V} (hgen : G.IsGenericFrom v₀)
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    ∃ w : V, (G.genericChordPoint hgen i).1 = G.geodesicDist (.vertex v₀) (.vertex w) := by
  obtain ⟨z, hz0, _, hmin⟩ := G.exists_cycle_realizing_genericChordPoint hgen i
  obtain ⟨eMin, hval⟩ := G.exists_edge_chainGeodesicMin_eq hz0
  rw [← hmin, hval, G.geodesicEdgeMin_def]
  rcases min_choice (dist (Point.vertex v₀ : G.Point) (.vertex (G.src eMin)))
      (dist (Point.vertex v₀ : G.Point) (.vertex (G.tgt eMin))) with h | h
  · exact ⟨G.src eMin, by rw [h, G.geodesicDist_def]⟩
  · exact ⟨G.tgt eMin, by rw [h, G.geodesicDist_def]⟩

/-- Cycle birth-death realization on generic vertex-rooted graphs: every nonzero cycle `z` is
matched to a chord index `i` in `chainSupport z.1` with
`m_{v₀}(z) ≤ b_i < d_i = M_{v₀}(z)`. -/
theorem exists_genericChordPoint_of_ne_zero {v₀ : V} (hgen : G.IsGenericFrom v₀)
    {z : G.cycleSpace} (hz : z ≠ 0) :
    ∃ i : Fin (Module.finrank (ZMod 2) G.cycleSpace),
      G.sortedChord hgen i ∈ chainSupport z.1 ∧
      G.chainGeodesicMin v₀ z.1 ≤ (G.genericChordPoint hgen i).1 ∧
      (G.genericChordPoint hgen i).1 < (G.genericChordPoint hgen i).2 ∧
      (G.genericChordPoint hgen i).2 = G.chainGeodesicMax v₀ z.1 := by
  let F := G.genericChordFiltration hgen; let t := G.sortedChordThresholds hgen
  let D := weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)
  let hD0 := weightSuperlevelFamily_zero G.cycleSpace (G.geodesicEdgeMin v₀)
    (G.geodesicEdgeMin_nonneg v₀)
  let hD := antitone_weightSuperlevelFamily G.cycleSpace (G.geodesicEdgeMin v₀)
    (G.geodesicEdgeMin_nonneg v₀)
  let s := sortedMinThresholds (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀)
  obtain ⟨eMin, hmin_eq⟩ := G.exists_edge_chainGeodesicMin_eq hz
  obtain ⟨k, hk⟩ := exists_sortedMinThresholds_eq_aux
    (G.geodesicEdgeMin v₀) (G.geodesicEdgeMin_nonneg v₀) eMin
  have hzD : z ∈ D k :=
    (G.mem_geodesicSuperlevel_iff_le_chainGeodesicMin hz).mpr (by rw [hk, hmin_eq])
  obtain ⟨slot, hslot1, hle_b, _, _⟩ :=
    DeathElderPairing.exists_slot_ofOppositeFiltration_at_entryStep F t D hD0 hD s s.monotone
      (G.genericChordOppositeFiltration_compat hgen) hz hzD
  let iStar := F.entryStep hz
  have hslot_eq : slot = G.genericChordSlot hgen iStar :=
    G.stepSlot_eq_genericChordSlot hgen hslot1
  obtain ⟨_, hzi, hmax_eq⟩ := G.chainGeodesicMax_eq_of_mem_succ_notMem_castSucc hgen
    (F.mem_succ_entryStep hz) (F.notMem_castSucc_entryStep hz)
  have hb_eq : ((DeathElderPairing.ofOppositeFiltration F t D hD0 s
      (G.genericChordOppositeFiltration_compat hgen)).pointFamily slot).1 =
      (G.genericChordPoint hgen iStar).1 := by rw [hslot_eq]; rfl
  rw [hb_eq, hk, ← hmin_eq] at hle_b
  exact ⟨iStar, mem_chainSupport_iff.mpr hzi, hle_b,
    G.genericChordBirth_lt_death hgen iStar, hmax_eq.symm⟩

section StrictlyGeneric

/-- Under `G.IsStrictlyGenericFrom v₀`, the death coordinates `i ↦ (G.genericChordPoint h i).2`
are strictly monotone. -/
theorem strictMono_genericChordPoint_snd {v₀ : V} (hstrict : G.IsStrictlyGenericFrom v₀) :
    StrictMono (fun i ↦ (G.genericChordPoint hstrict.1 i).2) := fun i j hij ↦ by
  simp only [genericChordPoint_snd]
  refine lt_of_le_of_ne (G.monotone_geodesicEdgeMax_sortedChord hstrict.1 hij.le) fun heq ↦
    hij.ne (G.sortedChord_injective hstrict.1 (hstrict.2
      (G.sortedChord_notMem_shortestPathTree hstrict.1 i)
      (G.sortedChord_notMem_shortestPathTree hstrict.1 j) heq))

/-- Under `G.IsStrictlyGenericFrom v₀`, the death coordinates `i ↦ (G.genericChordPoint h i).2`
are injective. -/
theorem injective_genericChordPoint_snd {v₀ : V} (hstrict : G.IsStrictlyGenericFrom v₀) :
    Function.Injective (fun i ↦ (G.genericChordPoint hstrict.1 i).2) :=
  (G.strictMono_genericChordPoint_snd hstrict).injective

/-- Under `G.IsStrictlyGenericFrom v₀`, every nonzero cycle `z : G.cycleSpace` has a unique
maximizing chord `e* ∈ chainSupport z.1 \ G.shortestPathTree v₀`. -/
theorem existsUnique_chord_geodesicEdgeMax_eq {v₀ : V} (hstrict : G.IsStrictlyGenericFrom v₀)
    {z : G.cycleSpace} (hz : z ≠ 0) :
    ∃! e : BEdge, e ∈ chainSupport z.1 ∧ e ∉ G.shortestPathTree v₀ ∧
      G.geodesicEdgeMax v₀ e = G.chainGeodesicMax v₀ z.1 := by
  obtain ⟨eStar, he1, he2, he3⟩ := G.exists_chord_geodesicEdgeMax_eq hstrict.1 hz
  exact ⟨eStar, ⟨he1, he2, he3⟩, fun e ⟨_, hnotT, hmax⟩ ↦
    hstrict.2 hnotT he2 (hmax.trans he3.symm)⟩

/-- Under `G.IsStrictlyGenericFrom v₀`, at the unique maximizing chord `sortedChord i` of a nonzero
cycle `z`, `G.chainGeodesicMin v₀ z.1 ≤ G.genericChordBirth hstrict.1 i`. -/
theorem chainGeodesicMin_le_genericChordBirth_of_max_eq {v₀ : V}
    (hstrict : G.IsStrictlyGenericFrom v₀) {z : G.cycleSpace} (hz : z ≠ 0)
    {i : Fin (Module.finrank (ZMod 2) G.cycleSpace)}
    (hmax : G.geodesicEdgeMax v₀ (G.sortedChord hstrict.1 i) = G.chainGeodesicMax v₀ z.1) :
    G.chainGeodesicMin v₀ z.1 ≤ G.genericChordBirth hstrict.1 i := by
  obtain ⟨j, _, hle, _, hjmax⟩ := G.exists_genericChordPoint_of_ne_zero hstrict.1 hz
  have hij : i = j := G.injective_genericChordPoint_snd hstrict (hmax.trans hjmax.symm)
  subst hij; exact hle

end StrictlyGeneric
end WithFiniteVRest
end GenericChordRepresentation

/-! ### 5. Canonical Vertex-Level Diagrams and Nontrivial Bridge-Graph Witnesses -/

section CanonicalDiagrams

/-- The trivial one-vertex tree `trivialTree` has empty vertex geodesic persistence diagram. -/
@[simp, grind =] theorem vertexGeodesicDiagram_trivialTree :
    trivialTree.vertexGeodesicDiagram () = PlanarDiagramSpace.empty :=
  trivialTree.vertexGeodesicDiagram_eq_empty_of_bettiNumber_eq_zero () (by
    rw [bettiNumber_def]; decide)

/-- Every single-segment metric graph `segmentGraph L hL` has empty vertex geodesic diagram. -/
@[simp, grind =] theorem vertexGeodesicDiagram_segmentGraph (L : ℝ) (hL : 0 < L) (v₀ : Bool) :
    (segmentGraph L hL).vertexGeodesicDiagram v₀ = PlanarDiagramSpace.empty :=
  (segmentGraph L hL).vertexGeodesicDiagram_eq_empty_of_bettiNumber_eq_zero v₀ (by
    rw [bettiNumber_def]; decide)

/-- Every bouquet graph `bouquetGraph m ℓ hℓ` is generic from its unique vertex `()`. -/
theorem isGenericFrom_bouquetGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).IsGenericFrom () := by
  intro w; cases w; refine ⟨.nil (), by simp, fun p hp ↦ ?_⟩
  have h0 : p.length = 0 := by simpa [isShortestWalk_iff] using hp
  cases p with | nil _ => rfl | consFwd e _ _ q | consBwd e _ _ q =>
    linarith [hℓ e, q.length_nonneg, show ℓ e + q.length = 0 from h0]

/-- The vertex-rooted geodesic persistence diagram of `bouquetGraph m ℓ hℓ` at `()` equals
`ofFamily (fun i : Fin m ↦ (0, ℓ i / 2))`. -/
theorem vertexGeodesicDiagram_bouquetGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).vertexGeodesicDiagram () =
      ofFamily (fun i : Fin m ↦ (0, ℓ i / 2)) := by
  set G := bouquetGraph m ℓ hℓ; have hgen := isGenericFrom_bouquetGraph m ℓ hℓ
  have hmax : ∀ i : Fin m, G.geodesicEdgeMax () i = ℓ i / 2 := fun i ↦ by
    rw [G.geodesicEdgeMax_def, bouquetGraph_src, bouquetGraph_tgt, dist_self, zero_add, zero_add,
      bouquetGraph_edgeLen]
  have hmin : ∀ i : Fin m, G.geodesicEdgeMin () i = 0 := fun i ↦ by
    rw [G.geodesicEdgeMin_def, bouquetGraph_src, bouquetGraph_tgt, dist_self, min_self]
  let eEquiv : Fin (Module.finrank (ZMod 2) G.cycleSpace) ≃ Fin m :=
    (G.sortedChordEquiv hgen).trans
      ⟨Subtype.val, fun i ↦ ⟨i, fun hi ↦ G.src_ne_tgt_of_mem_shortestPathTree () hi rfl⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [G.vertexGeodesicDiagram_eq_ofFamily_genericChordPoint hgen]
  have hpt : G.genericChordPoint hgen = (fun j : Fin m ↦ (0, ℓ j / 2)) ∘ eEquiv := by
    ext i
    · obtain ⟨z, hz0, _, hzm⟩ := G.exists_cycle_realizing_genericChordPoint hgen i
      have hne := chainSupport_nonempty_of_ne_zero hz0
      rw [← hzm, G.chainGeodesicMin_def, dite_eq_left hne]
      exact Finset.inf'_eq_of_forall hne _ fun e _ ↦ hmin e
    · exact hmax (eEquiv i)
  rw [hpt]; exact ofFamily_comp_equiv (fun j : Fin m ↦ (0, ℓ j / 2)) eEquiv

/-- The vertex-rooted geodesic diagram of `cycleGraph L hL` at `()` is `{(0, L / 2)}`. -/
theorem vertexGeodesicDiagram_cycleGraph (L : ℝ) (hL : 0 < L) :
    (cycleGraph L hL).vertexGeodesicDiagram () = ofFamily (fun _ : Fin 1 ↦ (0, L / 2)) :=
  vertexGeodesicDiagram_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)

end CanonicalDiagrams

section BridgeWitnesses

private def bridge3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MetricGraph Bool (Fin 3) Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) ![a, b, c]
    (fun i ↦ by fin_cases i <;> simpa) Empty.elim

private lemma bridge3_src {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : Fin 3) :
    (bridge3 a b c ha hb hc).src e = false := rfl
private lemma bridge3_tgt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : Fin 3) :
    (bridge3 a b c ha hb hc).tgt e = true := rfl
private lemma bridge3_len0 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridge3 a b c ha hb hc).edgeLen 0 = a := rfl
private lemma bridge3_len1 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridge3 a b c ha hb hc).edgeLen 1 = b := rfl
private lemma bridge3_len2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridge3 a b c ha hb hc).edgeLen 2 = c := rfl

private instance instFactBridge3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Fact (bridge3 a b c ha hb hc).IsPreconnected := ⟨fun u v ↦ by
  cases u <;> cases v
  exacts [⟨.nil false⟩, ⟨.consFwd 0 rfl rfl (.nil true)⟩, ⟨.consBwd 0 rfl rfl (.nil false)⟩,
    ⟨.nil true⟩]⟩

private lemma bridge3_dist {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hac : a ≤ c) :
    dist (Point.vertex false : (bridge3 a b c ha hb hc).Point) (.vertex true) = a :=
  le_antisymm
    (((bridge3 a b c ha hb hc).dist_vertex_le_walk_length
      (.consFwd 0 (bridge3_src ha hb hc 0) (bridge3_tgt ha hb hc 0) (.nil true))).trans_eq
      (by rw [Walk.length_consFwd, Walk.length_nil, add_zero, bridge3_len0]))
    ((bridge3 a b c ha hb hc).le_dist_vertex_of_ne ha
      (fun e ↦ by fin_cases e <;> simp [bridge3, hab, hac]) Bool.false_ne_true)

private lemma bridge3_walk_eq_nil {a b c : ℝ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {u : Bool}
    (p : (bridge3 a b c ha hb hc).Walk u u) (hp : p.length = 0) : p = .nil u := by
  cases p with | nil _ => rfl | consFwd e _ _ q | consBwd e _ _ q =>
    linarith [(bridge3 a b c ha hb hc).edgeLen_pos e, q.length_nonneg,
      show (bridge3 a b c ha hb hc).edgeLen e + q.length = 0 from hp]

private lemma bridge3_isGenericFrom {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) (hac : a < c) : (bridge3 a b c ha hb hc).IsGenericFrom false := by
  set G := bridge3 a b c ha hb hc; have hdist := bridge3_dist ha hb hc hab.le hac.le
  intro w; cases w
  · exact ⟨.nil false, by simp, fun p hp ↦
      bridge3_walk_eq_nil p (by simpa [G.isShortestWalk_iff] using hp)⟩
  · refine ⟨.consFwd 0 (bridge3_src ha hb hc 0) (bridge3_tgt ha hb hc 0) (.nil true),
      by change _ + 0 = _; rw [add_zero, hdist]; exact bridge3_len0 ha hb hc, fun p hp ↦ ?_⟩
    cases p with
    | consBwd e ht _ _ => exact absurd ht (by simp [bridge3_tgt])
    | consFwd e _ ht q =>
      have hlen : G.edgeLen e + q.length = a := by
        have := (G.isShortestWalk_iff _).mp hp; rwa [Walk.length_consFwd, hdist] at this
      have hq0 := q.length_nonneg
      have he0 : e = 0 := by
        fin_cases e
        · rfl
        · dsimp only [Fin.mk_one] at hlen; linarith [bridge3_len1 ha hb hc]
        · dsimp only [Fin.reduceFinMk] at hlen; linarith [bridge3_len2 ha hb hc]
      subst he0; have hq : q.length = 0 := by linarith [bridge3_len0 ha hb hc]
      cases ht; have hqnil := bridge3_walk_eq_nil q hq; subst hqnil; rfl

private lemma bridge3_diagram {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) (hac : a < c) :
    (bridge3 a b c ha hb hc).vertexGeodesicDiagram false =
      ofFamily ![(0, (a + b) / 2), (0, (a + c) / 2)] := by
  set G := bridge3 a b c ha hb hc; have hgen := bridge3_isGenericFrom ha hb hc hab hac
  have hdist := bridge3_dist ha hb hc hab.le hac.le
  have hmin : ∀ e : Fin 3, G.geodesicEdgeMin false e = 0 := fun e ↦ by
    rw [G.geodesicEdgeMin_def, bridge3_src, bridge3_tgt, dist_self, hdist]; exact min_eq_left ha.le
  have hmemT : ∀ e : Fin 3, e ∈ G.shortestPathTree false ↔ G.edgeLen e = a := fun e ↦ by
    rw [G.mem_shortestPathTree_iff_abs_sub_eq, bridge3_src, bridge3_tgt, dist_self, hdist,
      zero_sub, abs_neg, abs_of_pos ha, eq_comm]
  have h0T : (0 : Fin 3) ∈ G.shortestPathTree false := (hmemT 0).mpr (bridge3_len0 ha hb hc)
  have h1T : (1 : Fin 3) ∉ G.shortestPathTree false := by
    rw [hmemT 1, bridge3_len1]; exact hab.ne'
  have h2T : (2 : Fin 3) ∉ G.shortestPathTree false := by
    rw [hmemT 2, bridge3_len2]; exact hac.ne'
  let eCh : {e : Fin 3 // e ∉ G.shortestPathTree false} ≃ Fin 2 :=
    ⟨fun ⟨e, he⟩ ↦ match e with | 0 => False.elim (he h0T) | 1 => 0 | 2 => 1,
     fun | 0 => ⟨1, h1T⟩ | 1 => ⟨2, h2T⟩,
     fun ⟨e, he⟩ ↦ by fin_cases e <;> first | exact False.elim (he h0T) | rfl,
     fun i ↦ by fin_cases i <;> rfl⟩
  let eEquiv := (G.sortedChordEquiv hgen).trans eCh
  rw [G.vertexGeodesicDiagram_eq_ofFamily_genericChordPoint hgen]
  have hpt : G.genericChordPoint hgen =
      (![((0 : ℝ), (a + b) / 2), ((0 : ℝ), (a + c) / 2)] : Fin 2 → ℝ × ℝ) ∘ eEquiv := by
    ext i
    · obtain ⟨z, hz0, _, hzm⟩ := G.exists_cycle_realizing_genericChordPoint hgen i
      have hne := chainSupport_nonempty_of_ne_zero hz0
      have hb0 : (G.genericChordPoint hgen i).1 = 0 := by
        rw [← hzm, G.chainGeodesicMin_def, dite_eq_left hne]
        exact Finset.inf'_eq_of_forall hne _ fun e _ ↦ hmin e
      rw [hb0]; change (0 : ℝ) = (![(0, (a + b) / 2), (0, (a + c) / 2)] (eEquiv i)).1
      generalize eEquiv i = k; fin_cases k <;> rfl
    · simp only [Function.comp_apply, genericChordPoint_snd]
      rcases hx : G.sortedChordEquiv hgen i with ⟨e, he⟩
      rw [sortedChord_def, hx]
      have hee : eEquiv i = eCh ⟨e, he⟩ := by dsimp [eEquiv]; rw [hx]
      rw [hee]; fin_cases e
      · exact False.elim (he h0T)
      · rw [G.geodesicEdgeMax_def, bridge3_src, bridge3_tgt, dist_self, hdist, zero_add]
        dsimp only [eCh, Fin.mk_one]; rw [bridge3_len1]; rfl
      · rw [G.geodesicEdgeMax_def, bridge3_src, bridge3_tgt, dist_self, hdist, zero_add]
        dsimp only [eCh, Fin.reduceFinMk]; rw [bridge3_len2]; rfl
  rw [hpt]; exact ofFamily_comp_equiv ![(0, (a + b) / 2), (0, (a + c) / 2)] eEquiv

private lemma bridge3_ne_empty {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bridge3 a b c ha hb hc).vertexGeodesicDiagram false ≠ PlanarDiagramSpace.empty := by
  intro hemp
  have hbot := ((bridge3 a b c ha hb hc).vertexGeodesicDiagram_eq_empty_iff false).mp hemp
  have hdim := (bridge3 a b c ha hb hc).finrank_cycleSpace_eq_bettiNumber ⟨⟨false⟩, Fact.out⟩
  rw [hbot, finrank_bot, bettiNumber_def] at hdim; norm_num at hdim

/-- Nontrivial witness of a strictly generic vertex-rooted graph with nonempty geodesic persistence
diagram: the 2-vertex, 3-edge bridge graph with lengths `(1, 2, 4)` has diagram
`{(0, 3 / 2), (0, 5 / 2)}`. -/
theorem exists_strictlyGeneric_vertexGeodesicDiagram_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (_ : Fact G.IsPreconnected),
      G.IsStrictlyGenericFrom false ∧
        G.vertexGeodesicDiagram false = ofFamily ![(0, 3 / 2), (0, 5 / 2)] ∧
        G.vertexGeodesicDiagram false ≠ PlanarDiagramSpace.empty := by
  have ha : (0 : ℝ) < 1 := zero_lt_one; have hb : (0 : ℝ) < 2 := two_pos
  have hc : (0 : ℝ) < 4 := by norm_num
  set G := bridge3 1 2 4 ha hb hc
  have hdist := bridge3_dist ha hb hc (by norm_num) (by norm_num)
  have h0T : (0 : Fin 3) ∈ G.shortestPathTree false := by
    rw [G.mem_shortestPathTree_iff_abs_sub_eq, bridge3_src, bridge3_tgt, dist_self, hdist,
      bridge3_len0]; norm_num
  refine ⟨G, inferInstance, inferInstance,
    ⟨bridge3_isGenericFrom ha hb hc (by norm_num) (by norm_num), fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩,
    ?_, bridge3_ne_empty ha hb hc⟩
  · have h1 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ h0T); have h2 : e₂ ≠ 0 := fun h ↦ he₂ (h ▸ h0T)
    rw [G.geodesicEdgeMax_def, G.geodesicEdgeMax_def, bridge3_src, bridge3_tgt, bridge3_src,
      bridge3_tgt, dist_self, hdist] at heq
    have hl1 : G.edgeLen 1 = 2 := bridge3_len1 ha hb hc
    have hl2 : G.edgeLen 2 = 4 := bridge3_len2 ha hb hc
    fin_cases e₁ <;> fin_cases e₂ <;> first
      | rfl | exact absurd rfl h1 | exact absurd rfl h2
      | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq; linarith)
  · convert bridge3_diagram ha hb hc (by norm_num) (by norm_num) using 2
    ext i <;> fin_cases i <;> norm_num

/-- Nontrivial witness separating `IsGenericFrom` from `IsStrictlyGenericFrom` with explicit
nonempty geodesic persistence diagram: the 2-vertex, 3-edge bridge graph with lengths `(1, 2, 2)`
has duplicate chord peaks `3 / 2 = 3 / 2` and diagram `{(0, 3 / 2), (0, 3 / 2)}`. -/
theorem exists_generic_not_strictlyGeneric_vertexGeodesicDiagram_nontrivial :
    ∃ (G : MetricGraph Bool (Fin 3) Empty) (_ : Nontrivial G.Point) (_ : Fact G.IsPreconnected),
      G.IsGenericFrom false ∧ ¬ G.IsStrictlyGenericFrom false ∧
        G.vertexGeodesicDiagram false = ofFamily ![(0, 3 / 2), (0, 3 / 2)] ∧
        G.vertexGeodesicDiagram false ≠ PlanarDiagramSpace.empty := by
  have ha : (0 : ℝ) < 1 := zero_lt_one; have hb : (0 : ℝ) < 2 := two_pos
  set G := bridge3 1 2 2 ha hb hb
  have hdist := bridge3_dist ha hb hb (by norm_num) (by norm_num)
  refine ⟨G, inferInstance, inferInstance,
    bridge3_isGenericFrom ha hb hb (by norm_num) (by norm_num), fun h ↦ ?_,
    ?_, bridge3_ne_empty ha hb hb⟩
  · have h1 : (1 : Fin 3) ∈ (G.shortestPathTree false : Set (Fin 3))ᶜ := by
      rw [Set.mem_compl_iff, Finset.mem_coe, G.mem_shortestPathTree_iff_abs_sub_eq,
        bridge3_src, bridge3_tgt, dist_self, hdist, bridge3_len1]; norm_num
    have h2 : (2 : Fin 3) ∈ (G.shortestPathTree false : Set (Fin 3))ᶜ := by
      rw [Set.mem_compl_iff, Finset.mem_coe, G.mem_shortestPathTree_iff_abs_sub_eq,
        bridge3_src, bridge3_tgt, dist_self, hdist, bridge3_len2]; norm_num
    exact absurd (h.2 h1 h2 (by rw [G.geodesicEdgeMax_def, G.geodesicEdgeMax_def,
      bridge3_src, bridge3_tgt, bridge3_src, bridge3_tgt, bridge3_len1, bridge3_len2])) (by decide)
  · convert bridge3_diagram ha hb hb (by norm_num) (by norm_num) using 2
    ext i <;> fin_cases i <;> norm_num

end BridgeWitnesses
end MetricGraph
