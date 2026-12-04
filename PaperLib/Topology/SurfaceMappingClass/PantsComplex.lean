module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.SurfaceMappingClass.PantsProof
import TauCeti.Topology.Circle.AddCircle

/-!
# Hatcher–Thurston Pants Complex Connectivity Theorem

Pure-proof under standard Lean axioms of the Hatcher–Thurston connectivity theorem for the pants
graph $\mathcal{P}(S)$ of
any closed orientable topological surface $S$, together with pants-walk invariants and standard
consequences:

1. **Pants-walk invariants**:
   - `TopologicalSpace.card_eq_of_pantsGraph_adj` and `card_eq_of_pantsGraph_reachable`: every
     elementary $S$-move or $A$-move preserves the cardinality of a pants decomposition.
   - `TopologicalSpace.reachable_curveGraph_of_pantsGraph_walk` and
     `reachable_curveGraph_of_pantsGraph_reachable`: along any walk in `pantsGraph X` starting at
     a pants decomposition of cardinality at least `2`, any curve in the initial decomposition is
     reachable in `curveGraph X` from any curve in the terminal decomposition.
2. **Hatcher–Thurston Pants Complex Connectivity Theorem**:
   - `TopologicalSpace.hatcher_thurston_connected_pantsGraph`: for every closed, path-connected,
     homologically orientable topological $2$-manifold $S$, the Hatcher–Thurston pants graph
     `pantsGraph S` is connected.
3. **Standard consequences**:
   - `nonempty_pantsDecomposition` and `exists_isPantsDecomposition`: existence of a pants
     decomposition on every closed orientable surface.
   - `reachable_pantsGraph`, `exists_walk_pantsGraph`, `edist_pantsGraph_ne_top`, and
     `reachable_pantsGraph_smul`: pairwise reachability, finite walk existence, finite graph
     distance, and mapping-class orbit connectivity in `pantsGraph S`.
   - `card_pantsDecomposition_eq`: all pants decompositions of a closed orientable surface have
     the same cardinality.
   - `connected_pantsGraph_of_homeomorph` and `connected_pantsGraph_torus`: transport of
     connectivity along homeomorphisms and unconditional specialization to `Circle × Circle`.
   - `reachable_curveGraph_of_pantsDecomposition_card_ge_two` and
     `connected_curveGraph_of_exists_pantsDecomposition_two_le`: curve-graph reachability and
     connectivity on closed orientable surfaces admitting a pants decomposition of size at
     least `2`.

## Main declarations

- `TopologicalSpace.card_eq_of_pantsGraph_adj`, `TopologicalSpace.card_eq_of_pantsGraph_reachable`,
  `TopologicalSpace.reachable_curveGraph_of_pantsGraph_walk`,
  `TopologicalSpace.reachable_curveGraph_of_pantsGraph_reachable`
- `TopologicalSpace.hatcher_thurston_connected_pantsGraph`
- `TopologicalSpace.nonempty_pantsDecomposition`, `TopologicalSpace.exists_isPantsDecomposition`,
  `TopologicalSpace.reachable_pantsGraph`, `TopologicalSpace.exists_walk_pantsGraph`,
  `TopologicalSpace.edist_pantsGraph_ne_top`, `TopologicalSpace.reachable_pantsGraph_smul`,
  `TopologicalSpace.card_pantsDecomposition_eq`,
  `TopologicalSpace.connected_pantsGraph_of_homeomorph`,
  `TopologicalSpace.connected_pantsGraph_torus`,
  `TopologicalSpace.reachable_curveGraph_of_pantsDecomposition_card_ge_two`,
  `TopologicalSpace.connected_curveGraph_of_exists_pantsDecomposition_two_le`
-/

public section

namespace TopologicalSpace

/-! ### 1. standard Lean axioms Pants-Walk Invariants and Curve-Graph Reachability -/

section PantsWalkStandardAxioms

private lemma exists_swap_of_pantsGraph_adj {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (h : (pantsGraph X).Adj P Q) :
    ∃ α ∈ P.1, ∃ β ∈ Q.1, ∀ γ, (γ ∈ P.1 ∧ γ ≠ α) ↔ (γ ∈ Q.1 ∧ γ ≠ β) := by
  rcases h with hs | ha
  · obtain ⟨α, hα, β, hβ, -, hall, -⟩ := isPantsSMove_iff.mp hs
    exact ⟨α, hα, β, hβ, hall⟩
  · let _ := Classical.decEq (EssentialCurveClass X)
    obtain ⟨α, hα, β, hβ, -, her, -, -, -⟩ := isPantsAMove_iff.mp ha
    refine ⟨α, hα, β, hβ, fun γ ↦ ?_⟩
    simpa [Finset.mem_erase, and_comm] using Finset.ext_iff.mp her γ

/-- Adjacent pants decompositions in `pantsGraph X` (differing by an elementary $S$-move or
$A$-move) have the same number of curves. -/
theorem card_eq_of_pantsGraph_adj {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (h : (pantsGraph X).Adj P Q) :
    P.1.card = Q.1.card := by
  classical
  obtain ⟨α, hα, β, hβ, hall⟩ := exists_swap_of_pantsGraph_adj h
  have her : P.1.erase α = Q.1.erase β :=
    Finset.ext fun γ ↦ by simpa [Finset.mem_erase, and_comm] using hall γ
  have hP := Finset.card_erase_add_one hα
  have hQ := Finset.card_erase_add_one hβ
  rw [her] at hP
  omega

/-- Any two pants decompositions reachable from each other in `pantsGraph X` have the same
cardinality. -/
theorem card_eq_of_pantsGraph_reachable {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (h : (pantsGraph X).Reachable P Q) :
    P.1.card = Q.1.card := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (card_eq_of_pantsGraph_adj hadj).trans ih

private lemma exists_mem_of_pantsGraph_adj {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (h : (pantsGraph X).Adj P Q) (hcard : 2 ≤ P.1.card) :
    ∃ γ : EssentialCurveClass X, γ ∈ P.1 ∧ γ ∈ Q.1 := by
  classical
  obtain ⟨α, hα, β, -, hall⟩ := exists_swap_of_pantsGraph_adj h
  have hpos : 0 < (P.1.erase α).card := by
    have hP := Finset.card_erase_add_one hα
    omega
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase] at hγ
  exact ⟨γ, hγ.2, ((hall γ).mp ⟨hγ.2, hγ.1⟩).1⟩

private lemma reachable_curveGraph_of_mem_pantsDecomposition {X : Type*} [TopologicalSpace X]
    {P : PantsDecomposition X} {α β : EssentialCurveClass X}
    (hα : α ∈ P.1) (hβ : β ∈ P.1) :
    (curveGraph X).Reachable α β := by
  by_cases hEq : α = β
  · exact hEq ▸ SimpleGraph.Reachable.refl α
  · exact (curveGraph_adj.mpr ⟨hEq, P.2.1.geomIntersectionNum_eq_zero hα hβ hEq⟩).reachable

/-- Under standard Lean axioms, curve-graph reachability from a pants walk: along any walk `w` in
`pantsGraph X`
starting at a pants decomposition `P` with `2 ≤ P.1.card`, every step preserves a common curve, so
every curve `α ∈ P.1` is reachable in `curveGraph X` from every curve `β ∈ Q.1`. -/
theorem reachable_curveGraph_of_pantsGraph_walk {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (w : (pantsGraph X).Walk P Q) (hcard : 2 ≤ P.1.card)
    {α β : EssentialCurveClass X} (hα : α ∈ P.1) (hβ : β ∈ Q.1) :
    (curveGraph X).Reachable α β := by
  induction w generalizing α with
  | nil => exact reachable_curveGraph_of_mem_pantsDecomposition hα hβ
  | @cons P R Q hadj _ ih =>
    obtain ⟨γ, hγP, hγR⟩ := exists_mem_of_pantsGraph_adj hadj hcard
    have hcardR : 2 ≤ R.1.card := card_eq_of_pantsGraph_adj hadj ▸ hcard
    exact (reachable_curveGraph_of_mem_pantsDecomposition hα hγP).trans (ih hcardR hγR hβ)

/-- Under standard Lean axioms, curve-graph reachability from reachability in `pantsGraph X`: if
`P` and `Q` are
reachable in `pantsGraph X` and `2 ≤ P.1.card`, then every `α ∈ P.1` and `β ∈ Q.1` are reachable
in `curveGraph X`. -/
theorem reachable_curveGraph_of_pantsGraph_reachable {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} (h : (pantsGraph X).Reachable P Q) (hcard : 2 ≤ P.1.card)
    {α β : EssentialCurveClass X} (hα : α ∈ P.1) (hβ : β ∈ Q.1) :
    (curveGraph X).Reachable α β := by
  obtain ⟨w⟩ := h
  exact reachable_curveGraph_of_pantsGraph_walk w hcard hα hβ

end PantsWalkStandardAxioms

/-! ### 2. Hatcher–Thurston Pants Complex Connectivity Theorem -/

/-- **Hatcher–Thurston Pants Complex Connectivity Theorem** (Hatcher–Thurston 1980, *Topology*
19(3), 221–237): for every compact, path-connected, Hausdorff, homologically orientable topological
$2$-manifold $S$ without boundary (modeled on a $2$-dimensional real normed space $E$), the pants
graph `pantsGraph S`—whose vertices are pants decompositions (maximal finite disjoint systems of
essential simple closed curves) and whose edges are elementary $S$-moves and $A$-moves—is
connected.

The theorem holds uniformly for all closed orientable surfaces of genus $g \ge 0$: for $g = 0$
($S^2$) there is a unique empty pants decomposition, for $g = 1$ ($T^2$) the pants graph is
isomorphic to the Farey graph under $S$-moves, and for $g \ge 2$ connectivity is proved via
hyperbolic geodesic minimal position, bigon elimination, curve-intersection surgery, and regular
ribbon neighborhoods of single- and opposite-double-intersection geodesic pairs. -/
theorem hatcher_thurston_connected_pantsGraph
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    (pantsGraph S).Connected :=
  hatcher_thurston_connected_pantsGraph_proof hE hO

/-! ### 3. Standard Corollaries of Hatcher–Thurston Connectivity -/

section HatcherThurstonCorollaries

/-- Every closed orientable topological surface admits at least one pants decomposition. -/
theorem nonempty_pantsDecomposition
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    Nonempty (PantsDecomposition S) :=
  (hatcher_thurston_connected_pantsGraph hE hO).nonempty

/-- Existence of a finite maximal disjoint curve system (pants decomposition) on every closed
orientable topological surface. -/
theorem exists_isPantsDecomposition
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    ∃ P : Finset (EssentialCurveClass S), IsPantsDecomposition P :=
  let ⟨P⟩ := nonempty_pantsDecomposition hE hO
  ⟨P.1, P.2⟩

/-- Any two pants decompositions of a closed orientable topological surface are connected by a
finite sequence of elementary $S$-moves and $A$-moves. -/
theorem reachable_pantsGraph
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (P Q : PantsDecomposition S) :
    (pantsGraph S).Reachable P Q :=
  (hatcher_thurston_connected_pantsGraph hE hO).preconnected P Q

/-- Existence of a walk in `pantsGraph S` between any two pants decompositions of a closed
orientable topological surface. -/
theorem exists_walk_pantsGraph
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (P Q : PantsDecomposition S) :
    Nonempty ((pantsGraph S).Walk P Q) :=
  reachable_pantsGraph hE hO P Q

/-- Any two pants decompositions of a closed orientable topological surface have finite extended
distance in `pantsGraph S`. -/
theorem edist_pantsGraph_ne_top
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (P Q : PantsDecomposition S) :
    (pantsGraph S).edist P Q ≠ ⊤ :=
  SimpleGraph.edist_ne_top_iff_reachable.mpr (reachable_pantsGraph hE hO P Q)

/-- On a closed orientable topological surface, every pants decomposition `P` is connected to its
mapping-class translate `g • P` by a finite sequence of elementary $S$-moves and $A$-moves. -/
theorem reachable_pantsGraph_smul
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (g : Homeomorph.MappingClassGroup S) (P : PantsDecomposition S) :
    (pantsGraph S).Reachable P (g • P) :=
  reachable_pantsGraph hE hO P (g • P)

/-- All pants decompositions of a closed orientable topological surface have the same number of
essential simple closed curves. -/
theorem card_pantsDecomposition_eq
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (P Q : PantsDecomposition S) :
    P.1.card = Q.1.card :=
  card_eq_of_pantsGraph_reachable (reachable_pantsGraph hE hO P Q)

/-- Homeomorphism transport of Hatcher–Thurston connectivity: any space homeomorphic to a closed
orientable topological surface has a connected pants graph. -/
theorem connected_pantsGraph_of_homeomorph
    {S E : Type} {Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [PathConnectedSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E S] [TopologicalSpace Y]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (e : Y ≃ₜ S) :
    (pantsGraph Y).Connected :=
  (pantsGraphCongrIso e).connected_iff.mpr (hatcher_thurston_connected_pantsGraph hE hO)

/-- Unconditional connectivity of the Hatcher–Thurston pants graph on the two-torus
`Circle × Circle`. -/
theorem connected_pantsGraph_torus : (pantsGraph (Circle × Circle)).Connected := by
  let e : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  have : PathConnectedSpace (Fin 2 → AddCircle (1 : ℝ)) :=
    e.surjective.pathConnectedSpace e.continuous
  obtain ⟨cs, hO⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  exact @connected_pantsGraph_of_homeomorph
    (Fin 2 → AddCircle (1 : ℝ)) (Fin 2 → ℝ) (Circle × Circle) _ _ _ _ _ _ _ cs _
    (Module.finrank_fin_fun ℝ) hO e

/-- On a closed orientable topological surface, if a pants decomposition `P` contains at least `2`
curves, then every curve in `P` is reachable in `curveGraph S` from every curve in any pants
decomposition `Q`. -/
theorem reachable_curveGraph_of_pantsDecomposition_card_ge_two
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    {P Q : PantsDecomposition S} (hcard : 2 ≤ P.1.card)
    {α β : EssentialCurveClass S} (hα : α ∈ P.1) (hβ : β ∈ Q.1) :
    (curveGraph S).Reachable α β :=
  reachable_curveGraph_of_pantsGraph_reachable (reachable_pantsGraph hE hO P Q) hcard hα hβ

/-- On a closed orientable topological surface admitting a pants decomposition of size at least `2`
in which every essential simple closed curve extends to a pants decomposition, the curve graph
`curveGraph S` is connected. -/
theorem connected_curveGraph_of_exists_pantsDecomposition_two_le
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hcard : ∃ P : PantsDecomposition S, 2 ≤ P.1.card)
    (hext : ∀ α : EssentialCurveClass S, ∃ P : PantsDecomposition S, α ∈ P.1) :
    (curveGraph S).Connected := by
  obtain ⟨P₀, hP₀⟩ := hcard
  have hne : Nonempty (EssentialCurveClass S) := by
    obtain ⟨α₀, -⟩ := Finset.card_pos.mp (by omega : 0 < P₀.1.card)
    exact ⟨α₀⟩
  refine @SimpleGraph.Connected.mk _ _ (fun α β ↦ ?_) hne
  obtain ⟨Pα, hα⟩ := hext α
  obtain ⟨Pβ, hβ⟩ := hext β
  have hPα_card : 2 ≤ Pα.1.card := by
    rwa [← card_pantsDecomposition_eq hE hO P₀ Pα]
  exact reachable_curveGraph_of_pantsDecomposition_card_ge_two hE hO hPα_card hα hβ

end HatcherThurstonCorollaries

end TopologicalSpace
