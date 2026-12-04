module

public import PaperLib.Topology.Surface.EulerGenus
public import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
public import TauCeti.Geometry.Manifold.Morse.CWModel

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus

/-!
# Closed Surface Euler--Genus Identity and Multigraph Gluing Genus Formulas

This module proves the unconditional Euler--genus identity `χ(S) = 2 - 2g(S)` for closed connected
oriented two-manifolds, introduces the first Betti number (cycle rank) `TauCeti.SerreGraph.bettiOne`
of a finite Serre multigraph admitting parallel edges and self-loops, establishes the punctured
Euler--characteristic multigraph genus formula `g(C_Γ) = ∑_v g(C_v) + b₁(Γ)` for connected gluing
multigraphs, constructs star gluing multigraphs `TauCeti.SerreGraph.starGraph` for relative and
simultaneous block surface sums, and provides a disconnected sharpness counterexample.

## Main declarations

- `TauCeti.HomologicalOrientation.finiteCWType_of_closed_surface`,
  `TauCeti.HomologicalOrientation.even_finrank_singularHomology_one_of_closed_surface`,
  `TauCeti.HomologicalOrientation.finrank_singularHomology_one_eq_two_mul_surfaceGenus`,
  `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_surfaceGenus`,
  `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_surfaceGenus_of_smooth`:
  every closed connected homologically oriented topological (or smooth) `2`-manifold has finite CW
  type, even first rational Betti number `2 * surfaceGenus S`, and Euler characteristic
  `eulerChar S = 2 - 2 * (surfaceGenus S : ℤ)`.
- `TauCeti.SerreGraph.bettiOne`, `TauCeti.SerreGraph.bettiOne_def`,
  `TauCeti.SerreGraph.bettiOne_add_card_eq`,
  `TauCeti.SerreGraph.bettiOne_add_card_eq_of_connected`,
  `TauCeti.SerreGraph.intCast_bettiOne_eq_of_connected`:
  first Betti number of a finite Serre multigraph and its connected cycle-rank formula.
- `TauCeti.SerreGraph.surfaceGenus_eq_sum_add_bettiOne`:
  punctured-surface multigraph genus formula `g(C_Γ) = ∑ v, g(C_v) + b₁(Γ, O)` for connected
  gluing multigraphs.
- `TauCeti.SerreGraph.disconnectedTwoVertexGraph`,
  `TauCeti.SerreGraph.isOrientation_empty_disconnectedTwoVertexGraph`,
  `TauCeti.SerreGraph.not_connected_disconnectedTwoVertexGraph`,
  `TauCeti.SerreGraph.bettiOne_disconnectedTwoVertexGraph`,
  `TauCeti.SerreGraph.intCast_bettiOne_disconnectedTwoVertexGraph_ne`:
  edgeless two-vertex counterexample showing connectedness is necessary for `b₁ = |O| - |V| + 1`.
- `TauCeti.SerreGraph.starGraph`, `TauCeti.SerreGraph.instFintypeStarGraphV`,
  `TauCeti.SerreGraph.starOrientation`, `TauCeti.SerreGraph.isOrientation_starOrientation`,
  `TauCeti.SerreGraph.starOrientationEquiv`, `TauCeti.SerreGraph.card_starOrientation`,
  `TauCeti.SerreGraph.card_starGraph_V`, `TauCeti.SerreGraph.connected_supportGraph_starGraph`,
  `TauCeti.SerreGraph.bettiOne_starGraph`,
  `TauCeti.SerreGraph.surfaceGenus_star_of_eulerChar_punctured`,
  `TauCeti.SerreGraph.surfaceGenus_block_of_eulerChar_punctured`:
  star gluing multigraphs (`b₁ = m - |I|`) and single-hub / block-partition genus formulas.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Module Topology
open scoped Manifold ContDiff

/-! ### Closed oriented surface Euler--genus identity -/

namespace TauCeti.HomologicalOrientation

section ClosedSurfaceEulerGenus

variable {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]

omit [ConnectedSpace S] in
private lemma exists_sphere_two_homeomorph_of_genus_zero [PathConnectedSpace S]
    (o : HomologicalOrientation S E 2) (hE : finrank ℝ E = 2) (hg : surfaceGenus S = 0) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨w, hw, ⟨ePoly⟩⟩ :=
    Homeomorph.MappingClassGroup.exists_surfaceWord_homeomorph_of_closed_surface
      (S := S) (E := E) hE
  rcases Homeomorph.MappingClassGroup.polygonQuotient_orientable_of_homologicalOrientation
      hE ⟨o⟩ hw ePoly with ⟨⟨eSph⟩⟩ | ⟨g, hg1, ⟨eNorm⟩⟩
  · obtain ⟨eOne⟩ := Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph
    let eS2 : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
        (by simp [Complex.finrank_real_complex])
    exact ⟨(eSph.trans eOne).trans eS2⟩
  · exfalso
    by_cases hg_eq : g = 1
    · subst hg_eq
      obtain ⟨eTorus⟩ :=
        Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph
      have hEq : surfaceGenus S = surfaceGenus (Circle × Circle) :=
        (eNorm.trans eTorus).surfaceGenus_eq
      rw [hg, surfaceGenus_circle_prod_circle] at hEq
      omega
    · have hg2 : 2 ≤ g := by omega
      have : NeZero g := ⟨by omega⟩
      let eHyp := UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
      have hEq : surfaceGenus S = surfaceGenus (UpperHalfPlane.HyperbolicSurface hg2) :=
        (eNorm.trans eHyp).surfaceGenus_eq
      rw [hg, UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2] at hEq
      omega

/-- Every compact connected Hausdorff topological `2`-manifold carrying a homological orientation
has finite CW type. -/
theorem finiteCWType_of_closed_surface (o : HomologicalOrientation S E 2)
    (hE : finrank ℝ E = 2) : FiniteCWType S := by
  have := ChartedSpace.locallyPathConnectedSpace E S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  by_cases hg : surfaceGenus S = 0
  · obtain ⟨e⟩ := o.exists_sphere_two_homeomorph_of_genus_zero hE hg
    exact e.toHomotopyEquiv.finiteCWType
  · obtain ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩ :=
      Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph
        hE ⟨o⟩ (Nat.one_le_iff_ne_zero.mpr hg)
    · exact e.toHomotopyEquiv.finiteCWType
    · exact e.toHomotopyEquiv.finiteCWType

/-- **Closed surface Euler--genus identity**: for every compact connected Hausdorff topological
`2`-manifold `S` with homological orientation `o` (`finrank ℝ E = 2`),
`eulerChar S = 2 - 2 * (surfaceGenus S : ℤ)`. -/
theorem eulerChar_eq_two_sub_two_mul_surfaceGenus [FiniteCWType S]
    (o : HomologicalOrientation S E 2) (hE : finrank ℝ E = 2) :
    eulerChar S = 2 - 2 * (surfaceGenus S : ℤ) := by
  have := ChartedSpace.locallyPathConnectedSpace E S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  by_cases hg : surfaceGenus S = 0
  · obtain ⟨e⟩ := o.exists_sphere_two_homeomorph_of_genus_zero hE hg
    rw [e.eulerChar_eq, eulerChar_sphere (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)), hg]
    norm_num
  · obtain ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩ :=
      Homeomorph.MappingClassGroup.exists_torus_or_hyperbolicSurface_homeomorph
        hE ⟨o⟩ (Nat.one_le_iff_ne_zero.mpr hg)
    · have hg1 : surfaceGenus S = 1 := by
        rw [e.surfaceGenus_eq, surfaceGenus_circle_prod_circle]
      rw [e.eulerChar_eq, eulerChar_prod, eulerChar_circle, zero_mul, hg1]
      norm_num
    · have hgg : surfaceGenus S = g := by
        rw [e.surfaceGenus_eq, UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]
      rw [e.eulerChar_eq, UpperHalfPlane.eulerChar_hyperbolicSurface hg2, hgg]

/-- The first rational Betti number `finrank ℚ H₁(S; ℚ)` of any closed connected homologically
oriented `2`-manifold `S` is even. -/
theorem even_finrank_singularHomology_one_of_closed_surface
    (o : HomologicalOrientation S E 2) (hE : finrank ℝ E = 2) :
    Even (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of S))) := by
  let _ : FiniteCWType S := o.finiteCWType_of_closed_surface hE
  exact (o.eulerChar_eq_two_sub_two_mul_surfaceGenus_iff hE).mp
    (o.eulerChar_eq_two_sub_two_mul_surfaceGenus hE)

/-- For any closed connected homologically oriented `2`-manifold `S`,
`finrank ℚ H₁(S; ℚ) = 2 * surfaceGenus S`. -/
theorem finrank_singularHomology_one_eq_two_mul_surfaceGenus
    (o : HomologicalOrientation S E 2) (hE : finrank ℝ E = 2) :
    finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of S)) = 2 * surfaceGenus S := by
  let _ : FiniteCWType S := o.finiteCWType_of_closed_surface hE
  have hχ := HomologicalOrientation.eulerChar_eq_two_sub_finrank_singularHomology_one o hE
  have hg := o.eulerChar_eq_two_sub_two_mul_surfaceGenus hE
  omega

end ClosedSurfaceEulerGenus

/-- Every compact connected smooth `2`-manifold modelled on `EuclideanSpace ℝ (Fin 2)` carrying a
homological orientation `o` satisfies `eulerChar S = 2 - 2 * (surfaceGenus S : ℤ)` with respect to
its Morse finite CW structure `FiniteCWType.of_isManifold`. -/
theorem eulerChar_eq_two_sub_two_mul_surfaceGenus_of_smooth {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin 2)) 2) :
    @eulerChar S _ (FiniteCWType.of_isManifold (I := 𝓡 2) (M := S)) =
      2 - 2 * (surfaceGenus S : ℤ) := by
  let _ : FiniteCWType S := FiniteCWType.of_isManifold (I := 𝓡 2) (M := S)
  exact o.eulerChar_eq_two_sub_two_mul_surfaceGenus (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))

end TauCeti.HomologicalOrientation

/-! ### Multigraph first Betti number and gluing genus formula -/

namespace TauCeti.SerreGraph

/-- First Betti number (cycle rank) `b₁(Γ, O) = dim_ℚ ker(∂₁ : ℚ^{(O)} → ℚ^{(V)})` of a Serre
multigraph `Γ` with chosen dart set `O`. -/
def bettiOne (Γ : SerreGraph) (O : Set Γ.E) : ℕ :=
  finrank ℚ (Γ.incidenceBoundary O ℚ).ker

/-- Definitional unfolding of `SerreGraph.bettiOne`. -/
theorem bettiOne_def (Γ : SerreGraph) (O : Set Γ.E) :
    Γ.bettiOne O = finrank ℚ (Γ.incidenceBoundary O ℚ).ker := (rfl)

/-- Cycle-rank identity `b₁(Γ, O) + |V(Γ)| = |O| + |π₀(Γ)|` for a finite Serre multigraph. -/
theorem bettiOne_add_card_eq (Γ : SerreGraph) (O : Set Γ.E) [Finite Γ.V] [Finite O] :
    Γ.bettiOne O + Nat.card Γ.V =
      Nat.card O + Nat.card (Γ.supportGraph O).ConnectedComponent :=
  Γ.finrank_ker_incidenceBoundary_add_card (O := O) (R := ℚ)

/-- For a nonempty connected finite Serre multigraph `(Γ, O)`,
`b₁(Γ, O) + |V(Γ)| = |O| + 1`. -/
theorem bettiOne_add_card_eq_of_connected (Γ : SerreGraph) (O : Set Γ.E) [Finite Γ.V] [Finite O]
    (hconn : (Γ.supportGraph O).Connected) :
    Γ.bettiOne O + Nat.card Γ.V = Nat.card O + 1 := by
  have : Nonempty Γ.V := hconn.nonempty
  have : Subsingleton (Γ.supportGraph O).ConnectedComponent :=
    ⟨fun c₁ c₂ ↦ c₁.induction_on fun v₁ ↦ c₂.induction_on fun v₂ ↦
      SimpleGraph.ConnectedComponent.sound (hconn.preconnected v₁ v₂)⟩
  have : Nonempty (Γ.supportGraph O).ConnectedComponent :=
    ⟨(Γ.supportGraph O).connectedComponentMk (Classical.arbitrary Γ.V)⟩
  rw [Γ.bettiOne_add_card_eq O, Nat.card_unique (α := (Γ.supportGraph O).ConnectedComponent)]

/-- Integer form of the connected multigraph cycle-rank identity:
`(b₁(Γ, O) : ℤ) = |O| - |V(Γ)| + 1`. -/
theorem intCast_bettiOne_eq_of_connected (Γ : SerreGraph) (O : Set Γ.E) [Finite Γ.V] [Finite O]
    (hconn : (Γ.supportGraph O).Connected) :
    (Γ.bettiOne O : ℤ) = (Nat.card O : ℤ) - (Nat.card Γ.V : ℤ) + 1 := by
  have h := Γ.bettiOne_add_card_eq_of_connected O hconn
  omega

/-- **Multigraph genus formula**: if `{C_v}_{v ∈ V(Γ)}` and `C_Γ` are closed connected
homologically oriented `2`-manifolds obtained by puncturing each `C_v` at `d v` points with
`∑ v, d v = 2 * |O|` so that `χ(C_Γ) = ∑ v, (χ(C_v) - d v)`, and `(Γ, O)` is connected, then
`g(C_Γ) = ∑ v, g(C_v) + b₁(Γ, O)`. -/
theorem surfaceGenus_eq_sum_add_bettiOne (Γ : SerreGraph) (O : Set Γ.E)
    [Fintype Γ.V] [Finite O] (hconn : (Γ.supportGraph O).Connected)
    {C : Γ.V → Type} {EC : Γ.V → Type}
    [∀ v, TopologicalSpace (C v)] [∀ v, T2Space (C v)]
    [∀ v, CompactSpace (C v)] [∀ v, ConnectedSpace (C v)]
    [∀ v, NormedAddCommGroup (EC v)] [∀ v, NormedSpace ℝ (EC v)]
    [∀ v, FiniteDimensional ℝ (EC v)] [∀ v, ChartedSpace (EC v) (C v)]
    [∀ v, FiniteCWType (C v)]
    (oC : ∀ v, HomologicalOrientation (C v) (EC v) 2)
    (hEC : ∀ v, finrank ℝ (EC v) = 2)
    {S : Type} {ES : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [ChartedSpace ES S]
    [FiniteCWType S] (oS : HomologicalOrientation S ES 2) (hES : finrank ℝ ES = 2)
    (d : Γ.V → ℕ) (hd : ∑ v : Γ.V, d v = 2 * Nat.card O)
    (hχ : eulerChar S = ∑ v : Γ.V, (eulerChar (C v) - (d v : ℤ))) :
    surfaceGenus S = (∑ v : Γ.V, surfaceGenus (C v)) + Γ.bettiOne O := by
  have hS := oS.eulerChar_eq_two_sub_two_mul_surfaceGenus hES
  have hCv : ∀ v : Γ.V, eulerChar (C v) = 2 - 2 * (surfaceGenus (C v) : ℤ) :=
    fun v ↦ (oC v).eulerChar_eq_two_sub_two_mul_surfaceGenus (hEC v)
  have hsum : ∑ v : Γ.V, (eulerChar (C v) - (d v : ℤ)) =
      2 * (Fintype.card Γ.V : ℤ) - 2 * ((∑ v : Γ.V, surfaceGenus (C v) : ℕ) : ℤ) -
        ((∑ v : Γ.V, d v : ℕ) : ℤ) := by
    simp only [hCv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sum, ← Finset.mul_sum]
    ring
  have hb := Γ.bettiOne_add_card_eq_of_connected O hconn
  rw [Nat.card_eq_fintype_card] at hb
  rw [hS, hsum, hd, Nat.cast_mul, Nat.cast_ofNat] at hχ
  omega

/-- Edgeless two-vertex Serre graph witnessing the necessity of connectedness in the cycle-rank and
multigraph genus formulas. -/
@[expose] def disconnectedTwoVertexGraph : SerreGraph where
  V := Bool
  E := PEmpty
  src := PEmpty.elim
  rev := PEmpty.elim
  rev_rev := fun e ↦ e.elim
  rev_ne := fun e ↦ e.elim

/-- The empty dart set is an orientation of `disconnectedTwoVertexGraph`. -/
theorem isOrientation_empty_disconnectedTwoVertexGraph :
    disconnectedTwoVertexGraph.IsOrientation ∅ :=
  (disconnectedTwoVertexGraph.isOrientation_iff ∅).mpr fun e ↦ e.elim

/-- `disconnectedTwoVertexGraph` is not connected (`|π₀| = 2`). -/
theorem not_connected_disconnectedTwoVertexGraph :
    ¬ (disconnectedTwoVertexGraph.supportGraph ∅).Connected := by
  intro hconn
  rcases hconn.preconnected false true with ⟨w⟩
  cases w with
  | @cons _ b _ hadj _ =>
    rcases (disconnectedTwoVertexGraph.supportGraph_adj ∅ false b).mp hadj with
      ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩
    · exact e.elim
    · exact e.elim

/-- `bettiOne` of `disconnectedTwoVertexGraph` is `0`. -/
@[simp] theorem bettiOne_disconnectedTwoVertexGraph :
    disconnectedTwoVertexGraph.bettiOne ∅ = 0 := by
  rw [bettiOne_def]
  exact finrank_zero_of_subsingleton

/-- Connectedness sharpness: on `disconnectedTwoVertexGraph`,
`(bettiOne : ℤ) = 0 ≠ |O| - |V| + 1 = -1`. -/
theorem intCast_bettiOne_disconnectedTwoVertexGraph_ne :
    (disconnectedTwoVertexGraph.bettiOne ∅ : ℤ) ≠
      (Nat.card (∅ : Set disconnectedTwoVertexGraph.E) : ℤ) -
        (Nat.card disconnectedTwoVertexGraph.V : ℤ) + 1 := by
  simp [disconnectedTwoVertexGraph]

/-! ### Star gluing multigraphs and block-partition genus formulas -/

/-- Star Serre multigraph on vertex set `Option I` (`none` as hub vertex `⋆`, `some i` as leaf
vertex `i ∈ I`) with `d i` parallel edges between `none` and `some i` for each `i ∈ I`. -/
@[expose] def starGraph (I : Type*) (d : I → ℕ) : SerreGraph where
  V := Option I
  E := Σ i : I, Fin (d i) × Bool
  src e := cond e.2.2 (some e.1) none
  rev e := ⟨e.1, e.2.1, !e.2.2⟩
  rev_rev e := by
    rcases e with ⟨i, k, b⟩
    simp
  rev_ne e := by
    rcases e with ⟨i, k, b⟩
    cases b <;> simp

/-- When `I` is finite, `(starGraph I d).V = Option I` carries its canonical `Fintype` instance. -/
instance instFintypeStarGraphV {I : Type*} [Fintype I] (d : I → ℕ) :
    Fintype (starGraph I d).V :=
  inferInstanceAs (Fintype (Option I))

/-- Canonical hub-to-leaf orientation `{⟨i, k, false⟩}` of `starGraph I d`. -/
@[expose] def starOrientation (I : Type*) (d : I → ℕ) : Set (starGraph I d).E :=
  {e | e.2.2 = false}

/-- `starOrientation I d` chooses exactly one dart from each reverse pair of `starGraph I d`. -/
theorem isOrientation_starOrientation (I : Type*) (d : I → ℕ) :
    (starGraph I d).IsOrientation (starOrientation I d) := by
  rw [(starGraph I d).isOrientation_iff]
  rintro ⟨i, k, b⟩
  cases b
  · exact ⟨fun _ h ↦ Bool.noConfusion h, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ False.elim (h rfl)⟩

/-- Equivalence between the oriented edges `starOrientation I d` and `Σ i : I, Fin (d i)`. -/
def starOrientationEquiv (I : Type*) (d : I → ℕ) :
    ↥(starOrientation I d) ≃ Σ i : I, Fin (d i) where
  toFun e := ⟨e.1.1, e.1.2.1⟩
  invFun p := ⟨⟨p.1, p.2, false⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨i, k, b⟩, hb⟩
    have hb' : b = false := hb
    subst hb'
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- The number of oriented edges in `starGraph I d` is `∑ i : I, d i`. -/
theorem card_starOrientation {I : Type*} [Fintype I] (d : I → ℕ) :
    Nat.card ↥(starOrientation I d) = ∑ i : I, d i := by
  rw [Nat.card_congr (starOrientationEquiv I d), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- The number of vertices of `starGraph I d` is `Fintype.card I + 1`. -/
theorem card_starGraph_V {I : Type*} [Fintype I] (d : I → ℕ) :
    Nat.card (starGraph I d).V = Fintype.card I + 1 := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_option

/-- Whenever `1 ≤ d i` for every `i : I`, `starGraph I d` is nonempty and connected. -/
theorem connected_supportGraph_starGraph {I : Type*} (d : I → ℕ) (hd : ∀ i : I, 1 ≤ d i) :
    ((starGraph I d).supportGraph (starOrientation I d)).Connected := by
  have hreach_none : ∀ v : (starGraph I d).V,
      ((starGraph I d).supportGraph (starOrientation I d)).Reachable (none : Option I) v := by
    intro v
    rcases (v : Option I) with _ | i
    · exact SimpleGraph.Reachable.refl (none : Option I)
    · exact SimpleGraph.Adj.reachable <|
        ((starGraph I d).supportGraph_adj (starOrientation I d)
          (none : (starGraph I d).V) (some i : (starGraph I d).V)).mpr
          ⟨fun h ↦ (by cases h),
            Or.inl ⟨⟨i, ⟨0, hd i⟩, false⟩, rfl, rfl, rfl⟩⟩
  exact
    { preconnected := fun u v ↦ (hreach_none u).symm.trans (hreach_none v)
      nonempty := ⟨(none : Option I)⟩ }

/-- **Cycle rank of a star gluing multigraph**: when `1 ≤ d i` for every `i ∈ I`,
`bettiOne (starGraph I d) (starOrientation I d) = (∑ i, d i) - |I|`. -/
@[simp] theorem bettiOne_starGraph {I : Type*} [Fintype I] (d : I → ℕ)
    (hd : ∀ i : I, 1 ≤ d i) :
    (starGraph I d).bettiOne (starOrientation I d) = (∑ i, d i) - Fintype.card I := by
  have : Finite ↥(starOrientation I d) :=
    Finite.of_equiv (Σ i : I, Fin (d i)) (starOrientationEquiv I d).symm
  have hle : Fintype.card I ≤ ∑ i : I, d i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hd i
  have hb := (starGraph I d).bettiOne_add_card_eq_of_connected (starOrientation I d)
    (connected_supportGraph_starGraph d hd)
  rw [card_starGraph_V, card_starOrientation] at hb
  omega

section StarGenus

@[reducible] private def StarSurface {I : Type*} (F : Type) (C : I → Type) : Option I → Type
  | none => F
  | some i => C i

/-- **Relative surface-summing genus formula** derived from punctured Euler characteristics via
`SerreGraph.starGraph`: if `1 ≤ d i` for all `i : I` (`m = ∑ i, d i`) and
`χ(C) = (χ(F) - m) + ∑ i, (χ(C_i) - d i)`, then
`g(C) = g(F) + (∑ i, g(C_i)) + m - |I|`. -/
theorem surfaceGenus_star_of_eulerChar_punctured {I : Type*} [Fintype I]
    {F EF : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [ChartedSpace EF F]
    [FiniteCWType F] (oF : HomologicalOrientation F EF 2) (hEF : finrank ℝ EF = 2)
    {C : I → Type} {EC : I → Type}
    [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
    [∀ i, NormedAddCommGroup (EC i)] [∀ i, NormedSpace ℝ (EC i)]
    [∀ i, FiniteDimensional ℝ (EC i)] [∀ i, ChartedSpace (EC i) (C i)]
    [∀ i, FiniteCWType (C i)]
    (oC : ∀ i, HomologicalOrientation (C i) (EC i) 2) (hEC : ∀ i, finrank ℝ (EC i) = 2)
    {S ES : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [ChartedSpace ES S]
    [FiniteCWType S] (oS : HomologicalOrientation S ES 2) (hES : finrank ℝ ES = 2)
    (d : I → ℕ) (hd : ∀ i : I, 1 ≤ d i)
    (hχ : eulerChar S =
      (eulerChar F - ((∑ i : I, d i : ℕ) : ℤ)) + ∑ i : I, (eulerChar (C i) - (d i : ℤ))) :
    surfaceGenus S =
      surfaceGenus F + (∑ i : I, surfaceGenus (C i)) + (∑ i : I, d i) - Fintype.card I := by
  have hfinO : Finite ↥(starOrientation I d) :=
    Finite.of_equiv (Σ i : I, Fin (d i)) (starOrientationEquiv I d).symm
  let instTop : ∀ v : Option I, TopologicalSpace (StarSurface F C v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instT2 : ∀ v : Option I, @T2Space (StarSurface F C v) (instTop v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instComp : ∀ v : Option I, @CompactSpace (StarSurface F C v) (instTop v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instConn : ∀ v : Option I, @ConnectedSpace (StarSurface F C v) (instTop v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instNACG : ∀ v : Option I, NormedAddCommGroup (StarSurface EF EC v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instNS : ∀ v : Option I,
      @NormedSpace ℝ (StarSurface EF EC v) _ (instNACG v).toSeminormedAddCommGroup :=
    fun | none => inferInstance | some _ => inferInstance
  let instFD : ∀ v : Option I,
      @FiniteDimensional ℝ (StarSurface EF EC v) _
        (instNACG v).toAddCommGroup (instNS v).toModule :=
    fun | none => inferInstance | some _ => inferInstance
  let instCS : ∀ v : Option I,
      @ChartedSpace (StarSurface EF EC v) (instNACG v).toUniformSpace.toTopologicalSpace
        (StarSurface F C v) (instTop v) :=
    fun | none => inferInstance | some _ => inferInstance
  let instCW : ∀ v : Option I, @FiniteCWType (StarSurface F C v) (instTop v) :=
    fun | none => inferInstance | some _ => inferInstance
  let oCV : ∀ v : Option I,
      @HomologicalOrientation (StarSurface F C v) (StarSurface EF EC v)
        (instTop v) (instT2 v) (instNACG v) (instNS v) (instFD v) (instCS v) 2 :=
    fun v ↦ Option.casesOn
      (motive := fun w ↦ @HomologicalOrientation (StarSurface F C w) (StarSurface EF EC w)
        (instTop w) (instT2 w) (instNACG w) (instNS w) (instFD w) (instCS w) 2)
      v oF oC
  have hECV : ∀ v : Option I,
      @finrank ℝ (StarSurface EF EC v) _
        (instNACG v).toAddCommGroup.toAddCommMonoid (instNS v).toModule = 2 :=
    fun | none => hEF | some i => hEC i
  let dV : Option I → ℕ := fun | none => ∑ i : I, d i | some i => d i
  have hdV : ∑ v : (starGraph I d).V, dV v =
      2 * Nat.card ↥(starOrientation I d) := by
    change ∑ v : Option I, dV v = 2 * Nat.card ↥(starOrientation I d)
    rw [Fintype.sum_option dV, card_starOrientation]
    dsimp [dV]
    omega
  have hχV : eulerChar S =
      ∑ v : (starGraph I d).V,
        (@eulerChar (StarSurface F C v) (instTop v) (instCW v) - (dV v : ℤ)) := by
    change eulerChar S =
      ∑ v : Option I, (@eulerChar (StarSurface F C v) (instTop v) (instCW v) - (dV v : ℤ))
    rw [Fintype.sum_option fun v ↦
      @eulerChar (StarSurface F C v) (instTop v) (instCW v) - (dV v : ℤ)]
    exact hχ
  have hgen := @surfaceGenus_eq_sum_add_bettiOne
    (starGraph I d) (starOrientation I d)
    (instFintypeStarGraphV d) hfinO
    (connected_supportGraph_starGraph d hd)
    (StarSurface F C) (StarSurface EF EC)
    instTop instT2 instComp instConn instNACG instNS instFD instCS instCW
    oCV hECV S ES _ _ _ _ _ _ _ _ _ oS hES dV hdV hχV
  change surfaceGenus S =
    (∑ v : Option I, @surfaceGenus (StarSurface F C v) (instTop v)) +
      (starGraph I d).bettiOne (starOrientation I d) at hgen
  rw [Fintype.sum_option fun v ↦ @surfaceGenus (StarSurface F C v) (instTop v),
    bettiOne_starGraph d hd] at hgen
  have hle : Fintype.card I ≤ ∑ i : I, d i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hd i
  dsimp [StarSurface] at hgen
  omega

/-- **Simultaneous block-partition genus formula**: for a block `P : Finset I` (`d i ≥ 1` on
`P`), a closed connected oriented surface `D` satisfying
`χ(D) = (χ(F) - ∑_{i ∈ P} d_i) + ∑_{i ∈ P} (χ(C_i) - d_i)` has genus
`g(D) = g(F) + ∑_{i ∈ P} g(C_i) + (∑_{i ∈ P} d_i) - P.card`. -/
theorem surfaceGenus_block_of_eulerChar_punctured {I : Type*} (P : Finset I)
    {F EF : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] [ChartedSpace EF F]
    [FiniteCWType F] (oF : HomologicalOrientation F EF 2) (hEF : finrank ℝ EF = 2)
    {C : I → Type} {EC : I → Type}
    [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
    [∀ i, NormedAddCommGroup (EC i)] [∀ i, NormedSpace ℝ (EC i)]
    [∀ i, FiniteDimensional ℝ (EC i)] [∀ i, ChartedSpace (EC i) (C i)]
    [∀ i, FiniteCWType (C i)]
    (oC : ∀ i, HomologicalOrientation (C i) (EC i) 2) (hEC : ∀ i, finrank ℝ (EC i) = 2)
    {D ED : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED] [ChartedSpace ED D]
    [FiniteCWType D] (oD : HomologicalOrientation D ED 2) (hED : finrank ℝ ED = 2)
    (d : I → ℕ) (hd : ∀ i ∈ P, 1 ≤ d i)
    (hχ : eulerChar D =
      (eulerChar F - ((∑ i ∈ P, d i : ℕ) : ℤ)) + ∑ i ∈ P, (eulerChar (C i) - (d i : ℤ))) :
    surfaceGenus D =
      surfaceGenus F + (∑ i ∈ P, surfaceGenus (C i)) + (∑ i ∈ P, d i) - P.card := by
  classical
  have hd_sum : ∑ i : ↥P, d i.1 = ∑ i ∈ P, d i := by
    rw [Finset.univ_eq_attach, P.sum_attach d]
  have hχ_sum : ∑ i : ↥P, (eulerChar (C i.1) - (d i.1 : ℤ)) =
      ∑ i ∈ P, (eulerChar (C i) - (d i : ℤ)) := by
    rw [Finset.univ_eq_attach, P.sum_attach (fun x ↦ eulerChar (C x) - (d x : ℤ))]
  have hsub : eulerChar D =
      (eulerChar F - ((∑ i : ↥P, d i.1 : ℕ) : ℤ)) +
        ∑ i : ↥P, (eulerChar (C i.1) - (d i.1 : ℤ)) := by
    rw [hd_sum, hχ_sum]
    exact hχ
  have hgen := surfaceGenus_star_of_eulerChar_punctured
    (I := ↥P) oF hEF (fun i : ↥P ↦ oC i.1) (fun i : ↥P ↦ hEC i.1) oD hED
    (fun i : ↥P ↦ d i.1) (fun i : ↥P ↦ hd i.1 i.2) hsub
  have hg_sum : ∑ i : ↥P, surfaceGenus (C i.1) = ∑ i ∈ P, surfaceGenus (C i) := by
    rw [Finset.univ_eq_attach, P.sum_attach (fun x ↦ surfaceGenus (C x))]
  rw [hg_sum, hd_sum, Fintype.card_coe] at hgen
  exact hgen

end StarGenus

end TauCeti.SerreGraph
