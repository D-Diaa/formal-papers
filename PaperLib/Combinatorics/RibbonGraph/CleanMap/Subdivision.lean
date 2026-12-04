module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import TauCeti.Combinatorics.RibbonGraph.Examples

/-!
# Clean Bipartite Ribbon Graphs and Tutte's Subdivision Correspondence

A bipartite ribbon graph is **clean** (`BipartiteRibbonGraph.IsClean`) when every white vertex has
degree `2`, equivalently when its white rotation `rotW` is a fixed-point-free involution
(`TauCeti.IsPerfectMatching`). Tutte's edge-subdivision construction (`RibbonGraph.toBipartite`)
and white-vertex suppression (`BipartiteRibbonGraph.toRibbonGraph`) establish an exact
correspondence between uncolored ribbon graphs and clean bipartite ribbon graphs, transferring
Euler-characteristic parity, the connected Euler bound `χ ≤ 2`, and the Euler–Poincaré genus
formula `2 - 2g = χ` from `BipartiteRibbonGraph` to `RibbonGraph`.

## Main declarations

* `TauCeti.BipartiteRibbonGraph.IsClean`: clean bipartite ribbon graphs (`∀ w, whiteDegree w = 2`).
* `TauCeti.BipartiteRibbonGraph.isClean_iff_isPerfectMatching_rotW`: a bipartite ribbon graph is
  clean iff its white rotation `rotW` is a perfect matching.
* `TauCeti.BipartiteRibbonGraph.toRibbonGraph`, `PaperLib.RibbonGraph.toBipartite`,
  `TauCeti.BipartiteRibbonGraph.isoToBipartiteToRibbonGraph`: Tutte's subdivision correspondence.
* `PaperLib.RibbonGraph.even_eulerChar`, `PaperLib.RibbonGraph.IsConnected.eulerChar_le_two`,
  `PaperLib.RibbonGraph.IsConnected.two_sub_two_mul_genus`,
  `PaperLib.RibbonGraph.isPlanar_iff_eulerChar_eq_two`: Euler–Poincaré parity, genus formula, and
  planarity characterization for uncolored ribbon graphs.
* `TauCeti.BipartiteRibbonGraph.isClean_segmentDessin`,
  `TauCeti.BipartiteRibbonGraph.not_isClean_torusDessin`,
  `TauCeti.BipartiteRibbonGraph.exists_nontrivial_isClean_and_not_isClean`: nontrivial witnesses
  separating clean from non-clean bipartite ribbon graphs.
-/

public section

universe u

namespace TauCeti


open PaperLib
/-! ### Clean bipartite ribbon graphs and Tutte's subdivision correspondence -/

namespace BipartiteRibbonGraph

/-- A bipartite ribbon graph is **clean** when every white vertex has degree `2`, so that white
vertices subdivide uncolored edges into pairs of darts. -/
def IsClean (Γ : BipartiteRibbonGraph.{u}) : Prop :=
  ∀ w : Γ.W, Γ.whiteDegree w = 2

/-- Characterization of `BipartiteRibbonGraph.IsClean`. -/
@[grind =]
theorem isClean_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsClean ↔ ∀ w : Γ.W, Γ.whiteDegree w = 2 :=
  Iff.rfl

/-- Computable decidability of `BipartiteRibbonGraph.IsClean`. -/
instance instDecidableIsClean (Γ : BipartiteRibbonGraph.{u}) : Decidable Γ.IsClean :=
  inferInstanceAs (Decidable (∀ w : Γ.W, Γ.whiteDegree w = 2))

/-- Cleanness of bipartite ribbon graphs is invariant under isomorphism. -/
theorem Iso.isClean_iff {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) :
    Γ.IsClean ↔ Δ.IsClean := by
  rw [Γ.isClean_iff, Δ.isClean_iff]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · rw [← f.white.apply_symm_apply w, f.whiteDegree_eq]
    exact h (f.white.symm w)
  · rw [← f.whiteDegree_eq]
    exact h (f.white w)

/-- **Clean bipartite characterization.** A bipartite ribbon graph is clean if and only if its
white rotation `rotW` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`). -/
theorem isClean_iff_isPerfectMatching_rotW (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsClean ↔ IsPerfectMatching Γ.rotW := by
  rw [Γ.isClean_iff, isPerfectMatching_iff]
  constructor
  · intro h
    have hcard (x : Γ.E) :
        (Finset.univ.filter fun e ↦ Γ.whiteEnd e = Γ.whiteEnd x).card = 2 := by
      rw [← Fintype.card_subtype, ← Γ.whiteDegree_def]
      exact h (Γ.whiteEnd x)
    have hne (x : Γ.E) : Γ.rotW x ≠ x := by
      intro hfix
      have hsub : (Finset.univ.filter fun e ↦ Γ.whiteEnd e = Γ.whiteEnd x) ⊆ {x} := by
        intro e he
        rw [Finset.mem_filter] at he
        have hsc : Γ.rotW.SameCycle x e := (Γ.whiteEnd_eq_whiteEnd_iff.mp he.2).symm
        exact Finset.mem_singleton.mpr (hsc.eq_of_left hfix).symm
      have hle := Finset.card_le_card hsub
      rw [hcard x, Finset.card_singleton] at hle
      omega
    refine ⟨fun x ↦ ?_, hne⟩
    have hpair_sub :
        ({x, Γ.rotW x} : Finset Γ.E) ⊆
          Finset.univ.filter fun e ↦ Γ.whiteEnd e = Γ.whiteEnd x := by
      intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter]
      rcases he with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, Γ.whiteEnd_rotW x⟩
    have hpair_eq :
        ({x, Γ.rotW x} : Finset Γ.E) =
          Finset.univ.filter fun e ↦ Γ.whiteEnd e = Γ.whiteEnd x :=
      Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [hcard x, Finset.card_pair (hne x).symm])
    have hmem : Γ.rotW (Γ.rotW x) ∈ ({x, Γ.rotW x} : Finset Γ.E) := by
      rw [hpair_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Γ.whiteEnd_rotW, Γ.whiteEnd_rotW]⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_right fun hrr ↦ hne x (Γ.rotW.injective hrr)
  · rintro ⟨hinv, hne⟩ w
    obtain ⟨x, rfl⟩ := Γ.whiteEnd_surjective w
    have hinv' : Function.Involutive Γ.rotW := hinv
    rw [Γ.whiteDegree_def,
      Fintype.card_of_subtype ({x, Γ.rotW x} : Finset Γ.E) fun e ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton, Γ.whiteEnd_eq_whiteEnd_iff,
          hinv'.sameCycle_iff],
      Finset.card_pair (hne x).symm]

/-- Suppressing the degree-two white vertices of a clean bipartite ribbon graph yields an
uncolored ribbon graph with darts `Γ.E`, vertex rotation `Γ.rotB`, and edge reversal `Γ.rotW`. -/
@[expose] def toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) : RibbonGraph.{u} where
  D := Γ.E
  fintypeD := Γ.fintypeE
  decidableEqD := Γ.decidableEqE
  rot := Γ.rotB
  edgeRev := Γ.rotW
  isPerfectMatching_edgeRev := Γ.isClean_iff_isPerfectMatching_rotW.mp hΓ

/-- The vertex rotation of `Γ.toRibbonGraph hΓ` is `Γ.rotB`. -/
@[simp]
theorem rot_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).rot = Γ.rotB := (rfl)

/-- The edge reversal of `Γ.toRibbonGraph hΓ` is `Γ.rotW`. -/
@[simp]
theorem edgeRev_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).edgeRev = Γ.rotW := (rfl)

/-- The dart count of `Γ.toRibbonGraph hΓ` equals the edge count of `Γ`. -/
@[simp]
theorem card_D_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    Fintype.card (Γ.toRibbonGraph hΓ).D = Fintype.card Γ.E := (rfl)

/-- The face permutation of `Γ.toRibbonGraph hΓ` agrees with `Γ.facePerm`. -/
@[simp]
theorem facePerm_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).facePerm = Γ.facePerm := (rfl)

end BipartiteRibbonGraph

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

variable (M : RibbonGraph.{u})

/-- Tutte's edge-subdivision construction turning an uncolored ribbon graph `M` into a clean
bipartite ribbon graph whose edges are the darts of `M`, black vertices are `M.Vertex`, and white
vertices are `M.Edge`. -/
@[expose] def toBipartite : BipartiteRibbonGraph.{u} where
  E := M.D
  B := M.Vertex
  W := M.Edge
  fintypeE := M.fintypeD
  fintypeB := M.instFintypeVertex
  fintypeW := M.instFintypeEdge
  decidableEqE := M.decidableEqD
  decidableEqB := M.instDecidableEqVertex
  decidableEqW := M.instDecidableEqEdge
  blackEnd := M.vertexOf
  whiteEnd := M.edgeOf
  rotB := M.rot
  rotW := M.edgeRev
  blackEnd_surjective := M.vertexOf_surjective
  whiteEnd_surjective := M.edgeOf_surjective
  isCycleOn_rotB := Equiv.Perm.isCycleOn_preimage_quotientMk M.rot
  isCycleOn_rotW := Equiv.Perm.isCycleOn_preimage_quotientMk M.edgeRev

/-- The black rotation of `M.toBipartite` is `M.rot`. -/
@[simp]
theorem rotB_toBipartite : M.toBipartite.rotB = M.rot := (rfl)

/-- The white rotation of `M.toBipartite` is `M.edgeRev`. -/
@[simp]
theorem rotW_toBipartite : M.toBipartite.rotW = M.edgeRev := (rfl)

/-- The black endpoint of a dart in `M.toBipartite` is `M.vertexOf d`. -/
@[simp]
theorem blackEnd_toBipartite (d : M.D) : M.toBipartite.blackEnd d = M.vertexOf d := (rfl)

/-- The white endpoint of a dart in `M.toBipartite` is `M.edgeOf d`. -/
@[simp]
theorem whiteEnd_toBipartite (d : M.D) : M.toBipartite.whiteEnd d = M.edgeOf d := (rfl)

/-- The bipartite subdivision of any ribbon graph is clean. -/
@[simp]
theorem isClean_toBipartite : M.toBipartite.IsClean :=
  M.toBipartite.isClean_iff_isPerfectMatching_rotW.mpr M.isPerfectMatching_edgeRev

/-- Suppressing white vertices on `M.toBipartite` recovers `M` on the nose. -/
@[simp]
theorem toRibbonGraph_toBipartite :
    M.toBipartite.toRibbonGraph M.isClean_toBipartite = M := by
  cases M
  rfl

/-- The edge count of `M.toBipartite` equals the dart count of `M`. -/
@[simp]
theorem card_E_toBipartite : Fintype.card M.toBipartite.E = Fintype.card M.D := (rfl)

/-- The black vertex count of `M.toBipartite` equals `M.vertexCount`. -/
@[simp]
theorem card_B_toBipartite : Fintype.card M.toBipartite.B = M.vertexCount := (rfl)

/-- The white vertex count of `M.toBipartite` equals `M.edgeCount`. -/
@[simp]
theorem card_W_toBipartite : Fintype.card M.toBipartite.W = M.edgeCount := (rfl)

/-- The face permutation of `M.toBipartite` equals `M.facePerm`. -/
@[simp]
theorem facePerm_toBipartite : M.toBipartite.facePerm = M.facePerm := (rfl)

/-- The face count of `M.toBipartite` equals `M.faceCount`. -/
@[simp]
theorem faceCount_toBipartite : M.toBipartite.faceCount = M.faceCount := by
  rw [BipartiteRibbonGraph.faceCount_def, M.faceCount_def]
  exact Fintype.card_congr (Equiv.refl _)

/-- Edge subdivision preserves the Euler characteristic (`|B| + |W| + F - |D| = V - E + F`). -/
@[simp]
theorem eulerChar_toBipartite : M.toBipartite.eulerChar = M.eulerChar := by
  have hD : (Fintype.card M.D : ℤ) = 2 * M.edgeCount := by
    exact_mod_cast M.two_mul_edgeCount.symm
  rw [BipartiteRibbonGraph.eulerChar_def, M.eulerChar_def, M.card_B_toBipartite,
    M.card_W_toBipartite, M.faceCount_toBipartite, M.card_E_toBipartite, hD]
  ring

/-- Edge subdivision preserves the combinatorial genus. -/
@[simp]
theorem genus_toBipartite : M.toBipartite.genus = M.genus := by
  rw [BipartiteRibbonGraph.genus_def, M.genus_def, M.eulerChar_toBipartite]

/-- The rotation group of `M.toBipartite` coincides with `M.monodromyGroup`. -/
@[simp]
theorem rotationGroup_toBipartite : M.toBipartite.rotationGroup = M.monodromyGroup := by
  rw [← BipartiteRibbonGraph.closure_pair_eq_rotationGroup, M.monodromyGroup_def,
    M.rotB_toBipartite, M.rotW_toBipartite]
  rfl

/-- Edge subdivision preserves connectedness. -/
@[simp]
theorem isConnected_toBipartite_iff : M.toBipartite.IsConnected ↔ M.IsConnected := by
  rw [BipartiteRibbonGraph.isConnected_def, M.isConnected_iff, M.rotationGroup_toBipartite]
  rfl

/-- The Euler characteristic of any finite ribbon graph is even. -/
theorem even_eulerChar : Even M.eulerChar := by
  rw [← M.eulerChar_toBipartite]
  exact M.toBipartite.even_eulerChar

/-- Every connected ribbon graph has Euler characteristic at most `2`. -/
theorem IsConnected.eulerChar_le_two {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    M.eulerChar ≤ 2 := by
  rw [← M.eulerChar_toBipartite]
  exact (M.isConnected_toBipartite_iff.mpr hM).eulerChar_le_two

/-- For a connected ribbon graph, `genus` equals `(2 - eulerChar) / 2` in `ℤ`. -/
theorem IsConnected.natCast_genus {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    (M.genus : ℤ) = (2 - M.eulerChar) / 2 := by
  rw [← M.genus_toBipartite, ← M.eulerChar_toBipartite]
  exact (M.isConnected_toBipartite_iff.mpr hM).natCast_genus

/-- **Euler–Poincaré genus formula** for connected ribbon graphs: `2 - 2g = χ`. -/
theorem IsConnected.two_sub_two_mul_genus {M : RibbonGraph.{u}} (hM : M.IsConnected) :
    2 - 2 * (M.genus : ℤ) = M.eulerChar := by
  rw [← M.genus_toBipartite, ← M.eulerChar_toBipartite]
  exact (M.isConnected_toBipartite_iff.mpr hM).two_sub_two_mul_genus

/-- A ribbon graph is planar iff it is connected and has Euler characteristic `2`. -/
theorem isPlanar_iff_eulerChar_eq_two :
    M.IsPlanar ↔ M.IsConnected ∧ M.eulerChar = 2 := by
  rw [M.isPlanar_iff]
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · have hχ := h.1.two_sub_two_mul_genus
    rw [h.2] at hχ
    omega
  · rw [M.genus_def, h.2]
    rfl

end PaperLib.RibbonGraph
namespace TauCeti

open PaperLib
namespace BipartiteRibbonGraph

/-- **Tutte's subdivision round-trip isomorphism.** Every clean bipartite ribbon graph `Γ` is
canonically isomorphic to `(Γ.toRibbonGraph hΓ).toBipartite` via the identity map on edges. -/
noncomputable def isoToBipartiteToRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    Γ.Iso (Γ.toRibbonGraph hΓ).toBipartite :=
  Iso.ofEdge (Γ := Γ) (Δ := (Γ.toRibbonGraph hΓ).toBipartite) (Equiv.refl Γ.E)
    (fun e ↦ congrArg Γ.rotB (Equiv.refl_apply e))
    (fun e ↦ congrArg Γ.rotW (Equiv.refl_apply e))

/-- The round-trip isomorphism `isoToBipartiteToRibbonGraph` is the identity equivalence on
edges. -/
@[simp]
theorem isoToBipartiteToRibbonGraph_edge (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.isoToBipartiteToRibbonGraph hΓ).edge = Equiv.refl Γ.E :=
  Iso.ofEdge_edge _ _ _

/-- The vertex count of `Γ.toRibbonGraph hΓ` equals the black vertex count of `Γ`. -/
@[simp]
theorem vertexCount_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).vertexCount = Fintype.card Γ.B := by
  rw [← (Γ.toRibbonGraph hΓ).card_B_toBipartite]
  exact Fintype.card_congr (Γ.isoToBipartiteToRibbonGraph hΓ).black.symm

/-- The edge count of `Γ.toRibbonGraph hΓ` equals the white vertex count of `Γ`. -/
@[simp]
theorem edgeCount_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).edgeCount = Fintype.card Γ.W := by
  rw [← (Γ.toRibbonGraph hΓ).card_W_toBipartite]
  exact Fintype.card_congr (Γ.isoToBipartiteToRibbonGraph hΓ).white.symm

/-- Suppressing degree-two white vertices preserves the face count. -/
@[simp]
theorem faceCount_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).faceCount = Γ.faceCount := by
  rw [← (Γ.toRibbonGraph hΓ).faceCount_toBipartite]
  exact (Γ.isoToBipartiteToRibbonGraph hΓ).faceCount_eq.symm

/-- Suppressing degree-two white vertices preserves the Euler characteristic. -/
@[simp]
theorem eulerChar_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).eulerChar = Γ.eulerChar := by
  rw [← (Γ.toRibbonGraph hΓ).eulerChar_toBipartite]
  exact (Γ.isoToBipartiteToRibbonGraph hΓ).eulerChar_eq.symm

/-- Suppressing degree-two white vertices preserves the combinatorial genus. -/
@[simp]
theorem genus_toRibbonGraph (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).genus = Γ.genus := by
  rw [← (Γ.toRibbonGraph hΓ).genus_toBipartite]
  exact (Γ.isoToBipartiteToRibbonGraph hΓ).genus_eq.symm

/-- Suppressing degree-two white vertices preserves connectedness. -/
@[simp]
theorem isConnected_toRibbonGraph_iff (Γ : BipartiteRibbonGraph.{u}) (hΓ : Γ.IsClean) :
    (Γ.toRibbonGraph hΓ).IsConnected ↔ Γ.IsConnected := by
  rw [← (Γ.toRibbonGraph hΓ).isConnected_toBipartite_iff]
  exact (Γ.isoToBipartiteToRibbonGraph hΓ).isConnected_iff.symm

/-- The two-edge Chebyshev segment dessin is clean (its single white vertex has degree `2`). -/
@[simp]
theorem isClean_segmentDessin : segmentDessin.IsClean := by
  rw [isClean_iff_isPerfectMatching_rotW]
  have h : IsPerfectMatching PermutationTriple.chebyshevTriple.σ1 := by
    rw [PermutationTriple.chebyshevTriple_σ1, isPerfectMatching_iff]
    decide
  exact h

/-- The four-edge Euclidean torus dessin is not clean (its single white vertex has degree `4`). -/
theorem not_isClean_torusDessin : ¬ torusDessin.IsClean := by
  rw [isClean_iff_isPerfectMatching_rotW]
  have h : ¬ IsPerfectMatching PermutationTriple.torusTriple.σ1 := by
    rw [PermutationTriple.torusTriple_σ1, isPerfectMatching_iff]
    decide
  exact h

/-- Non-vacuity and non-tautology of `BipartiteRibbonGraph.IsClean` on `[Nontrivial Γ.E]`. -/
theorem exists_nontrivial_isClean_and_not_isClean :
    (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsClean) ∧
      (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ ¬ Γ.IsClean) :=
  ⟨⟨segmentDessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_segmentDessin]; decide),
      isClean_segmentDessin⟩,
    ⟨torusDessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_torusDessin]; decide),
      not_isClean_torusDessin⟩⟩

end BipartiteRibbonGraph

end TauCeti
