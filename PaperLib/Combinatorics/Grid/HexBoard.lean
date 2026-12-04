module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TriangularSubgrids
public import PaperLib.Combinatorics.Grid.TriangularLattice

/-!
# Induced Hexagonal Board Graphs and Lattice Symmetries

This module defines finite induced hexagonal board graphs `Combinatorics.Grid.hexBoardGraph B` on
`B : Finset (ℤ × ℤ)` inside `SimpleGraph.triangularLatticeGraph`, records the order-`6` power
identities for `PaperLib.SimpleGraph.triangularLatticeRot60Iso`, and builds graph isomorphisms
induced by translations, central inversion, coordinate swap, and $60^\circ$ rotation.

## Main declarations

- `SimpleGraph.triangularLatticeRot60Iso_pow_three`,
  `SimpleGraph.triangularLatticeRot60Iso_pow_six`: order-`3` and order-`6` identities for
  `PaperLib.SimpleGraph.triangularLatticeRot60Iso`.
- `Combinatorics.Grid.hexBoardGraph`, `Combinatorics.Grid.hexBoardGraph_def`,
  `Combinatorics.Grid.hexBoardGraph_adj`, `Combinatorics.Grid.instDecidableRelHexBoardGraphAdj`:
  finite induced subgraphs of `SimpleGraph.triangularLatticeGraph`.
- `Combinatorics.Grid.hexBoardIsoOfImage`, `Combinatorics.Grid.hexBoardIsoOfImage_def`,
  `Combinatorics.Grid.hexBoardIsoOfImage_apply`, `Combinatorics.Grid.hexBoardIsoOfImage_symm_apply`,
  `Combinatorics.Grid.hexBoardIsoTranslate`, `Combinatorics.Grid.hexBoardIsoTranslate_apply`,
  `Combinatorics.Grid.hexBoardIsoTranslate_symm_apply`,
  `Combinatorics.Grid.hexBoardIsoNeg`, `Combinatorics.Grid.hexBoardIsoNeg_apply`,
  `Combinatorics.Grid.hexBoardIsoNeg_symm_apply`,
  `Combinatorics.Grid.hexBoardIsoSwap`, `Combinatorics.Grid.hexBoardIsoSwap_apply`,
  `Combinatorics.Grid.hexBoardIsoSwap_symm_apply`,
  `Combinatorics.Grid.hexBoardIsoRot60`, `Combinatorics.Grid.hexBoardIsoRot60_apply`,
  `Combinatorics.Grid.hexBoardIsoRot60_symm_apply`: lattice-symmetry graph isomorphisms between
  hexagonal boards.
-/

public section

namespace SimpleGraph

section TriangularLatticeRot60Powers

/-- Iterating `PaperLib.SimpleGraph.triangularLatticeRot60Iso` three times yields central inversion
`SimpleGraph.triangularNegIso`. -/
theorem triangularLatticeRot60Iso_pow_three :
    PaperLib.SimpleGraph.triangularLatticeRot60Iso.toEquiv ^ 3 = triangularNegIso.toEquiv := by
  ext p
  · simp [pow_succ, Equiv.Perm.mul_apply, PaperLib.SimpleGraph.triangularLatticeRot60_def]; ring
  · simp [pow_succ, Equiv.Perm.mul_apply, PaperLib.SimpleGraph.triangularLatticeRot60_def]

/-- Iterating `PaperLib.SimpleGraph.triangularLatticeRot60Iso` six times yields the identity
permutation. -/
theorem triangularLatticeRot60Iso_pow_six :
    PaperLib.SimpleGraph.triangularLatticeRot60Iso.toEquiv ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, triangularLatticeRot60Iso_pow_three]
  ext p <;> simp [pow_two, Equiv.Perm.mul_apply]

end TriangularLatticeRot60Powers

end SimpleGraph

namespace Combinatorics.Grid

section HexBoard

/-- Finite hexagonal board graph induced by `SimpleGraph.triangularLatticeGraph` on a finite
subset `B : Finset (ℤ × ℤ)`. -/
def hexBoardGraph (B : Finset (ℤ × ℤ)) : SimpleGraph B :=
  SimpleGraph.triangularLatticeGraph.induce (B : Set (ℤ × ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.hexBoardGraph`. -/
lemma hexBoardGraph_def (B : Finset (ℤ × ℤ)) :
    hexBoardGraph B = SimpleGraph.triangularLatticeGraph.induce (B : Set (ℤ × ℤ)) := by
  unfold hexBoardGraph; rfl

/-- Adjacency characterization in `Combinatorics.Grid.hexBoardGraph`. -/
@[simp, grind =] lemma hexBoardGraph_adj {B : Finset (ℤ × ℤ)} {u v : B} :
    (hexBoardGraph B).Adj u v ↔ SimpleGraph.triangularLatticeGraph.Adj u.1 v.1 := by
  unfold hexBoardGraph; rfl

/-- Decidable adjacency relation on `Combinatorics.Grid.hexBoardGraph`. -/
instance instDecidableRelHexBoardGraphAdj (B : Finset (ℤ × ℤ)) :
    DecidableRel (hexBoardGraph B).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (SimpleGraph.triangularLatticeGraph.Adj u.1 v.1))

/-- Graph isomorphism between hexagonal boards `B` and `B'` induced by an automorphism `φ` of
`SimpleGraph.triangularLatticeGraph` mapping `B` onto `B'`. -/
def hexBoardIsoOfImage
    (φ : SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph)
    {B B' : Finset (ℤ × ℤ)} (hB : B.map φ.toEquiv.toEmbedding = B') :
    hexBoardGraph B ≃g hexBoardGraph B' where
  toFun u := ⟨φ u.1, hB ▸ Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨φ.symm v.1, by
    have hv : v.1 ∈ B.map φ.toEquiv.toEmbedding := hB.symm ▸ v.2
    obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hv
    have hu' : φ.symm v.1 = u := φ.symm_apply_eq.mpr huv.symm
    exact hu' ▸ hu⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv v := Subtype.ext (φ.apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hexBoardGraph_adj, φ.map_rel_iff]

/-- Definitional unfolding of `Combinatorics.Grid.hexBoardIsoOfImage`. -/
lemma hexBoardIsoOfImage_def
    (φ : SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph)
    {B B' : Finset (ℤ × ℤ)} (hB : B.map φ.toEquiv.toEmbedding = B') :
    (hexBoardIsoOfImage φ hB : B → B') =
      fun u ↦ ⟨φ u.1, hB ▸ Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ := by
  unfold hexBoardIsoOfImage; rfl

/-- Forward action of `Combinatorics.Grid.hexBoardIsoOfImage`. -/
@[simp, grind =] lemma hexBoardIsoOfImage_apply
    (φ : SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph)
    {B B' : Finset (ℤ × ℤ)} (hB : B.map φ.toEquiv.toEmbedding = B') (u : B) :
    (hexBoardIsoOfImage φ hB u).1 = φ u.1 := by
  unfold hexBoardIsoOfImage; rfl

/-- Inverse action of `Combinatorics.Grid.hexBoardIsoOfImage`. -/
@[simp, grind =] lemma hexBoardIsoOfImage_symm_apply
    (φ : SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph)
    {B B' : Finset (ℤ × ℤ)} (hB : B.map φ.toEquiv.toEmbedding = B') (v : B') :
    ((hexBoardIsoOfImage φ hB).symm v).1 = φ.symm v.1 := by
  unfold hexBoardIsoOfImage; rfl

/-- Translation isomorphism between hexagonal boards `B` and `B'` induced by
`SimpleGraph.triangularTranslateIso`. -/
def hexBoardIsoTranslate (t : ℤ × ℤ) {B B' : Finset (ℤ × ℤ)}
    (hB : B.map (SimpleGraph.triangularTranslateIso t).toEquiv.toEmbedding = B') :
    hexBoardGraph B ≃g hexBoardGraph B' :=
  hexBoardIsoOfImage (SimpleGraph.triangularTranslateIso t) hB

/-- Forward action of `Combinatorics.Grid.hexBoardIsoTranslate`. -/
@[simp, grind =] lemma hexBoardIsoTranslate_apply (t : ℤ × ℤ) {B B' : Finset (ℤ × ℤ)}
    (hB : B.map (SimpleGraph.triangularTranslateIso t).toEquiv.toEmbedding = B') (u : B) :
    (hexBoardIsoTranslate t hB u).1 = u.1 + t := by
  unfold hexBoardIsoTranslate; simp

/-- Inverse action of `Combinatorics.Grid.hexBoardIsoTranslate`. -/
@[simp, grind =] lemma hexBoardIsoTranslate_symm_apply (t : ℤ × ℤ) {B B' : Finset (ℤ × ℤ)}
    (hB : B.map (SimpleGraph.triangularTranslateIso t).toEquiv.toEmbedding = B') (v : B') :
    ((hexBoardIsoTranslate t hB).symm v).1 = v.1 - t := by
  unfold hexBoardIsoTranslate; simp

/-- Central-inversion isomorphism between hexagonal boards `B` and `B'` induced by
`SimpleGraph.triangularNegIso`. -/
def hexBoardIsoNeg {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularNegIso.toEquiv.toEmbedding = B') :
    hexBoardGraph B ≃g hexBoardGraph B' :=
  hexBoardIsoOfImage SimpleGraph.triangularNegIso hB

/-- Forward action of `Combinatorics.Grid.hexBoardIsoNeg`. -/
@[simp, grind =] lemma hexBoardIsoNeg_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularNegIso.toEquiv.toEmbedding = B') (u : B) :
    (hexBoardIsoNeg hB u).1 = -u.1 := by
  unfold hexBoardIsoNeg; simp

/-- Inverse action of `Combinatorics.Grid.hexBoardIsoNeg`. -/
@[simp, grind =] lemma hexBoardIsoNeg_symm_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularNegIso.toEquiv.toEmbedding = B') (v : B') :
    ((hexBoardIsoNeg hB).symm v).1 = -v.1 := by
  unfold hexBoardIsoNeg; simp

/-- Coordinate-swap isomorphism between hexagonal boards `B` and `B'` induced by
`SimpleGraph.triangularSwapIso`. -/
def hexBoardIsoSwap {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularSwapIso.toEquiv.toEmbedding = B') :
    hexBoardGraph B ≃g hexBoardGraph B' :=
  hexBoardIsoOfImage SimpleGraph.triangularSwapIso hB

/-- Forward action of `Combinatorics.Grid.hexBoardIsoSwap`. -/
@[simp, grind =] lemma hexBoardIsoSwap_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularSwapIso.toEquiv.toEmbedding = B') (u : B) :
    (hexBoardIsoSwap hB u).1 = u.1.swap := by
  unfold hexBoardIsoSwap; simp

/-- Inverse action of `Combinatorics.Grid.hexBoardIsoSwap`. -/
@[simp, grind =] lemma hexBoardIsoSwap_symm_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map SimpleGraph.triangularSwapIso.toEquiv.toEmbedding = B') (v : B') :
    ((hexBoardIsoSwap hB).symm v).1 = v.1.swap := by
  unfold hexBoardIsoSwap; simp

/-- Counterclockwise $60^\circ$ rotational isomorphism between hexagonal boards `B` and `B'`
induced by `PaperLib.SimpleGraph.triangularLatticeRot60Iso`. -/
def hexBoardIsoRot60 {B B' : Finset (ℤ × ℤ)}
    (hB : B.map PaperLib.SimpleGraph.triangularLatticeRot60Iso.toEquiv.toEmbedding = B') :
    hexBoardGraph B ≃g hexBoardGraph B' :=
  hexBoardIsoOfImage PaperLib.SimpleGraph.triangularLatticeRot60Iso hB

/-- Forward action of `Combinatorics.Grid.hexBoardIsoRot60`. -/
@[simp, grind =] lemma hexBoardIsoRot60_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map PaperLib.SimpleGraph.triangularLatticeRot60Iso.toEquiv.toEmbedding = B') (u : B) :
    (hexBoardIsoRot60 hB u).1 = (u.1.1 - u.1.2, u.1.1) := by
  unfold hexBoardIsoRot60; simp [PaperLib.SimpleGraph.triangularLatticeRot60_def]

/-- Inverse action of `Combinatorics.Grid.hexBoardIsoRot60`. -/
@[simp, grind =] lemma hexBoardIsoRot60_symm_apply {B B' : Finset (ℤ × ℤ)}
    (hB : B.map PaperLib.SimpleGraph.triangularLatticeRot60Iso.toEquiv.toEmbedding = B') (v : B') :
    ((hexBoardIsoRot60 hB).symm v).1 = (v.1.2, v.1.2 - v.1.1) := by
  unfold hexBoardIsoRot60; simp

end HexBoard

end Combinatorics.Grid
