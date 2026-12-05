module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.Defs
public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic

/-!
# Semiregular Lattice Archimedean Grids

This module constructs the three non-truncated semiregular Euclidean Archimedean grids outside the
Eisenstein triangular lattice — the **elongated triangular grid** ($3^3.4^2$), the **snub square
grid** ($3^2.4.3.4$), and the **rhombitrihexagonal grid** ($3.4.6.4$) — together with their faithful
Euclidean unit-distance embeddings in `ℂ`, local neighborhood decompositions, regularity,
connectedness, vertex-transitivity, `ℤ × ℤ`-periodic carrier equivalences, and twin-freeness.

## Main definitions

* Elongated triangular grid ($3^3.4^2$): `PaperLib.SimpleGraph.elongatedTriangularGrid`,
  `PaperLib.SimpleGraph.elongatedBridge`, `PaperLib.SimpleGraph.elongatedOuterLeft`,
  `PaperLib.SimpleGraph.elongatedOuterRight`, `PaperLib.SimpleGraph.elongatedInnerNeighbors`,
  `PaperLib.SimpleGraph.elongatedTriangularEmbed`,
  `PaperLib.SimpleGraph.instLocallyFiniteElongatedTriangularGrid`,
  `PaperLib.SimpleGraph.elongatedPeriodicEquiv`.
* Snub square grid ($3^2.4.3.4$): `PaperLib.SimpleGraph.snubSquareGrid`,
  `PaperLib.SimpleGraph.snubSquareDiag`, `PaperLib.SimpleGraph.snubSquareEmbed`,
  `PaperLib.SimpleGraph.instLocallyFiniteSnubSquareGrid`,
  `PaperLib.SimpleGraph.snubSquarePeriodicEquiv`.
* Rhombitrihexagonal grid ($3.4.6.4$): `PaperLib.SimpleGraph.rhombiNeighborOffsets`,
  `PaperLib.SimpleGraph.rhombitrihexagonalGrid`, `PaperLib.SimpleGraph.rhombiNeighbors`,
  `PaperLib.SimpleGraph.rhombiHexOffset`, `PaperLib.SimpleGraph.rhombitrihexagonalEmbed`,
  `PaperLib.SimpleGraph.instLocallyFiniteRhombitrihexagonalGrid`.

## Main results

* Elongated triangular grid ($3^3.4^2$): `PaperLib.SimpleGraph.elongatedBridge_involutive`,
  `PaperLib.SimpleGraph.adj_elongatedBridge`,
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_elongatedTriangularGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_elongatedTriangularGrid`,
  `PaperLib.SimpleGraph.connected_elongatedTriangularGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_elongatedTriangularGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_elongatedTriangularGrid`.
* Snub square grid ($3^2.4.3.4$):
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_snubSquareGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_snubSquareGrid`,
  `PaperLib.SimpleGraph.connected_snubSquareGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_snubSquareGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_snubSquareGrid`.
* Rhombitrihexagonal grid ($3.4.6.4$):
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_rhombitrihexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_rhombitrihexagonalGrid`,
  `PaperLib.SimpleGraph.connected_rhombitrihexagonalGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_rhombitrihexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_rhombitrihexagonalGrid`.

## References

* J. H. Conway and N. J. A. Sloane, "Low-dimensional lattices. VII. Coordination sequences",
  *Proc. R. Soc. Lond. A* 453 (1997), 2369–2389 (DOI: 10.1098/rspa.1997.0126).
* Paul N. Suding and Robert M. Ziff, "Site percolation thresholds for Archimedean lattices",
  *Phys. Rev. E* 60 (1999), 275–283 (DOI: 10.1103/physreve.60.275).
* Robert Shrock and Shan-Ho Tsai, "Lower bounds and series for the ground-state entropy of the
  Potts antiferromagnet on Archimedean lattices and their duals", *Phys. Rev. E* 56 (1997),
  4111–4124 (DOI: 10.1103/physreve.56.4111).
* Jiří Matoušek, *Lectures on Discrete Geometry*, Springer, 2002 (DOI: 10.1007/978-1-4613-0039-7).
* Peter McMullen, *Geometric Regular Polytopes*, Cambridge University Press, 2020
  (DOI: 10.1017/9781108778992).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 0. Shared Twin-Freeness and Grid Reachability Helpers -/

section SharedHelpers

private lemma isClosedTwinFree_of_faithfulUnitDistEmbedding_of_isRegularOfDegree {V : Type*}
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {embed : V ↪ ℂ}
    (hemb : IsFaithfulUnitDistEmbedding G embed) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 4 ≤ d) : G.IsClosedTwinFree := by
  classical
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  by_contra! hall
  have hw_norm : _root_.Complex.normSq (embed v - embed u) = 1 := hemb.adj_iff_normSq.mp huv.symm
  set wx : ℝ := (embed v - embed u).re
  set wy : ℝ := (embed v - embed u).im
  have hw_sq : wx ^ 2 + wy ^ 2 = 1 := by
    simpa [_root_.Complex.normSq_apply, sq, wx, wy] using hw_norm
  let ψ : V → ℝ × ℝ := fun x ↦
    let dx := (embed x - embed u).re
    let dy := (embed x - embed u).im
    (dx * wx + dy * wy, -dx * wy + dy * wx)
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
    have h1 : (ψ x).1 = (ψ y).1 := congrArg Prod.fst hxy
    have h2 : (ψ x).2 = (ψ y).2 := congrArg Prod.snd hxy
    have hre : (embed x - embed u).re = (embed y - embed u).re := by
      calc (embed x - embed u).re
          = (embed x - embed u).re * (wx ^ 2 + wy ^ 2) := by rw [hw_sq, mul_one]
        _ = (ψ x).1 * wx - (ψ x).2 * wy := by dsimp [ψ]; ring
        _ = (ψ y).1 * wx - (ψ y).2 * wy := by rw [h1, h2]
        _ = (embed y - embed u).re * (wx ^ 2 + wy ^ 2) := by dsimp [ψ]; ring
        _ = (embed y - embed u).re := by rw [hw_sq, mul_one]
    have him : (embed x - embed u).im = (embed y - embed u).im := by
      calc (embed x - embed u).im
          = (embed x - embed u).im * (wx ^ 2 + wy ^ 2) := by rw [hw_sq, mul_one]
        _ = (ψ x).1 * wy + (ψ x).2 * wx := by dsimp [ψ]; ring
        _ = (ψ y).1 * wy + (ψ y).2 * wx := by rw [h1, h2]
        _ = (embed y - embed u).im * (wx ^ 2 + wy ^ 2) := by dsimp [ψ]; ring
        _ = (embed y - embed u).im := by rw [hw_sq, mul_one]
    exact embed.injective (sub_left_injective (_root_.Complex.ext hre him))
  let S : Finset V := (G.neighborFinset u).erase v
  let T : Finset (ℝ × ℝ) := {(1 / 2, Real.sqrt 3 / 2), (1 / 2, -(Real.sqrt 3 / 2))}
  have hmap : S.image ψ ⊆ T := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨x, hxS, rfl⟩
    have hxv : x ≠ v := (Finset.mem_erase.mp hxS).1
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hxS).2
    have hvx : G.Adj v x := hall x hux hxv
    set dx : ℝ := (embed x - embed u).re; set dy : ℝ := (embed x - embed u).im
    have hnorm_u : dx ^ 2 + dy ^ 2 = 1 := by
      simpa [_root_.Complex.normSq_apply, sq, dx, dy] using hemb.adj_iff_normSq.mp hux.symm
    have hnorm_v : (dx - wx) ^ 2 + (dy - wy) ^ 2 = 1 := by
      have hn : _root_.Complex.normSq ((embed x - embed u) - (embed v - embed u)) = 1 := by
        rw [show (embed x - embed u) - (embed v - embed u) = embed x - embed v by ring]
        exact hemb.adj_iff_normSq.mp hvx.symm
      simpa [_root_.Complex.normSq_apply, sq, dx, dy, wx, wy] using hn
    have hfst : (ψ x).1 = 1 / 2 := by change dx * wx + dy * wy = 1 / 2; nlinarith
    have hsnd_sq : (ψ x).2 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have hprod : (ψ x).1 ^ 2 + (ψ x).2 ^ 2 = (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2) := by
        change (dx * wx + dy * wy) ^ 2 + (-dx * wy + dy * wx) ^ 2 =
          (dx ^ 2 + dy ^ 2) * (wx ^ 2 + wy ^ 2); ring
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      rw [hnorm_u, hw_sq, hfst] at hprod; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsnd_sq with hsnd | hsnd <;>
      simp [T, Prod.ext_iff, hfst, hsnd]
  have hcard_S : S.card = d - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hreg u]
  have hcard_le : S.card ≤ 2 := (Finset.card_image_of_injective S hψ_inj).symm.le.trans
    ((Finset.card_le_card hmap).trans ((Finset.card_insert_le _ _).trans (by simp)))
  omega

private lemma reachable_int_step {α : Type*} {G : _root_.SimpleGraph α} (f : ℤ → α)
    (hstep : ∀ z : ℤ, G.Reachable (f z) (f (z + 1))) (z : ℤ) : G.Reachable (f 0) (f z) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => exact Reachable.refl _
    | succ n ih => exact ih.trans (by simpa [Nat.cast_add] using hstep n)
  · induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      have hprev := hstep (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hprev; exact ih.trans hprev.symm

private lemma reachable_grid_step {G : _root_.SimpleGraph (ℤ × ℤ)}
    (hstep : ∀ p q : ℤ × ℤ, (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 → G.Adj p q)
    (p : ℤ × ℤ) : G.Reachable (0, 0) p :=
  (reachable_int_step (fun x ↦ (x, 0)) (fun x ↦ Adj.reachable (hstep _ _ (by omega))) p.1).trans
    (reachable_int_step (fun y ↦ (p.1, y)) (fun y ↦ Adj.reachable (hstep _ _ (by omega))) p.2)

private lemma isFaithfulUnitDistEmbedding_of_base {V : Type*} {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (v₀ : V) (htrans : ∀ u : V, ∃ e : G ≃g G, e v₀ = u ∧
      ∀ x y : V, _root_.Complex.normSq (embed (e x) - embed (e y)) =
        _root_.Complex.normSq (embed x - embed y))
    (hbase : ∀ v : V, G.Adj v₀ v ↔ _root_.Complex.normSq (embed v - embed v₀) = 1) :
    IsFaithfulUnitDistEmbedding G embed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; intro u v _
  obtain ⟨e, heu, hiso⟩ := htrans u
  have hadj : G.Adj u v ↔ G.Adj v₀ (e.symm v) :=
    (by rw [heu, e.apply_symm_apply] : G.Adj u v ↔ G.Adj (e v₀) (e (e.symm v))).trans e.map_adj_iff
  have hnorm : _root_.Complex.normSq (embed u - embed v) =
      _root_.Complex.normSq (embed (e.symm v) - embed v₀) := by
    calc _root_.Complex.normSq (embed u - embed v)
        = _root_.Complex.normSq (embed (e v₀) - embed (e (e.symm v))) := by
          rw [heu, e.apply_symm_apply]
      _ = _root_.Complex.normSq (embed v₀ - embed (e.symm v)) := hiso _ _
      _ = _root_.Complex.normSq (embed (e.symm v) - embed v₀) := by
          rw [← _root_.Complex.normSq_neg, neg_sub]
  rw [hadj, hnorm, hbase]

end SharedHelpers

/-! ### 1. Elongated Triangular Grid ($3^3.4^2$) -/

section ElongatedTriangularGrid

/-- The **elongated triangular grid** ($3^3.4^2$) on `ℤ × ℤ`, with unit horizontal and vertical
grid edges together with unit diagonals `(x, y) ~ (x + 1, y + 1)` on odd rows `y % 2 = 1` (so row
strips `2k .. 2k + 1` form squares and row strips `2k + 1 .. 2k + 2` form equilateral triangles). -/
@[expose] def elongatedTriangularGrid : _root_.SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 ∨
      (p.2 % 2 = 1 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨
      (q.2 % 2 = 1 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 + 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem elongatedTriangularGrid_adj {p q : ℤ × ℤ} :
    elongatedTriangularGrid.Adj p q ↔
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 ∨
        (p.2 % 2 = 1 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨
        (q.2 % 2 = 1 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 + 1) := Iff.rfl

/-- The involutive vertical **bridge neighbor** across the incident square strip in
`PaperLib.SimpleGraph.elongatedTriangularGrid`: `(v.1, v.2 + 1)` on even rows `v.2 % 2 = 0` and
`(v.1, v.2 - 1)` on odd rows `v.2 % 2 = 1`. -/
@[expose] def elongatedBridge (v : ℤ × ℤ) : ℤ × ℤ :=
  if v.2 % 2 = 0 then (v.1, v.2 + 1) else (v.1, v.2 - 1)

/-- Definitional unfolding of `PaperLib.SimpleGraph.elongatedBridge`. -/
theorem elongatedBridge_def (v : ℤ × ℤ) :
    elongatedBridge v = if v.2 % 2 = 0 then (v.1, v.2 + 1) else (v.1, v.2 - 1) := rfl

@[simp, grind =]
theorem elongatedBridge_fst (v : ℤ × ℤ) : (elongatedBridge v).1 = v.1 := by
  rw [elongatedBridge_def]; split_ifs <;> rfl

/-- `PaperLib.SimpleGraph.elongatedBridge` is an involution on `ℤ × ℤ`. -/
@[simp, grind =]
theorem elongatedBridge_involutive (v : ℤ × ℤ) :
    elongatedBridge (elongatedBridge v) = v := by
  rcases v with ⟨x, y⟩; simp only [elongatedBridge]
  split_ifs <;> exact Prod.ext rfl (by omega)

/-- Every vertex is adjacent to its bridge neighbor in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
theorem adj_elongatedBridge (v : ℤ × ℤ) :
    elongatedTriangularGrid.Adj v (elongatedBridge v) := by
  rw [elongatedTriangularGrid_adj, elongatedBridge_def]; split_ifs <;> left <;> omega

/-- The left horizontal **outer neighbor** `(v.1 - 1, v.2)` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
@[expose] def elongatedOuterLeft (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - 1, v.2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.elongatedOuterLeft`. -/
theorem elongatedOuterLeft_def (v : ℤ × ℤ) : elongatedOuterLeft v = (v.1 - 1, v.2) := rfl

@[simp, grind =] theorem elongatedOuterLeft_fst (v : ℤ × ℤ) : (elongatedOuterLeft v).1 = v.1 - 1 :=
  rfl

@[simp, grind =] theorem elongatedOuterLeft_snd (v : ℤ × ℤ) : (elongatedOuterLeft v).2 = v.2 := rfl

/-- Every vertex is adjacent to `PaperLib.SimpleGraph.elongatedOuterLeft` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
theorem adj_elongatedOuterLeft (v : ℤ × ℤ) :
    elongatedTriangularGrid.Adj v (elongatedOuterLeft v) := by
  rw [elongatedTriangularGrid_adj, elongatedOuterLeft_def]; left; omega

/-- The right horizontal **outer neighbor** `(v.1 + 1, v.2)` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
@[expose] def elongatedOuterRight (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 1, v.2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.elongatedOuterRight`. -/
theorem elongatedOuterRight_def (v : ℤ × ℤ) : elongatedOuterRight v = (v.1 + 1, v.2) := rfl

@[simp, grind =]
theorem elongatedOuterRight_fst (v : ℤ × ℤ) : (elongatedOuterRight v).1 = v.1 + 1 := rfl

@[simp, grind =] theorem elongatedOuterRight_snd (v : ℤ × ℤ) : (elongatedOuterRight v).2 = v.2 :=
  rfl

/-- Every vertex is adjacent to `PaperLib.SimpleGraph.elongatedOuterRight` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
theorem adj_elongatedOuterRight (v : ℤ × ℤ) :
    elongatedTriangularGrid.Adj v (elongatedOuterRight v) := by
  rw [elongatedTriangularGrid_adj, elongatedOuterRight_def]; left; omega

/-- The two **inner** (triangle-strip) neighbors of `v` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`: `{(v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}` on odd rows
`v.2 % 2 = 1` and `{(v.1 - 1, v.2 - 1), (v.1, v.2 - 1)}` on even rows `v.2 % 2 = 0`. -/
@[expose] def elongatedInnerNeighbors (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if v.2 % 2 = 1 then {(v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}
  else {(v.1 - 1, v.2 - 1), (v.1, v.2 - 1)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.elongatedInnerNeighbors`. -/
theorem elongatedInnerNeighbors_def (v : ℤ × ℤ) :
    elongatedInnerNeighbors v =
      if v.2 % 2 = 1 then {(v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}
      else {(v.1 - 1, v.2 - 1), (v.1, v.2 - 1)} := rfl

@[simp, grind =]
theorem mem_elongatedInnerNeighbors {v u : ℤ × ℤ} :
    u ∈ elongatedInnerNeighbors v ↔
      if v.2 % 2 = 1 then u = (v.1, v.2 + 1) ∨ u = (v.1 + 1, v.2 + 1)
      else u = (v.1 - 1, v.2 - 1) ∨ u = (v.1, v.2 - 1) := by
  rw [elongatedInnerNeighbors_def]; split_ifs <;> simp

@[simp]
theorem card_elongatedInnerNeighbors (v : ℤ × ℤ) :
    (elongatedInnerNeighbors v).card = 2 := by
  rw [elongatedInnerNeighbors_def]
  split_ifs <;> rw [Finset.card_pair] <;> intro h <;> injection h <;> omega

/-- Every member of `PaperLib.SimpleGraph.elongatedInnerNeighbors v` is adjacent to `v` in
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
theorem adj_of_mem_elongatedInnerNeighbors {v u : ℤ × ℤ} (hu : u ∈ elongatedInnerNeighbors v) :
    elongatedTriangularGrid.Adj v u := by
  rw [mem_elongatedInnerNeighbors] at hu
  split_ifs at hu with hodd <;> rcases hu with rfl | rfl <;>
    rw [elongatedTriangularGrid_adj] <;> omega

/-- Membership in the `5`-element neighbor finset of
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
theorem mem_elongatedNeighbors_iff {v u : ℤ × ℤ} :
    u ∈ insert (elongatedBridge v) (insert (elongatedOuterLeft v)
      (insert (elongatedOuterRight v) (elongatedInnerNeighbors v))) ↔
      elongatedTriangularGrid.Adj v u := by
  rcases v with ⟨x, y⟩; rcases u with ⟨x', y'⟩
  simp only [Finset.mem_insert, mem_elongatedInnerNeighbors, elongatedBridge, elongatedOuterLeft,
    elongatedOuterRight, elongatedTriangularGrid_adj]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- `PaperLib.SimpleGraph.elongatedTriangularGrid` is locally finite. -/
instance instLocallyFiniteElongatedTriangularGrid : LocallyFinite elongatedTriangularGrid :=
  fun v ↦ Fintype.ofFinset (insert (elongatedBridge v) (insert (elongatedOuterLeft v)
    (insert (elongatedOuterRight v) (elongatedInnerNeighbors v)))) fun _ ↦
    mem_elongatedNeighbors_iff

/-- Decomposition of `elongatedTriangularGrid.neighborFinset v` into `elongatedBridge v`,
`elongatedOuterLeft v`, `elongatedOuterRight v`, and `elongatedInnerNeighbors v`. -/
theorem neighborFinset_elongatedTriangularGrid (v : ℤ × ℤ) :
    elongatedTriangularGrid.neighborFinset v = insert (elongatedBridge v)
      (insert (elongatedOuterLeft v)
        (insert (elongatedOuterRight v) (elongatedInnerNeighbors v))) := by
  ext u; rw [mem_neighborFinset, mem_elongatedNeighbors_iff]

/-- The bridge neighbor `elongatedBridge v` is isolated in the open neighborhood of `v`: no
neighbor of `v` in `elongatedTriangularGrid` is adjacent to `elongatedBridge v`. -/
theorem not_adj_elongatedBridge_of_adj {v u : ℤ × ℤ}
    (hvu : elongatedTriangularGrid.Adj v u) :
    ¬ elongatedTriangularGrid.Adj (elongatedBridge v) u := by
  rcases v with ⟨x, y⟩; rcases u with ⟨x', y'⟩
  simp only [elongatedTriangularGrid_adj, elongatedBridge] at hvu ⊢; split_ifs <;> omega

private lemma elongatedEmbed_im_strictMono {y₁ y₂ : ℤ} (hy : y₁ < y₂) :
    (((y₁ / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((y₁ % 2 : ℤ) : ℝ)) <
      (((y₂ / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((y₂ % 2 : ℤ) : ℝ)) := by
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let q₁ : ℤ := y₁ / 2; let r₁ : ℤ := y₁ % 2; let q₂ : ℤ := y₂ / 2; let r₂ : ℤ := y₂ % 2
  change (q₁ : ℝ) * (1 + Real.sqrt 3 / 2) + (r₁ : ℝ) < (q₂ : ℝ) * (1 + Real.sqrt 3 / 2) + (r₂ : ℝ)
  by_cases hq : q₁ = q₂
  · have hr0 : r₁ = 0 := by omega
    have hr1 : r₂ = 1 := by omega
    rw [hq, hr0, hr1]; push_cast; linarith
  · have hq_cast : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast (by omega : q₁ + 1 ≤ q₂)
    have hr_diff : (-1 : ℝ) ≤ (r₂ : ℝ) - (r₁ : ℝ) := by exact_mod_cast (by omega : -1 ≤ r₂ - r₁)
    nlinarith

/-- The faithful Euclidean unit-distance placement `(ℤ × ℤ) ↪ ℂ` of
`PaperLib.SimpleGraph.elongatedTriangularGrid`, sending `v` with `q = v.2 / 2` and `r = v.2 % 2` to
`⟨v.1 - q / 2, q * (1 + √3 / 2) + r⟩`. -/
@[expose] noncomputable def elongatedTriangularEmbed : (ℤ × ℤ) ↪ ℂ where
  toFun v :=
    let q := v.2 / 2
    let r := v.2 % 2
    ⟨(v.1 : ℝ) - (q : ℝ) / 2, (q : ℝ) * (1 + Real.sqrt 3 / 2) + (r : ℝ)⟩
  inj' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hre := congrArg _root_.Complex.re h; have him := congrArg _root_.Complex.im h
    dsimp only at hre him
    have hy : y₁ = y₂ := by
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · exact False.elim ((elongatedEmbed_im_strictMono hlt).ne him)
      · rfl
      · exact False.elim ((elongatedEmbed_im_strictMono hgt).ne him.symm)
    subst hy
    exact Prod.ext (Int.cast_injective (by linarith : (x₁ : ℝ) = (x₂ : ℝ))) rfl

/-- Evaluation formula for `PaperLib.SimpleGraph.elongatedTriangularEmbed`. -/
theorem elongatedTriangularEmbed_apply (v : ℤ × ℤ) :
    elongatedTriangularEmbed v =
      ⟨(v.1 : ℝ) - ((v.2 / 2 : ℤ) : ℝ) / 2,
        ((v.2 / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((v.2 % 2 : ℤ) : ℝ)⟩ := rfl

@[simp, grind =]
theorem elongatedTriangularEmbed_re (v : ℤ × ℤ) :
    (elongatedTriangularEmbed v).re = (v.1 : ℝ) - ((v.2 / 2 : ℤ) : ℝ) / 2 := rfl

@[simp, grind =]
theorem elongatedTriangularEmbed_im (v : ℤ × ℤ) :
    (elongatedTriangularEmbed v).im =
      ((v.2 / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((v.2 % 2 : ℤ) : ℝ) := rfl

private lemma elongatedEmbed_normSq_gt_one_of_row_gap {u v : ℤ × ℤ} (hy : u.2 + 2 ≤ v.2) :
    1 < _root_.Complex.normSq (elongatedTriangularEmbed u - elongatedTriangularEmbed v) := by
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let q₁ : ℤ := u.2 / 2; let r₁ : ℤ := u.2 % 2; let q₂ : ℤ := v.2 / 2; let r₂ : ℤ := v.2 % 2
  have him_gt : 1 < (elongatedTriangularEmbed v).im - (elongatedTriangularEmbed u).im := by
    change 1 < ((q₂ : ℝ) * (1 + Real.sqrt 3 / 2) + (r₂ : ℝ)) -
      ((q₁ : ℝ) * (1 + Real.sqrt 3 / 2) + (r₁ : ℝ))
    by_cases hq : q₁ + 2 ≤ q₂
    · have hq_cast : (q₁ : ℝ) + 2 ≤ (q₂ : ℝ) := by exact_mod_cast hq
      have hr_diff : (-1 : ℝ) ≤ (r₂ : ℝ) - (r₁ : ℝ) := by exact_mod_cast (by omega : -1 ≤ r₂ - r₁)
      nlinarith
    · have hq1 : q₂ = q₁ + 1 := by omega
      have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (by omega : r₁ ≤ r₂)
      rw [hq1]; push_cast; nlinarith
  rw [_root_.Complex.normSq_apply, _root_.Complex.sub_re, _root_.Complex.sub_im]
  nlinarith [sq_nonneg ((elongatedTriangularEmbed u).re - (elongatedTriangularEmbed v).re)]

private lemma elongatedEmbed_normSq_eq_one_iff_of_le {u v : ℤ × ℤ} (hne : u ≠ v)
    (hle : u.2 ≤ v.2) :
    elongatedTriangularGrid.Adj u v ↔
      _root_.Complex.normSq (elongatedTriangularEmbed u - elongatedTriangularEmbed v) = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  by_cases hgap : u.2 + 2 ≤ v.2
  · have hnot_adj : ¬ elongatedTriangularGrid.Adj u v := by rw [elongatedTriangularGrid_adj]; omega
    have hgt := elongatedEmbed_normSq_gt_one_of_row_gap hgap
    exact ⟨fun h ↦ False.elim (hnot_adj h), fun h ↦ by linarith⟩
  · rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩; dsimp only at hle hgap
    rcases (by omega : y₂ = y₁ ∨ y₂ = y₁ + 1) with hy_eq | hy_eq
    · rw [hy_eq, elongatedTriangularGrid_adj, _root_.Complex.normSq_apply,
        _root_.Complex.sub_re, _root_.Complex.sub_im]
      simp only [elongatedTriangularEmbed_re, elongatedTriangularEmbed_im, sub_self, mul_zero,
        add_zero]
      rw [show (x₁ : ℝ) - ((y₁ / 2 : ℤ) : ℝ) / 2 - ((x₂ : ℝ) - ((y₁ / 2 : ℤ) : ℝ) / 2) =
          ((x₁ - x₂ : ℤ) : ℝ) by push_cast; ring]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases (by omega : x₁ - x₂ = 1 ∨ x₁ - x₂ = -1) with h1 | h1 <;> rw [h1] <;> norm_num
      · have hsq : (x₁ - x₂) * (x₁ - x₂) = 1 := by exact_mod_cast h
        have hdx : x₁ - x₂ = 1 ∨ x₁ - x₂ = -1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hsq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
        left; omega
    · rw [hy_eq]
      by_cases heven : y₁ % 2 = 0
      · have hq_eq : (y₁ + 1) / 2 = y₁ / 2 := by omega
        have hr2 : (y₁ + 1) % 2 = 1 := by omega
        rw [elongatedTriangularGrid_adj, _root_.Complex.normSq_apply,
          _root_.Complex.sub_re, _root_.Complex.sub_im]
        simp only [elongatedTriangularEmbed_re, elongatedTriangularEmbed_im, hq_eq, heven, hr2]
        rw [show (x₁ : ℝ) - ((y₁ / 2 : ℤ) : ℝ) / 2 - ((x₂ : ℝ) - ((y₁ / 2 : ℤ) : ℝ) / 2) =
            ((x₁ - x₂ : ℤ) : ℝ) by push_cast; ring,
          show (((y₁ / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((0 : ℤ) : ℝ)) -
              (((y₁ / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((1 : ℤ) : ℝ)) = -1 by
              push_cast; ring]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hx_eq : x₁ = x₂ := by omega
          subst hx_eq; norm_num
        · have hx0 : ((x₁ - x₂ : ℤ) : ℝ) = 0 := by nlinarith
          have hx_eq : x₁ - x₂ = 0 := Int.cast_injective (by simpa using hx0)
          left; omega
      · have hodd : y₁ % 2 = 1 := by omega
        have hq_eq : (y₁ + 1) / 2 = y₁ / 2 + 1 := by omega
        have hr2 : (y₁ + 1) % 2 = 0 := by omega
        rw [elongatedTriangularGrid_adj, _root_.Complex.normSq_apply,
          _root_.Complex.sub_re, _root_.Complex.sub_im]
        simp only [elongatedTriangularEmbed_re, elongatedTriangularEmbed_im, hq_eq, hodd, hr2]
        rw [show (x₁ : ℝ) - ((y₁ / 2 : ℤ) : ℝ) / 2 -
            ((x₂ : ℝ) - (((y₁ / 2 + 1 : ℤ)) : ℝ) / 2) =
            ((x₁ - x₂ : ℤ) : ℝ) + 1 / 2 by push_cast; ring,
          show (((y₁ / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3 / 2) + ((1 : ℤ) : ℝ)) -
              ((((y₁ / 2 + 1 : ℤ)) : ℝ) * (1 + Real.sqrt 3 / 2) + ((0 : ℤ) : ℝ)) =
              -(Real.sqrt 3 / 2) by push_cast; ring]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases (by omega : x₂ = x₁ ∨ x₂ = x₁ + 1) with rfl | rfl <;> push_cast <;> nlinarith
        · have hprod : (((x₁ - x₂ : ℤ) : ℝ)) * (((x₁ - x₂ : ℤ) : ℝ) + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp hprod with h0 | h1
          · have hx_eq : x₁ - x₂ = 0 := Int.cast_injective (by simpa using h0)
            left; omega
          · have hcast : ((x₁ - x₂ + 1 : ℤ) : ℝ) = 0 := by push_cast at h1 ⊢; linarith
            have hx_eq : x₁ - x₂ + 1 = 0 := Int.cast_injective (by simpa using hcast)
            exact Or.inr (Or.inl ⟨trivial, by omega, trivial⟩)

/-- `PaperLib.SimpleGraph.elongatedTriangularEmbed` is a faithful Euclidean unit-distance
embedding of `PaperLib.SimpleGraph.elongatedTriangularGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_elongatedTriangularGrid :
    IsFaithfulUnitDistEmbedding elongatedTriangularGrid elongatedTriangularEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; intro u v hne
  rcases le_total u.2 v.2 with hle | hle
  · exact elongatedEmbed_normSq_eq_one_iff_of_le hne hle
  · rw [adj_comm, ← _root_.Complex.normSq_neg, neg_sub]
    exact elongatedEmbed_normSq_eq_one_iff_of_le hne.symm hle

/-- Lattice translation `(x, y) ↦ (x + a, y + 2 * b)` as an automorphism of
`PaperLib.SimpleGraph.elongatedTriangularGrid`. -/
@[expose] def elongatedTranslateIso (a b : ℤ) :
    elongatedTriangularGrid ≃g elongatedTriangularGrid where
  toFun p := (p.1 + a, p.2 + 2 * b)
  invFun p := (p.1 - a, p.2 - 2 * b)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  map_rel_iff' {p q} := by simp only [Equiv.coe_fn_mk, elongatedTriangularGrid_adj]; omega

@[simp, grind =]
theorem elongatedTranslateIso_apply (a b : ℤ) (p : ℤ × ℤ) :
    elongatedTranslateIso a b p = (p.1 + a, p.2 + 2 * b) := rfl

/-- Central inversion `(x, y) ↦ (-x, 1 - y)` as an automorphism of
`PaperLib.SimpleGraph.elongatedTriangularGrid`, swapping even and odd rows. -/
@[expose] def elongatedInversionIso : elongatedTriangularGrid ≃g elongatedTriangularGrid where
  toFun p := (-p.1, 1 - p.2)
  invFun p := (-p.1, 1 - p.2)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  map_rel_iff' {p q} := by simp only [Equiv.coe_fn_mk, elongatedTriangularGrid_adj]; omega

@[simp, grind =]
theorem elongatedInversionIso_apply (p : ℤ × ℤ) :
    elongatedInversionIso p = (-p.1, 1 - p.2) := rfl

/-- `PaperLib.SimpleGraph.elongatedTriangularGrid` is vertex-transitive. -/
theorem isVertexTransitive_elongatedTriangularGrid :
    elongatedTriangularGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  by_cases hpar : u.2 % 2 = v.2 % 2
  · exact ⟨elongatedTranslateIso (v.1 - u.1) ((v.2 - u.2) / 2), Prod.ext (by simp) (by simp; omega)⟩
  · exact ⟨elongatedInversionIso.trans (elongatedTranslateIso (v.1 + u.1) ((v.2 - (1 - u.2)) / 2)),
      Prod.ext (by simp) (by simp; omega)⟩

/-- `PaperLib.SimpleGraph.elongatedTriangularGrid` is `5`-regular. -/
theorem isRegularOfDegree_elongatedTriangularGrid : elongatedTriangularGrid.IsRegularOfDegree 5 :=
  IsVertexTransitive.isRegularOfDegree_of_point isVertexTransitive_elongatedTriangularGrid
    (v := (0, 0)) (by
      rw [← card_neighborFinset_eq_degree, neighborFinset_elongatedTriangularGrid]; decide)

@[simp]
theorem degree_elongatedTriangularGrid (v : ℤ × ℤ) : elongatedTriangularGrid.degree v = 5 :=
  isRegularOfDegree_elongatedTriangularGrid v

/-- `PaperLib.SimpleGraph.elongatedTriangularGrid` is connected. -/
theorem connected_elongatedTriangularGrid : elongatedTriangularGrid.Connected where
  preconnected p q := (reachable_grid_step (fun _ _ h ↦ Or.inl h) p).symm.trans
    (reachable_grid_step (fun _ _ h ↦ Or.inl h) q)

/-- `PaperLib.SimpleGraph.elongatedTriangularGrid` is twin-free. -/
theorem isClosedTwinFree_elongatedTriangularGrid : elongatedTriangularGrid.IsClosedTwinFree :=
  isClosedTwinFree_of_faithfulUnitDistEmbedding_of_isRegularOfDegree
    isFaithfulUnitDistEmbedding_elongatedTriangularGrid isRegularOfDegree_elongatedTriangularGrid
    (by omega)

/-- The `ℤ × ℤ`-periodic carrier equivalence `((ℤ × ℤ) × Fin 2) ≃ (ℤ × ℤ)` for
`PaperLib.SimpleGraph.elongatedTriangularGrid`, mapping `((a, b), k) ↦ (a, 2 * b + k.1)`. -/
@[expose] def elongatedPeriodicEquiv : ((ℤ × ℤ) × Fin 2) ≃ (ℤ × ℤ) where
  toFun p := (p.1.1, 2 * p.1.2 + (p.2.1 : ℤ))
  invFun v := ((v.1, v.2 / 2), ⟨(v.2 % 2).toNat, by omega⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
    Prod.ext (Prod.ext rfl (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; omega)

@[simp, grind =]
theorem elongatedPeriodicEquiv_apply (p : (ℤ × ℤ) × Fin 2) :
    elongatedPeriodicEquiv p = (p.1.1, 2 * p.1.2 + (p.2.1 : ℤ)) := rfl

@[simp, grind =]
theorem elongatedPeriodicEquiv_symm_apply (v : ℤ × ℤ) :
    elongatedPeriodicEquiv.symm v = ((v.1, v.2 / 2), ⟨(v.2 % 2).toNat, by omega⟩) := rfl

/-- `PaperLib.SimpleGraph.elongatedPeriodicEquiv` intertwines `(a, b) + (da, db)` on `ℤ × ℤ` with
`(x + da, y + 2 * db)` (`PaperLib.SimpleGraph.elongatedTranslateIso da db`). -/
theorem elongatedPeriodicEquiv_add (t d : ℤ × ℤ) (k : Fin 2) :
    elongatedPeriodicEquiv (t + d, k) =
      ((elongatedPeriodicEquiv (t, k)).1 + d.1, (elongatedPeriodicEquiv (t, k)).2 + 2 * d.2) :=
  Prod.ext rfl (by simp; ring)

end ElongatedTriangularGrid

/-! ### 2. Snub Square Grid ($3^2.4.3.4$) -/

section SnubSquareGrid

/-- The **snub square grid** ($3^2.4.3.4$) on `ℤ × ℤ`, consisting of the unit square grid together
with `/` diagonals `(2a, 2b) ~ (2a + 1, 2b + 1)` in even-even cells and `\` diagonals
`(2a + 1, 2b) ~ (2a + 2, 2b - 1)` across alternating cells. -/
@[expose] def snubSquareGrid : _root_.SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 ∨
      (p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨
      (q.1 % 2 = 0 ∧ q.2 % 2 = 0 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 + 1) ∨
      (p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 - 1) ∨
      (q.1 % 2 = 1 ∧ q.2 % 2 = 0 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 - 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h <;>
      [exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h);
       exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact Or.inr (Or.inr (Or.inr (Or.inl h)))]⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h | h <;> omega⟩

@[simp, grind =]
theorem snubSquareGrid_adj {p q : ℤ × ℤ} :
    snubSquareGrid.Adj p q ↔
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 ∨
        (p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨
        (q.1 % 2 = 0 ∧ q.2 % 2 = 0 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 + 1) ∨
        (p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧ q.1 = p.1 + 1 ∧ q.2 = p.2 - 1) ∨
        (q.1 % 2 = 1 ∧ q.2 % 2 = 0 ∧ p.1 = q.1 + 1 ∧ p.2 = q.2 - 1) := Iff.rfl

/-- The unique involutive diagonal neighbor of `p` in `PaperLib.SimpleGraph.snubSquareGrid`. -/
@[expose] def snubSquareDiag (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 % 2 = 0 then
    if p.1 % 2 = 0 then (p.1 + 1, p.2 + 1) else (p.1 + 1, p.2 - 1)
  else
    if p.1 % 2 = 0 then (p.1 - 1, p.2 + 1) else (p.1 - 1, p.2 - 1)

/-- `PaperLib.SimpleGraph.snubSquareDiag` is an involution on `ℤ × ℤ`. -/
@[simp, grind =]
theorem snubSquareDiag_involutive (p : ℤ × ℤ) :
    snubSquareDiag (snubSquareDiag p) = p := by
  rcases p with ⟨x, y⟩; simp only [snubSquareDiag]
  split_ifs <;> exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Membership in the `5`-element neighbor finset of `p` in
`PaperLib.SimpleGraph.snubSquareGrid`. -/
theorem mem_snubSquareNeighbors_iff {p q : ℤ × ℤ} :
    q ∈ ({(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1),
      snubSquareDiag p} : Finset (ℤ × ℤ)) ↔ snubSquareGrid.Adj p q := by
  rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, snubSquareDiag, snubSquareGrid_adj]
  split_ifs <;> simp only [Prod.mk.injEq] <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (first
      | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      | (rcases h with h | h | h | h | h <;> omega))

/-- `PaperLib.SimpleGraph.snubSquareGrid` is locally finite. -/
instance instLocallyFiniteSnubSquareGrid : LocallyFinite snubSquareGrid :=
  fun p ↦ Fintype.ofFinset
    {(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1), snubSquareDiag p}
    fun _ ↦ mem_snubSquareNeighbors_iff

/-- Explicit `5`-element formula for `snubSquareGrid.neighborFinset p`. -/
theorem neighborFinset_snubSquareGrid (p : ℤ × ℤ) :
    snubSquareGrid.neighborFinset p =
      {(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1), snubSquareDiag p} := by
  ext q; rw [mem_neighborFinset, mem_snubSquareNeighbors_iff]

/-- `PaperLib.SimpleGraph.snubSquareGrid` is connected. -/
theorem connected_snubSquareGrid : snubSquareGrid.Connected where
  preconnected p q :=
    (reachable_grid_step (fun _ _ h ↦ Or.inl h) p).symm.trans
      (reachable_grid_step (fun _ _ h ↦ Or.inl h) q)

/-- Even-sublattice translation preserves adjacency in `PaperLib.SimpleGraph.snubSquareGrid`. -/
theorem snubSquareAdj_translate (a b : ℤ) {p q : ℤ × ℤ} (h : snubSquareGrid.Adj p q) :
    snubSquareGrid.Adj (p.1 + 2 * a, p.2 + 2 * b) (q.1 + 2 * a, q.2 + 2 * b) := by
  rw [snubSquareGrid_adj] at h ⊢
  rcases h with h | h | h | h | h <;>
    [exact Or.inl (by dsimp; omega); exact Or.inr (Or.inl (by dsimp; omega));
     exact Or.inr (Or.inr (Or.inl (by dsimp; omega)));
     exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp; omega))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (by dsimp; omega))))]

/-- Even-sublattice translation `(x, y) ↦ (x + 2 * a, y + 2 * b)` as an automorphism of
`PaperLib.SimpleGraph.snubSquareGrid`. -/
@[expose] def snubSquareTranslateIso (a b : ℤ) : snubSquareGrid ≃g snubSquareGrid where
  toFun p := (p.1 + 2 * a, p.2 + 2 * b)
  invFun p := (p.1 - 2 * a, p.2 - 2 * b)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  map_rel_iff' {p q} := ⟨fun h ↦ by
    dsimp only [Equiv.coe_fn_mk] at h
    have h' := snubSquareAdj_translate (-a) (-b) h
    have hp : (p.1 + 2 * a + 2 * -a, p.2 + 2 * b + 2 * -b) = p :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hq : (q.1 + 2 * a + 2 * -a, q.2 + 2 * b + 2 * -b) = q :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    rwa [hp, hq] at h', snubSquareAdj_translate a b⟩

@[simp, grind =]
theorem snubSquareTranslateIso_apply (a b : ℤ) (p : ℤ × ℤ) :
    snubSquareTranslateIso a b p = (p.1 + 2 * a, p.2 + 2 * b) := rfl

/-- Quarter-turn rotation `(x, y) ↦ (-y, x + 1)` preserves adjacency in
`PaperLib.SimpleGraph.snubSquareGrid`. -/
theorem snubSquareAdj_rot {p q : ℤ × ℤ} (h : snubSquareGrid.Adj p q) :
    snubSquareGrid.Adj (-p.2, p.1 + 1) (-q.2, q.1 + 1) := by
  rw [snubSquareGrid_adj] at h ⊢
  rcases h with h | h | h | h | h <;>
    [exact Or.inl (by dsimp; omega); exact Or.inr (Or.inr (Or.inr (Or.inr (by dsimp; omega))));
     exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp; omega))));
     exact Or.inr (Or.inl (by dsimp; omega)); exact Or.inr (Or.inr (Or.inl (by dsimp; omega)))]

/-- Quarter-turn rotation `(x, y) ↦ (-y, x + 1)` around a unit-square face center as an
automorphism of `PaperLib.SimpleGraph.snubSquareGrid`. -/
@[expose] def snubSquareRotIso : snubSquareGrid ≃g snubSquareGrid where
  toFun p := (-p.2, p.1 + 1)
  invFun p := (p.2 - 1, -p.1)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  map_rel_iff' {p q} := ⟨fun h ↦ by
    dsimp only [Equiv.coe_fn_mk] at h
    have h3 := snubSquareAdj_rot (snubSquareAdj_rot (snubSquareAdj_rot h))
    have hp : (-(-(p.1 + 1) + 1), -(-p.2 + 1) + 1) = p := Prod.ext (by omega) (by omega)
    have hq : (-(-(q.1 + 1) + 1), -(-q.2 + 1) + 1) = q := Prod.ext (by omega) (by omega)
    rwa [hp, hq] at h3, snubSquareAdj_rot⟩

@[simp, grind =]
theorem snubSquareRotIso_apply (p : ℤ × ℤ) : snubSquareRotIso p = (-p.2, p.1 + 1) := rfl

/-- First lattice period vector `⟨(1 + √3) / 2, (1 + √3) / 2⟩` of
`PaperLib.SimpleGraph.snubSquareEmbed`. -/
@[expose] noncomputable def snubSquareVecX : ℂ := ⟨(1 + Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2⟩

/-- Second lattice period vector `⟨-(1 + √3) / 2, (1 + √3) / 2⟩` of
`PaperLib.SimpleGraph.snubSquareEmbed`. -/
@[expose] noncomputable def snubSquareVecY : ℂ := ⟨-(1 + Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2⟩

/-- Fundamental-cell base offset in `ℂ` for `(rx, ry) = (p.1 % 2, p.2 % 2)` in
`PaperLib.SimpleGraph.snubSquareEmbed`. -/
@[expose] noncomputable def snubSquareBase (rx ry : ℤ) : ℂ :=
  if rx = 0 then if ry = 0 then 0 else ⟨-Real.sqrt 3 / 2, 1 / 2⟩
  else if ry = 0 then ⟨Real.sqrt 3 / 2, 1 / 2⟩ else ⟨0, 1⟩

private lemma snubSquareBase_re_add_im_bounds {rx ry : ℤ} :
    (1 - Real.sqrt 3) / 2 ≤ (snubSquareBase rx ry).re + (snubSquareBase rx ry).im ∧
      (snubSquareBase rx ry).re + (snubSquareBase rx ry).im ≤ (1 + Real.sqrt 3) / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hpos3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  simp only [snubSquareBase]; split_ifs <;> constructor <;> dsimp <;> nlinarith

private lemma snubSquareBase_im_sub_re_bounds {rx ry : ℤ} :
    (1 - Real.sqrt 3) / 2 ≤ (snubSquareBase rx ry).im - (snubSquareBase rx ry).re ∧
      (snubSquareBase rx ry).im - (snubSquareBase rx ry).re ≤ (1 + Real.sqrt 3) / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hpos3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  simp only [snubSquareBase]; split_ifs <;> constructor <;> dsimp <;> nlinarith

/-- The faithful Euclidean unit-distance placement `(ℤ × ℤ) ↪ ℂ` of
`PaperLib.SimpleGraph.snubSquareGrid`, sending `p` with `qx = p.1 / 2`, `rx = p.1 % 2`,
`qy = p.2 / 2`, `ry = p.2 % 2` to
`(qx : ℝ) • snubSquareVecX + (qy : ℝ) • snubSquareVecY + snubSquareBase rx ry`. -/
@[expose] noncomputable def snubSquareEmbed : (ℤ × ℤ) ↪ ℂ where
  toFun p :=
    let qx := p.1 / 2
    let rx := p.1 % 2
    let qy := p.2 / 2
    let ry := p.2 % 2
    (qx : ℝ) • snubSquareVecX + (qy : ℝ) • snubSquareVecY + snubSquareBase rx ry
  inj' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hre := congrArg _root_.Complex.re h
    have him := congrArg _root_.Complex.im h
    dsimp only at hre him
    simp only [_root_.Complex.add_re, _root_.Complex.add_im, _root_.Complex.real_smul,
      _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.ofReal_re,
      _root_.Complex.ofReal_im, snubSquareVecX, snubSquareVecY] at hre him
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hqx : x₁ / 2 = x₂ / 2 := by
      have hb₁ := snubSquareBase_re_add_im_bounds (rx := x₁ % 2) (ry := y₁ % 2)
      have hb₂ := snubSquareBase_re_add_im_bounds (rx := x₂ % 2) (ry := y₂ % 2)
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((x₁ / 2 : ℤ) : ℝ) + 1 ≤ ((x₂ / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      · have : ((x₂ / 2 : ℤ) : ℝ) + 1 ≤ ((x₁ / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
    have hqy : y₁ / 2 = y₂ / 2 := by
      have hb₁ := snubSquareBase_im_sub_re_bounds (rx := x₁ % 2) (ry := y₁ % 2)
      have hb₂ := snubSquareBase_im_sub_re_bounds (rx := x₂ % 2) (ry := y₂ % 2)
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((y₁ / 2 : ℤ) : ℝ) + 1 ≤ ((y₂ / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      · have : ((y₂ / 2 : ℤ) : ℝ) + 1 ≤ ((y₁ / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
    have hbase : snubSquareBase (x₁ % 2) (y₁ % 2) = snubSquareBase (x₂ % 2) (y₂ % 2) := by
      rw [hqx, hqy] at hre him; exact _root_.Complex.ext (by linarith) (by linarith)
    have hrxry : x₁ % 2 = x₂ % 2 ∧ y₁ % 2 = y₂ % 2 := by
      by_cases hx₁ : x₁ % 2 = 0 <;> by_cases hy₁ : y₁ % 2 = 0 <;>
        by_cases hx₂ : x₂ % 2 = 0 <;> by_cases hy₂ : y₂ % 2 = 0
      all_goals
        simp only [snubSquareBase, hx₁, hy₁, hx₂, hy₂, ↓reduceIte] at hbase
        first | exact ⟨by omega, by omega⟩ |
          (have hbre := congrArg _root_.Complex.re hbase
           have hbim := congrArg _root_.Complex.im hbase
           dsimp at hbre hbim; linarith)
    exact Prod.ext (by omega) (by omega)

/-- Evaluation formula for `PaperLib.SimpleGraph.snubSquareEmbed`. -/
theorem snubSquareEmbed_apply (p : ℤ × ℤ) :
    snubSquareEmbed p = ((p.1 / 2 : ℤ) : ℝ) • snubSquareVecX +
      ((p.2 / 2 : ℤ) : ℝ) • snubSquareVecY + snubSquareBase (p.1 % 2) (p.2 % 2) := rfl

private lemma snubSquareEmbed_translate (a b : ℤ) (p : ℤ × ℤ) :
    snubSquareEmbed (snubSquareTranslateIso a b p) =
      snubSquareEmbed p + ((a : ℝ) • snubSquareVecX + (b : ℝ) • snubSquareVecY) := by
  rcases p with ⟨x, y⟩
  rw [snubSquareTranslateIso_apply, snubSquareEmbed_apply, snubSquareEmbed_apply,
    show (x + 2 * a) / 2 = x / 2 + a by omega, show (y + 2 * b) / 2 = y / 2 + b by omega,
    show (x + 2 * a) % 2 = x % 2 by omega, show (y + 2 * b) % 2 = y % 2 by omega]
  apply _root_.Complex.ext <;>
    simp [snubSquareVecX, snubSquareVecY, _root_.Complex.real_smul] <;> ring

private lemma snubSquareEmbed_rot (p : ℤ × ℤ) :
    snubSquareEmbed (snubSquareRotIso p) =
      _root_.Complex.I * snubSquareEmbed p + ⟨-Real.sqrt 3 / 2, 1 / 2⟩ := by
  rcases p with ⟨x, y⟩; simp only [snubSquareRotIso_apply, snubSquareEmbed_apply]
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · rw [show (-y) / 2 = -(y / 2) by omega, show (x + 1) / 2 = x / 2 by omega]
    have hry : (x + 1) % 2 ≠ 0 := by omega
    apply _root_.Complex.ext <;>
      simp [snubSquareVecX, snubSquareVecY, snubSquareBase, hx, hy, hry,
        _root_.Complex.real_smul] <;> ring
  · rw [show (-y) / 2 = -(y / 2) - 1 by omega, show (x + 1) / 2 = x / 2 by omega]
    have hry : (x + 1) % 2 ≠ 0 := by omega
    apply _root_.Complex.ext <;>
      simp [snubSquareVecX, snubSquareVecY, snubSquareBase, hx, hy, hry,
        _root_.Complex.real_smul] <;> ring
  · rw [show (-y) / 2 = -(y / 2) by omega, show (x + 1) / 2 = x / 2 + 1 by omega]
    have hry : (x + 1) % 2 = 0 := by omega
    apply _root_.Complex.ext <;>
      simp [snubSquareVecX, snubSquareVecY, snubSquareBase, hx, hy, hry,
        _root_.Complex.real_smul] <;> ring
  · rw [show (-y) / 2 = -(y / 2) - 1 by omega, show (x + 1) / 2 = x / 2 + 1 by omega]
    have hry : (x + 1) % 2 = 0 := by omega
    apply _root_.Complex.ext <;>
      simp [snubSquareVecX, snubSquareVecY, snubSquareBase, hx, hy, hry,
        _root_.Complex.real_smul] <;> ring

private lemma exists_snubSquareIsometry_zero_to (u : ℤ × ℤ) :
    ∃ e : snubSquareGrid ≃g snubSquareGrid, e (0, 0) = u ∧
      ∀ p q : ℤ × ℤ, _root_.Complex.normSq (snubSquareEmbed (e p) - snubSquareEmbed (e q)) =
        _root_.Complex.normSq (snubSquareEmbed p - snubSquareEmbed q) := by
  have htr : ∀ a b p q,
      _root_.Complex.normSq (snubSquareEmbed (snubSquareTranslateIso a b p) -
        snubSquareEmbed (snubSquareTranslateIso a b q)) =
        _root_.Complex.normSq (snubSquareEmbed p - snubSquareEmbed q) := fun a b p q ↦ by
    rw [snubSquareEmbed_translate, snubSquareEmbed_translate, add_sub_add_right_eq_sub]
  have hrot : ∀ p q,
      _root_.Complex.normSq (snubSquareEmbed (snubSquareRotIso p) -
        snubSquareEmbed (snubSquareRotIso q)) =
        _root_.Complex.normSq (snubSquareEmbed p - snubSquareEmbed q) := fun p q ↦ by
    rw [snubSquareEmbed_rot, snubSquareEmbed_rot, add_sub_add_right_eq_sub, ← mul_sub,
      map_mul, _root_.Complex.normSq_I, one_mul]
  let r2 := snubSquareRotIso.trans snubSquareRotIso
  let r3 := r2.trans snubSquareRotIso
  by_cases hx : u.1 % 2 = 0 <;> by_cases hy : u.2 % 2 = 0
  · exact ⟨snubSquareTranslateIso (u.1 / 2) (u.2 / 2),
      Prod.ext (by simp; omega) (by simp; omega), htr _ _⟩
  · exact ⟨snubSquareRotIso.trans (snubSquareTranslateIso (u.1 / 2) ((u.2 - 1) / 2)),
      Prod.ext (by simp; omega) (by simp; omega), fun p q ↦ (htr _ _ _ _).trans (hrot p q)⟩
  · exact ⟨r3.trans (snubSquareTranslateIso ((u.1 + 1) / 2) (u.2 / 2)),
      Prod.ext (by simp [r3, r2]; omega) (by simp [r3, r2]; omega),
      fun p q ↦ (htr _ _ _ _).trans ((hrot _ _).trans ((hrot _ _).trans (hrot p q)))⟩
  · exact ⟨r2.trans (snubSquareTranslateIso ((u.1 + 1) / 2) ((u.2 - 1) / 2)),
      Prod.ext (by simp [r2]; omega) (by simp [r2]; omega),
      fun p q ↦ (htr _ _ _ _).trans ((hrot _ _).trans (hrot p q))⟩

/-- `PaperLib.SimpleGraph.snubSquareGrid` is vertex-transitive. -/
theorem isVertexTransitive_snubSquareGrid : snubSquareGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  obtain ⟨eu, heu, _⟩ := exists_snubSquareIsometry_zero_to u
  obtain ⟨ev, hev, _⟩ := exists_snubSquareIsometry_zero_to v
  exact ⟨eu.symm.trans ev, by simp [← heu, hev]⟩

/-- `PaperLib.SimpleGraph.snubSquareGrid` is `5`-regular. -/
theorem isRegularOfDegree_snubSquareGrid : snubSquareGrid.IsRegularOfDegree 5 :=
  IsVertexTransitive.isRegularOfDegree_of_point isVertexTransitive_snubSquareGrid (v := (0, 0))
    (by rw [← card_neighborFinset_eq_degree, neighborFinset_snubSquareGrid]; decide)

@[simp]
theorem degree_snubSquareGrid (p : ℤ × ℤ) : snubSquareGrid.degree p = 5 :=
  isRegularOfDegree_snubSquareGrid p

private lemma snubSquareEmbed_adj_zero_iff (v : ℤ × ℤ) :
    snubSquareGrid.Adj (0, 0) v ↔
      _root_.Complex.normSq (snubSquareEmbed v - snubSquareEmbed (0, 0)) = 1 := by
  have h0 : snubSquareEmbed (0, 0) = 0 := by simp [snubSquareEmbed_apply, snubSquareBase]
  rw [h0, sub_zero]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases v with ⟨x, y⟩
  have hsum : (snubSquareEmbed (x, y)).re + (snubSquareEmbed (x, y)).im =
      ((x / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3) +
        ((snubSquareBase (x % 2) (y % 2)).re + (snubSquareBase (x % 2) (y % 2)).im) := by
    simp only [snubSquareEmbed_apply, _root_.Complex.add_re, _root_.Complex.add_im,
      _root_.Complex.real_smul, _root_.Complex.mul_re, _root_.Complex.mul_im,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, snubSquareVecX, snubSquareVecY]; ring
  have hdiff : (snubSquareEmbed (x, y)).im - (snubSquareEmbed (x, y)).re =
      ((y / 2 : ℤ) : ℝ) * (1 + Real.sqrt 3) +
        ((snubSquareBase (x % 2) (y % 2)).im - (snubSquareBase (x % 2) (y % 2)).re) := by
    simp only [snubSquareEmbed_apply, _root_.Complex.add_re, _root_.Complex.add_im,
      _root_.Complex.real_smul, _root_.Complex.mul_re, _root_.Complex.mul_im,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, snubSquareVecX, snubSquareVecY]; ring
  have h2norm : ∀ z : ℂ, (z.re + z.im) ^ 2 ≤ 2 * _root_.Complex.normSq z ∧
      (z.im - z.re) ^ 2 ≤ 2 * _root_.Complex.normSq z := fun z ↦ by
    simp only [_root_.Complex.normSq_apply]
    exact ⟨by nlinarith [sq_nonneg (z.re - z.im)], by nlinarith [sq_nonneg (z.re + z.im)]⟩
  by_cases hqx : x / 2 ≤ -2 ∨ 1 ≤ x / 2
  · have hnot : ¬ snubSquareGrid.Adj (0, 0) (x, y) := by
      rw [← mem_snubSquareNeighbors_iff, snubSquareDiag]; simp; omega
    have hb := snubSquareBase_re_add_im_bounds (rx := x % 2) (ry := y % 2)
    have hbd := (h2norm (snubSquareEmbed (x, y))).1
    have hgt : 1 < _root_.Complex.normSq (snubSquareEmbed (x, y)) := by
      rcases hqx with hle | hge
      · have hlt : (snubSquareEmbed (x, y)).re + (snubSquareEmbed (x, y)).im < -2 := by
          nlinarith [show ((x / 2 : ℤ) : ℝ) ≤ -2 by exact_mod_cast hle]
        nlinarith
      · have hlt : 2 < (snubSquareEmbed (x, y)).re + (snubSquareEmbed (x, y)).im := by
          nlinarith [show (1 : ℝ) ≤ ((x / 2 : ℤ) : ℝ) by exact_mod_cast hge]
        nlinarith
    exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ by linarith⟩
  · by_cases hqy : y / 2 ≤ -2 ∨ 1 ≤ y / 2
    · have hnot : ¬ snubSquareGrid.Adj (0, 0) (x, y) := by
        rw [← mem_snubSquareNeighbors_iff, snubSquareDiag]; simp; omega
      have hb := snubSquareBase_im_sub_re_bounds (rx := x % 2) (ry := y % 2)
      have hbd := (h2norm (snubSquareEmbed (x, y))).2
      have hgt : 1 < _root_.Complex.normSq (snubSquareEmbed (x, y)) := by
        rcases hqy with hle | hge
        · have hlt : (snubSquareEmbed (x, y)).im - (snubSquareEmbed (x, y)).re < -2 := by
            nlinarith [show ((y / 2 : ℤ) : ℝ) ≤ -2 by exact_mod_cast hle]
          nlinarith
        · have hlt : 2 < (snubSquareEmbed (x, y)).im - (snubSquareEmbed (x, y)).re := by
            nlinarith [show (1 : ℝ) ≤ ((y / 2 : ℤ) : ℝ) by exact_mod_cast hge]
          nlinarith
      exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ by linarith⟩
    · rcases (by omega : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl | rfl <;>
        (rw [← mem_snubSquareNeighbors_iff]
         simp only [snubSquareDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
           snubSquareEmbed_apply, snubSquareVecX, snubSquareVecY, snubSquareBase,
           _root_.Complex.normSq_apply, _root_.Complex.add_re, _root_.Complex.add_im,
           _root_.Complex.real_smul, _root_.Complex.mul_re, _root_.Complex.mul_im,
           _root_.Complex.ofReal_re, _root_.Complex.ofReal_im]
         first | (norm_num; done) | (norm_num; nlinarith))

/-- `PaperLib.SimpleGraph.snubSquareEmbed` is a faithful Euclidean unit-distance embedding of
`PaperLib.SimpleGraph.snubSquareGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_snubSquareGrid :
    IsFaithfulUnitDistEmbedding snubSquareGrid snubSquareEmbed :=
  isFaithfulUnitDistEmbedding_of_base (0, 0) exists_snubSquareIsometry_zero_to
    snubSquareEmbed_adj_zero_iff

/-- Coordinate reflection `(x, y) ↦ (y, x)` as an automorphism of
`PaperLib.SimpleGraph.snubSquareGrid`. -/
@[expose] noncomputable def snubSquareSwapIso : snubSquareGrid ≃g snubSquareGrid :=
  isFaithfulUnitDistEmbedding_snubSquareGrid.isoOfEquivOfNormSq (Equiv.prodComm ℤ ℤ)
    (fun z ↦ ⟨-z.re, z.im⟩) (fun z w ↦ by
      simp only [_root_.Complex.normSq_apply, _root_.Complex.sub_re, _root_.Complex.sub_im]; ring)
    (fun ⟨x, y⟩ ↦ by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, snubSquareEmbed_apply]
      by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
        (apply _root_.Complex.ext <;> simp [snubSquareVecX, snubSquareVecY, snubSquareBase, hx,
          hy, _root_.Complex.real_smul] <;> ring))

@[simp, grind =]
theorem snubSquareSwapIso_apply (p : ℤ × ℤ) : snubSquareSwapIso p = (p.2, p.1) := rfl

/-- Central inversion `(x, y) ↦ (1 - x, 1 - y)` as an automorphism of
`PaperLib.SimpleGraph.snubSquareGrid`. -/
@[expose] noncomputable def snubSquareInversionIso : snubSquareGrid ≃g snubSquareGrid :=
  (snubSquareRotIso.trans snubSquareRotIso).trans (snubSquareTranslateIso 1 0)

@[simp, grind =]
theorem snubSquareInversionIso_apply (p : ℤ × ℤ) :
    snubSquareInversionIso p = (1 - p.1, 1 - p.2) :=
  Prod.ext (by simp [snubSquareInversionIso]; omega) (by simp [snubSquareInversionIso]; omega)

/-- `PaperLib.SimpleGraph.snubSquareGrid` is twin-free. -/
theorem isClosedTwinFree_snubSquareGrid : snubSquareGrid.IsClosedTwinFree :=
  isClosedTwinFree_of_faithfulUnitDistEmbedding_of_isRegularOfDegree
    isFaithfulUnitDistEmbedding_snubSquareGrid isRegularOfDegree_snubSquareGrid (by omega)

/-- The `ℤ × ℤ`-periodic carrier equivalence `((ℤ × ℤ) × Fin 4) ≃ (ℤ × ℤ)` for
`PaperLib.SimpleGraph.snubSquareGrid`, mapping `((a, b), k) ↦ (2 * a + k.1 % 2, 2 * b + k.1 / 2)`.
-/
@[expose] def snubSquarePeriodicEquiv : ((ℤ × ℤ) × Fin 4) ≃ (ℤ × ℤ) where
  toFun p := (2 * p.1.1 + ((p.2.1 % 2 : ℕ) : ℤ), 2 * p.1.2 + ((p.2.1 / 2 : ℕ) : ℤ))
  invFun v := ((v.1 / 2, v.2 / 2), ⟨(v.1 % 2).toNat + 2 * (v.2 % 2).toNat, by omega⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
    Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; omega) (by dsimp; omega)

@[simp, grind =] theorem snubSquarePeriodicEquiv_apply (p : (ℤ × ℤ) × Fin 4) :
    snubSquarePeriodicEquiv p =
      (2 * p.1.1 + ((p.2.1 % 2 : ℕ) : ℤ), 2 * p.1.2 + ((p.2.1 / 2 : ℕ) : ℤ)) := rfl

@[simp, grind =] theorem snubSquarePeriodicEquiv_symm_apply (v : ℤ × ℤ) :
    snubSquarePeriodicEquiv.symm v =
      ((v.1 / 2, v.2 / 2), ⟨(v.1 % 2).toNat + 2 * (v.2 % 2).toNat, by omega⟩) := rfl

/-- `PaperLib.SimpleGraph.snubSquarePeriodicEquiv` intertwines `(a, b) + (da, db)` on `ℤ × ℤ` with
`(x + 2 * da, y + 2 * db)` (`PaperLib.SimpleGraph.snubSquareTranslateIso da db`). -/
theorem snubSquarePeriodicEquiv_add (t d : ℤ × ℤ) (k : Fin 4) :
    snubSquarePeriodicEquiv (t + d, k) =
      ((snubSquarePeriodicEquiv (t, k)).1 + 2 * d.1,
        (snubSquarePeriodicEquiv (t, k)).2 + 2 * d.2) :=
  Prod.ext (by simp; ring) (by simp; ring)

end SnubSquareGrid

/-! ### 3. Rhombitrihexagonal Grid ($3.4.6.4$) -/

section RhombitrihexagonalGrid

private lemma fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

/-- The four relative neighbor offsets `((da, db), l)` from hex-corner slot `k : Fin 6` in
`PaperLib.SimpleGraph.rhombitrihexagonalGrid`, meaning `((a, b), k)` is adjacent to
`((a + da, b + db), l)`. -/
@[expose] def rhombiNeighborOffsets (k : Fin 6) : Finset ((ℤ × ℤ) × Fin 6) :=
  match k.1 with
  | 0 => {((0, 0), 1), ((0, 0), 5), ((0, 1), 4), ((1, 0), 2)}
  | 1 => {((-1, 1), 5), ((0, 0), 0), ((0, 0), 2), ((0, 1), 3)}
  | 2 => {((-1, 0), 0), ((-1, 1), 4), ((0, 0), 1), ((0, 0), 3)}
  | 3 => {((-1, 0), 5), ((0, -1), 1), ((0, 0), 2), ((0, 0), 4)}
  | 4 => {((0, -1), 0), ((0, 0), 3), ((0, 0), 5), ((1, -1), 2)}
  | _ => {((0, 0), 0), ((0, 0), 4), ((1, -1), 1), ((1, 0), 3)}

@[simp] theorem rhombiNeighborOffsets_zero :
    rhombiNeighborOffsets 0 = {((0, 0), 1), ((0, 0), 5), ((0, 1), 4), ((1, 0), 2)} := rfl

@[simp] theorem rhombiNeighborOffsets_one :
    rhombiNeighborOffsets 1 = {((-1, 1), 5), ((0, 0), 0), ((0, 0), 2), ((0, 1), 3)} := rfl

@[simp] theorem rhombiNeighborOffsets_two :
    rhombiNeighborOffsets 2 = {((-1, 0), 0), ((-1, 1), 4), ((0, 0), 1), ((0, 0), 3)} := rfl

@[simp] theorem rhombiNeighborOffsets_three :
    rhombiNeighborOffsets 3 = {((-1, 0), 5), ((0, -1), 1), ((0, 0), 2), ((0, 0), 4)} := rfl

@[simp] theorem rhombiNeighborOffsets_four :
    rhombiNeighborOffsets 4 = {((0, -1), 0), ((0, 0), 3), ((0, 0), 5), ((1, -1), 2)} := rfl

@[simp] theorem rhombiNeighborOffsets_five :
    rhombiNeighborOffsets 5 = {((0, 0), 0), ((0, 0), 4), ((1, -1), 1), ((1, 0), 3)} := rfl

private lemma rhombiNeighborOffsets_symm {da db : ℤ} {k l : Fin 6}
    (h : ((da, db), l) ∈ rhombiNeighborOffsets k) :
    ((-da, -db), k) ∈ rhombiNeighborOffsets l := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [rhombiNeighborOffsets_zero, rhombiNeighborOffsets_one, rhombiNeighborOffsets_two,
      rhombiNeighborOffsets_three, rhombiNeighborOffsets_four, rhombiNeighborOffsets_five,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
     rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
       ⟨⟨rfl, rfl⟩, rfl⟩ <;> decide)

private lemma rhombiNeighborOffsets_irrefl (k : Fin 6) :
    ((0, 0), k) ∉ rhombiNeighborOffsets k := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The **rhombitrihexagonal grid** ($3.4.6.4$) on `(ℤ × ℤ) × Fin 6`, where each hexagonal cell
`(a, b) : ℤ × ℤ` carries a `6`-cycle on `Fin 6` joined by unit-square edges to adjacent hexagonal
cells according to `PaperLib.SimpleGraph.rhombiNeighborOffsets`. -/
@[expose] def rhombitrihexagonalGrid : _root_.SimpleGraph ((ℤ × ℤ) × Fin 6) where
  Adj u v := ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ rhombiNeighborOffsets u.2
  symm := ⟨fun u v h ↦ by
    have h' := rhombiNeighborOffsets_symm h
    have h1 : -(v.1.1 - u.1.1) = u.1.1 - v.1.1 := by omega
    have h2 : -(v.1.2 - u.1.2) = u.1.2 - v.1.2 := by omega
    rwa [h1, h2] at h'⟩
  loopless := ⟨fun u h ↦ by simp only [sub_self] at h; exact rhombiNeighborOffsets_irrefl u.2 h⟩

@[simp, grind =]
theorem rhombitrihexagonalGrid_adj {u v : (ℤ × ℤ) × Fin 6} :
    rhombitrihexagonalGrid.Adj u v ↔
      ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ rhombiNeighborOffsets u.2 := Iff.rfl

/-- The explicit `4`-element neighbor finset of `u` in
`PaperLib.SimpleGraph.rhombitrihexagonalGrid`. -/
@[expose] def rhombiNeighbors (u : (ℤ × ℤ) × Fin 6) : Finset ((ℤ × ℤ) × Fin 6) :=
  (rhombiNeighborOffsets u.2).map
    ⟨fun o ↦ ((u.1.1 + o.1.1, u.1.2 + o.1.2), o.2),
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨by omega, by omega⟩, h.2⟩⟩

/-- Membership in `PaperLib.SimpleGraph.rhombiNeighbors u` characterizes adjacency in
`PaperLib.SimpleGraph.rhombitrihexagonalGrid`. -/
theorem mem_rhombiNeighbors_iff {u v : (ℤ × ℤ) × Fin 6} :
    v ∈ rhombiNeighbors u ↔ rhombitrihexagonalGrid.Adj u v := by
  rw [rhombiNeighbors, Finset.mem_map, rhombitrihexagonalGrid_adj]
  refine ⟨?_, fun h ↦ ⟨((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2), h, ?_⟩⟩
  · rintro ⟨⟨⟨da, db⟩, l⟩, ho, hEq⟩; rcases v with ⟨⟨a', b'⟩, l'⟩
    change ((u.1.1 + da, u.1.2 + db), l) = ((a', b'), l') at hEq
    simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩; simpa using ho
  · rcases v with ⟨⟨a', b'⟩, l'⟩
    change ((u.1.1 + (a' - u.1.1), u.1.2 + (b' - u.1.2)), l') = ((a', b'), l')
    exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl

/-- `PaperLib.SimpleGraph.rhombitrihexagonalGrid` is locally finite. -/
instance instLocallyFiniteRhombitrihexagonalGrid : LocallyFinite rhombitrihexagonalGrid :=
  fun u ↦ Fintype.ofFinset (rhombiNeighbors u) fun _ ↦ mem_rhombiNeighbors_iff

/-- Explicit formula for `rhombitrihexagonalGrid.neighborFinset u`. -/
theorem neighborFinset_rhombitrihexagonalGrid (u : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalGrid.neighborFinset u = rhombiNeighbors u := by
  ext v; rw [mem_neighborFinset, mem_rhombiNeighbors_iff]

@[simp]
theorem degree_rhombitrihexagonalGrid (u : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalGrid.degree u = 4 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_rhombitrihexagonalGrid, rhombiNeighbors,
    Finset.card_map]
  rcases fin6_cases u.2 with h | h | h | h | h | h <;> rw [h] <;> decide

/-- `PaperLib.SimpleGraph.rhombitrihexagonalGrid` is `4`-regular. -/
theorem isRegularOfDegree_rhombitrihexagonalGrid :
    rhombitrihexagonalGrid.IsRegularOfDegree 4 :=
  degree_rhombitrihexagonalGrid

/-- Lattice translation `(p, k) ↦ (p + t, k)` as an automorphism of
`PaperLib.SimpleGraph.rhombitrihexagonalGrid`. -/
@[expose] def rhombiTranslateIso (t : ℤ × ℤ) :
    rhombitrihexagonalGrid ≃g rhombitrihexagonalGrid where
  toFun u := (u.1 + t, u.2)
  invFun u := (u.1 - t, u.2)
  left_inv u := Prod.ext (add_sub_cancel_right u.1 t) rfl
  right_inv u := Prod.ext (sub_add_cancel u.1 t) rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rhombitrihexagonalGrid_adj, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub]

@[simp, grind =]
theorem rhombiTranslateIso_apply (t : ℤ × ℤ) (u : (ℤ × ℤ) × Fin 6) :
    rhombiTranslateIso t u = (u.1 + t, u.2) := rfl

/-- Cyclic successor `(k + 1) mod 6` on `Fin 6`. -/
@[expose] def rhombiNextFin (k : Fin 6) : Fin 6 := ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩

/-- `60°` cell-centered rotation on `(ℤ × ℤ) × Fin 6`. -/
@[expose] def rhombiRotMap (u : (ℤ × ℤ) × Fin 6) : (ℤ × ℤ) × Fin 6 :=
  ((-u.1.2, u.1.1 + u.1.2), rhombiNextFin u.2)

/-- `60°` cell-centered rotation preserves neighbor offsets in
`PaperLib.SimpleGraph.rhombiNeighborOffsets`. -/
theorem rhombiNeighborOffsets_rot_imp {o : (ℤ × ℤ) × Fin 6} {k : Fin 6}
    (h : o ∈ rhombiNeighborOffsets k) :
    rhombiRotMap o ∈ rhombiNeighborOffsets (rhombiNextFin k) := by
  rcases o with ⟨⟨da, db⟩, l⟩
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [rhombiNeighborOffsets_zero, rhombiNeighborOffsets_one, rhombiNeighborOffsets_two,
      rhombiNeighborOffsets_three, rhombiNeighborOffsets_four, rhombiNeighborOffsets_five,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
     rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
       ⟨⟨rfl, rfl⟩, rfl⟩ <;> decide)

/-- `60°` cell-centered rotation `((a, b), k) ↦ ((-b, a + b), (k + 1) mod 6)` as an automorphism
of `PaperLib.SimpleGraph.rhombitrihexagonalGrid`. -/
@[expose] def rhombiRotIso : rhombitrihexagonalGrid ≃g rhombitrihexagonalGrid where
  toFun := rhombiRotMap
  invFun u := ((u.1.1 + u.1.2, -u.1.1), ⟨(u.2.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext (by dsimp [rhombiRotMap]; omega)
    (by dsimp [rhombiRotMap]; omega)) (Fin.ext (by dsimp [rhombiRotMap, rhombiNextFin]; omega))
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Prod.ext (by dsimp [rhombiRotMap]; omega)
    (by dsimp [rhombiRotMap]; omega)) (Fin.ext (by dsimp [rhombiRotMap, rhombiNextFin]; omega))
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rhombitrihexagonalGrid_adj]
    have ho : (((rhombiRotMap v).1.1 - (rhombiRotMap u).1.1,
        (rhombiRotMap v).1.2 - (rhombiRotMap u).1.2), (rhombiRotMap v).2) =
        rhombiRotMap ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) :=
      Prod.ext (Prod.ext (by dsimp [rhombiRotMap]; omega) (by dsimp [rhombiRotMap]; omega)) rfl
    rw [ho]
    have ho6 : ∀ w : (ℤ × ℤ) × Fin 6, rhombiRotMap (rhombiRotMap (rhombiRotMap
        (rhombiRotMap (rhombiRotMap (rhombiRotMap w))))) = w := fun w ↦
      Prod.ext (Prod.ext (by dsimp [rhombiRotMap]; omega) (by dsimp [rhombiRotMap]; omega))
        (Fin.ext (by dsimp [rhombiRotMap, rhombiNextFin]; omega))
    have hk6 : ∀ k : Fin 6, rhombiNextFin (rhombiNextFin (rhombiNextFin
        (rhombiNextFin (rhombiNextFin (rhombiNextFin k))))) = k := fun k ↦
      Fin.ext (by dsimp [rhombiNextFin]; omega)
    refine ⟨fun h ↦ ?_, rhombiNeighborOffsets_rot_imp⟩
    have h5 := rhombiNeighborOffsets_rot_imp (rhombiNeighborOffsets_rot_imp
      (rhombiNeighborOffsets_rot_imp (rhombiNeighborOffsets_rot_imp
        (rhombiNeighborOffsets_rot_imp (show rhombiRotMap ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈
          rhombiNeighborOffsets (rhombiNextFin u.2) from h)))))
    rwa [ho6, hk6] at h5

@[simp, grind =]
theorem rhombiRotIso_apply (u : (ℤ × ℤ) × Fin 6) :
    rhombiRotIso u = ((-u.1.2, u.1.1 + u.1.2), ⟨(u.2.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩) := rfl

/-- `PaperLib.SimpleGraph.rhombitrihexagonalGrid` is connected. -/
theorem connected_rhombitrihexagonalGrid : rhombitrihexagonalGrid.Connected where
  preconnected u v := by
    have he : ∀ p (i j : Fin 6), ((0, 0), j) ∈ rhombiNeighborOffsets i →
        rhombitrihexagonalGrid.Reachable (p, i) (p, j) := fun p i j hij ↦
      Adj.reachable (by rw [rhombitrihexagonalGrid_adj]; simpa [sub_self] using hij)
    have hcell : ∀ (p : ℤ × ℤ) (k : Fin 6), rhombitrihexagonalGrid.Reachable (p, 0) (p, k) := by
      intro p k
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact he p 0 1 (by decide)
      · exact (he p 0 1 (by decide)).trans (he p 1 2 (by decide))
      · exact ((he p 0 5 (by decide)).trans (he p 5 4 (by decide))).trans (he p 4 3 (by decide))
      · exact (he p 0 5 (by decide)).trans (he p 5 4 (by decide))
      · exact he p 0 5 (by decide)
    have hstep_a : ∀ a b : ℤ, rhombitrihexagonalGrid.Reachable ((a, b), 0) ((a + 1, b), 0) :=
      fun a b ↦ (Adj.reachable (by
        rw [rhombitrihexagonalGrid_adj]
        change ((a + 1 - a, b - b), (2 : Fin 6)) ∈ rhombiNeighborOffsets 0
        rw [show a + 1 - a = 1 by omega, show b - b = 0 by omega]; decide)).trans
        (hcell (a + 1, b) 2).symm
    have hstep_b : ∀ a b : ℤ, rhombitrihexagonalGrid.Reachable ((a, b), 0) ((a, b + 1), 0) :=
      fun a b ↦ (Adj.reachable (by
        rw [rhombitrihexagonalGrid_adj]
        change ((a - a, b + 1 - b), (4 : Fin 6)) ∈ rhombiNeighborOffsets 0
        rw [show a - a = 0 by omega, show b + 1 - b = 1 by omega]; decide)).trans
        (hcell (a, b + 1) 4).symm
    have h0 : ∀ p : ℤ × ℤ, rhombitrihexagonalGrid.Reachable ((0, 0), 0) (p, 0) := fun ⟨a, b⟩ ↦
      (reachable_int_step (fun x ↦ ((x, 0), 0)) (fun x ↦ hstep_a x 0) a).trans
        (reachable_int_step (fun y ↦ ((a, y), 0)) (fun y ↦ hstep_b a y) b)
    exact ((h0 u.1).trans (hcell u.1 u.2)).symm.trans ((h0 v.1).trans (hcell v.1 v.2))

/-- First hexagonal lattice period vector `⟨1 + √3, 0⟩` of
`PaperLib.SimpleGraph.rhombitrihexagonalEmbed`. -/
@[expose] noncomputable def rhombiVec1 : ℂ := ⟨1 + Real.sqrt 3, 0⟩

/-- Second hexagonal lattice period vector `⟨(1 + √3) / 2, (3 + √3) / 2⟩` of
`PaperLib.SimpleGraph.rhombitrihexagonalEmbed`. -/
@[expose] noncomputable def rhombiVec2 : ℂ := ⟨(1 + Real.sqrt 3) / 2, (3 + Real.sqrt 3) / 2⟩

/-- The six unit-hexagon corner offsets `Fin 6 → ℂ` of
`PaperLib.SimpleGraph.rhombitrihexagonalEmbed`. -/
@[expose] noncomputable def rhombiHexOffset (k : Fin 6) : ℂ :=
  match k.1 with
  | 0 => ⟨Real.sqrt 3 / 2, 1 / 2⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-Real.sqrt 3 / 2, 1 / 2⟩
  | 3 => ⟨-Real.sqrt 3 / 2, -1 / 2⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨Real.sqrt 3 / 2, -1 / 2⟩

@[simp, grind =] theorem rhombiHexOffset_zero : rhombiHexOffset 0 = ⟨Real.sqrt 3 / 2, 1 / 2⟩ := rfl

@[simp, grind =] theorem rhombiHexOffset_one : rhombiHexOffset 1 = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem rhombiHexOffset_two : rhombiHexOffset 2 = ⟨-Real.sqrt 3 / 2, 1 / 2⟩ := rfl

@[simp, grind =]
theorem rhombiHexOffset_three : rhombiHexOffset 3 = ⟨-Real.sqrt 3 / 2, -1 / 2⟩ := rfl

@[simp, grind =] theorem rhombiHexOffset_four : rhombiHexOffset 4 = ⟨0, -1⟩ := rfl

@[simp, grind =]
theorem rhombiHexOffset_five : rhombiHexOffset 5 = ⟨Real.sqrt 3 / 2, -1 / 2⟩ := rfl

private lemma normSq_rhombiHexOffset (k : Fin 6) :
    _root_.Complex.normSq (rhombiHexOffset k) = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [rhombiHexOffset_zero, rhombiHexOffset_one, rhombiHexOffset_two,
      rhombiHexOffset_three, rhombiHexOffset_four, rhombiHexOffset_five, _root_.Complex.normSq_mk];
      nlinarith)

private lemma normSq_rhombiLattice (a b : ℤ) :
    _root_.Complex.normSq ((a : ℝ) • rhombiVec1 + (b : ℝ) • rhombiVec2) =
      (4 + 2 * Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  simp only [rhombiVec1, rhombiVec2, _root_.Complex.normSq_apply, _root_.Complex.add_re,
    _root_.Complex.add_im, _root_.Complex.real_smul, _root_.Complex.mul_re, _root_.Complex.mul_im,
    _root_.Complex.ofReal_re, _root_.Complex.ofReal_im]
  ring_nf; rw [hsq3]; ring

private lemma eisenstein_quad_ge_one {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have hsq1 : ∀ z : ℤ, z ≠ 0 → 1 ≤ z * z := fun z hz ↦ by
    rcases (by omega : z ≤ -1 ∨ 1 ≤ z) with _ | _ <;> nlinarith
  have h2 : 2 ≤ a * a + b * b + (a + b) * (a + b) := by
    by_cases ha : a = 0
    · subst ha; have hb1 := hsq1 b (hne.resolve_left (by simp)); linarith
    · have ha2 := hsq1 a ha; have hab2 : 0 ≤ (a + b) * (a + b) := mul_self_nonneg (a + b)
      by_cases hb : b = 0
      · subst hb; linarith
      · have hb1 := hsq1 b hb; linarith
  have hcast : (2 : ℝ) ≤ (a : ℝ) * a + (b : ℝ) * b + ((a : ℝ) + b) * ((a : ℝ) + b) := by
    exact_mod_cast h2
  linarith

/-- The faithful Euclidean unit-distance placement `((ℤ × ℤ) × Fin 6) ↪ ℂ` of
`PaperLib.SimpleGraph.rhombitrihexagonalGrid`, sending `((a, b), k)` to
`(a : ℝ) • rhombiVec1 + (b : ℝ) • rhombiVec2 + rhombiHexOffset k`. -/
@[expose] noncomputable def rhombitrihexagonalEmbed : ((ℤ × ℤ) × Fin 6) ↪ ℂ where
  toFun u := (u.1.1 : ℝ) • rhombiVec1 + (u.1.2 : ℝ) • rhombiVec2 + rhombiHexOffset u.2
  inj' := by
    rintro ⟨⟨a₁, b₁⟩, k₁⟩ ⟨⟨a₂, b₂⟩, k₂⟩ h; dsimp only at h
    have heq_vec : ((a₁ - a₂ : ℤ) : ℝ) • rhombiVec1 + ((b₁ - b₂ : ℤ) : ℝ) • rhombiVec2 =
        rhombiHexOffset k₂ - rhombiHexOffset k₁ := by
      apply _root_.Complex.ext <;>
        (have hre := congrArg _root_.Complex.re h; have him := congrArg _root_.Complex.im h
         simp only [_root_.Complex.add_re, _root_.Complex.add_im, _root_.Complex.sub_re,
           _root_.Complex.sub_im, _root_.Complex.real_smul, _root_.Complex.mul_re,
           _root_.Complex.mul_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
           Int.cast_sub] at hre him ⊢; linarith)
    have hab : a₁ = a₂ ∧ b₁ = b₂ := by
      by_contra! hne
      have hdisj : a₁ - a₂ ≠ 0 ∨ b₁ - b₂ ≠ 0 := by
        by_cases ha : a₁ = a₂
        · right; have := hne ha; omega
        · left; omega
      have hquad := eisenstein_quad_ge_one hdisj
      have hlat := normSq_rhombiLattice (a₁ - a₂) (b₁ - b₂)
      have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hgt4 : 4 < _root_.Complex.normSq
          (((a₁ - a₂ : ℤ) : ℝ) • rhombiVec1 + ((b₁ - b₂ : ℤ) : ℝ) • rhombiVec2) := by nlinarith
      have hle4 : _root_.Complex.normSq (rhombiHexOffset k₂ - rhombiHexOffset k₁) ≤ 4 := by
        have hk1 := normSq_rhombiHexOffset k₁; have hk2 := normSq_rhombiHexOffset k₂
        simp only [_root_.Complex.normSq_apply, _root_.Complex.sub_re,
          _root_.Complex.sub_im] at hk1 hk2 ⊢
        nlinarith [sq_nonneg ((rhombiHexOffset k₂).re + (rhombiHexOffset k₁).re),
          sq_nonneg ((rhombiHexOffset k₂).im + (rhombiHexOffset k₁).im)]
      rw [heq_vec] at hgt4; linarith
    rcases hab with ⟨rfl, rfl⟩
    have h_off : rhombiHexOffset k₁ = rhombiHexOffset k₂ :=
      (sub_eq_zero.mp (by simpa using heq_vec.symm)).symm
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hk : k₁ = k₂ := by
      rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases k₂ with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first | rfl | (have hre := congrArg _root_.Complex.re h_off
                       have him := congrArg _root_.Complex.im h_off
                       simp only [rhombiHexOffset_zero, rhombiHexOffset_one, rhombiHexOffset_two,
                         rhombiHexOffset_three, rhombiHexOffset_four,
                         rhombiHexOffset_five] at hre him
                       linarith)
    exact Prod.ext rfl hk

/-- Evaluation formula for `PaperLib.SimpleGraph.rhombitrihexagonalEmbed`. -/
theorem rhombitrihexagonalEmbed_apply (u : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalEmbed u =
      (u.1.1 : ℝ) • rhombiVec1 + (u.1.2 : ℝ) • rhombiVec2 + rhombiHexOffset u.2 := rfl

private lemma rhombitrihexagonalEmbed_translate (t : ℤ × ℤ) (u : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalEmbed (rhombiTranslateIso t u) =
      rhombitrihexagonalEmbed u + ((t.1 : ℝ) • rhombiVec1 + (t.2 : ℝ) • rhombiVec2) := by
  simp only [rhombiTranslateIso_apply, rhombitrihexagonalEmbed_apply]
  apply _root_.Complex.ext <;>
    simp [rhombiVec1, rhombiVec2, _root_.Complex.real_smul, Int.cast_add] <;> ring

private lemma rhombitrihexagonalEmbed_rot_step (a b : ℤ) (k k' : Fin 6)
    (hk' : rhombiRotIso ((a, b), k) = ((-b, a + b), k'))
    (hre : (rhombiHexOffset k').re =
      (1 / 2) * (rhombiHexOffset k).re - (Real.sqrt 3 / 2) * (rhombiHexOffset k).im)
    (him : (rhombiHexOffset k').im =
      (Real.sqrt 3 / 2) * (rhombiHexOffset k).re + (1 / 2) * (rhombiHexOffset k).im) :
    rhombitrihexagonalEmbed (rhombiRotIso ((a, b), k)) =
      (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * rhombitrihexagonalEmbed ((a, b), k) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [hk', rhombitrihexagonalEmbed_apply, rhombitrihexagonalEmbed_apply]
  apply _root_.Complex.ext <;>
    (simp only [rhombiVec1, rhombiVec2, _root_.Complex.real_smul, _root_.Complex.add_re,
      _root_.Complex.add_im, _root_.Complex.mul_re, _root_.Complex.mul_im,
      _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, Int.cast_add, Int.cast_neg, hre, him]
     ring_nf; rw [hsq3]; ring)

private lemma rhombitrihexagonalEmbed_rot (u : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalEmbed (rhombiRotIso u) =
      (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * rhombitrihexagonalEmbed u := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rcases u with ⟨⟨a, b⟩, k⟩
  have hk : ∀ x y : Fin 6, rhombiNextFin x = y → rhombiRotIso ((a, b), x) = ((-b, a + b), y) :=
    fun _ _ h ↦ Prod.ext rfl h
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rhombitrihexagonalEmbed_rot_step a b 0 1 (hk 0 1 (by decide))
      (by simp; ring) (by simp; ring_nf; rw [hsq3]; ring)
  · exact rhombitrihexagonalEmbed_rot_step a b 1 2 (hk 1 2 (by decide)) (by simp; ring) (by simp)
  · exact rhombitrihexagonalEmbed_rot_step a b 2 3 (hk 2 3 (by decide))
      (by simp; ring) (by simp; ring_nf; rw [hsq3]; ring)
  · exact rhombitrihexagonalEmbed_rot_step a b 3 4 (hk 3 4 (by decide))
      (by simp; ring) (by simp; ring_nf; rw [hsq3]; ring)
  · exact rhombitrihexagonalEmbed_rot_step a b 4 5 (hk 4 5 (by decide)) (by simp) (by simp; ring)
  · exact rhombitrihexagonalEmbed_rot_step a b 5 0 (hk 5 0 (by decide))
      (by simp; ring) (by simp; ring_nf; rw [hsq3]; ring)

private lemma exists_rhombiIsometry_zero_to (u : (ℤ × ℤ) × Fin 6) :
    ∃ e : rhombitrihexagonalGrid ≃g rhombitrihexagonalGrid, e ((0, 0), 0) = u ∧
      ∀ x y : (ℤ × ℤ) × Fin 6,
        _root_.Complex.normSq (rhombitrihexagonalEmbed (e x) - rhombitrihexagonalEmbed (e y)) =
          _root_.Complex.normSq (rhombitrihexagonalEmbed x - rhombitrihexagonalEmbed y) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hω_norm : _root_.Complex.normSq (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) = 1 := by
    rw [_root_.Complex.normSq_mk]; nlinarith
  have hrot_iso : ∀ x y, _root_.Complex.normSq (rhombitrihexagonalEmbed (rhombiRotIso x) -
      rhombitrihexagonalEmbed (rhombiRotIso y)) =
      _root_.Complex.normSq (rhombitrihexagonalEmbed x - rhombitrihexagonalEmbed y) := fun x y ↦ by
    rw [rhombitrihexagonalEmbed_rot, rhombitrihexagonalEmbed_rot, ← mul_sub, map_mul, hω_norm,
      one_mul]
  have htr_iso : ∀ t x y, _root_.Complex.normSq (rhombitrihexagonalEmbed (rhombiTranslateIso t x) -
      rhombitrihexagonalEmbed (rhombiTranslateIso t y)) =
      _root_.Complex.normSq (rhombitrihexagonalEmbed x - rhombitrihexagonalEmbed y) :=
    fun t x y ↦ by
      rw [rhombitrihexagonalEmbed_translate, rhombitrihexagonalEmbed_translate,
        add_sub_add_right_eq_sub]
  have hfin : ∀ k : Fin 6, ∃ r : rhombitrihexagonalGrid ≃g rhombitrihexagonalGrid,
      r ((0, 0), 0) = ((0, 0), k) ∧
        ∀ x y, _root_.Complex.normSq (rhombitrihexagonalEmbed (r x) -
          rhombitrihexagonalEmbed (r y)) =
          _root_.Complex.normSq (rhombitrihexagonalEmbed x - rhombitrihexagonalEmbed y) := by
    rintro ⟨k, hk⟩; induction k with
    | zero => exact ⟨Iso.refl, rfl, fun _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨r, hr, hriso⟩ := ih (by omega)
      refine ⟨r.trans rhombiRotIso, ?_, fun x y ↦ (hrot_iso _ _).trans (hriso x y)⟩
      change rhombiRotIso (r ((0, 0), 0)) = ((0, 0), ⟨k + 1, hk⟩)
      rw [hr, rhombiRotIso_apply]; exact Prod.ext (by simp) (Fin.ext (by dsimp; omega))
  obtain ⟨r, hr, hriso⟩ := hfin u.2
  refine ⟨r.trans (rhombiTranslateIso u.1), ?_, fun x y ↦ (htr_iso u.1 _ _).trans (hriso x y)⟩
  change rhombiTranslateIso u.1 (r ((0, 0), 0)) = u
  rw [hr, rhombiTranslateIso_apply]; exact Prod.ext (Prod.ext (by simp) (by simp)) rfl

/-- `PaperLib.SimpleGraph.rhombitrihexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_rhombitrihexagonalGrid :
    rhombitrihexagonalGrid.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro u v
  obtain ⟨eu, heu, _⟩ := exists_rhombiIsometry_zero_to u
  obtain ⟨ev, hev, _⟩ := exists_rhombiIsometry_zero_to v
  exact ⟨eu.symm.trans ev, by simp [← heu, hev]⟩

private lemma rhombi_normSq_diff_formula (a b : ℤ) (l : Fin 6) :
    _root_.Complex.normSq
        (rhombitrihexagonalEmbed ((a, b), l) - rhombitrihexagonalEmbed ((0, 0), 0)) =
      ((a : ℝ) * (1 + Real.sqrt 3) + (b : ℝ) * ((1 + Real.sqrt 3) / 2) +
          ((rhombiHexOffset l).re - Real.sqrt 3 / 2)) ^ 2 +
        ((b : ℝ) * ((3 + Real.sqrt 3) / 2) + ((rhombiHexOffset l).im - 1 / 2)) ^ 2 := by
  simp only [rhombitrihexagonalEmbed_apply, rhombiVec1, rhombiVec2, rhombiHexOffset_zero,
    _root_.Complex.normSq_apply, _root_.Complex.sub_re, _root_.Complex.sub_im,
    _root_.Complex.add_re, _root_.Complex.add_im, _root_.Complex.real_smul,
    _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.ofReal_re,
    _root_.Complex.ofReal_im, Int.cast_zero, zero_mul, add_zero, zero_add]
  ring

private lemma rhombi_adj_zero_iff_normSq (v : (ℤ × ℤ) × Fin 6) :
    rhombitrihexagonalGrid.Adj ((0, 0), 0) v ↔
      _root_.Complex.normSq (rhombitrihexagonalEmbed v - rhombitrihexagonalEmbed ((0, 0), 0)) =
        1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases v with ⟨⟨a, b⟩, l⟩
  by_cases hfar : 2 ≤ a * a + a * b + b * b
  · have hnot : ¬ rhombitrihexagonalGrid.Adj ((0, 0), 0) ((a, b), l) := by
      rw [rhombitrihexagonalGrid_adj, rhombiNeighborOffsets_zero]
      simp only [sub_zero, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩) <;>
        norm_num at hfar
    set A : ℂ := (a : ℝ) • rhombiVec1 + (b : ℝ) • rhombiVec2
    set B : ℂ := rhombiHexOffset l - rhombiHexOffset 0
    have hAB :
        rhombitrihexagonalEmbed ((a, b), l) - rhombitrihexagonalEmbed ((0, 0), 0) = A + B := by
      simp only [rhombitrihexagonalEmbed_apply, A, B]
      apply _root_.Complex.ext <;> simp [_root_.Complex.real_smul] <;> ring
    have hA_ge : 8 + 4 * Real.sqrt 3 ≤ _root_.Complex.normSq A := by
      have hlat := normSq_rhombiLattice a b
      have : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (a : ℝ) * a + (a : ℝ) * b + (b : ℝ) * b := by exact_mod_cast hfar
        linarith
      nlinarith
    have hB_le : _root_.Complex.normSq B ≤ 4 := by
      have hl := normSq_rhombiHexOffset l; have h0 := normSq_rhombiHexOffset 0
      simp only [B, _root_.Complex.normSq_apply, _root_.Complex.sub_re,
        _root_.Complex.sub_im] at hl h0 ⊢
      nlinarith [sq_nonneg ((rhombiHexOffset l).re + (rhombiHexOffset 0).re),
        sq_nonneg ((rhombiHexOffset l).im + (rhombiHexOffset 0).im)]
    have hcomb : (1 / 3 : ℝ) * _root_.Complex.normSq A - (1 / 2 : ℝ) * _root_.Complex.normSq B ≤
        _root_.Complex.normSq (A + B) := by
      simp only [_root_.Complex.normSq_apply, _root_.Complex.add_re, _root_.Complex.add_im]
      nlinarith [sq_nonneg (A.re + (3 / 2) * B.re), sq_nonneg (A.im + (3 / 2) * B.im)]
    rw [hAB]; exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ by nlinarith⟩
  · have h2 : a * a + b * b + (a + b) * (a + b) < 4 := by linarith
    have hbnd : (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) :=
      ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    rw [rhombi_normSq_diff_formula, rhombitrihexagonalGrid_adj, rhombiNeighborOffsets_zero]
    rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
      rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;>
      rcases fin6_cases l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [sub_zero, rhombiHexOffset_zero, rhombiHexOffset_one, rhombiHexOffset_two,
        rhombiHexOffset_three, rhombiHexOffset_four, rhombiHexOffset_five]
       ring_nf; try rw [hsq3]; ring_nf
       first | (refine iff_of_true (by decide) ?_; norm_num) |
         (refine iff_of_false (by decide) ?_; intro h; nlinarith))

/-- `PaperLib.SimpleGraph.rhombitrihexagonalEmbed` is a faithful Euclidean unit-distance embedding
of `PaperLib.SimpleGraph.rhombitrihexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_rhombitrihexagonalGrid :
    IsFaithfulUnitDistEmbedding rhombitrihexagonalGrid rhombitrihexagonalEmbed :=
  isFaithfulUnitDistEmbedding_of_base ((0, 0), 0) exists_rhombiIsometry_zero_to
    rhombi_adj_zero_iff_normSq

/-- `PaperLib.SimpleGraph.rhombitrihexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_rhombitrihexagonalGrid : rhombitrihexagonalGrid.IsClosedTwinFree :=
  isClosedTwinFree_of_faithfulUnitDistEmbedding_of_isRegularOfDegree
    isFaithfulUnitDistEmbedding_rhombitrihexagonalGrid isRegularOfDegree_rhombitrihexagonalGrid
    (by omega)

end RhombitrihexagonalGrid

end SimpleGraph

end PaperLib
