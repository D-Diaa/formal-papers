module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import Mathlib.Order.Partition.Finpartition

/-!
# Triangular Lattice Rotational Symmetries, Domino Tilings, and Parity Invariants

This module develops the order-$3$ rotational automorphisms `SimpleGraph.triangularRot120Iso` and
`SimpleGraph.triangularRot240Iso` of `SimpleGraph.triangularLatticeGraph` on
$\mathbb{Z} \times \mathbb{Z}$, planar triangular lattice dominoes
`Combinatorics.Grid.IsTriangularDomino`, the three canonical domino direction classes
`Combinatorics.Grid.TriangularDominoDir`, lex-minimum basepoints
`Combinatorics.Grid.triangularDominoBase` and directions
`Combinatorics.Grid.triangularDominoDir`, triangular domino tilings
`Combinatorics.Grid.IsTriangularDominoTiling` as `Finpartition R`, exact $\mathbb{Z}/2\mathbb{Z}$
direction-count parity invariants on arbitrary finite regions, the complete classification of
adjacent $2$-domino diamond flips and lattice $4$-cycles, and concrete `[Nontrivial]` and
impossibility witnesses.

## Main declarations

- `SimpleGraph.triangularRot120Iso`, `SimpleGraph.triangularRot240Iso`: counterclockwise
  $120^\circ$ and $240^\circ$ rotational graph automorphisms of
  `SimpleGraph.triangularLatticeGraph`.
- `Combinatorics.Grid.IsTriangularDomino`, `Combinatorics.Grid.isTriangularDomino_pair_iff`,
  `Combinatorics.Grid.IsTriangularDomino.card_eq_two`,
  `Combinatorics.Grid.IsTriangularDomino.map_iso`: triangular lattice dominoes as adjacent pairs
  in `SimpleGraph.triangularLatticeGraph` and automorphism invariance.
- `Combinatorics.Grid.TriangularDominoDir`, `Combinatorics.Grid.triangularDominoBase`,
  `Combinatorics.Grid.triangularDominoDir`: the three domino direction classes (`±(1, 1)`,
  `±(0, 1)`, `±(1, 0)`), $(x, y)$-lexicographic minimum basepoint, and canonical direction map.
- `Combinatorics.Grid.IsTriangularDominoTiling`,
  `Combinatorics.Grid.IsTriangularDominoTiling.even_card_region`,
  `Combinatorics.Grid.IsTriangularDominoTiling.card_parts`: domino tilings of finite lattice
  regions `R : Finset (ℤ × ℤ)` and cardinality identities.
- `Combinatorics.Grid.triangularDomino_dir_count_mod_two`,
  `Combinatorics.Grid.triangularDomino_nwSe_count_mod_two`,
  `Combinatorics.Grid.triangularDomino_ns_count_mod_two`,
  `Combinatorics.Grid.triangularDomino_neSw_count_mod_two`,
  `Combinatorics.Grid.triangularDomino_parity_invariant`: exact $\mathbb{Z}/2\mathbb{Z}$
  direction-count formulas and tiling parity invariance.
- `Combinatorics.Grid.triangularDiamondNsNeSw`, `Combinatorics.Grid.triangularDiamondNsNwSe`,
  `Combinatorics.Grid.triangularDiamondNeSwNwSe`,
  `Combinatorics.Grid.triangularLatticeGraph_four_cycle_classification`,
  `Combinatorics.Grid.triangularDomino_resplit_iff`,
  `Combinatorics.Grid.triangularDomino_diamond_flip_classification`: $4$-cycle parallelogram
  classification and complete classification of adjacent $2$-domino re-splits.
- `Combinatorics.Grid.instNontrivialTriangularDominoTilingDiamond`,
  `Combinatorics.Grid.not_isTriangularDomino_antiDiag`,
  `Combinatorics.Grid.not_isTriangularDominoTiling_antiDiag`: concrete non-vacuity and
  impossibility witnesses.
-/

@[expose] public section

section TriangularLatticeRotations

open Combinatorics.Grid

namespace SimpleGraph

/-- Counterclockwise $120^\circ$ lattice rotation $p \mapsto (-p_2, p_1 - p_2)$ as a graph
automorphism of `SimpleGraph.triangularLatticeGraph`. -/
def triangularRot120Iso : triangularLatticeGraph ≃g triangularLatticeGraph where
  toFun p := (-p.2, p.1 - p.2)
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by dsimp only; exact Prod.ext (by omega) (by omega)
  right_inv p := by dsimp only; exact Prod.ext (by omega) (by omega)
  map_rel_iff' {p q} := by
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj, triangularDist_def,
      Prod.mk_sub_mk, triangularNorm_mk]
    omega

/-- Definitional unfolding of the underlying map of `SimpleGraph.triangularRot120Iso`. -/
lemma triangularRot120Iso_def :
    (triangularRot120Iso : ℤ × ℤ → ℤ × ℤ) = fun p ↦ (-p.2, p.1 - p.2) := rfl

/-- Forward action of `SimpleGraph.triangularRot120Iso`: $p \mapsto (-p_2, p_1 - p_2)$. -/
@[simp, grind =]
lemma triangularRot120Iso_apply (p : ℤ × ℤ) :
    triangularRot120Iso p = (-p.2, p.1 - p.2) := rfl

/-- Inverse action of `SimpleGraph.triangularRot120Iso`: $p \mapsto (p_2 - p_1, -p_1)$. -/
@[simp, grind =]
lemma triangularRot120Iso_symm_apply (p : ℤ × ℤ) :
    triangularRot120Iso.symm p = (p.2 - p.1, -p.1) := rfl

/-- Three applications of `SimpleGraph.triangularRot120Iso` yield the identity automorphism. -/
theorem triangularRot120Iso_trans_self_trans_self :
    (triangularRot120Iso.trans triangularRot120Iso).trans triangularRot120Iso = Iso.refl := by
  ext p
  · simp
  · simp; omega

/-- Counterclockwise $240^\circ$ lattice rotation $p \mapsto (p_2 - p_1, -p_1)$ as a graph
automorphism of `SimpleGraph.triangularLatticeGraph`. -/
def triangularRot240Iso : triangularLatticeGraph ≃g triangularLatticeGraph where
  toFun p := (p.2 - p.1, -p.1)
  invFun p := (-p.2, p.1 - p.2)
  left_inv p := by dsimp only; exact Prod.ext (by omega) (by omega)
  right_inv p := by dsimp only; exact Prod.ext (by omega) (by omega)
  map_rel_iff' {p q} := by
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj, triangularDist_def,
      Prod.mk_sub_mk, triangularNorm_mk]
    omega

/-- Definitional unfolding of the underlying map of `SimpleGraph.triangularRot240Iso`. -/
lemma triangularRot240Iso_def :
    (triangularRot240Iso : ℤ × ℤ → ℤ × ℤ) = fun p ↦ (p.2 - p.1, -p.1) := rfl

/-- Forward action of `SimpleGraph.triangularRot240Iso`: $p \mapsto (p_2 - p_1, -p_1)$. -/
@[simp, grind =]
lemma triangularRot240Iso_apply (p : ℤ × ℤ) :
    triangularRot240Iso p = (p.2 - p.1, -p.1) := rfl

/-- Inverse action of `SimpleGraph.triangularRot240Iso`: $p \mapsto (-p_2, p_1 - p_2)$. -/
@[simp, grind =]
lemma triangularRot240Iso_symm_apply (p : ℤ × ℤ) :
    triangularRot240Iso.symm p = (-p.2, p.1 - p.2) := rfl

/-- Composing `SimpleGraph.triangularRot120Iso` with itself yields
`SimpleGraph.triangularRot240Iso`. -/
theorem triangularRot240Iso_eq_trans :
    triangularRot240Iso = triangularRot120Iso.trans triangularRot120Iso := by
  ext p
  · simp
  · simp; omega

/-- The inverse of `SimpleGraph.triangularRot120Iso` equals `SimpleGraph.triangularRot240Iso`. -/
theorem triangularRot120Iso_symm_eq_triangularRot240Iso :
    triangularRot120Iso.symm = triangularRot240Iso := by
  ext p <;> rfl

end SimpleGraph

end TriangularLatticeRotations

section TriangularDominoesAndDirections

namespace Combinatorics.Grid

open SimpleGraph

/-- A finite set $D \subseteq \mathbb{Z} \times \mathbb{Z}$ is a planar triangular lattice
domino if $D = \{u, v\}$ for two lattice points $u, v$ adjacent in
`SimpleGraph.triangularLatticeGraph`. -/
def IsTriangularDomino (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ u v : ℤ × ℤ, triangularLatticeGraph.Adj u v ∧ D = {u, v}

/-- Definitional unfolding of `Combinatorics.Grid.IsTriangularDomino`. -/
lemma isTriangularDomino_def (D : Finset (ℤ × ℤ)) :
    IsTriangularDomino D =
      (∃ u v : ℤ × ℤ, triangularLatticeGraph.Adj u v ∧ D = {u, v}) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsTriangularDomino`. -/
@[simp, grind =]
lemma isTriangularDomino_iff {D : Finset (ℤ × ℤ)} :
    IsTriangularDomino D ↔
      ∃ u v : ℤ × ℤ, triangularLatticeGraph.Adj u v ∧ D = {u, v} := Iff.rfl

/-- A two-element set $\{u, v\}$ is a triangular domino if and only if $u$ and $v$ are adjacent in
`SimpleGraph.triangularLatticeGraph`. -/
theorem isTriangularDomino_pair_iff {u v : ℤ × ℤ} :
    IsTriangularDomino ({u, v} : Finset (ℤ × ℤ)) ↔ triangularLatticeGraph.Adj u v := by
  refine ⟨fun ⟨a, b, hadj, hEq⟩ ↦ ?_, fun hadj ↦ ⟨u, v, hadj, rfl⟩⟩
  have hu : u = a ∨ u = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_self u {v} : u ∈ ({a, b} : Finset (ℤ × ℤ)))
  have hv : v = a ∨ v = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) :
        v ∈ ({a, b} : Finset (ℤ × ℤ)))
  have huv : u ≠ v := fun h ↦ by
    have hcard : ({u, v} : Finset (ℤ × ℤ)).card = 2 := hEq ▸ Finset.card_pair hadj.ne
    rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact hadj
  · exact hadj.symm
  · exact (huv rfl).elim

/-- Every triangular lattice domino is nonempty. -/
theorem IsTriangularDomino.nonempty {D : Finset (ℤ × ℤ)} (hD : IsTriangularDomino D) :
    D.Nonempty := by
  rcases hD with ⟨u, _, _, rfl⟩
  exact ⟨u, Finset.mem_insert_self u _⟩

/-- Every triangular lattice domino has cardinality $2$. -/
theorem IsTriangularDomino.card_eq_two {D : Finset (ℤ × ℤ)} (hD : IsTriangularDomino D) :
    D.card = 2 := by
  rcases hD with ⟨u, v, hadj, rfl⟩
  exact Finset.card_pair hadj.ne

/-- Any graph automorphism of `SimpleGraph.triangularLatticeGraph` preserves
`Combinatorics.Grid.IsTriangularDomino`. -/
theorem IsTriangularDomino.map_iso {D : Finset (ℤ × ℤ)} (hD : IsTriangularDomino D)
    (φ : triangularLatticeGraph ≃g triangularLatticeGraph) :
    IsTriangularDomino (D.map φ.toEquiv.toEmbedding) := by
  rcases hD with ⟨u, v, hadj, rfl⟩
  refine ⟨φ u, φ v, φ.map_rel_iff.mpr hadj, ?_⟩
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨q, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨u, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr rfl, rfl⟩

/-- The three orientation classes of unit edges and dominoes in
`SimpleGraph.triangularLatticeGraph`: `nwSe` for $\pm(1, 1)$, `ns` for $\pm(0, 1)$, and `neSw`
for $\pm(1, 0)$. -/
inductive TriangularDominoDir : Type
  | nwSe
  | ns
  | neSw
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Combinatorics.Grid.TriangularDominoDir`. -/
instance instFintypeTriangularDominoDir : Fintype TriangularDominoDir where
  elems := {.nwSe, .ns, .neSw}
  complete d := by cases d <;> simp

/-- The $(x, y)$-lexicographically minimal lattice point of a finite set
$D \subseteq \mathbb{Z} \times \mathbb{Z}$, defaulting to $(0, 0)$ when $D = \emptyset$. -/
def triangularDominoBase (D : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if hD : D.Nonempty then
    let x := (D.image Prod.fst).min' (hD.image Prod.fst)
    let ys := (D.filter fun p ↦ p.1 = x).image Prod.snd
    (x, ys.min' (by
      obtain ⟨q, hqD, hqx⟩ := Finset.mem_image.mp ((D.image Prod.fst).min'_mem (hD.image Prod.fst))
      exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqD, hqx⟩, rfl⟩⟩))
  else (0, 0)

/-- Definitional unfolding of `Combinatorics.Grid.triangularDominoBase`. -/
lemma triangularDominoBase_def (D : Finset (ℤ × ℤ)) :
    triangularDominoBase D =
      if hD : D.Nonempty then
        let x := (D.image Prod.fst).min' (hD.image Prod.fst)
        let ys := (D.filter fun p ↦ p.1 = x).image Prod.snd
        (x, ys.min' (by
          obtain ⟨q, hqD, hqx⟩ := Finset.mem_image.mp
            ((D.image Prod.fst).min'_mem (hD.image Prod.fst))
          exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqD, hqx⟩, rfl⟩⟩))
      else (0, 0) := rfl

private lemma triangularDominoBase_mem {D : Finset (ℤ × ℤ)} (hD : D.Nonempty) :
    triangularDominoBase D ∈ D := by
  rw [triangularDominoBase_def]
  split_ifs
  dsimp only
  have hmem := Finset.min'_mem
    ((D.filter fun p ↦ p.1 = (D.image Prod.fst).min' (hD.image Prod.fst)).image Prod.snd) (by
      obtain ⟨q, hqD, hqx⟩ := Finset.mem_image.mp ((D.image Prod.fst).min'_mem (hD.image Prod.fst))
      exact ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqD, hqx⟩, rfl⟩⟩)
  obtain ⟨⟨qx, qy⟩, hq, hqy⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter] at hq
  dsimp only at hq hqy
  rw [← hqy, ← hq.2]
  exact hq.1

private lemma triangularDominoBase_lex_le {D : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ D) :
    (triangularDominoBase D).1 < q.1 ∨
      ((triangularDominoBase D).1 = q.1 ∧ (triangularDominoBase D).2 ≤ q.2) := by
  have hD : D.Nonempty := ⟨q, hq⟩
  rw [triangularDominoBase_def]
  split_ifs
  dsimp only
  have hx : (D.image Prod.fst).min' (hD.image Prod.fst) ≤ q.1 :=
    Finset.min'_le _ q.1 (Finset.mem_image_of_mem Prod.fst hq)
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.min'_le _ q.2
      (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, heq.symm⟩, rfl⟩)⟩

private lemma triangularDominoBase_pair_of_lex_le {a b : ℤ × ℤ}
    (h : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) :
    triangularDominoBase ({a, b} : Finset (ℤ × ℤ)) = a := by
  have hmem := triangularDominoBase_mem (Finset.insert_nonempty a {b})
  have hle := triangularDominoBase_lex_le (Finset.mem_insert_self a {b})
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hEq | hEq
  · exact hEq
  · rw [hEq] at hle ⊢
    exact Prod.ext (by omega) (by omega)

/-- Evaluation of `Combinatorics.Grid.triangularDominoBase` on a canonical `nwSe` domino. -/
@[simp, grind =]
lemma triangularDominoBase_nwSe (p : ℤ × ℤ) :
    triangularDominoBase ({p, p + (1, 1)} : Finset (ℤ × ℤ)) = p :=
  triangularDominoBase_pair_of_lex_le (Or.inl (by simp))

/-- Evaluation of `Combinatorics.Grid.triangularDominoBase` on a canonical `ns` domino. -/
@[simp, grind =]
lemma triangularDominoBase_ns (p : ℤ × ℤ) :
    triangularDominoBase ({p, p + (0, 1)} : Finset (ℤ × ℤ)) = p :=
  triangularDominoBase_pair_of_lex_le (Or.inr ⟨by simp, by simp⟩)

/-- Evaluation of `Combinatorics.Grid.triangularDominoBase` on a canonical `neSw` domino. -/
@[simp, grind =]
lemma triangularDominoBase_neSw (p : ℤ × ℤ) :
    triangularDominoBase ({p, p + (1, 0)} : Finset (ℤ × ℤ)) = p :=
  triangularDominoBase_pair_of_lex_le (Or.inl (by simp))

/-- Canonical direction class of a finite lattice subset $D \subseteq \mathbb{Z} \times \mathbb{Z}$
relative to its lex-minimum vertex $p = \mathrm{triangularDominoBase}(D)$: `.nwSe` if
$p + (1, 1) \in D$, else `.ns` if $p + (0, 1) \in D$, else `.neSw`. -/
def triangularDominoDir (D : Finset (ℤ × ℤ)) : TriangularDominoDir :=
  let p := triangularDominoBase D
  if p + (1, 1) ∈ D then .nwSe
  else if p + (0, 1) ∈ D then .ns
  else .neSw

/-- Definitional unfolding of `Combinatorics.Grid.triangularDominoDir`. -/
lemma triangularDominoDir_def (D : Finset (ℤ × ℤ)) :
    triangularDominoDir D =
      let p := triangularDominoBase D
      if p + (1, 1) ∈ D then .nwSe
      else if p + (0, 1) ∈ D then .ns
      else .neSw := rfl

/-- Evaluation of `Combinatorics.Grid.triangularDominoDir` on a canonical `nwSe` domino. -/
@[simp, grind =]
lemma triangularDominoDir_nwSe (p : ℤ × ℤ) :
    triangularDominoDir ({p, p + (1, 1)} : Finset (ℤ × ℤ)) = .nwSe := by
  rw [triangularDominoDir_def, triangularDominoBase_nwSe]
  simp

/-- Evaluation of `Combinatorics.Grid.triangularDominoDir` on a canonical `ns` domino. -/
@[simp, grind =]
lemma triangularDominoDir_ns (p : ℤ × ℤ) :
    triangularDominoDir ({p, p + (0, 1)} : Finset (ℤ × ℤ)) = .ns := by
  rw [triangularDominoDir_def, triangularDominoBase_ns]
  have hnot : p + (1, 1) ∉ ({p, p + (0, 1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  simp [hnot]

/-- Evaluation of `Combinatorics.Grid.triangularDominoDir` on a canonical `neSw` domino. -/
@[simp, grind =]
lemma triangularDominoDir_neSw (p : ℤ × ℤ) :
    triangularDominoDir ({p, p + (1, 0)} : Finset (ℤ × ℤ)) = .neSw := by
  rw [triangularDominoDir_def, triangularDominoBase_neSw]
  have h1 : p + (1, 1) ∉ ({p, p + (1, 0)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  have h2 : p + (0, 1) ∉ ({p, p + (1, 0)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  simp [h1, h2]

private lemma adj_diff_cases {u v : ℤ × ℤ} (h : triangularLatticeGraph.Adj u v) :
    (v - u = (1, 1)) ∨ (u - v = (1, 1)) ∨ (v - u = (0, 1)) ∨
    (u - v = (0, 1)) ∨ (v - u = (1, 0)) ∨ (u - v = (1, 0)) := by
  rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk] at h
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

private lemma isTriangularDomino_iff_exists_canonical {D : Finset (ℤ × ℤ)} :
    IsTriangularDomino D ↔
      ∃ p : ℤ × ℤ, D = {p, p + (1, 1)} ∨ D = {p, p + (0, 1)} ∨ D = {p, p + (1, 0)} := by
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    rcases adj_diff_cases hadj with h | h | h | h | h | h
    · exact ⟨u, Or.inl (by rw [← h, add_sub_cancel])⟩
    · exact ⟨v, Or.inl (by rw [Finset.pair_comm, ← h, add_sub_cancel])⟩
    · exact ⟨u, Or.inr (Or.inl (by rw [← h, add_sub_cancel]))⟩
    · exact ⟨v, Or.inr (Or.inl (by rw [Finset.pair_comm, ← h, add_sub_cancel]))⟩
    · exact ⟨u, Or.inr (Or.inr (by rw [← h, add_sub_cancel]))⟩
    · exact ⟨v, Or.inr (Or.inr (by rw [Finset.pair_comm, ← h, add_sub_cancel]))⟩
  · rintro ⟨p, rfl | rfl | rfl⟩ <;>
      refine isTriangularDomino_pair_iff.mpr ?_ <;>
      { rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_mk]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
        omega }

/-- Every triangular lattice domino $D$ equals $\{p, p + \delta\}$ where
$p = \mathrm{triangularDominoBase}(D)$ and $\delta$ is determined by
$\mathrm{triangularDominoDir}(D)$. -/
theorem IsTriangularDomino.eq_canonical {D : Finset (ℤ × ℤ)} (hD : IsTriangularDomino D) :
    D = {triangularDominoBase D, triangularDominoBase D +
      (match triangularDominoDir D with
      | .nwSe => (1, 1)
      | .ns => (0, 1)
      | .neSw => (1, 0))} := by
  rcases isTriangularDomino_iff_exists_canonical.mp hD with ⟨p, rfl | rfl | rfl⟩ <;> simp

end Combinatorics.Grid

end TriangularDominoesAndDirections

section TriangularDominoTilingsAndParity

namespace Combinatorics.Grid

open SimpleGraph

/-- A finite partition `P : Finpartition R` of a finite lattice region
`R : Finset (ℤ × ℤ)` is a triangular domino tiling if every part `D ∈ P.parts` is a
triangular lattice domino. -/
def IsTriangularDominoTiling (R : Finset (ℤ × ℤ)) (P : Finpartition R) : Prop :=
  ∀ D ∈ P.parts, IsTriangularDomino D

/-- Definitional unfolding of `Combinatorics.Grid.IsTriangularDominoTiling`. -/
lemma isTriangularDominoTiling_def (R : Finset (ℤ × ℤ)) (P : Finpartition R) :
    IsTriangularDominoTiling R P = ∀ D ∈ P.parts, IsTriangularDomino D := rfl

/-- Logical characterization of `Combinatorics.Grid.IsTriangularDominoTiling`. -/
@[simp, grind =]
lemma isTriangularDominoTiling_iff {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    IsTriangularDominoTiling R P ↔ ∀ D ∈ P.parts, IsTriangularDomino D := Iff.rfl

private lemma two_mul_card_parts {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) : 2 * P.parts.card = R.card := by
  have hsum : ∑ D ∈ P.parts, D.card = R.card := P.sum_card_parts
  rw [Finset.sum_congr rfl fun D hD ↦ (hP D hD).card_eq_two, Finset.sum_const, smul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-- Any finite lattice region admitting a triangular domino tiling has even cardinality. -/
theorem IsTriangularDominoTiling.even_card_region {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) : Even R.card :=
  ⟨P.parts.card, by have h := two_mul_card_parts hP; omega⟩

/-- The number of dominoes in any triangular domino tiling of $R$ equals `R.card / 2`. -/
theorem IsTriangularDominoTiling.card_parts {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) : P.parts.card = R.card / 2 := by
  have h := two_mul_card_parts hP
  omega

private def dirWeight (d : TriangularDominoDir) (p : ℤ × ℤ) : ZMod 2 :=
  match d with
  | .nwSe => ((p.1 + p.2 : ℤ) : ZMod 2)
  | .ns => ((p.1 : ℤ) : ZMod 2)
  | .neSw => ((p.2 : ℤ) : ZMod 2)

private lemma zmod2_int_two_mul (k : ℤ) : ((2 * k : ℤ) : ZMod 2) = 0 := by
  rw [Int.cast_mul]
  change (2 : ZMod 2) * (k : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

private lemma zmod2_int_two_mul_add_one (k : ℤ) : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
  rw [Int.cast_add, zmod2_int_two_mul, zero_add, Int.cast_one]

private lemma zmod2_pair_sum_even {x y : ℤ} (h : ∃ k : ℤ, x + y = 2 * k) :
    (1 : ZMod 2) + ((x : ZMod 2) + (y : ZMod 2)) = 1 := by
  rcases h with ⟨k, hk⟩
  rw [← Int.cast_add, hk, zmod2_int_two_mul, add_zero]

private lemma zmod2_pair_sum_odd {x y : ℤ} (h : ∃ k : ℤ, x + y = 2 * k + 1) :
    (1 : ZMod 2) + ((x : ZMod 2) + (y : ZMod 2)) = 0 := by
  rcases h with ⟨k, hk⟩
  rw [← Int.cast_add, hk, zmod2_int_two_mul_add_one]
  decide

private lemma one_add_sum_dirWeight_eq_ite {D : Finset (ℤ × ℤ)} (hD : IsTriangularDomino D)
    (d : TriangularDominoDir) :
    (1 : ZMod 2) + ∑ p ∈ D, dirWeight d p =
      if triangularDominoDir D = d then (1 : ZMod 2) else 0 := by
  rcases isTriangularDomino_iff_exists_canonical.mp hD with ⟨p, rfl | rfl | rfl⟩
  · have hne : p ≠ p + (1, 1) := fun h ↦ by
      simp only [Prod.ext_iff, Prod.fst_add] at h
      omega
    rw [Finset.sum_pair hne, triangularDominoDir_nwSe]
    rcases d with _ | _ | _ <;> simp only [dirWeight, Prod.fst_add, Prod.snd_add, ↓reduceIte]
    · exact zmod2_pair_sum_even ⟨p.1 + p.2 + 1, by omega⟩
    · exact zmod2_pair_sum_odd ⟨p.1, by omega⟩
    · exact zmod2_pair_sum_odd ⟨p.2, by omega⟩
  · have hne : p ≠ p + (0, 1) := fun h ↦ by
      simp only [Prod.ext_iff, Prod.snd_add] at h
      omega
    rw [Finset.sum_pair hne, triangularDominoDir_ns]
    rcases d with _ | _ | _ <;> simp only [dirWeight, Prod.fst_add, Prod.snd_add, ↓reduceIte]
    · exact zmod2_pair_sum_odd ⟨p.1 + p.2, by omega⟩
    · exact zmod2_pair_sum_even ⟨p.1, by omega⟩
    · exact zmod2_pair_sum_odd ⟨p.2, by omega⟩
  · have hne : p ≠ p + (1, 0) := fun h ↦ by
      simp only [Prod.ext_iff, Prod.fst_add] at h
      omega
    rw [Finset.sum_pair hne, triangularDominoDir_neSw]
    rcases d with _ | _ | _ <;> simp only [dirWeight, Prod.fst_add, Prod.snd_add, ↓reduceIte]
    · exact zmod2_pair_sum_odd ⟨p.1 + p.2, by omega⟩
    · exact zmod2_pair_sum_odd ⟨p.1, by omega⟩
    · exact zmod2_pair_sum_even ⟨p.2, by omega⟩

private lemma dir_count_mod_two_aux {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) (d : TriangularDominoDir) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = d).card : ZMod 2) =
      ((R.card / 2 : ℕ) : ZMod 2) + ∑ p ∈ R, dirWeight d p := by
  have hcard : ((P.parts.filter fun D ↦ triangularDominoDir D = d).card : ZMod 2) =
      ∑ D ∈ P.parts, if triangularDominoDir D = d then (1 : ZMod 2) else 0 := by
    let castHom : ℕ →+ ZMod 2 := ⟨⟨fun n ↦ (n : ZMod 2), rfl⟩, Nat.cast_add⟩
    rw [Finset.card_filter, show ((∑ D ∈ P.parts, if triangularDominoDir D = d then 1 else 0 : ℕ) :
        ZMod 2) = castHom (∑ D ∈ P.parts, if triangularDominoDir D = d then 1 else 0) from rfl,
      map_sum castHom]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs <;> simp [castHom]
  have hregion : ∑ p ∈ R, dirWeight d p = ∑ D ∈ P.parts, ∑ p ∈ D, dirWeight d p := by
    conv_lhs => rw [← P.biUnion_parts]
    rw [Finset.sum_biUnion (fun _ h₁ _ h₂ hne ↦ P.supIndep.pairwiseDisjoint h₁ h₂ hne)]
    rfl
  rw [hcard, hregion, ← hP.card_parts]
  calc
    (∑ D ∈ P.parts, if triangularDominoDir D = d then (1 : ZMod 2) else 0)
        = ∑ D ∈ P.parts, ((1 : ZMod 2) + ∑ p ∈ D, dirWeight d p) :=
          Finset.sum_congr rfl fun D hD ↦ (one_add_sum_dirWeight_eq_ite (hP D hD) d).symm
    _ = (∑ _D ∈ P.parts, (1 : ZMod 2)) + ∑ D ∈ P.parts, ∑ p ∈ D, dirWeight d p :=
          Finset.sum_add_distrib
    _ = (P.parts.card : ZMod 2) + ∑ D ∈ P.parts, ∑ p ∈ D, dirWeight d p := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact $\mathbb{Z}/2\mathbb{Z}$ direction-count formula for any triangular domino tiling
`P : Finpartition R` of a finite lattice region `R : Finset (ℤ × ℤ)` and any direction
`d : TriangularDominoDir`. -/
theorem triangularDomino_dir_count_mod_two {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) (d : TriangularDominoDir) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = d).card : ZMod 2) =
      ((R.card / 2 : ℕ) : ZMod 2) +
        ∑ p ∈ R, match d with
          | .nwSe => ((p.1 + p.2 : ℤ) : ZMod 2)
          | .ns => ((p.1 : ℤ) : ZMod 2)
          | .neSw => ((p.2 : ℤ) : ZMod 2) := by
  rw [dir_count_mod_two_aux hP d]
  cases d <;> rfl

/-- Exact $\mathbb{Z}/2\mathbb{Z}$ count of `.nwSe` dominoes in any triangular domino tiling of
`R`. -/
theorem triangularDomino_nwSe_count_mod_two {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = .nwSe).card : ZMod 2) =
      ((R.card / 2 : ℕ) : ZMod 2) + ∑ p ∈ R, ((p.1 + p.2 : ℤ) : ZMod 2) :=
  triangularDomino_dir_count_mod_two hP .nwSe

/-- Exact $\mathbb{Z}/2\mathbb{Z}$ count of `.ns` dominoes in any triangular domino tiling of
`R`. -/
theorem triangularDomino_ns_count_mod_two {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = .ns).card : ZMod 2) =
      ((R.card / 2 : ℕ) : ZMod 2) + ∑ p ∈ R, ((p.1 : ℤ) : ZMod 2) :=
  triangularDomino_dir_count_mod_two hP .ns

/-- Exact $\mathbb{Z}/2\mathbb{Z}$ count of `.neSw` dominoes in any triangular domino tiling of
`R`. -/
theorem triangularDomino_neSw_count_mod_two {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : IsTriangularDominoTiling R P) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = .neSw).card : ZMod 2) =
      ((R.card / 2 : ℕ) : ZMod 2) + ∑ p ∈ R, ((p.2 : ℤ) : ZMod 2) :=
  triangularDomino_dir_count_mod_two hP .neSw

/-- Parity-class invariance: any two triangular domino tilings `P` and `Q` of the same finite
lattice region `R` have the same number of dominoes modulo $2$ in every direction `d`. -/
theorem triangularDomino_parity_invariant {R : Finset (ℤ × ℤ)}
    {P Q : Finpartition R} (hP : IsTriangularDominoTiling R P)
    (hQ : IsTriangularDominoTiling R Q) (d : TriangularDominoDir) :
    ((P.parts.filter fun D ↦ triangularDominoDir D = d).card : ZMod 2) =
      ((Q.parts.filter fun D ↦ triangularDominoDir D = d).card : ZMod 2) := by
  rw [triangularDomino_dir_count_mod_two hP d, triangularDomino_dir_count_mod_two hQ d]

end Combinatorics.Grid

end TriangularDominoTilingsAndParity

section DiamondFlipClassificationAndWitnesses

namespace Combinatorics.Grid

open SimpleGraph

/-- Canonical `ns`/`neSw` unit diamond $\{q, q + (1, 0), q + (0, 1), q + (1, 1)\}$ at base
$q \in \mathbb{Z} \times \mathbb{Z}$. -/
def triangularDiamondNsNeSw (q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {q, q + (1, 0), q + (0, 1), q + (1, 1)}

/-- Definitional unfolding of `Combinatorics.Grid.triangularDiamondNsNeSw`. -/
lemma triangularDiamondNsNeSw_def (q : ℤ × ℤ) :
    triangularDiamondNsNeSw q = {q, q + (1, 0), q + (0, 1), q + (1, 1)} := rfl

/-- Canonical `ns`/`nwSe` unit diamond $\{q, q + (0, 1), q + (1, 1), q + (1, 2)\}$ at base
$q \in \mathbb{Z} \times \mathbb{Z}$. -/
def triangularDiamondNsNwSe (q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {q, q + (0, 1), q + (1, 1), q + (1, 2)}

/-- Definitional unfolding of `Combinatorics.Grid.triangularDiamondNsNwSe`. -/
lemma triangularDiamondNsNwSe_def (q : ℤ × ℤ) :
    triangularDiamondNsNwSe q = {q, q + (0, 1), q + (1, 1), q + (1, 2)} := rfl

/-- Canonical `neSw`/`nwSe` unit diamond $\{q, q + (1, 0), q + (1, 1), q + (2, 1)\}$ at base
$q \in \mathbb{Z} \times \mathbb{Z}$. -/
def triangularDiamondNeSwNwSe (q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {q, q + (1, 0), q + (1, 1), q + (2, 1)}

/-- Definitional unfolding of `Combinatorics.Grid.triangularDiamondNeSwNwSe`. -/
lemma triangularDiamondNeSwNwSe_def (q : ℤ × ℤ) :
    triangularDiamondNeSwNwSe q = {q, q + (1, 0), q + (1, 1), q + (2, 1)} := rfl

private def mkPairFinpartition (R D₁ D₂ : Finset (ℤ × ℤ))
    (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty)
    (hdisj : Disjoint D₁ D₂) (hunion : D₁ ∪ D₂ = R) : Finpartition R where
  parts := {D₁, D₂}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq, hunion]
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.bot_eq_empty]
    rintro (rfl | rfl)
    · exact hD₁.ne_empty rfl
    · exact hD₂.ne_empty rfl

private lemma adj_mod_three_ne {u v : ℤ × ℤ} (h : triangularLatticeGraph.Adj u v) :
    (u.1 + u.2) % 3 ≠ (v.1 + v.2) % 3 := by
  rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk] at h
  omega

private lemma not_all_adj_four {a b c d : ℤ × ℤ} :
    ¬ (triangularLatticeGraph.Adj a b ∧ triangularLatticeGraph.Adj a c ∧
      triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c ∧
      triangularLatticeGraph.Adj b d ∧ triangularLatticeGraph.Adj c d) := by
  rintro ⟨hab, hac, had, hbc, hbd, hcd⟩
  have h1 := adj_mod_three_ne hab
  have h2 := adj_mod_three_ne hac
  have h3 := adj_mod_three_ne had
  have h4 := adj_mod_three_ne hbc
  have h5 := adj_mod_three_ne hbd
  have h6 := adj_mod_three_ne hcd
  omega

private lemma unit_step_coords {v : ℤ × ℤ} (hv : triangularNorm v = 1) :
    v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) ∨ v = (1, 1) ∨ v = (-1, -1) := by
  rcases v with ⟨x, y⟩
  rw [triangularNorm_mk] at hv
  simp only [Prod.mk.injEq]
  omega

private lemma no_two_sum_zero_one {a b : ℤ × ℤ}
    (ha : triangularNorm a = 1) (hb : triangularNorm b = 1)
    (hane : a ≠ (-1, 0)) (hbne : b ≠ (-1, 0)) : a + b ≠ (0, 1) := by
  rcases unit_step_coords ha with rfl | h | rfl | rfl | rfl | rfl <;>
    rcases unit_step_coords hb with rfl | h' | rfl | rfl | rfl | rfl <;>
    simp_all [Prod.ext_iff]

private lemma four_steps_east_opposite {v₂ v₃ v₄ : ℤ × ℤ}
    (h₂ : triangularNorm v₂ = 1) (h₃ : triangularNorm v₃ = 1) (h₄ : triangularNorm v₄ = 1)
    (hsum : (1, 0) + v₂ + v₃ + v₄ = 0)
    (h₁₂ : (1, 0) + v₂ ≠ 0) (h₄₁ : v₄ + (1, 0) ≠ 0) :
    v₃ = (-1, 0) ∧ v₄ = -v₂ := by
  have hne : v₃ = (-1, 0) := by
    by_contra hv₃
    have h2ne : v₂ ≠ (-1, 0) := fun h ↦ h₁₂ (by rw [h]; decide)
    have h4ne : v₄ ≠ (-1, 0) := fun h ↦ h₄₁ (by rw [h]; decide)
    have hc2 : v₂ = (-1, -1) ∨ 0 ≤ v₂.1 := by
      rcases unit_step_coords h₂ with rfl | h | rfl | rfl | rfl | rfl <;> simp_all
    have hc3 : v₃ = (-1, -1) ∨ 0 ≤ v₃.1 := by
      rcases unit_step_coords h₃ with rfl | h | rfl | rfl | rfl | rfl <;> simp_all
    have hc4 : v₄ = (-1, -1) ∨ 0 ≤ v₄.1 := by
      rcases unit_step_coords h₄ with rfl | h | rfl | rfl | rfl | rfl <;> simp_all
    rcases hc2 with rfl | hx2
    · exact no_two_sum_zero_one h₃ h₄ hv₃ h4ne (Prod.ext
        (by have hx := congrArg Prod.fst hsum
            simp only [Prod.fst_add, Prod.fst_zero] at hx ⊢; omega)
        (by have hy := congrArg Prod.snd hsum
            simp only [Prod.snd_add, Prod.snd_zero] at hy ⊢; omega))
    · rcases hc3 with rfl | hx3
      · exact no_two_sum_zero_one h₂ h₄ h2ne h4ne (Prod.ext
          (by have hx := congrArg Prod.fst hsum
              simp only [Prod.fst_add, Prod.fst_zero] at hx ⊢; omega)
          (by have hy := congrArg Prod.snd hsum
              simp only [Prod.snd_add, Prod.snd_zero] at hy ⊢; omega))
      · rcases hc4 with rfl | hx4
        · exact no_two_sum_zero_one h₂ h₃ h2ne hv₃ (Prod.ext
            (by have hx := congrArg Prod.fst hsum
                simp only [Prod.fst_add, Prod.fst_zero] at hx ⊢; omega)
            (by have hy := congrArg Prod.snd hsum
                simp only [Prod.snd_add, Prod.snd_zero] at hy ⊢; omega))
        · have hxsum := congrArg Prod.fst hsum
          simp only [Prod.fst_add, Prod.fst_zero] at hxsum
          omega
  refine ⟨hne, ?_⟩
  rw [hne] at hsum
  ext <;> {
    have hx := congrArg Prod.fst hsum
    have hy := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg,
      Prod.snd_neg] at hx hy ⊢
    omega
  }

private lemma four_steps_opposite {v₁ v₂ v₃ v₄ : ℤ × ℤ}
    (h₁ : triangularNorm v₁ = 1) (h₂ : triangularNorm v₂ = 1)
    (h₃ : triangularNorm v₃ = 1) (h₄ : triangularNorm v₄ = 1)
    (hsum : v₁ + v₂ + v₃ + v₄ = 0)
    (h₁₂ : v₁ + v₂ ≠ 0) (h₄₁ : v₄ + v₁ ≠ 0) :
    v₃ = -v₁ ∧ v₄ = -v₂ := by
  have applyIso : ∀ (φ : triangularLatticeGraph ≃g triangularLatticeGraph),
      (∀ x y : ℤ × ℤ, φ (x + y) = φ x + φ y) →
      (∀ x : ℤ × ℤ, φ (-x) = -φ x) → φ 0 = 0 →
      φ v₁ = (1, 0) → v₃ = -v₁ ∧ v₄ = -v₂ := by
    intro φ hadd hneg hz hv₁
    have hnorm : ∀ w : ℤ × ℤ, triangularNorm w = 1 → triangularNorm (φ w) = 1 := by
      intro w hw
      have hadj : triangularLatticeGraph.Adj 0 w := by
        rw [triangularLatticeGraph_adj, triangularDist_zero_left]
        exact hw
      have hφ := φ.map_rel_iff.mpr hadj
      rw [triangularLatticeGraph_adj, triangularDist_def, hz, zero_sub, triangularNorm_neg] at hφ
      exact hφ
    have hsum' : (1, 0) + φ v₂ + φ v₃ + φ v₄ = 0 := by
      rw [← hv₁, ← hadd, ← hadd, ← hadd, hsum, hz]
    have hne' : ∀ a b : ℤ × ℤ, a + b ≠ 0 → φ a + φ b ≠ 0 := fun a b hab hφ ↦
      hab (φ.injective ((hadd a b).symm ▸ hφ |>.trans hz.symm))
    have res := four_steps_east_opposite (hnorm v₂ h₂) (hnorm v₃ h₃) (hnorm v₄ h₄) hsum'
      (hv₁ ▸ hne' v₁ v₂ h₁₂) (hv₁ ▸ hne' v₄ v₁ h₄₁)
    exact ⟨φ.injective (by rw [res.1, hneg, hv₁]; decide), φ.injective (by rw [res.2, hneg])⟩
  have r120_add : ∀ x y : ℤ × ℤ,
      triangularRot120Iso (x + y) = triangularRot120Iso x + triangularRot120Iso y :=
    fun x y ↦ Prod.ext
      (by simp only [triangularRot120Iso_apply, Prod.fst_add, Prod.snd_add]; omega)
      (by simp only [triangularRot120Iso_apply, Prod.fst_add, Prod.snd_add]; omega)
  have r240_add : ∀ x y : ℤ × ℤ,
      triangularRot240Iso (x + y) = triangularRot240Iso x + triangularRot240Iso y :=
    fun x y ↦ Prod.ext
      (by simp only [triangularRot240Iso_apply, Prod.fst_add, Prod.snd_add]; omega)
      (by simp only [triangularRot240Iso_apply, Prod.fst_add, Prod.snd_add]; omega)
  have r120_neg : ∀ x : ℤ × ℤ, triangularRot120Iso (-x) = -triangularRot120Iso x :=
    fun x ↦ Prod.ext rfl
      (by simp only [triangularRot120Iso_apply, Prod.fst_neg, Prod.snd_neg]; omega)
  have r240_neg : ∀ x : ℤ × ℤ, triangularRot240Iso (-x) = -triangularRot240Iso x :=
    fun x ↦ Prod.ext
      (by simp only [triangularRot240Iso_apply, Prod.fst_neg, Prod.snd_neg]; omega) rfl
  have neg_add' : ∀ x y : ℤ × ℤ, triangularNegIso (x + y) =
      triangularNegIso x + triangularNegIso y := fun x y ↦ neg_add x y
  rcases unit_step_coords h₁ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_steps_east_opposite h₂ h₃ h₄ hsum h₁₂ h₄₁
  · exact applyIso triangularNegIso neg_add' (fun _ ↦ rfl) rfl rfl
  · exact applyIso triangularRot240Iso r240_add r240_neg rfl (by simp)
  · exact applyIso (triangularNegIso.comp triangularRot240Iso)
      (fun x y ↦ show triangularNegIso (triangularRot240Iso (x + y)) =
          triangularNegIso (triangularRot240Iso x) + triangularNegIso (triangularRot240Iso y) from
        by rw [r240_add, neg_add'])
      (fun x ↦ show triangularNegIso (triangularRot240Iso (-x)) =
          -triangularNegIso (triangularRot240Iso x) from by rw [r240_neg]; rfl)
      rfl (by simp)
  · exact applyIso (triangularNegIso.comp triangularRot120Iso)
      (fun x y ↦ show triangularNegIso (triangularRot120Iso (x + y)) =
          triangularNegIso (triangularRot120Iso x) + triangularNegIso (triangularRot120Iso y) from
        by rw [r120_add, neg_add'])
      (fun x ↦ show triangularNegIso (triangularRot120Iso (-x)) =
          -triangularNegIso (triangularRot120Iso x) from by rw [r120_neg]; rfl)
      rfl (by simp)
  · exact applyIso triangularRot120Iso r120_add r120_neg rfl (by simp)

private def diamondShift (u w : ℤ × ℤ) : ℤ × ℤ :=
  (min 0 (min u.1 (min w.1 (u.1 + w.1))), min 0 (min u.2 (min w.2 (u.2 + w.2))))

private lemma zero_diamond_of_steps :
    ∀ u ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
    ∀ w ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
    u ≠ w → u + w ≠ 0 →
      ({(0, 0), u, w, u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNsNeSw (diamondShift u w) ∨
      ({(0, 0), u, w, u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNsNwSe (diamondShift u w) ∨
      ({(0, 0), u, w, u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNeSwNwSe (diamondShift u w) := by
  decide

private lemma map_add_four_set (p₀ a b c d : ℤ × ℤ) :
    (({a, b, c, d} : Finset (ℤ × ℤ)).map ⟨fun x ↦ p₀ + x, add_right_injective p₀⟩) =
      {p₀ + a, p₀ + b, p₀ + c, p₀ + d} := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

private lemma set_pair_diamond_of_steps {p₀ u w : ℤ × ℤ}
    (hu : triangularNorm u = 1) (hw : triangularNorm w = 1)
    (hne₁ : u ≠ w) (hne₂ : u + w ≠ 0) :
    ∃ q : ℤ × ℤ, ({p₀, p₀ + u, p₀ + w, p₀ + u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNsNeSw q ∨
      ({p₀, p₀ + u, p₀ + w, p₀ + u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNsNwSe q ∨
      ({p₀, p₀ + u, p₀ + w, p₀ + u + w} : Finset (ℤ × ℤ)) =
        triangularDiamondNeSwNwSe q := by
  have hu' : u ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
    rcases unit_step_coords hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hw' : w ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
    rcases unit_step_coords hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h0 := zero_diamond_of_steps u hu' w hw' hne₁ hne₂
  let f : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨fun x ↦ p₀ + x, add_right_injective p₀⟩
  have map_lhs : (({(0, 0), u, w, u + w} : Finset (ℤ × ℤ)).map f) =
      {p₀, p₀ + u, p₀ + w, p₀ + u + w} := by
    rw [map_add_four_set, show (0, 0) = (0 : ℤ × ℤ) from rfl, add_zero, add_assoc]
  refine ⟨p₀ + diamondShift u w, ?_⟩
  rcases h0 with h | h | h
  · left
    have hmap := congrArg (Finset.map f) h
    rw [map_lhs, triangularDiamondNsNeSw_def, map_add_four_set] at hmap
    simpa only [triangularDiamondNsNeSw_def, add_assoc] using hmap
  · right; left
    have hmap := congrArg (Finset.map f) h
    rw [map_lhs, triangularDiamondNsNwSe_def, map_add_four_set] at hmap
    simpa only [triangularDiamondNsNwSe_def, add_assoc] using hmap
  · right; right
    have hmap := congrArg (Finset.map f) h
    rw [map_lhs, triangularDiamondNeSwNwSe_def, map_add_four_set] at hmap
    simpa only [triangularDiamondNeSwNwSe_def, add_assoc] using hmap

/-- Classification of $4$-cycles in `SimpleGraph.triangularLatticeGraph`: any $4$-cycle of
pairwise distinct vertices $(p_0, p_1, p_2, p_3)$ forms a parallelogram ($p_2 - p_1 = p_3 - p_0$
and $p_3 - p_2 = p_0 - p_1$), and its vertex set equals one of the three canonical unit
diamonds `triangularDiamondNsNeSw`, `triangularDiamondNsNwSe`, or
`triangularDiamondNeSwNwSe`. -/
theorem triangularLatticeGraph_four_cycle_classification {p₀ p₁ p₂ p₃ : ℤ × ℤ}
    (h₀₂ : p₀ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₀₁ : triangularLatticeGraph.Adj p₀ p₁) (h₁₂ : triangularLatticeGraph.Adj p₁ p₂)
    (h₂₃ : triangularLatticeGraph.Adj p₂ p₃) (h₃₀ : triangularLatticeGraph.Adj p₃ p₀) :
    (p₂ - p₁ = p₃ - p₀ ∧ p₃ - p₂ = p₀ - p₁) ∧
      ∃ q : ℤ × ℤ,
        ({p₀, p₁, p₂, p₃} : Finset (ℤ × ℤ)) = triangularDiamondNsNeSw q ∨
        ({p₀, p₁, p₂, p₃} : Finset (ℤ × ℤ)) = triangularDiamondNsNwSe q ∨
        ({p₀, p₁, p₂, p₃} : Finset (ℤ × ℤ)) = triangularDiamondNeSwNwSe q := by
  have adj_norm : ∀ {x y : ℤ × ℤ}, triangularLatticeGraph.Adj x y →
      triangularNorm (y - x) = 1 := by
    intro x y hxy
    rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def] at hxy
    exact hxy
  have hn₁ := adj_norm h₀₁
  have hn₂ := adj_norm h₁₂
  have hn₃ := adj_norm h₂₃
  have hn₄ := adj_norm h₃₀
  have hsum : (p₁ - p₀) + (p₂ - p₁) + (p₃ - p₂) + (p₀ - p₃) = 0 := by ext <;> simp
  have h₁₂ne : (p₁ - p₀) + (p₂ - p₁) ≠ 0 := fun h ↦ h₀₂ (Prod.ext
    (by have hx := congrArg Prod.fst h; simp at hx; omega)
    (by have hy := congrArg Prod.snd h; simp at hy; omega))
  have h₄₁ne : (p₀ - p₃) + (p₁ - p₀) ≠ 0 := fun h ↦ h₁₃ (Prod.ext
    (by have hx := congrArg Prod.fst h; simp at hx; omega)
    (by have hy := congrArg Prod.snd h; simp at hy; omega))
  have hopp := four_steps_opposite hn₁ hn₂ hn₃ hn₄ hsum h₁₂ne h₄₁ne
  have hpara : p₂ - p₁ = p₃ - p₀ ∧ p₃ - p₂ = p₀ - p₁ := by
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · have hx := congrArg Prod.fst hopp.2
      simp only [Prod.fst_sub, Prod.fst_neg] at hx ⊢; omega
    · have hy := congrArg Prod.snd hopp.2
      simp only [Prod.snd_sub, Prod.snd_neg] at hy ⊢; omega
    · have hx := congrArg Prod.fst hopp.1
      simp only [Prod.fst_sub, Prod.fst_neg] at hx ⊢; omega
    · have hy := congrArg Prod.snd hopp.1
      simp only [Prod.snd_sub, Prod.snd_neg] at hy ⊢; omega
  refine ⟨hpara, ?_⟩
  have hp₁ : p₁ = p₀ + (p₁ - p₀) := (add_sub_cancel p₀ p₁).symm
  have hp₃ : p₃ = p₀ + (p₃ - p₀) := (add_sub_cancel p₀ p₃).symm
  have hp₂ : p₂ = p₀ + (p₁ - p₀) + (p₃ - p₀) := by
    ext <;> {
      have hx := congrArg Prod.fst hpara.1
      have hy := congrArg Prod.snd hpara.1
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hy ⊢
      omega
    }
  have hset : ({p₀, p₁, p₂, p₃} : Finset (ℤ × ℤ)) =
      {p₀, p₀ + (p₁ - p₀), p₀ + (p₃ - p₀), p₀ + (p₁ - p₀) + (p₃ - p₀)} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hp₁)
      · exact Or.inr (Or.inr (Or.inr hp₂))
      · exact Or.inr (Or.inr (Or.inl hp₃))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hp₁.symm)
      · exact Or.inr (Or.inr (Or.inr hp₃.symm))
      · exact Or.inr (Or.inr (Or.inl hp₂.symm))
  rw [hset]
  have huw_ne : p₁ - p₀ ≠ p₃ - p₀ := fun h ↦ h₁₃ (Prod.ext
    (by have hx := congrArg Prod.fst h; simp at hx; omega)
    (by have hy := congrArg Prod.snd h; simp at hy; omega))
  exact set_pair_diamond_of_steps hn₁ (hpara.1 ▸ hn₂) huw_ne (hpara.1 ▸ h₁₂ne)

private lemma disjoint_pair_ne {a b c d : ℤ × ℤ}
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d}) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
  ⟨fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
      (by rw [h]; exact Finset.mem_insert_self c {d}),
    fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)),
    fun h ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (by rw [h]; exact Finset.mem_insert_self c {d}),
    fun h ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩

private lemma resplit_pair_branch {R : Finset (ℤ × ℤ)} {a x y z : ℤ × ℤ}
    {P : Finpartition R} (hR : R = {a, x, y, z})
    (hP : IsTriangularDominoTiling R P)
    (hXa_x : P.part a = {a, x}) (hcardP : P.parts.card = 2)
    (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y) (hyz : y ≠ z) :
    P.parts = {{a, x}, {y, z}} ∧ triangularLatticeGraph.Adj y z := by
  have ha_mem : a ∈ R := by rw [hR]; simp
  have hy_mem : y ∈ R := by rw [hR]; simp
  have hXa : P.part a ∈ P.parts := P.part_mem.mpr ha_mem
  have hYy : P.part y ∈ P.parts := P.part_mem.mpr hy_mem
  have hyYy : y ∈ P.part y := P.mem_part_self.mpr hy_mem
  have hYne : P.part y ≠ P.part a := fun h ↦ by
    rw [h, hXa_x, Finset.mem_insert, Finset.mem_singleton] at hyYy
    exact hyYy.elim (fun he ↦ hay he.symm) (fun he ↦ hxy he.symm)
  have hY_disj : Disjoint (P.part y) (P.part a) := P.supIndep.pairwiseDisjoint hYy hXa hYne
  have hYsub : P.part y ⊆ {y, z} := by
    intro w hw
    have hws := P.subset hYy hw
    have hwna : w ∉ P.part a := Finset.disjoint_left.mp hY_disj hw
    rw [hR] at hws
    rw [hXa_x] at hwna
    simp only [Finset.mem_insert, Finset.mem_singleton] at hws hwna ⊢
    rcases hws with h | h | h | h
    · exact absurd (Or.inl h) hwna
    · exact absurd (Or.inr h) hwna
    · exact Or.inl h
    · exact Or.inr h
  have hYeq : P.part y = {y, z} :=
    Finset.eq_of_subset_of_card_le hYsub (by rw [(hP _ hYy).card_eq_two, Finset.card_pair hyz])
  have hparts_eq : P.parts = {{a, x}, {y, z}} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by
      rw [hcardP, Finset.card_pair (fun h ↦ by
        have ha_yz : a ∈ ({y, z} : Finset (ℤ × ℤ)) := h ▸ Finset.mem_insert_self a {x}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_yz
        exact ha_yz.elim hay haz)])).symm
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · have hXa' := hXa; rw [hXa_x] at hXa'; exact hXa'
    · have hYy' := hYy; rw [hYeq] at hYy'; exact hYy'
  exact ⟨hparts_eq, isTriangularDomino_pair_iff.mp (hYeq ▸ hP _ hYy)⟩

/-- Exact classification of $2$-domino re-splits: given two disjoint triangular dominoes
$D_1 = \{a, b\}$ and $D_2 = \{c, d\}$, any triangular domino tiling `P` of $D_1 \cup D_2$
other than $\{D_1, D_2\}$ is either $\{\{a, c\}, \{b, d\}\}$ (valid iff $a \sim c$ and
$b \sim d$) or $\{\{a, d\}, \{b, c\}\}$ (valid iff $a \sim d$ and $b \sim c$), and never both
simultaneously. -/
theorem triangularDomino_resplit_iff {a b c d : ℤ × ℤ}
    (hab : triangularLatticeGraph.Adj a b) (hcd : triangularLatticeGraph.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d})
    {P : Finpartition (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d})}
    (hP : IsTriangularDominoTiling (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) P) :
    (P.parts = {{a, b}, {c, d}}) ∨
      (P.parts = {{a, c}, {b, d}} ∧
        triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d ∧
        ¬ (triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c)) ∨
      (P.parts = {{a, d}, {b, c}} ∧
        triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c ∧
        ¬ (triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d)) := by
  obtain ⟨hac_ne, had_ne, hbc_ne, hbd_ne⟩ := disjoint_pair_ne hdisj
  have hcardR : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab.ne, Finset.card_pair hcd.ne]
  have hcardP : P.parts.card = 2 := by rw [hP.card_parts, hcardR]
  have ha_mem : a ∈ (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) := by simp
  have hXa : P.part a ∈ P.parts := P.part_mem.mpr ha_mem
  have haXa : a ∈ P.part a := P.mem_part_self.mpr ha_mem
  have hXsub : P.part a ⊆ ({a, b} : Finset (ℤ × ℤ)) ∪ {c, d} := P.subset hXa
  rcases hP _ hXa with ⟨u, v, huv, hXeq⟩
  have hXa_pair : ∃ x ∈ ({b, c, d} : Finset (ℤ × ℤ)),
      P.part a = {a, x} ∧ triangularLatticeGraph.Adj a x := by
    have pick_other : ∀ {w : ℤ × ℤ}, w ∈ P.part a →
        P.part a = {a, w} → triangularLatticeGraph.Adj a w →
        ∃ x ∈ ({b, c, d} : Finset (ℤ × ℤ)),
          P.part a = {a, x} ∧ triangularLatticeGraph.Adj a x := by
      intro w hw hEq hadj
      have hws := hXsub hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hws
      rcases hws with (h | h) | (h | h)
      · exact (hadj.ne h.symm).elim
      · exact ⟨b, by simp, h ▸ hEq, h ▸ hadj⟩
      · exact ⟨c, by simp, h ▸ hEq, h ▸ hadj⟩
      · exact ⟨d, by simp, h ▸ hEq, h ▸ hadj⟩
    rw [hXeq, Finset.mem_insert, Finset.mem_singleton] at haXa
    rcases haXa with rfl | rfl
    · exact pick_other (hXeq ▸ by simp) hXeq huv
    · exact pick_other (hXeq ▸ by simp) (hXeq.trans (Finset.pair_comm u a)) huv.symm
  obtain ⟨x, hx_mem, hXa_eq, hx_adj⟩ := hXa_pair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with hxb | hxc | hxd
  · have hU : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = {a, b, c, d} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
        fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
    rw [hxb] at hXa_eq
    exact Or.inl (resplit_pair_branch hU hP hXa_eq hcardP hac_ne had_ne hbc_ne hcd.ne).1
  · have hU : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = {a, c, b, d} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
        fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
    rw [hxc] at hXa_eq hx_adj
    obtain ⟨hp, hbd_adj⟩ :=
      resplit_pair_branch hU hP hXa_eq hcardP hab.ne had_ne hbc_ne.symm hbd_ne
    exact Or.inr (Or.inl ⟨hp, hx_adj, hbd_adj, fun ⟨had, hbc⟩ ↦
      not_all_adj_four ⟨hab, hx_adj, had, hbc, hbd_adj, hcd⟩⟩)
  · have hU : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = {a, d, b, c} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
        fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
    rw [hxd] at hXa_eq hx_adj
    obtain ⟨hp, hbc_adj⟩ :=
      resplit_pair_branch hU hP hXa_eq hcardP hab.ne hac_ne hbd_ne.symm hbc_ne
    exact Or.inr (Or.inr ⟨hp, hx_adj, hbc_adj, fun ⟨hac, hbd⟩ ↦
      not_all_adj_four ⟨hab, hac, hx_adj, hbc_adj, hbd, hcd⟩⟩)

private lemma resplit_exists_aux {R : Finset (ℤ × ℤ)} {x₁ y₁ x₂ y₂ : ℤ × ℤ}
    (hR : R = ({x₁, y₁} : Finset (ℤ × ℤ)) ∪ {x₂, y₂})
    (h₁ : x₁ ≠ x₂) (h₂ : x₁ ≠ y₂) (h₃ : y₁ ≠ x₂) (h₄ : y₁ ≠ y₂) :
    (∃ P : Finpartition R, IsTriangularDominoTiling R P ∧ P.parts = {{x₁, y₁}, {x₂, y₂}}) ↔
      triangularLatticeGraph.Adj x₁ y₁ ∧ triangularLatticeGraph.Adj x₂ y₂ := by
  constructor
  · rintro ⟨P, hP, hparts⟩
    refine ⟨isTriangularDomino_pair_iff.mp (hP _ (hparts ▸ by simp)),
      isTriangularDomino_pair_iff.mp (hP _ (hparts ▸ by simp))⟩
  · rintro ⟨hxy₁, hxy₂⟩
    have hdisj' : Disjoint ({x₁, y₁} : Finset (ℤ × ℤ)) {x₂, y₂} := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
      · exact h₁ rfl
      · exact h₂ rfl
      · exact h₃ rfl
      · exact h₄ rfl
    refine ⟨mkPairFinpartition R {x₁, y₁} {x₂, y₂} ⟨x₁, by simp⟩ ⟨x₂, by simp⟩ hdisj' hR.symm,
      ?_, rfl⟩
    intro D hD
    simp only [mkPairFinpartition, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact isTriangularDomino_pair_iff.mpr hxy₁
    · exact isTriangularDomino_pair_iff.mpr hxy₂

/-- Existence of the first $2$-domino re-split: for disjoint dominoes $\{a, b\}$ and $\{c, d\}$,
a tiling with parts $\{\{a, c\}, \{b, d\}\}$ exists if and only if $a \sim c$ and $b \sim d$. -/
theorem exists_triangularDominoTiling_resplit_left_iff {a b c d : ℤ × ℤ}
    (hab : triangularLatticeGraph.Adj a b) (hcd : triangularLatticeGraph.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d}) :
    (∃ P : Finpartition (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}),
        IsTriangularDominoTiling (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) P ∧
          P.parts = {{a, c}, {b, d}}) ↔
      triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d := by
  obtain ⟨_, had_ne, hbc_ne, _⟩ := disjoint_pair_ne hdisj
  have hR : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = ({a, c} : Finset (ℤ × ℤ)) ∪ {b, d} := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
      fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h]⟩
  exact resplit_exists_aux hR hab.ne had_ne hbc_ne.symm hcd.ne

/-- Existence of the second $2$-domino re-split: for disjoint dominoes $\{a, b\}$ and $\{c, d\}$,
a tiling with parts $\{\{a, d\}, \{b, c\}\}$ exists if and only if $a \sim d$ and $b \sim c$. -/
theorem exists_triangularDominoTiling_resplit_right_iff {a b c d : ℤ × ℤ}
    (hab : triangularLatticeGraph.Adj a b) (hcd : triangularLatticeGraph.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d}) :
    (∃ P : Finpartition (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}),
        IsTriangularDominoTiling (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) P ∧
          P.parts = {{a, d}, {b, c}}) ↔
      triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c := by
  obtain ⟨hac_ne, _, _, hbd_ne⟩ := disjoint_pair_ne hdisj
  have hR : (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = ({a, d} : Finset (ℤ × ℤ)) ∪ {b, c} := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
      fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h]⟩
  exact resplit_exists_aux hR hab.ne hac_ne hbd_ne.symm hcd.ne.symm

private lemma triangularDominoDir_of_adj {u v : ℤ × ℤ} (h : triangularLatticeGraph.Adj u v) :
    (triangularDominoDir {u, v} = .nwSe ↔ (v - u = (1, 1) ∨ v - u = (-1, -1))) ∧
    (triangularDominoDir {u, v} = .ns ↔ (v - u = (0, 1) ∨ v - u = (0, -1))) ∧
    (triangularDominoDir {u, v} = .neSw ↔ (v - u = (1, 0) ∨ v - u = (-1, 0))) := by
  rcases adj_diff_cases h with hd | hd | hd | hd | hd | hd
  · rw [eq_add_of_sub_eq' hd, triangularDominoDir_nwSe]; simp [Prod.ext_iff]
  · rw [eq_add_of_sub_eq' hd, Finset.pair_comm (v + (1, 1)) v, triangularDominoDir_nwSe]
    simp [Prod.ext_iff]
  · rw [eq_add_of_sub_eq' hd, triangularDominoDir_ns]; simp [Prod.ext_iff]
  · rw [eq_add_of_sub_eq' hd, Finset.pair_comm (v + (0, 1)) v, triangularDominoDir_ns]
    simp [Prod.ext_iff]
  · rw [eq_add_of_sub_eq' hd, triangularDominoDir_neSw]; simp [Prod.ext_iff]
  · rw [eq_add_of_sub_eq' hd, Finset.pair_comm (v + (1, 0)) v, triangularDominoDir_neSw]
    simp [Prod.ext_iff]

private lemma eq_or_add_eq_zero_of_pair {x y z : ℤ × ℤ}
    (hx : x = z ∨ x = -z) (hy : y = z ∨ y = -z) : x = y ∨ x + y = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, add_neg_cancel])
  · exact Or.inr (by rw [h, neg_add_cancel])
  · exact Or.inl h.symm

private lemma four_cycle_same_dir_flip {p₀ p₁ p₂ p₃ : ℤ × ℤ}
    (h₀₁ : triangularLatticeGraph.Adj p₀ p₁) (h₂₃ : triangularLatticeGraph.Adj p₂ p₃)
    (h₁₂ : triangularLatticeGraph.Adj p₁ p₂) (h₃₀ : triangularLatticeGraph.Adj p₃ p₀)
    (h₁₃ : p₁ ≠ p₃) (h₀₂ : p₀ ≠ p₂)
    (hpara : p₂ - p₁ = p₃ - p₀ ∧ p₃ - p₂ = p₀ - p₁) :
    triangularDominoDir ({p₀, p₁} : Finset (ℤ × ℤ)) =
        triangularDominoDir ({p₂, p₃} : Finset (ℤ × ℤ)) ∧
      triangularDominoDir ({p₀, p₃} : Finset (ℤ × ℤ)) =
        triangularDominoDir ({p₁, p₂} : Finset (ℤ × ℤ)) ∧
      triangularDominoDir ({p₀, p₁} : Finset (ℤ × ℤ)) ≠
        triangularDominoDir ({p₀, p₃} : Finset (ℤ × ℤ)) := by
  have dir_eq_of_diff : ∀ {u₁ v₁ u₂ v₂ : ℤ × ℤ},
      triangularLatticeGraph.Adj u₁ v₁ → triangularLatticeGraph.Adj u₂ v₂ →
      v₁ - u₁ = v₂ - u₂ →
      triangularDominoDir ({u₁, v₁} : Finset (ℤ × ℤ)) =
        triangularDominoDir ({u₂, v₂} : Finset (ℤ × ℤ)) := by
    intro u₁ v₁ u₂ v₂ ha₁ ha₂ hd
    have h₁ := triangularDominoDir_of_adj ha₁
    have h₂ := triangularDominoDir_of_adj ha₂
    cases hd₁ : triangularDominoDir {u₁, v₁}
    · exact (h₂.1.mpr (hd ▸ h₁.1.mp hd₁)).symm
    · exact (h₂.2.1.mpr (hd ▸ h₁.2.1.mp hd₁)).symm
    · exact (h₂.2.2.mpr (hd ▸ h₁.2.2.mp hd₁)).symm
  have hdiff1 : p₁ - p₀ = p₂ - p₃ := by
    ext <;> {
      have hx := congrArg Prod.fst hpara.2
      have hy := congrArg Prod.snd hpara.2
      simp only [Prod.fst_sub, Prod.snd_sub] at hx hy ⊢
      omega
    }
  have hdir_opp1 : triangularDominoDir ({p₀, p₁} : Finset (ℤ × ℤ)) =
      triangularDominoDir ({p₂, p₃} : Finset (ℤ × ℤ)) := by
    rw [Finset.pair_comm p₂ p₃]
    exact dir_eq_of_diff h₀₁ h₂₃.symm hdiff1
  have hdir_opp2 : triangularDominoDir ({p₀, p₃} : Finset (ℤ × ℤ)) =
      triangularDominoDir ({p₁, p₂} : Finset (ℤ × ℤ)) :=
    dir_eq_of_diff h₃₀.symm h₁₂ hpara.1.symm
  have hdir_ne : triangularDominoDir ({p₀, p₁} : Finset (ℤ × ℤ)) ≠
      triangularDominoDir ({p₀, p₃} : Finset (ℤ × ℤ)) := by
    intro hEq
    have h₁ := triangularDominoDir_of_adj h₀₁
    have h₃ := triangularDominoDir_of_adj h₃₀.symm
    have hcases : p₁ - p₀ = p₃ - p₀ ∨ (p₁ - p₀) + (p₃ - p₀) = 0 := by
      cases hd : triangularDominoDir {p₀, p₁}
      · exact eq_or_add_eq_zero_of_pair (h₁.1.mp hd) (h₃.1.mp (hEq.symm.trans hd))
      · exact eq_or_add_eq_zero_of_pair (h₁.2.1.mp hd) (h₃.2.1.mp (hEq.symm.trans hd))
      · exact eq_or_add_eq_zero_of_pair (h₁.2.2.mp hd) (h₃.2.2.mp (hEq.symm.trans hd))
    rcases hcases with h | h
    · exact h₁₃ (sub_left_inj.mp h)
    · apply h₀₂
      ext <;> {
        have hx := congrArg Prod.fst hpara.1
        have hy := congrArg Prod.snd hpara.1
        have hsx := congrArg Prod.fst h
        have hsy := congrArg Prod.snd h
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.fst_zero, Prod.snd_zero] at hx hy hsx hsy
        omega
      }
  exact ⟨hdir_opp1, hdir_opp2, hdir_ne⟩

/-- Complete diamond-flip classification: whenever two disjoint triangular dominoes
$D_1 = \{a, b\}$ and $D_2 = \{c, d\}$ admit an alternative triangular domino tiling
`P : Finpartition (D₁ ∪ D₂)` with `P.parts ≠ {D₁, D₂}`, the union $D_1 \cup D_2$ is one of the
three canonical $4$-vertex unit diamonds, `P.parts` is the unique re-split $\{\{a, c\}, \{b, d\}\}$
or $\{\{a, d\}, \{b, c\}\}$, both dominoes in $\{D_1, D_2\}$ share a common direction $d_1$, and
both dominoes in `P.parts` share a common direction $d_2 \ne d_1$. -/
theorem triangularDomino_diamond_flip_classification {a b c d : ℤ × ℤ}
    (hab : triangularLatticeGraph.Adj a b) (hcd : triangularLatticeGraph.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d})
    {P : Finpartition (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d})}
    (hP : IsTriangularDominoTiling (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) P)
    (hne : P.parts ≠ {{a, b}, {c, d}}) :
    ((P.parts = {{a, c}, {b, d}} ∧
        triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d ∧
        ¬ (triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c) ∧
        triangularDominoDir {a, b} = triangularDominoDir {c, d} ∧
        triangularDominoDir {a, c} = triangularDominoDir {b, d} ∧
        triangularDominoDir {a, b} ≠ triangularDominoDir {a, c}) ∨
      (P.parts = {{a, d}, {b, c}} ∧
        triangularLatticeGraph.Adj a d ∧ triangularLatticeGraph.Adj b c ∧
        ¬ (triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d) ∧
        triangularDominoDir {a, b} = triangularDominoDir {c, d} ∧
        triangularDominoDir {a, d} = triangularDominoDir {b, c} ∧
        triangularDominoDir {a, b} ≠ triangularDominoDir {a, d})) ∧
      ∃ q : ℤ × ℤ,
        (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = triangularDiamondNsNeSw q ∨
        (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = triangularDiamondNsNwSe q ∨
        (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = triangularDiamondNeSwNwSe q := by
  obtain ⟨hac_ne, had_ne, hbc_ne, hbd_ne⟩ := disjoint_pair_ne hdisj
  rcases triangularDomino_resplit_iff hab hcd hdisj hP with
    h0 | ⟨hparts, hac, hbd, hnot⟩ | ⟨hparts, had, hbc, hnot⟩
  · exact (hne h0).elim
  · obtain ⟨hpara, hdiam⟩ :=
      triangularLatticeGraph_four_cycle_classification had_ne hbc_ne hab hbd hcd.symm hac.symm
    obtain ⟨hd1, hd2, hdne⟩ :=
      four_cycle_same_dir_flip hab hcd.symm hbd hac.symm hbc_ne had_ne hpara
    rw [Finset.pair_comm d c] at hd1
    refine ⟨Or.inl ⟨hparts, hac, hbd, hnot, hd1, hd2, hdne⟩, ?_⟩
    rcases hdiam with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rwa [show (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = {a, b, d, c} by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
        fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩]
  · obtain ⟨hpara, hdiam⟩ :=
      triangularLatticeGraph_four_cycle_classification hac_ne hbd_ne hab hbc hcd had.symm
    obtain ⟨hd1, hd2, hdne⟩ :=
      four_cycle_same_dir_flip hab hcd hbc had.symm hbd_ne hac_ne hpara
    refine ⟨Or.inr ⟨hparts, had, hbc, hnot, hd1, hd2, hdne⟩, ?_⟩
    rcases hdiam with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rwa [show (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) = {a, b, c, d} by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
        fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩]

/-- Non-vacuity witness: the $4$-vertex unit diamond $\{(0, 0), (0, 1), (1, 0), (1, 1)\}$
admits at least two distinct triangular domino tilings (two `.ns` dominoes vs. two `.neSw`
dominoes). -/
instance instNontrivialTriangularDominoTilingDiamond :
    Nontrivial {P : Finpartition ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) //
      IsTriangularDominoTiling ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) P} := by
  let R : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  let D₁ : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}
  let D₂ : Finset (ℤ × ℤ) := {(1, 0), (1, 1)}
  let E₁ : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
  let E₂ : Finset (ℤ × ℤ) := {(0, 1), (1, 1)}
  let P₁ : Finpartition R :=
    mkPairFinpartition R D₁ D₂ (by decide) (by decide) (by decide) (by decide)
  let P₂ : Finpartition R :=
    mkPairFinpartition R E₁ E₂ (by decide) (by decide) (by decide) (by decide)
  have hP₁ : IsTriangularDominoTiling R P₁ := by
    intro D hD
    simp only [P₁, mkPairFinpartition, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  have hP₂ : IsTriangularDominoTiling R P₂ := by
    intro D hD
    simp only [P₂, mkPairFinpartition, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  refine ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun hEq ↦ ?_⟩
  have hmem : D₁ ∈ P₁.parts := Finset.mem_insert_self D₁ {D₂}
  have hPeq : P₁ = P₂ := congrArg Subtype.val hEq
  rw [hPeq] at hmem
  have hfalse : D₁ ∈ P₂.parts → False := by decide
  exact hfalse hmem

/-- Negative witness: the anti-diagonal pair $\{(0, 0), (1, -1)\}$ is not a triangular domino. -/
theorem not_isTriangularDomino_antiDiag :
    ¬ IsTriangularDomino ({(0, 0), (1, -1)} : Finset (ℤ × ℤ)) := by
  rw [isTriangularDomino_pair_iff]
  exact not_triangularLatticeGraph_adj_zero_one_neg_one

/-- Impossibility witness: the two-element anti-diagonal region $\{(0, 0), (1, -1)\}$ admits no
triangular domino tiling. -/
theorem not_isTriangularDominoTiling_antiDiag
    (P : Finpartition ({(0, 0), (1, -1)} : Finset (ℤ × ℤ))) :
    ¬ IsTriangularDominoTiling ({(0, 0), (1, -1)} : Finset (ℤ × ℤ)) P := by
  intro hP
  have hcard : P.parts.card = 1 := by
    rw [hP.card_parts]
    decide
  obtain ⟨D, hDeq⟩ := Finset.card_eq_one.mp hcard
  have hDmem : D ∈ P.parts := hDeq ▸ Finset.mem_singleton_self D
  have hR : D = {(0, 0), (1, -1)} := by
    have hbi := P.biUnion_parts
    rw [hDeq, Finset.singleton_biUnion, id_eq] at hbi
    exact hbi
  exact not_isTriangularDomino_antiDiag (hR ▸ hP D hDmem)

end Combinatorics.Grid

end DiamondFlipClassificationAndWitnesses
