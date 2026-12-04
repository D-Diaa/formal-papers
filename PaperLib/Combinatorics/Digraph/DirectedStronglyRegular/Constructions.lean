module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Constructions of Directed Strongly Regular Graphs

This module develops three foundational constructions and structural properties of directed
strongly regular graphs (DSRGs) on arbitrary finite vertex types, proved under standard Lean
axioms:

1. **(Co)clique extensions**:
   - `PaperLib.Digraph.cocliqueExt D m` replaces each vertex by an independent set of size `m`.
     When `D` is a `(v, k, t, l, μ)`-DSRG with `t = μ`, `cocliqueExt D m` is an
     `(m * v, m * k, m * t, m * l, m * μ)`-DSRG (`PaperLib.Digraph.IsDSRGWith.cocliqueExt`).
   - `PaperLib.Digraph.cliqueExt D m` replaces each vertex by a bidirected clique of size `m`.
     When `D` is a `(v, k, t, l, μ)`-DSRG with `t = l + 1`, `cliqueExt D m` is an
     `(m * v, m * (k + 1) - 1, m * (t + 1) - 1, m * (l + 2) - 2, m * μ)`-DSRG
     (`PaperLib.Digraph.IsDSRGWith.cliqueExt`).
   Both operations preserve looplessness, commute with reversal, and preserve vertex-transitivity.
2. **Olmez--Song constructions and Duval's dihedral specialization**:
   - Given a partition system `P : X → Finset (Finset X)` satisfying
     `PaperLib.Digraph.IsOlmezSongPartition P s b` on a finite set `X` of cardinality `s * b + 1`,
     the canonical vertex type `PaperLib.Digraph.OlmezSongVertex P` supports two DSRGs:
     - `PaperLib.Digraph.olmezSongFirst P` with parameters `((s * b + 1) * s, b * s, b, b - 1, b)`,
     - `PaperLib.Digraph.olmezSongSecond P` with parameters
       `((s * b + 1) * s, b * s + s - 1, b + s - 1, b + s - 2, b + 1)`.
   - Both are vertex-transitive whenever a transitive group action on `X` preserves `P` and each
     point stabilizer acts transitively on `P x`.
   - For `s = 2`, `PaperLib.Digraph.duvalPartition A` on `ZMod (2 * b + 1)` yields
     vertex-transitive Olmez--Song DSRGs under `DihedralGroup (2 * b + 1)`, with
     `olmezSongFirst (duvalPartition A)` explicitly isomorphic to a Cayley digraph on
     `DihedralGroup (2 * b + 1)`.
3. **In- and out-equivalent vertices**:
   - In any `(v, k, t, l, μ)`-DSRG, the existence of two distinct vertices with identical
     out-neighborhoods (`Digraph.SameOutNeighbor`) or identical in-neighborhoods
     (`Digraph.SameInNeighbor`) forces `t = μ`.
   - In `PaperLib.Digraph.olmezSongFirst P`, two vertices share the same out-neighborhood if and
     only if they have the same base point in `X`, so every out-equivalence class has cardinality
     `s`.

## Main definitions

- `PaperLib.Digraph.cocliqueExt`, `PaperLib.Digraph.cliqueExt`: `m`-coclique and `m`-clique
  extensions of a digraph.
- `PaperLib.Digraph.IsOlmezSongPartition`, `PaperLib.Digraph.OlmezSongVertex`,
  `PaperLib.Digraph.olmezSongFirst`, `PaperLib.Digraph.olmezSongSecond`: Olmez--Song partition
  systems and their first and second DSRG constructions.
- `PaperLib.Digraph.dihedralZModAction`, `PaperLib.Digraph.duvalPartition`,
  `PaperLib.Digraph.duvalCayleySet`, `PaperLib.Digraph.olmezSongFirstDuvalIsoCayley`: Duval's
  `s = 2` dihedral specialization and its Cayley digraph isomorphism.

## Main results

- `PaperLib.Digraph.IsDSRGWith.cocliqueExt`, `PaperLib.Digraph.IsProperDSRGWith.cocliqueExt`,
  `PaperLib.Digraph.IsDSRGWith.cliqueExt`, `PaperLib.Digraph.IsProperDSRGWith.cliqueExt`:
  DSRG parameter theorems for coclique and clique extensions.
- `PaperLib.Digraph.isDSRGWith_olmezSongFirst`, `PaperLib.Digraph.isProperDSRGWith_olmezSongFirst`,
  `PaperLib.Digraph.isDSRGWith_olmezSongSecond`,
  `PaperLib.Digraph.isProperDSRGWith_olmezSongSecond`,
  `PaperLib.Digraph.isVertexTransitive_olmezSongFirst`,
  `PaperLib.Digraph.isVertexTransitive_olmezSongSecond`: DSRG parameters and vertex-transitivity
  of Olmez--Song digraphs.
- `PaperLib.Digraph.isOlmezSongPartition_duvalPartition`,
  `PaperLib.Digraph.isVertexTransitive_olmezSongFirst_duval`,
  `PaperLib.Digraph.isVertexTransitive_olmezSongSecond_duval`: Duval's dihedral specialization.
- `PaperLib.Digraph.IsDSRGWith.t_eq_mu_of_sameOutNeighbor`,
  `PaperLib.Digraph.IsDSRGWith.t_eq_mu_of_sameInNeighbor`,
  `PaperLib.Digraph.sameOutNeighbor_olmezSongFirst_iff`,
  `PaperLib.Digraph.ncard_outEquivClass_olmezSongFirst`: in- and out-equivalent vertices in DSRGs.

## References

- A. M. Duval, *A directed graph version of strongly regular graphs*, J. Combin. Theory Ser. A
  **47** (1988), 71–100, doi:10.1016/0097-3165(88)90043-x.
- A. E. Brouwer, O. Olmez, and S. Y. Song, *Directed strongly regular graphs from 1 1/2-designs*,
  European J. Combin. **33** (2012), 1174–1177, doi:10.1016/j.ejc.2012.01.011.
- A. M. Duval and D. Iourinski, *Semidirect product constructions of directed strongly regular
  graphs*, J. Combin. Theory Ser. A **104** (2003), 157–167,
  doi:10.1016/s0097-3165(03)00141-9.
- S. A. Hobart and T. Justin Shaw, *A Note on A Family of Directed Strongly Regular Graphs*,
  European J. Combin. **20** (1999), 819–820, doi:10.1006/eujc.1999.0336.
- F. Fiedler, M. Klin, and M. H. Muzychuk, *Small vertex-transitive directed strongly regular
  graphs*, Discrete Math. **255** (2002), 87–115, doi:10.1016/s0012-365x(01)00391-0.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

/-! ### 1. (Co)clique Extensions -/

section CocliqueAndCliqueExt

variable {V : Type*}

/-- The `m`-coclique extension of a digraph `D`, obtained by replacing each vertex with an
independent set of `m` vertices. -/
@[expose] def cocliqueExt (D : _root_.Digraph V) (m : ℕ) : _root_.Digraph (V × Fin m) where
  Adj p q := D.Adj p.1 q.1

/-- Definitional unfolding of `PaperLib.Digraph.cocliqueExt`. -/
lemma cocliqueExt_def (D : _root_.Digraph V) (m : ℕ) :
    cocliqueExt D m = ⟨fun p q ↦ D.Adj p.1 q.1⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.cocliqueExt`. -/
@[simp, grind =] theorem cocliqueExt_adj (D : _root_.Digraph V) (m : ℕ) (p q : V × Fin m) :
    (cocliqueExt D m).Adj p q ↔ D.Adj p.1 q.1 := .rfl

/-- The coclique extension of a loopless digraph is loopless. -/
theorem isLoopless_cocliqueExt {D : _root_.Digraph V} (h : D.IsLoopless) (m : ℕ) :
    (cocliqueExt D m).IsLoopless := fun p ↦ h p.1

/-- Arc reversal commutes with coclique extension. -/
@[simp] theorem reverse_cocliqueExt (D : _root_.Digraph V) (m : ℕ) :
    (cocliqueExt D m).reverse = cocliqueExt D.reverse m := by
  ext p q; rfl

/-- Coclique extension preserves vertex-transitivity. -/
theorem isVertexTransitive_cocliqueExt {D : _root_.Digraph V} (h : D.IsVertexTransitive) (m : ℕ) :
    (cocliqueExt D m).IsVertexTransitive := by
  intro p q
  obtain ⟨φ, hφ⟩ := h p.1 q.1
  refine ⟨⟨φ.toEquiv.prodCongr (Equiv.swap p.2 q.2), fun {a b} ↦ ?_⟩, ?_⟩
  · simp [φ.map_rel_iff]
  · ext
    · simpa using hφ
    · simp

/-- Out-neighborhood of a vertex in `cocliqueExt D m`. -/
theorem outNeighborSet_cocliqueExt (D : _root_.Digraph V) (m : ℕ) (p : V × Fin m) :
    (cocliqueExt D m).outNeighborSet p = D.outNeighborSet p.1 ×ˢ Set.univ := by
  ext q; simp

/-- In-neighborhood of a vertex in `cocliqueExt D m`. -/
theorem inNeighborSet_cocliqueExt (D : _root_.Digraph V) (m : ℕ) (p : V × Fin m) :
    (cocliqueExt D m).inNeighborSet p = D.inNeighborSet p.1 ×ˢ Set.univ := by
  ext q; simp

/-- **Coclique extension of a DSRG**: if `D` is a `(v, k, t, l, μ)`-DSRG with `t = μ`,
then `cocliqueExt D m` is an `(m * v, m * k, m * t, m * l, m * μ)`-DSRG. -/
theorem IsDSRGWith.cocliqueExt [Fintype V] {D : _root_.Digraph V} {v k t l μ m : ℕ}
    (h : IsDSRGWith D v k t l μ) (htμ : t = μ) :
    IsDSRGWith (PaperLib.Digraph.cocliqueExt D m) (m * v) (m * k) (m * t) (m * l) (m * μ) := by
  have hcard : Fintype.card (V × Fin m) = m * v := by
    rw [Fintype.card_prod, Fintype.card_fin, h.card_eq, mul_comm]
  have hprod_univ : ∀ S : Set V, (S ×ˢ (Set.univ : Set (Fin m))).ncard = m * S.ncard := by
    intro S
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]
  have hreg : (PaperLib.Digraph.cocliqueExt D m).IsRegularOfDegree (m * k) := fun p ↦ by
    constructor
    · rw [outDegree_eq_ncard, outNeighborSet_cocliqueExt, hprod_univ,
        h.ncard_outNeighborSet_eq]
    · rw [inDegree_eq_ncard, inNeighborSet_cocliqueExt, hprod_univ,
        h.ncard_inNeighborSet_eq]
  have hinter : ∀ p q : V × Fin m,
      ((PaperLib.Digraph.cocliqueExt D m).outNeighborSet p ∩
          (PaperLib.Digraph.cocliqueExt D m).inNeighborSet q).ncard =
        m * (D.outNeighborSet p.1 ∩ D.inNeighborSet q.1).ncard := fun p q ↦ by
    rw [outNeighborSet_cocliqueExt, inNeighborSet_cocliqueExt, Set.prod_inter_prod,
      Set.inter_univ, hprod_univ]
  refine ⟨hcard, isLoopless_cocliqueExt h.isLoopless m, hreg, fun p ↦ ?_, fun p q _ hadj ↦ ?_,
    fun p q _ hna ↦ ?_⟩
  · rw [hinter, h.ncard_inter_self]
  · rw [hinter, h.ncard_inter_of_adj hadj]
  · rw [hinter]
    by_cases h1 : p.1 = q.1
    · rw [h1, h.ncard_inter_self, htμ]
    · rw [h.ncard_inter_of_not_adj h1 hna]

/-- Coclique extension of a proper DSRG with `t = μ` and `0 < m` is proper. -/
theorem IsProperDSRGWith.cocliqueExt [Fintype V] {D : _root_.Digraph V} {v k t l μ m : ℕ}
    (h : IsProperDSRGWith D v k t l μ) (htμ : t = μ) (hm : 0 < m) :
    IsProperDSRGWith (PaperLib.Digraph.cocliqueExt D m) (m * v) (m * k) (m * t) (m * l) (m * μ) :=
  ⟨h.isDSRGWith.cocliqueExt htμ, Nat.mul_pos hm h.t_pos, Nat.mul_lt_mul_of_pos_left h.t_lt_k hm⟩

/-- The `m`-clique extension of a digraph `D`, obtained by replacing each vertex with a bidirected
clique of `m` vertices. -/
@[expose] def cliqueExt (D : _root_.Digraph V) (m : ℕ) : _root_.Digraph (V × Fin m) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ D.Adj p.1 q.1

/-- Definitional unfolding of `PaperLib.Digraph.cliqueExt`. -/
lemma cliqueExt_def (D : _root_.Digraph V) (m : ℕ) :
    cliqueExt D m = ⟨fun p q ↦ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ D.Adj p.1 q.1⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.cliqueExt`. -/
@[simp, grind =] theorem cliqueExt_adj (D : _root_.Digraph V) (m : ℕ) (p q : V × Fin m) :
    (cliqueExt D m).Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ D.Adj p.1 q.1 := .rfl

/-- The clique extension of a loopless digraph is loopless. -/
theorem isLoopless_cliqueExt {D : _root_.Digraph V} (h : D.IsLoopless) (m : ℕ) :
    (cliqueExt D m).IsLoopless := by
  rintro p (⟨_, hne⟩ | hadj)
  · exact hne rfl
  · exact h p.1 hadj

/-- Arc reversal commutes with clique extension. -/
@[simp] theorem reverse_cliqueExt (D : _root_.Digraph V) (m : ℕ) :
    (cliqueExt D m).reverse = cliqueExt D.reverse m := by
  ext p q
  simp only [reverse_adj, cliqueExt_adj, eq_comm, ne_comm]

/-- Clique extension preserves vertex-transitivity. -/
theorem isVertexTransitive_cliqueExt {D : _root_.Digraph V} (h : D.IsVertexTransitive) (m : ℕ) :
    (cliqueExt D m).IsVertexTransitive := by
  intro p q
  obtain ⟨φ, hφ⟩ := h p.1 q.1
  refine ⟨⟨φ.toEquiv.prodCongr (Equiv.swap p.2 q.2), fun {a b} ↦ ?_⟩, ?_⟩
  · simp [φ.map_rel_iff]
  · ext
    · simpa using hφ
    · simp

/-- Out-neighborhood decomposition of a vertex in `cliqueExt D m`. -/
theorem outNeighborSet_cliqueExt (D : _root_.Digraph V) (m : ℕ) (p : V × Fin m) :
    (cliqueExt D m).outNeighborSet p =
      (D.outNeighborSet p.1 ×ˢ Set.univ) ∪ ({p.1} ×ˢ {p.2}ᶜ) := by
  ext q
  simp [eq_comm, or_comm]

/-- In-neighborhood decomposition of a vertex in `cliqueExt D m`. -/
theorem inNeighborSet_cliqueExt (D : _root_.Digraph V) (m : ℕ) (p : V × Fin m) :
    (cliqueExt D m).inNeighborSet p =
      (D.inNeighborSet p.1 ×ˢ Set.univ) ∪ ({p.1} ×ˢ {p.2}ᶜ) := by
  ext q
  simp [or_comm]

/-- **Clique extension of a DSRG**: if `D` is a `(v, k, t, l, μ)`-DSRG with `t = l + 1`, then
`cliqueExt D m` is an `(m * v, m * (k + 1) - 1, m * (t + 1) - 1, m * (l + 2) - 2, m * μ)`-DSRG. -/
theorem IsDSRGWith.cliqueExt [Fintype V] {D : _root_.Digraph V} {v k t l μ m : ℕ}
    (h : IsDSRGWith D v k t l μ) (htl : t = l + 1) :
    IsDSRGWith (PaperLib.Digraph.cliqueExt D m) (m * v) (m * (k + 1) - 1) (m * (t + 1) - 1)
      (m * (l + 2) - 2) (m * μ) := by
  have hcard : Fintype.card (V × Fin m) = m * v := by
    rw [Fintype.card_prod, Fintype.card_fin, h.card_eq, mul_comm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨hcard, isLoopless_cliqueExt h.isLoopless 0, fun p ↦ Fin.elim0 p.2,
      fun p ↦ Fin.elim0 p.2, fun p ↦ Fin.elim0 p.2, fun p ↦ Fin.elim0 p.2⟩
  have hprod_univ : ∀ S : Set V, (S ×ˢ (Set.univ : Set (Fin m))).ncard = m * S.ncard := fun S ↦ by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]
  have hcompl_sing : ∀ i : Fin m, ({i}ᶜ : Set (Fin m)).ncard = m - 1 := fun i ↦ by
    have hsum := Set.ncard_add_ncard_compl ({i} : Set (Fin m))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hcompl_pair : ∀ i j : Fin m, i ≠ j → ({i, j}ᶜ : Set (Fin m)).ncard = m - 2 :=
    fun i j hij ↦ by
      have hsum := Set.ncard_add_ncard_compl ({i, j} : Set (Fin m))
      rw [Set.ncard_pair hij, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
      omega
  have hreg : (PaperLib.Digraph.cliqueExt D m).IsRegularOfDegree (m * (k + 1) - 1) := fun p ↦ by
    have hout : (PaperLib.Digraph.cliqueExt D m).outDegree p = m * (k + 1) - 1 := by
      rw [outDegree_eq_ncard, outNeighborSet_cliqueExt]
      have hdisj : Disjoint (D.outNeighborSet p.1 ×ˢ (Set.univ : Set (Fin m)))
          ({p.1} ×ˢ {p.2}ᶜ) := Set.disjoint_left.mpr fun q hq1 hq2 ↦
        h.isLoopless.not_adj_self p.1 (hq2.1 ▸ hq1.1)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hprod_univ,
        h.ncard_outNeighborSet_eq, Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_sing,
        mul_add, mul_one]
      omega
    have hin : (PaperLib.Digraph.cliqueExt D m).inDegree p = m * (k + 1) - 1 := by
      rw [inDegree_eq_ncard, inNeighborSet_cliqueExt]
      have hdisj : Disjoint (D.inNeighborSet p.1 ×ˢ (Set.univ : Set (Fin m)))
          ({p.1} ×ˢ {p.2}ᶜ) := Set.disjoint_left.mpr fun q hq1 hq2 ↦
        h.isLoopless.not_adj_self p.1 (hq2.1 ▸ hq1.1)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hprod_univ,
        h.ncard_inNeighborSet_eq, Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_sing,
        mul_add, mul_one]
      omega
    exact ⟨hout, hin⟩
  refine ⟨hcard, isLoopless_cliqueExt h.isLoopless m, hreg, fun p ↦ ?_, fun p q _ hadj ↦ ?_,
    fun p q hne hna ↦ ?_⟩
  · have hset : (PaperLib.Digraph.cliqueExt D m).outNeighborSet p ∩
          (PaperLib.Digraph.cliqueExt D m).inNeighborSet p =
        ((D.outNeighborSet p.1 ∩ D.inNeighborSet p.1) ×ˢ Set.univ) ∪ ({p.1} ×ˢ {p.2}ᶜ) := by
      ext r; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
        cliqueExt_adj, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨(⟨h1, h2⟩ | h1), (⟨_, _⟩ | h3)⟩
        · exact .inr ⟨h1.symm, fun heq ↦ h2 heq.symm⟩
        · exact absurd (h1.symm ▸ h3) (h.isLoopless.not_adj_self p.1)
        · exact absurd (‹r.1 = p.1› ▸ h1) (h.isLoopless.not_adj_self p.1)
        · exact .inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨.inr h1, .inr h2⟩
        · exact ⟨.inl ⟨h1.symm, fun heq ↦ h2 heq.symm⟩, .inl ⟨h1, h2⟩⟩
    have hdisj : Disjoint ((D.outNeighborSet p.1 ∩ D.inNeighborSet p.1) ×ˢ
        (Set.univ : Set (Fin m))) ({p.1} ×ˢ {p.2}ᶜ) :=
      Set.disjoint_left.mpr fun r hr1 hr2 ↦ h.isLoopless.not_adj_self p.1 (hr2.1 ▸ hr1.1.1)
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hprod_univ,
      h.ncard_inter_self, Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_sing,
      mul_add, mul_one]
    omega
  · rcases hadj with ⟨h1, h2⟩ | hadj1
    · have hm2 : 2 ≤ m := by
        have hlt : 1 < Fintype.card (Fin m) := Fintype.one_lt_card_iff.mpr ⟨p.2, q.2, h2⟩
        rw [Fintype.card_fin] at hlt
        omega
      have hset : (PaperLib.Digraph.cliqueExt D m).outNeighborSet p ∩
            (PaperLib.Digraph.cliqueExt D m).inNeighborSet q =
          ((D.outNeighborSet p.1 ∩ D.inNeighborSet p.1) ×ˢ Set.univ) ∪
            ({p.1} ×ˢ {p.2, q.2}ᶜ) := by
        ext r; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
          cliqueExt_adj, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
        constructor
        · rintro ⟨(⟨hp1, hp2⟩ | hp1), (⟨hq1, hq2⟩ | hq1)⟩
          · exact .inr ⟨hp1.symm, fun heq ↦ hp2 heq.symm, hq2⟩
          · have : D.Adj p.1 p.1 := by rw [← hp1] at hq1; rwa [← h1] at hq1
            exact absurd this (h.isLoopless.not_adj_self p.1)
          · have : D.Adj p.1 p.1 := by rw [hq1, ← h1] at hp1; exact hp1
            exact absurd this (h.isLoopless.not_adj_self p.1)
          · exact .inl ⟨hp1, h1 ▸ hq1⟩
        · rintro (⟨h1', h2'⟩ | ⟨hr1, hrp, hrq⟩)
          · exact ⟨.inr h1', .inr (h1 ▸ h2')⟩
          · exact ⟨.inl ⟨hr1.symm, fun heq ↦ hrp heq.symm⟩, .inl ⟨hr1.trans h1, hrq⟩⟩
      have hdisj : Disjoint ((D.outNeighborSet p.1 ∩ D.inNeighborSet p.1) ×ˢ
          (Set.univ : Set (Fin m))) ({p.1} ×ˢ {p.2, q.2}ᶜ) :=
        Set.disjoint_left.mpr fun r hr1 hr2 ↦ h.isLoopless.not_adj_self p.1 (hr2.1 ▸ hr1.1.1)
      rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hprod_univ,
        h.ncard_inter_self, Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_pair p.2 q.2 h2,
        htl, mul_add, mul_add]
      omega
    · have hpq1 : p.1 ≠ q.1 := h.isLoopless.ne_of_adj hadj1
      have hset : (PaperLib.Digraph.cliqueExt D m).outNeighborSet p ∩
            (PaperLib.Digraph.cliqueExt D m).inNeighborSet q =
          (((D.outNeighborSet p.1 ∩ D.inNeighborSet q.1) ×ˢ Set.univ) ∪ ({p.1} ×ˢ {p.2}ᶜ)) ∪
            ({q.1} ×ˢ {q.2}ᶜ) := by
        ext r; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
          cliqueExt_adj, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_singleton_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨(⟨hp1, hp2⟩ | hp1), (⟨hq1, hq2⟩ | hq1)⟩
          · exact absurd (hp1.trans hq1) hpq1
          · exact .inl (.inr ⟨hp1.symm, fun heq ↦ hp2 heq.symm⟩)
          · exact .inr ⟨hq1, hq2⟩
          · exact .inl (.inl ⟨hp1, hq1⟩)
        · rintro ((⟨h1', h2'⟩ | ⟨hr1, hrp⟩) | ⟨hr1, hrq⟩)
          · exact ⟨.inr h1', .inr h2'⟩
          · exact ⟨.inl ⟨hr1.symm, fun heq ↦ hrp heq.symm⟩, .inr (hr1.symm ▸ hadj1)⟩
          · exact ⟨.inr (hr1.symm ▸ hadj1), .inl ⟨hr1, hrq⟩⟩
      have hdisj1 : Disjoint ((D.outNeighborSet p.1 ∩ D.inNeighborSet q.1) ×ˢ
          (Set.univ : Set (Fin m))) ({p.1} ×ˢ {p.2}ᶜ) :=
        Set.disjoint_left.mpr fun r hr1 hr2 ↦ h.isLoopless.not_adj_self p.1 (hr2.1 ▸ hr1.1.1)
      have hdisj2 : Disjoint (((D.outNeighborSet p.1 ∩ D.inNeighborSet q.1) ×ˢ
          (Set.univ : Set (Fin m))) ∪ ({p.1} ×ˢ {p.2}ᶜ)) ({q.1} ×ˢ {q.2}ᶜ) := by
        refine Set.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
        rcases hr1 with hr1 | hr1
        · exact h.isLoopless.not_adj_self q.1 (hr2.1 ▸ hr1.1.2)
        · exact hpq1 (hr1.1.symm.trans hr2.1)
      rw [hset, Set.ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _), hprod_univ,
        h.ncard_inter_of_adj hadj1, Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_sing,
        Set.ncard_prod, Set.ncard_singleton, one_mul, hcompl_sing, mul_add]
      omega
  · have hpq1 : p.1 ≠ q.1 := by
      intro h1; apply hna; left
      exact ⟨h1, fun h2 ↦ hne (Prod.ext h1 h2)⟩
    have hna1 : ¬ D.Adj p.1 q.1 := fun hadj ↦ hna (.inr hadj)
    have hset : (PaperLib.Digraph.cliqueExt D m).outNeighborSet p ∩
          (PaperLib.Digraph.cliqueExt D m).inNeighborSet q =
        (D.outNeighborSet p.1 ∩ D.inNeighborSet q.1) ×ˢ Set.univ := by
      ext r; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
        cliqueExt_adj, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨(⟨hp1, _⟩ | hp1), (⟨hq1, _⟩ | hq1)⟩
        · exact absurd (hp1.trans hq1) hpq1
        · exact absurd (hp1 ▸ hq1) hna1
        · exact absurd (hq1 ▸ hp1) hna1
        · exact ⟨hp1, hq1⟩
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, .inr h2⟩
    rw [hset, hprod_univ, h.ncard_inter_of_not_adj hpq1 hna1]

/-- Clique extension of a proper DSRG with `t = l + 1` and `0 < m` is proper. -/
theorem IsProperDSRGWith.cliqueExt [Fintype V] {D : _root_.Digraph V} {v k t l μ m : ℕ}
    (h : IsProperDSRGWith D v k t l μ) (htl : t = l + 1) (hm : 0 < m) :
    IsProperDSRGWith (PaperLib.Digraph.cliqueExt D m) (m * v) (m * (k + 1) - 1) (m * (t + 1) - 1)
      (m * (l + 2) - 2) (m * μ) := by
  have _ht := h.t_pos; have htk := h.t_lt_k
  have hm2 : 2 ≤ m * (t + 1) := by nlinarith
  have hlt : m * (t + 1) < m * (k + 1) := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right htk 1) hm
  exact ⟨h.isDSRGWith.cliqueExt htl, by omega, by omega⟩

end CocliqueAndCliqueExt

/-! ### 2. Olmez--Song Constructions -/

section OlmezSong

/-- An Olmez--Song partition system on a finite set `X` with parameters `(s, b)`:
`|X| = s * b + 1`, and for each `x : X`, `P x` partitions `Finset.univ.erase x` into `s`
pairwise disjoint blocks each of cardinality `b`. -/
@[expose] def IsOlmezSongPartition {X : Type*} [Fintype X] [DecidableEq X]
    (P : X → Finset (Finset X)) (s b : ℕ) : Prop :=
  Fintype.card X = s * b + 1 ∧
    ∀ x : X,
      (P x).card = s ∧
      (∀ B ∈ P x, B.card = b) ∧
      (P x : Set (Finset X)).PairwiseDisjoint id ∧
      (P x).biUnion id = Finset.univ.erase x

/-- Definitional unfolding of `PaperLib.Digraph.IsOlmezSongPartition`. -/
lemma isOlmezSongPartition_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : X → Finset (Finset X)) (s b : ℕ) :
    IsOlmezSongPartition P s b =
      (Fintype.card X = s * b + 1 ∧
        ∀ x : X,
          (P x).card = s ∧
          (∀ B ∈ P x, B.card = b) ∧
          (P x : Set (Finset X)).PairwiseDisjoint id ∧
          (P x).biUnion id = Finset.univ.erase x) := rfl

/-- Characterization of `PaperLib.Digraph.IsOlmezSongPartition`. -/
theorem isOlmezSongPartition_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → Finset (Finset X)} {s b : ℕ} :
    IsOlmezSongPartition P s b ↔
      Fintype.card X = s * b + 1 ∧
        ∀ x : X,
          (P x).card = s ∧
          (∀ B ∈ P x, B.card = b) ∧
          (P x : Set (Finset X)).PairwiseDisjoint id ∧
          (P x).biUnion id = Finset.univ.erase x := .rfl

/-- Canonical vertex type `{(x, B) | x ∈ X, B ∈ P x}` for the Olmez--Song constructions. -/
abbrev OlmezSongVertex {X : Type*} (P : X → Finset (Finset X)) : Type _ :=
  Σ x : X, {B : Finset X // B ∈ P x}

/-- Extensionality for `OlmezSongVertex P`: two vertices are equal if they share the same base
point and block. -/
theorem olmezSongVertex_ext {X : Type*} {P : X → Finset (Finset X)} {p q : OlmezSongVertex P}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨x, B, hB⟩; rcases q with ⟨y, C, hC⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

section PartitionAPI

variable {X : Type*} [Fintype X] [DecidableEq X] {P : X → Finset (Finset X)} {s b : ℕ}

/-- Cardinality of the ground set in an Olmez--Song partition system. -/
theorem IsOlmezSongPartition.card_ground (h : IsOlmezSongPartition P s b) :
    Fintype.card X = s * b + 1 := h.1

/-- Number of blocks at each point `x` in an Olmez--Song partition system. -/
theorem IsOlmezSongPartition.card_blocks (h : IsOlmezSongPartition P s b) (x : X) :
    (P x).card = s := (h.2 x).1

/-- Size of each block in an Olmez--Song partition system. -/
theorem IsOlmezSongPartition.card_block (h : IsOlmezSongPartition P s b) {x : X} {B : Finset X}
    (hB : B ∈ P x) : B.card = b := (h.2 x).2.1 B hB

/-- Distinct blocks at `x` are disjoint. -/
theorem IsOlmezSongPartition.pairwiseDisjoint (h : IsOlmezSongPartition P s b) (x : X) :
    (P x : Set (Finset X)).PairwiseDisjoint id := (h.2 x).2.2.1

/-- The blocks at `x` cover `Finset.univ.erase x`. -/
theorem IsOlmezSongPartition.biUnion_eq (h : IsOlmezSongPartition P s b) (x : X) :
    (P x).biUnion id = Finset.univ.erase x := (h.2 x).2.2.2

/-- A point `x` never belongs to any block of `P x`. -/
theorem IsOlmezSongPartition.not_mem_block (h : IsOlmezSongPartition P s b) {x : X} {B : Finset X}
    (hB : B ∈ P x) : x ∉ B := by
  intro hx
  have hmem : x ∈ (P x).biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
  rw [h.biUnion_eq x] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- Every `x ≠ y` belongs to a unique block `C ∈ P y`. -/
theorem IsOlmezSongPartition.existsUnique_block_mem (h : IsOlmezSongPartition P s b) {x y : X}
    (hxy : x ≠ y) : ∃! C : {B : Finset X // B ∈ P y}, x ∈ C.1 := by
  have hmem : x ∈ (P y).biUnion id := by
    rw [h.biUnion_eq y]; exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
  obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨⟨C, hC⟩, hxC, ?_⟩
  rintro ⟨C', hC'⟩ hxC'
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint y hC' hC hne) hxC' hxC

/-- Cardinality of `OlmezSongVertex P` is `(s * b + 1) * s`. -/
theorem IsOlmezSongPartition.card_vertex (h : IsOlmezSongPartition P s b) :
    Fintype.card (OlmezSongVertex P) = (s * b + 1) * s := by
  simp only [Fintype.card_sigma, Fintype.card_coe, h.card_blocks, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, h.card_ground]

end PartitionAPI

/-- The first Olmez--Song digraph on `OlmezSongVertex P`: `(x, B) → (y, C)` iff `x ∈ C`. -/
@[expose] def olmezSongFirst {X : Type*} (P : X → Finset (Finset X)) :
    _root_.Digraph (OlmezSongVertex P) where
  Adj p q := p.1 ∈ q.2.1

/-- Definitional unfolding of `PaperLib.Digraph.olmezSongFirst`. -/
lemma olmezSongFirst_def {X : Type*} (P : X → Finset (Finset X)) :
    olmezSongFirst P = ⟨fun p q ↦ p.1 ∈ q.2.1⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.olmezSongFirst`. -/
@[simp, grind =] theorem olmezSongFirst_adj {X : Type*} (P : X → Finset (Finset X))
    (p q : OlmezSongVertex P) : (olmezSongFirst P).Adj p q ↔ p.1 ∈ q.2.1 := .rfl

/-- The second Olmez--Song digraph on `OlmezSongVertex P`:
`(x, B) → (y, C)` iff `x ∈ C` or (`x = y` and `B ≠ C`). -/
@[expose] def olmezSongSecond {X : Type*} (P : X → Finset (Finset X)) :
    _root_.Digraph (OlmezSongVertex P) where
  Adj p q := p.1 ∈ q.2.1 ∨ (p.1 = q.1 ∧ p.2.1 ≠ q.2.1)

/-- Definitional unfolding of `PaperLib.Digraph.olmezSongSecond`. -/
lemma olmezSongSecond_def {X : Type*} (P : X → Finset (Finset X)) :
    olmezSongSecond P = ⟨fun p q ↦ p.1 ∈ q.2.1 ∨ (p.1 = q.1 ∧ p.2.1 ≠ q.2.1)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.olmezSongSecond`. -/
@[simp, grind =] theorem olmezSongSecond_adj {X : Type*} (P : X → Finset (Finset X))
    (p q : OlmezSongVertex P) :
    (olmezSongSecond P).Adj p q ↔ p.1 ∈ q.2.1 ∨ (p.1 = q.1 ∧ p.2.1 ≠ q.2.1) := .rfl

section OlmezSongDSRG

variable {X : Type*} [Fintype X] [DecidableEq X] {P : X → Finset (Finset X)} {s b : ℕ}

private lemma ncard_olmezSongFirst_walks (h : IsOlmezSongPartition P s b)
    (p q : OlmezSongVertex P) :
    ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet q).ncard =
      (q.2.1.erase p.1).card := by
  have hbij :
      Set.BijOn (fun r : OlmezSongVertex P ↦ r.1)
        ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet q)
        (q.2.1.erase p.1 : Set X) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rz, rD, hrD⟩ ⟨hpr, hrq⟩
      simp only [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun hrp ↦ h.not_mem_block hrD (hrp ▸ hpr), hrq⟩
    · rintro r₁ ⟨h1, _⟩ r₂ ⟨h2, _⟩ heq
      rcases r₁ with ⟨z₁, D₁⟩; rcases r₂ with ⟨z₂, D₂⟩; dsimp only at heq; subst heq
      have hne : p.1 ≠ z₁ := fun hpz ↦ h.not_mem_block D₁.2 (hpz ▸ h1)
      have hD : D₁ = D₂ := by
        obtain ⟨C, _, huniq⟩ := h.existsUnique_block_mem hne
        exact (huniq D₁ h1).trans (huniq D₂ h2).symm
      rw [hD]
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase] at hz
      obtain ⟨C, hC, _⟩ := h.existsUnique_block_mem hz.1.symm
      exact ⟨⟨z, C⟩, ⟨hC, hz.2⟩, rfl⟩
  rw [← Set.ncard_coe_finset, ← hbij.ncard_eq]

/-- **First Olmez--Song DSRG theorem**: for any `(s, b)` Olmez--Song partition system `P`,
`olmezSongFirst P` is an `((s * b + 1) * s, b * s, b, b - 1, b)`-DSRG. -/
theorem isDSRGWith_olmezSongFirst (h : IsOlmezSongPartition P s b) :
    IsDSRGWith (olmezSongFirst P) ((s * b + 1) * s) (b * s) b (b - 1) b := by
  classical
  have hloop : (olmezSongFirst P).IsLoopless := fun p hp ↦ h.not_mem_block p.2.2 hp
  have hreg : (olmezSongFirst P).IsRegularOfDegree (b * s) := fun p ↦ by
    constructor
    · rw [outDegree_eq_ncard]
      have hbij : Set.BijOn (fun r : OlmezSongVertex P ↦ r.1)
          ((olmezSongFirst P).outNeighborSet p) (Finset.univ.erase p.1 : Set X) := by
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨rz, rD, hrD⟩ hr
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun hrp ↦ h.not_mem_block hrD (hrp ▸ hr)
        · rintro ⟨z₁, D₁⟩ h1 ⟨z₂, D₂⟩ h2 heq
          dsimp only at heq; subst heq
          have hne : p.1 ≠ z₁ := fun hpz ↦ h.not_mem_block D₁.2 (hpz ▸ h1)
          obtain ⟨C, _, huniq⟩ := h.existsUnique_block_mem hne
          rw [(huniq D₁ h1).trans (huniq D₂ h2).symm]
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_erase] at hz
          obtain ⟨C, hC, _⟩ := h.existsUnique_block_mem hz.1.symm
          exact ⟨⟨z, C⟩, hC, rfl⟩
      rw [hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, h.card_ground, Nat.add_sub_cancel, mul_comm]
    · rw [inDegree_eq_ncard]
      have hcard_in : ((olmezSongFirst P).inNeighborSet p).ncard =
          Fintype.card (Σ x : {x : X // x ∈ p.2.1}, {B : Finset X // B ∈ P x.1}) := by
        let e : (Σ x : {x : X // x ∈ p.2.1}, {B : Finset X // B ∈ P x.1}) ≃
            ((olmezSongFirst P).inNeighborSet p) :=
          { toFun := fun ⟨⟨x, hx⟩, B⟩ ↦ ⟨⟨x, B⟩, hx⟩
            invFun := fun ⟨⟨x, B⟩, hx⟩ ↦ ⟨⟨x, hx⟩, B⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]
      rw [hcard_in]
      simp only [Fintype.card_sigma, Fintype.card_coe, h.card_blocks, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, h.card_block p.2.2]
  refine ⟨h.card_vertex, hloop, hreg, fun p ↦ ?_, fun p q _ hadj ↦ ?_, fun p q _ hna ↦ ?_⟩
  · rw [ncard_olmezSongFirst_walks h, Finset.erase_eq_of_notMem (h.not_mem_block p.2.2),
      h.card_block p.2.2]
  · rw [ncard_olmezSongFirst_walks h, Finset.card_erase_of_mem hadj, h.card_block q.2.2]
  · rw [ncard_olmezSongFirst_walks h, Finset.erase_eq_of_notMem hna, h.card_block q.2.2]

/-- The first Olmez--Song digraph is a proper DSRG whenever `2 ≤ s` and `1 ≤ b`. -/
theorem isProperDSRGWith_olmezSongFirst (h : IsOlmezSongPartition P s b) (hs : 2 ≤ s)
    (hb : 1 ≤ b) :
    IsProperDSRGWith (olmezSongFirst P) ((s * b + 1) * s) (b * s) b (b - 1) b :=
  ⟨isDSRGWith_olmezSongFirst h, by omega, by nlinarith⟩

omit [Fintype X] [DecidableEq X] in
private lemma ncard_olmezSongVertex_fiber {P : X → Finset (Finset X)} (x : X)
    (S : Finset (Finset X)) (hS : S ⊆ P x) :
    ({r : OlmezSongVertex P | r.1 = x ∧ r.2.1 ∈ S}).ncard = S.card := by
  have hbij : Set.BijOn (fun r : OlmezSongVertex P ↦ r.2.1)
      {r : OlmezSongVertex P | r.1 = x ∧ r.2.1 ∈ S} (S : Set (Finset X)) := by
    refine ⟨fun _ ⟨_, hmem⟩ ↦ hmem, ?_, ?_⟩
    · rintro r₁ ⟨h1, _⟩ r₂ ⟨h2, _⟩ heq
      exact olmezSongVertex_ext (h1.trans h2.symm) heq
    · intro B hB
      exact ⟨⟨x, ⟨B, hS hB⟩⟩, ⟨rfl, hB⟩, rfl⟩
  rw [hbij.ncard_eq, Set.ncard_coe_finset]

private lemma isRegularOfDegree_olmezSongSecond (h : IsOlmezSongPartition P s b) :
    (olmezSongSecond P).IsRegularOfDegree (b * s + s - 1) := by
  have hfirst := isDSRGWith_olmezSongFirst h
  intro p
  have hs1 : 1 ≤ s := by
    have := Finset.card_pos.mpr ⟨p.2.1, p.2.2⟩
    rwa [h.card_blocks p.1] at this
  have hout : (olmezSongSecond P).outDegree p = b * s + s - 1 := by
    rw [outDegree_eq_ncard]
    have hset : (olmezSongSecond P).outNeighborSet p =
        (olmezSongFirst P).outNeighborSet p ∪
          {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} := by
      ext ⟨rz, rD, hrD⟩
      simp only [mem_outNeighborSet_iff, olmezSongSecond_adj, olmezSongFirst_adj,
        Set.mem_union, Set.mem_ofPred_eq, Finset.mem_erase]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨h1.symm, fun heq ↦ h2 heq.symm, h1 ▸ hrD⟩
      · rintro (h1 | ⟨h1, h2, _⟩)
        · exact .inl h1
        · exact .inr ⟨h1.symm, fun heq ↦ h2 heq.symm⟩
    have hdisj : Disjoint ((olmezSongFirst P).outNeighborSet p)
        {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} :=
      Set.disjoint_left.mpr fun ⟨rz, rD, hrD⟩ hr1 ⟨hr2, _⟩ ↦ by
        dsimp only at hr1 hr2; subst hr2; exact h.not_mem_block hrD hr1
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hfirst.ncard_outNeighborSet_eq, ncard_olmezSongVertex_fiber p.1 _ (Finset.erase_subset _ _),
      Finset.card_erase_of_mem p.2.2, h.card_blocks p.1]
    omega
  have hin : (olmezSongSecond P).inDegree p = b * s + s - 1 := by
    rw [inDegree_eq_ncard]
    have hset : (olmezSongSecond P).inNeighborSet p =
        (olmezSongFirst P).inNeighborSet p ∪
          {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} := by
      ext ⟨rz, rD, hrD⟩
      simp only [mem_inNeighborSet_iff, olmezSongSecond_adj, olmezSongFirst_adj,
        Set.mem_union, Set.mem_ofPred_eq, Finset.mem_erase]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2, h1 ▸ hrD⟩
      · rintro (h1 | ⟨h1, h2, _⟩)
        · exact .inl h1
        · exact .inr ⟨h1, h2⟩
    have hdisj : Disjoint ((olmezSongFirst P).inNeighborSet p)
        {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} :=
      Set.disjoint_left.mpr fun ⟨rz, rD, hrD⟩ hr1 ⟨hr2, _⟩ ↦ by
        dsimp only at hr1 hr2; subst hr2; exact h.not_mem_block p.2.2 hr1
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hfirst.ncard_inNeighborSet_eq, ncard_olmezSongVertex_fiber p.1 _ (Finset.erase_subset _ _),
      Finset.card_erase_of_mem p.2.2, h.card_blocks p.1]
    omega
  exact ⟨hout, hin⟩

private lemma ncard_olmezSongSecond_walks_self (h : IsOlmezSongPartition P s b)
    (p : OlmezSongVertex P) :
    ((olmezSongSecond P).outNeighborSet p ∩ (olmezSongSecond P).inNeighborSet p).ncard =
      b + s - 1 := by
  have hfirst := isDSRGWith_olmezSongFirst h
  have hs1 : 1 ≤ s := by
    have := Finset.card_pos.mpr ⟨p.2.1, p.2.2⟩
    rwa [h.card_blocks p.1] at this
  have hset : (olmezSongSecond P).outNeighborSet p ∩ (olmezSongSecond P).inNeighborSet p =
      ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet p) ∪
        {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} := by
    ext ⟨rz, rD, hrD⟩
    simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
      olmezSongSecond_adj, olmezSongFirst_adj, Set.mem_union, Set.mem_ofPred_eq,
      Finset.mem_erase]
    constructor
    · rintro ⟨(h1 | ⟨h1, _h2⟩), (h3 | ⟨h3, h4⟩)⟩
      · exact .inl ⟨h1, h3⟩
      · subst h3; exact absurd h1 (h.not_mem_block hrD)
      · subst h1; exact absurd h3 (h.not_mem_block p.2.2)
      · exact .inr ⟨h3, h4, h3 ▸ hrD⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact ⟨.inl h1, .inl h2⟩
      · exact ⟨.inr ⟨h1.symm, fun heq ↦ h2 heq.symm⟩, .inr ⟨h1, h2⟩⟩
  have hdisj : Disjoint
      ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet p)
      {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} :=
    Set.disjoint_left.mpr fun ⟨rz, rD, hrD⟩ hr1 ⟨hr2, _⟩ ↦ by
      dsimp only at hr1 hr2; subst hr2; exact h.not_mem_block hrD hr1.1
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hfirst.ncard_inter_self, ncard_olmezSongVertex_fiber p.1 _ (Finset.erase_subset _ _),
    Finset.card_erase_of_mem p.2.2, h.card_blocks p.1]
  omega

private lemma ncard_olmezSongSecond_walks_adj (h : IsOlmezSongPartition P s b)
    {p q : OlmezSongVertex P} (hadj : (olmezSongSecond P).Adj p q) :
    ((olmezSongSecond P).outNeighborSet p ∩ (olmezSongSecond P).inNeighborSet q).ncard =
      b + s - 2 := by
  have hfirst := isDSRGWith_olmezSongFirst h
  have hs1 : 1 ≤ s := by
    have := Finset.card_pos.mpr ⟨p.2.1, p.2.2⟩
    rwa [h.card_blocks p.1] at this
  rcases hadj with hpq | ⟨h1, h2⟩
  · rcases q with ⟨qx, qC, hqC⟩
    have hb1 : 1 ≤ b := by
      have := Finset.card_pos.mpr ⟨p.1, hpq⟩; rw [h.card_block hqC] at this; exact this
    have hset : (olmezSongSecond P).outNeighborSet p ∩
          (olmezSongSecond P).inNeighborSet ⟨qx, qC, hqC⟩ =
        ((olmezSongFirst P).outNeighborSet p ∩
          (olmezSongFirst P).inNeighborSet ⟨qx, qC, hqC⟩) ∪
          {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} := by
      ext ⟨rz, rD, hrD⟩
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
        olmezSongSecond_adj, olmezSongFirst_adj, Set.mem_union, Set.mem_ofPred_eq,
        Finset.mem_erase]
      constructor
      · rintro ⟨(ha | ⟨ha, hb⟩), (hc | ⟨hc, hd⟩)⟩
        · exact .inl ⟨ha, hc⟩
        · exfalso
          have hne1 : p.1 ≠ qx := fun hpq1 ↦ h.not_mem_block hqC (hpq1 ▸ hpq)
          obtain ⟨C, _, huniq⟩ := h.existsUnique_block_mem hne1
          subst hc
          exact hd (congrArg Subtype.val ((huniq ⟨rD, hrD⟩ ha).trans (huniq ⟨qC, hqC⟩ hpq).symm))
        · exact .inr ⟨ha.symm, fun heq ↦ hb heq.symm, ha ▸ hrD⟩
        · exact absurd ((ha.trans hc) ▸ hpq) (h.not_mem_block hqC)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb, _⟩)
        · exact ⟨.inl ha, .inl hb⟩
        · exact ⟨.inr ⟨ha.symm, fun heq ↦ hb heq.symm⟩, .inl (ha.symm ▸ hpq)⟩
    have hdisj : Disjoint
        ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet ⟨qx, qC, hqC⟩)
        {r : OlmezSongVertex P | r.1 = p.1 ∧ r.2.1 ∈ (P p.1).erase p.2.1} :=
      Set.disjoint_left.mpr fun ⟨rz, rD, hrD⟩ hr1 ⟨hr2, _⟩ ↦ by
        dsimp only at hr1 hr2; subst hr2; exact h.not_mem_block hrD hr1.1
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hfirst.ncard_inter_of_adj hpq, ncard_olmezSongVertex_fiber p.1 _ (Finset.erase_subset _ _),
      Finset.card_erase_of_mem p.2.2, h.card_blocks p.1]
    omega
  · rcases p with ⟨px, pB, hpB⟩; rcases q with ⟨qx, qC, hqC⟩
    dsimp only at h1 h2; subst h1
    have hqmem_er : qC ∈ (P px).erase pB :=
      Finset.mem_erase.mpr ⟨fun heq ↦ h2 heq.symm, hqC⟩
    have hs2 : 2 ≤ s := by
      have hpos := Finset.card_pos.mpr ⟨qC, hqmem_er⟩
      rw [Finset.card_erase_of_mem hpB, h.card_blocks px] at hpos; omega
    have hset : (olmezSongSecond P).outNeighborSet ⟨px, pB, hpB⟩ ∩
          (olmezSongSecond P).inNeighborSet ⟨px, qC, hqC⟩ =
        ((olmezSongFirst P).outNeighborSet ⟨px, pB, hpB⟩ ∩
          (olmezSongFirst P).inNeighborSet ⟨px, qC, hqC⟩) ∪
          {r : OlmezSongVertex P | r.1 = px ∧ r.2.1 ∈ ((P px).erase pB).erase qC} := by
      ext ⟨rz, rD, hrD⟩
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
        olmezSongSecond_adj, olmezSongFirst_adj, Set.mem_union, Set.mem_ofPred_eq,
        Finset.mem_erase]
      constructor
      · rintro ⟨(ha | ⟨ha, hb⟩), (hc | ⟨hc, hd⟩)⟩
        · exact .inl ⟨ha, hc⟩
        · subst hc; exact absurd ha (h.not_mem_block hrD)
        · subst ha; exact absurd hc (h.not_mem_block hqC)
        · exact .inr ⟨ha.symm, hd, fun heq ↦ hb heq.symm, ha ▸ hrD⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb, hc, _⟩)
        · exact ⟨.inl ha, .inl hb⟩
        · exact ⟨.inr ⟨ha.symm, fun heq ↦ hc heq.symm⟩, .inr ⟨ha, hb⟩⟩
    have hdisj : Disjoint
        ((olmezSongFirst P).outNeighborSet ⟨px, pB, hpB⟩ ∩
          (olmezSongFirst P).inNeighborSet ⟨px, qC, hqC⟩)
        {r : OlmezSongVertex P | r.1 = px ∧ r.2.1 ∈ ((P px).erase pB).erase qC} :=
      Set.disjoint_left.mpr fun ⟨rz, rD, hrD⟩ hr1 ⟨hr2, _⟩ ↦ by
        dsimp only at hr1 hr2; subst hr2; exact h.not_mem_block hrD hr1.1
    have hsub : ((P px).erase pB).erase qC ⊆ P px :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hna1 : ¬ (olmezSongFirst P).Adj ⟨px, pB, hpB⟩ ⟨px, qC, hqC⟩ :=
      fun hadj1 ↦ h.not_mem_block hqC hadj1
    have hpq_ne : (⟨px, pB, hpB⟩ : OlmezSongVertex P) ≠ ⟨px, qC, hqC⟩ :=
      fun heq ↦ h2 (congrArg (fun v ↦ v.2.1) heq)
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hfirst.ncard_inter_of_not_adj hpq_ne hna1, ncard_olmezSongVertex_fiber px _ hsub,
      Finset.card_erase_of_mem hqmem_er, Finset.card_erase_of_mem hpB, h.card_blocks px]
    omega

private lemma ncard_olmezSongSecond_walks_not_adj (h : IsOlmezSongPartition P s b)
    {p q : OlmezSongVertex P} (hne : p ≠ q) (hna : ¬ (olmezSongSecond P).Adj p q) :
    ((olmezSongSecond P).outNeighborSet p ∩ (olmezSongSecond P).inNeighborSet q).ncard =
      b + 1 := by
  have hfirst := isDSRGWith_olmezSongFirst h
  have hna1 : ¬ p.1 ∈ q.2.1 := fun hmem ↦ hna (.inl hmem)
  have hne1 : p.1 ≠ q.1 := by
    intro h1; apply hna; right; refine ⟨h1, fun h2 ↦ hne (olmezSongVertex_ext h1 h2)⟩
  obtain ⟨C, hCmem, hCuniq⟩ := h.existsUnique_block_mem hne1
  have hCne : C.1 ≠ q.2.1 := fun heq ↦ hna1 (heq ▸ hCmem)
  have hset : (olmezSongSecond P).outNeighborSet p ∩ (olmezSongSecond P).inNeighborSet q =
      insert (⟨q.1, C⟩ : OlmezSongVertex P)
        ((olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet q) := by
    ext r; simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
      olmezSongSecond_adj, olmezSongFirst_adj, Set.mem_insert_iff]
    constructor
    · rintro ⟨(ha | ⟨ha, _⟩), (hb | ⟨hb, _⟩)⟩
      · exact .inr ⟨ha, hb⟩
      · left
        rcases r with ⟨rz, rD⟩; dsimp only at ha hb; subst hb
        exact olmezSongVertex_ext rfl (congrArg Subtype.val (hCuniq rD ha))
      · exact absurd (ha ▸ hb) hna1
      · exact absurd (ha.trans hb) hne1
    · rintro (rfl | ⟨ha, hb⟩)
      · exact ⟨.inl hCmem, .inr ⟨rfl, hCne⟩⟩
      · exact ⟨.inl ha, .inl hb⟩
  have hnotmem : (⟨q.1, C⟩ : OlmezSongVertex P) ∉
      (olmezSongFirst P).outNeighborSet p ∩ (olmezSongFirst P).inNeighborSet q :=
    fun hmem ↦ h.not_mem_block q.2.2 hmem.2
  rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
    hfirst.ncard_inter_of_not_adj hne hna1]

/-- **Second Olmez--Song DSRG theorem**: for any `(s, b)` Olmez--Song partition system `P`,
`olmezSongSecond P` is an
`((s * b + 1) * s, b * s + s - 1, b + s - 1, b + s - 2, b + 1)`-DSRG. -/
theorem isDSRGWith_olmezSongSecond (h : IsOlmezSongPartition P s b) :
    IsDSRGWith (olmezSongSecond P) ((s * b + 1) * s) (b * s + s - 1) (b + s - 1)
      (b + s - 2) (b + 1) := by
  have hloop : (olmezSongSecond P).IsLoopless := by
    rintro p (hp | ⟨_, hne⟩)
    · exact h.not_mem_block p.2.2 hp
    · exact hne rfl
  exact ⟨h.card_vertex, hloop, isRegularOfDegree_olmezSongSecond h,
    ncard_olmezSongSecond_walks_self h, fun _ _ _ hadj ↦ ncard_olmezSongSecond_walks_adj h hadj,
    fun _ _ hne hna ↦ ncard_olmezSongSecond_walks_not_adj h hne hna⟩

/-- The second Olmez--Song digraph is a proper DSRG whenever `2 ≤ s` and `1 ≤ b`. -/
theorem isProperDSRGWith_olmezSongSecond (h : IsOlmezSongPartition P s b) (hs : 2 ≤ s)
    (hb : 1 ≤ b) :
    IsProperDSRGWith (olmezSongSecond P) ((s * b + 1) * s) (b * s + s - 1) (b + s - 1)
      (b + s - 2) (b + 1) := by
  have hlt : b < b * s := by nlinarith
  exact ⟨isDSRGWith_olmezSongSecond h, by omega, by omega⟩

end OlmezSongDSRG

section OlmezSongSymmetry

variable {G X : Type*} [Group G] [DecidableEq X] [MulAction G X]

/-- Action of a partition-preserving group element `g : G` on `OlmezSongVertex P`. -/
private def olmezSongActionEquiv {P : X → Finset (Finset X)}
    (hpres : ∀ (g : G) (x : X) (B : Finset X), B ∈ P x → B.image (g • ·) ∈ P (g • x)) (g : G) :
    OlmezSongVertex P ≃ OlmezSongVertex P where
  toFun p := ⟨g • p.1, ⟨p.2.1.image (g • ·), hpres g p.1 p.2.1 p.2.2⟩⟩
  invFun p := ⟨g⁻¹ • p.1, ⟨p.2.1.image (g⁻¹ • ·), hpres g⁻¹ p.1 p.2.1 p.2.2⟩⟩
  left_inv p := by
    refine olmezSongVertex_ext (inv_smul_smul g p.1) ?_
    ext z; simp [Finset.mem_image, inv_smul_smul]
  right_inv p := by
    refine olmezSongVertex_ext (smul_inv_smul g p.1) ?_
    ext z; simp [Finset.mem_image, smul_inv_smul]

/-- If a transitive group action on `X` preserves `P` and each point stabilizer acts transitively
on `P x`, then `olmezSongFirst P` is vertex-transitive. -/
theorem isVertexTransitive_olmezSongFirst [MulAction.IsPretransitive G X]
    {P : X → Finset (Finset X)}
    (hpres : ∀ (g : G) (x : X) (B : Finset X), B ∈ P x → B.image (g • ·) ∈ P (g • x))
    (hstab : ∀ (x : X) (B C : Finset X), B ∈ P x → C ∈ P x →
      ∃ g : MulAction.stabilizer G x, B.image ((g : G) • ·) = C) :
    (olmezSongFirst P).IsVertexTransitive := by
  rintro ⟨x, B, hB⟩ ⟨y, C, hC⟩
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq G x y
  have hB' : B.image (g₁ • ·) ∈ P y := hg₁ ▸ hpres g₁ x B hB
  obtain ⟨⟨g₂, hg₂⟩, hg₂B⟩ := hstab y (B.image (g₁ • ·)) C hB' hC
  refine ⟨⟨olmezSongActionEquiv hpres (g₂ * g₁), fun {p q} ↦ ?_⟩, ?_⟩
  · change (g₂ * g₁) • p.1 ∈ q.2.1.image ((g₂ * g₁) • ·) ↔ p.1 ∈ q.2.1
    simp only [Finset.mem_image]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ (MulAction.injective (g₂ * g₁) heq) ▸ hz,
      fun hpq ↦ ⟨p.1, hpq, rfl⟩⟩
  · refine olmezSongVertex_ext ?_ ?_
    · change (g₂ * g₁) • x = y; rw [mul_smul, hg₁]; exact hg₂
    · change B.image ((g₂ * g₁) • ·) = C
      simpa [Finset.image_image, Function.comp_def, mul_smul] using hg₂B

/-- If a transitive group action on `X` preserves `P` and each point stabilizer acts transitively
on `P x`, then `olmezSongSecond P` is vertex-transitive. -/
theorem isVertexTransitive_olmezSongSecond [MulAction.IsPretransitive G X]
    {P : X → Finset (Finset X)}
    (hpres : ∀ (g : G) (x : X) (B : Finset X), B ∈ P x → B.image (g • ·) ∈ P (g • x))
    (hstab : ∀ (x : X) (B C : Finset X), B ∈ P x → C ∈ P x →
      ∃ g : MulAction.stabilizer G x, B.image ((g : G) • ·) = C) :
    (olmezSongSecond P).IsVertexTransitive := by
  rintro ⟨x, B, hB⟩ ⟨y, C, hC⟩
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq G x y
  have hB' : B.image (g₁ • ·) ∈ P y := hg₁ ▸ hpres g₁ x B hB
  obtain ⟨⟨g₂, hg₂⟩, hg₂B⟩ := hstab y (B.image (g₁ • ·)) C hB' hC
  refine ⟨⟨olmezSongActionEquiv hpres (g₂ * g₁), fun {p q} ↦ ?_⟩, ?_⟩
  · change (g₂ * g₁) • p.1 ∈ q.2.1.image ((g₂ * g₁) • ·) ∨
        ((g₂ * g₁) • p.1 = (g₂ * g₁) • q.1 ∧
          p.2.1.image ((g₂ * g₁) • ·) ≠ q.2.1.image ((g₂ * g₁) • ·)) ↔
      p.1 ∈ q.2.1 ∨ (p.1 = q.1 ∧ p.2.1 ≠ q.2.1)
    simp only [Finset.mem_image, (MulAction.injective (g₂ * g₁)).eq_iff,
      (Finset.image_injective (MulAction.injective (g₂ * g₁))).ne_iff]
    exact ⟨fun hr ↦ hr.imp (fun ⟨_z, hz, heq⟩ ↦ heq ▸ hz) id,
      fun hr ↦ hr.imp (fun h1 ↦ ⟨p.1, h1, rfl⟩) id⟩
  · refine olmezSongVertex_ext ?_ ?_
    · change (g₂ * g₁) • x = y; rw [mul_smul, hg₁]; exact hg₂
    · change B.image ((g₂ * g₁) • ·) = C
      simpa [Finset.image_image, Function.comp_def, mul_smul] using hg₂B

end OlmezSongSymmetry

/-- Nontrivial positive and negative witnesses for `PaperLib.Digraph.IsOlmezSongPartition` on
`ZMod 3`. -/
theorem exists_isOlmezSongPartition_and_not :
    (∃ P : ZMod 3 → Finset (Finset (ZMod 3)), IsOlmezSongPartition P 2 1) ∧
      ∃ P' : ZMod 3 → Finset (Finset (ZMod 3)), ¬ IsOlmezSongPartition P' 2 1 := by
  refine ⟨⟨fun x ↦ {{x + 1}, {x + 2}}, ?_⟩, ⟨fun _ ↦ ∅, ?_⟩⟩
  · refine ⟨by decide, fun x ↦ ?_⟩
    fin_cases x <;> refine ⟨by decide, fun B hB ↦ ?_, fun A hA B hB hne ↦ ?_, by decide⟩ <;>
      first
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at hB
         rcases hB with rfl | rfl <;> decide)
      | (simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
         rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
           first | exact (hne rfl).elim | decide)
  · intro h
    have hc := h.card_blocks 0
    simp at hc

end OlmezSong

/-! ### 3. Duval's `s = 2` Dihedral Specialization -/

section DuvalDihedral

/-- The canonical left action of `DihedralGroup n` on `ZMod n`, where rotations act by translation
`r i • x = x + i` and reflections act by `sr i • x = -x - i`. -/
@[expose, instance_reducible]
def dihedralZModAction (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul
    | DihedralGroup.r i, x => x + i
    | DihedralGroup.sr i, x => -x - i
  one_smul x := by change x + 0 = x; ring
  mul_smul g h x := by
    cases g with
    | r i =>
      cases h with
      | r j => change x + (i + j) = (x + j) + i; ring
      | sr j => change -x - (j - i) = (-x - j) + i; ring
    | sr i =>
      cases h with
      | r j => change -x - (i + j) = -(x + j) - i; ring
      | sr j => change x + (j - i) = -(-x - j) - i; ring

/-- Definitional unfolding of `PaperLib.Digraph.dihedralZModAction`. -/
lemma dihedralZModAction_def (n : ℕ) (g : DihedralGroup n) (x : ZMod n) :
    (dihedralZModAction n).smul g x = match g with
      | DihedralGroup.r i => x + i
      | DihedralGroup.sr i => -x - i := by cases g <;> rfl

/-- Evaluating `dihedralZModAction` on a rotation `DihedralGroup.r i`. -/
@[simp] theorem dihedralZModAction_r (n : ℕ) (i x : ZMod n) :
    (dihedralZModAction n).smul (DihedralGroup.r i) x = x + i := rfl

/-- Evaluating `dihedralZModAction` on a reflection `DihedralGroup.sr i`. -/
@[simp] theorem dihedralZModAction_sr (n : ℕ) (i x : ZMod n) :
    (dihedralZModAction n).smul (DihedralGroup.sr i) x = -x - i := rfl

attribute [local instance] dihedralZModAction

/-- `dihedralZModAction n` is transitive on `ZMod n`. -/
theorem dihedralZModAction_isPretransitive (n : ℕ) :
    @MulAction.IsPretransitive (DihedralGroup n) (ZMod n) (dihedralZModAction n).toSMul := by
  refine ⟨fun x y ↦ ⟨DihedralGroup.r (y - x), ?_⟩⟩
  change x + (y - x) = y; ring

/-- Duval's `s = 2` partition system on `ZMod (2 * b + 1)` generated by translates of `A` and `-A`.
-/
@[expose] def duvalPartition {b : ℕ} (A : Finset (ZMod (2 * b + 1))) (x : ZMod (2 * b + 1)) :
    Finset (Finset (ZMod (2 * b + 1))) :=
  {A.image (x + ·), (A.image (-·)).image (x + ·)}

/-- Definitional unfolding of `PaperLib.Digraph.duvalPartition`. -/
lemma duvalPartition_def {b : ℕ} (A : Finset (ZMod (2 * b + 1))) (x : ZMod (2 * b + 1)) :
    duvalPartition A x = {A.image (x + ·), (A.image (-·)).image (x + ·)} := rfl

/-- If `A ⊆ ZMod (2 * b + 1)` has size `b ≥ 1`, excludes `0`, and is disjoint from `-A`, then
`duvalPartition A` is an `(2, b)` Olmez--Song partition system. -/
theorem isOlmezSongPartition_duvalPartition {b : ℕ} {A : Finset (ZMod (2 * b + 1))}
    (hb : 1 ≤ b) (hcard : A.card = b) (h0 : (0 : ZMod (2 * b + 1)) ∉ A)
    (hdisj : Disjoint A (A.image (-·))) :
    IsOlmezSongPartition (duvalPartition A) 2 b := by
  have hAneg_card : (A.image (-·)).card = b := by
    rw [Finset.card_image_of_injective _ neg_injective, hcard]
  have hne_base : A ≠ A.image (-·) := by
    intro heq
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact Finset.disjoint_left.mp hdisj ha (heq ▸ ha)
  refine ⟨ZMod.card (2 * b + 1), fun x ↦ ?_⟩
  have hinj : Function.Injective (fun z : ZMod (2 * b + 1) ↦ x + z) := add_right_injective x
  have hdisj_x : Disjoint (A.image (x + ·)) ((A.image (-·)).image (x + ·)) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨a₁, ha₁, h1⟩ := Finset.mem_image.mp hz1
    obtain ⟨a₂, ha₂, h2⟩ := Finset.mem_image.mp hz2
    have haeq : a₁ = a₂ := hinj (h1.trans h2.symm)
    exact Finset.disjoint_left.mp hdisj ha₁ (haeq ▸ ha₂)
  have hne_x : A.image (x + ·) ≠ (A.image (-·)).image (x + ·) :=
    (Finset.image_injective hinj).ne hne_base
  refine ⟨Finset.card_pair hne_x, ?_, ?_, ?_⟩
  · intro B hB
    simp only [duvalPartition, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · rw [Finset.card_image_of_injective _ hinj, hcard]
    · rw [Finset.card_image_of_injective _ hinj, hAneg_card]
  · intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, duvalPartition, Finset.mem_insert, Finset.mem_singleton] at hB₁ hB₂
    rcases hB₁ with rfl | rfl <;> rcases hB₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj_x
    · exact hdisj_x.symm
    · exact (hne rfl).elim
  · have hbiU : (duvalPartition A x).biUnion id =
        A.image (x + ·) ∪ (A.image (-·)).image (x + ·) := by
      simp [duvalPartition]
    rw [hbiU]
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
      intro hzx
      simp only [Finset.mem_union, Finset.mem_image] at hz
      rcases hz with ⟨a, ha, heq⟩ | ⟨a, ⟨c, hc, rfl⟩, heq⟩
      · have ha0 : a = 0 := by
          have : x + a = x + 0 := by rw [heq, hzx, add_zero]
          exact add_left_cancel this
        exact h0 (ha0 ▸ ha)
      · have hc0 : c = 0 := by
          have : x + (-c) = x + 0 := by rw [heq, hzx, add_zero]
          exact neg_eq_zero.mp (add_left_cancel this)
        exact h0 (hc0 ▸ hc)
    · rw [Finset.card_union_of_disjoint hdisj_x, Finset.card_image_of_injective _ hinj,
        Finset.card_image_of_injective _ hinj, hcard, hAneg_card,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, ZMod.card]
      omega

private lemma duvalPartition_pres {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    ∀ (g : DihedralGroup (2 * b + 1)) (x : ZMod (2 * b + 1))
      (B : Finset (ZMod (2 * b + 1))), B ∈ duvalPartition A x →
      B.image (g • ·) ∈ duvalPartition A (g • x) := by
  intro g x B hB
  simp only [duvalPartition, Finset.mem_insert, Finset.mem_singleton] at hB ⊢
  cases g with
  | r i =>
    rcases hB with rfl | rfl
    · left; ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by change (x + i) + a = (x + a) + i; ring⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨x + a, ⟨a, ha, rfl⟩, by change (x + a) + i = (x + i) + a; ring⟩
    · right; ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨-a, ⟨a, ha, rfl⟩, by change (x + i) + -a = (x + -a) + i; ring⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨x + -a, ⟨-a, ⟨a, ha, rfl⟩, rfl⟩, by change (x + -a) + i = (x + i) + -a; ring⟩
  | sr i =>
    rcases hB with rfl | rfl
    · right; ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨-a, ⟨a, ha, rfl⟩, by change (-x - i) + -a = -(x + a) - i; ring⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨x + a, ⟨a, ha, rfl⟩, by change -(x + a) - i = (-x - i) + -a; ring⟩
    · left; ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, by change (-x - i) + a = -(x + -a) - i; ring⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨x + -a, ⟨-a, ⟨a, ha, rfl⟩, rfl⟩, by change -(x + -a) - i = (-x - i) + a; ring⟩

private lemma duvalPartition_stab {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    ∀ (x : ZMod (2 * b + 1)) (B C : Finset (ZMod (2 * b + 1))),
      B ∈ duvalPartition A x → C ∈ duvalPartition A x →
      ∃ g : MulAction.stabilizer (DihedralGroup (2 * b + 1)) x,
        B.image ((g : DihedralGroup (2 * b + 1)) • ·) = C := by
  intro x B C hB hC
  have hfix : DihedralGroup.sr (-2 * x) ∈ MulAction.stabilizer (DihedralGroup (2 * b + 1)) x := by
    change -x - (-2 * x) = x; ring
  simp only [duvalPartition, Finset.mem_insert, Finset.mem_singleton] at hB hC
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
  · exact ⟨1, by ext z; simp⟩
  · refine ⟨⟨DihedralGroup.sr (-2 * x), hfix⟩, ?_⟩
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, by change x + -a = -(x + a) - (-2 * x); ring⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨x + a, ⟨a, ha, rfl⟩, by change -(x + a) - (-2 * x) = x + -a; ring⟩
  · refine ⟨⟨DihedralGroup.sr (-2 * x), hfix⟩, ?_⟩
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, by change x + a = -(x + -a) - (-2 * x); ring⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨x + -a, ⟨-a, ⟨a, ha, rfl⟩, rfl⟩, by change -(x + -a) - (-2 * x) = x + a; ring⟩
  · exact ⟨1, by ext z; simp⟩

/-- The first Olmez--Song digraph on Duval's dihedral partition is vertex-transitive. -/
theorem isVertexTransitive_olmezSongFirst_duval {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    (olmezSongFirst (duvalPartition A)).IsVertexTransitive := by
  have _ := dihedralZModAction_isPretransitive (2 * b + 1)
  exact isVertexTransitive_olmezSongFirst (duvalPartition_pres A) (duvalPartition_stab A)

/-- The second Olmez--Song digraph on Duval's dihedral partition is vertex-transitive. -/
theorem isVertexTransitive_olmezSongSecond_duval {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    (olmezSongSecond (duvalPartition A)).IsVertexTransitive := by
  have _ := dihedralZModAction_isPretransitive (2 * b + 1)
  exact isVertexTransitive_olmezSongSecond (duvalPartition_pres A) (duvalPartition_stab A)

/-- Connection set in `DihedralGroup (2 * b + 1)` realizing `olmezSongFirst (duvalPartition A)`
as a Cayley digraph. -/
@[expose] def duvalCayleySet {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    Set (DihedralGroup (2 * b + 1)) :=
  {g | match g with
    | DihedralGroup.r i => -i ∈ A
    | DihedralGroup.sr i => -i ∈ A}

/-- Definitional unfolding of `PaperLib.Digraph.duvalCayleySet`. -/
lemma duvalCayleySet_def {b : ℕ} (A : Finset (ZMod (2 * b + 1))) :
    duvalCayleySet A =
      {g | match g with
        | DihedralGroup.r i => -i ∈ A
        | DihedralGroup.sr i => -i ∈ A} := rfl

/-- Membership characterization for `DihedralGroup.r i` in `duvalCayleySet A`. -/
@[simp, grind =] theorem mem_duvalCayleySet_r {b : ℕ} (A : Finset (ZMod (2 * b + 1)))
    (i : ZMod (2 * b + 1)) : DihedralGroup.r i ∈ duvalCayleySet A ↔ -i ∈ A := .rfl

/-- Membership characterization for `DihedralGroup.sr i` in `duvalCayleySet A`. -/
@[simp, grind =] theorem mem_duvalCayleySet_sr {b : ℕ} (A : Finset (ZMod (2 * b + 1)))
    (i : ZMod (2 * b + 1)) : DihedralGroup.sr i ∈ duvalCayleySet A ↔ -i ∈ A := .rfl

/-- Explicit isomorphism between the Cayley digraph `cayley (DihedralGroup (2 * b + 1))
(duvalCayleySet A)` and Duval's `s = 2` Olmez--Song digraph `olmezSongFirst (duvalPartition A)`.
-/
@[expose] def olmezSongFirstDuvalIsoCayley {b : ℕ} {A : Finset (ZMod (2 * b + 1))}
    (hb : 1 ≤ b) (hcard : A.card = b) (hdisj : Disjoint A (A.image (-·))) :
    (cayley (DihedralGroup (2 * b + 1)) (duvalCayleySet A)).Iso
      (olmezSongFirst (duvalPartition A)) := by
  have hne_base : A ≠ A.image (-·) := by
    intro heq
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact Finset.disjoint_left.mp hdisj ha (heq ▸ ha)
  have hne_tr : ∀ x : ZMod (2 * b + 1), A.image (x + ·) ≠ (A.image (-·)).image (x + ·) :=
    fun x ↦ (Finset.image_injective (add_right_injective x)).ne hne_base
  let toFun : DihedralGroup (2 * b + 1) → OlmezSongVertex (duvalPartition A)
    | DihedralGroup.r i => ⟨i, ⟨A.image (i + ·), by simp [duvalPartition]⟩⟩
    | DihedralGroup.sr i => ⟨-i, ⟨(A.image (-·)).image (-i + ·), by simp [duvalPartition]⟩⟩
  let invFun : OlmezSongVertex (duvalPartition A) → DihedralGroup (2 * b + 1) :=
    fun p ↦ if p.2.1 = A.image (p.1 + ·) then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro g
    cases g with
    | r i => simp [toFun, invFun]
    | sr i =>
      have hne := (hne_tr (-i)).symm
      simp only [toFun, invFun, hne, ↓reduceIte, neg_neg]
  · rintro ⟨x, B, hB⟩
    have hB' := hB
    simp only [duvalPartition, Finset.mem_insert, Finset.mem_singleton] at hB'
    rcases hB' with rfl | rfl
    · have hinv : invFun ⟨x, A.image (x + ·), hB⟩ = DihedralGroup.r x := by
        simp only [invFun, ↓reduceIte]
      rw [hinv]
    · have hne := (hne_tr x).symm
      have hinv : invFun ⟨x, (A.image (-·)).image (x + ·), hB⟩ = DihedralGroup.sr (-x) := by
        simp only [invFun, hne, ↓reduceIte]
      rw [hinv]
      exact olmezSongVertex_ext (neg_neg x) (by dsimp only [toFun]; rw [neg_neg])
  · intro g h
    cases g with
    | r i =>
      cases h with
      | r j =>
        simp only [cayley_adj, DihedralGroup.inv_r, DihedralGroup.r_mul_r, mem_duvalCayleySet_r,
          Equiv.coe_fn_mk, toFun, olmezSongFirst_adj, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, heq⟩
          have : -(-i + j) = a := by
            have := congrArg (· - j) heq
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
          exact this ▸ ha
        · intro hmem
          exact ⟨-(-i + j), hmem, by ring⟩
      | sr j =>
        simp only [cayley_adj, DihedralGroup.inv_r, DihedralGroup.r_mul_sr, mem_duvalCayleySet_sr,
          Equiv.coe_fn_mk, toFun, olmezSongFirst_adj, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, heq⟩
          have : -(j - -i) = a := by
            have := congrArg (fun z ↦ -(z + j)) heq
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
          exact this ▸ ha
        · intro hmem
          exact ⟨-(-(j - -i)), ⟨-(j - -i), hmem, rfl⟩, by ring⟩
    | sr i =>
      cases h with
      | r j =>
        simp only [cayley_adj, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, mem_duvalCayleySet_sr,
          Equiv.coe_fn_mk, toFun, olmezSongFirst_adj, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, heq⟩
          have : -(i + j) = a := by
            have := congrArg (· - j) heq
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
          exact this ▸ ha
        · intro hmem
          exact ⟨-(i + j), hmem, by ring⟩
      | sr j =>
        simp only [cayley_adj, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, mem_duvalCayleySet_r,
          Equiv.coe_fn_mk, toFun, olmezSongFirst_adj, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, heq⟩
          have : -(j - i) = a := by
            have := congrArg (fun z ↦ -(z + j)) heq
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
          exact this ▸ ha
        · intro hmem
          exact ⟨-(-(j - i)), ⟨-(j - i), hmem, rfl⟩, by ring⟩

/-- Definitional unfolding of `PaperLib.Digraph.olmezSongFirstDuvalIsoCayley` on group elements. -/
lemma olmezSongFirstDuvalIsoCayley_def {b : ℕ} {A : Finset (ZMod (2 * b + 1))}
    (hb : 1 ≤ b) (hcard : A.card = b) (hdisj : Disjoint A (A.image (-·)))
    (g : DihedralGroup (2 * b + 1)) :
    olmezSongFirstDuvalIsoCayley hb hcard hdisj g =
      match g with
      | DihedralGroup.r i => ⟨i, ⟨A.image (i + ·), by simp [duvalPartition]⟩⟩
      | DihedralGroup.sr i => ⟨-i, ⟨(A.image (-·)).image (-i + ·), by simp [duvalPartition]⟩⟩ := by
  cases g <;> rfl

/-- Evaluating `PaperLib.Digraph.olmezSongFirstDuvalIsoCayley` on a group element. -/
@[simp] theorem olmezSongFirstDuvalIsoCayley_apply {b : ℕ} {A : Finset (ZMod (2 * b + 1))}
    (hb : 1 ≤ b) (hcard : A.card = b) (hdisj : Disjoint A (A.image (-·)))
    (g : DihedralGroup (2 * b + 1)) :
    olmezSongFirstDuvalIsoCayley hb hcard hdisj g =
      match g with
      | DihedralGroup.r i => ⟨i, ⟨A.image (i + ·), by simp [duvalPartition]⟩⟩
      | DihedralGroup.sr i => ⟨-i, ⟨(A.image (-·)).image (-i + ·), by simp [duvalPartition]⟩⟩ := by
  cases g <;> rfl

/-- Evaluating the inverse of `PaperLib.Digraph.olmezSongFirstDuvalIsoCayley`. -/
@[simp] theorem olmezSongFirstDuvalIsoCayley_symm_apply {b : ℕ} {A : Finset (ZMod (2 * b + 1))}
    (hb : 1 ≤ b) (hcard : A.card = b) (hdisj : Disjoint A (A.image (-·)))
    (p : OlmezSongVertex (duvalPartition A)) :
    (olmezSongFirstDuvalIsoCayley hb hcard hdisj).symm p =
      if p.2.1 = A.image (p.1 + ·) then DihedralGroup.r p.1 else DihedralGroup.sr (-p.1) := rfl

end DuvalDihedral

/-! ### 4. In- and Out-Equivalent Vertices in DSRGs -/

section InOutEquivalent

variable {V : Type*}

/-- If a `(v, k, t, l, μ)`-DSRG has two distinct vertices with identical out-neighborhoods,
then `t = μ`. -/
theorem IsDSRGWith.t_eq_mu_of_sameOutNeighbor [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) {x y : V} (hne : x ≠ y) (hsame : D.SameOutNeighbor x y) :
    t = μ := by
  have hna : ¬ D.Adj x y := fun hxy ↦
    h.isLoopless.not_adj_self y ((sameOutNeighbor_iff.mp hsame y).mp hxy)
  have h1 := h.ncard_inter_self y
  have h2 := h.ncard_inter_of_not_adj hne hna
  rw [hsame.outNeighborSet_eq] at h2
  exact h1.symm.trans h2

/-- If a `(v, k, t, l, μ)`-DSRG has two distinct vertices with identical in-neighborhoods,
then `t = μ`. -/
theorem IsDSRGWith.t_eq_mu_of_sameInNeighbor [Fintype V] {D : _root_.Digraph V} {v k t l μ : ℕ}
    (h : IsDSRGWith D v k t l μ) {x y : V} (hne : x ≠ y) (hsame : D.SameInNeighbor x y) :
    t = μ :=
  h.reverse.t_eq_mu_of_sameOutNeighbor hne (sameOutNeighbor_reverse_iff.mpr hsame)

/-- In `olmezSongFirst P`, two vertices have identical out-neighborhoods if and only if they
share the same base point in `X`. -/
theorem sameOutNeighbor_olmezSongFirst_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → Finset (Finset X)} {s b : ℕ} (h : IsOlmezSongPartition P s b)
    (p q : OlmezSongVertex P) :
    (olmezSongFirst P).SameOutNeighbor p q ↔ p.1 = q.1 := by
  constructor
  · intro hsame
    by_contra hne
    obtain ⟨C, hCmem, _⟩ := h.existsUnique_block_mem hne
    have hmem : (⟨q.1, C⟩ : OlmezSongVertex P) ∈ (olmezSongFirst P).outNeighborSet p := hCmem
    rw [hsame.outNeighborSet_eq] at hmem
    exact h.not_mem_block C.2 hmem
  · intro heq
    rw [sameOutNeighbor_iff]
    intro r
    simp [heq]

/-- Every out-equivalence class in `olmezSongFirst P` has cardinality `s`. -/
theorem ncard_outEquivClass_olmezSongFirst {X : Type*} [Fintype X] [DecidableEq X]
    {P : X → Finset (Finset X)} {s b : ℕ} (h : IsOlmezSongPartition P s b)
    (p : OlmezSongVertex P) :
    ((olmezSongFirst P).outEquivClass p).ncard = s := by
  have hbij : Set.BijOn (fun q : OlmezSongVertex P ↦ q.2.1)
      ((olmezSongFirst P).outEquivClass p) (P p.1 : Set (Finset X)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have h1 : q.1 = p.1 :=
        (sameOutNeighbor_olmezSongFirst_iff h q p).mp (mem_outEquivClass_iff.mp hq)
      exact h1 ▸ q.2.2
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.1 = p.1 :=
        (sameOutNeighbor_olmezSongFirst_iff h q₁ p).mp (mem_outEquivClass_iff.mp hq₁)
      have h2 : q₂.1 = p.1 :=
        (sameOutNeighbor_olmezSongFirst_iff h q₂ p).mp (mem_outEquivClass_iff.mp hq₂)
      exact olmezSongVertex_ext (h1.trans h2.symm) heq
    · intro B hB
      exact ⟨⟨p.1, ⟨B, hB⟩⟩,
        mem_outEquivClass_iff.mpr ((sameOutNeighbor_olmezSongFirst_iff h _ p).mpr rfl), rfl⟩
  rw [hbij.ncard_eq, Set.ncard_coe_finset, h.card_blocks p.1]

end InOutEquivalent

end PaperLib.Digraph
