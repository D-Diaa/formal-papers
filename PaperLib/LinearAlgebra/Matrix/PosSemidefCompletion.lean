/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive Semidefinite Matrix Completions, Chordal Graphs, and Block-Arrow Sparsity

This module formalizes positive semidefinite completions of real symmetric matrices along simple
graph sparsity patterns, two-clique amalgamation via the Moore–Penrose pseudoinverse and
generalized Schur complements, the Grone–Johnson–Sá–Wolkowicz (1984) chordal completion theorem,
chordality and completability on block-arrow sparsity graphs, and concrete `Fin 4` benchmarks on
`SimpleGraph.diamondGraph` and `SimpleGraph.cycleGraph 4`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.AgreesOnGraph`: entrywise agreement of two square matrices on the diagonal and edges of a
  simple graph, with equivalence-relation, transpose, clique-submatrix, antitonicity, and extremal
  (`⊥` / `⊤`) properties.
- `Matrix.IsCliquePosSemidef`, `Matrix.HasPosSemidefCompletion`: clique-wise positive
  semidefiniteness and positive semidefinite completability on a simple graph.
- `Matrix.cycleIncompletableMatrix`: canonical clique-wise positive semidefinite yet incompletable
  matrix on `SimpleGraph.cycleGraph m` (`4 ≤ m`).
- `SimpleGraph.blockArrowGraph`: block-arrow (star-of-cliques) sparsity graph associated to a hub
  finset `S` and a family of leaf finsets `B`.
- `Matrix.diamondCompletionBenchmark`: explicit `Fin 4` separation matrix on
  `SimpleGraph.diamondGraph`.

## Main results

- `Matrix.HasPosSemidefCompletion.isCliquePosSemidef`: necessity of clique-wise positive
  semidefiniteness, together with pullback functoriality along embeddings and homomorphisms.
- `Matrix.exists_posSemidef_amalgamation`: two-clique positive semidefinite amalgamation on a
  finite vertex type covered by two finsets `C₁ ∪ C₂ = Finset.univ`.
- `Matrix.isCliquePosSemidef_cycleIncompletableMatrix`,
  `Matrix.not_hasPosSemidefCompletion_cycleIncompletableMatrix`: clique-wise positive
  semidefiniteness and non-completability of `Matrix.cycleIncompletableMatrix m` (`4 ≤ m`).
- `SimpleGraph.IsChordal.hasPosSemidefCompletion_iff_isCliquePosSemidef`,
  `SimpleGraph.exists_isCliquePosSemidef_and_not_hasPosSemidefCompletion_of_not_isChordal`,
  `SimpleGraph.isChordal_iff_forall_hasPosSemidefCompletion`: the Grone–Johnson–Sá–Wolkowicz
  chordal completion theorem.
- `SimpleGraph.isChordal_blockArrowGraph`, `SimpleGraph.isClique_blockArrowGraph_iff`,
  `Matrix.hasPosSemidefCompletion_blockArrowGraph_iff_diag_nonneg`,
  `Matrix.hasPosSemidefCompletion_blockArrowGraph_iff`: chordality, clique classification, and
  positive semidefinite completion criteria for block-arrow sparsity graphs.
- `SimpleGraph.diamondGraph_eq_blockArrowGraph`,
  `Matrix.not_posSemidef_diamondCompletionBenchmark`,
  `Matrix.hasPosSemidefCompletion_diamondCompletionBenchmark`,
  `Matrix.isCliquePosSemidef_diamondCompletionBenchmark`,
  `Matrix.isCliquePosSemidef_and_not_hasPosSemidefCompletion_cycleGraph_four`: `Fin 4` separation
  witnesses on the chordal diamond graph versus the non-chordal `4`-cycle.

## References

- R. D. Grone, C. R. Johnson, E. M. de Sá, and H. Wolkowicz, *Positive definite completions of
  partial Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124,
  `doi:10.1016/0024-3795(84)90207-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `ISBN 978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
- F. Zhang (ed.), *The Schur Complement and Its Applications*, Springer, 2005,
  `doi:10.1007/b105056`.
- A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, `ISBN 978-0-387-00293-4`, `doi:10.1007/b97366`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Graph-pattern matrix agreement -/

section AgreesOnGraph

variable {V W R : Type*}

/-- Two square matrices `B, A : Matrix V V R` agree on a simple graph `G` if they have identical
diagonal entries and identical entries on all edges of `G`. -/
@[expose] def AgreesOnGraph (G : SimpleGraph V) (B A : Matrix V V R) : Prop :=
  ∀ u v, (u = v ∨ G.Adj u v) → B u v = A u v

/-- Definitional expansion of `Matrix.AgreesOnGraph`. -/
lemma agreesOnGraph_def (G : SimpleGraph V) (B A : Matrix V V R) :
    AgreesOnGraph G B A = (∀ u v, (u = v ∨ G.Adj u v) → B u v = A u v) := rfl

@[simp, grind =]
theorem agreesOnGraph_iff {G : SimpleGraph V} {B A : Matrix V V R} :
    AgreesOnGraph G B A ↔ ∀ u v, (u = v ∨ G.Adj u v) → B u v = A u v := Iff.rfl

/-- Graph-pattern matrix agreement is reflexive. -/
@[refl] theorem AgreesOnGraph.refl (G : SimpleGraph V) (A : Matrix V V R) : AgreesOnGraph G A A :=
  fun _ _ _ ↦ rfl

/-- Graph-pattern matrix agreement is symmetric. -/
@[symm] theorem AgreesOnGraph.symm {G : SimpleGraph V} {B A : Matrix V V R}
    (h : AgreesOnGraph G B A) : AgreesOnGraph G A B := fun u v huv ↦ (h u v huv).symm

/-- Graph-pattern matrix agreement is transitive. -/
theorem AgreesOnGraph.trans {G : SimpleGraph V} {C B A : Matrix V V R}
    (h₁ : AgreesOnGraph G C B) (h₂ : AgreesOnGraph G B A) : AgreesOnGraph G C A :=
  fun u v huv ↦ (h₁ u v huv).trans (h₂ u v huv)

/-- Matrices agreeing on `G` have equal diagonal entries. -/
theorem AgreesOnGraph.diag_eq {G : SimpleGraph V} {B A : Matrix V V R}
    (h : AgreesOnGraph G B A) (u : V) : B u u = A u u := h u u (.inl rfl)

/-- Matrices agreeing on `G` have equal entries on every edge of `G`. -/
theorem AgreesOnGraph.eq_of_adj {G : SimpleGraph V} {B A : Matrix V V R}
    (h : AgreesOnGraph G B A) {u v : V} (hadj : G.Adj u v) : B u v = A u v := h u v (.inr hadj)

/-- Transposing both matrices preserves agreement on `G`. -/
theorem AgreesOnGraph.transpose {G : SimpleGraph V} {B A : Matrix V V R}
    (h : AgreesOnGraph G B A) : AgreesOnGraph G Bᵀ Aᵀ :=
  fun u v huv ↦ h v u (huv.imp Eq.symm fun hadj ↦ hadj.symm)

/-- Matrices agreeing on `G` have identical principal submatrices on every clique of `G`. -/
theorem AgreesOnGraph.submatrix_eq_of_isClique {G : SimpleGraph V} {B A : Matrix V V R}
    (h : AgreesOnGraph G B A) {s : Set V} (hs : G.IsClique s) :
    B.submatrix (Subtype.val : s → V) (Subtype.val : s → V) =
      A.submatrix (Subtype.val : s → V) (Subtype.val : s → V) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  exact (em (u = v)).elim (fun huv ↦ huv ▸ h.diag_eq u) fun huv ↦ h.eq_of_adj (hs hu hv huv)

/-- Antitonicity of `Matrix.AgreesOnGraph` in the graph order. -/
theorem AgreesOnGraph.anti {G H : SimpleGraph V} (hGH : G ≤ H) {B A : Matrix V V R}
    (h : AgreesOnGraph H B A) : AgreesOnGraph G B A :=
  fun u v huv ↦ h u v (huv.imp_right (@hGH u v))

/-- Pulling back along a graph homomorphism preserves matrix agreement. -/
theorem AgreesOnGraph.submatrix_hom {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    {B A : Matrix V V R} (h : AgreesOnGraph G B A) :
    AgreesOnGraph H (B.submatrix f f) (A.submatrix f f) :=
  fun u v huv ↦ h (f u) (f v) (huv.imp (congrArg f) fun hadj ↦ f.map_rel hadj)

/-- Agreement on the edgeless graph `⊥` is equivalent to equality of diagonal entries. -/
theorem agreesOnGraph_bot_iff {B A : Matrix V V R} :
    AgreesOnGraph ⊥ B A ↔ ∀ u, B u u = A u u :=
  ⟨fun h u ↦ h.diag_eq u, fun h u _ huv ↦ huv.elim (fun heq ↦ heq ▸ h u) False.elim⟩

/-- Agreement on the complete graph `⊤` is equivalent to full matrix equality. -/
theorem agreesOnGraph_top_iff {B A : Matrix V V R} : AgreesOnGraph ⊤ B A ↔ B = A :=
  ⟨fun h ↦ ext fun u v ↦ (em (u = v)).elim (fun heq ↦ heq ▸ h.diag_eq u) fun hne ↦
    h.eq_of_adj ((SimpleGraph.top_adj u v).mpr hne), fun h ↦ h ▸ AgreesOnGraph.refl ⊤ A⟩

end AgreesOnGraph

/-! ### 2. Clique-wise positive semidefiniteness and positive semidefinite completability -/

section CliquePosSemidef

variable {V W : Type*}

/-- A real matrix `A : Matrix V V ℝ` is clique-wise positive semidefinite on a simple graph `G` if
`A` is symmetric and every finite clique `s` of `G` has a positive semidefinite principal
submatrix `A.submatrix Subtype.val Subtype.val`. -/
@[expose] def IsCliquePosSemidef (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ ∀ s : Finset V, G.IsClique (s : Set V) →
    (A.submatrix (Subtype.val : s → V) Subtype.val).PosSemidef

/-- Definitional expansion of `Matrix.IsCliquePosSemidef`. -/
lemma isCliquePosSemidef_def (G : SimpleGraph V) (A : Matrix V V ℝ) :
    IsCliquePosSemidef G A = (A.IsSymm ∧ ∀ s : Finset V, G.IsClique (s : Set V) →
      (A.submatrix (Subtype.val : s → V) Subtype.val).PosSemidef) := rfl

@[simp, grind =]
theorem isCliquePosSemidef_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    IsCliquePosSemidef G A ↔ A.IsSymm ∧ ∀ s : Finset V, G.IsClique (s : Set V) →
      (A.submatrix (Subtype.val : s → V) Subtype.val).PosSemidef := Iff.rfl

/-- A real matrix `A : Matrix V V ℝ` admits a positive semidefinite completion on `G` if `A` is
symmetric and there exists a positive semidefinite matrix `B : Matrix V V ℝ` agreeing with `A` on
`G`. -/
@[expose] def HasPosSemidefCompletion (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ ∃ B : Matrix V V ℝ, B.PosSemidef ∧ AgreesOnGraph G B A

/-- Definitional expansion of `Matrix.HasPosSemidefCompletion`. -/
lemma hasPosSemidefCompletion_def (G : SimpleGraph V) (A : Matrix V V ℝ) :
    HasPosSemidefCompletion G A =
      (A.IsSymm ∧ ∃ B : Matrix V V ℝ, B.PosSemidef ∧ AgreesOnGraph G B A) := rfl

@[simp, grind =]
theorem hasPosSemidefCompletion_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    HasPosSemidefCompletion G A ↔
      A.IsSymm ∧ ∃ B : Matrix V V ℝ, B.PosSemidef ∧ AgreesOnGraph G B A := Iff.rfl

/-- Symmetry extracted from `Matrix.IsCliquePosSemidef`. -/
theorem IsCliquePosSemidef.isSymm {G : SimpleGraph V} {A : Matrix V V ℝ}
    (h : IsCliquePosSemidef G A) : A.IsSymm := h.1

/-- Principal submatrix positive semidefiniteness extracted from `Matrix.IsCliquePosSemidef`. -/
theorem IsCliquePosSemidef.posSemidef_submatrix {G : SimpleGraph V} {A : Matrix V V ℝ}
    (h : IsCliquePosSemidef G A) {s : Finset V} (hs : G.IsClique (s : Set V)) :
    (A.submatrix (Subtype.val : s → V) Subtype.val).PosSemidef := h.2 s hs

/-- Every clique-wise positive semidefinite matrix has nonnegative diagonal entries. -/
theorem IsCliquePosSemidef.diag_nonneg {G : SimpleGraph V} {A : Matrix V V ℝ}
    (h : IsCliquePosSemidef G A) (u : V) : 0 ≤ A u u :=
  (h.2 {u} (by simp)).diag_nonneg (i := ⟨u, Finset.mem_singleton_self u⟩)

/-- Symmetry extracted from `Matrix.HasPosSemidefCompletion`. -/
theorem HasPosSemidefCompletion.isSymm {G : SimpleGraph V} {A : Matrix V V ℝ}
    (h : HasPosSemidefCompletion G A) : A.IsSymm := h.1

/-- **Necessity of clique-wise positive semidefiniteness**: every matrix admitting a positive
semidefinite completion on `G` is clique-wise positive semidefinite on `G`. -/
theorem HasPosSemidefCompletion.isCliquePosSemidef {G : SimpleGraph V} {A : Matrix V V ℝ}
    (h : HasPosSemidefCompletion G A) : IsCliquePosSemidef G A := by
  rcases h with ⟨hSymm, B, hB, hBA⟩
  refine ⟨hSymm, fun s hs ↦ ?_⟩
  have heq := AgreesOnGraph.submatrix_eq_of_isClique hBA hs
  exact heq ▸ hB.submatrix Subtype.val

/-- Every real positive semidefinite matrix admits itself as a positive semidefinite completion on
any simple graph `G`. -/
theorem PosSemidef.hasPosSemidefCompletion {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A.PosSemidef) : HasPosSemidefCompletion G A :=
  ⟨isHermitian_iff_isSymm.mp hA.isHermitian, A, hA, AgreesOnGraph.refl G A⟩

/-- Antitonicity of `Matrix.IsCliquePosSemidef` in the graph order. -/
theorem IsCliquePosSemidef.anti {G H : SimpleGraph V} (hGH : G ≤ H) {A : Matrix V V ℝ}
    (h : IsCliquePosSemidef H A) : IsCliquePosSemidef G A := ⟨h.1, fun s hs ↦ h.2 s (hs.mono hGH)⟩

/-- Antitonicity of `Matrix.HasPosSemidefCompletion` in the graph order. -/
theorem HasPosSemidefCompletion.anti {G H : SimpleGraph V} (hGH : G ≤ H) {A : Matrix V V ℝ}
    (h : HasPosSemidefCompletion H A) : HasPosSemidefCompletion G A :=
  let ⟨hSymm, B, hB, hBA⟩ := h; ⟨hSymm, B, hB, AgreesOnGraph.anti hGH hBA⟩

/-- Pulling back along an induced graph embedding `f : H ↪g G` preserves clique-wise positive
semidefiniteness. -/
theorem IsCliquePosSemidef.submatrix_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {A : Matrix V V ℝ} (h : IsCliquePosSemidef G A) :
    IsCliquePosSemidef H (A.submatrix f f) := by
  refine ⟨h.1.submatrix f, fun s hs ↦ ?_⟩
  let s' : Finset V := s.map f.toEmbedding
  have hs' : G.IsClique (s' : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact f.map_adj_iff.mpr (hs ha hb (f.injective.ne_iff.mp hne))
  exact (h.2 s' hs').submatrix (fun x : s ↦ (⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ : s'))

/-- Pulling back along any graph homomorphism `f : H →g G` preserves positive semidefinite
completability. -/
theorem HasPosSemidefCompletion.submatrix_hom {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H →g G) {A : Matrix V V ℝ} (h : HasPosSemidefCompletion G A) :
    HasPosSemidefCompletion H (A.submatrix f f) :=
  let ⟨hSymm, B, hB, hBA⟩ := h
  ⟨hSymm.submatrix f, B.submatrix f f, hB.submatrix f, AgreesOnGraph.submatrix_hom f hBA⟩

end CliquePosSemidef

/-! ### 3. Generalized Schur complements and two-clique amalgamation -/

section Amalgamation

private lemma posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, rfl, rfl, hD.isHermitian⟩) fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, fromBlocks_mulVec, dotProduct_block]
  simp only [Function.star_sumElim, zero_mulVec, add_zero, zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

private lemma posSemidef_schur_and_mul_eq {m n : Type*} [Fintype m] [Finite n]
    {A P : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᴴ D).PosSemidef) (hP : P.IsHermitian) (hAPA : A * P * A = A) :
    A * P * B = B ∧ Bᴴ * P * A = Bᴴ ∧ (D - Bᴴ * P * B).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hC : Bᴴ * P * A = Bᴴ := hM.conjTranspose_mul_eq_of_mul_eq hAPA
  have hB : A * P * B = B := hM.mul_eq_of_mul_eq hP hAPA
  refine ⟨hB, hC, PosSemidef.of_dotProduct_mulVec_nonneg
    (hM.toBlocks₂₂.isHermitian.sub (isHermitian_conjTranspose_mul_mul B hP)) fun x ↦ ?_⟩
  have hquad := hM.dotProduct_mulVec_nonneg (Sum.elim (-((P * B) *ᵥ x)) x)
  have htop : A *ᵥ (-((P * B) *ᵥ x)) + B *ᵥ x = 0 := by
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hB, neg_add_cancel]
  have hbot : Bᴴ *ᵥ (-((P * B) *ᵥ x)) + D *ᵥ x = (D - Bᴴ * P * B) *ᵥ x := by
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, sub_mulVec, sub_eq_neg_add]
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, htop, hbot,
    dotProduct_block] at hquad
  simpa only [Function.star_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dotProduct_zero, zero_add] using hquad

/-- **Two-Clique Positive Semidefinite Amalgamation**: if a finite vertex type `V` is covered by
two finsets `C₁ ∪ C₂ = Finset.univ` and `A : Matrix V V ℝ` is symmetric with positive semidefinite
principal submatrices on `C₁` and `C₂`, then there exists a positive semidefinite matrix
`B : Matrix V V ℝ` agreeing with `A` on both `C₁ × C₁` and `C₂ × C₂`. -/
theorem exists_posSemidef_amalgamation {V : Type*} [Fintype V] [DecidableEq V]
    {C₁ C₂ : Finset V} (hcov : C₁ ∪ C₂ = Finset.univ)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (h₁ : (A.submatrix (Subtype.val : C₁ → V) Subtype.val).PosSemidef)
    (h₂ : (A.submatrix (Subtype.val : C₂ → V) Subtype.val).PosSemidef) :
    ∃ B : Matrix V V ℝ, B.PosSemidef ∧
      (∀ u ∈ C₁, ∀ v ∈ C₁, B u v = A u v) ∧
      (∀ u ∈ C₂, ∀ v ∈ C₂, B u v = A u v) := by
  -- Step 1: Partition `V = S ⊔ L ⊔ R` with `S = C₁ ∩ C₂`, `L = C₁ \ C₂`, and `R = C₂ \ C₁`.
  let S : Finset V := C₁ ∩ C₂; let L : Finset V := C₁ \ C₂; let R : Finset V := C₂ \ C₁
  let f₁ : S ⊕ L → C₁ := Sum.elim (fun x ↦ ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)
    (fun y ↦ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  let f₂ : S ⊕ R → C₂ := Sum.elim (fun x ↦ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
    (fun z ↦ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩)
  have hmemR {v : V} (hv₁ : v ∉ C₁) : v ∈ R :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hcov ▸ Finset.mem_univ v)).resolve_left hv₁, hv₁⟩
  let e : S ⊕ (L ⊕ R) ≃ V :=
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      invFun := fun v ↦ if hv₁ : v ∈ C₁ then
          if hv₂ : v ∈ C₂ then .inl ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩
          else .inr (.inl ⟨v, Finset.mem_sdiff.mpr ⟨hv₁, hv₂⟩⟩)
        else .inr (.inr ⟨v, hmemR hv₁⟩)
      left_inv := fun
        | .inl ⟨v, hv⟩ => by rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩; simp [h1, h2]
        | .inr (.inl ⟨v, hv⟩) => by rcases Finset.mem_sdiff.mp hv with ⟨h1, h2⟩; simp [h1, h2]
        | .inr (.inr ⟨v, hv⟩) => by rcases Finset.mem_sdiff.mp hv with ⟨_, h1⟩; simp [h1]
      right_inv := fun v ↦ by by_cases h1 : v ∈ C₁ <;> by_cases h2 : v ∈ C₂ <;> simp [h1, h2] }
  -- Step 2: Extract generalized Schur complements and absorption equations using `P = A_SS⁺`.
  let A_SS : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
  let A_SL : Matrix S L ℝ := A.submatrix Subtype.val Subtype.val
  let A_SR : Matrix S R ℝ := A.submatrix Subtype.val Subtype.val
  let A_LL : Matrix L L ℝ := A.submatrix Subtype.val Subtype.val
  let A_RR : Matrix R R ℝ := A.submatrix Subtype.val Subtype.val
  have hM₁ : (fromBlocks A_SS A_SL A_SLᴴ A_LL).PosSemidef := by
    have heq : fromBlocks A_SS A_SL A_SLᴴ A_LL =
        (A.submatrix (Subtype.val : C₁ → V) Subtype.val).submatrix f₁ f₁ := by
      ext i j; cases i <;> cases j <;> simp [A_SS, A_SL, A_LL, f₁, hA.apply]
    exact heq ▸ h₁.submatrix f₁
  have hM₂ : (fromBlocks A_SS A_SR A_SRᴴ A_RR).PosSemidef := by
    have heq : fromBlocks A_SS A_SR A_SRᴴ A_RR =
        (A.submatrix (Subtype.val : C₂ → V) Subtype.val).submatrix f₂ f₂ := by
      ext i j; cases i <;> cases j <;> simp [A_SS, A_SR, A_RR, f₂, hA.apply]
    exact heq ▸ h₂.submatrix f₂
  have hASS : A_SS.PosSemidef := hM₁.toBlocks₁₁
  let P : Matrix S S ℝ := A_SS.pinv
  have hAPA : A_SS * P * A_SS = A_SS := mul_pinv_mul_self A_SS
  have hP_herm : P.IsHermitian := by rw [IsHermitian, ← pinv_conjTranspose, hASS.isHermitian.eq]
  obtain ⟨hBSL, hCSL, hDL⟩ := posSemidef_schur_and_mul_eq hM₁ hP_herm hAPA
  obtain ⟨hBSR, hCSR, hDR⟩ := posSemidef_schur_and_mul_eq hM₂ hP_herm hAPA
  -- Step 3: Form the amalgamated positive semidefinite block matrix `M = Wᴴ * A_SS * W + Δ`.
  let W : Matrix S (S ⊕ (L ⊕ R)) ℝ := fromCols 1 (fromCols (P * A_SL) (P * A_SR))
  let Δ : Matrix (S ⊕ (L ⊕ R)) (S ⊕ (L ⊕ R)) ℝ :=
    fromBlocks 0 0 0 (fromBlocks (A_LL - A_SLᴴ * P * A_SL) 0 0 (A_RR - A_SRᴴ * P * A_SR))
  let M : Matrix (S ⊕ (L ⊕ R)) (S ⊕ (L ⊕ R)) ℝ := Wᴴ * A_SS * W + Δ
  have hM_psd : M.PosSemidef :=
    (hASS.conjTranspose_mul_mul_same W).add
      (posSemidef_fromBlocks_zero .zero (posSemidef_fromBlocks_zero hDL hDR))
  have hW_expand : Wᴴ * A_SS * W =
      fromBlocks A_SS (fromCols A_SL A_SR) (fromRows A_SLᴴ A_SRᴴ)
        (fromBlocks (A_SLᴴ * P * A_SL) (A_SLᴴ * P * A_SR)
          (A_SRᴴ * P * A_SL) (A_SRᴴ * P * A_SR)) := by
    have hP_SL : (P * A_SL)ᴴ = A_SLᴴ * P := by rw [conjTranspose_mul, hP_herm.eq]
    have hP_SR : (P * A_SR)ᴴ = A_SRᴴ * P := by rw [conjTranspose_mul, hP_herm.eq]
    have hWH : Wᴴ = fromRows 1 (fromRows (A_SLᴴ * P) (A_SRᴴ * P)) := by
      ext i j
      rcases i with i | (i | i)
      · simp [W, Matrix.one_apply, eq_comm]
      · exact congrFun₂ hP_SL i j
      · exact congrFun₂ hP_SR i j
    have h1 : Wᴴ * A_SS = fromRows A_SS (fromRows A_SLᴴ A_SRᴴ) := by
      rw [hWH, fromRows_mul, Matrix.one_mul, fromRows_mul, hCSL, hCSR]
    rw [h1]; dsimp only [W]
    rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one, mul_fromCols, fromRows_mul_fromCols]
    simp only [← Matrix.mul_assoc, hBSL, hBSR]
  have hM_blocks : M =
      fromBlocks A_SS (fromCols A_SL A_SR) (fromRows A_SLᴴ A_SRᴴ)
        (fromBlocks A_LL (A_SLᴴ * P * A_SR) (A_SRᴴ * P * A_SL) A_RR) := by
    dsimp only [M, Δ]; rw [hW_expand, fromBlocks_add, fromBlocks_add]; simp [add_sub_cancel]
  -- Step 4: Reindex `M` back along `e.symm` and verify agreement on `C₁ × C₁` and `C₂ × C₂`.
  refine ⟨M.submatrix e.symm e.symm, hM_psd.submatrix e.symm, ?_, ?_⟩
  · intro u hu₁ v hv₁
    simp only [submatrix_apply, hM_blocks]
    by_cases hu₂ : u ∈ C₂ <;> by_cases hv₂ : v ∈ C₂ <;>
      simp [e, hu₁, hu₂, hv₁, hv₂, A_SS, A_SL, A_LL, hA.apply]
  · intro u hu₂ v hv₂
    simp only [submatrix_apply, hM_blocks]
    by_cases hu₁ : u ∈ C₁ <;> by_cases hv₁ : v ∈ C₁ <;>
      simp [e, hu₁, hu₂, hv₁, hv₂, A_SS, A_SR, A_RR, hA.apply]

end Amalgamation

/-! ### 4. Cycle obstructions and induced-embedding pushforwards -/

section CycleObstruction

/-- The canonical `m × m` real symmetric matrix on `Fin m` with `1` on the diagonal, `-1` on the
closing pair `{0, m - 1}`, `+1` on all remaining cycle edges `{k, k + 1}`, and `0` elsewhere. -/
@[expose] def cycleIncompletableMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = 0) then -1
    else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 0

/-- Definitional expansion of `Matrix.cycleIncompletableMatrix`. -/
lemma cycleIncompletableMatrix_def (m : ℕ) :
    cycleIncompletableMatrix m = Matrix.of fun i j ↦
      if i = j then 1
      else if (i.val = 0 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = 0) then -1
      else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 0 := rfl

@[simp, grind =]
theorem cycleIncompletableMatrix_apply (m : ℕ) (i j : Fin m) :
    cycleIncompletableMatrix m i j =
      if i = j then 1
      else if (i.val = 0 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = 0) then -1
      else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 0 := rfl

/-- `Matrix.cycleIncompletableMatrix m` is symmetric for every `m : ℕ`. -/
theorem isSymm_cycleIncompletableMatrix (m : ℕ) : (cycleIncompletableMatrix m).IsSymm := by
  ext i j
  simp only [transpose_apply, cycleIncompletableMatrix_apply]
  have heq : (j = i) ↔ (i = j) := eq_comm
  have hclose : ((j.val = 0 ∧ i.val = m - 1) ∨ (j.val = m - 1 ∧ i.val = 0)) ↔
      ((i.val = 0 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = 0)) := by tauto
  simp only [heq, hclose, SimpleGraph.adj_comm]

private lemma not_adj_cycleGraph_sub_one_add_one {m : ℕ} [NeZero m] (hm : 4 ≤ m) (x : Fin m) :
    x - 1 ≠ x + 1 ∧ ¬ (SimpleGraph.cycleGraph m).Adj (x - 1) (x + 1) := by
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
  · have h2 := congrArg (· + 1) heq; rw [sub_add_cancel] at h2
    have h0 : (1 + 1 : Fin m) = 0 :=
      add_left_cancel (a := x) (by simpa [add_assoc] using h2.symm)
    have hval := congrArg Fin.val h0
    rw [Fin.val_add, h1m, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · rw [sub_add_cancel] at h1
      have h0 : (1 : Fin m) = 0 := add_left_cancel (a := x) (by simpa using h1)
      have hval := congrArg Fin.val h0; rw [h1m, Fin.val_zero] at hval; omega
    · have h3 := congrArg (· + 1) h2; rw [sub_add_cancel] at h3
      have h0 : (1 + 1 + 1 : Fin m) = 0 :=
        add_left_cancel (a := x) (by simpa [add_assoc] using h3.symm)
      have hval := congrArg Fin.val h0
      rw [Fin.val_add, Fin.val_add, h1m, Fin.val_zero, Nat.mod_add_mod,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma card_le_two_of_isClique_cycleGraph {m : ℕ} (hm : 4 ≤ m)
    {s : Finset (Fin m)} (hs : (SimpleGraph.cycleGraph m).IsClique (s : Set (Fin m))) :
    s.card ≤ 2 := by
  have : NeZero m := ⟨by omega⟩
  by_contra! hgt
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hadj_ab : (SimpleGraph.cycleGraph m).Adj a b := hs (hts (by simp)) (hts (by simp)) hab
  have hadj_ac : (SimpleGraph.cycleGraph m).Adj a c := hs (hts (by simp)) (hts (by simp)) hac
  have hadj_bc : (SimpleGraph.cycleGraph m).Adj b c := hs (hts (by simp)) (hts (by simp)) hbc
  have hnot_adj_neighbors := (not_adj_cycleGraph_sub_one_add_one hm a).2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hb_mem : b ∈ ({a - 1, a + 1} : Set (Fin (n + 2))) := by
    rwa [← SimpleGraph.cycleGraph_neighborSet]
  have hc_mem : c ∈ ({a - 1, a + 1} : Set (Fin (n + 2))) := by
    rwa [← SimpleGraph.cycleGraph_neighborSet]
  rcases hb_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl
  · exact hbc rfl
  · exact hnot_adj_neighbors hadj_bc
  · exact hnot_adj_neighbors hadj_bc.symm
  · exact hbc rfl

private lemma posSemidef_two_by_two_unit_diag {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    (Matrix.of ![![1, c], ![c, 1]]).PosSemidef := by
  have hsymm : (Matrix.of ![![1, c], ![c, 1]]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply,
    cons_val_zero, cons_val_one]
  rcases hc with rfl | rfl | rfl
  · nlinarith [sq_nonneg (x 0 - x 1)]
  · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 + x 1)]

/-- For every `m ≥ 4`, `Matrix.cycleIncompletableMatrix m` is clique-wise positive semidefinite on
`SimpleGraph.cycleGraph m`. -/
theorem isCliquePosSemidef_cycleIncompletableMatrix {m : ℕ} (hm : 4 ≤ m) :
    IsCliquePosSemidef (SimpleGraph.cycleGraph m) (cycleIncompletableMatrix m) := by
  refine ⟨isSymm_cycleIncompletableMatrix m, fun s hs ↦ ?_⟩
  have hcard := card_le_two_of_isClique_cycleGraph hm hs
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs; subst hcs
    exact PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_cycleIncompletableMatrix m).submatrix Subtype.val))
      fun x ↦ by simp [Subsingleton.elim x 0]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcs
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_cycleIncompletableMatrix m).submatrix Subtype.val))
      fun x ↦ ?_
    rw [star_trivial, dotProduct, Fintype.sum_unique, mulVec, dotProduct, Fintype.sum_unique]
    simp only [submatrix_apply, cycleIncompletableMatrix_apply, ↓reduceIte, one_mul]
    exact mul_self_nonneg _
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcs
    let e : Fin 2 ≃ ({a, b} : Finset (Fin m)) :=
      { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩]
        invFun := fun x ↦ if x.1 = a then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · simp
          · rcases Finset.mem_singleton.mp hxb with rfl; simp [hab.symm] }
    refine (posSemidef_submatrix_equiv e).mp ?_
    let c : ℝ := cycleIncompletableMatrix m a b
    have hc : c = -1 ∨ c = 0 ∨ c = 1 := by
      dsimp only [c, cycleIncompletableMatrix_apply]; split_ifs with h1
      · exact absurd h1 hab
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    have hsymm : cycleIncompletableMatrix m b a = c := (isSymm_cycleIncompletableMatrix m).apply a b
    have hmat : ((cycleIncompletableMatrix m).submatrix
        (Subtype.val : ({a, b} : Finset (Fin m)) → Fin m) Subtype.val).submatrix e e =
        Matrix.of ![![1, c], ![c, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hsymm | simp [e]
    rw [hmat]; exact posSemidef_two_by_two_unit_diag hc

/-- For every `m ≥ 4`, `Matrix.cycleIncompletableMatrix m` admits no positive semidefinite
completion on `SimpleGraph.cycleGraph m`. -/
theorem not_hasPosSemidefCompletion_cycleIncompletableMatrix {m : ℕ} (hm : 4 ≤ m) :
    ¬ HasPosSemidefCompletion (SimpleGraph.cycleGraph m) (cycleIncompletableMatrix m) := by
  have : NeZero m := ⟨by omega⟩
  rintro ⟨-, B, hB, hBA⟩
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hstep (k : ℕ) (hk : k + 1 < m) :
      B *ᵥ Pi.single (⟨k, by omega⟩ : Fin m) 1 = B *ᵥ Pi.single (⟨k + 1, hk⟩ : Fin m) 1 := by
    let u : Fin m := ⟨k, by omega⟩
    let v : Fin m := ⟨k + 1, hk⟩
    have huv_add : u + 1 = v := by ext; rw [Fin.val_add, h1m, Nat.mod_eq_of_lt hk]
    have hadj : (SimpleGraph.cycleGraph m).Adj u v :=
      huv_add ▸ TauCeti.cycleGraph_adj_add_one (m := m) (by omega) u
    have hBuu : B u u = 1 := by rw [hBA.diag_eq u]; simp
    have hBvv : B v v = 1 := by rw [hBA.diag_eq v]; simp
    have hBuv : B u v = 1 := by
      rw [hBA.eq_of_adj hadj, cycleIncompletableMatrix_apply]
      split_ifs with h1 h2
      · exact absurd h1 hadj.ne
      · dsimp [u, v] at h2; omega
      · rfl
    have hBvu : B v u = 1 := by rw [(isHermitian_iff_isSymm.mp hB.isHermitian).apply u v, hBuv]
    have hzero : star (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
        (B *ᵥ (Pi.single u 1 - Pi.single v 1)) = 0 := by
      rw [star_trivial, mulVec_sub, mulVec_single_one, mulVec_single_one, sub_dotProduct,
        dotProduct_sub, dotProduct_sub, single_dotProduct, single_dotProduct,
        single_dotProduct, single_dotProduct]
      simp [col_apply, hBuu, hBvv, hBuv, hBvu]
    have hdiff := hB.dotProduct_mulVec_zero_iff.mp hzero
    rwa [mulVec_sub, sub_eq_zero] at hdiff
  have hall (k : ℕ) (hk : k < m) :
      B *ᵥ Pi.single (⟨0, by omega⟩ : Fin m) 1 = B *ᵥ Pi.single (⟨k, hk⟩ : Fin m) 1 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep k hk)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i_last : Fin m := ⟨m - 1, by omega⟩
  have heq_col := congrFun (hall (m - 1) (by omega)) i₀
  rw [mulVec_single_one, mulVec_single_one, col_apply, col_apply] at heq_col
  have hB00 : B i₀ i₀ = 1 := by rw [hBA.diag_eq i₀]; simp
  have hadj_last : (SimpleGraph.cycleGraph m).Adj i_last i₀ := by
    have hadd : i_last + 1 = i₀ := by
      ext; rw [Fin.val_add, h1m]; dsimp [i_last, i₀]
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    exact hadd ▸ TauCeti.cycleGraph_adj_add_one (m := m) (by omega) i_last
  have hB0last : B i₀ i_last = -1 := by
    rw [hBA.eq_of_adj hadj_last.symm, cycleIncompletableMatrix_apply]
    split_ifs with h1 h2
    · exact absurd h1 hadj_last.symm.ne
    · rfl
    · exact absurd (.inl ⟨rfl, rfl⟩) h2
    · exact absurd (.inl ⟨rfl, rfl⟩) h2
  linarith

/-- **Zero-Padded Pushforward of Incompletable Matrices**: if `f : H ↪g G` is an induced graph
embedding from a finite simple graph `H` into `G` and `M` is clique-wise positive semidefinite on
`H` yet admits no positive semidefinite completion on `H`, then `G` likewise carries a clique-wise
positive semidefinite matrix admitting no positive semidefinite completion. -/
theorem exists_isCliquePosSemidef_and_not_hasPosSemidefCompletion_of_embedding
    {W V : Type*} [Finite W] {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    {M : Matrix W W ℝ} (hM : IsCliquePosSemidef H M) (hnM : ¬ HasPosSemidefCompletion H M) :
    ∃ A : Matrix V V ℝ, IsCliquePosSemidef G A ∧ ¬ HasPosSemidefCompletion G A := by
  classical
  let _ := Fintype.ofFinite W
  let Pf : Matrix W V ℝ := Matrix.of fun i v ↦ if f i = v then 1 else 0
  let A : Matrix V V ℝ := Pfᴴ * M * Pf
  have hPf_sub : Pf.submatrix id f = 1 := by
    ext i j; simp [Pf, Matrix.one_apply, f.injective.eq_iff]
  have hA_pull : A.submatrix f f = M := by
    have hsub : (Pfᴴ * M * Pf).submatrix f f = (Pf.submatrix id f)ᴴ * M * (Pf.submatrix id f) := by
      ext i j; simp [Matrix.mul_apply]
    rw [show A.submatrix f f = (Pfᴴ * M * Pf).submatrix f f from rfl, hsub, hPf_sub,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp
    (isHermitian_conjTranspose_mul_mul Pf (isHermitian_iff_isSymm.mpr hM.1))
  refine ⟨A, ⟨hA_symm, fun s hs ↦ ?_⟩, fun hcomp ↦ hnM (hA_pull ▸ hcomp.submatrix_hom f.toHom)⟩
  let t : Finset W := Finset.univ.filter fun i ↦ f i ∈ s
  have ht : H.IsClique (t : Set W) := fun a ha b hb hne ↦
    f.map_adj_iff.mp (hs (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (f.injective.ne hne))
  let E : Matrix W t ℝ := Matrix.of fun k i ↦ if k = i.1 then 1 else 0
  let Q : Matrix t s ℝ := Matrix.of fun i u ↦ if f i.1 = u.1 then 1 else 0
  have hPf_s : Pf.submatrix id (Subtype.val : s → V) = E * Q := by
    ext k u; simp only [submatrix_apply, id_eq, Pf, E, Q, Matrix.mul_apply, of_apply]
    by_cases hk : k ∈ t
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · rintro ⟨l, _⟩ _ hne; simp [show k ≠ l from fun h ↦ hne (Subtype.ext h.symm)]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · have hfk : f k ≠ u.1 := fun heq ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq ▸ u.2⟩)
      split_ifs with h1
      · exact absurd h1 hfk
      · exact (Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from fun h ↦ hk (h ▸ i.2)]).symm
  have hEME : Eᴴ * M * E = M.submatrix (Subtype.val : t → W) (Subtype.val : t → W) := by
    ext i j
    have hME (k : W) : (M * E) k j = M k j.1 := by
      simp only [Matrix.mul_apply, E, of_apply]
      rw [Finset.sum_eq_single j.1]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact (hj (Finset.mem_univ j.1)).elim
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, E, of_apply, hME,
      submatrix_apply]
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i.1)).elim
  have hsub : A.submatrix (Subtype.val : s → V) (Subtype.val : s → V) =
      Qᴴ * (M.submatrix (Subtype.val : t → W) (Subtype.val : t → W)) * Q := by
    have h1 : A.submatrix (Subtype.val : s → V) (Subtype.val : s → V) =
        (Pf.submatrix id (Subtype.val : s → V))ᴴ * M * (Pf.submatrix id (Subtype.val : s → V)) := by
      ext u v; simp [A, Matrix.mul_apply]
    rw [h1, hPf_s, conjTranspose_mul, ← hEME]; simp only [Matrix.mul_assoc]
  exact hsub ▸ (hM.2 t ht).conjTranspose_mul_mul_same Q

end CycleObstruction

end Matrix

/-! ### 5. The Grone–Johnson–Sá–Wolkowicz theorem and block-arrow sparsity graphs -/

namespace SimpleGraph

section GroneTheorem

private lemma hasPosSemidefCompletion_of_isChordal_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) {A : Matrix W W ℝ},
      Fintype.card W = n → G.IsChordal → A.IsCliquePosSemidef G → A.HasPosSemidefCompletion G
  | 0, W, _, G, A, hn, _, hA => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    exact ⟨hA.1, 0, .zero, fun u ↦ isEmptyElim u⟩
  | m + 1, W, _, G, A, hn, hG, hA => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    -- Step 1: Split `W` at a simplicial vertex `v₀` into `C₁ = {v₀} ∪ N(v₀)` and `C₂ = W \ {v₀}`.
    obtain ⟨v₀, hv₀⟩ := hG.exists_isSimplicial
    let N₀ : Finset W := (G.neighborSet v₀).toFinset
    let C₁ : Finset W := insert v₀ N₀
    let C₂ : Finset W := Finset.univ.erase v₀
    have hcov : C₁ ∪ C₂ = Finset.univ := by
      ext w; simp only [C₁, C₂, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_univ, and_true, iff_true]
      exact (em (w = v₀)).imp Or.inl id
    have hC₁_clique : G.IsClique (C₁ : Set W) := by
      rw [show (C₁ : Set W) = insert v₀ (G.neighborSet v₀) by simp [C₁, N₀], isClique_insert]
      exact ⟨isSimplicial_iff.mp hv₀, fun w hw _ ↦ hw⟩
    have hcard₂ : Fintype.card C₂ = m := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hn]
      rfl
    -- Step 2: Recursively complete `A` on the induced chordal subgraph `G[C₂]`.
    let G₂ : SimpleGraph C₂ := G.induce (C₂ : Set W)
    obtain ⟨-, B₂, hB₂_psd, hB₂_agrees⟩ := hasPosSemidefCompletion_of_isChordal_aux m G₂ hcard₂
      (hG.induce (C₂ : Set W)) (hA.submatrix_embedding (Embedding.induce (C₂ : Set W)))
    have hB₂_symm : B₂.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB₂_psd.isHermitian
    -- Step 3: Patch `A|_{C₁}` and `B₂` consistently along the clique overlap `C₁ ∩ C₂ = N(v₀)`.
    have hoverlap {u w : C₂} (hu : u.1 ∈ C₁) (hw : w.1 ∈ C₁) : B₂ u w = A u.1 w.1 := by
      have hu_adj : G.Adj v₀ u.1 :=
        Set.mem_toFinset.mp ((Finset.mem_insert.mp hu).resolve_left (Finset.mem_erase.mp u.2).1)
      have hw_adj : G.Adj v₀ w.1 :=
        Set.mem_toFinset.mp ((Finset.mem_insert.mp hw).resolve_left (Finset.mem_erase.mp w.2).1)
      exact (em (u = w)).elim (fun h ↦ h ▸ hB₂_agrees.diag_eq u) fun huw ↦
        hB₂_agrees.eq_of_adj ((isSimplicial_iff.mp hv₀) hu_adj hw_adj (Subtype.coe_ne_coe.mpr huw))
    let A' : Matrix W W ℝ := Matrix.of fun u w ↦
      if hu : u ∈ C₂ then if hw : w ∈ C₂ then B₂ ⟨u, hu⟩ ⟨w, hw⟩ else A u w else A u w
    have hA'_symm : A'.IsSymm := by
      ext u w; simp only [A', Matrix.transpose_apply, Matrix.of_apply]
      by_cases hu : u ∈ C₂ <;> by_cases hw : w ∈ C₂ <;> simp [hu, hw, hB₂_symm.apply, hA.1.apply]
    have hA'_C₁ : A'.submatrix (Subtype.val : C₁ → W) (Subtype.val : C₁ → W) =
        A.submatrix (Subtype.val : C₁ → W) (Subtype.val : C₁ → W) := by
      ext u w; simp only [A', Matrix.submatrix_apply, Matrix.of_apply]
      by_cases hu : u.1 ∈ C₂
      · by_cases hw : w.1 ∈ C₂
        · simp only [hu, hw, ↓reduceDIte]; exact hoverlap (u := ⟨u.1, hu⟩) (w := ⟨w.1, hw⟩) u.2 w.2
        · simp [hu, hw]
      · simp [hu]
    have hA'_C₂ : A'.submatrix (Subtype.val : C₂ → W) (Subtype.val : C₂ → W) = B₂ := by
      ext u w; simp [A', u.2, w.2]
    -- Step 4: Amalgamate `A'|_{C₁}` and `B₂` into a global PSD completion `B`.
    obtain ⟨B, hB_psd, hBC₁, hBC₂⟩ := Matrix.exists_posSemidef_amalgamation hcov hA'_symm
      (hA'_C₁ ▸ hA.2 C₁ hC₁_clique) (hA'_C₂ ▸ hB₂_psd)
    refine ⟨hA.1, B, hB_psd, fun u w huw ↦ ?_⟩
    have mem_C₁ {z : W} (hz : v₀ = z ∨ G.Adj v₀ z) : z ∈ C₁ :=
      hz.elim (fun h ↦ h ▸ Finset.mem_insert_self v₀ _) fun hadj ↦
        Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hadj)
    have hv₁ : v₀ ∈ C₁ := Finset.mem_insert_self v₀ _
    by_cases hu₂ : u ∈ C₂ <;> by_cases hw₂ : w ∈ C₂
    · rw [hBC₂ u hu₂ w hw₂]; simp only [A', Matrix.of_apply, hu₂, hw₂, ↓reduceDIte]
      exact huw.elim (fun h ↦ h ▸ hB₂_agrees.diag_eq ⟨u, hu₂⟩) fun hadj ↦ hB₂_agrees.eq_of_adj hadj
    · have hw_eq : w = v₀ := by simpa [C₂] using hw₂
      have hu₁ : u ∈ C₁ := mem_C₁ (hw_eq ▸ (huw.imp Eq.symm fun hadj ↦ hadj.symm))
      rw [hw_eq]; exact (hBC₁ u hu₁ v₀ hv₁).trans (congrFun₂ hA'_C₁ ⟨u, hu₁⟩ ⟨v₀, hv₁⟩)
    · have hu_eq : u = v₀ := by simpa [C₂] using hu₂
      have hw₁ : w ∈ C₁ := mem_C₁ (hu_eq ▸ huw)
      rw [hu_eq]; exact (hBC₁ v₀ hv₁ w hw₁).trans (congrFun₂ hA'_C₁ ⟨v₀, hv₁⟩ ⟨w, hw₁⟩)
    · have hu_eq : u = v₀ := by simpa [C₂] using hu₂
      have hw_eq : w = v₀ := by simpa [C₂] using hw₂
      rw [hu_eq, hw_eq]; exact (hBC₁ v₀ hv₁ v₀ hv₁).trans (congrFun₂ hA'_C₁ ⟨v₀, hv₁⟩ ⟨v₀, hv₁⟩)

/-- **Grone–Johnson–Sá–Wolkowicz Theorem (chordal sufficiency and equivalence)**: on any finite
chordal simple graph `G`, a real matrix `A` admits a positive semidefinite completion on `G` if and
only if `A` is clique-wise positive semidefinite on `G`. -/
theorem IsChordal.hasPosSemidefCompletion_iff_isCliquePosSemidef {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {A : Matrix V V ℝ} :
    A.HasPosSemidefCompletion G ↔ A.IsCliquePosSemidef G := by
  let _ := Fintype.ofFinite V
  exact ⟨Matrix.HasPosSemidefCompletion.isCliquePosSemidef,
    hasPosSemidefCompletion_of_isChordal_aux (Fintype.card V) G rfl hG⟩

/-- **Grone–Johnson–Sá–Wolkowicz Converse (obstruction on non-chordal graphs)**: every non-chordal
simple graph `G` (on an arbitrary vertex type `V`) carries a clique-wise positive semidefinite
real symmetric matrix that admits no positive semidefinite completion on `G`. -/
theorem exists_isCliquePosSemidef_and_not_hasPosSemidefCompletion_of_not_isChordal
    {V : Type*} {G : SimpleGraph V} (hG : ¬ G.IsChordal) :
    ∃ A : Matrix V V ℝ, A.IsCliquePosSemidef G ∧ ¬ A.HasPosSemidefCompletion G := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hG
  push Not at hG
  obtain ⟨m, hm, ⟨f⟩⟩ := hG
  exact Matrix.exists_isCliquePosSemidef_and_not_hasPosSemidefCompletion_of_embedding f
    (Matrix.isCliquePosSemidef_cycleIncompletableMatrix hm)
    (Matrix.not_hasPosSemidefCompletion_cycleIncompletableMatrix hm)

/-- **Grone–Johnson–Sá–Wolkowicz Theorem (1984)**: a simple graph `G` on a finite vertex type `V`
is chordal if and only if every clique-wise positive semidefinite real matrix on `G` admits a
positive semidefinite completion on `G`. -/
theorem isChordal_iff_forall_hasPosSemidefCompletion {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsChordal ↔
      ∀ A : Matrix V V ℝ, A.IsCliquePosSemidef G → A.HasPosSemidefCompletion G := by
  refine ⟨fun hG A hA ↦ hG.hasPosSemidefCompletion_iff_isCliquePosSemidef.mpr hA, fun hall ↦ ?_⟩
  by_contra hG
  obtain ⟨A, hA, hnA⟩ :=
    exists_isCliquePosSemidef_and_not_hasPosSemidefCompletion_of_not_isChordal hG
  exact hnA (hall A hA)

end GroneTheorem

/-! ### 6. Block-arrow sparsity graphs -/

section BlockArrowGraph

variable {V ι : Type*} [DecidableEq V]

/-- The block-arrow sparsity graph on `V` associated to a central hub finset `S : Finset V` and a
family of leaf finsets `B : ι → Finset V`: distinct vertices `u ≠ v` are adjacent iff both lie in
`S` or both lie in `S ∪ B j` for some index `j : ι`. -/
@[expose] def blockArrowGraph (S : Finset V) (B : ι → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ ∃ j, u ∈ S ∪ B j ∧ v ∈ S ∪ B j)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm fun ⟨j, hu, hv⟩ ↦ ⟨j, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.blockArrowGraph`. -/
lemma blockArrowGraph_def (S : Finset V) (B : ι → Finset V) :
    blockArrowGraph S B =
      { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ ∃ j, u ∈ S ∪ B j ∧ v ∈ S ∪ B j)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm fun ⟨j, hu, hv⟩ ↦ ⟨j, hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem blockArrowGraph_adj {S : Finset V} {B : ι → Finset V} {u v : V} :
    (blockArrowGraph S B).Adj u v ↔
      u ≠ v ∧ ((u ∈ S ∧ v ∈ S) ∨ ∃ j, u ∈ S ∪ B j ∧ v ∈ S ∪ B j) := Iff.rfl

/-- The hub `S` is a clique in `SimpleGraph.blockArrowGraph S B`. -/
theorem isClique_hub_blockArrowGraph (S : Finset V) (B : ι → Finset V) :
    (blockArrowGraph S B).IsClique (S : Set V) :=
  fun _ hu _ hv hne ↦ ⟨hne, .inl ⟨hu, hv⟩⟩

/-- Each hub-plus-leaf block `S ∪ B j` is a clique in `SimpleGraph.blockArrowGraph S B`. -/
theorem isClique_hub_union_blockArrowGraph (S : Finset V) (B : ι → Finset V) (j : ι) :
    (blockArrowGraph S B).IsClique ((S ∪ B j : Finset V) : Set V) :=
  fun _ hu _ hv hne ↦ ⟨hne, .inr ⟨j, hu, hv⟩⟩

/-- **Chordality of Block-Arrow Sparsity Graphs**: whenever the leaf complements `B i \ S` are
pairwise disjoint, `SimpleGraph.blockArrowGraph S B` is chordal (on any vertex type `V` and index
type `ι`). -/
theorem isChordal_blockArrowGraph {S : Finset V} {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i \ S) (B j \ S)) :
    (blockArrowGraph S B).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]; intro m hm; refine ⟨fun f ↦ ?_⟩
  have : NeZero m := ⟨by omega⟩
  have hex_notMem : ∃ x : Fin m, f x ∉ S := by
    by_contra! hall
    obtain ⟨hne, hnadj⟩ := Matrix.not_adj_cycleGraph_sub_one_add_one hm ⟨1, by omega⟩
    exact hnadj (f.map_adj_iff.mp ⟨f.injective.ne hne, .inl ⟨hall _, hall _⟩⟩)
  obtain ⟨x, hx⟩ := hex_notMem
  obtain ⟨hne, hnadj⟩ := Matrix.not_adj_cycleGraph_sub_one_add_one hm x
  have hadj_prev : (blockArrowGraph S B).Adj (f x) (f (x - 1)) := f.map_adj_iff.mpr (by
    simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) (x - 1)).symm)
  have hadj_next : (blockArrowGraph S B).Adj (f x) (f (x + 1)) :=
    f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) x)
  obtain ⟨j₁, hx₁, hprev₁⟩ := (hadj_prev.2).resolve_left fun h ↦ hx h.1
  obtain ⟨j₂, hx₂, hnext₂⟩ := (hadj_next.2).resolve_left fun h ↦ hx h.1
  have hxj₁ : f x ∈ B j₁ \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx₁).resolve_left hx, hx⟩
  have hxj₂ : f x ∈ B j₂ \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx₂).resolve_left hx, hx⟩
  have hj_eq : j₁ = j₂ := by_contra fun hne_j ↦
    Finset.disjoint_left.mp (hdisj j₁ j₂ hne_j) hxj₁ hxj₂
  exact hnadj (f.map_adj_iff.mp ⟨f.injective.ne hne, .inr ⟨j₁, hprev₁, hj_eq ▸ hnext₂⟩⟩)

/-- **Clique Classification of Block-Arrow Sparsity Graphs**: when the leaf complements `B i \ S`
are pairwise disjoint, a set `s : Set V` is a clique of `SimpleGraph.blockArrowGraph S B` if and
only if `s ⊆ S`, or `s ⊆ S ∪ B j` for some `j`, or `s` has at most one element. -/
theorem isClique_blockArrowGraph_iff {S : Finset V} {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i \ S) (B j \ S)) {s : Set V} :
    (blockArrowGraph S B).IsClique s ↔
      s ⊆ (S : Set V) ∨ (∃ j, s ⊆ ((S ∪ B j : Finset V) : Set V)) ∨ s.Subsingleton := by
  refine ⟨fun hs ↦ ?_, fun h ↦ ?_⟩
  · by_cases hsS : s ⊆ (S : Set V)
    · exact .inl hsS
    · by_cases hsub : s.Subsingleton
      · exact .inr (.inr hsub)
      · obtain ⟨u, hu, huS⟩ := Set.not_subset.mp hsS
        have hex_ne : ∃ w ∈ s, w ≠ u := by
          by_contra! hall; exact hsub fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
        obtain ⟨w, hw, hwu⟩ := hex_ne
        obtain ⟨j, huj, -⟩ := ((hs hu hw hwu.symm).2).resolve_left fun h ↦ huS h.1
        have huj_sdiff : u ∈ B j \ S :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp huj).resolve_left huS, huS⟩
        refine .inr (.inl ⟨j, fun v hv ↦ (em (v = u)).elim (fun hvu ↦ hvu ▸ huj) fun hvu ↦ ?_⟩)
        obtain ⟨k, huk, hvk⟩ := ((hs hu hv (Ne.symm hvu)).2).resolve_left fun h ↦ huS h.1
        have huk_sdiff : u ∈ B k \ S :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp huk).resolve_left huS, huS⟩
        have hjk : j = k := by_contra fun hne_jk ↦
          Finset.disjoint_left.mp (hdisj j k hne_jk) huj_sdiff huk_sdiff
        exact hjk ▸ hvk
  · rcases h with hsS | ⟨j, hsB⟩ | hsub
    · exact (isClique_hub_blockArrowGraph S B).subset hsS
    · exact (isClique_hub_union_blockArrowGraph S B j).subset hsB
    · exact fun a ha b hb hne ↦ (hne (hsub ha hb)).elim

end BlockArrowGraph

end SimpleGraph

namespace Matrix

section BlockArrowCompletion

variable {V ι : Type*} [Finite V] [DecidableEq V]

/-- **Positive Semidefinite Completion on Block-Arrow Sparsity Graphs (general vertex set)**: when
the leaf complements `B i \ S` are pairwise disjoint (with vertices outside `S ∪ ⋃ j, B j`
isolated), a symmetric matrix `A : Matrix V V ℝ` admits a positive semidefinite completion on
`SimpleGraph.blockArrowGraph S B` if and only if `A|_S` is positive semidefinite, every
`A|_{S ∪ B j}` is positive semidefinite, and all diagonal entries of `A` are nonnegative. -/
theorem hasPosSemidefCompletion_blockArrowGraph_iff_diag_nonneg {S : Finset V} {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i \ S) (B j \ S))
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.HasPosSemidefCompletion (SimpleGraph.blockArrowGraph S B) ↔
      (A.submatrix (Subtype.val : S → V) Subtype.val).PosSemidef ∧
        (∀ j, (A.submatrix (Subtype.val : ↥(S ∪ B j) → V) Subtype.val).PosSemidef) ∧
        ∀ v, 0 ≤ A v v := by
  rw [(SimpleGraph.isChordal_blockArrowGraph hdisj).hasPosSemidefCompletion_iff_isCliquePosSemidef,
    isCliquePosSemidef_iff]
  refine ⟨fun ⟨_, hcl⟩ ↦ ⟨hcl S (SimpleGraph.isClique_hub_blockArrowGraph S B),
      fun j ↦ hcl (S ∪ B j) (SimpleGraph.isClique_hub_union_blockArrowGraph S B j),
      fun v ↦ IsCliquePosSemidef.diag_nonneg ⟨hA, hcl⟩ v⟩,
    fun ⟨hS, hB, hdiag⟩ ↦ ⟨hA, fun t ht ↦ ?_⟩⟩
  rcases (SimpleGraph.isClique_blockArrowGraph_iff hdisj).mp ht with htS | ⟨j, htB⟩ | hsub
  · let g : t → S := fun x ↦ ⟨x.1, htS x.2⟩
    exact hS.submatrix g
  · let g : t → ↥(S ∪ B j) := fun x ↦ ⟨x.1, htB x.2⟩
    exact (hB j).submatrix g
  · have : Subsingleton t := ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hA.submatrix Subtype.val)) fun x ↦ ?_
    rcases isEmpty_or_nonempty t with hempty | ⟨⟨v, hv⟩⟩
    · simp [Subsingleton.elim x 0]
    · let u₀ : t := ⟨v, hv⟩
      have : Unique t := uniqueOfSubsingleton u₀
      have hdef : (default : t) = u₀ := Subsingleton.elim _ _
      rw [star_trivial, dotProduct, Fintype.sum_unique, mulVec, dotProduct, Fintype.sum_unique,
        hdef]
      simp only [submatrix_apply, u₀]
      nlinarith [sq_nonneg (x ⟨v, hv⟩), hdiag v]

/-- **Positive Semidefinite Completion on Covered Block-Arrow Sparsity Graphs**: when the leaf
complements `B i \ S` are pairwise disjoint and `S` together with the blocks `B j` covers `V`, a
symmetric matrix `A : Matrix V V ℝ` admits a positive semidefinite completion on
`SimpleGraph.blockArrowGraph S B` if and only if `A|_S` and every `A|_{S ∪ B j}` are positive
semidefinite. -/
theorem hasPosSemidefCompletion_blockArrowGraph_iff {S : Finset V} {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i \ S) (B j \ S))
    (hcov : ∀ v : V, v ∈ S ∨ ∃ j, v ∈ B j)
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.HasPosSemidefCompletion (SimpleGraph.blockArrowGraph S B) ↔
      (A.submatrix (Subtype.val : S → V) Subtype.val).PosSemidef ∧
        ∀ j, (A.submatrix (Subtype.val : ↥(S ∪ B j) → V) Subtype.val).PosSemidef := by
  rw [hasPosSemidefCompletion_blockArrowGraph_iff_diag_nonneg hdisj hA]
  refine ⟨fun ⟨hS, hB, _⟩ ↦ ⟨hS, hB⟩, fun ⟨hS, hB⟩ ↦ ⟨hS, hB, fun v ↦ ?_⟩⟩
  rcases hcov v with hvS | ⟨j, hvB⟩
  · exact hS.diag_nonneg (i := ⟨v, hvS⟩)
  · exact (hB j).diag_nonneg (i := ⟨v, Finset.mem_union_right S hvB⟩)

end BlockArrowCompletion

end Matrix

/-! ### 7. Concrete `Fin 4` separation witnesses (`diamondGraph` vs `cycleGraph 4`) -/

namespace SimpleGraph

/-- `SimpleGraph.diamondGraph` on `Fin 4` coincides with the block-arrow sparsity graph with hub
`{1, 2}` and singleton leaves `{0}` and `{3}`. -/
theorem diamondGraph_eq_blockArrowGraph :
    diamondGraph = blockArrowGraph ({1, 2} : Finset (Fin 4)) ![{0}, {3}] := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [diamondGraph_adj, blockArrowGraph_adj]

end SimpleGraph

namespace Matrix

/-- The `4 × 4` real symmetric benchmark matrix on `Fin 4` with `1` on the diagonal and all five
edges of `SimpleGraph.diamondGraph`, and `-1` on the non-edge `{0, 3}`. -/
@[expose] def diamondCompletionBenchmark : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, 1]]

/-- Definitional expansion of `Matrix.diamondCompletionBenchmark`. -/
lemma diamondCompletionBenchmark_def :
    diamondCompletionBenchmark =
      Matrix.of ![![1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, 1]] := rfl

@[simp, grind =]
theorem diamondCompletionBenchmark_apply (i j : Fin 4) :
    diamondCompletionBenchmark i j =
      ![![1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, 1]] i j := rfl

/-- `Matrix.diamondCompletionBenchmark` is not itself positive semidefinite. -/
theorem not_posSemidef_diamondCompletionBenchmark : ¬ diamondCompletionBenchmark.PosSemidef := by
  intro hpsd
  have h := hpsd.dotProduct_mulVec_nonneg ![1, -1, 0, 1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four,
    diamondCompletionBenchmark_apply] at h
  norm_num at h

/-- `Matrix.diamondCompletionBenchmark` admits a positive semidefinite completion on
`SimpleGraph.diamondGraph` (explicitly witnessed by the rank-`1` all-ones matrix). -/
theorem hasPosSemidefCompletion_diamondCompletionBenchmark :
    diamondCompletionBenchmark.HasPosSemidefCompletion SimpleGraph.diamondGraph := by
  refine ⟨?_, Matrix.of fun _ _ ↦ (1 : ℝ), TauCeti.posSemidef_const_one, fun u v huv ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.diamondGraph_adj]

/-- `Matrix.diamondCompletionBenchmark` is clique-wise positive semidefinite on
`SimpleGraph.diamondGraph`. -/
theorem isCliquePosSemidef_diamondCompletionBenchmark :
    diamondCompletionBenchmark.IsCliquePosSemidef SimpleGraph.diamondGraph :=
  hasPosSemidefCompletion_diamondCompletionBenchmark.isCliquePosSemidef

/-- On the non-chordal `4`-cycle `SimpleGraph.cycleGraph 4`, `Matrix.cycleIncompletableMatrix 4`
is clique-wise positive semidefinite yet admits no positive semidefinite completion. -/
theorem isCliquePosSemidef_and_not_hasPosSemidefCompletion_cycleGraph_four :
    (cycleIncompletableMatrix 4).IsCliquePosSemidef (SimpleGraph.cycleGraph 4) ∧
      ¬ (cycleIncompletableMatrix 4).HasPosSemidefCompletion (SimpleGraph.cycleGraph 4) :=
  ⟨isCliquePosSemidef_cycleIncompletableMatrix le_rfl,
    not_hasPosSemidefCompletion_cycleIncompletableMatrix le_rfl⟩

end Matrix
