module

public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeForward

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform Tree-Collapse Moves

Provides the core mutation sequences that collapse unicyclic `3`-cycle and `4`-cycle tree
extensions to trees, together with path-tail reorientation and local core edge-count lemmas.

## Main results

* `PaperLib.ClusterAlgebra.diagramGraph_matMutWord_connected`: connectedness is preserved by
  matrix mutation.
* `PaperLib.ClusterAlgebra.edgeCard_matMutWord_core`: local core edge-count formula for mutations
  whose support has no edges leaving an embedded finite core.
* `PaperLib.ClusterAlgebra.exists_orient_path_tail`, `PaperLib.ClusterAlgebra.exists_orient_leaf`:
  reorienting a path tail or leaf while preserving the diagram graph and all other entries.
* `PaperLib.ClusterAlgebra.exists_tree_of_single_triangle_tail`: Move (1), collapsing a single
  `3`-cycle with a path tail.
* `PaperLib.ClusterAlgebra.exists_tree_of_four_cycle_tail`: Move (2), collapsing a single
  `4`-cycle with a degree-`2` vertex and an adjacent path tail.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Section 9. DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 1. Connectedness, Local Core Edge Count, and Path-Tail Orientation -/

section CoreAndTail

private abbrev matMut {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  TauCeti.matrixMutation (Function.Embedding.refl K) B k

private lemma matMut_skew {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (k : K) : (matMut B k)ᵀ = -matMut B k := by
  simpa [matMutWord_cons] using matMutWord_skew hSkew [k]

private lemma skew_symm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private lemma skew_diag {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i : K) :
    B i i = 0 := by
  have := skew_symm hSkew i i; omega

private lemma edgeCard_congr {K : Type*} [Fintype K] {G₁ G₂ : SimpleGraph K}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; congr 1; ext e; simp

private lemma fin_cons_inj {K : Type*} {n : ℕ} {x : K} {f : Fin n → K}
    (hx : ∀ i, x ≠ f i) (hf : Function.Injective f) :
    Function.Injective (Matrix.vecCons x f) := by
  intro a b
  refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro h
  · rfl
  · exact absurd h (hx b')
  · exact absurd h.symm (hx a')
  · exact congrArg Fin.succ (hf h)

private lemma matMut_apply_left {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k j : K) :
    matMut B k k j = -B k j := by
  simp [matMut, TauCeti.matrixMutation_apply]

private lemma matMut_apply_right {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k i : K) :
    matMut B k i k = -B i k := by
  simp

private lemma matMut_apply_of_zero {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    {k i j : K} (hik : i ≠ k) (hjk : j ≠ k) (h0 : B i k = 0 ∨ B k j = 0) :
    matMut B k i j = B i j := by
  have hcond : ¬(i = k ∨ j = k) := by tauto
  simp only [matMut, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hcond,
    ↓reduceIte]
  rcases h0 with h | h <;> simp [h]

private lemma diagramGraph_matMut_connected {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (hConn : (TauCeti.diagramGraph B).Connected) (k : K) :
    (TauCeti.diagramGraph (matMut B k)).Connected := by
  have hSk' := matMut_skew hSkew k
  refine { preconnected := fun u v ↦ ?_, nonempty := hConn.nonempty }
  obtain ⟨p⟩ := hConn u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    have hab' : B a b ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp hab
    by_cases h' : matMut B k a b ≠ 0
    · exact SimpleGraph.Adj.reachable ((diagramGraph_adj_iff_ne_zero hSk').mpr h')
    · push Not at h'
      have hak : a ≠ k := by
        rintro rfl; rw [matMut_apply_left] at h'; exact hab' (by omega)
      have hbk : b ≠ k := by
        rintro rfl; rw [matMut_apply_right] at h'; exact hab' (by omega)
      have h1 : B a k ≠ 0 := by
        intro h0; rw [matMut_apply_of_zero hak hbk (Or.inl h0)] at h'; exact hab' h'
      have h2 : B k b ≠ 0 := by
        intro h0; rw [matMut_apply_of_zero hak hbk (Or.inr h0)] at h'; exact hab' h'
      have hadj1 : (TauCeti.diagramGraph (matMut B k)).Adj a k :=
        (diagramGraph_adj_iff_ne_zero hSk').mpr (by rw [matMut_apply_right]; omega)
      have hadj2 : (TauCeti.diagramGraph (matMut B k)).Adj k b :=
        (diagramGraph_adj_iff_ne_zero hSk').mpr (by rw [matMut_apply_left]; omega)
      exact hadj1.reachable.trans hadj2.reachable

/-- Matrix mutation along any word preserves connectedness of the diagram graph of a
skew-symmetric exchange matrix. -/
theorem diagramGraph_matMutWord_connected {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (hConn : (TauCeti.diagramGraph B).Connected) (w : List K) :
    (TauCeti.diagramGraph (matMutWord B w)).Connected := by
  induction w generalizing B with
  | nil => simpa [matMutWord_nil] using hConn
  | cons k ws ih =>
    rw [matMutWord_cons]
    exact ih (matMut_skew hSkew k) (diagramGraph_matMut_connected hSkew hConn k)

/-- Mutating along vertices inside an embedded core with no external neighbors restricts to core
mutation and leaves all entries touching the exterior unchanged. -/
theorem matMutWord_submatrix_emb_core {K : Type*} [DecidableEq K] {m : ℕ}
    (emb : Fin m ↪ K) {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (w : List (Fin m))
    (hclosed : ∀ k ∈ w, ∀ x : K, x ∉ Set.range emb → B (emb k) x = 0) :
    (∀ i j : Fin m,
      matMutWord B (w.map emb) (emb i) (emb j) = matMutWord (B.submatrix emb emb) w i j) ∧
    (∀ u v : K, (u ∉ Set.range emb ∨ v ∉ Set.range emb) →
      matMutWord B (w.map emb) u v = B u v) := by
  induction w generalizing B with
  | nil => exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | cons k ws ih =>
    have hSk1 := matMut_skew hSkew (emb k)
    have hstep_out : ∀ u v : K, (u ∉ Set.range emb ∨ v ∉ Set.range emb) →
        matMut B (emb k) u v = B u v := by
      intro u v huv
      have hk_in : emb k ∈ Set.range emb := ⟨k, rfl⟩
      rcases huv with hu | hv
      · have huk : u ≠ emb k := fun h ↦ hu (h ▸ hk_in)
        have h0 : B u (emb k) = 0 := by
          rw [skew_symm hSkew]; simp [hclosed k (by simp) u hu]
        by_cases hvk : v = emb k
        · subst hvk; rw [matMut_apply_right, h0, neg_zero]
        · exact matMut_apply_of_zero huk hvk (Or.inl h0)
      · have hvk : v ≠ emb k := fun h ↦ hv (h ▸ hk_in)
        have h0 : B (emb k) v = 0 := hclosed k (by simp) v hv
        by_cases huk : u = emb k
        · subst huk; rw [matMut_apply_left, h0, neg_zero]
        · exact matMut_apply_of_zero huk hvk (Or.inr h0)
    have hstep_in : ∀ i j : Fin m,
        matMut B (emb k) (emb i) (emb j) = matMut (B.submatrix emb emb) k i j := by
      intro i j
      simp only [matMut, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
        Matrix.submatrix_apply, emb.injective.eq_iff]
    have hclosed' : ∀ k' ∈ ws, ∀ x : K, x ∉ Set.range emb →
        matMut B (emb k) (emb k') x = 0 := fun k' hk' x hx ↦ by
      rw [hstep_out (emb k') x (Or.inr hx)]
      exact hclosed k' (by simp [hk']) x hx
    obtain ⟨hin, hout⟩ := ih hSk1 hclosed'
    have hsub : (matMut B (emb k)).submatrix emb emb = matMut (B.submatrix emb emb) k := by
      ext i j; exact hstep_in i j
    refine ⟨fun i j ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [List.map_cons, matMutWord_cons, matMutWord_cons, hin i j, hsub]
    · rw [List.map_cons, matMutWord_cons, hout u v huv, hstep_out u v huv]

/-- **Local Core Edge-Count Formula**: if every vertex mutated by `w` lies in an embedded finite
core `emb : Fin m ↪ K` and has no neighbors outside `Set.range emb`, then the change in the total
edge count of `diagramGraph B` equals the change in the edge count of the induced submatrix on
`emb`. -/
theorem edgeCard_matMutWord_core {K : Type*} [Fintype K] [DecidableEq K] {m : ℕ}
    (emb : Fin m ↪ K) {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (w : List (Fin m))
    (hclosed : ∀ k ∈ w, ∀ x : K, x ∉ Set.range emb → B (emb k) x = 0) :
    let B' := matMutWord B (w.map emb)
    let C := B.submatrix emb emb
    let C' := matMutWord C w
    (TauCeti.diagramGraph B').edgeFinset.card + (TauCeti.diagramGraph C).edgeFinset.card =
      (TauCeti.diagramGraph B).edgeFinset.card + (TauCeti.diagramGraph C').edgeFinset.card := by
  classical
  intro B' C C'
  have hSk' := matMutWord_skew hSkew (w.map emb)
  have hSkC : Cᵀ = -C := by
    ext i j; simpa [C, Matrix.submatrix_apply] using skew_symm hSkew (emb i) (emb j)
  have hSkC' := matMutWord_skew hSkC w
  obtain ⟨hin, hout⟩ := matMutWord_submatrix_emb_core emb hSkew w hclosed
  let inR : Sym2 K → Prop := fun e ↦ ∀ x ∈ e, x ∈ Set.range emb
  have hsplit : ∀ (M : Matrix K K ℤ),
      (TauCeti.diagramGraph M).edgeFinset.card =
        ((TauCeti.diagramGraph M).edgeFinset.filter inR).card +
        ((TauCeti.diagramGraph M).edgeFinset.filter (fun e ↦ ¬inR e)).card := fun M ↦
    (Finset.card_filter_add_card_filter_not inR).symm
  have hout_eq :
      ((TauCeti.diagramGraph B').edgeFinset.filter (fun e ↦ ¬inR e)) =
      ((TauCeti.diagramGraph B).edgeFinset.filter (fun e ↦ ¬inR e)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [diagramGraph_adj_iff_ne_zero hSk', diagramGraph_adj_iff_ne_zero hSkew]
      refine and_congr_left fun hnot ↦ ?_
      have huv : u ∉ Set.range emb ∨ v ∉ Set.range emb := by
        by_contra h; push Not at h; apply hnot; intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact h.1; exact h.2]
      change matMutWord B (w.map emb) u v ≠ 0 ↔ B u v ≠ 0
      rw [hout u v huv]
  have hin_card : ∀ (M : Matrix K K ℤ) (N : Matrix (Fin m) (Fin m) ℤ),
      Mᵀ = -M → Nᵀ = -N → (∀ i j, M (emb i) (emb j) = N i j) →
      ((TauCeti.diagramGraph M).edgeFinset.filter inR).card =
        (TauCeti.diagramGraph N).edgeFinset.card := by
    intro M N hSkM hSkN hMN
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_ |>.symm
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          diagramGraph_adj_iff_ne_zero hSkN] at he
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet,
            diagramGraph_adj_iff_ne_zero hSkM, hMN]
          exact he
        · intro x hx
          rw [Sym2.map_mk] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact ⟨_, rfl⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective emb.injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          diagramGraph_adj_iff_ne_zero hSkM] at he
        obtain ⟨i, hi⟩ := he.2 u (Sym2.mem_mk_left u v)
        obtain ⟨j, hj⟩ := he.2 v (Sym2.mem_mk_right u v)
        refine ⟨s(i, j), ?_, by rw [Sym2.map_mk, hi, hj]⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          diagramGraph_adj_iff_ne_zero hSkN, ← hMN, hi, hj]
        exact he.1
  have h1 := hsplit B'
  have h2 := hsplit B
  have h3 := hin_card B' C' hSk' hSkC' hin
  have h4 := hin_card B C hSkew hSkC (fun _ _ ↦ rfl)
  rw [hout_eq] at h1
  omega

/-- Computable single-step matrix mutation on `Fin n` (for `decide` on small cores). -/
@[expose] def mutStepFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = k ∨ j = k then -M i j
    else M i j + (M i k ⊔ 0) * (M k j ⊔ 0) - ((-M i k) ⊔ 0) * ((-M k j) ⊔ 0)

/-- Computable iterated matrix mutation on `Fin n` along a mutation word. -/
@[expose] def mutStepsFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => M
  | k :: w => mutStepsFin (mutStepFin M k) w

/-- `matMutWord` agrees with the computable `mutStepsFin` on `Fin n`. -/
theorem matMutWord_eq_mutStepsFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (w : List (Fin n)) : matMutWord M w = mutStepsFin M w := by
  induction w generalizing M with
  | nil => rfl
  | cons k w ih =>
    rw [matMutWord_cons, mutStepsFin, ← ih]
    congr 1; ext i j
    simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, mutStepFin,
      Matrix.of_apply, posPart_def, negPart_def]

/-- Number of nonzero strictly upper-triangular entries of a `Fin m` integer matrix. -/
@[expose] def nonzeroUpperCard {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ M p.1 p.2 ≠ 0).card

private lemma edgeFinset_card_eq_nonzeroUpperCard {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (hSkew : Mᵀ = -M) :
    (TauCeti.diagramGraph M).edgeFinset.card = nonzeroUpperCard M := by
  classical
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ |>.symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, diagramGraph_adj_iff_ne_zero hSkew]
    exact hp.2
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact absurd (h1 ▸ hp.1) (not_lt.mpr (le_of_lt (h2 ▸ hq.1)))
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        diagramGraph_adj_iff_ne_zero hSkew] at he
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨(i, j), by simp [hij, he], rfl⟩
      · exfalso; have := skew_symm hSkew i i; omega
      · refine ⟨(j, i), by simp [hji, skew_symm hSkew i j, he], Sym2.eq_swap⟩

/-- Local core edge-count formula expressed via the computable `nonzeroUpperCard`. -/
theorem edgeCard_matMutWord_core_upper {K : Type*} [Fintype K] [DecidableEq K] {m : ℕ}
    (emb : Fin m ↪ K) {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (w : List (Fin m))
    (hclosed : ∀ k ∈ w, ∀ x : K, x ∉ Set.range emb → B (emb k) x = 0) :
    (TauCeti.diagramGraph (matMutWord B (w.map emb))).edgeFinset.card +
      nonzeroUpperCard (B.submatrix emb emb) =
    (TauCeti.diagramGraph B).edgeFinset.card +
      nonzeroUpperCard (mutStepsFin (B.submatrix emb emb) w) := by
  have hSkC : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
    ext i j; simpa [Matrix.submatrix_apply] using skew_symm hSkew (emb i) (emb j)
  have hEC := edgeCard_matMutWord_core emb hSkew w hclosed
  dsimp only at hEC
  rw [edgeFinset_card_eq_nonzeroUpperCard hSkC,
    edgeFinset_card_eq_nonzeroUpperCard (matMutWord_skew hSkC w),
    matMutWord_eq_mutStepsFin] at hEC
  exact hEC

/-- A connected diagram graph with `|E| + 1 = |K|` is a tree. -/
theorem isTree_of_connected_and_edgeCard {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card + 1 = Fintype.card K) :
    (TauCeti.diagramGraph B).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hConn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact hcard

private lemma isAcyclic_path_submatrix {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) {r : ℕ} (t : Fin (r + 1) → K) (ht_inj : Function.Injective t)
    (ht_adj : ∀ (i : Fin r) (x : K),
      B (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) :
    let S : Finset K := Finset.univ.image (fun i : Fin r ↦ t i.castSucc)
    (TauCeti.diagramGraph
      (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)).IsAcyclic := by
  classical
  intro S
  let G := TauCeti.diagramGraph (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)
  have hSkS : (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)ᵀ =
      -(B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val) := by
    ext a b; simpa [Matrix.submatrix_apply] using skew_symm hSkew a.val b.val
  let e : Fin r ≃ {x // x ∈ S} :=
    Equiv.ofBijective
      (fun i ↦ ⟨t i.castSucc, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun a b hab ↦ Fin.castSucc_injective _ (ht_inj (congrArg Subtype.val hab)),
       fun ⟨x, hx⟩ ↦ by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  have hiso : G ≃g SimpleGraph.pathGraph r :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro a b
        have ha : e (e.symm a) = a := e.apply_symm_apply a
        have hb : e (e.symm b) = b := e.apply_symm_apply b
        rw [← ha, ← hb]
        simp only [Equiv.symm_apply_apply]
        change (SimpleGraph.pathGraph r).Adj (e.symm a) (e.symm b) ↔
          G.Adj (e (e.symm a)) (e (e.symm b))
        rw [SimpleGraph.pathGraph_adj, diagramGraph_adj_iff_ne_zero hSkS]
        let i := e.symm a; let j := e.symm b
        change (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ B (t i.castSucc) (t j.castSucc) ≠ 0
        rw [ht_adj i (t j.castSucc)]
        constructor
        · rintro (h1 | h2)
          · left; congr 1; ext; exact h1.symm
          · right; refine ⟨by omega, ?_⟩; congr 1; ext; simp only [Fin.val_castSucc]; omega
        · rintro (h1 | ⟨hpos, h2⟩)
          · left; have := congrArg Fin.val (ht_inj h1); simp at this; omega
          · right; have := congrArg Fin.val (ht_inj h2); simp at this; omega }
  have hpath_acyc : (SimpleGraph.pathGraph r).IsAcyclic := by
    cases r with
    | zero => intro v p hp; exact Fin.elim0 v
    | succ r' => exact (SimpleGraph.isTree_pathGraph_add_one r').isAcyclic
  exact hiso.isAcyclic_iff.mpr hpath_acyc

/-- Orienting a path tail `t 0 - t 1 - ... - t s` attached to the rest of the graph only at `t s`:
a mutation word supported strictly inside `{t 0, ..., t (s - 1)}` achieves any prescribed signs
`ε : Fin s → ℤ` (`ε i ∈ {1, -1}`) along the tail while preserving the diagram graph and
leaving all other entries unchanged. -/
theorem exists_orient_path_tail {K : Type*} [DecidableEq K] :
    ∀ (s : ℕ) {B : Matrix K K ℤ}, Bᵀ = -B → (∀ i j, |B i j| ≤ 1) →
      ∀ (t : Fin (s + 1) → K), Function.Injective t →
      (∀ (i : Fin s) (x : K),
        B (t i.castSucc) x ≠ 0 ↔
          x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) →
      ∀ (ε : Fin s → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
      ∃ w : List K, (∀ k ∈ w, ∃ i : Fin s, k = t i.castSucc) ∧
        (∀ i : Fin s, matMutWord B w (t i.castSucc) (t i.succ) = ε i) ∧
        (∀ u v : K,
          (∀ i : Fin s, ¬((u = t i.castSucc ∧ v = t i.succ) ∨
            (u = t i.succ ∧ v = t i.castSucc))) →
          matMutWord B w u v = B u v) ∧
        TauCeti.diagramGraph (matMutWord B w) = TauCeti.diagramGraph B := by
  intro s
  induction s with
  | zero =>
    intro B _ _ t _ _ _ _
    exact ⟨[], by simp, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ rfl, rfl⟩
  | succ s ih =>
    intro B hSkew h1 t ht_inj ht_adj ε hε
    classical
    let S : Finset K := Finset.univ.image (fun i : Fin (s + 1) ↦ t i.castSucc)
    have hAcyc := isAcyclic_path_submatrix hSkew t ht_inj ht_adj
    let v : K := t ⟨s, by omega⟩
    let u : K := t ⟨s + 1, by omega⟩
    have hv : v ∈ S := Finset.mem_image.mpr ⟨⟨s, by omega⟩, Finset.mem_univ _, rfl⟩
    have hu : u ∉ S := by
      intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      have := congrArg Fin.val (ht_inj hi); simp at this; omega
    have hbridge : ∀ x ∈ S, ∀ y, y ∉ S → B x y ≠ 0 → x = v ∧ y = u := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases (ht_adj i y).mp hxy with rfl | ⟨hpos, rfl⟩
      · by_cases his : i.val = s
        · exact ⟨congrArg t (Fin.ext (by simp [his])), congrArg t (Fin.ext (by simp [his]))⟩
        · exfalso; apply hy
          exact Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      · exfalso; apply hy
        exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hlast_ne : B v u ≠ 0 := (ht_adj ⟨s, by omega⟩ u).mpr (Or.inl rfl)
    have hlast_pm : B v u = 1 ∨ B v u = -1 := by
      have ha := abs_le.mp (h1 v u); omega
    have hstep1 : ∃ w₁ : List K, (∀ k ∈ w₁, ∃ i : Fin (s + 1), k = t i.castSucc) ∧
        matMutWord B w₁ v u = ε ⟨s, by omega⟩ ∧
        ∀ a b : K, ¬((a = v ∧ b = u) ∨ (a = u ∧ b = v)) →
          matMutWord B w₁ a b = B a b := by
      by_cases heq : B v u = ε ⟨s, by omega⟩
      · exact ⟨[], by simp, heq, fun _ _ _ ↦ rfl⟩
      · obtain ⟨w₁, hw₁S, hw₁⟩ := exists_flip_bridge_edge hSkew S hAcyc v u hv hu hbridge
        refine ⟨w₁, fun k hk ↦ ?_, ?_, fun a b hab ↦ ?_⟩
        · rcases Finset.mem_image.mp (hw₁S k hk) with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
        · rw [hw₁ v u]; simp only [true_and, true_or, ↓reduceIte]
          have hεs := hε ⟨s, by omega⟩; omega
        · rw [hw₁ a b]; simp [hab]
    obtain ⟨w₁, hw₁_supp, hw₁_vu, hw₁_other⟩ := hstep1
    let B₁ := matMutWord B w₁
    have hSk₁ := matMutWord_skew hSkew w₁
    have h1₁ : ∀ a b, |B₁ a b| ≤ 1 := fun a b ↦ by
      by_cases hab : (a = v ∧ b = u) ∨ (a = u ∧ b = v)
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show B₁ v u = ε ⟨s, by omega⟩ from hw₁_vu]
          rcases hε ⟨s, by omega⟩ with h | h <;> simp [h]
        · rw [show B₁ u v = -B₁ v u from skew_symm hSk₁ v u,
            show B₁ v u = ε ⟨s, by omega⟩ from hw₁_vu]
          rcases hε ⟨s, by omega⟩ with h | h <;> simp [h]
      · rw [show B₁ a b = B a b from hw₁_other a b hab]; exact h1 a b
    let t' : Fin (s + 1) → K := fun i ↦ t i.castSucc
    have ht'_inj : Function.Injective t' := fun a b h ↦
      Fin.castSucc_injective _ (ht_inj h)
    have ht'_adj : ∀ (i : Fin s) (x : K),
        B₁ (t' i.castSucc) x ≠ 0 ↔
          x = t' i.succ ∨ (∃ h : 0 < i.val, x = t' ⟨i.val - 1, by omega⟩) := by
      intro i x
      have hne_vu : ¬((t' i.castSucc = v ∧ x = u) ∨ (t' i.castSucc = u ∧ x = v)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;>
          [have := congrArg Fin.val (ht_inj h1); have := congrArg Fin.val (ht_inj h1)] <;>
          simp at this <;> omega
      rw [show B₁ (t' i.castSucc) x = B (t' i.castSucc) x from hw₁_other _ _ hne_vu]
      exact ht_adj i.castSucc x
    obtain ⟨w₂, hw₂_supp, hw₂_tail, hw₂_other, _⟩ :=
      ih hSk₁ h1₁ t' ht'_inj ht'_adj (fun i ↦ ε i.castSucc) (fun i ↦ hε i.castSucc)
    have hdir : ∀ i : Fin (s + 1),
        matMutWord B (w₁ ++ w₂) (t i.castSucc) (t i.succ) = ε i := by
      intro i; rw [matMutWord_append]
      by_cases his : i.val = s
      · have hi : i = ⟨s, by omega⟩ := Fin.ext his
        rw [hi]
        have hnot : ∀ j : Fin s, ¬((v = t' j.castSucc ∧ u = t' j.succ) ∨
            (v = t' j.succ ∧ u = t' j.castSucc)) := by
          intro j; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;>
            [have := congrArg Fin.val (ht_inj h1); have := congrArg Fin.val (ht_inj h2)] <;>
            simp at this <;> omega
        exact (hw₂_other v u hnot).trans hw₁_vu
      · exact hw₂_tail ⟨i.val, by omega⟩
    have hother : ∀ a b : K,
        (∀ i : Fin (s + 1), ¬((a = t i.castSucc ∧ b = t i.succ) ∨
          (a = t i.succ ∧ b = t i.castSucc))) →
        matMutWord B (w₁ ++ w₂) a b = B a b := by
      intro a b hab
      rw [matMutWord_append, hw₂_other a b (fun j ↦ hab j.castSucc),
        hw₁_other a b (hab ⟨s, by omega⟩)]
    have hSk12 := matMutWord_skew hSkew (w₁ ++ w₂)
    have hGeq : TauCeti.diagramGraph (matMutWord B (w₁ ++ w₂)) = TauCeti.diagramGraph B := by
      ext a b; rw [diagramGraph_adj_iff_ne_zero hSk12, diagramGraph_adj_iff_ne_zero hSkew]
      by_cases htail : ∃ i : Fin (s + 1),
          (a = t i.castSucc ∧ b = t i.succ) ∨ (a = t i.succ ∧ b = t i.castSucc)
      · rcases htail with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have h1 := (ht_adj i (t i.succ)).mpr (Or.inl rfl)
          rw [hdir i]; rcases hε i with h | h <;> simp [h, h1]
        · have h1 := (ht_adj i (t i.succ)).mpr (Or.inl rfl)
          rw [skew_symm hSk12, skew_symm hSkew, hdir i]
          rcases hε i with h | h <;> simp [h, h1]
      · rw [hother a b (fun i h ↦ htail ⟨i, h⟩)]
    refine ⟨w₁ ++ w₂, fun k hk ↦ ?_, hdir, hother, hGeq⟩
    rcases List.mem_append.mp hk with h1 | h2
    · exact hw₁_supp k h1
    · obtain ⟨i, rfl⟩ := hw₂_supp k h2; exact ⟨i.castSucc, rfl⟩

/-- Orienting a single leaf `l` with unique neighbor `c` to any sign `ε ∈ {1, -1}` while
preserving the diagram graph and all other entries of `B`. -/
theorem exists_orient_leaf {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (h1 : ∀ i j, |B i j| ≤ 1) (l c : K) (hlc : l ≠ c)
    (hl_adj : ∀ x : K, B l x ≠ 0 ↔ x = c) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ w : List K, matMutWord B w l c = ε ∧
      (∀ u v : K, ¬((u = l ∧ v = c) ∨ (u = c ∧ v = l)) → matMutWord B w u v = B u v) ∧
      TauCeti.diagramGraph (matMutWord B w) = TauCeti.diagramGraph B := by
  let t : Fin 2 → K := ![l, c]
  have ht_inj : Function.Injective t := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [t]
  have ht_adj : ∀ (i : Fin 1) (x : K), B (t i.castSucc) x ≠ 0 ↔
      x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩) := by
    intro i x; fin_cases i; simpa [t] using hl_adj x
  obtain ⟨w, _, hdir, hother, hG⟩ :=
    exists_orient_path_tail 1 hSkew h1 t ht_inj ht_adj (fun _ ↦ ε) (fun _ ↦ hε)
  refine ⟨w, by simpa [t] using hdir 0,
    fun u v huv ↦ hother u v (fun i ↦ by fin_cases i; exact huv), hG⟩

end CoreAndTail

/-! ### 2. Uniform Tree-Collapse Moves (1)–(4) -/

section TreeCollapseMoves

/-- Skew-symmetric `{0, ±1}` matrix on `Fin n` constructed from a list of directed arrows. -/
@[expose] def mkFinMat {n : ℕ} (arrows : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if (i, j) ∈ arrows then 1 else if (j, i) ∈ arrows then -1 else 0

/-- Entrywise formula for `mkFinMat arrows`. -/
@[simp] theorem mkFinMat_apply {n : ℕ} (arrows : List (Fin n × Fin n)) (i j : Fin n) :
    mkFinMat arrows i j =
      if (i, j) ∈ arrows then 1 else if (j, i) ∈ arrows then -1 else 0 := rfl

/-- Identifies a principal submatrix of a skew-symmetric matrix with `mkFinMat arrows`. -/
theorem submatrix_eq_mkFinMat_of_arrows {K : Type*} {m : ℕ} (emb : Fin m ↪ K)
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (arrows : List (Fin m × Fin m))
    (h1 : ∀ p ∈ arrows, B (emb p.1) (emb p.2) = 1)
    (h0 : ∀ i j : Fin m, (i, j) ∉ arrows → (j, i) ∉ arrows → B (emb i) (emb j) = 0) :
    B.submatrix emb emb = mkFinMat arrows := by
  ext i j
  rw [Matrix.submatrix_apply, mkFinMat, Matrix.of_apply]
  split_ifs with hij hji
  · exact h1 (i, j) hij
  · rw [skew_symm hSkew, h1 (j, i) hji]
  · exact h0 i j hij hji

/-- Evaluating a core-supported mutation word on core vertices agrees with `mutStepsFin`. -/
theorem core_mut_apply {K : Type*} [DecidableEq K] {m : ℕ} (emb : Fin m ↪ K)
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (w : List (Fin m)) (M : Matrix (Fin m) (Fin m) ℤ)
    (hclosed : ∀ k ∈ w, ∀ x ∉ Set.range emb, B (emb k) x = 0) (hC : B.submatrix emb emb = M)
    (i j : Fin m) : matMutWord B (w.map emb) (emb i) (emb j) = mutStepsFin M w i j := by
  rw [(matMutWord_submatrix_emb_core emb hSkew w hclosed).1 i j, hC, matMutWord_eq_mutStepsFin]

/-- Move (1) core slide: a `3`-cycle `t s -> w -> z -> t s` with an inward-oriented path tail
`t 0 -> t 1 -> ... -> t s` and `|E(B)| = |K|` collapses to a tree via `[t s, ..., t 0]`. -/
private lemma exists_tree_of_single_triangle_oriented {K : Type*} [Fintype K] [DecidableEq K] :
    ∀ (s : ℕ) {B : Matrix K K ℤ}, Bᵀ = -B → IsMutationOneBounded B →
      (TauCeti.diagramGraph B).Connected →
      (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K →
      ∀ (w z : K) (t : Fin (s + 1) → K),
        Function.Injective t → w ∉ Set.range t → z ∉ Set.range t → w ≠ z →
        B (t ⟨s, by omega⟩) w = 1 → B w z = 1 → B z (t ⟨s, by omega⟩) = 1 →
        (∀ x : K, B (t ⟨s, by omega⟩) x ≠ 0 ↔
          x = w ∨ x = z ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩)) →
        (∀ i : Fin s, B (t i.castSucc) (t i.succ) = 1) →
        (∀ (i : Fin s) (x : K),
          B (t i.castSucc) x ≠ 0 ↔
            x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) →
        ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  intro s
  induction s with
  | zero =>
    intro B hSkew _ hConn hcard w z t _ hw hz hwz htw hwz1 hzt hts_adj _ _
    let u := t ⟨0, by omega⟩
    have huw : u ≠ w := fun h ↦ hw ⟨⟨0, by omega⟩, h⟩
    have huz : u ≠ z := fun h ↦ hz ⟨⟨0, by omega⟩, h⟩
    let emb : Fin 3 ↪ K := ⟨![u, w, z],
      fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
        (fin_cons_inj (fun i ↦ by fin_cases i; exact hwz)
          (Function.injective_of_subsingleton _))⟩
    have hclosed : ∀ k ∈ ([0] : List (Fin 3)), ∀ x ∉ Set.range emb, B (emb k) x = 0 := by
      intro k hk x hx; have hk0 : k = 0 := by simpa using hk
      subst hk0; by_contra hne
      rcases (hts_adj x).mp hne with rfl | rfl | ⟨hpos, _⟩
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨2, rfl⟩
      · omega
    let M3 : Matrix (Fin 3) (Fin 3) ℤ := mkFinMat [(0, 1), (1, 2), (2, 0)]
    have hC : B.submatrix emb emb = M3 :=
      submatrix_eq_mkFinMat_of_arrows emb hSkew _
        (by rintro ⟨a, b⟩ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h | h <;> cases h <;> assumption)
        (fun i j hij hji ↦ by
          have : i = j := by revert i j hij hji; decide
          subst this; exact skew_diag hSkew _)
    have hEC := edgeCard_matMutWord_core_upper emb hSkew [0] hclosed
    rw [hC] at hEC
    have hdiff : nonzeroUpperCard M3 = 3 ∧ nonzeroUpperCard (mutStepsFin M3 [0]) = 2 := by decide
    refine ⟨([0] : List (Fin 3)).map emb, isTree_of_connected_and_edgeCard
      (diagramGraph_matMutWord_connected hSkew hConn _) (by omega)⟩
  | succ s ih =>
    intro B hSkew h1b hConn hcard w z t ht_inj hw hz hwz htw hwz1 hzt hts_adj ht_dir ht_adj
    let u := t ⟨s + 1, by omega⟩; let p := t ⟨s, by omega⟩
    have huw : u ≠ w := fun h ↦ hw ⟨⟨s + 1, by omega⟩, h⟩
    have huz : u ≠ z := fun h ↦ hz ⟨⟨s + 1, by omega⟩, h⟩
    have hpw : p ≠ w := fun h ↦ hw ⟨⟨s, by omega⟩, h⟩
    have hpz : p ≠ z := fun h ↦ hz ⟨⟨s, by omega⟩, h⟩
    have hup : u ≠ p := fun h ↦ by have := congrArg Fin.val (ht_inj h); simp at this
    let emb : Fin 4 ↪ K := ⟨![u, w, z, p],
      fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
        (fin_cons_inj (fun i ↦ by fin_cases i <;> [exact hwz; exact hpw.symm])
          (fin_cons_inj (fun i ↦ by fin_cases i; exact hpz.symm)
            (Function.injective_of_subsingleton _)))⟩
    have hclosed : ∀ k ∈ ([0] : List (Fin 4)), ∀ x ∉ Set.range emb, B (emb k) x = 0 := by
      intro k hk x hx; have hk0 : k = 0 := by simpa using hk
      subst hk0; by_contra hne
      rcases (hts_adj x).mp hne with rfl | rfl | ⟨_, rfl⟩
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨2, rfl⟩
      · exact hx ⟨3, rfl⟩
    have hpu : B p u = 1 := ht_dir ⟨s, by omega⟩
    have hpw0 : B p w = 0 := by
      by_contra hne
      rcases (ht_adj ⟨s, by omega⟩ w).mp hne with h | ⟨_, h⟩ <;> exact hw ⟨_, h.symm⟩
    have hpz0 : B p z = 0 := by
      by_contra hne
      rcases (ht_adj ⟨s, by omega⟩ z).mp hne with h | ⟨_, h⟩ <;> exact hz ⟨_, h.symm⟩
    let M4 : Matrix (Fin 4) (Fin 4) ℤ := mkFinMat [(0, 1), (1, 2), (2, 0), (3, 0)]
    have hC : B.submatrix emb emb = M4 :=
      submatrix_eq_mkFinMat_of_arrows emb hSkew _
        (by rintro ⟨a, b⟩ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h | h | h <;> cases h <;> assumption)
        (fun i j hij hji ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd (by decide) hij | exact absurd (by decide) hji
                  | exact skew_diag hSkew _ | exact hpw0 | exact hpz0
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hpw0)
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hpz0))
    have hEC := edgeCard_matMutWord_core_upper emb hSkew [0] hclosed
    rw [hC] at hEC
    have hdiff : nonzeroUpperCard M4 = 4 ∧ nonzeroUpperCard (mutStepsFin M4 [0]) = 4 := by decide
    let B' := matMutWord B (([0] : List (Fin 4)).map emb)
    have hB'_eq : B' = matMut B u := by
      simp only [B', List.map_cons, List.map_nil, matMutWord_cons, matMutWord_nil]; rfl
    have hcard' : (TauCeti.diagramGraph B').edgeFinset.card = Fintype.card K := by
      dsimp only [B']; omega
    have hSk' := matMutWord_skew hSkew (([0] : List (Fin 4)).map emb)
    have h1b' := isMutationOneBounded_matMutWord h1b (([0] : List (Fin 4)).map emb)
    have hConn' := diagramGraph_matMutWord_connected hSkew hConn (([0] : List (Fin 4)).map emb)
    have hB'_out : ∀ a b : K, (a ∉ Set.range emb ∨ b ∉ Set.range emb) → B' a b = B a b :=
      (matMutWord_submatrix_emb_core emb hSkew [0] hclosed).2
    have hB'_in : ∀ i j : Fin 4, B' (emb i) (emb j) = mutStepsFin M4 [0] i j :=
      core_mut_apply emb hSkew [0] M4 hclosed hC
    let t' : Fin (s + 1) → K := fun i ↦ t i.castSucc
    have ht'_inj : Function.Injective t' := fun a b h ↦ Fin.castSucc_injective _ (ht_inj h)
    have hw' : w ∉ Set.range t' := fun ⟨i, hi⟩ ↦ hw ⟨i.castSucc, hi⟩
    have hu' : u ∉ Set.range t' := fun ⟨i, hi⟩ ↦ by
      have := congrArg Fin.val (ht_inj hi); simp at this; omega
    have hpw' : B' p w = 1 := by change B' (emb 3) (emb 1) = 1; rw [hB'_in 3 1]; decide
    have hwu' : B' w u = 1 := by change B' (emb 1) (emb 0) = 1; rw [hB'_in 1 0]; decide
    have hup' : B' u p = 1 := by change B' (emb 0) (emb 3) = 1; rw [hB'_in 0 3]; decide
    have hp_adj' : ∀ x : K, B' p x ≠ 0 ↔
        x = w ∨ x = u ∨ (∃ h : 0 < s, x = t' ⟨s - 1, by omega⟩) := by
      intro x
      by_cases hx : x ∈ Set.range emb
      · rcases hx with ⟨j, rfl⟩
        change B' (emb 3) (emb j) ≠ 0 ↔ _; rw [hB'_in 3 j]
        fin_cases j
        · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd (by decide) h, by
            rintro (h | h | ⟨_, h⟩)
            · exact absurd h.symm hwz
            · exact absurd h.symm huz
            · exact absurd ⟨_, h.symm⟩ hz⟩
        · exact ⟨fun h ↦ absurd (by decide) h, by
            rintro (h | h | ⟨hpos, h⟩)
            · exact absurd h hpw
            · exact absurd h hup.symm
            · have := congrArg Fin.val (ht_inj h); simp at this; omega⟩
      · have hpa := ht_adj ⟨s, by omega⟩ x
        rw [hB'_out p x (Or.inr hx)]
        change B (t (⟨s, by omega⟩ : Fin (s + 1)).castSucc) x ≠ 0 ↔ _; rw [hpa]
        exact ⟨by rintro (rfl | ⟨hpos, rfl⟩)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr ⟨hpos, rfl⟩),
               by rintro (rfl | rfl | ⟨hpos, rfl⟩)
                  · exact absurd ⟨1, rfl⟩ hx
                  · exact absurd ⟨0, rfl⟩ hx
                  · exact Or.inr ⟨hpos, rfl⟩⟩
    have hnot_emb : ∀ i : Fin s, t' i.castSucc ∉ Set.range emb := by
      intro i ⟨j, hj⟩; fin_cases j
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
      · exact hw ⟨_, hj.symm⟩
      · exact hz ⟨_, hj.symm⟩
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
    have ht'_dir : ∀ i : Fin s, B' (t' i.castSucc) (t' i.succ) = 1 := fun i ↦ by
      rw [hB'_out _ _ (Or.inl (hnot_emb i))]; exact ht_dir i.castSucc
    have ht'_adj : ∀ (i : Fin s) (x : K),
        B' (t' i.castSucc) x ≠ 0 ↔
          x = t' i.succ ∨ (∃ h : 0 < i.val, x = t' ⟨i.val - 1, by omega⟩) := fun i x ↦ by
      rw [hB'_out _ _ (Or.inl (hnot_emb i))]; exact ht_adj i.castSucc x
    obtain ⟨word, htree⟩ :=
      ih hSk' h1b' hConn' hcard' w u t' ht'_inj hw' hu' huw.symm hpw' hwu' hup'
        hp_adj' ht'_dir ht'_adj
    exact ⟨u :: word, by
      rw [matMutWord_cons]
      change (TauCeti.diagramGraph (matMutWord (matMut B u) word)).IsTree
      rwa [← hB'_eq]⟩

/-- **Move (1) — Single `3`-Cycle Slide**: A connected skew-symmetric mutation-`1`-bounded matrix
with `|E| = |K|` containing a directed `3`-cycle `t s -> w -> z -> t s` whose exterior at `t s`
is a path tail `t 0 - ... - t s` is mutation-equivalent to a tree. -/
theorem exists_tree_of_single_triangle_tail {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    {s : ℕ} (w z : K) (t : Fin (s + 1) → K)
    (ht_inj : Function.Injective t) (hw : w ∉ Set.range t)
    (hz : z ∉ Set.range t) (hwz : w ≠ z)
    (htw : B (t ⟨s, by omega⟩) w = 1) (hwz1 : B w z = 1) (hzt : B z (t ⟨s, by omega⟩) = 1)
    (hts_adj : ∀ x : K, B (t ⟨s, by omega⟩) x ≠ 0 ↔
      x = w ∨ x = z ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩))
    (ht_adj : ∀ (i : Fin s) (x : K),
      B (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) :
    ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  obtain ⟨w₁, _, hw₁_dir, hw₁_other, hGeq⟩ :=
    exists_orient_path_tail s hSkew (h1b []) t ht_inj ht_adj (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁; have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hConn₁ := diagramGraph_matMutWord_connected hSkew hConn w₁
  have hcard₁ : (TauCeti.diagramGraph B₁).edgeFinset.card = Fintype.card K :=
    (edgeCard_congr hGeq).trans hcard
  have hnot_out : ∀ a b : K, (a ∉ Set.range t ∨ b ∉ Set.range t) → B₁ a b = B a b :=
    fun a b h ↦ hw₁_other a b fun i ↦ by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h with h | h <;> exact h ⟨_, rfl⟩
  have htw₁ : B₁ (t ⟨s, by omega⟩) w = 1 := by rw [hnot_out _ _ (Or.inr hw)]; exact htw
  have hwz₁ : B₁ w z = 1 := by rw [hnot_out _ _ (Or.inl hw)]; exact hwz1
  have hzt₁ : B₁ z (t ⟨s, by omega⟩) = 1 := by rw [hnot_out _ _ (Or.inl hz)]; exact hzt
  have hts_adj₁ : ∀ x : K, B₁ (t ⟨s, by omega⟩) x ≠ 0 ↔
      x = w ∨ x = z ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩) := fun x ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hGeq, diagramGraph_adj_iff_ne_zero hSkew]
    exact hts_adj x
  have ht_adj₁ : ∀ (i : Fin s) (x : K),
      B₁ (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩) := fun i x ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hGeq, diagramGraph_adj_iff_ne_zero hSkew]
    exact ht_adj i x
  obtain ⟨w₂, htree⟩ :=
    exists_tree_of_single_triangle_oriented s hSk₁ h1b₁ hConn₁ hcard₁ w z t ht_inj hw hz hwz
      htw₁ hwz₁ hzt₁ hts_adj₁ hw₁_dir ht_adj₁
  exact ⟨w₁ ++ w₂, by rwa [matMutWord_append]⟩

/-- Double-triangle slide helper for Move (2): given `|E(B)| = |K| + 1`, a hub `t s` with
in-neighbor `c`, out-neighbors `a, b`, edges `a -> c` and `b -> c`, and an inward-oriented path
tail `t 0 -> ... -> t s`, mutating `[t s, ..., t 0]` drops `|E|` by `2` to `|K| - 1` (a tree). -/
private lemma exists_tree_of_double_tri_oriented {K : Type*} [Fintype K] [DecidableEq K] :
    ∀ (s : ℕ) {B : Matrix K K ℤ}, Bᵀ = -B → IsMutationOneBounded B →
      (TauCeti.diagramGraph B).Connected →
      (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K + 1 →
      ∀ (a b c : K) (t : Fin (s + 1) → K),
        Function.Injective t → a ∉ Set.range t → b ∉ Set.range t → c ∉ Set.range t →
        a ≠ b → a ≠ c → b ≠ c →
        B (t ⟨s, by omega⟩) a = 1 → B (t ⟨s, by omega⟩) b = 1 →
        B c (t ⟨s, by omega⟩) = 1 → B a c = 1 → B b c = 1 → B a b = 0 →
        (∀ x : K, B (t ⟨s, by omega⟩) x ≠ 0 ↔
          x = a ∨ x = b ∨ x = c ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩)) →
        (∀ i : Fin s, B (t i.castSucc) (t i.succ) = 1) →
        (∀ (i : Fin s) (x : K),
          B (t i.castSucc) x ≠ 0 ↔
            x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) →
        ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  intro s
  induction s with
  | zero =>
    intro B hSkew _ hConn hcard a b c t _ ha hb hc hab hac hbc hta htb hct hac1 hbc1 hab0
      hts_adj _ _
    let u := t ⟨0, by omega⟩
    have hua : u ≠ a := fun h ↦ ha ⟨⟨0, by omega⟩, h⟩
    have hub : u ≠ b := fun h ↦ hb ⟨⟨0, by omega⟩, h⟩
    have huc : u ≠ c := fun h ↦ hc ⟨⟨0, by omega⟩, h⟩
    let emb : Fin 4 ↪ K := ⟨![u, a, b, c],
      fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
        (fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
          (fin_cons_inj (fun i ↦ by fin_cases i; exact hbc)
            (Function.injective_of_subsingleton _)))⟩
    have hclosed : ∀ k ∈ ([0] : List (Fin 4)), ∀ x ∉ Set.range emb, B (emb k) x = 0 := by
      intro k hk x hx; have hk0 : k = 0 := by simpa using hk
      subst hk0; by_contra hne
      rcases (hts_adj x).mp hne with rfl | rfl | rfl | ⟨hpos, _⟩
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨2, rfl⟩
      · exact hx ⟨3, rfl⟩
      · omega
    let M4 : Matrix (Fin 4) (Fin 4) ℤ := mkFinMat [(0, 1), (0, 2), (3, 0), (1, 3), (2, 3)]
    have hC : B.submatrix emb emb = M4 :=
      submatrix_eq_mkFinMat_of_arrows emb hSkew _
        (by rintro ⟨i, j⟩ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h | h | h | h <;> cases h <;> assumption)
        (fun i j hij hji ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd (by decide) hij | exact absurd (by decide) hji
                  | exact skew_diag hSkew _ | exact hab0
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hab0))
    have hEC := edgeCard_matMutWord_core_upper emb hSkew [0] hclosed
    rw [hC] at hEC
    have hdiff : nonzeroUpperCard M4 = 5 ∧ nonzeroUpperCard (mutStepsFin M4 [0]) = 3 := by decide
    refine ⟨([0] : List (Fin 4)).map emb, isTree_of_connected_and_edgeCard
      (diagramGraph_matMutWord_connected hSkew hConn _) (by omega)⟩
  | succ s ih =>
    intro B hSkew h1b hConn hcard a b c t ht_inj ha hb hc hab hac hbc hta htb hct hac1 hbc1 hab0
      hts_adj ht_dir ht_adj
    let u := t ⟨s + 1, by omega⟩; let p := t ⟨s, by omega⟩
    have hua : u ≠ a := fun h ↦ ha ⟨⟨s + 1, by omega⟩, h⟩
    have hub : u ≠ b := fun h ↦ hb ⟨⟨s + 1, by omega⟩, h⟩
    have huc : u ≠ c := fun h ↦ hc ⟨⟨s + 1, by omega⟩, h⟩
    have hpa : p ≠ a := fun h ↦ ha ⟨⟨s, by omega⟩, h⟩
    have hpb : p ≠ b := fun h ↦ hb ⟨⟨s, by omega⟩, h⟩
    have hpc : p ≠ c := fun h ↦ hc ⟨⟨s, by omega⟩, h⟩
    have hup : u ≠ p := fun h ↦ by have := congrArg Fin.val (ht_inj h); simp at this
    let emb : Fin 5 ↪ K := ⟨![u, a, b, c, p],
      fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
        (fin_cons_inj (fun i ↦ by fin_cases i <;> [exact hab; exact hac; exact hpa.symm])
          (fin_cons_inj (fun i ↦ by fin_cases i <;> [exact hbc; exact hpb.symm])
            (fin_cons_inj (fun i ↦ by fin_cases i; exact hpc.symm)
              (Function.injective_of_subsingleton _))))⟩
    have hclosed : ∀ k ∈ ([0] : List (Fin 5)), ∀ x ∉ Set.range emb, B (emb k) x = 0 := by
      intro k hk x hx; have hk0 : k = 0 := by simpa using hk
      subst hk0; by_contra hne
      rcases (hts_adj x).mp hne with rfl | rfl | rfl | ⟨_, rfl⟩
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨2, rfl⟩
      · exact hx ⟨3, rfl⟩
      · exact hx ⟨4, rfl⟩
    have hpu : B p u = 1 := ht_dir ⟨s, by omega⟩
    have hpa0 : B p a = 0 := by
      by_contra hne
      rcases (ht_adj ⟨s, by omega⟩ a).mp hne with h | ⟨_, h⟩ <;> exact ha ⟨_, h.symm⟩
    have hpb0 : B p b = 0 := by
      by_contra hne
      rcases (ht_adj ⟨s, by omega⟩ b).mp hne with h | ⟨_, h⟩ <;> exact hb ⟨_, h.symm⟩
    have hpc0 : B p c = 0 := by
      by_contra hne
      rcases (ht_adj ⟨s, by omega⟩ c).mp hne with h | ⟨_, h⟩ <;> exact hc ⟨_, h.symm⟩
    let M5 : Matrix (Fin 5) (Fin 5) ℤ :=
      mkFinMat [(0, 1), (0, 2), (3, 0), (1, 3), (2, 3), (4, 0)]
    have hC : B.submatrix emb emb = M5 :=
      submatrix_eq_mkFinMat_of_arrows emb hSkew _
        (by rintro ⟨i, j⟩ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | h | h | h | h | h <;> cases h <;> assumption)
        (fun i j hij hji ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd (by decide) hij | exact absurd (by decide) hji
                  | exact skew_diag hSkew _ | exact hab0 | exact hpa0 | exact hpb0 | exact hpc0
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hab0)
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hpa0)
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hpb0)
                  | (rw [skew_symm hSkew]; exact neg_eq_zero.mpr hpc0))
    have hEC := edgeCard_matMutWord_core_upper emb hSkew [0] hclosed
    rw [hC] at hEC
    have hdiff : nonzeroUpperCard M5 = 6 ∧ nonzeroUpperCard (mutStepsFin M5 [0]) = 6 := by decide
    let B' := matMutWord B (([0] : List (Fin 5)).map emb)
    have hB'_eq : B' = matMut B u := by
      simp only [B', List.map_cons, List.map_nil, matMutWord_cons, matMutWord_nil]; rfl
    have hcard' : (TauCeti.diagramGraph B').edgeFinset.card = Fintype.card K + 1 := by
      dsimp only [B']; omega
    have hSk' := matMutWord_skew hSkew (([0] : List (Fin 5)).map emb)
    have h1b' := isMutationOneBounded_matMutWord h1b (([0] : List (Fin 5)).map emb)
    have hConn' := diagramGraph_matMutWord_connected hSkew hConn (([0] : List (Fin 5)).map emb)
    have hB'_out : ∀ x y : K, (x ∉ Set.range emb ∨ y ∉ Set.range emb) → B' x y = B x y :=
      (matMutWord_submatrix_emb_core emb hSkew [0] hclosed).2
    have hB'_in : ∀ i j : Fin 5, B' (emb i) (emb j) = mutStepsFin M5 [0] i j :=
      core_mut_apply emb hSkew [0] M5 hclosed hC
    let t' : Fin (s + 1) → K := fun i ↦ t i.castSucc
    have ht'_inj : Function.Injective t' := fun i j h ↦ Fin.castSucc_injective _ (ht_inj h)
    have ha' : a ∉ Set.range t' := fun ⟨i, hi⟩ ↦ ha ⟨i.castSucc, hi⟩
    have hb' : b ∉ Set.range t' := fun ⟨i, hi⟩ ↦ hb ⟨i.castSucc, hi⟩
    have hu' : u ∉ Set.range t' := fun ⟨i, hi⟩ ↦ by
      have := congrArg Fin.val (ht_inj hi); simp at this; omega
    have hp_adj' : ∀ x : K, B' p x ≠ 0 ↔
        x = a ∨ x = b ∨ x = u ∨ (∃ h : 0 < s, x = t' ⟨s - 1, by omega⟩) := by
      intro x
      by_cases hx : x ∈ Set.range emb
      · rcases hx with ⟨j, rfl⟩
        change B' (emb 4) (emb j) ≠ 0 ↔ _; rw [hB'_in 4 j]
        fin_cases j
        · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd (by decide) h, by
            rintro (h | h | h | ⟨_, h⟩)
            · exact absurd h.symm hac
            · exact absurd h.symm hbc
            · exact absurd h.symm huc
            · exact absurd ⟨_, h.symm⟩ hc⟩
        · exact ⟨fun h ↦ absurd (by decide) h, by
            rintro (h | h | h | ⟨hpos, h⟩)
            · exact absurd h hpa
            · exact absurd h hpb
            · exact absurd h hup.symm
            · have := congrArg Fin.val (ht_inj h); simp at this; omega⟩
      · have hpa := ht_adj ⟨s, by omega⟩ x
        rw [hB'_out p x (Or.inr hx)]
        change B (t (⟨s, by omega⟩ : Fin (s + 1)).castSucc) x ≠ 0 ↔ _; rw [hpa]
        exact ⟨by rintro (rfl | ⟨hpos, rfl⟩)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr ⟨hpos, rfl⟩)),
               by rintro (rfl | rfl | rfl | ⟨hpos, rfl⟩)
                  · exact absurd ⟨1, rfl⟩ hx
                  · exact absurd ⟨2, rfl⟩ hx
                  · exact absurd ⟨0, rfl⟩ hx
                  · exact Or.inr ⟨hpos, rfl⟩⟩
    have hnot_emb : ∀ i : Fin s, t' i.castSucc ∉ Set.range emb := by
      intro i ⟨j, hj⟩; fin_cases j
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
      · exact ha ⟨_, hj.symm⟩
      · exact hb ⟨_, hj.symm⟩
      · exact hc ⟨_, hj.symm⟩
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
    have ht'_dir : ∀ i : Fin s, B' (t' i.castSucc) (t' i.succ) = 1 := fun i ↦ by
      rw [hB'_out _ _ (Or.inl (hnot_emb i))]; exact ht_dir i.castSucc
    have ht'_adj : ∀ (i : Fin s) (x : K),
        B' (t' i.castSucc) x ≠ 0 ↔
          x = t' i.succ ∨ (∃ h : 0 < i.val, x = t' ⟨i.val - 1, by omega⟩) := fun i x ↦ by
      rw [hB'_out _ _ (Or.inl (hnot_emb i))]; exact ht_adj i.castSucc x
    obtain ⟨word, htree⟩ :=
      ih hSk' h1b' hConn' hcard' a b u t' ht'_inj ha' hb' hu' hab hua.symm hub.symm
        (by change B' (emb 4) (emb 1) = 1; rw [hB'_in 4 1]; decide)
        (by change B' (emb 4) (emb 2) = 1; rw [hB'_in 4 2]; decide)
        (by change B' (emb 0) (emb 4) = 1; rw [hB'_in 0 4]; decide)
        (by change B' (emb 1) (emb 0) = 1; rw [hB'_in 1 0]; decide)
        (by change B' (emb 2) (emb 0) = 1; rw [hB'_in 2 0]; decide)
        (by change B' (emb 1) (emb 2) = 0; rw [hB'_in 1 2]; decide)
        hp_adj' ht'_dir ht'_adj
    exact ⟨u :: word, by
      rw [matMutWord_cons]
      change (TauCeti.diagramGraph (matMutWord (matMut B u) word)).IsTree
      rwa [← hB'_eq]⟩

/-- **Move (2) — `4`-Cycle Collapse**: A connected skew-symmetric mutation-`1`-bounded matrix
with `|E| = |K|` containing a directed `4`-cycle `v₀ -> t s -> p₁ -> p₂ -> v₀` with
`deg(v₀) = 2` and a path tail `t 0 - ... - t s` at `t s` is mutation-equivalent to a tree. -/
theorem exists_tree_of_four_cycle_tail {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    {s : ℕ} (v₀ p₁ p₂ : K) (t : Fin (s + 1) → K)
    (ht_inj : Function.Injective t)
    (hv₀ : v₀ ∉ Set.range t) (hp₁ : p₁ ∉ Set.range t) (hp₂ : p₂ ∉ Set.range t)
    (hv1 : v₀ ≠ p₁) (hv2 : v₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (hv0t : B v₀ (t ⟨s, by omega⟩) = 1) (htp1 : B (t ⟨s, by omega⟩) p₁ = 1)
    (hp12 : B p₁ p₂ = 1) (hp2v0 : B p₂ v₀ = 1)
    (htp2 : B (t ⟨s, by omega⟩) p₂ = 0)
    (hv₀_adj : ∀ x : K, B v₀ x ≠ 0 ↔ x = t ⟨s, by omega⟩ ∨ x = p₂)
    (hts_adj : ∀ x : K, B (t ⟨s, by omega⟩) x ≠ 0 ↔
      x = v₀ ∨ x = p₁ ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩))
    (ht_adj : ∀ (i : Fin s) (x : K),
      B (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) :
    ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  obtain ⟨w₁, _, hw₁_dir, hw₁_other, hGeq⟩ :=
    exists_orient_path_tail s hSkew (h1b []) t ht_inj ht_adj (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁; have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hConn₁ := diagramGraph_matMutWord_connected hSkew hConn w₁
  have hcard₁ : (TauCeti.diagramGraph B₁).edgeFinset.card = Fintype.card K :=
    (edgeCard_congr hGeq).trans hcard
  have hnot_out : ∀ a b : K, (a ∉ Set.range t ∨ b ∉ Set.range t) → B₁ a b = B a b :=
    fun a b h ↦ hw₁_other a b fun i ↦ by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h with h | h <;> exact h ⟨_, rfl⟩
  let u := t ⟨s, by omega⟩
  have hvu : v₀ ≠ u := fun h ↦ hv₀ ⟨⟨s, by omega⟩, h.symm⟩
  have hu1 : u ≠ p₁ := fun h ↦ hp₁ ⟨⟨s, by omega⟩, h⟩
  have hu2 : u ≠ p₂ := fun h ↦ hp₂ ⟨⟨s, by omega⟩, h⟩
  let emb : Fin 4 ↪ K := ⟨![v₀, u, p₁, p₂],
    fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
      (fin_cons_inj (fun i ↦ by fin_cases i <;> assumption)
        (fin_cons_inj (fun i ↦ by fin_cases i; exact h12)
          (Function.injective_of_subsingleton _)))⟩
  have hclosed : ∀ k ∈ ([0] : List (Fin 4)), ∀ x ∉ Set.range emb, B₁ (emb k) x = 0 := by
    intro k hk x hx; have hk0 : k = 0 := by simpa using hk
    subst hk0; change B₁ v₀ x = 0; rw [hnot_out v₀ x (Or.inl hv₀)]; by_contra hne
    rcases (hv₀_adj x).mp hne with rfl | rfl
    · exact hx ⟨1, rfl⟩
    · exact hx ⟨3, rfl⟩
  have hv0p1 : B v₀ p₁ = 0 := by
    by_contra hne; rcases (hv₀_adj p₁).mp hne with h | h
    · exact hp₁ ⟨_, h.symm⟩
    · exact h12 h
  let M4 : Matrix (Fin 4) (Fin 4) ℤ := mkFinMat [(0, 1), (1, 2), (2, 3), (3, 0)]
  have hC : B₁.submatrix emb emb = M4 :=
    submatrix_eq_mkFinMat_of_arrows emb hSk₁ _
      (by rintro ⟨i, j⟩ hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h <;> cases h
          · exact (hnot_out v₀ u (Or.inl hv₀)).trans hv0t
          · exact (hnot_out u p₁ (Or.inr hp₁)).trans htp1
          · exact (hnot_out p₁ p₂ (Or.inl hp₁)).trans hp12
          · exact (hnot_out p₂ v₀ (Or.inl hp₂)).trans hp2v0)
      (fun i j hij hji ↦ by
        have h1 := (hnot_out v₀ p₁ (Or.inl hv₀)).trans hv0p1
        have h2 := (hnot_out u p₂ (Or.inr hp₂)).trans htp2
        fin_cases i <;> fin_cases j <;>
          first | exact absurd (by decide) hij | exact absurd (by decide) hji
                | exact skew_diag hSk₁ _ | exact h1 | exact h2
                | (rw [skew_symm hSk₁]; exact neg_eq_zero.mpr h1)
                | (rw [skew_symm hSk₁]; exact neg_eq_zero.mpr h2))
  have hEC := edgeCard_matMutWord_core_upper emb hSk₁ [0] hclosed
  rw [hC] at hEC
  have hdiff : nonzeroUpperCard M4 = 4 ∧ nonzeroUpperCard (mutStepsFin M4 [0]) = 5 := by decide
  let B₂ := matMutWord B₁ (([0] : List (Fin 4)).map emb)
  have hB₂_eq : B₂ = matMut B₁ v₀ := by
    simp only [B₂, List.map_cons, List.map_nil, matMutWord_cons, matMutWord_nil]; rfl
  have hcard₂ : (TauCeti.diagramGraph B₂).edgeFinset.card = Fintype.card K + 1 := by
    rw [hdiff.1, hdiff.2, hcard₁] at hEC
    exact Nat.add_right_cancel (hEC.trans (by omega))
  have hSk₂ := matMutWord_skew hSk₁ (([0] : List (Fin 4)).map emb)
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ (([0] : List (Fin 4)).map emb)
  have hConn₂ := diagramGraph_matMutWord_connected hSk₁ hConn₁ (([0] : List (Fin 4)).map emb)
  have hB₂_out : ∀ x y : K, (x ∉ Set.range emb ∨ y ∉ Set.range emb) →
      B₂ x y = B₁ x y := (matMutWord_submatrix_emb_core emb hSk₁ [0] hclosed).2
  have hB₂_in : ∀ i j : Fin 4, B₂ (emb i) (emb j) = mutStepsFin M4 [0] i j :=
    core_mut_apply emb hSk₁ [0] M4 hclosed hC
  have hts_adj₂ : ∀ x : K, B₂ u x ≠ 0 ↔
      x = v₀ ∨ x = p₁ ∨ x = p₂ ∨ (∃ h : 0 < s, x = t ⟨s - 1, by omega⟩) := by
    intro x
    by_cases hx : x ∈ Set.range emb
    · rcases hx with ⟨j, rfl⟩
      change B₂ (emb 1) (emb j) ≠ 0 ↔ _; rw [hB₂_in 1 j]
      fin_cases j
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd (by decide) h, by
          rintro (h | h | h | ⟨hpos, h⟩)
          · exact absurd h.symm hvu
          · exact absurd h hu1
          · exact absurd h hu2
          · have := congrArg Fin.val (ht_inj h); simp at this; omega⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ by decide⟩
    · rw [hB₂_out u x (Or.inr hx), ← diagramGraph_adj_iff_ne_zero hSk₁, hGeq,
        diagramGraph_adj_iff_ne_zero hSkew, hts_adj x]
      exact ⟨by rintro (rfl | rfl | ⟨hpos, rfl⟩)
                · exact absurd ⟨0, rfl⟩ hx
                · exact absurd ⟨2, rfl⟩ hx
                · exact Or.inr (Or.inr (Or.inr ⟨hpos, rfl⟩)),
             by rintro (rfl | rfl | rfl | ⟨hpos, rfl⟩)
                · exact absurd ⟨0, rfl⟩ hx
                · exact absurd ⟨2, rfl⟩ hx
                · exact absurd ⟨3, rfl⟩ hx
                · exact Or.inr (Or.inr ⟨hpos, rfl⟩)⟩
  have hnot_emb : ∀ i : Fin s, t i.castSucc ∉ Set.range emb := by
    intro i ⟨j, hj⟩; fin_cases j
    · exact hv₀ ⟨_, hj.symm⟩
    · have := congrArg Fin.val (ht_inj hj); simp at this; omega
    · exact hp₁ ⟨_, hj.symm⟩
    · exact hp₂ ⟨_, hj.symm⟩
  have ht_dir₂ : ∀ i : Fin s, B₂ (t i.castSucc) (t i.succ) = 1 := fun i ↦ by
    rw [hB₂_out _ _ (Or.inl (hnot_emb i))]; exact hw₁_dir i
  have ht_adj₂ : ∀ (i : Fin s) (x : K),
      B₂ (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩) := fun i x ↦ by
    rw [hB₂_out _ _ (Or.inl (hnot_emb i)), ← diagramGraph_adj_iff_ne_zero hSk₁, hGeq,
      diagramGraph_adj_iff_ne_zero hSkew]
    exact ht_adj i x
  obtain ⟨w₂, htree⟩ :=
    exists_tree_of_double_tri_oriented s hSk₂ h1b₂ hConn₂ hcard₂ v₀ p₁ p₂ t ht_inj
      hv₀ hp₁ hp₂ hv1 hv2 h12
      (by change B₂ (emb 1) (emb 0) = 1; rw [hB₂_in 1 0]; decide)
      (by change B₂ (emb 1) (emb 2) = 1; rw [hB₂_in 1 2]; decide)
      (by change B₂ (emb 3) (emb 1) = 1; rw [hB₂_in 3 1]; decide)
      (by change B₂ (emb 0) (emb 3) = 1; rw [hB₂_in 0 3]; decide)
      (by change B₂ (emb 2) (emb 3) = 1; rw [hB₂_in 2 3]; decide)
      (by change B₂ (emb 0) (emb 2) = 0; rw [hB₂_in 0 2]; decide)
      hts_adj₂ ht_dir₂ ht_adj₂
  exact ⟨w₁ ++ (v₀ :: w₂), by
    rw [matMutWord_append, matMutWord_cons]
    change (TauCeti.diagramGraph (matMutWord (matMut B₁ v₀) w₂)).IsTree
    rwa [← hB₂_eq]⟩

end TreeCollapseMoves

end PaperLib.ClusterAlgebra
