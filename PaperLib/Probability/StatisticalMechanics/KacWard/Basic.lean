module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.Probability.Percolation.PlanarDuality

import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Even Subgraphs, Loop Polynomials, Turning Angles, and Kac–Ward Matrices

Foundations for the high-temperature Ising loop polynomial (generating function of even subgraphs),
invariance under triple edge subdivision, straight-line planar embeddings in `ℂ`, dart and turning
angles, the Kac–Ward transition matrix $\Lambda_G(\vec{x})$, the dart-reversal involution $J$, and
the conjugated alternating Kasteleyn–Kac–Ward matrix $K_G(z, \vec{x})$ satisfying
`Matrix.IsAlternating` and $\det K_G(z, \vec{x}) = \det(I - \Lambda_G(\vec{x}))$.

## Main declarations

* `SimpleGraph.evenSubgraphs`, `SimpleGraph.evenSubgraphs_def`,
  `SimpleGraph.mem_evenSubgraphs_iff`, `SimpleGraph.empty_mem_evenSubgraphs`,
  `SimpleGraph.mem_evenSubgraphs_iff_isEvenDegreeEdgeSet`: finite even-degree subgraphs of a finite
  simple graph and equivalence with `SimpleGraph.IsEvenDegreeEdgeSet`.
* `SimpleGraph.evenSubgraphPartition`, `SimpleGraph.evenSubgraphPartition_def`,
  `SimpleGraph.evenSubgraphPartition_bot`, `SimpleGraph.evenSubgraphPartition_zero`,
  `SimpleGraph.evenSubgraphPartition_completeGraph_fin3`: the loop polynomial $Z_G(x)$ over any
  commutative semiring, with basic specializations and explicit evaluation on $K_3$.
* `SimpleGraph.tripleSubdivision`, `SimpleGraph.tripleSubdivision_def`,
  `SimpleGraph.tripleSubdivision_adj_iff`, `SimpleGraph.evenSubgraphPartition_tripleSubdivision`:
  replacing each edge of $G$ by a 3-edge path preserves the even-subgraph partition function when
  each original edge weight equals the product of its three subdivided edge weights.
* `SimpleGraph.IsStraightLinePlanarEmbedding`, `SimpleGraph.isStraightLinePlanarEmbedding_def`,
  `SimpleGraph.isStraightLinePlanarEmbedding_iff`,
  `SimpleGraph.IsStraightLinePlanarEmbedding.mono`,
  `SimpleGraph.IsStraightLinePlanarEmbedding.arg_sub_ne`,
  `SimpleGraph.isStraightLinePlanarEmbedding_completeGraph_fin3`,
  `SimpleGraph.not_isStraightLinePlanarEmbedding_completeGraph_fin4_square`: straight-line planar
  embeddings in `ℂ`, distinctness of incident edge directions, and positive/negative witnesses on
  $K_3$ and $K_4$.
* `SimpleGraph.dartAngle`, `SimpleGraph.dartAngle_def`, `SimpleGraph.turningAngle`,
  `SimpleGraph.turningAngle_def`, `SimpleGraph.neg_pi_lt_turningAngle`,
  `SimpleGraph.turningAngle_le_pi`, `SimpleGraph.dartAngle_sub_dartAngle_symm`,
  `SimpleGraph.I_mul_exp_half_dartAngle_sub_symm`, `SimpleGraph.turningAngle_symm_left`,
  `SimpleGraph.exp_half_turningAngle_symm_left`: dart angles, turning angles in $(-\pi, \pi]$, and
  half-angle exponential identities.
* `SimpleGraph.kacWardMatrix`, `SimpleGraph.kacWardMatrix_def`, `SimpleGraph.kacWardMatrix_apply`,
  `SimpleGraph.kacWardReversal`, `SimpleGraph.kacWardReversal_def`,
  `SimpleGraph.kacWardReversal_apply`, `SimpleGraph.kacWardReversal_mul_self`,
  `SimpleGraph.kacWardReversal_mul_kacWardMatrix_apply`, `SimpleGraph.det_kacWardReversal`: the
  Kac–Ward transition matrix $\Lambda_G(\vec{x})$ and the dart-reversal permutation matrix $J$.
* `SimpleGraph.kacWardSkewMatrix`, `SimpleGraph.kacWardSkewMatrix_def`,
  `SimpleGraph.kacWardSkewMatrix_diag`, `SimpleGraph.kacWardSkewMatrix_symm`,
  `SimpleGraph.kacWardSkewMatrix_same_fst`, `SimpleGraph.kacWardSkewMatrix_other`,
  `SimpleGraph.kacWardSkewMatrix_eq_conj`, `SimpleGraph.isAlternating_kacWardSkewMatrix`,
  `SimpleGraph.det_kacWardSkewMatrix_eq_det_one_sub_kacWardMatrix`: the explicit alternating
  Kasteleyn–Kac–Ward matrix $K_G(z, \vec{x})$, its diagonal conjugation from
  $i J (I - \Lambda_G(\vec{x}))$, alternating property, and determinant identity
  $\det K_G(z, \vec{x}) = \det(I - \Lambda_G(\vec{x}))$.
-/

@[expose] public section

open scoped Real

namespace SimpleGraph

/-! ### Section 1: Even subgraphs, loop polynomials, and triple-subdivision invariance -/

section EvenSubgraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of even-degree edge subsets of a finite simple graph `G`: subsets
`ω ⊆ G.edgeFinset` in which every vertex has even incident degree. -/
def evenSubgraphs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter fun ω ↦ ∀ v : V, Even (ω.filter (v ∈ ·)).card

/-- Definitional expansion of `SimpleGraph.evenSubgraphs`. -/
theorem evenSubgraphs_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.evenSubgraphs =
      G.edgeFinset.powerset.filter fun ω ↦ ∀ v : V, Even (ω.filter (v ∈ ·)).card :=
  rfl

@[simp, grind =]
theorem mem_evenSubgraphs_iff (G : SimpleGraph V) [DecidableRel G.Adj] {ω : Finset (Sym2 V)} :
    ω ∈ G.evenSubgraphs ↔ ω ⊆ G.edgeFinset ∧ ∀ v : V, Even (ω.filter (v ∈ ·)).card := by
  simp [evenSubgraphs_def]

/-- The empty edge set is always an even subgraph. -/
theorem empty_mem_evenSubgraphs (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∅ ∈ G.evenSubgraphs := by
  simp

/-- Membership in `G.evenSubgraphs` is equivalent to `G.IsEvenDegreeEdgeSet` on the coerced edge
set. -/
theorem mem_evenSubgraphs_iff_isEvenDegreeEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : Finset (Sym2 V)} :
    ω ∈ G.evenSubgraphs ↔ G.IsEvenDegreeEdgeSet (ω : Set (Sym2 V)) := by
  rw [mem_evenSubgraphs_iff, isEvenDegreeEdgeSet_iff]
  have hsub : ω ⊆ G.edgeFinset ↔ (ω : Set (Sym2 V)) ⊆ G.edgeSet :=
    ⟨fun h _ he ↦ G.mem_edgeFinset.mp (h he), fun h _ he ↦ G.mem_edgeFinset.mpr (h he)⟩
  have hcard : ∀ v : V, {e ∈ (ω : Set (Sym2 V)) | v ∈ e}.ncard = (ω.filter (v ∈ ·)).card := by
    intro v
    have hset : {e ∈ (ω : Set (Sym2 V)) | v ∈ e} =
        ((ω.filter (v ∈ ·) : Finset (Sym2 V)) : Set _) := by ext e; simp
    rw [hset, Set.ncard_coe_finset]
  simp only [hsub, Finset.finite_toSet, true_and, hcard]

/-- The loop polynomial (high-temperature Ising partition function) of a finite simple graph `G`
with edge weights `x : Sym2 V → R`: the sum over even subgraphs `ω` of `∏ e ∈ ω, x e`. -/
def evenSubgraphPartition {R : Type*} [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → R) : R :=
  ∑ ω ∈ G.evenSubgraphs, ∏ e ∈ ω, x e

/-- Definitional expansion of `SimpleGraph.evenSubgraphPartition`. -/
theorem evenSubgraphPartition_def {R : Type*} [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : Sym2 V → R) :
    G.evenSubgraphPartition x = ∑ ω ∈ G.evenSubgraphs, ∏ e ∈ ω, x e :=
  rfl

/-- The loop polynomial depends only on the weights of edges in `G`. -/
theorem evenSubgraphPartition_congr {R : Type*} [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x₁ x₂ : Sym2 V → R} (h : ∀ e ∈ G.edgeFinset, x₁ e = x₂ e) :
    G.evenSubgraphPartition x₁ = G.evenSubgraphPartition x₂ := by
  rw [evenSubgraphPartition_def, evenSubgraphPartition_def]
  exact Finset.sum_congr rfl fun _ hω ↦
    Finset.prod_congr rfl fun e he ↦ h e (((mem_evenSubgraphs_iff G).mp hω).1 he)

/-- On the edgeless graph `⊥`, the only even subgraph is `∅`, so the partition function is `1`. -/
theorem evenSubgraphPartition_bot {R : Type*} [CommSemiring R] (x : Sym2 V → R) :
    (⊥ : SimpleGraph V).evenSubgraphPartition x = 1 := by
  have heven : (⊥ : SimpleGraph V).evenSubgraphs = {∅} := by
    ext ω
    rw [mem_evenSubgraphs_iff_isEvenDegreeEdgeSet, isEvenDegreeEdgeSet_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.eq_empty_of_forall_notMem fun e he ↦ ?_,
      fun h ↦ ⟨by simp [h], Finset.finite_toSet _, fun _ ↦ by simp [h]⟩⟩
    have hmem : e ∈ (⊥ : SimpleGraph V).edgeSet := h.1 he
    simp at hmem
  rw [evenSubgraphPartition_def, heven, Finset.sum_singleton, Finset.prod_empty]

/-- Evaluating the loop polynomial at zero edge weights yields `1`. -/
theorem evenSubgraphPartition_zero {R : Type*} [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.evenSubgraphPartition (0 : Sym2 V → R) = 1 := by
  rw [evenSubgraphPartition_def, Finset.sum_eq_single ∅]
  · simp
  · intro ω _ hω
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hω
    exact Finset.prod_eq_zero he rfl
  · exact fun h ↦ absurd (empty_mem_evenSubgraphs G) h

/-- Explicit evaluation of the loop polynomial on the triangle `K₃`:
`Z_{K₃}(x) = 1 + x(0,1) x(1,2) x(2,0)`. -/
theorem evenSubgraphPartition_completeGraph_fin3 {R : Type*} [CommSemiring R]
    (x : Sym2 (Fin 3) → R) :
    (⊤ : SimpleGraph (Fin 3)).evenSubgraphPartition x =
      1 + x s(0, 1) * x s(1, 2) * x s(2, 0) := by
  let tri : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(2, 0)}
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset = tri := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> decide
  have heven : (⊤ : SimpleGraph (Fin 3)).evenSubgraphs = {∅, tri} := by
    rw [evenSubgraphs_def, hedge]
    decide
  rw [evenSubgraphPartition_def, heven, Finset.sum_pair (by decide), Finset.prod_empty]
  simp only [tri, Finset.prod_insert (by decide : s((0 : Fin 3), 1) ∉ ({s(1, 2), s(2, 0)} :
    Finset (Sym2 (Fin 3)))), Finset.prod_pair (by decide : s((1 : Fin 3), 2) ≠ s(2, 0)), mul_assoc]

end EvenSubgraphs

/-! ### Section 2: Triple edge subdivision and partition-function invariance -/

section TripleSubdivision

variable {V : Type*}

/-- The triple subdivision `G.tripleSubdivision` of a simple graph `G` on vertex set `V ⊕ G.Dart`,
replacing each edge `s(u, v)` by the three-edge path
`Sum.inl u — Sum.inr ⟨(u, v), h⟩ — Sum.inr ⟨(v, u), h.symm⟩ — Sum.inl v`. -/
def tripleSubdivision (G : SimpleGraph V) : SimpleGraph (V ⊕ G.Dart) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl u, Sum.inr d | Sum.inr d, Sum.inl u => d.fst = u
    | Sum.inr d₁, Sum.inr d₂ => d₂ = d₁.symm
  symm := ⟨by rintro (u | d₁) (v | d₂) h <;> first | exact h | exact h ▸ (Dart.symm_symm d₁).symm⟩
  loopless := ⟨by rintro (u | d) h <;> first | exact h | exact d.symm_ne h.symm⟩

/-- Definitional expansion of adjacency in `SimpleGraph.tripleSubdivision`. -/
theorem tripleSubdivision_def (G : SimpleGraph V) (a b : V ⊕ G.Dart) :
    G.tripleSubdivision.Adj a b =
      match a, b with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl u, Sum.inr d | Sum.inr d, Sum.inl u => d.fst = u
      | Sum.inr d₁, Sum.inr d₂ => d₂ = d₁.symm :=
  rfl

@[simp]
theorem tripleSubdivision_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    ¬ G.tripleSubdivision.Adj (Sum.inl u) (Sum.inl v) :=
  id

@[simp, grind =]
theorem tripleSubdivision_adj_inl_inr (G : SimpleGraph V) (u : V) (d : G.Dart) :
    G.tripleSubdivision.Adj (Sum.inl u) (Sum.inr d) ↔ d.fst = u :=
  Iff.rfl

@[simp, grind =]
theorem tripleSubdivision_adj_inr_inl (G : SimpleGraph V) (d : G.Dart) (u : V) :
    G.tripleSubdivision.Adj (Sum.inr d) (Sum.inl u) ↔ d.fst = u :=
  Iff.rfl

@[simp, grind =]
theorem tripleSubdivision_adj_inr_inr (G : SimpleGraph V) (d₁ d₂ : G.Dart) :
    G.tripleSubdivision.Adj (Sum.inr d₁) (Sum.inr d₂) ↔ d₂ = d₁.symm :=
  Iff.rfl

/-- Explicit characterization of adjacency in `SimpleGraph.tripleSubdivision`. -/
theorem tripleSubdivision_adj_iff (G : SimpleGraph V) (a b : V ⊕ G.Dart) :
    G.tripleSubdivision.Adj a b ↔
      (∃ u d, a = Sum.inl u ∧ b = Sum.inr d ∧ d.fst = u) ∨
      (∃ d u, a = Sum.inr d ∧ b = Sum.inl u ∧ d.fst = u) ∨
      (∃ d₁ d₂, a = Sum.inr d₁ ∧ b = Sum.inr d₂ ∧ d₂ = d₁.symm) := by
  cases a <;> cases b <;> simp [eq_comm]

/-- Decidable adjacency instance for `SimpleGraph.tripleSubdivision`. -/
instance instDecidableRelTripleSubdivisionAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel G.tripleSubdivision.Adj
  | Sum.inl _, Sum.inl _ => isFalse (tripleSubdivision_adj_inl_inl G _ _)
  | Sum.inl u, Sum.inr d =>
      decidable_of_iff (d.fst = u) (tripleSubdivision_adj_inl_inr G u d).symm
  | Sum.inr d, Sum.inl u =>
      decidable_of_iff (d.fst = u) (tripleSubdivision_adj_inr_inl G d u).symm
  | Sum.inr d₁, Sum.inr d₂ =>
      decidable_of_iff (d₂ = d₁.symm) (tripleSubdivision_adj_inr_inr G d₁ d₂).symm

section TripleLift

variable [Fintype V] [DecidableEq V]

private def tripleLift (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Finset (Sym2 V)) :
    Finset (Sym2 (V ⊕ G.Dart)) :=
  (Finset.univ.filter fun d : G.Dart ↦ d.edge ∈ ω).image (fun d ↦ s(Sum.inl d.fst, Sum.inr d)) ∪
  (Finset.univ.filter fun d : G.Dart ↦ d.edge ∈ ω).image (fun d ↦ s(Sum.inr d, Sum.inr d.symm))

private def tripleUnlift (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω' : Finset (Sym2 (V ⊕ G.Dart))) : Finset (Sym2 V) :=
  (Finset.univ.filter fun d : G.Dart ↦ s(Sum.inr d, Sum.inr d.symm) ∈ ω').image Dart.edge

private lemma mem_tripleLift_inl_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Finset (Sym2 V)) (d : G.Dart) :
    s(Sum.inl d.fst, Sum.inr d) ∈ tripleLift G ω ↔ d.edge ∈ ω := by
  simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Sym2.eq_iff]
  refine ⟨?_, fun hd ↦ Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro (⟨d', hd', ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨d', _, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
  · cases h2; exact hd'
  · cases h1
  · cases h1
  · cases h2

private lemma mem_tripleLift_inr_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Finset (Sym2 V)) (d : G.Dart) :
    s(Sum.inr d, Sum.inr d.symm) ∈ tripleLift G ω ↔ d.edge ∈ ω := by
  simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Sym2.eq_iff]
  refine ⟨?_, fun hd ↦ Or.inr ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro (⟨d', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨d', hd', ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · cases h1
  · cases h1
  · cases h1; exact hd'
  · cases h1; simpa using hd'

private lemma tripleLift_filter_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Finset (Sym2 V)) (d : G.Dart) :
    (tripleLift G ω).filter (Sum.inr d ∈ ·) =
      if d.edge ∈ ω then {s(Sum.inl d.fst, Sum.inr d), s(Sum.inr d, Sum.inr d.symm)} else ∅ := by
  ext e'
  simp only [Finset.mem_filter]
  split_ifs with hd
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨he', hmem⟩
      simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at he'
      rcases he' with ⟨d', _, rfl⟩ | ⟨d', _, rfl⟩
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        subst hmem; exact Or.inl rfl
      · simp only [Sym2.mem_iff, Sum.inr.injEq] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inr rfl
        · rw [Dart.symm_symm, Sym2.eq_swap]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(mem_tripleLift_inl_inr G ω d).mpr hd, Sym2.mem_mk_right _ _⟩
      · exact ⟨(mem_tripleLift_inr_inr G ω d).mpr hd, Sym2.mem_mk_left _ _⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro he' hmem
    simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at he'
    rcases he' with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
    · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
      subst hmem; exact hd hd'
    · simp only [Sym2.mem_iff, Sum.inr.injEq] at hmem
      rcases hmem with rfl | rfl
      · exact hd hd'
      · rw [Dart.edge_symm] at hd; exact hd hd'

private lemma tripleLift_filter_inl_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω : Finset (Sym2 V)} (hω : ω ⊆ G.edgeFinset) (u : V) :
    ((tripleLift G ω).filter (Sum.inl u ∈ ·)).card = (ω.filter (u ∈ ·)).card := by
  refine Finset.card_bij
    (fun e' _ ↦ Sym2.lift ⟨fun a b ↦ match a, b with
      | Sum.inl _, Sum.inr d | Sum.inr d, Sum.inl _ => d.edge
      | _, _ => s(u, u), by intro a b; cases a <;> cases b <;> rfl⟩ e') ?_ ?_ ?_
  · intro e' he'
    simp only [Finset.mem_filter, tripleLift, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at he'
    rcases he' with ⟨⟨d, hd, rfl⟩ | ⟨d, _, rfl⟩, hmem⟩
    · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      subst hmem; exact Finset.mem_filter.mpr ⟨hd, Sym2.mem_mk_left _ _⟩
    · simp at hmem
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, tripleLift, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at he₁ he₂
    rcases he₁ with ⟨⟨d₁, _, rfl⟩ | ⟨d₁, _, rfl⟩, hm₁⟩
    · rcases he₂ with ⟨⟨d₂, _, rfl⟩ | ⟨d₂, _, rfl⟩, hm₂⟩
      · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hm₁ hm₂
        rcases (dart_edge_eq_iff d₁ d₂).mp heq with rfl | hsym
        · rfl
        · exact absurd (by rw [← Dart.fst_symm, ← hsym, ← hm₁, ← hm₂] : d₂.snd = d₂.fst)
            d₂.snd_ne_fst
      · simp at hm₂
    · simp at hm₁
  · intro e he
    obtain ⟨heω, hue⟩ := Finset.mem_filter.mp he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
    let d : G.Dart := ⟨(u, w), G.mem_edgeFinset.mp (hω heω)⟩
    exact ⟨s(Sum.inl u, Sum.inr d),
      Finset.mem_filter.mpr ⟨(mem_tripleLift_inl_inr G ω d).mpr heω, Sym2.mem_mk_left _ _⟩, rfl⟩

private lemma mem_tripleSubdivision_even_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω' : Finset (Sym2 (V ⊕ G.Dart))} (hω' : ω' ∈ G.tripleSubdivision.evenSubgraphs) (d : G.Dart) :
    s(Sum.inl d.fst, Sum.inr d) ∈ ω' ↔ s(Sum.inr d, Sum.inr d.symm) ∈ ω' := by
  obtain ⟨hsub, hdeg⟩ := (mem_evenSubgraphs_iff G.tripleSubdivision).mp hω'
  set e₁ : Sym2 (V ⊕ G.Dart) := s(Sum.inl d.fst, Sum.inr d)
  set e₂ : Sym2 (V ⊕ G.Dart) := s(Sum.inr d, Sum.inr d.symm)
  have hfilt : ω'.filter (Sum.inr d ∈ ·) ⊆ {e₁, e₂} := by
    intro e he
    obtain ⟨heω, hde⟩ := Finset.mem_filter.mp he
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hde
    have hadj : G.tripleSubdivision.Adj (Sum.inr d) x :=
      G.tripleSubdivision.mem_edgeFinset.mp (hsub heω)
    cases x with
    | inl u =>
      have hu : d.fst = u := (tripleSubdivision_adj_inr_inl G d u).mp hadj
      subst hu; simp [e₁, Sym2.eq_swap]
    | inr d' =>
      have hd' : d' = d.symm := (tripleSubdivision_adj_inr_inr G d d').mp hadj
      subst hd'; simp [e₂]
  have hsingle : ∀ a b, a ∈ ω' → b ∉ ω' → Sum.inr d ∈ a → ω'.filter (Sum.inr d ∈ ·) ⊆ {a, b} →
      False := by
    intro a b ha hb hda hsub'
    have hEq : ω'.filter (Sum.inr d ∈ ·) = {a} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, by rintro rfl; exact ⟨ha, hda⟩⟩
      rcases Finset.mem_insert.mp (hsub' (Finset.mem_filter.mpr h)) with rfl | h2
      · rfl
      · exact absurd (Finset.mem_singleton.mp h2 ▸ h.1) hb
    exact Nat.not_even_one (by simpa [hEq] using hdeg (Sum.inr d))
  by_cases h1 : e₁ ∈ ω' <;> by_cases h2 : e₂ ∈ ω'
  · simp [h1, h2]
  · exact (hsingle e₁ e₂ h1 h2 (Sym2.mem_mk_right _ _) hfilt).elim
  · exact (hsingle e₂ e₁ h2 h1 (Sym2.mem_mk_left _ _)
      (hfilt.trans (by simp [Finset.pair_comm]))).elim
  · simp [h1, h2]

private lemma tripleLift_tripleUnlift (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω' : Finset (Sym2 (V ⊕ G.Dart))} (hω' : ω' ∈ G.tripleSubdivision.evenSubgraphs) :
    tripleLift G (tripleUnlift G ω') = ω' := by
  have hsub := ((mem_evenSubgraphs_iff G.tripleSubdivision).mp hω').1
  have hmem_unlift : ∀ d : G.Dart,
      d.edge ∈ tripleUnlift G ω' ↔ s(Sum.inr d, Sum.inr d.symm) ∈ ω' := by
    intro d
    simp only [tripleUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h ↦ ⟨d, h, rfl⟩⟩
    rintro ⟨d', hd', heq⟩
    rcases (dart_edge_eq_iff d' d).mp heq with rfl | rfl
    · exact hd'
    · simpa [Sym2.eq_swap] using hd'
  ext e'
  constructor
  · intro he'
    simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at he'
    rcases he' with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact (mem_tripleSubdivision_even_iff G hω' d).mpr ((hmem_unlift d).mp hd)
    · exact (hmem_unlift d).mp hd
  · intro he'
    have hedge : e' ∈ G.tripleSubdivision.edgeFinset := hsub he'
    induction e' using Sym2.ind with | _ a b =>
    have hadj : G.tripleSubdivision.Adj a b := G.tripleSubdivision.mem_edgeFinset.mp hedge
    cases a with
    | inl u => cases b with
      | inl v => exact (tripleSubdivision_adj_inl_inl G u v hadj).elim
      | inr d =>
        have hu : d.fst = u := (tripleSubdivision_adj_inl_inr G u d).mp hadj
        subst hu
        exact (mem_tripleLift_inl_inr G _ d).mpr
          ((hmem_unlift d).mpr ((mem_tripleSubdivision_even_iff G hω' d).mp he'))
    | inr d => cases b with
      | inl u =>
        have hu : d.fst = u := (tripleSubdivision_adj_inr_inl G d u).mp hadj
        subst hu; rw [Sym2.eq_swap] at he' ⊢
        exact (mem_tripleLift_inl_inr G _ d).mpr
          ((hmem_unlift d).mpr ((mem_tripleSubdivision_even_iff G hω' d).mp he'))
      | inr d' =>
        have hd' : d' = d.symm := (tripleSubdivision_adj_inr_inr G d d').mp hadj
        subst hd'; exact (mem_tripleLift_inr_inr G _ d).mpr ((hmem_unlift d).mpr he')

private lemma prod_tripleLift {R : Type*} [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → R) (y : Sym2 (V ⊕ G.Dart) → R)
    (hxy : ∀ d : G.Dart,
      x d.edge = y s(Sum.inl d.fst, Sum.inr d) * y s(Sum.inr d, Sum.inr d.symm) *
        y s(Sum.inr d.symm, Sum.inl d.snd)) :
    ∀ ω : Finset (Sym2 V), ω ⊆ G.edgeFinset →
      ∏ e' ∈ tripleLift G ω, y e' = ∏ e ∈ ω, x e := by
  intro ω
  induction ω using Finset.induction with
  | empty => intro _; simp [tripleLift]
  | @insert e ω heω ih =>
    intro hsub
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hsub (Finset.mem_insert_self e ω))
    have hωG : ω ⊆ G.edgeFinset := (Finset.subset_insert e ω).trans hsub
    induction e using Sym2.ind with | _ u v =>
    let d : G.Dart := ⟨(u, v), heG⟩
    set e₁ : Sym2 (V ⊕ G.Dart) := s(Sum.inl d.fst, Sum.inr d)
    set e₂ : Sym2 (V ⊕ G.Dart) := s(Sum.inr d, Sum.inr d.symm)
    set e₃ : Sym2 (V ⊕ G.Dart) := s(Sum.inr d.symm, Sum.inl d.snd)
    have h12 : e₁ ≠ e₂ := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    have h13 : e₁ ≠ e₃ := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨_, h'⟩
      · cases h'
      · exact d.symm_ne (Sum.inr.inj h').symm
    have h23 : e₂ ≠ e₃ := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
    have h1_not : e₁ ∉ tripleLift G ω := by rw [mem_tripleLift_inl_inr]; exact heω
    have h2_not : e₂ ∉ tripleLift G ω := by rw [mem_tripleLift_inr_inr]; exact heω
    have h3_not : e₃ ∉ tripleLift G ω := by
      rw [show e₃ = s(Sum.inl d.symm.fst, Sum.inr d.symm) from Sym2.eq_swap,
        mem_tripleLift_inl_inr, Dart.edge_symm]; exact heω
    have hlift_ins : tripleLift G (insert s(u, v) ω) =
        insert e₁ (insert e₂ (insert e₃ (tripleLift G ω))) := by
      ext e'; simp only [Finset.mem_insert]
      constructor
      · intro h'
        simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert] at h'
        rcases h' with ⟨d', hde | hdω, rfl⟩ | ⟨d', hde | hdω, rfl⟩
        · rcases (dart_edge_eq_iff d' d).mp hde with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr ((mem_tripleLift_inl_inr G ω d').mpr hdω)))
        · rcases (dart_edge_eq_iff d' d).mp hde with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl (by simp [e₂, Sym2.eq_swap]))
        · exact Or.inr (Or.inr (Or.inr ((mem_tripleLift_inr_inr G ω d').mpr hdω)))
      · rintro (rfl | rfl | rfl | h')
        · exact (mem_tripleLift_inl_inr G _ d).mpr (Finset.mem_insert_self _ _)
        · exact (mem_tripleLift_inr_inr G _ d).mpr (Finset.mem_insert_self _ _)
        · rw [show e₃ = s(Sum.inl d.symm.fst, Sum.inr d.symm) from Sym2.eq_swap,
            mem_tripleLift_inl_inr, Dart.edge_symm]; exact Finset.mem_insert_self _ _
        · simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h' ⊢
          rcases h' with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
          · exact Or.inl ⟨d', Finset.mem_insert_of_mem hd', rfl⟩
          · exact Or.inr ⟨d', Finset.mem_insert_of_mem hd', rfl⟩
    rw [hlift_ins, Finset.prod_insert (by simp [h12, h13, h1_not]),
      Finset.prod_insert (by simp [h23, h2_not]), Finset.prod_insert h3_not,
      ih hωG, Finset.prod_insert heω, ← mul_assoc, ← mul_assoc]
    congr 1; exact (hxy d).symm

/-- **Triple-subdivision invariance**: subdividing every edge `s(u, v)` of `G` into a 3-edge path
leaves the even-subgraph partition function unchanged whenever each edge weight `x s(u, v)` equals
the product of the three corresponding subdivided edge weights. -/
theorem evenSubgraphPartition_tripleSubdivision {R : Type*} [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → R) (y : Sym2 (V ⊕ G.Dart) → R)
    (hxy : ∀ d : G.Dart,
      x d.edge = y s(Sum.inl d.fst, Sum.inr d) * y s(Sum.inr d, Sum.inr d.symm) *
        y s(Sum.inr d.symm, Sum.inl d.snd)) :
    G.tripleSubdivision.evenSubgraphPartition y = G.evenSubgraphPartition x := by
  rw [evenSubgraphPartition_def, evenSubgraphPartition_def]
  have hsub_unlift : ∀ ω', tripleUnlift G ω' ⊆ G.edgeFinset := by
    intro ω' e he
    simp only [tripleUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨d, _, rfl⟩; exact G.mem_edgeFinset.mpr d.edge_mem
  refine Finset.sum_nbij' (tripleUnlift G) (tripleLift G) ?_ ?_ ?_ ?_ ?_
  · intro ω' hω'
    rw [mem_evenSubgraphs_iff]
    refine ⟨hsub_unlift ω', fun u ↦ ?_⟩
    rw [← tripleLift_filter_inl_card G (hsub_unlift ω') u, tripleLift_tripleUnlift G hω']
    exact ((mem_evenSubgraphs_iff G.tripleSubdivision).mp hω').2 (Sum.inl u)
  · intro ω hω
    obtain ⟨hsub, hdeg⟩ := (mem_evenSubgraphs_iff G).mp hω
    rw [mem_evenSubgraphs_iff]
    refine ⟨fun e' he' ↦ ?_, fun v ↦ ?_⟩
    · simp only [tripleLift, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at he'
      rcases he' with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩ <;> simp
    · cases v with
      | inl u => rw [tripleLift_filter_inl_card G hsub u]; exact hdeg u
      | inr d =>
        rw [tripleLift_filter_inr G ω d]
        split_ifs
        · have hne : s(Sum.inl d.fst, Sum.inr d) ≠ s(Sum.inr d, Sum.inr d.symm) := by
            intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
          rw [Finset.card_pair hne]; exact even_two
        · simp
  · exact fun _ hω' ↦ tripleLift_tripleUnlift G hω'
  · intro ω hω
    ext e
    simp only [tripleUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_tripleLift_inr_inr]
    refine ⟨by rintro ⟨d, hd, rfl⟩; exact hd, fun he ↦ ?_⟩
    have hedge := G.mem_edgeFinset.mp (((mem_evenSubgraphs_iff G).mp hω).1 he)
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), hedge⟩, he, rfl⟩
  · intro ω' hω'
    rw [← prod_tripleLift G x y hxy (tripleUnlift G ω') (hsub_unlift ω'),
      tripleLift_tripleUnlift G hω']

end TripleLift

end TripleSubdivision

/-! ### Section 3: Straight-line planar embeddings and turning angles -/

section PlanarEmbeddings

variable {V : Type*}

/-- A map `z : V → ℂ` is a *straight-line planar embedding* of `G` if `z` is injective, distinct
edges have disjoint open straight-line segments, and no vertex lies in the open segment of an edge
not incident to it. -/
def IsStraightLinePlanarEmbedding (G : SimpleGraph V) (z : V → ℂ) : Prop :=
  Function.Injective z ∧
  (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (z u₁) (z v₁)) (openSegment ℝ (z u₂) (z v₂))) ∧
  (∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → z w ∉ openSegment ℝ (z u) (z v))

/-- Definitional expansion of `SimpleGraph.IsStraightLinePlanarEmbedding`. -/
theorem isStraightLinePlanarEmbedding_def (G : SimpleGraph V) (z : V → ℂ) :
    G.IsStraightLinePlanarEmbedding z =
      (Function.Injective z ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (z u₁) (z v₁)) (openSegment ℝ (z u₂) (z v₂))) ∧
      (∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → z w ∉ openSegment ℝ (z u) (z v))) :=
  rfl

@[simp, grind =]
theorem isStraightLinePlanarEmbedding_iff {G : SimpleGraph V} {z : V → ℂ} :
    G.IsStraightLinePlanarEmbedding z ↔
      Function.Injective z ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (z u₁) (z v₁)) (openSegment ℝ (z u₂) (z v₂))) ∧
      (∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → z w ∉ openSegment ℝ (z u) (z v)) :=
  Iff.rfl

/-- A straight-line planar embedding of `G` restricts to a straight-line planar embedding of any
subgraph `H ≤ G`. -/
theorem IsStraightLinePlanarEmbedding.mono {H G : SimpleGraph V} {z : V → ℂ}
    (hHG : H ≤ G) (hz : G.IsStraightLinePlanarEmbedding z) : H.IsStraightLinePlanarEmbedding z :=
  ⟨hz.1, fun _ _ _ _ h₁ h₂ hne ↦ hz.2.1 (hHG h₁) (hHG h₂) hne,
    fun _ _ _ h hwu hwv ↦ hz.2.2 (hHG h) hwu hwv⟩

/-- In a straight-line planar embedding, the endpoints of every dart have distinct images. -/
theorem IsStraightLinePlanarEmbedding.dart_snd_ne_fst {G : SimpleGraph V} {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) (d : G.Dart) : z d.snd ≠ z d.fst :=
  fun h ↦ d.snd_ne_fst (hz.1 h)

/-- In a straight-line planar embedding, distinct edges incident to a common vertex `u` have
distinct complex arguments. -/
theorem IsStraightLinePlanarEmbedding.arg_sub_ne {G : SimpleGraph V} {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {u v₁ v₂ : V}
    (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) (hne : v₁ ≠ v₂) :
    Complex.arg (z v₁ - z u) ≠ Complex.arg (z v₂ - z u) := by
  intro harg
  have hw₁ : z v₁ - z u ≠ 0 := sub_ne_zero.mpr fun h ↦ h₁.ne' (hz.1 h)
  have hw₂ : z v₂ - z u ≠ 0 := sub_ne_zero.mpr fun h ↦ h₂.ne' (hz.1 h)
  have hscale : ((‖z v₂ - z u‖ / ‖z v₁ - z u‖ : ℝ) : ℂ) * (z v₁ - z u) = z v₂ - z u := by
    simpa only [Complex.ofReal_div] using (Complex.arg_eq_arg_iff hw₁ hw₂).mp harg
  set r : ℝ := ‖z v₂ - z u‖ / ‖z v₁ - z u‖
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hw₂) (norm_pos_iff.mpr hw₁)
  rcases lt_trichotomy r 1 with hr_lt | hr_eq | hr_gt
  · have hmem : z v₂ ∈ openSegment ℝ (z u) (z v₁) := by
      refine ⟨1 - r, r, sub_pos.mpr hr_lt, hr_pos, sub_add_cancel 1 r, ?_⟩
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination hscale
    exact hz.2.2 h₁ h₂.ne' hne.symm hmem
  · have : z v₁ - z u = z v₂ - z u := by
      rw [hr_eq, Complex.ofReal_one, one_mul] at hscale; exact hscale
    exact hne (hz.1 (sub_left_inj.mp this))
  · have hmem : z v₁ ∈ openSegment ℝ (z u) (z v₂) := by
      refine ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt), inv_pos.mpr hr_pos,
        sub_add_cancel 1 r⁻¹, ?_⟩
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
      have hinv : (r : ℂ)⁻¹ * (z v₂ - z u) = z v₁ - z u := by
        rw [← hscale, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      linear_combination hinv
    exact hz.2.2 h₂ h₁.ne' hne hmem

/-- Positive witness: the standard right-triangle embedding `0, 1, i` of `K₃` is a straight-line
planar embedding. -/
theorem isStraightLinePlanarEmbedding_completeGraph_fin3 :
    (⊤ : SimpleGraph (Fin 3)).IsStraightLinePlanarEmbedding ![0, 1, Complex.I] := by
  let z : Fin 3 → ℂ := ![0, 1, Complex.I]
  have hinj : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [z, Complex.ext_iff] at hab ⊢
  refine ⟨hinj, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro p ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩
    have hre := congrArg Complex.re (hp₁.trans hp₂.symm)
    have him := congrArg Complex.im (hp₁.trans hp₂.symm)
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      simp at h₁ h₂ hne hre him <;> linarith
  · intro u v w huv hwu hwv
    rintro ⟨a, b, ha, hb, hab, hp⟩
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp at huv hwu hwv hre him <;> linarith

/-- Negative witness: placing `K₄` at the vertices of the unit square `0, 1, 1 + i, i` fails to be
a straight-line planar embedding because the two diagonals cross at `(1 + i) / 2`. -/
theorem not_isStraightLinePlanarEmbedding_completeGraph_fin4_square :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsStraightLinePlanarEmbedding
        ![0, 1, 1 + Complex.I, Complex.I] := by
  intro hz
  have hdisj := hz.2.1 (u₁ := (0 : Fin 4)) (v₁ := 2) (u₂ := 1) (v₂ := 3)
    (by decide) (by decide) (by decide)
  set m : ℂ := ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  have hm₁ : m ∈ openSegment ℝ (0 : ℂ) (1 + Complex.I) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [m, Complex.real_smul]; ring⟩
  have hm₂ : m ∈ openSegment ℝ (1 : ℂ) Complex.I :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [m, Complex.real_smul]; ring⟩
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- The direction angle of a dart `d` under `z : V → ℂ`, defined as
`Complex.arg (z d.snd - z d.fst)` in `(-π, π]`. -/
noncomputable def dartAngle {G : SimpleGraph V} (z : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (z d.snd - z d.fst)

/-- Definitional expansion of `SimpleGraph.dartAngle`. -/
theorem dartAngle_def {G : SimpleGraph V} (z : V → ℂ) (d : G.Dart) :
    dartAngle z d = Complex.arg (z d.snd - z d.fst) := rfl

/-- `SimpleGraph.dartAngle` always lies strictly above `-π`. -/
theorem neg_pi_lt_dartAngle {G : SimpleGraph V} (z : V → ℂ) (d : G.Dart) : -π < dartAngle z d :=
  Complex.neg_pi_lt_arg _

/-- `SimpleGraph.dartAngle` is always at most `π`. -/
theorem dartAngle_le_pi {G : SimpleGraph V} (z : V → ℂ) (d : G.Dart) : dartAngle z d ≤ π :=
  Complex.arg_le_pi _

/-- In a straight-line planar embedding, distinct darts sharing their initial vertex have distinct
dart angles. -/
theorem IsStraightLinePlanarEmbedding.dartAngle_ne {G : SimpleGraph V} {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {d₁ d₂ : G.Dart}
    (hfst : d₁.fst = d₂.fst) (hne : d₁ ≠ d₂) : dartAngle z d₁ ≠ dartAngle z d₂ := by
  have hsnd : d₁.snd ≠ d₂.snd := fun h ↦ hne (Dart.ext _ _ (Prod.ext hfst h))
  rw [dartAngle_def, dartAngle_def, ← hfst]
  exact hz.arg_sub_ne d₁.adj (hfst ▸ d₂.adj) hsnd

/-- The turning angle from dart `d₁` to dart `d₂` under `z : V → ℂ`, defined as
`Complex.arg ((z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst))` in `(-π, π]`. -/
noncomputable def turningAngle {G : SimpleGraph V} (z : V → ℂ) (d₁ d₂ : G.Dart) : ℝ :=
  Complex.arg ((z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst))

/-- Definitional expansion of `SimpleGraph.turningAngle`. -/
theorem turningAngle_def {G : SimpleGraph V} (z : V → ℂ) (d₁ d₂ : G.Dart) :
    turningAngle z d₁ d₂ = Complex.arg ((z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst)) := rfl

/-- `SimpleGraph.turningAngle` always lies strictly above `-π`. -/
theorem neg_pi_lt_turningAngle {G : SimpleGraph V} (z : V → ℂ) (d₁ d₂ : G.Dart) :
    -π < turningAngle z d₁ d₂ := Complex.neg_pi_lt_arg _

/-- `SimpleGraph.turningAngle` is always at most `π`. -/
theorem turningAngle_le_pi {G : SimpleGraph V} (z : V → ℂ) (d₁ d₂ : G.Dart) :
    turningAngle z d₁ d₂ ≤ π := Complex.arg_le_pi _

/-- Reversing a nonzero dart shifts its angle by `-π` when `0 < dartAngle z d` and by `+π` when
`dartAngle z d ≤ 0`. -/
theorem dartAngle_sub_dartAngle_symm {G : SimpleGraph V} {z : V → ℂ} {d : G.Dart}
    (h : z d.snd ≠ z d.fst) :
    dartAngle z d - dartAngle z d.symm = if 0 < dartAngle z d then π else -π := by
  set w : ℂ := z d.snd - z d.fst
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have hsym : z d.symm.snd - z d.symm.fst = -w := by
    change z d.fst - z d.snd = -(z d.snd - z d.fst); ring
  rw [dartAngle_def, dartAngle_def, hsym]
  split_ifs with hpos
  · have hcond : 0 < w.im ∨ w.im = 0 ∧ w.re < 0 := by
      rcases lt_trichotomy w.im 0 with him | him | him
      · exact absurd (Complex.arg_neg_iff.mpr him) (not_lt.mpr hpos.le)
      · right; refine ⟨him, ?_⟩
        rcases lt_trichotomy w.re 0 with hre | hre | hre
        · exact hre
        · exact absurd (Complex.ext hre him) hw
        · exact absurd (Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩) hpos.ne'
      · exact Or.inl him
    linarith [Complex.arg_neg_eq_arg_sub_pi_iff.mpr hcond]
  · have hcond : w.im < 0 ∨ w.im = 0 ∧ 0 < w.re := by
      rcases lt_trichotomy w.im 0 with him | him | him
      · exact Or.inl him
      · right; refine ⟨him, ?_⟩
        rcases lt_trichotomy w.re 0 with hre | hre | hre
        · exact absurd (Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩ ▸ Real.pi_pos) hpos
        · exact absurd (Complex.ext hre him) hw
        · exact hre
      · have harg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him.le
        have harg_ne : w.arg ≠ 0 := fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2
        exact absurd (lt_of_le_of_ne harg_nn harg_ne.symm) hpos
    linarith [Complex.arg_neg_eq_arg_add_pi_iff.mpr hcond]

/-- For a dart with distinct endpoint images, `0 < dartAngle z d.symm` iff `¬ 0 < dartAngle z d`. -/
theorem dartAngle_symm_pos_iff {G : SimpleGraph V} {z : V → ℂ} {d : G.Dart}
    (h : z d.snd ≠ z d.fst) : 0 < dartAngle z d.symm ↔ ¬ 0 < dartAngle z d := by
  have hsub := dartAngle_sub_dartAngle_symm h
  have hle := dartAngle_le_pi z d
  have hgt := neg_pi_lt_dartAngle z d
  split_ifs at hsub with hpos
  · exact ⟨fun hs ↦ by linarith, fun hn ↦ (hn hpos).elim⟩
  · exact ⟨fun _ ↦ hpos, fun _ ↦ by linarith⟩

/-- Half-angle exponential identity for a dart and its reversal:
`i * exp ((i / 2) * (dartAngle z d - dartAngle z d.symm)) = if 0 < dartAngle z d then -1 else 1`. -/
theorem I_mul_exp_half_dartAngle_sub_symm {G : SimpleGraph V} {z : V → ℂ} {d : G.Dart}
    (h : z d.snd ≠ z d.fst) :
    Complex.I * Complex.exp (Complex.I / 2 * (dartAngle z d - dartAngle z d.symm)) =
      if 0 < dartAngle z d then -1 else 1 := by
  rw [← Complex.ofReal_sub, dartAngle_sub_dartAngle_symm h]
  split_ifs
  · rw [show Complex.I / 2 * (π : ℂ) = (π / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
  · rw [show Complex.I / 2 * ((-π : ℝ) : ℂ) = -((π / 2 : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_neg,
      Complex.I_mul_I, neg_neg]

/-- Turning angle from a reversed dart `d₁.symm` to `d₂` expressed via the difference of their dart
angles `dartAngle z d₂ - dartAngle z d₁`. -/
theorem turningAngle_symm_left {G : SimpleGraph V} {z : V → ℂ} {d₁ d₂ : G.Dart}
    (h₁ : z d₁.snd ≠ z d₁.fst) (h₂ : z d₂.snd ≠ z d₂.fst)
    (hne : dartAngle z d₁ ≠ dartAngle z d₂) :
    turningAngle z d₁.symm d₂ =
      if dartAngle z d₁ < dartAngle z d₂ then
        dartAngle z d₂ - dartAngle z d₁ - π
      else
        dartAngle z d₂ - dartAngle z d₁ + π := by
  set w₁ : ℂ := z d₁.snd - z d₁.fst
  set w₂ : ℂ := z d₂.snd - z d₂.fst
  have hw₁ : w₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hw₂ : w₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hsym : z d₁.symm.snd - z d₁.symm.fst = -w₁ := by
    change z d₁.fst - z d₁.snd = -(z d₁.snd - z d₁.fst); ring
  have hcoe : (turningAngle z d₁.symm d₂ : Real.Angle) =
      ((dartAngle z d₂ - dartAngle z d₁ - π : ℝ) : Real.Angle) := by
    rw [turningAngle_def, dartAngle_def, dartAngle_def, hsym,
      Complex.arg_div_coe_angle hw₂ (neg_ne_zero.mpr hw₁), Complex.arg_neg_coe_angle hw₁]
    simp only [Real.Angle.coe_sub]; abel
  have hlt₁ := neg_pi_lt_dartAngle z d₁; have hle₁ := dartAngle_le_pi z d₁
  have hlt₂ := neg_pi_lt_dartAngle z d₂; have hle₂ := dartAngle_le_pi z d₂
  have htoReal : (turningAngle z d₁.symm d₂ : Real.Angle).toReal = turningAngle z d₁.symm d₂ :=
    Complex.arg_coe_angle_toReal_eq_arg _
  rw [← htoReal, hcoe]
  split_ifs with hlt
  · exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
  · have hgt : dartAngle z d₂ < dartAngle z d₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hshift : ((dartAngle z d₂ - dartAngle z d₁ - π : ℝ) : Real.Angle) =
        ((dartAngle z d₂ - dartAngle z d₁ + π : ℝ) : Real.Angle) := by
      rw [show dartAngle z d₂ - dartAngle z d₁ + π =
          (dartAngle z d₂ - dartAngle z d₁ - π) + 2 * π by ring,
        Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [hshift]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩

/-- Half-angle exponential of `turningAngle z d₁.symm d₂`, factoring out `±i` and separating the
dependence on `dartAngle z d₁` and `dartAngle z d₂`. -/
theorem exp_half_turningAngle_symm_left {G : SimpleGraph V} {z : V → ℂ} {d₁ d₂ : G.Dart}
    (h₁ : z d₁.snd ≠ z d₁.fst) (h₂ : z d₂.snd ≠ z d₂.fst)
    (hne : dartAngle z d₁ ≠ dartAngle z d₂) :
    Complex.exp (Complex.I / 2 * turningAngle z d₁.symm d₂) =
      (if dartAngle z d₁ < dartAngle z d₂ then -Complex.I else Complex.I) *
        Complex.exp (Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁)) := by
  rw [turningAngle_symm_left h₁ h₂ hne]
  split_ifs
  · rw [show Complex.I / 2 * ((dartAngle z d₂ - dartAngle z d₁ - π : ℝ) : ℂ) =
        -((π / 2 : ℂ) * Complex.I) + Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · rw [show Complex.I / 2 * ((dartAngle z d₂ - dartAngle z d₁ + π : ℝ) : ℂ) =
        (π / 2 : ℂ) * Complex.I + Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]

end PlanarEmbeddings

/-! ### Section 4: Kac–Ward matrix, reversal involution, and alternating conjugation -/

section KacWardMatrix

variable {V : Type*} [DecidableEq V]

/-- The Kac–Ward transition matrix `Λ_G(z, x)` on `G.Dart`, with `(d₁, d₂)` entry
`x d₁.symm * x d₂ * exp ((i / 2) * turningAngle z d₁ d₂)` when `d₁` and `d₂` form a
non-backtracking step (`d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd`), and `0` otherwise. -/
noncomputable def kacWardMatrix (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) :
    Matrix G.Dart G.Dart ℂ :=
  fun d₁ d₂ ↦
    if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then
      x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)
    else 0

/-- Definitional expansion of `SimpleGraph.kacWardMatrix`. -/
theorem kacWardMatrix_def (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) :
    kacWardMatrix G z x = fun d₁ d₂ ↦
      if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then
        x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)
      else 0 := rfl

@[simp, grind =]
theorem kacWardMatrix_apply (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) (d₁ d₂ : G.Dart) :
    kacWardMatrix G z x d₁ d₂ =
      if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then
        x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)
      else 0 := rfl

/-- The dart-reversal involution matrix `J` on `G.Dart` with entries `J d₁ d₂ = 1` if
`d₂ = d₁.symm` and `0` otherwise. -/
def kacWardReversal (G : SimpleGraph V) (R : Type*) [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  fun d₁ d₂ ↦ if d₂ = d₁.symm then 1 else 0

/-- Definitional expansion of `SimpleGraph.kacWardReversal`. -/
theorem kacWardReversal_def (G : SimpleGraph V) {R : Type*} [Zero R] [One R] :
    kacWardReversal G R = fun d₁ d₂ ↦ if d₂ = d₁.symm then 1 else 0 := rfl

@[simp, grind =]
theorem kacWardReversal_apply (G : SimpleGraph V) {R : Type*} [Zero R] [One R] (d₁ d₂ : G.Dart) :
    kacWardReversal G R d₁ d₂ = if d₂ = d₁.symm then 1 else 0 := rfl

/-- The dart-reversal matrix is an involution: `J * J = 1`. -/
@[simp]
theorem kacWardReversal_mul_self {R : Type*} [Fintype V] [NonAssocSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    kacWardReversal G R * kacWardReversal G R = 1 := by
  ext d₁ d₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single d₁.symm]
  · simp [kacWardReversal_apply, eq_comm]
  · intro d _ hd; simp [kacWardReversal_apply, hd]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Left multiplication of `kacWardMatrix` by `kacWardReversal` produces a block-diagonal matrix
indexed by outgoing darts sharing their initial vertex `d₁.fst = d₂.fst`. -/
theorem kacWardReversal_mul_kacWardMatrix_apply [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → ℂ) (x : G.Dart → ℂ) (d₁ d₂ : G.Dart) :
    (kacWardReversal G ℂ * kacWardMatrix G z x) d₁ d₂ =
      if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ then
        x d₁ * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁.symm d₂)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d₁.symm]
  · rw [kacWardReversal_apply, ite_eq_left rfl, one_mul, kacWardMatrix_apply, Dart.symm_symm]
    have hcond : (d₁.symm.snd = d₂.fst ∧ d₁.symm.fst ≠ d₂.snd) ↔ (d₁.fst = d₂.fst ∧ d₁ ≠ d₂) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (heq ▸ rfl)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (Dart.ext _ _ (Prod.ext h1 heq))⟩⟩
    exact if_congr hcond rfl rfl
  · intro d _ hd; simp [hd]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The determinant of the dart-reversal involution matrix equals `(-1) ^ G.edgeFinset.card`. -/
theorem det_kacWardReversal {R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (kacWardReversal G R).det = (-1 : R) ^ G.edgeFinset.card := by
  let σ : Equiv.Perm G.Dart := Dart.symm_involutive.toPerm Dart.symm
  have hmat : kacWardReversal G R = σ.permMatrix R := by
    ext d₁ d₂
    rw [kacWardReversal_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp [σ, eq_comm]
  have hsq : σ ^ 2 = 1 := Equiv.ext fun d ↦ Dart.symm_symm d
  have hcard_fix : Fintype.card (Function.fixedPoints σ) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨d, hd⟩ ↦ d.symm_ne hd⟩
  rw [hmat, Matrix.det_permutation, Equiv.Perm.sign_of_pow_two_eq_one hsq, hcard_fix,
    Nat.sub_zero, SimpleGraph.dart_card_eq_twice_card_edges, Nat.mul_div_cancel_left _ zero_lt_two]
  simp

/-- The explicit alternating Kasteleyn–Kac–Ward matrix `K_G(z, x)` on `G.Dart`, obtained by
conjugating `i * J * (1 - Λ_G(z, x))` by the diagonal half-angle matrix. -/
noncomputable def kacWardSkewMatrix (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) :
    Matrix G.Dart G.Dart ℂ :=
  fun d₁ d₂ ↦
    if d₂ = d₁.symm then
      if 0 < dartAngle z d₁ then -1 else 1
    else if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ then
      (if dartAngle z d₁ < dartAngle z d₂ then -1 else 1) * x d₁ * x d₂
    else 0

/-- Definitional expansion of `SimpleGraph.kacWardSkewMatrix`. -/
theorem kacWardSkewMatrix_def (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) :
    kacWardSkewMatrix G z x = fun d₁ d₂ ↦
      if d₂ = d₁.symm then
        if 0 < dartAngle z d₁ then -1 else 1
      else if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ then
        (if dartAngle z d₁ < dartAngle z d₂ then -1 else 1) * x d₁ * x d₂
      else 0 := rfl

@[simp, grind =]
theorem kacWardSkewMatrix_diag (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) (d : G.Dart) :
    kacWardSkewMatrix G z x d d = 0 := by simp [kacWardSkewMatrix_def, d.symm_ne.symm]

@[simp, grind =]
theorem kacWardSkewMatrix_symm (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ) (d : G.Dart) :
    kacWardSkewMatrix G z x d d.symm = if 0 < dartAngle z d then -1 else 1 := by
  simp [kacWardSkewMatrix_def]

/-- Off-diagonal entry of `kacWardSkewMatrix` for two distinct darts sharing their initial
vertex. -/
theorem kacWardSkewMatrix_same_fst (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ)
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) (hne : d₁ ≠ d₂) :
    kacWardSkewMatrix G z x d₁ d₂ =
      (if dartAngle z d₁ < dartAngle z d₂ then -1 else 1) * x d₁ * x d₂ := by
  have hnsym : d₂ ≠ d₁.symm := fun h ↦ d₁.fst_ne_snd (by rw [hfst, h]; rfl)
  simp [kacWardSkewMatrix_def, hnsym, hfst, hne]

/-- Entries of `kacWardSkewMatrix` vanish when `d₂ ≠ d₁.symm` and `d₁.fst ≠ d₂.fst`. -/
theorem kacWardSkewMatrix_other (G : SimpleGraph V) (z : V → ℂ) (x : G.Dart → ℂ)
    {d₁ d₂ : G.Dart} (hnsym : d₂ ≠ d₁.symm) (hfst : d₁.fst ≠ d₂.fst) :
    kacWardSkewMatrix G z x d₁ d₂ = 0 := by simp [kacWardSkewMatrix_def, hnsym, hfst]

private lemma inv_diagonal_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) :
    (Matrix.diagonal (fun i ↦ Complex.exp (g i)))⁻¹ =
      Matrix.diagonal (fun i ↦ (Complex.exp (g i))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

/-- For a straight-line planar embedding `z`, `kacWardSkewMatrix G z x` equals the diagonal
conjugation `i • (D * (J * (1 - Λ)) * D⁻¹)` where `D = diag(exp((i/2) * dartAngle z d))`. -/
theorem kacWardSkewMatrix_eq_conj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) (x : G.Dart → ℂ) :
    kacWardSkewMatrix G z x =
      Complex.I •
        (Matrix.diagonal (fun d : G.Dart ↦ Complex.exp (Complex.I / 2 * dartAngle z d)) *
          (kacWardReversal G ℂ * (1 - kacWardMatrix G z x)) *
          (Matrix.diagonal
            (fun d : G.Dart ↦ Complex.exp (Complex.I / 2 * dartAngle z d)))⁻¹) := by
  let f : G.Dart → ℂ := fun d ↦ Complex.exp (Complex.I / 2 * dartAngle z d)
  rw [inv_diagonal_exp]
  ext d₁ d₂
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_sub, mul_one, Matrix.sub_apply]
  have hf_ratio :
      f d₁ * (f d₂)⁻¹ = Complex.exp (Complex.I / 2 * (dartAngle z d₁ - dartAngle z d₂)) := by
    simp only [f, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  by_cases hsym : d₂ = d₁.symm
  · subst hsym
    have hJ : kacWardReversal G ℂ d₁ d₁.symm = 1 := by simp
    have hJL : (kacWardReversal G ℂ * kacWardMatrix G z x) d₁ d₁.symm = 0 := by
      rw [kacWardReversal_mul_kacWardMatrix_apply]; exact ite_eq_right (fun h ↦ d₁.fst_ne_snd h.1)
    rw [kacWardSkewMatrix_symm, hJ, hJL, mul_one, mul_zero, sub_zero]
    exact (I_mul_exp_half_dartAngle_sub_symm (hz.dart_snd_ne_fst d₁)).symm.trans (by rw [hf_ratio])
  · have hJ : kacWardReversal G ℂ d₁ d₂ = 0 := by simp [hsym]
    by_cases hfst : d₁.fst = d₂.fst
    · by_cases heq : d₁ = d₂
      · subst heq
        have hJL : (kacWardReversal G ℂ * kacWardMatrix G z x) d₁ d₁ = 0 := by
          rw [kacWardReversal_mul_kacWardMatrix_apply]; exact ite_eq_right (fun h ↦ h.2 rfl)
        rw [kacWardSkewMatrix_diag, hJ, hJL, mul_zero, sub_self, zero_mul, mul_zero]
      · have hJL : (kacWardReversal G ℂ * kacWardMatrix G z x) d₁ d₂ =
            x d₁ * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁.symm d₂) := by
          rw [kacWardReversal_mul_kacWardMatrix_apply]; exact ite_eq_left ⟨hfst, heq⟩
        rw [kacWardSkewMatrix_same_fst G z x hfst heq, hJ, hJL, mul_zero, zero_sub,
          exp_half_turningAngle_symm_left
            (hz.dart_snd_ne_fst d₁) (hz.dart_snd_ne_fst d₂) (hz.dartAngle_ne hfst heq)]
        have hcancel :
            Complex.exp (Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁)) *
              (f d₁ * (f d₂)⁻¹) = 1 := by
          rw [hf_ratio, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring
        have hrearr :
            Complex.I *
              (-(f d₁ *
                (x d₁ * x d₂ *
                  ((if dartAngle z d₁ < dartAngle z d₂ then -Complex.I else Complex.I) *
                    Complex.exp (Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁))))) *
                (f d₂)⁻¹) =
              (-(Complex.I *
                  (if dartAngle z d₁ < dartAngle z d₂ then -Complex.I else Complex.I))) *
                x d₁ * x d₂ *
                (Complex.exp (Complex.I / 2 * (dartAngle z d₂ - dartAngle z d₁)) *
                  (f d₁ * (f d₂)⁻¹)) := by ring
        rw [hrearr, hcancel, mul_one]
        split_ifs <;> simp [Complex.I_mul_I]
    · have hJL : (kacWardReversal G ℂ * kacWardMatrix G z x) d₁ d₂ = 0 := by
        rw [kacWardReversal_mul_kacWardMatrix_apply]; exact ite_eq_right (fun h ↦ hfst h.1)
      rw [kacWardSkewMatrix_other G z x hsym hfst, hJ, hJL, mul_zero, sub_self, zero_mul, mul_zero]

/-- For a straight-line planar embedding `z`, `kacWardSkewMatrix G z x` is an alternating matrix
(skew-symmetric with zero diagonal). -/
theorem isAlternating_kacWardSkewMatrix (G : SimpleGraph V) {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) (x : G.Dart → ℂ) :
    (kacWardSkewMatrix G z x).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun d ↦ kacWardSkewMatrix_diag G z x d⟩
  ext d₁ d₂
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hsym : d₂ = d₁.symm
  · subst hsym
    have hLHS : kacWardSkewMatrix G z x d₁.symm d₁ = if 0 < dartAngle z d₁.symm then -1 else 1 := by
      simpa only [Dart.symm_symm] using kacWardSkewMatrix_symm G z x d₁.symm
    rw [hLHS, kacWardSkewMatrix_symm]
    have hpos_iff := dartAngle_symm_pos_iff (hz.dart_snd_ne_fst d₁)
    by_cases h : 0 < dartAngle z d₁
    · rw [ite_eq_left h, ite_eq_right (fun hs ↦ hpos_iff.mp hs h), neg_neg]
    · rw [ite_eq_right h, ite_eq_left (hpos_iff.mpr h)]
  · have hsym' : d₁ ≠ d₂.symm := fun h ↦ hsym (by rw [h, Dart.symm_symm])
    by_cases hfst : d₁.fst = d₂.fst
    · by_cases heq : d₁ = d₂
      · subst heq; simp
      · rw [kacWardSkewMatrix_same_fst G z x hfst.symm (Ne.symm heq),
          kacWardSkewMatrix_same_fst G z x hfst heq]
        rcases lt_or_gt_of_ne (hz.dartAngle_ne hfst heq) with hlt | hgt
        · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt]; ring
        · rw [ite_eq_left hgt, ite_eq_right hgt.not_gt]; ring
    · rw [kacWardSkewMatrix_other G z x hsym' (Ne.symm hfst),
        kacWardSkewMatrix_other G z x hsym hfst, neg_zero]

/-- **Determinant identity for the Kasteleyn–Kac–Ward matrix**: for any straight-line planar
embedding `z` of a finite simple graph `G`,
`det (kacWardSkewMatrix G z x) = det (1 - kacWardMatrix G z x)`. -/
theorem det_kacWardSkewMatrix_eq_det_one_sub_kacWardMatrix [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) (x : G.Dart → ℂ) :
    (kacWardSkewMatrix G z x).det = (1 - kacWardMatrix G z x).det := by
  let D : Matrix G.Dart G.Dart ℂ :=
    Matrix.diagonal fun d ↦ Complex.exp (Complex.I / 2 * dartAngle z d)
  have hD_mul_inv : D * D⁻¹ = 1 := by
    rw [inv_diagonal_exp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext d; exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hdet_D : D.det * D⁻¹.det = 1 := by rw [← Matrix.det_mul, hD_mul_inv, Matrix.det_one]
  rw [kacWardSkewMatrix_eq_conj G hz x, Matrix.det_smul, SimpleGraph.dart_card_eq_twice_card_edges,
    pow_mul, Complex.I_sq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_kacWardReversal G]
  calc
    (-1 : ℂ) ^ G.edgeFinset.card *
        (D.det * ((-1 : ℂ) ^ G.edgeFinset.card * (1 - kacWardMatrix G z x).det) * D⁻¹.det)
        = ((-1 : ℂ) ^ G.edgeFinset.card * (-1 : ℂ) ^ G.edgeFinset.card) *
            (D.det * D⁻¹.det) * (1 - kacWardMatrix G z x).det := by ring
    _ = ((-1 : ℂ) * (-1 : ℂ)) ^ G.edgeFinset.card * 1 * (1 - kacWardMatrix G z x).det := by
          rw [mul_pow, hdet_D]
    _ = (1 - kacWardMatrix G z x).det := by simp

end KacWardMatrix

end SimpleGraph
