module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.Graph.Biadjacency

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.EdgeEnds

/-!
# Complete Multigraphs and Bounded-Multiplicity Embeddings

This module defines the *complete multigraph* `Graph.completeMultigraph V m` ($\lambda K_V$) of
multiplicity `m : ℕ` on an arbitrary vertex type `V`, establishes its basic incidence, edge-set,
and multiplicity API, proves the canonical isomorphism
`completeMultigraph V 1 ≃ Graph.ofSimpleGraph ⊤`, and proves the universality theorem that every
finite-edge loopless multigraph `G` with all pairwise edge multiplicities at most `m` admits a
vertex- and edge-injective multigraph homomorphism into `completeMultigraph V(G) m`.

## Main declarations

- `Graph.completeMultigraph`: the loopless complete multigraph on `V` with `m` parallel edges per
  distinct unordered vertex pair.
- `Graph.edgeMultiplicity_completeMultigraph`, `Graph.maxMultiplicity_completeMultigraph`: exact
  pairwise and maximum edge multiplicities of `completeMultigraph V m`.
- `Graph.natCard_edgeSet_completeMultigraph`, `Graph.card_edgeSet_completeMultigraph_fin`: exact
  edge-count formula `m * (Nat.card V).choose 2`.
- `Graph.Iso.completeMultigraph`: functorial isomorphism induced by a vertex equivalence `V ≃ W`.
- `Graph.completeMultigraphOneIso`: canonical isomorphism between `completeMultigraph V 1` and
  `Graph.ofSimpleGraph (⊤ : SimpleGraph V)`.
- `Graph.exists_injective_hom_completeMultigraph`: universal embedding of any finite-edge loopless
  multigraph of bounded multiplicity into `completeMultigraph V(G) m`.
-/

public section

open scoped Graph

namespace Graph

section CompleteMultigraph

variable {α β V W : Type*}

/-- The *complete multigraph* `completeMultigraph V m` (`m K_V`) on vertex type `V` with `m`
parallel edges between every pair of distinct vertices and no loops. -/
def completeMultigraph (V : Type*) (m : ℕ) : Graph V (Sym2 V × Fin m) where
  vertexSet := Set.univ
  edgeSet := {e | ¬ e.1.IsDiag}
  IsLink e x y := x ≠ y ∧ e.1 = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap]; exact heq⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hxy hvw := by
    rcases Sym2.eq_iff.mp (hxy.2.symm.trans hvw.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨p, _⟩
    induction p using Sym2.ind with | _ x y =>
    simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
    refine ⟨fun hne ↦ ⟨x, y, hne, rfl⟩, fun ⟨u, v, huv, heq⟩ hxy ↦ ?_⟩
    rw [hxy] at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem vertexSet_completeMultigraph (V : Type*) (m : ℕ) :
    V(completeMultigraph V m) = Set.univ := by rfl

@[simp, grind =]
theorem edgeSet_completeMultigraph (V : Type*) (m : ℕ) :
    E(completeMultigraph V m) = {e : Sym2 V × Fin m | ¬ e.1.IsDiag} := by rfl

theorem mem_edgeSet_completeMultigraph_iff (V : Type*) (m : ℕ) (e : Sym2 V × Fin m) :
    e ∈ E(completeMultigraph V m) ↔ ¬ e.1.IsDiag := by rfl

@[simp, grind =]
theorem isLink_completeMultigraph_iff (V : Type*) (m : ℕ) (e : Sym2 V × Fin m) (x y : V) :
    (completeMultigraph V m).IsLink e x y ↔ x ≠ y ∧ e.1 = s(x, y) := by rfl

@[simp, grind =]
theorem adj_completeMultigraph_iff (V : Type*) (m : ℕ) (x y : V) :
    (completeMultigraph V m).Adj x y ↔ x ≠ y ∧ 0 < m :=
  ⟨fun ⟨e, hne, _⟩ ↦ ⟨hne, Fin.pos e.2⟩, fun ⟨hne, hm⟩ ↦ ⟨(s(x, y), ⟨0, hm⟩), hne, rfl⟩⟩

@[simp, grind =]
theorem inc_completeMultigraph_iff (V : Type*) (m : ℕ) (e : Sym2 V × Fin m) (x : V) :
    (completeMultigraph V m).Inc e x ↔ ¬ e.1.IsDiag ∧ x ∈ e.1 := by
  refine ⟨fun ⟨y, hne, heq⟩ ↦ ⟨by rw [heq, Sym2.mk_isDiag_iff]; exact hne, by
      rw [heq]; exact Sym2.mem_mk_left x y⟩,
    fun ⟨hdiag, hx⟩ ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
      ⟨y, fun hxy ↦ hdiag (by subst hxy; rw [hy]; exact Sym2.diag_isDiag x), hy⟩⟩

/-- Every complete multigraph `completeMultigraph V m` is loopless. -/
instance instLooplessCompleteMultigraph (V : Type*) (m : ℕ) :
    (completeMultigraph V m).Loopless where
  not_isLoopAt _ _ h := h.1 rfl

theorem finite_edgeSet_completeMultigraph [Finite V] (m : ℕ) :
    Finite E(completeMultigraph V m) := inferInstance

/-- Exact link-edge set between two vertices in `completeMultigraph V m`. -/
theorem linkEdgeSet_completeMultigraph [DecidableEq V] (m : ℕ) (x y : V) :
    (completeMultigraph V m).linkEdgeSet x y =
      if x = y then ∅ else Set.range fun i : Fin m ↦ (s(x, y), i) := by
  ext e
  split_ifs with hxy
  · subst hxy; simp [mem_linkEdgeSet_iff]
  · simp only [mem_linkEdgeSet_iff, isLink_completeMultigraph_iff, hxy, ne_eq,
      not_false_eq_true, true_and, Set.mem_range]
    exact ⟨fun he ↦ ⟨e.2, Prod.ext he.symm rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]⟩

theorem edgeMultiplicity_completeMultigraph_self (V : Type*) (m : ℕ) (x : V) :
    (completeMultigraph V m).edgeMultiplicity x x = 0 :=
  (completeMultigraph V m).edgeMultiplicity_self_eq_zero x

/-- Distinct vertices in `completeMultigraph V m` are joined by exactly `m` parallel edges. -/
theorem edgeMultiplicity_completeMultigraph_of_ne {V : Type*} (m : ℕ) {x y : V} (hne : x ≠ y) :
    (completeMultigraph V m).edgeMultiplicity x y = m := by
  classical
  rw [edgeMultiplicity_def, linkEdgeSet_completeMultigraph, ite_eq_right hne, ← Set.image_univ,
    Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2, Set.ncard_univ, Nat.card_fin]

/-- Exact edge multiplicity formula for `completeMultigraph V m`. -/
theorem edgeMultiplicity_completeMultigraph [DecidableEq V] (m : ℕ) (x y : V) :
    (completeMultigraph V m).edgeMultiplicity x y = if x = y then 0 else m := by
  split_ifs with hxy
  · subst hxy; exact edgeMultiplicity_completeMultigraph_self V m x
  · exact edgeMultiplicity_completeMultigraph_of_ne m hxy

/-- On a finite nontrivial vertex type `V`, `completeMultigraph V m` has maximum multiplicity
`m`. -/
theorem maxMultiplicity_completeMultigraph (V : Type*) [Finite V] [Nontrivial V] (m : ℕ) :
    (completeMultigraph V m).maxMultiplicity = m := by
  classical
  obtain ⟨x, y, hne⟩ := exists_pair_ne V
  refine le_antisymm ?_ ?_
  · rw [maxMultiplicity_le_iff]
    intro u _ v _
    rw [edgeMultiplicity_completeMultigraph]
    split_ifs <;> omega
  · calc m = (completeMultigraph V m).edgeMultiplicity x y :=
          (edgeMultiplicity_completeMultigraph_of_ne m hne).symm
      _ ≤ (completeMultigraph V m).maxMultiplicity :=
          (completeMultigraph V m).edgeMultiplicity_le_maxMultiplicity x y

/-- Equivalence identifying `E(completeMultigraph V m)` with `(⊤ : SimpleGraph V).edgeSet × Fin m`.
-/
def edgeSetCompleteMultigraphEquiv (V : Type*) (m : ℕ) :
    E(completeMultigraph V m) ≃ (⊤ : SimpleGraph V).edgeSet × Fin m where
  toFun e := (⟨e.1.1, by simpa [SimpleGraph.edgeSet_top] using e.2⟩, e.1.2)
  invFun p := ⟨(p.1.1, p.2), by simpa [SimpleGraph.edgeSet_top] using p.1.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) rfl

@[simp, grind =]
theorem edgeSetCompleteMultigraphEquiv_apply (V : Type*) (m : ℕ)
    (e : E(completeMultigraph V m)) :
    edgeSetCompleteMultigraphEquiv V m e =
      (⟨e.1.1, by simpa [SimpleGraph.edgeSet_top] using e.2⟩, e.1.2) := by rfl

@[simp, grind =]
theorem edgeSetCompleteMultigraphEquiv_symm_apply (V : Type*) (m : ℕ)
    (p : (⊤ : SimpleGraph V).edgeSet × Fin m) :
    ((edgeSetCompleteMultigraphEquiv V m).symm p : Sym2 V × Fin m) = (p.1.1, p.2) := by rfl

/-- On `[Finite V]`, `completeMultigraph V m` has `m * (Nat.card V).choose 2` edges. -/
theorem natCard_edgeSet_completeMultigraph (V : Type*) [Finite V] (m : ℕ) :
    Nat.card E(completeMultigraph V m) = m * (Nat.card V).choose 2 := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_congr (edgeSetCompleteMultigraphEquiv V m), Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card, mul_comm]

/-- On `Fin n`, `completeMultigraph (Fin n) m` has `m * n.choose 2` edges. -/
theorem card_edgeSet_completeMultigraph_fin (n m : ℕ) :
    Nat.card E(completeMultigraph (Fin n) m) = m * n.choose 2 := by
  rw [natCard_edgeSet_completeMultigraph, Nat.card_fin]

private lemma sym2_map_isDiag_iff {e : V ≃ W} {p : Sym2 V} : (p.map e).IsDiag ↔ p.IsDiag := by
  induction p using Sym2.ind with | _ x y => simp [Sym2.mk_isDiag_iff]

/-- Lift a vertex equivalence `V ≃ W` to a multigraph isomorphism
`(completeMultigraph V m).Iso (completeMultigraph W m)`. -/
def Iso.completeMultigraph (e : V ≃ W) (m : ℕ) :
    (completeMultigraph V m).Iso (completeMultigraph W m) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨e v.1, Set.mem_univ _⟩
      invFun := fun w ↦ ⟨e.symm w.1, Set.mem_univ _⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  edgeEquiv :=
    { toFun := fun f ↦ ⟨(f.1.1.map e, f.1.2), by
        rw [mem_edgeSet_completeMultigraph_iff, sym2_map_isDiag_iff]; exact f.2⟩
      invFun := fun g ↦ ⟨(g.1.1.map e.symm, g.1.2), by
        rw [mem_edgeSet_completeMultigraph_iff, sym2_map_isDiag_iff]; exact g.2⟩
      left_inv := fun f ↦ Subtype.ext (Prod.ext (by dsimp only; rw [Sym2.map_map]; simp) rfl)
      right_inv := fun g ↦ Subtype.ext (Prod.ext (by dsimp only; rw [Sym2.map_map]; simp) rfl) }
  map_isLink_iff f x y := by
    simp only [isLink_completeMultigraph_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      Subtype.coe_inj]
    refine and_congr_right fun _ ↦ ?_
    calc f.1.1.map e = s(e x.1, e y.1) ↔ f.1.1.map e = s(x.1, y.1).map e := Iff.rfl
      _ ↔ f.1.1 = s(x.1, y.1) := (Sym2.map.injective e.injective).eq_iff

@[simp, grind =]
theorem Iso.completeMultigraph_vertexEquiv_apply (e : V ≃ W) (m : ℕ)
    (v : V(Graph.completeMultigraph V m)) :
    ((Iso.completeMultigraph e m).vertexEquiv v : W) = e v.1 := by rfl

@[simp, grind =]
theorem Iso.completeMultigraph_edgeEquiv_apply (e : V ≃ W) (m : ℕ)
    (f : E(Graph.completeMultigraph V m)) :
    ((Iso.completeMultigraph e m).edgeEquiv f : Sym2 W × Fin m) = (f.1.1.map e, f.1.2) := by rfl

@[simp, grind =]
theorem Iso.completeMultigraph_symm_vertexEquiv_apply (e : V ≃ W) (m : ℕ)
    (w : V(Graph.completeMultigraph W m)) :
    ((Iso.completeMultigraph e m).vertexEquiv.symm w : V) = e.symm w.1 := by rfl

@[simp, grind =]
theorem Iso.completeMultigraph_symm_edgeEquiv_apply (e : V ≃ W) (m : ℕ)
    (g : E(Graph.completeMultigraph W m)) :
    ((Iso.completeMultigraph e m).edgeEquiv.symm g : Sym2 V × Fin m) =
      (g.1.1.map e.symm, g.1.2) := by rfl

/-- Canonical isomorphism identifying `completeMultigraph V 1` with `Graph.ofSimpleGraph ⊤`. -/
def completeMultigraphOneIso (V : Type*) :
    (completeMultigraph V 1).Iso (ofSimpleGraph (⊤ : SimpleGraph V)) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v.1, Set.mem_univ _⟩
      invFun := fun v ↦ ⟨v.1, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := fun f ↦ ⟨f.1.1, by simpa [edgeSet_ofSimpleGraph] using f.2⟩
      invFun := fun p ↦ ⟨(p.1, 0), by simpa [edgeSet_ofSimpleGraph] using p.2⟩
      left_inv := fun f ↦ Subtype.ext (Prod.ext rfl (Fin.eq_zero _).symm)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_isLink_iff f x y := by
    simp only [ofSimpleGraph_isLink, isLink_completeMultigraph_iff]
    refine ⟨fun ⟨h₁, _⟩ ↦ ⟨fun hxy ↦ f.2 ?_, h₁⟩,
      fun ⟨_, h₂⟩ ↦ ⟨h₂, by simpa [edgeSet_ofSimpleGraph] using f.2⟩⟩
    change f.1.1 = s(x.1, y.1) at h₁
    rw [h₁, hxy]
    exact Sym2.diag_isDiag _

@[simp, grind =]
theorem completeMultigraphOneIso_vertexEquiv_apply (v : V(completeMultigraph V 1)) :
    ((completeMultigraphOneIso V).vertexEquiv v : V) = v.1 := by rfl

@[simp, grind =]
theorem completeMultigraphOneIso_edgeEquiv_apply (e : E(completeMultigraph V 1)) :
    ((completeMultigraphOneIso V).edgeEquiv e : Sym2 V) = e.1.1 := by rfl

@[simp, grind =]
theorem completeMultigraphOneIso_symm_vertexEquiv_apply (v : V(ofSimpleGraph (⊤ : SimpleGraph V))) :
    ((completeMultigraphOneIso V).vertexEquiv.symm v : V) = v.1 := by rfl

@[simp, grind =]
theorem completeMultigraphOneIso_symm_edgeEquiv_apply (e : E(ofSimpleGraph (⊤ : SimpleGraph V))) :
    ((completeMultigraphOneIso V).edgeEquiv.symm e : Sym2 V × Fin 1) = (e.1, 0) := by rfl

/-- Every finite-edge loopless multigraph `G` whose edge multiplicities are all at most `m` admits
a vertex- and edge-injective multigraph homomorphism into `completeMultigraph V(G) m`. -/
theorem exists_injective_hom_completeMultigraph {G : Graph α β} [G.Loopless] [Finite E(G)]
    {m : ℕ} (hm : ∀ x y : V(G), G.edgeMultiplicity x.1 y.1 ≤ m) :
    ∃ φ : G.Hom (completeMultigraph V(G) m),
      Function.Injective φ.vertexFun ∧ Function.Injective φ.edgeFun := by
  classical
  have hfiber_card : ∀ p : Sym2 V(G), Nat.card (G.edgeEnds ⁻¹' {p}) ≤ m := fun p ↦ by
    induction p using Sym2.ind with | _ x y =>
    have hbij : (G.edgeEnds ⁻¹' {s(x, y)}) ≃ G.linkEdgeSet x.1 y.1 :=
      { toFun := fun e ↦ ⟨e.1.1, (G.mem_linkEdgeSet_iff _ _ _).mpr
          ((G.edgeEnds_eq_iff_isLink e.1 x y).mp e.2)⟩
        invFun := fun e ↦ ⟨⟨e.1, ((G.mem_linkEdgeSet_iff _ _ _).mp e.2).edge_mem⟩,
          (G.edgeEnds_eq_iff_isLink _ x y).mpr ((G.mem_linkEdgeSet_iff _ _ _).mp e.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_coe_set_eq, ← edgeMultiplicity_def]
    exact hm x y
  let idx : ∀ p : Sym2 V(G), (G.edgeEnds ⁻¹' {p}) → Fin m := fun p ↦
    (Fin.castLEEmb (hfiber_card p)) ∘ (Finite.equivFin (G.edgeEnds ⁻¹' {p}))
  have hidx_inj : ∀ p, Function.Injective (idx p) := fun p ↦
    (Fin.castLEEmb (hfiber_card p)).injective.comp (Finite.equivFin _).injective
  have hnot_diag : ∀ e : E(G), ¬ (G.edgeEnds e).IsDiag := fun e ↦ by
    generalize hp : G.edgeEnds e = p
    induction p using Sym2.ind with | _ a b =>
    intro hdiag
    rw [Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    exact G.not_isLoopAt e.1 a.1 ((G.edgeEnds_eq_iff_isLink e a a).mp hp)
  refine ⟨{ vertexFun := fun v ↦ ⟨v, Set.mem_univ _⟩
            edgeFun := fun e ↦ ⟨(G.edgeEnds e, idx (G.edgeEnds e) ⟨e, rfl⟩), hnot_diag e⟩
            map_isLink := fun {e x y} h ↦ ⟨fun heq ↦ h.ne (congrArg Subtype.val heq),
              (G.edgeEnds_eq_iff_isLink ⟨e, h.edge_mem⟩ ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩).mpr h⟩ },
    fun _ _ h ↦ congrArg Subtype.val h, fun e₁ e₂ h ↦ ?_⟩
  obtain ⟨hp, hi⟩ := Prod.ext_iff.mp (congrArg Subtype.val h)
  have haux : ∀ p₁ p₂ : Sym2 V(G), ∀ h₁ : e₁ ∈ G.edgeEnds ⁻¹' {p₁},
      ∀ h₂ : e₂ ∈ G.edgeEnds ⁻¹' {p₂}, p₁ = p₂ →
        idx p₁ ⟨e₁, h₁⟩ = idx p₂ ⟨e₂, h₂⟩ → e₁ = e₂ := fun p₁ p₂ h₁ h₂ hpeq hieq ↦ by
    subst hpeq; exact congrArg Subtype.val (hidx_inj p₁ hieq)
  exact haux _ _ rfl rfl hp hi

end CompleteMultigraph

end Graph
