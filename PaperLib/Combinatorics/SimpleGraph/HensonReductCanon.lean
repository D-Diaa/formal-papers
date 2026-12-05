module

public import PaperLib.Combinatorics.SimpleGraph.ColoredOrderedRamsey
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases

/-!
# Local Interpolation, Edge-Count Reduction, and Structural Ramsey Canonization

This module provides the finitary model-theoretic and structural Ramsey infrastructure used to
prove reduct rigidity dichotomies for universal `K_n`-free ultrahomogeneous graphs (`n ≥ 3`).

We establish:
1. Local interpolation (`exists_aut_eq_on_finset_implies_all_perm`) and ultrahomogeneous extension
   of finite partial graph isomorphisms (`exists_graphIso_of_finset_map`).
2. Ordered edge-pair counts on finite vertex subsets (`orderedEdgePairCount`) and strong-induction
   reduction from edge-count decrease to full symmetric automorphism groups.
3. Iterated finite structural Ramsey canonization (`exists_canonical_adjoinEdge_embedding`) for
   `4`-colored linearly ordered graphs whose edge-adjoined extensions are `K_n`-free.
-/

public section

namespace SimpleGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure PaperLib.FirstOrder.Language
  PaperLib.SimpleGraph

universe u v w

/-! ### Part 1: Local Interpolation, Ultrahomogeneity Extension, and Edge-Count Reduction -/

private abbrev IsAutPerm {V : Type w} {L0 : Language.{u, v}} (S0 : L0.Structure V)
    (p : Equiv.Perm V) : Prop :=
  ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = p

private theorem exists_aut_of_eq_on_finset
    {V : Type w} {L0 : Language.{u, v}} (S0 : L0.Structure V) (p : Equiv.Perm V)
    (h : ∀ S : Finset V, ∃ g : @Language.Equiv L0 V V S0 S0, ∀ x ∈ S, g x = p x) :
    IsAutPerm S0 p := by
  classical
  refine ⟨{
    toEquiv := p
    map_fun' := fun {k} F x ↦ ?_
    map_rel' := fun {k} R x ↦ ?_
  }, rfl⟩
  · let S : Finset V := insert (S0.funMap F x) (Finset.univ.image x)
    obtain ⟨g, hg⟩ := h S
    have hx : g ∘ x = p ∘ x := by
      funext i
      exact hg (x i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i)))
    have hfx : g (S0.funMap F x) = p (S0.funMap F x) := hg _ (Finset.mem_insert_self _ _)
    calc
      p (S0.funMap F x) = g (S0.funMap F x) := hfx.symm
      _ = S0.funMap F (g ∘ x) := g.map_fun' F x
      _ = S0.funMap F (p ∘ x) := by rw [hx]
  · let S : Finset V := Finset.univ.image x
    obtain ⟨g, hg⟩ := h S
    have hx : (p.toFun ∘ x) = (g ∘ x) := by
      funext i
      exact (hg (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))).symm
    rw [hx]
    exact g.map_rel' R x

/-- If every permutation of `V` agrees on every finite subset with an automorphism of an
`L0`-structure `S0`, then every permutation of `V` underlies an automorphism of `S0`. -/
theorem exists_aut_eq_on_finset_implies_all_perm
    {V : Type w} {L0 : Language.{u, v}} (S0 : L0.Structure V)
    (h : ∀ (S : Finset V) (p : Equiv.Perm V),
      ∃ g : @Language.Equiv L0 V V S0 S0, ∀ x ∈ S, g x = p x) :
    ∀ p : Equiv.Perm V, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = p :=
  fun p ↦ exists_aut_of_eq_on_finset S0 p (fun S ↦ h S p)

private lemma inAut_one {V : Type w} {L0 : Language.{u, v}} (S0 : L0.Structure V) :
    IsAutPerm S0 1 :=
  ⟨@Language.Equiv.refl L0 V S0, rfl⟩

private lemma inAut_mul {V : Type w} {L0 : Language.{u, v}} {S0 : L0.Structure V}
    {p q : Equiv.Perm V} (hp : IsAutPerm S0 p) (hq : IsAutPerm S0 q) :
    IsAutPerm S0 (p * q) := by
  rcases hp with ⟨gp, rfl⟩
  rcases hq with ⟨gq, rfl⟩
  exact ⟨gp.comp gq, rfl⟩

private lemma inAut_inv {V : Type w} {L0 : Language.{u, v}} {S0 : L0.Structure V}
    {p : Equiv.Perm V} (hp : IsAutPerm S0 p) :
    IsAutPerm S0 p⁻¹ := by
  rcases hp with ⟨gp, rfl⟩
  exact ⟨gp.symm, rfl⟩

/-- Convert a `Language.graph`-automorphism of `G.structure` to a graph automorphism `G ≃g G`. -/
private def graphIsoOfLangEquiv {V : Type w} {G : SimpleGraph V}
    (e : @Language.Equiv Language.graph V V G.structure G.structure) : G ≃g G := by
  let _ : Language.graph.Structure V := G.structure
  exact
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h := e.map_rel' Language.graphRel.adj ![a, b]
        have h1 : (e.toFun ∘ ![a, b]) = ![e a, e b] := by
          funext i; fin_cases i <;> rfl
        rw [h1] at h
        exact h }

/-- Extend an injective adjacency-preserving map on a finite subset `S` to a graph automorphism
of an ultrahomogeneous graph `G`. -/
theorem exists_graphIso_of_finset_map {V : Type w} {G : SimpleGraph V}
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    (S : Finset V) (φ : V → V)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    (hadj : ∀ x ∈ S, ∀ y ∈ S, G.Adj (φ x) (φ y) ↔ G.Adj x y) :
    ∃ σ : G ≃g G, ∀ x ∈ S, σ x = φ x := by
  let _ : Language.graph.Structure V := G.structure
  let A : Language.graph.Substructure V :=
    { carrier := (S : Set V)
      fun_mem := fun {_} f ↦ Empty.elim f }
  have hAfg : A.FG := by
    refine ⟨S, ?_⟩
    apply le_antisymm
    · exact Language.Substructure.closure_le.mpr (subset_refl _)
    · intro x hx
      exact Language.Substructure.subset_closure hx
  let f : A ↪[Language.graph] V :=
    { toFun := fun x ↦ φ x.1
      inj' := fun x y hxy ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
      map_fun' := fun {_} fn ↦ Empty.elim fn
      map_rel' := fun {k} r v ↦ by
        cases r with
        | adj =>
          have h0 : (v 0).1 ∈ S := (v 0).2
          have h1 : (v 1).1 ∈ S := (v 1).2
          exact hadj (v 0).1 h0 (v 1).1 h1 }
  obtain ⟨g, hg⟩ := hUltra A hAfg f
  refine ⟨graphIsoOfLangEquiv g, fun x hx ↦ ?_⟩
  have hgx := congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩
  change g x = φ x
  exact hgx.symm

/-- Number of ordered adjacent pairs inside a finite vertex subset `S`. -/
noncomputable def orderedEdgePairCount {V : Type w} (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2)).card

/-- Explicit cardinality formula for `orderedEdgePairCount` when adjacency is decidable. -/
theorem orderedEdgePairCount_eq_card_filter {V : Type w} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    orderedEdgePairCount G S = ((S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  classical
  unfold orderedEdgePairCount
  congr 1
  ext p
  simp

/-- The empty vertex set has zero ordered adjacent pairs. -/
@[simp]
theorem orderedEdgePairCount_empty {V : Type w} (G : SimpleGraph V) :
    orderedEdgePairCount G ∅ = 0 := by
  classical
  simp [orderedEdgePairCount]

/-- A finite subset `S` has zero ordered adjacent pairs if and only if it is an independent set. -/
theorem orderedEdgePairCount_eq_zero_iff {V : Type w} (G : SimpleGraph V) (S : Finset V) :
    orderedEdgePairCount G S = 0 ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  simp only [orderedEdgePairCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun h x hx y hy ↦ h x y hx hy, fun h x y hx hy ↦ h x hx y hy⟩

private lemma orderedEdgePairCount_image_perm {V : Type w} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (p : Equiv.Perm V) :
    orderedEdgePairCount G (S.image p) =
      (by classical exact ((S ×ˢ S).filter (fun q ↦ G.Adj (p q.1) (p q.2))).card) := by
  classical
  unfold orderedEdgePairCount
  refine Finset.card_bij (fun q _ ↦ (p.symm q.1, p.symm q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    rcases hq with ⟨⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩, hadj⟩
    rw [← hx', ← hy'] at hadj ⊢
    simpa using ⟨⟨hx, hy⟩, hadj⟩
  · intro q₁ _ q₂ _ h
    ext
    · exact p.symm.injective (congrArg Prod.fst h)
    · exact p.symm.injective (congrArg Prod.snd h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(p q.1, p q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, hq.2⟩

/-- If a permutation `p` creates no new edges inside `S` and destroys at least one edge `u ~ v`
of `S`, then `S.image p` has strictly fewer ordered adjacent pairs than `S`. -/
theorem orderedEdgePairCount_image_lt_of_strict_subset {V : Type w} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (p : Equiv.Perm V)
    (hsub : ∀ x ∈ S, ∀ y ∈ S, G.Adj (p x) (p y) → G.Adj x y)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) (hnot : ¬ G.Adj (p u) (p v)) :
    orderedEdgePairCount G (S.image p) < orderedEdgePairCount G S := by
  classical
  rw [orderedEdgePairCount_image_perm]
  unfold orderedEdgePairCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(u, v), by simp [hu, hv, huv], by simp [hnot]⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨hq.1, hsub q.1 hq.1.1 q.2 hq.1.2 hq.2⟩

/-- On `Fin 3`, the complete graph has `6` ordered adjacent pairs while the edgeless graph has
`0`. -/
theorem exists_nontrivial_orderedEdgePairCount_separation :
    orderedEdgePairCount (⊤ : SimpleGraph (Fin 3)) Finset.univ = 6 ∧
    orderedEdgePairCount (⊥ : SimpleGraph (Fin 3)) Finset.univ = 0 := by
  constructor
  · rw [orderedEdgePairCount_eq_card_filter]; decide
  · rw [orderedEdgePairCount_eq_zero_iff]; simp

/-- If a reduct `S0` of an ultrahomogeneous graph `G` can map every finite subset `S` to an
independent set by an automorphism of `S0`, then every permutation of `V` underlies an
automorphism of `S0`. -/
theorem exists_perm_of_indep_all {V : Type w} {G : SimpleGraph V}
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    {L0 : Language.{u, v}} {S0 : L0.Structure V}
    (hRed : ∀ f : G ≃g G, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = f.toEquiv)
    (hIndep : ∀ S : Finset V, ∃ h : Equiv.Perm V,
      (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
      ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj (h x) (h y)) :
    ∀ p : Equiv.Perm V, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = p := by
  classical
  refine exists_aut_eq_on_finset_implies_all_perm S0 (fun S p ↦ ?_)
  obtain ⟨h₁, hh₁_aut, hh₁_ind⟩ := hIndep S
  obtain ⟨h₂, hh₂_aut, hh₂_ind⟩ := hIndep (S.image p)
  let T : Finset V := S.image h₁
  let φ : V → V := fun x ↦ h₂ (p (h₁.symm x))
  have hφ_inj : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y := fun x _ y _ hxy ↦
    h₁.symm.injective (p.injective (h₂.injective hxy))
  have hφ_adj : ∀ x ∈ T, ∀ y ∈ T, G.Adj (φ x) (φ y) ↔ G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have h1 : ¬ G.Adj (h₁ x₀) (h₁ y₀) := hh₁_ind x₀ hx₀ y₀ hy₀
    have h2 : ¬ G.Adj (h₂ (p x₀)) (h₂ (p y₀)) :=
      hh₂_ind (p x₀) (Finset.mem_image_of_mem p hx₀) (p y₀) (Finset.mem_image_of_mem p hy₀)
    simp [φ, h1, h2]
  obtain ⟨σ, hσ⟩ := exists_graphIso_of_finset_map hUltra T φ hφ_inj hφ_adj
  have hAut : IsAutPerm S0 (h₂⁻¹ * σ.toEquiv * h₁) :=
    inAut_mul (inAut_mul (inAut_inv hh₂_aut) (hRed σ)) hh₁_aut
  rcases hAut with ⟨g, hg⟩
  refine ⟨g, fun x hx ↦ ?_⟩
  have hgx : g x = (h₂⁻¹ * σ.toEquiv * h₁) x := by
    change g.toEquiv x = _
    rw [hg]
  rw [hgx]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have hσx : σ (h₁ x) = φ (h₁ x) := hσ (h₁ x) (Finset.mem_image_of_mem h₁ hx)
  change h₂.symm (σ (h₁ x)) = p x
  rw [hσx]
  simp [φ]

/-- By strong induction on `orderedEdgePairCount`, if every finite subset with at least one edge
can be mapped by an automorphism of `S0` to a subset with strictly fewer edges, then every finite
subset can be mapped to an independent set. -/
theorem exists_indep_of_edge_decrease {V : Type w} [DecidableEq V] {G : SimpleGraph V}
    {L0 : Language.{u, v}} {S0 : L0.Structure V}
    (hDec : ∀ S : Finset V, 0 < orderedEdgePairCount G S →
      ∃ h : Equiv.Perm V,
        (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
        orderedEdgePairCount G (S.image h) < orderedEdgePairCount G S) :
    ∀ S : Finset V, ∃ h : Equiv.Perm V,
      (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
      ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj (h x) (h y) := by
  have hMain : ∀ k : ℕ, ∀ S : Finset V, orderedEdgePairCount G S = k →
      ∃ h : Equiv.Perm V,
        IsAutPerm S0 h ∧
        orderedEdgePairCount G (S.image h) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS
      by_cases hk : k = 0
      · refine ⟨1, inAut_one S0, ?_⟩
        simpa [hk] using hS
      · have hpos : 0 < orderedEdgePairCount G S := by omega
        obtain ⟨h₁, hh₁_aut, hh₁_lt⟩ := hDec S hpos
        obtain ⟨h₂, hh₂_aut, hh₂_zero⟩ :=
          ih (orderedEdgePairCount G (S.image h₁)) (by omega) (S.image h₁) rfl
        refine ⟨h₂ * h₁, inAut_mul hh₂_aut hh₁_aut, ?_⟩
        have himg : S.image (h₂ * h₁) = (S.image h₁).image h₂ := by
          ext x
          simp
        rw [himg]
        exact hh₂_zero
  intro S
  obtain ⟨h, hh_aut, hh_zero⟩ := hMain (orderedEdgePairCount G S) S rfl
  refine ⟨h, hh_aut, fun x hx y hy ↦ ?_⟩
  exact (orderedEdgePairCount_eq_zero_iff G (S.image h)).mp hh_zero
    (h x) (Finset.mem_image_of_mem h hx) (h y) (Finset.mem_image_of_mem h hy)

/-- If not every `L0`-automorphism of `S0` is a graph automorphism of `G`, then some
`L0`-automorphism of `S0` maps an edge of `G` to a non-edge. -/
theorem exists_nonEdge_image_of_not_all_graphIso {V : Type w} {G : SimpleGraph V}
    {L0 : Language.{u, v}} {S0 : L0.Structure V}
    (hNot : ¬ ∀ g : @Language.Equiv L0 V V S0 S0, ∃ f : G ≃g G, f.toEquiv = g.toEquiv) :
    ∃ (g₀ : Equiv.Perm V) (a b : V),
      (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = g₀) ∧
      G.Adj a b ∧ ¬ G.Adj (g₀ a) (g₀ b) := by
  push Not at hNot
  rcases hNot with ⟨g, hg⟩
  have hnotAdj : ¬ ∀ x y : V, G.Adj (g x) (g y) ↔ G.Adj x y := by
    intro hall
    let f : G ≃g G := { toEquiv := g.toEquiv, map_rel_iff' := fun {x y} ↦ hall x y }
    exact hg f rfl
  push Not at hnotAdj
  rcases hnotAdj with ⟨x, y, hxy⟩
  rcases hxy with ⟨hgad, hnot⟩ | ⟨hng, hadj⟩
  · refine ⟨g.symm.toEquiv, g x, g y, ⟨g.symm, rfl⟩, hgad, ?_⟩
    have hx : g.symm.toEquiv (g x) = x := g.symm_apply_apply x
    have hy : g.symm.toEquiv (g y) = y := g.symm_apply_apply y
    rw [hx, hy]
    exact hnot
  · exact ⟨g.toEquiv, x, y, ⟨g, rfl⟩, hadj, hng⟩

/-! ### Part 2: Finite Iterated Structural Ramsey Canonization -/

local notation "L₄" => coloredOrderedGraphLang 4
local notation "lt₄" => coloredOrderedGraphLt 4
local notation "adj₄" => coloredOrderedGraphAdj 4
local notation "col₄" => coloredOrderedGraphCol 4

private structure PatternSpec where
  α : Type
  instFin : Fintype α
  instStr : (L₄).Structure α
  hCOG : IsColoredOrderedGraph 4 α
  hcard : Fintype.card α ≤ 2
  colors : ℕ

private lemma exists_iterated_adjoinEdgeCliqueFree_ramsey
    {n : ℕ} (hn : 3 ≤ n) {ι : Type} (spec : ι → PatternSpec) (idxs : List ι)
    (B : Type) [Finite B] [(L₄).Structure B]
    (hB : IsColoredOrderedGraph 4 B)
    (hBcf : (adjoinEdgeGraph hB.toSimpleGraph hB.vertexColor).CliqueFree n) :
    ∃ (C : Type) (_ : Fintype C) (_ : (L₄).Structure C) (hC : IsColoredOrderedGraph 4 C),
      (adjoinEdgeGraph hC.toSimpleGraph hC.vertexColor).CliqueFree n ∧
      ∀ χ : ∀ i ∈ idxs, (@Language.Embedding L₄ (spec i).α C (spec i).instStr _ →
        Fin (spec i).colors),
        ∃ ιEmb : B ↪[L₄] C, ∀ i (hi : i ∈ idxs)
          (f₁ f₂ : @Language.Embedding L₄ (spec i).α B (spec i).instStr _),
          let _ := (spec i).instStr
          χ i hi (ιEmb.comp f₁) = χ i hi (ιEmb.comp f₂) := by
  classical
  induction idxs with
  | nil =>
    exact ⟨B, Fintype.ofFinite B, inferInstance, hB, hBcf,
      fun _ ↦ ⟨Language.Embedding.refl L₄ B, fun _ hi ↦ nomatch hi⟩⟩
  | cons i rest ih =>
    obtain ⟨C₁, instFin₁, instStr₁, hC₁, hC₁cf, hIH⟩ := ih
    let _ := (spec i).instFin
    let _ := (spec i).instStr
    let _ := instFin₁
    let _ := instStr₁
    obtain ⟨C, instFin, instStr, hC, hCcf, hPart⟩ :=
      exists_adjoinEdgeCliqueFree_ramsey_of_card_le_two hn (spec i).α C₁ (spec i).hCOG hC₁
        (spec i).hcard hC₁cf (spec i).colors
    let _ := instFin
    let _ := instStr
    refine ⟨C, instFin, instStr, hC, hCcf, fun χ ↦ ?_⟩
    rw [relPartitionArrow_iff] at hPart
    obtain ⟨ι₂, hι₂⟩ := hPart (χ i List.mem_cons_self)
    obtain ⟨ι₁, hι₁⟩ := hIH (fun j hj f ↦
      let _ := (spec j).instStr
      χ j (List.mem_cons_of_mem i hj) (ι₂.comp f))
    refine ⟨ι₂.comp ι₁, fun j hj f₁ f₂ ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hι₂ (ι₁.comp f₁) (ι₁.comp f₂)
    · exact hι₁ j hj' f₁ f₂

private abbrev CanonIdx : Type := Fin 4 ⊕ (Fin 4 × Fin 4 × Bool)

private def canonSpec : CanonIdx → PatternSpec
  | Sum.inl c =>
    { α := Unit
      instFin := inferInstance
      instStr := mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)
      hCOG := isColoredOrderedGraph_mk (⊥ : SimpleGraph Unit) (fun _ ↦ c)
      hcard := by simp
      colors := 4 }
  | Sum.inr (c₁, c₂, adjFlag) =>
    { α := Fin 2
      instFin := inferInstance
      instStr := mkColoredOrderedGraphStruct (if adjFlag then (⊤ : SimpleGraph (Fin 2)) else ⊥)
        ![c₁, c₂]
      hCOG := isColoredOrderedGraph_mk _ _
      hcard := by simp
      colors := 2 }

private def canonIdxList : List CanonIdx :=
  (List.finRange 4).map Sum.inl ++
  ((List.finRange 4).flatMap fun c₁ ↦
    (List.finRange 4).flatMap fun c₂ ↦
      [false, true].map fun b ↦ Sum.inr (c₁, c₂, b))

private lemma mem_canonIdxList (idx : CanonIdx) : idx ∈ canonIdxList := by
  cases idx with
  | inl c =>
    simp [canonIdxList]
  | inr p =>
    rcases p with ⟨c₁, c₂, b⟩
    cases b <;> simp [canonIdxList]

private def embedPat1 {B : Type} [(L₄).Structure B] (hB : IsColoredOrderedGraph 4 B)
    {c : Fin 4} {x : B} (hx : hB.vertexColor x = c) :
    @Language.Embedding L₄ Unit B
      (mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)) _ := by
  let _ := mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)
  exact
    { toFun := fun _ ↦ x
      inj' := fun _ _ _ ↦ rfl
      map_fun' := fun {_} f ↦ isEmptyElim f
      map_rel' := fun {k} r v ↦ by
        cases k with
        | zero => exact Empty.elim r
        | succ k' =>
          cases k' with
          | zero =>
            have hv : v = ![()] := by funext i; fin_cases i; rfl
            have hv' : (fun _ : Unit ↦ x) ∘ v = ![x] := by funext i; fin_cases i; rfl
            rw [hv', hv]
            let r' : Fin 4 := r
            change RelMap (col₄ r') ![x] ↔
              (mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)).RelMap
                (col₄ r') ![()]
            rw [mkColoredOrderedGraphStruct_relMap_col, hB.relMap_col_iff, hx, eq_comm]
          | succ k'' =>
            cases k'' with
            | zero =>
              have hv : v = ![(), ()] := by funext i; fin_cases i <;> rfl
              have hv' : (fun _ : Unit ↦ x) ∘ v = ![x, x] := by funext i; fin_cases i <;> rfl
              rw [hv', hv]
              cases r with
              | lt =>
                change RelMap lt₄ ![x, x] ↔
                  (mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)).RelMap
                    lt₄ ![(), ()]
                rw [mkColoredOrderedGraphStruct_relMap_lt]
                exact iff_of_false (hB.1.irrefl x) (lt_irrefl ())
              | adj =>
                change RelMap adj₄ ![x, x] ↔
                  (mkColoredOrderedGraphStruct (⊥ : SimpleGraph Unit) (fun _ ↦ c)).RelMap
                    adj₄ ![(), ()]
                rw [mkColoredOrderedGraphStruct_relMap_adj]
                exact iff_of_false (hB.adj_irrefl x) (by simp)
            | succ _ => exact Empty.elim r }

private def embedPat2 {B : Type} [(L₄).Structure B] (hB : IsColoredOrderedGraph 4 B)
    {c₁ c₂ : Fin 4} {b : Bool} {x y : B} (hlt : RelMap lt₄ ![x, y])
    (hx : hB.vertexColor x = c₁) (hy : hB.vertexColor y = c₂)
    (hb : hB.toSimpleGraph.Adj x y ↔ b = true) :
    @Language.Embedding L₄ (Fin 2) B
      (mkColoredOrderedGraphStruct (if b then (⊤ : SimpleGraph (Fin 2)) else ⊥) ![c₁, c₂]) _ := by
  let S := mkColoredOrderedGraphStruct (if b then (⊤ : SimpleGraph (Fin 2)) else ⊥) ![c₁, c₂]
  let _ := S
  exact
    { toFun := ![x, y]
      inj' := fun i j hij ↦ by
        have hxy : x ≠ y := fun h ↦ hB.1.irrefl x (h ▸ hlt)
        fin_cases i <;> fin_cases j <;> simp_all
      map_fun' := fun {_} f ↦ isEmptyElim f
      map_rel' := fun {k} r v ↦ by
        cases k with
        | zero => exact Empty.elim r
        | succ k' =>
          cases k' with
          | zero =>
            have hv : v = ![v 0] := by funext i; fin_cases i; rfl
            have hv' : (![x, y] ∘ v) =
                ![Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 0)] := by
              funext i; fin_cases i; rfl
            rw [hv', hv]
            let r' : Fin 4 := r
            change RelMap (col₄ r') ![Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 0)] ↔
              S.RelMap (col₄ r') ![v 0]
            rw [mkColoredOrderedGraphStruct_relMap_col, hB.relMap_col_iff]
            have h0 : v 0 = 0 ∨ v 0 = 1 := by omega
            rcases h0 with h0 | h0 <;> rw [h0] <;> simp [hx, hy, eq_comm]
          | succ k'' =>
            cases k'' with
            | zero =>
              have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
              have hv' : (![x, y] ∘ v) =
                  ![Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 0),
                    Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 1)] := by
                funext i; fin_cases i <;> rfl
              have hv0 : v 0 = 0 ∨ v 0 = 1 := by omega
              have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
              rw [hv', hv]
              cases r with
              | lt =>
                change RelMap lt₄ ![Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 0),
                    Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 1)] ↔
                  S.RelMap lt₄ ![v 0, v 1]
                rw [mkColoredOrderedGraphStruct_relMap_lt]
                rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rw [h0, h1]
                · exact iff_of_false (hB.1.irrefl x) (by decide)
                · exact iff_of_true hlt (by decide)
                · exact iff_of_false (hB.1.asymm hlt) (by decide)
                · exact iff_of_false (hB.1.irrefl y) (by decide)
              | adj =>
                change RelMap adj₄ ![Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 0),
                    Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) (v 1)] ↔
                  S.RelMap adj₄ ![v 0, v 1]
                rw [mkColoredOrderedGraphStruct_relMap_adj]
                rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rw [h0, h1]
                · cases b <;> simp [hB.adj_irrefl x]
                · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hB.toSimpleGraph_adj, hb]
                  cases b <;> simp
                · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hB.toSimpleGraph_adj]
                  rw [hB.toSimpleGraph.adj_comm, hb]
                  cases b <;> simp
                · cases b <;> simp [hB.adj_irrefl y]
            | succ _ => exact Empty.elim r }

private def encodeBoolPair (b₁ b₂ : Bool) : Fin 4 :=
  ⟨(if b₁ then 1 else 0) + (if b₂ then 2 else 0), by cases b₁ <;> cases b₂ <;> decide⟩

private def decodeFst (k : Fin 4) : Bool := decide (k = 1 ∨ k = 3)

private def decodeSnd (k : Fin 4) : Bool := decide (k = 2 ∨ k = 3)

private lemma decodeFst_encodeBoolPair (b₁ b₂ : Bool) :
    decodeFst (encodeBoolPair b₁ b₂) = b₁ := by
  cases b₁ <;> cases b₂ <;> rfl

private lemma decodeSnd_encodeBoolPair (b₁ b₂ : Bool) :
    decodeSnd (encodeBoolPair b₁ b₂) = b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

private lemma vertexColor_embedding {B C : Type} [(L₄).Structure B] [(L₄).Structure C]
    (hB : IsColoredOrderedGraph 4 B) (hC : IsColoredOrderedGraph 4 C)
    (ι : B ↪[L₄] C) (x : B) :
    hC.vertexColor (ι x) = hB.vertexColor x := by
  have h1 : RelMap (col₄ (hB.vertexColor x)) ![x] := hB.relMap_col_vertexColor x
  have h2 : RelMap (col₄ (hB.vertexColor x)) (ι ∘ ![x]) :=
    (ι.map_rel' (col₄ (hB.vertexColor x)) ![x]).mpr h1
  have h3 : (ι ∘ ![x]) = ![ι x] := by funext i; fin_cases i; rfl
  rw [h3, hC.relMap_col_iff] at h2
  exact h2.symm

/-- `Type 0` core of `exists_canonical_adjoinEdge_embedding`. -/
private theorem exists_canonical_adjoinEdge_embedding_zero
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} (G : SimpleGraph V)
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    (hUniv : ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G))
    (B : Type) [Finite B] [(L₄).Structure B]
    (hB : IsColoredOrderedGraph 4 B)
    (hBcf : (adjoinEdgeGraph hB.toSimpleGraph hB.vertexColor).CliqueFree n)
    (g₀ : V → V) {a b : V} (hab : G.Adj a b) :
    ∃ (eB : B → V) (ga gb : Fin 4 → Bool) (ge : Fin 4 → Fin 4 → Bool → Bool),
      Function.Injective eB ∧
      (∀ x : B, eB x ≠ a) ∧
      (∀ x : B, eB x ≠ b) ∧
      (∀ x y : B, G.Adj (eB x) (eB y) ↔ hB.toSimpleGraph.Adj x y) ∧
      (∀ x : B, G.Adj a (eB x) ↔ hB.vertexColor x = 1 ∨ hB.vertexColor x = 3) ∧
      (∀ x : B, G.Adj b (eB x) ↔ hB.vertexColor x = 2 ∨ hB.vertexColor x = 3) ∧
      (∀ x : B, G.Adj (g₀ a) (g₀ (eB x)) ↔ ga (hB.vertexColor x) = true) ∧
      (∀ x : B, G.Adj (g₀ b) (g₀ (eB x)) ↔ gb (hB.vertexColor x) = true) ∧
      (∀ x y : B, RelMap lt₄ ![x, y] → ∀ bAdj : Bool,
        (hB.toSimpleGraph.Adj x y ↔ bAdj = true) →
        (G.Adj (g₀ (eB x)) (g₀ (eB y)) ↔
          ge (hB.vertexColor x) (hB.vertexColor y) bAdj = true)) := by
  classical
  obtain ⟨C, instFin, instStr, hC, hCcf, hRamsey⟩ :=
    exists_iterated_adjoinEdgeCliqueFree_ramsey hn canonSpec canonIdxList B hB hBcf
  let _ := instFin
  let _ := instStr
  obtain ⟨e₀⟩ := hUniv (adjoinEdgeGraph hC.toSimpleGraph hC.vertexColor) hCcf
  have hab₀ : G.Adj (e₀ (Sum.inl false)) (e₀ (Sum.inl true)) := by
    rw [e₀.map_rel_iff]
    simp [adjoinEdgeGraph_adj_inl_inl]
  let S₂ : Finset V := {e₀ (Sum.inl false), e₀ (Sum.inl true)}
  let φ₂ : V → V := fun v ↦ if v = e₀ (Sum.inl false) then a else b
  have hne₀ : e₀ (Sum.inl false) ≠ e₀ (Sum.inl true) := hab₀.ne
  have hneab : a ≠ b := hab.ne
  obtain ⟨σ, hσ⟩ := exists_graphIso_of_finset_map hUltra S₂ φ₂
    (fun x hx y hy hxy ↦ by
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [φ₂, hne₀.symm, hneab, hneab.symm] at hxy ⊢)
    (fun x hx y hy ↦ by
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [φ₂, hne₀.symm, hab, hab.symm, hab₀, hab₀.symm])
  have hσ_a : σ (e₀ (Sum.inl false)) = a := by
    simpa [φ₂] using hσ (e₀ (Sum.inl false)) (by simp [S₂])
  have hσ_b : σ (e₀ (Sum.inl true)) = b := by
    simpa [φ₂, hne₀.symm] using hσ (e₀ (Sum.inl true)) (by simp [S₂])
  let eC : C → V := fun c ↦ σ (e₀ (Sum.inr c))
  let χ₁ : C → Fin 4 := fun c ↦
    encodeBoolPair (decide (G.Adj (g₀ a) (g₀ (eC c)))) (decide (G.Adj (g₀ b) (g₀ (eC c))))
  let χ₂ : C → C → Fin 2 := fun c₁ c₂ ↦
    if G.Adj (g₀ (eC c₁)) (g₀ (eC c₂)) then 1 else 0
  let χ : ∀ i ∈ canonIdxList,
      (@Language.Embedding L₄ (canonSpec i).α C (canonSpec i).instStr _ →
        Fin (canonSpec i).colors) := fun i _ f ↦
    match i, f with
    | Sum.inl _, f => χ₁ (f ())
    | Sum.inr (_, _, _), f => χ₂ (f (0 : Fin 2)) (f (1 : Fin 2))
  obtain ⟨ι, hι⟩ := hRamsey χ
  let eB : B → V := fun x ↦ eC (ι x)
  let f1 : Fin 4 → Fin 4 := fun c ↦
    if h : ∃ x : B, hB.vertexColor x = c then χ₁ (ι h.choose) else 0
  let ga : Fin 4 → Bool := fun c ↦ decodeFst (f1 c)
  let gb : Fin 4 → Bool := fun c ↦ decodeSnd (f1 c)
  let ge : Fin 4 → Fin 4 → Bool → Bool := fun c₁ c₂ bAdj ↦
    if h : ∃ x y : B, RelMap lt₄ ![x, y] ∧ hB.vertexColor x = c₁ ∧ hB.vertexColor y = c₂ ∧
        (hB.toSimpleGraph.Adj x y ↔ bAdj = true) then
      decide (χ₂ (ι h.choose) (ι h.choose_spec.choose) = 1)
    else false
  have hχ₁_eq : ∀ x : B, χ₁ (ι x) = f1 (hB.vertexColor x) := by
    intro x
    have hex : ∃ y : B, hB.vertexColor y = hB.vertexColor x := ⟨x, rfl⟩
    simp only [f1, hex, ↓reduceDIte]
    exact hι (Sum.inl (hB.vertexColor x)) (mem_canonIdxList _)
      (embedPat1 hB rfl) (embedPat1 hB hex.choose_spec)
  have hχ₂_eq : ∀ x y : B, RelMap lt₄ ![x, y] → ∀ bAdj : Bool,
      (hB.toSimpleGraph.Adj x y ↔ bAdj = true) →
      (χ₂ (ι x) (ι y) = 1 ↔ ge (hB.vertexColor x) (hB.vertexColor y) bAdj = true) := by
    intro x y hlt bAdj hb
    have hex : ∃ x' y' : B, RelMap lt₄ ![x', y'] ∧ hB.vertexColor x' = hB.vertexColor x ∧
        hB.vertexColor y' = hB.vertexColor y ∧ (hB.toSimpleGraph.Adj x' y' ↔ bAdj = true) :=
      ⟨x, y, hlt, rfl, rfl, hb⟩
    simp only [ge, hex, ↓reduceDIte, decide_eq_true_eq]
    obtain ⟨hlt', hx', hy', hb'⟩ := hex.choose_spec.choose_spec
    have hval : χ₂ (ι x) (ι y) = χ₂ (ι hex.choose) (ι hex.choose_spec.choose) :=
      hι (Sum.inr (hB.vertexColor x, hB.vertexColor y, bAdj)) (mem_canonIdxList _)
        (embedPat2 hB hlt rfl rfl hb) (embedPat2 hB hlt' hx' hy' hb')
    rw [hval]
  refine ⟨eB, ga, gb, ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ι.injective (Sum.inr.inj (e₀.injective (σ.injective hxy)))
  · intro x hxa
    rw [← hσ_a] at hxa
    exact nomatch e₀.injective (σ.injective hxa)
  · intro x hxb
    rw [← hσ_b] at hxb
    exact nomatch e₀.injective (σ.injective hxb)
  · intro x y
    change G.Adj (σ (e₀ (Sum.inr (ι x)))) (σ (e₀ (Sum.inr (ι y)))) ↔ hB.toSimpleGraph.Adj x y
    rw [σ.map_rel_iff, e₀.map_rel_iff, adjoinEdgeGraph_adj_inr_inr, hC.toSimpleGraph_adj,
      hB.toSimpleGraph_adj]
    have hcomp : (ι ∘ ![x, y]) = ![ι x, ι y] := by funext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact ι.map_rel' adj₄ ![x, y]
  · intro x
    change G.Adj a (σ (e₀ (Sum.inr (ι x)))) ↔ _
    rw [← hσ_a, σ.map_rel_iff, e₀.map_rel_iff, adjoinEdgeGraph_adj_inl_false_inr,
      vertexColor_embedding hB hC ι x]
  · intro x
    change G.Adj b (σ (e₀ (Sum.inr (ι x)))) ↔ _
    rw [← hσ_b, σ.map_rel_iff, e₀.map_rel_iff, adjoinEdgeGraph_adj_inl_true_inr,
      vertexColor_embedding hB hC ι x]
  · intro x
    have hdec := congrArg decodeFst (hχ₁_eq x)
    simp only [χ₁, decodeFst_encodeBoolPair] at hdec
    simpa [ga, eB] using (decide_eq_true_iff.symm.trans (by rw [hdec]))
  · intro x
    have hdec := congrArg decodeSnd (hχ₁_eq x)
    simp only [χ₁, decodeSnd_encodeBoolPair] at hdec
    simpa [gb, eB] using (decide_eq_true_iff.symm.trans (by rw [hdec]))
  · intro x y hlt bAdj hb
    rw [← hχ₂_eq x y hlt bAdj hb]
    simp [χ₂, eB]

/-- Given any finite `4`-colored ordered graph `B` whose edge-adjoined extension is `K_n`-free,
any universal `K_n`-free ultrahomogeneous graph `G`, any edge `a ~ b` in `G`, and any permutation
`g₀ : Equiv.Perm V`, there is a graph embedding `eB : B ↪g G` avoiding `{a, b}` whose adjacency
to `a` and `b` matches `vertexColor`, and whose image under `g₀` has adjacency to `g₀ a`, `g₀ b`,
and between ordered pairs determined purely by vertex colors and `B`-adjacency. -/
theorem exists_canonical_adjoinEdge_embedding
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} (G : SimpleGraph V)
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    (hUniv : ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G))
    (B : Type*) [Finite B] [(L₄).Structure B]
    (hB : IsColoredOrderedGraph 4 B)
    (hBcf : (adjoinEdgeGraph hB.toSimpleGraph hB.vertexColor).CliqueFree n)
    (g₀ : Equiv.Perm V) {a b : V} (hab : G.Adj a b) :
    ∃ (eB : B → V) (ga gb : Fin 4 → Bool) (ge : Fin 4 → Fin 4 → Bool → Bool),
      Function.Injective eB ∧
      (∀ x : B, eB x ≠ a) ∧
      (∀ x : B, eB x ≠ b) ∧
      (∀ x y : B, G.Adj (eB x) (eB y) ↔ hB.toSimpleGraph.Adj x y) ∧
      (∀ x : B, G.Adj a (eB x) ↔ hB.vertexColor x = 1 ∨ hB.vertexColor x = 3) ∧
      (∀ x : B, G.Adj b (eB x) ↔ hB.vertexColor x = 2 ∨ hB.vertexColor x = 3) ∧
      (∀ x : B, G.Adj (g₀ a) (g₀ (eB x)) ↔ ga (hB.vertexColor x) = true) ∧
      (∀ x : B, G.Adj (g₀ b) (g₀ (eB x)) ↔ gb (hB.vertexColor x) = true) ∧
      (∀ x y : B, RelMap lt₄ ![x, y] → ∀ bAdj : Bool,
        (hB.toSimpleGraph.Adj x y ↔ bAdj = true) →
        (G.Adj (g₀ (eB x)) (g₀ (eB y)) ↔
          ge (hB.vertexColor x) (hB.vertexColor y) bAdj = true)) := by
  classical
  have _ : Fintype B := Fintype.ofFinite B
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let instB' : (L₄).Structure (Fin (Fintype.card B)) :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun R x ↦ RelMap R (e.symm ∘ x) }
  let iso : @Language.Equiv L₄ B (Fin (Fintype.card B)) _ instB' := by
    let _ := instB'
    exact
      { toEquiv := e
        map_fun' := fun {_} ↦ isEmptyElim
        map_rel' := fun R x ↦ by
          change RelMap R (e.symm ∘ (e ∘ x)) ↔ RelMap R x
          have h : e.symm ∘ (e ∘ x) = x := funext fun i ↦ e.symm_apply_apply (x i)
          rw [h] }
  have hB' : @IsColoredOrderedGraph 4 (Fin (Fintype.card B)) instB' := by
    let _ := instB'
    refine ⟨(IsLinearlyOrderedRel.equiv_iff iso).mp hB.1, ?_, ?_, ?_⟩
    · intro y h
      have h1 : e.symm ∘ ![y, y] = ![e.symm y, e.symm y] := by funext i; fin_cases i <;> rfl
      change RelMap adj₄ (e.symm ∘ ![y, y]) at h; rw [h1] at h
      exact hB.adj_irrefl (e.symm y) h
    · intro y₁ y₂ h
      have h1 : e.symm ∘ ![y₁, y₂] = ![e.symm y₁, e.symm y₂] := by funext i; fin_cases i <;> rfl
      have h2 : e.symm ∘ ![y₂, y₁] = ![e.symm y₂, e.symm y₁] := by funext i; fin_cases i <;> rfl
      change RelMap adj₄ (e.symm ∘ ![y₁, y₂]) at h; rw [h1] at h
      change RelMap adj₄ (e.symm ∘ ![y₂, y₁]); rw [h2]
      exact hB.adj_symm _ _ h
    · intro y
      obtain ⟨k, hk, huniq⟩ := hB.unique_color (e.symm y)
      have h1 : e.symm ∘ ![y] = ![e.symm y] := by funext i; fin_cases i; rfl
      refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
      · change RelMap (col₄ k) (e.symm ∘ ![y]); rwa [h1]
      · change RelMap (col₄ k') (e.symm ∘ ![y]) at hk'; rw [h1] at hk'; exact huniq k' hk'
  have hcol_eq : ∀ y : Fin (Fintype.card B),
      @IsColoredOrderedGraph.vertexColor 4 _ instB' hB' y = hB.vertexColor (e.symm y) := by
    intro y
    let _ := instB'
    have h1 : e.symm ∘ ![y] = ![e.symm y] := by funext i; fin_cases i; rfl
    have hk := hB'.relMap_col_vertexColor y
    change RelMap (col₄ _) (e.symm ∘ ![y]) at hk; rw [h1] at hk
    exact (hB.relMap_col_iff (e.symm y) _).mp hk
  have hB'cf : (adjoinEdgeGraph (@IsColoredOrderedGraph.toSimpleGraph 4 _ instB' hB')
      (@IsColoredOrderedGraph.vertexColor 4 _ instB' hB')).CliqueFree n := by
    let _ := instB'
    intro s hs
    let f : Bool ⊕ Fin (Fintype.card B) ≃ Bool ⊕ B := Equiv.sumCongr (Equiv.refl Bool) e.symm
    refine hBcf (s.image f) ⟨?_, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hadj := hs.1 hx hy (fun h ↦ huv (congrArg f h))
      cases x with
      | inl bx =>
        cases y with
        | inl by_ => simpa [f, adjoinEdgeGraph_adj_inl_inl] using hadj
        | inr ny =>
          cases bx <;> simpa [f, adjoinEdgeGraph_adj_inl_false_inr,
            adjoinEdgeGraph_adj_inl_true_inr, hcol_eq] using hadj
      | inr nx =>
        cases y with
        | inl by_ =>
          cases by_ <;> simpa [f, adjoinEdgeGraph_adj_inr_inl_false,
            adjoinEdgeGraph_adj_inr_inl_true, hcol_eq] using hadj
        | inr ny =>
          have h1 : e.symm ∘ ![nx, ny] = ![e.symm nx, e.symm ny] := by
            funext i; fin_cases i <;> rfl
          have hadj' : hB'.toSimpleGraph.Adj nx ny :=
            (adjoinEdgeGraph_adj_inr_inr _ _ nx ny).mp hadj
          rw [IsColoredOrderedGraph.toSimpleGraph_adj] at hadj'
          change RelMap adj₄ (e.symm ∘ ![nx, ny]) at hadj'; rw [h1] at hadj'
          simpa [f, adjoinEdgeGraph_adj_inr_inr,
            IsColoredOrderedGraph.toSimpleGraph_adj] using hadj'
    · rw [Finset.card_image_of_injective _ f.injective, hs.2]
  obtain ⟨eB', ga, gb, ge, hinj, ha, hb, hadj, hadja, hadjb, hga, hgb, hge⟩ :=
    @exists_canonical_adjoinEdge_embedding_zero n hn V G hUltra hUniv
      (Fin (Fintype.card B)) inferInstance instB' hB' hB'cf ⇑g₀ a b hab
  have hcol_e : ∀ x : B,
      @IsColoredOrderedGraph.vertexColor 4 _ instB' hB' (e x) = hB.vertexColor x := fun x ↦ by
    rw [hcol_eq (e x), e.symm_apply_apply]
  have hadj_e : ∀ x y : B,
      (@IsColoredOrderedGraph.toSimpleGraph 4 _ instB' hB').Adj (e x) (e y) ↔
        hB.toSimpleGraph.Adj x y := by
    intro x y
    have h1 : e.symm ∘ ![e x, e y] = ![x, y] := by
      funext i; fin_cases i <;> simp
    rw [@IsColoredOrderedGraph.toSimpleGraph_adj 4 _ instB' hB', hB.toSimpleGraph_adj]
    change RelMap adj₄ (e.symm ∘ ![e x, e y]) ↔ RelMap adj₄ ![x, y]
    rw [h1]
  have hlt_e : ∀ x y : B, RelMap lt₄ ![x, y] → instB'.RelMap lt₄ ![e x, e y] := by
    intro x y hlt
    have h1 : e.symm ∘ ![e x, e y] = ![x, y] := by
      funext i; fin_cases i <;> simp
    change RelMap lt₄ (e.symm ∘ ![e x, e y])
    rwa [h1]
  refine ⟨fun x ↦ eB' (e x), ga, gb, ge, hinj.comp e.injective, fun x ↦ ha (e x),
    fun x ↦ hb (e x), fun x y ↦ (hadj (e x) (e y)).trans (hadj_e x y),
    fun x ↦ by simpa [hcol_e] using hadja (e x),
    fun x ↦ by simpa [hcol_e] using hadjb (e x),
    fun x ↦ by simpa [hcol_e] using hga (e x),
    fun x ↦ by simpa [hcol_e] using hgb (e x),
    fun x y hlt bAdj hbAdj ↦ ?_⟩
  simpa [hcol_e] using hge (e x) (e y) (hlt_e x y hlt) bAdj ((hadj_e x y).trans hbAdj)

end SimpleGraph
