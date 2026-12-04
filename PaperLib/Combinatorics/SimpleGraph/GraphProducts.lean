module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.XorProduct

/-!
# XOR-Product Degrees, Disjunction Product, and Sierpiński Graph Products

This module formalizes neighborhood decompositions and exact vertex-degree formulas for the
binary XOR (symmetric-difference) product `SimpleGraph.xorProd` (imported from
`PaperLib.Combinatorics.SimpleGraph.XorProduct`), together with the disjunction (OR / co-normal)
product `SimpleGraph.disjProd` and the Sierpiński product `SimpleGraph.sierpinskiProd` on
Mathlib's `SimpleGraph` carrier.

## Main declarations

- **Binary XOR product vertex degrees**: `SimpleGraph.neighborFinset_xorProd`,
  `SimpleGraph.degree_xorProd_factored`, `SimpleGraph.degree_xorProd_add_two_mul`,
  `SimpleGraph.degree_xorProd`.
- **Disjunction (OR / co-normal) product**: `SimpleGraph.disjProd`,
  `SimpleGraph.disjProd_def`, `SimpleGraph.disjProd_adj`,
  `SimpleGraph.instDecidableRelDisjProdAdj`, `SimpleGraph.Iso.disjProdComm`,
  `SimpleGraph.Iso.disjProdCongr`, `SimpleGraph.compl_disjProd`,
  `SimpleGraph.compl_strongProd`, `SimpleGraph.neighborFinset_disjProd`,
  `SimpleGraph.degree_disjProd_add_mul`, `SimpleGraph.degree_disjProd`.
- **Sierpiński product**: `SimpleGraph.sierpinskiProd`, `SimpleGraph.sierpinskiProd_def`,
  `SimpleGraph.sierpinskiProd_adj`, `SimpleGraph.instDecidableRelSierpinskiProdAdj`,
  `SimpleGraph.Iso.sierpinskiProdCongr`, `SimpleGraph.sierpinskiConnectingDegree`,
  `SimpleGraph.sierpinskiConnectingDegree_def`, `SimpleGraph.sum_sierpinskiConnectingDegree`,
  `SimpleGraph.neighborFinset_sierpinskiProd`, `SimpleGraph.degree_sierpinskiProd`.
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex Degrees of the Binary XOR Product -/

section XorProdDegrees

variable {V W : Type*}

/-- Neighbor finset decomposition for `G.xorProd H`: neighbors of `(u, w)` partition into
`N_G(u) × (W \ N_H(w))` and `(V \ N_G(u)) × N_H(w)`. -/
theorem neighborFinset_xorProd [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.xorProd H).neighborSet p)] :
    (G.xorProd H).neighborFinset p =
      (G.neighborFinset p.1 ×ˢ (H.neighborFinset p.2)ᶜ) ∪
        ((G.neighborFinset p.1)ᶜ ×ˢ H.neighborFinset p.2) := by
  ext ⟨u, w⟩
  simp only [mem_neighborFinset, xorProd_adj, Finset.mem_union, Finset.mem_product,
    Finset.mem_compl]
  exact or_congr_right and_comm

/-- Factored vertex-degree formula for the binary XOR product:
`deg_{G ⊕ H}(u, w) = deg_G(u) * (|W| - deg_H(w)) + deg_H(w) * (|V| - deg_G(u))`. -/
theorem degree_xorProd_factored [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.xorProd H).neighborSet p)] :
    (G.xorProd H).degree p =
      G.degree p.1 * (Fintype.card W - H.degree p.2) +
        H.degree p.2 * (Fintype.card V - G.degree p.1) := by
  classical
  have hdisj : Disjoint (G.neighborFinset p.1 ×ˢ (H.neighborFinset p.2)ᶜ)
      ((G.neighborFinset p.1)ᶜ ×ˢ H.neighborFinset p.2) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_product, Finset.mem_compl] at hq₁ hq₂
    exact hq₂.1 hq₁.1
  rw [← card_neighborFinset_eq_degree, neighborFinset_xorProd,
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_compl, Finset.card_compl, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, mul_comm (Fintype.card V - G.degree p.1)]

/-- Subtraction-free vertex-degree identity for the binary XOR product:
`deg_{G ⊕ H}(u, w) + 2 * (deg_G(u) * deg_H(w)) = |W| * deg_G(u) + |V| * deg_H(w)`. -/
theorem degree_xorProd_add_two_mul [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.xorProd H).neighborSet p)] :
    (G.xorProd H).degree p + 2 * (G.degree p.1 * H.degree p.2) =
      Fintype.card W * G.degree p.1 + Fintype.card V * H.degree p.2 := by
  have hG : G.degree p.1 ≤ Fintype.card V :=
    card_neighborFinset_eq_degree (G := G) (v := p.1) ▸ Finset.card_le_univ _
  have hH : H.degree p.2 ≤ Fintype.card W :=
    card_neighborFinset_eq_degree (G := H) (v := p.2) ▸ Finset.card_le_univ _
  rw [degree_xorProd_factored]
  zify [hG, hH]
  ring

/-- Vertex-degree formula for the binary XOR product:
`deg_{G ⊕ H}(u, w) = |W| * deg_G(u) + |V| * deg_H(w) - 2 * (deg_G(u) * deg_H(w))`. -/
theorem degree_xorProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.xorProd H).neighborSet p)] :
    (G.xorProd H).degree p =
      Fintype.card W * G.degree p.1 + Fintype.card V * H.degree p.2 -
        2 * (G.degree p.1 * H.degree p.2) := by
  have h := degree_xorProd_add_two_mul G H p
  omega

end XorProdDegrees

/-! ### 2. Disjunction (OR / Co-Normal) Product -/

section DisjProd

variable {V W V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- The **disjunction (OR / co-normal) product** of simple graphs `G` and `H`: two vertex pairs
`(u₁, w₁)` and `(u₂, w₂)` are adjacent if and only if `G.Adj u₁ u₂` or `H.Adj w₁ w₂`. -/
def disjProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ h.imp G.adj_symm H.adj_symm⟩
  loopless := ⟨fun p h ↦ h.elim (G.loopless.irrefl p.1) (H.loopless.irrefl p.2)⟩

/-- Definitional unfolding of the adjacency relation of `SimpleGraph.disjProd`. -/
theorem disjProd_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.disjProd H).Adj = fun p q ↦ G.Adj p.1 q.1 ∨ H.Adj p.2 q.2 := by
  rfl

/-- Adjacency characterization for `SimpleGraph.disjProd`. -/
@[simp, grind =]
theorem disjProd_adj {p q : V × W} :
    (G.disjProd H).Adj p q ↔ G.Adj p.1 q.1 ∨ H.Adj p.2 q.2 := by
  rfl

/-- Adjacency in `G.disjProd H` is decidable when adjacency in both factors is decidable. -/
instance instDecidableRelDisjProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.disjProd H).Adj := fun p q ↦
  decidable_of_iff (G.Adj p.1 q.1 ∨ H.Adj p.2 q.2) disjProd_adj.symm

/-- Commutativity isomorphism `G.disjProd H ≃g H.disjProd G`. -/
def Iso.disjProdComm : G.disjProd H ≃g H.disjProd G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    simp only [disjProd_adj, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact or_comm

@[simp, grind =]
theorem Iso.disjProdComm_apply (p : V × W) :
    (Iso.disjProdComm (G := G) (H := H)) p = p.swap := by
  rfl

@[simp, grind =]
theorem Iso.disjProdComm_symm_apply (p : W × V) :
    (Iso.disjProdComm (G := G) (H := H)).symm p = p.swap := by
  rfl

/-- Congruence isomorphism `G.disjProd H ≃g G'.disjProd H'` induced by factor isomorphisms. -/
def Iso.disjProdCongr (e₁ : G ≃g G') (e₂ : H ≃g H') :
    G.disjProd H ≃g G'.disjProd H' where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨u₁, w₁⟩; rcases q with ⟨u₂, w₂⟩
    simp [disjProd_adj, e₁.map_adj_iff, e₂.map_adj_iff]

@[simp, grind =]
theorem Iso.disjProdCongr_apply (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V × W) :
    Iso.disjProdCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := by
  rfl

@[simp, grind =]
theorem Iso.disjProdCongr_symm_apply (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V' × W') :
    (Iso.disjProdCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := by
  rfl

/-- Complement duality between the disjunction product and the strong product:
`(G.disjProd H)ᶜ = Gᶜ ⊠ Hᶜ`. -/
theorem compl_disjProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.disjProd H)ᶜ = Gᶜ ⊠ Hᶜ := by
  ext p q
  simp only [compl_adj, disjProd_adj, strongProd_adj, not_or]
  constructor
  · rintro ⟨hne, hG, hH⟩
    refine ⟨hne, ?_, ?_⟩
    · by_cases h1 : p.1 = q.1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hG⟩
    · by_cases h2 : p.2 = q.2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, hH⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne, ?_, ?_⟩
    · rcases h1 with h1 | ⟨_, hG⟩
      · exact h1 ▸ G.loopless.irrefl p.1
      · exact hG
    · rcases h2 with h2 | ⟨_, hH⟩
      · exact h2 ▸ H.loopless.irrefl p.2
      · exact hH

/-- Dual complement identity expressing the complement of a strong product as the disjunction
product of the complements: `(G ⊠ H)ᶜ = Gᶜ.disjProd Hᶜ`. -/
theorem compl_strongProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H)ᶜ = Gᶜ.disjProd Hᶜ := by
  have h := congrArg Compl.compl (compl_disjProd Gᶜ Hᶜ)
  simpa using h.symm

/-- Neighbor finset decomposition for `G.disjProd H`: neighbors of `(u, w)` are the union of
`N_G(u) × W` and `V × N_H(w)`. -/
theorem neighborFinset_disjProd [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.disjProd H).neighborSet p)] :
    (G.disjProd H).neighborFinset p =
      (G.neighborFinset p.1 ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ H.neighborFinset p.2) := by
  ext ⟨u, w⟩
  simp only [mem_neighborFinset, disjProd_adj, Finset.mem_union, Finset.mem_product,
    Finset.mem_univ, and_true, true_and]

/-- Subtraction-free vertex-degree identity for the disjunction product:
`deg_{G ∨ H}(u, w) + deg_G(u) * deg_H(w) = |W| * deg_G(u) + |V| * deg_H(w)`. -/
theorem degree_disjProd_add_mul [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.disjProd H).neighborSet p)] :
    (G.disjProd H).degree p + G.degree p.1 * H.degree p.2 =
      Fintype.card W * G.degree p.1 + Fintype.card V * H.degree p.2 := by
  classical
  have hinter :
      (G.neighborFinset p.1 ×ˢ (Finset.univ : Finset W)) ∩
        ((Finset.univ : Finset V) ×ˢ H.neighborFinset p.2) =
      G.neighborFinset p.1 ×ˢ H.neighborFinset p.2 := by
    ext ⟨u, w⟩
    simp
  have hcard := Finset.card_union_add_card_inter
    (G.neighborFinset p.1 ×ˢ (Finset.univ : Finset W))
    ((Finset.univ : Finset V) ×ˢ H.neighborFinset p.2)
  rw [← neighborFinset_disjProd, hinter, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_univ, Finset.card_univ, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    mul_comm (G.degree p.1) (Fintype.card W)] at hcard
  exact hcard

/-- Vertex-degree formula for the disjunction product:
`deg_{G ∨ H}(u, w) = |W| * deg_G(u) + |V| * deg_H(w) - deg_G(u) * deg_H(w)`. -/
theorem degree_disjProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.disjProd H).neighborSet p)] :
    (G.disjProd H).degree p =
      Fintype.card W * G.degree p.1 + Fintype.card V * H.degree p.2 -
        G.degree p.1 * H.degree p.2 := by
  have h := degree_disjProd_add_mul G H p
  omega

end DisjProd

/-! ### 3. Sierpiński Product -/

section SierpinskiProd

variable {V W V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- The **Sierpiński product** `G ⊗_f H` of simple graphs `G` and `H` with respect to a function
`f : V → W`: each fiber `{u} × W` induces a copy of `H`, and for every edge `G.Adj u₁ u₂` there is
a single connecting edge between `(u₁, f u₂)` and `(u₂, f u₁)`. -/
def sierpinskiProd (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, hH⟩ ↦ ⟨h1.symm, H.adj_symm hH⟩)
    (fun ⟨hG, h2, h3⟩ ↦ ⟨G.adj_symm hG, h3, h2⟩)⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, hH⟩ ↦ H.loopless.irrefl p.2 hH)
    (fun ⟨hG, _⟩ ↦ G.loopless.irrefl p.1 hG)⟩

/-- Definitional unfolding of the adjacency relation of `SimpleGraph.sierpinskiProd`. -/
theorem sierpinskiProd_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (G.sierpinskiProd H f).Adj = fun p q ↦
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1) := by
  rfl

/-- Adjacency characterization for `SimpleGraph.sierpinskiProd`. -/
@[simp, grind =]
theorem sierpinskiProd_adj {f : V → W} {p q : V × W} :
    (G.sierpinskiProd H f).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1) := by
  rfl

/-- Adjacency in `G.sierpinskiProd H f` is decidable when equality and factor adjacencies are
decidable. -/
instance instDecidableRelSierpinskiProdAdj (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.sierpinskiProd H f).Adj := fun p q ↦
  decidable_of_iff
    ((p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1))
    sierpinskiProd_adj.symm

/-- Congruence isomorphism `G.sierpinskiProd H f ≃g G'.sierpinskiProd H' f'` induced by factor
isomorphisms intertwining `f` and `f'`. -/
def Iso.sierpinskiProdCongr {f : V → W} {f' : V' → W'} (e₁ : G ≃g G') (e₂ : H ≃g H')
    (hf : ∀ v, e₂ (f v) = f' (e₁ v)) :
    G.sierpinskiProd H f ≃g G'.sierpinskiProd H' f' where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨u₁, w₁⟩; rcases q with ⟨u₂, w₂⟩
    simp [sierpinskiProd_adj, e₁.map_adj_iff, e₂.map_adj_iff, ← hf]

@[simp, grind =]
theorem Iso.sierpinskiProdCongr_apply {f : V → W} {f' : V' → W'} (e₁ : G ≃g G') (e₂ : H ≃g H')
    (hf : ∀ v, e₂ (f v) = f' (e₁ v)) (p : V × W) :
    Iso.sierpinskiProdCongr e₁ e₂ hf p = (e₁ p.1, e₂ p.2) := by
  rfl

@[simp, grind =]
theorem Iso.sierpinskiProdCongr_symm_apply {f : V → W} {f' : V' → W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H')
    (hf : ∀ v, e₂ (f v) = f' (e₁ v)) (p : V' × W') :
    (Iso.sierpinskiProdCongr e₁ e₂ hf).symm p = (e₁.symm p.1, e₂.symm p.2) := by
  rfl

/-- The **Sierpiński connecting degree** of `(g, h)` with respect to `f : V → W`: the number of
`G`-neighbors `g'` of `g` satisfying `f g' = h`, which counts the inter-fiber edges incident to
`(g, h)` in `G.sierpinskiProd H f`. -/
def sierpinskiConnectingDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq W] (f : V → W) (g : V) (h : W) : ℕ :=
  ((G.neighborFinset g).filter fun g' ↦ f g' = h).card

/-- Definitional unfolding of `SimpleGraph.sierpinskiConnectingDegree`. -/
theorem sierpinskiConnectingDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq W] (f : V → W) (g : V) (h : W) :
    G.sierpinskiConnectingDegree f g h =
      ((G.neighborFinset g).filter fun g' ↦ f g' = h).card := by
  rfl

/-- Summing the Sierpiński connecting degrees over all `h : W` at a fixed base vertex `g : V`
recovers `G.degree g`. -/
theorem sum_sierpinskiConnectingDegree [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq W] (f : V → W) (g : V) :
    ∑ h : W, G.sierpinskiConnectingDegree f g h = G.degree g := by
  classical
  simp_rw [sierpinskiConnectingDegree_def]
  rw [← Finset.card_biUnion]
  · have hunion :
        (Finset.univ.biUnion fun h : W ↦ (G.neighborFinset g).filter fun g' ↦ f g' = h) =
          G.neighborFinset g := by
      ext g'
      simp
    rw [hunion, card_neighborFinset_eq_degree]
  · intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g' hg₁ hg₂
    simp only [Finset.mem_filter] at hg₁ hg₂
    exact hne (hg₁.2.symm.trans hg₂.2)

/-- Neighbor finset decomposition for `G.sierpinskiProd H f`: neighbors of `(g, h)` partition into
intra-fiber neighbors `{g} × N_H(h)` and inter-fiber neighbors `(g', f g)` with `g' ∈ N_G(g)` and
`f g' = h`. -/
theorem neighborFinset_sierpinskiProd [Fintype V] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] (f : V → W) (p : V × W)
    [Fintype (H.neighborSet p.2)] [Fintype ((G.sierpinskiProd H f).neighborSet p)] :
    (G.sierpinskiProd H f).neighborFinset p =
      ({p.1} ×ˢ H.neighborFinset p.2) ∪
        ((G.neighborFinset p.1).filter fun g' ↦ f g' = p.2).image (fun g' ↦ (g', f p.1)) := by
  ext ⟨u, w⟩
  simp only [mem_neighborFinset, sierpinskiProd_adj, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, hH⟩ | ⟨hG, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, hH⟩
    · exact Or.inr ⟨u, ⟨hG, h2.symm⟩, rfl, h3.symm⟩
  · rintro (⟨rfl, hH⟩ | ⟨g', ⟨hG, h2⟩, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hH⟩
    · exact Or.inr ⟨hG, h2.symm, rfl⟩

/-- Vertex-degree formula for the Sierpiński product:
`deg_{G ⊗_f H}(g, h) = deg_H(h) + |{g' ∈ N_G(g) : f(g') = h}|`. -/
theorem degree_sierpinskiProd [Fintype V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] (f : V → W) (p : V × W)
    [Fintype (H.neighborSet p.2)] [Fintype ((G.sierpinskiProd H f).neighborSet p)] :
    (G.sierpinskiProd H f).degree p =
      H.degree p.2 + G.sierpinskiConnectingDegree f p.1 p.2 := by
  classical
  have hdisj : Disjoint ({p.1} ×ˢ H.neighborFinset p.2)
      (((G.neighborFinset p.1).filter fun g' ↦ f g' = p.2).image (fun g' ↦ (g', f p.1))) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      mem_neighborFinset] at hq₁ hq₂
    rcases hq₂ with ⟨g', ⟨hG, _⟩, hq⟩
    have h1 : g' = p.1 := by
      have := congrArg Prod.fst hq
      simpa [hq₁.1] using this
    exact G.loopless.irrefl p.1 (h1 ▸ hG)
  have hinj : Function.Injective (fun g' : V ↦ (g', f p.1)) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← card_neighborFinset_eq_degree, neighborFinset_sierpinskiProd,
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_image_of_injective _ hinj, card_neighborFinset_eq_degree,
    sierpinskiConnectingDegree_def]

end SierpinskiProd

end SimpleGraph
