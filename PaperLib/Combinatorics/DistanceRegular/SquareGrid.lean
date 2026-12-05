module

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

/-!
# Square Grid Graphs, Strong Regularity, and Regular Clique Spreads

Square grid graphs `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)`, their regularity, edge-regularity,
strong regularity (`IsSRGWith`), canonical row and column `(Fintype.card α, 1)`-regular cliques
and clique spreads, and concrete `[Nontrivial]` witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `SimpleGraph.squareGridGraph`, `SimpleGraph.instDecidableRelSquareGridGraphAdj`,
  `SimpleGraph.squareGridGraph_def`, `SimpleGraph.squareGridGraph_adj`: definition, canonical
  decidable adjacency, and adjacency characterization of the square grid graph on `α × α`.
- `SimpleGraph.isRegularOfDegree_squareGridGraph`, `SimpleGraph.isEdgeRegularWith_squareGridGraph`,
  `SimpleGraph.isSRGWith_squareGridGraph`, `SimpleGraph.isSRGWith_squareGridGraph_of_card_eq_one`,
  `SimpleGraph.isStronglyRegular_squareGridGraph`: regularity, edge-regularity, and strong
  regularity of `squareGridGraph α`.
- `SimpleGraph.squareGridRowClique`, `SimpleGraph.squareGridColClique`,
  `SimpleGraph.squareGridRowSpread`, `SimpleGraph.squareGridColSpread`: canonical row and column
  cliques and clique spreads on `α × α`.
- `SimpleGraph.isRegularCliqueWith_squareGridRowClique`,
  `SimpleGraph.isRegularCliqueWith_squareGridColClique`,
  `SimpleGraph.isRegularCliqueSpreadWith_squareGridRowSpread`,
  `SimpleGraph.isRegularCliqueSpreadWith_squareGridColSpread`: regularity and spread theorems for
  row and column cliques.
- Concrete `[Nontrivial]` witnesses on `Fin 2` and `Fin 3` (`isSRGWith_squareGridGraph_fin_two`,
  `isSRGWith_squareGridGraph_fin_three`, `isRegularCliqueSpreadWith_squareGridRowSpread_fin_three`,
  `squareGridGraph_ne_top`, `squareGridGraph_fin_two_ne_top`).
-/

@[expose] public section

namespace SimpleGraph

/- ### Square grid graph definition and adjacency -/

/-- The square grid graph on `α × α`, defined as the Cartesian box product
`(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)`. -/
def squareGridGraph (α : Type*) : SimpleGraph (α × α) :=
  (⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)

/-- Definitional unfolding of `SimpleGraph.squareGridGraph`. -/
theorem squareGridGraph_def (α : Type*) :
    squareGridGraph α = (⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α) := rfl

-- Safe: `squareGridGraph α` is definitionally `(⊤ : SimpleGraph α) □ (⊤ : SimpleGraph α)`
-- under `@[expose]`, so this exposes `SimpleGraph.instDecidableRelBoxProdAdj` directly on
-- `squareGridGraph` without duplicating box-product decidability.
/-- Canonical box-product decidable adjacency on `squareGridGraph α`. -/
@[instance_reducible]
instance instDecidableRelSquareGridGraphAdj {α : Type*} [DecidableEq α] :
    DecidableRel (squareGridGraph α).Adj :=
  instDecidableRelBoxProdAdj (G := (⊤ : SimpleGraph α)) (H := (⊤ : SimpleGraph α))

/-- Adjacency in `squareGridGraph α` holds iff vertices agree on one coordinate and differ on the
other. -/
@[simp, grind =]
theorem squareGridGraph_adj {α : Type*} {p q : α × α} :
    (squareGridGraph α).Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) := by
  rw [squareGridGraph_def, boxProd_adj, top_adj, top_adj]; tauto

private def squareGridSwapIso (α : Type*) : squareGridGraph α ≃g squareGridGraph α where
  toEquiv := Equiv.prodComm α α
  map_rel_iff' := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, squareGridGraph_adj]
    tauto

/- ### Regularity, edge-regularity, and strong regularity -/

section Regularity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `squareGridGraph α` is regular of degree `2 * (Fintype.card α - 1)`. -/
theorem isRegularOfDegree_squareGridGraph :
    (squareGridGraph α).IsRegularOfDegree (2 * (Fintype.card α - 1)) := fun p ↦ by
  have hdeg : (squareGridGraph α).degree p =
      (⊤ : SimpleGraph α).degree p.1 + (⊤ : SimpleGraph α).degree p.2 := by
    convert degree_boxProd (G := (⊤ : SimpleGraph α)) (H := (⊤ : SimpleGraph α)) p
    exact squareGridGraph_def α
  rw [hdeg, IsRegularOfDegree.top.degree_eq, IsRegularOfDegree.top.degree_eq, two_mul]

private lemma card_commonNeighbors_squareGridGraph_of_fst_eq {p q : α × α}
    (h1 : p.1 = q.1) (h2 : p.2 ≠ q.2) :
    Fintype.card ((squareGridGraph α).commonNeighbors p q) = Fintype.card α - 2 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only at h1 h2; subst h1
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
  have heq : (squareGridGraph α).neighborFinset (p1, p2) ∩
      (squareGridGraph α).neighborFinset (p1, q2) =
      {p1} ×ˢ ((Finset.univ.erase p2).erase q2) := by
    ext ⟨r1, r2⟩
    simp only [Finset.mem_inter, mem_neighborFinset, squareGridGraph_adj, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    grind
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.sub_sub]

private lemma card_commonNeighbors_squareGridGraph_of_adj {p q : α × α}
    (hpq : (squareGridGraph α).Adj p q) :
    Fintype.card ((squareGridGraph α).commonNeighbors p q) = Fintype.card α - 2 := by
  rcases squareGridGraph_adj.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact card_commonNeighbors_squareGridGraph_of_fst_eq h1 h2
  · rw [← (squareGridSwapIso α).card_commonNeighbors_eq p q]
    exact card_commonNeighbors_squareGridGraph_of_fst_eq h2 h1

private lemma card_commonNeighbors_squareGridGraph_of_not_adj {p q : α × α}
    (hne : p ≠ q) (hna : ¬ (squareGridGraph α).Adj p q) :
    Fintype.card ((squareGridGraph α).commonNeighbors p q) = 2 := by
  have h1 : p.1 ≠ q.1 := fun h ↦ hna (squareGridGraph_adj.mpr (Or.inl ⟨h, fun h2 ↦
    hne (Prod.ext h h2)⟩))
  have h2 : p.2 ≠ q.2 := fun h ↦ hna (squareGridGraph_adj.mpr (Or.inr ⟨h1, h⟩))
  have heq : (squareGridGraph α).neighborFinset p ∩ (squareGridGraph α).neighborFinset q =
      {(p.1, q.2), (q.1, p.2)} := by
    ext ⟨r1, r2⟩
    simp only [Finset.mem_inter, mem_neighborFinset, squareGridGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    grind
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors, heq]
  exact Finset.card_pair fun h ↦ h1 (Prod.ext_iff.mp h).1

/-- When `2 ≤ Fintype.card α`, `squareGridGraph α` is edge-regular with parameters
`(Fintype.card α ^ 2, 2 * (Fintype.card α - 1), Fintype.card α - 2)`. -/
theorem isEdgeRegularWith_squareGridGraph (hα : 2 ≤ Fintype.card α) :
    (squareGridGraph α).IsEdgeRegularWith (Fintype.card α ^ 2)
      (2 * (Fintype.card α - 1)) (Fintype.card α - 2) :=
  ⟨by rw [Fintype.card_prod, sq], Nat.pow_pos (by omega), isRegularOfDegree_squareGridGraph,
    fun _ _ hpq ↦ card_commonNeighbors_squareGridGraph_of_adj hpq⟩

/-- When `2 ≤ Fintype.card α`, `squareGridGraph α` is strongly regular with parameters
`(Fintype.card α ^ 2, 2 * (Fintype.card α - 1), Fintype.card α - 2, 2)`. -/
theorem isSRGWith_squareGridGraph (hα : 2 ≤ Fintype.card α) :
    (squareGridGraph α).IsSRGWith (Fintype.card α ^ 2)
      (2 * (Fintype.card α - 1)) (Fintype.card α - 2) 2 :=
  (isEdgeRegularWith_squareGridGraph hα).isSRGWith_iff.mpr
    fun _ _ hne hna ↦ card_commonNeighbors_squareGridGraph_of_not_adj hne hna

/-- When `Fintype.card α = 1`, `squareGridGraph α` is strongly regular with parameters
`(1, 0, 0, μ)` for any `μ : ℕ`. -/
theorem isSRGWith_squareGridGraph_of_card_eq_one (hα : Fintype.card α = 1) (μ : ℕ) :
    (squareGridGraph α).IsSRGWith 1 0 0 μ where
  card := by rw [Fintype.card_prod, hα, mul_one]
  regular := by
    have hreg := isRegularOfDegree_squareGridGraph (α := α)
    rwa [hα, Nat.sub_self, mul_zero] at hreg
  of_adj p q hpq := by
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα.le
    exact (hpq.ne (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))).elim
  of_not_adj p q hne _ := by
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα.le
    exact (hne (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))).elim

/-- On any nonempty finite type `α`, `squareGridGraph α` is strongly regular. -/
theorem isStronglyRegular_squareGridGraph [Nonempty α] :
    (squareGridGraph α).IsStronglyRegular := by
  rcases lt_or_ge (Fintype.card α) 2 with hlt | hle
  · have hpos : 0 < Fintype.card α := Fintype.card_pos
    exact (isSRGWith_squareGridGraph_of_card_eq_one (by omega) 0).isStronglyRegular
  · exact (isSRGWith_squareGridGraph hle).isStronglyRegular

end Regularity

/- ### Row and column cliques and spreads -/

section Cliques

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The row clique `{a} × α` in `squareGridGraph α`. -/
def squareGridRowClique (a : α) : Finset (α × α) :=
  Finset.univ.image (Prod.mk a)

/-- Definitional unfolding of `SimpleGraph.squareGridRowClique`. -/
theorem squareGridRowClique_def (a : α) :
    squareGridRowClique a = Finset.univ.image (Prod.mk a) := rfl

/-- Membership in `SimpleGraph.squareGridRowClique a`. -/
@[simp, grind =]
theorem mem_squareGridRowClique_iff {a : α} {p : α × α} :
    p ∈ squareGridRowClique a ↔ p.1 = a := by
  rw [squareGridRowClique_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, hb⟩ ↦ by rw [← hb], fun h ↦ ⟨p.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩⟩

/-- Cardinality of `SimpleGraph.squareGridRowClique a`. -/
@[simp, grind =]
theorem card_squareGridRowClique (a : α) :
    (squareGridRowClique a).card = Fintype.card α := by
  rw [squareGridRowClique_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_univ]

/-- The column clique `α × {b}` in `squareGridGraph α`. -/
def squareGridColClique (b : α) : Finset (α × α) :=
  Finset.univ.image (fun a ↦ (a, b))

/-- Definitional unfolding of `SimpleGraph.squareGridColClique`. -/
theorem squareGridColClique_def (b : α) :
    squareGridColClique b = Finset.univ.image (fun a ↦ (a, b)) := rfl

/-- Membership in `SimpleGraph.squareGridColClique b`. -/
@[simp, grind =]
theorem mem_squareGridColClique_iff {b : α} {p : α × α} :
    p ∈ squareGridColClique b ↔ p.2 = b := by
  rw [squareGridColClique_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, ha⟩ ↦ by rw [← ha], fun h ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩⟩

/-- Cardinality of `SimpleGraph.squareGridColClique b`. -/
@[simp, grind =]
theorem card_squareGridColClique (b : α) :
    (squareGridColClique b).card = Fintype.card α := by
  rw [squareGridColClique_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), Finset.card_univ]

end Cliques

section Spreads

/-- The canonical row clique spread of `squareGridGraph α`. -/
def squareGridRowSpread (α : Type*) [Fintype α] [DecidableEq α] : Finset (Finset (α × α)) :=
  Finset.univ.image squareGridRowClique

/-- Definitional unfolding of `SimpleGraph.squareGridRowSpread`. -/
theorem squareGridRowSpread_def (α : Type*) [Fintype α] [DecidableEq α] :
    squareGridRowSpread α = Finset.univ.image squareGridRowClique := rfl

/-- Membership in `SimpleGraph.squareGridRowSpread α`. -/
@[simp, grind =]
theorem mem_squareGridRowSpread_iff {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (α × α)} : C ∈ squareGridRowSpread α ↔ ∃ a : α, squareGridRowClique a = C := by
  rw [squareGridRowSpread_def, Finset.mem_image]; simp

/-- Cardinality of `SimpleGraph.squareGridRowSpread α`. -/
@[simp, grind =]
theorem card_squareGridRowSpread (α : Type*) [Fintype α] [DecidableEq α] :
    (squareGridRowSpread α).card = Fintype.card α := by
  rw [squareGridRowSpread_def, Finset.card_image_of_injective _ fun a₁ a₂ h ↦ by
    have hmem : (a₁, a₁) ∈ squareGridRowClique a₂ := h ▸ mem_squareGridRowClique_iff.mpr rfl
    exact mem_squareGridRowClique_iff.mp hmem, Finset.card_univ]

/-- The canonical column clique spread of `squareGridGraph α`. -/
def squareGridColSpread (α : Type*) [Fintype α] [DecidableEq α] : Finset (Finset (α × α)) :=
  Finset.univ.image squareGridColClique

/-- Definitional unfolding of `SimpleGraph.squareGridColSpread`. -/
theorem squareGridColSpread_def (α : Type*) [Fintype α] [DecidableEq α] :
    squareGridColSpread α = Finset.univ.image squareGridColClique := rfl

/-- Membership in `SimpleGraph.squareGridColSpread α`. -/
@[simp, grind =]
theorem mem_squareGridColSpread_iff {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (α × α)} : C ∈ squareGridColSpread α ↔ ∃ b : α, squareGridColClique b = C := by
  rw [squareGridColSpread_def, Finset.mem_image]; simp

/-- Cardinality of `SimpleGraph.squareGridColSpread α`. -/
@[simp, grind =]
theorem card_squareGridColSpread (α : Type*) [Fintype α] [DecidableEq α] :
    (squareGridColSpread α).card = Fintype.card α := by
  rw [squareGridColSpread_def, Finset.card_image_of_injective _ fun b₁ b₂ h ↦ by
    have hmem : (b₁, b₁) ∈ squareGridColClique b₂ := h ▸ mem_squareGridColClique_iff.mpr rfl
    exact mem_squareGridColClique_iff.mp hmem, Finset.card_univ]

end Spreads

section CliqueSpreadTheorems

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma rowClique_map_swap (a : α) :
    (squareGridRowClique a).map (squareGridSwapIso α).toEquiv.toEmbedding =
      squareGridColClique a := by
  ext ⟨x, y⟩
  simp [squareGridSwapIso]

/-- Every row clique `squareGridRowClique a` is a `(Fintype.card α, 1)`-regular clique in
`squareGridGraph α`. -/
theorem isRegularCliqueWith_squareGridRowClique [Nonempty α] (a : α) :
    (squareGridGraph α).IsRegularCliqueWith (squareGridRowClique a) (Fintype.card α) 1 := by
  rw [isRegularCliqueWith_iff, isERegularClique_iff]
  refine ⟨⟨?_, ?_, Nat.one_pos, ?_⟩, card_squareGridRowClique a⟩
  · intro p hp q hq hpq
    rw [Finset.mem_coe, mem_squareGridRowClique_iff] at hp hq
    exact squareGridGraph_adj.mpr (Or.inl ⟨hp.trans hq.symm, fun h2 ↦
      hpq (Prod.ext (hp.trans hq.symm) h2)⟩)
  · exact Finset.card_pos.mp (by rw [card_squareGridRowClique]; exact Fintype.card_pos)
  · intro x hx
    rw [mem_squareGridRowClique_iff] at hx
    have heq : (squareGridGraph α).neighborFinset x ∩ squareGridRowClique a = {(a, x.2)} := by
      ext ⟨y1, y2⟩
      simp only [Finset.mem_inter, mem_neighborFinset, squareGridGraph_adj,
        mem_squareGridRowClique_iff, Finset.mem_singleton, Prod.mk.injEq]
      grind
    rw [heq, Finset.card_singleton]

/-- Every column clique `squareGridColClique b` is a `(Fintype.card α, 1)`-regular clique in
`squareGridGraph α`. -/
theorem isRegularCliqueWith_squareGridColClique [Nonempty α] (b : α) :
    (squareGridGraph α).IsRegularCliqueWith (squareGridColClique b) (Fintype.card α) 1 := by
  rw [← rowClique_map_swap b, (squareGridSwapIso α).isRegularCliqueWith_map_iff]
  exact isRegularCliqueWith_squareGridRowClique b

/-- `squareGridRowSpread α` is a `(Fintype.card α, 1)`-regular clique spread in
`squareGridGraph α`. -/
theorem isRegularCliqueSpreadWith_squareGridRowSpread [Nonempty α] :
    (squareGridGraph α).IsRegularCliqueSpreadWith (squareGridRowSpread α) (Fintype.card α) 1 := by
  rw [isRegularCliqueSpreadWith_iff, isCliqueSpread_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨a, rfl⟩ := mem_squareGridRowSpread_iff.mp hC
    have hreg := isRegularCliqueWith_squareGridRowClique a
    exact ⟨hreg.isClique, hreg.nonempty⟩
  · intro C₁ h₁ C₂ h₂ hne
    obtain ⟨a₁, rfl⟩ := mem_squareGridRowSpread_iff.mp (Finset.mem_coe.mp h₁)
    obtain ⟨a₂, rfl⟩ := mem_squareGridRowSpread_iff.mp (Finset.mem_coe.mp h₂)
    have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg squareGridRowClique h)
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      ha ((mem_squareGridRowClique_iff.mp hp₁).symm.trans (mem_squareGridRowClique_iff.mp hp₂))
  · intro x
    exact ⟨squareGridRowClique x.1, mem_squareGridRowSpread_iff.mpr ⟨x.1, rfl⟩,
      mem_squareGridRowClique_iff.mpr rfl⟩
  · intro C hC
    obtain ⟨a, rfl⟩ := mem_squareGridRowSpread_iff.mp hC
    exact isRegularCliqueWith_squareGridRowClique a

/-- `squareGridColSpread α` is a `(Fintype.card α, 1)`-regular clique spread in
`squareGridGraph α`. -/
theorem isRegularCliqueSpreadWith_squareGridColSpread [Nonempty α] :
    (squareGridGraph α).IsRegularCliqueSpreadWith (squareGridColSpread α) (Fintype.card α) 1 := by
  have hmap : (squareGridRowSpread α).map
      ⟨Finset.map (squareGridSwapIso α).toEquiv.toEmbedding, Finset.map_injective _⟩ =
      squareGridColSpread α := by
    ext C
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_squareGridRowSpread_iff,
      mem_squareGridColSpread_iff]
    exact ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨b, h ▸ (rowClique_map_swap b).symm⟩,
      fun ⟨b, h⟩ ↦ ⟨squareGridRowClique b, ⟨b, rfl⟩, h ▸ rowClique_map_swap b⟩⟩
  rw [← hmap, (squareGridSwapIso α).isRegularCliqueSpreadWith_map_iff]
  exact isRegularCliqueSpreadWith_squareGridRowSpread

end CliqueSpreadTheorems

/- ### Concrete nontrivial witnesses -/

section Witnesses

/-- On any `[Nontrivial α]`, `squareGridGraph α` is not the complete graph. -/
theorem squareGridGraph_ne_top {α : Type*} [Nontrivial α] : squareGridGraph α ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  intro htop
  have hadj : (squareGridGraph α).Adj (a, a) (b, b) :=
    htop ▸ (top_adj (a, a) (b, b)).mpr (fun h ↦ hab (congrArg Prod.fst h))
  rcases squareGridGraph_adj.mp hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> exact hab h

/-- Concrete `[Nontrivial]` witness: `squareGridGraph (Fin 2)` is strongly regular with
parameters `(4, 2, 0, 2)`. -/
theorem isSRGWith_squareGridGraph_fin_two :
    (squareGridGraph (Fin 2)).IsSRGWith 4 2 0 2 := by
  simpa using isSRGWith_squareGridGraph (α := Fin 2) (by decide)

/-- Concrete `[Nontrivial]` witness: `squareGridGraph (Fin 3)` is strongly regular with
parameters `(9, 4, 1, 2)`. -/
theorem isSRGWith_squareGridGraph_fin_three :
    (squareGridGraph (Fin 3)).IsSRGWith 9 4 1 2 := by
  simpa using isSRGWith_squareGridGraph (α := Fin 3) (by decide)

/-- Concrete `[Nontrivial]` witness: `squareGridRowSpread (Fin 3)` is a `(3, 1)`-regular
clique spread in `squareGridGraph (Fin 3)`. -/
theorem isRegularCliqueSpreadWith_squareGridRowSpread_fin_three :
    (squareGridGraph (Fin 3)).IsRegularCliqueSpreadWith (squareGridRowSpread (Fin 3)) 3 1 := by
  simpa using isRegularCliqueSpreadWith_squareGridRowSpread (α := Fin 3)

/-- Concrete negative witness: `squareGridGraph (Fin 2)` is not the complete graph `⊤`. -/
theorem squareGridGraph_fin_two_ne_top : squareGridGraph (Fin 2) ≠ ⊤ :=
  squareGridGraph_ne_top

end Witnesses

end SimpleGraph
