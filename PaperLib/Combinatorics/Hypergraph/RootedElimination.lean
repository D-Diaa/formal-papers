module

public import PaperLib.Combinatorics.Hypergraph.HomClosureTuran

public import Mathlib.Data.Fintype.Perm

/-!
# Rooted Elimination and Bounded-Witness Finite-Basis Reduction

Reusable bounded-witness elimination theory for rooted `r`-uniform hypergraphs over
`TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.HomClosureTuran`):

1. **Partial rootings and rooted isomorphisms**: `Hypergraph.PartialRooting` (injective partial
   maps `M ⇀ V` with `CoeFun`, `DecidableEq`, and `Fintype`), `Hypergraph.PartialRooting.empty`,
   `Hypergraph.PartialRooting.dom`, `Hypergraph.PartialRooting.im`, `Hypergraph.extendsRooting`,
   `Hypergraph.PartialRooting.insert`, `Hypergraph.PartialRooting.map`, and
   `Hypergraph.RootedIso`.
2. **Concrete subhypergraphs**: `Hypergraph.Subhypergraph` (vertex subset `verts` paired with a
   uniform hypergraph on `↥verts` whose edges push forward into the host),
   `Hypergraph.Subhypergraph.embeddedEdges`, inclusion order `Hypergraph.Subhypergraph.le`, and
   the full subhypergraph `Hypergraph.Subhypergraph.top` with canonical isomorphism
   `Hypergraph.Subhypergraph.topIso`.
3. **Bounded-witness finite-basis elimination**: `Hypergraph.boundedWitnessOrderBound`,
   `Hypergraph.IsRootedIsoInvariant`, `Hypergraph.admissibleClass`, `Hypergraph.HasBoundedWitness`,
   the existential finite-basis theorem `Hypergraph.boundedWitness_finite_basis`, and the
   computable canonical-representative basis `Hypergraph.boundedWitnessBasisFinset` with
   specification `Hypergraph.boundedWitnessBasisFinset_spec`.

## Main declarations

- `Hypergraph.PartialRooting`, `Hypergraph.PartialRooting.empty`, `Hypergraph.PartialRooting.dom`,
  `Hypergraph.PartialRooting.im`, `Hypergraph.extendsRooting`,
  `Hypergraph.PartialRooting.insert`, `Hypergraph.PartialRooting.map`, `Hypergraph.RootedIso`
- `Hypergraph.Subhypergraph`, `Hypergraph.Subhypergraph.embeddedEdges`,
  `Hypergraph.Subhypergraph.le`, `Hypergraph.Subhypergraph.top`, `Hypergraph.Subhypergraph.topIso`
- `Hypergraph.boundedWitnessOrderBound`, `Hypergraph.IsRootedIsoInvariant`,
  `Hypergraph.admissibleClass`, `Hypergraph.HasBoundedWitness`,
  `Hypergraph.boundedWitness_finite_basis`, `Hypergraph.boundedWitnessBasisFinset`,
  `Hypergraph.boundedWitnessBasisFinset_spec`
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Partial rootings and rooted isomorphisms -/

section PartialRootings

/-- A partial `M`-rooting of vertex set `V`: an injective partial map `M ⇀ V`. -/
@[ext]
structure PartialRooting (M V : Type*) where
  /-- Underlying partial map `M → Option V`. -/
  toFun : M → Option V
  /-- Injectivity on assigned labels. -/
  injOn : ∀ ⦃a b : M⦄ ⦃v : V⦄, toFun a = some v → toFun b = some v → a = b

/-- Function coercion for `PartialRooting M V`. -/
instance instCoeFunPartialRooting {M V : Type*} :
    CoeFun (PartialRooting M V) (fun _ ↦ M → Option V) :=
  ⟨PartialRooting.toFun⟩

/-- Evaluation of a constructed `PartialRooting` at an element `a : M`. -/
@[simp] lemma PartialRooting.coe_mk {M V : Type*} (f : M → Option V)
    (hf : ∀ ⦃a b : M⦄ ⦃v : V⦄, f a = some v → f b = some v → a = b) (a : M) :
    ({ toFun := f, injOn := hf } : PartialRooting M V) a = f a := by rfl

/-- Decidable equality on `PartialRooting M V` for finite `M` and decidable `V`. -/
instance instDecidableEqPartialRooting {M V : Type*} [Fintype M] [DecidableEq V] :
    DecidableEq (PartialRooting M V) :=
  fun μ ν ↦ decidable_of_iff (μ.toFun = ν.toFun) <| by
    constructor
    · intro h; exact PartialRooting.ext h
    · intro h; subst h; rfl

/-- Fintype instance on `PartialRooting M V` for finite decidable `M` and `V`. -/
instance instFintypePartialRooting {M V : Type*} [Fintype M] [DecidableEq M]
    [Fintype V] [DecidableEq V] :
    Fintype (PartialRooting M V) :=
  Fintype.ofEquiv
    {f : M → Option V // ∀ a b : M, ∀ v : V, f a = some v → f b = some v → a = b}
    { toFun := fun f ↦ ⟨f.1, fun _ _ _ ha hb ↦ f.2 _ _ _ ha hb⟩
      invFun := fun μ ↦ ⟨μ.toFun, fun _ _ _ ha hb ↦ μ.injOn ha hb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The empty partial rooting `M ⇀ V`. -/
def PartialRooting.empty (M V : Type*) : PartialRooting M V where
  toFun _ := none
  injOn _ _ _ h := by simp at h

/-- Every label is unassigned under `PartialRooting.empty M V`. -/
@[simp] lemma PartialRooting.empty_apply {M V : Type*} (a : M) :
    PartialRooting.empty M V a = none := by rfl

/-- Domain of a partial rooting `μ` as a `Finset M`. -/
def PartialRooting.dom {M V : Type*} [Fintype M] (μ : PartialRooting M V) : Finset M :=
  Finset.univ.filter fun a ↦ (μ a).isSome

/-- Membership characterization for `PartialRooting.dom`. -/
@[simp] lemma PartialRooting.mem_dom_iff {M V : Type*} [Fintype M]
    {μ : PartialRooting M V} {a : M} : a ∈ μ.dom ↔ (μ a).isSome := by
  simp [PartialRooting.dom]

/-- Image of a partial rooting `μ` as a `Finset V`. -/
def PartialRooting.im {M V : Type*} [Fintype M] (μ : PartialRooting M V) : Finset V :=
  Finset.univ.filterMap μ (fun _ _ _ h₁ h₂ ↦ μ.injOn h₁ h₂)

/-- Membership characterization for `PartialRooting.im`. -/
@[simp] lemma PartialRooting.mem_im_iff {M V : Type*} [Fintype M]
    {μ : PartialRooting M V} {v : V} : v ∈ μ.im ↔ ∃ a : M, μ a = some v := by
  simp [PartialRooting.im]

/-- Extension order on partial rootings: `ν` extends `μ` (`ν ⊇ μ`). -/
def extendsRooting {M V : Type*} (ν μ : PartialRooting M V) : Prop :=
  ∀ ⦃a : M⦄ ⦃v : V⦄, μ a = some v → ν a = some v

/-- Characterization of `extendsRooting`. -/
lemma extendsRooting_iff {M V : Type*} {ν μ : PartialRooting M V} :
    extendsRooting ν μ ↔ ∀ ⦃a : M⦄ ⦃v : V⦄, μ a = some v → ν a = some v := by rfl

/-- Reflexivity of `extendsRooting`. -/
theorem extendsRooting_refl {M V : Type*} (μ : PartialRooting M V) : extendsRooting μ μ :=
  fun _ _ h ↦ h

/-- Transitivity of `extendsRooting`. -/
theorem extendsRooting_trans {M V : Type*} {μ ν ρ : PartialRooting M V}
    (h₁ : extendsRooting ν μ) (h₂ : extendsRooting ρ ν) : extendsRooting ρ μ :=
  fun _ _ h ↦ h₂ (h₁ h)

/-- Inserting a fresh root assignment `(a ↦ v)` into `μ`. -/
def PartialRooting.insert {M V : Type*} [DecidableEq M]
    (μ : PartialRooting M V) (a : M) (v : V) (hv : ∀ b, μ b ≠ some v) :
    PartialRooting M V where
  toFun b := if b = a then some v else μ b
  injOn x y w hx hy := by
    by_cases hxa : x = a <;> by_cases hya : y = a <;> simp only [hxa, hya, ↓reduceIte] at hx hy
    · exact hxa.trans hya.symm
    · cases hx; exact absurd hy (hv y)
    · cases hy; exact absurd hx (hv x)
    · exact μ.injOn hx hy

/-- Self-evaluation of `PartialRooting.insert`. -/
@[simp] lemma PartialRooting.insert_apply_self {M V : Type*} [DecidableEq M]
    (μ : PartialRooting M V) (a : M) (v : V) (hv : ∀ b, μ b ≠ some v) :
    μ.insert a v hv a = some v := by
  simp [PartialRooting.insert]

/-- Off-target evaluation of `PartialRooting.insert`. -/
lemma PartialRooting.insert_apply_of_ne {M V : Type*} [DecidableEq M]
    (μ : PartialRooting M V) (a : M) (v : V) (hv : ∀ b, μ b ≠ some v) {b : M}
    (hb : b ≠ a) : μ.insert a v hv b = μ b := by
  simp [PartialRooting.insert, hb]

/-- General pointwise formula for `PartialRooting.insert`. -/
lemma PartialRooting.insert_apply {M V : Type*} [DecidableEq M]
    (μ : PartialRooting M V) (a : M) (v : V) (hv : ∀ b, μ b ≠ some v) (b : M) :
    μ.insert a v hv b = if b = a then some v else μ b := by rfl

/-- Post-composition of a partial rooting along an injection `f : V → W`. -/
def PartialRooting.map {M V W : Type*} (μ : PartialRooting M V) (f : V → W)
    (hf : Function.Injective f) : PartialRooting M W where
  toFun a := (μ a).map f
  injOn a b w ha hb := by
    rcases Option.map_eq_some_iff.mp ha with ⟨va, hva, rfl⟩
    rcases Option.map_eq_some_iff.mp hb with ⟨vb, hvb, hEq⟩
    exact μ.injOn hva (hf hEq ▸ hvb)

/-- Pointwise evaluation of `PartialRooting.map`. -/
@[simp] lemma PartialRooting.map_apply {M V W : Type*} (μ : PartialRooting M V)
    (f : V → W) (hf : Function.Injective f) (a : M) :
    μ.map f hf a = (μ a).map f := by rfl

/-- Isomorphism of partially `M`-rooted `r`-uniform hypergraphs preserving every root label. -/
def RootedIso {r : ℕ} {M V₁ V₂ : Type*} (G₁ : UniformHypergraph r V₁)
    (μ₁ : PartialRooting M V₁) (G₂ : UniformHypergraph r V₂)
    (μ₂ : PartialRooting M V₂) : Prop :=
  ∃ φ : G₁.Iso G₂, ∀ a : M, μ₂ a = (μ₁ a).map φ

/-- Characterization of `RootedIso`. -/
lemma rootedIso_iff {r : ℕ} {M V₁ V₂ : Type*} {G₁ : UniformHypergraph r V₁}
    {μ₁ : PartialRooting M V₁} {G₂ : UniformHypergraph r V₂}
    {μ₂ : PartialRooting M V₂} :
    RootedIso G₁ μ₁ G₂ μ₂ ↔ ∃ φ : G₁.Iso G₂, ∀ a : M, μ₂ a = (μ₁ a).map φ := by rfl

end PartialRootings

/-! ### 2. Concrete subhypergraphs and inclusion order -/

section Subhypergraphs

/-- Concrete subhypergraph `F ⊆ G` preserving a distinguished vertex finset `verts ⊆ V`. -/
structure Subhypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) where
  /-- Vertex subset of the subhypergraph. -/
  verts : Finset V
  /-- Hypergraph on `↥verts`. -/
  graph : UniformHypergraph r ↥verts
  /-- Every edge of `graph` maps into `G.edges`. -/
  edges_subset : ∀ e ∈ graph.edges,
    e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges

/-- Underlying edges of a `Subhypergraph` embedded inside `V`. -/
def Subhypergraph.embeddedEdges {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} (F : Subhypergraph G) : Finset (Finset V) :=
  F.graph.edges.map
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩

/-- Definitional unfolding of `Subhypergraph.embeddedEdges`. -/
lemma Subhypergraph.embeddedEdges_def {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} (F : Subhypergraph G) : F.embeddedEdges =
      F.graph.edges.map ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩ := by rfl

/-- Membership characterization for `Subhypergraph.embeddedEdges`. -/
@[simp] lemma Subhypergraph.mem_embeddedEdges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {F : Subhypergraph G} {e : Finset V} :
    e ∈ F.embeddedEdges ↔ ∃ e' ∈ F.graph.edges,
      e'.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  simp [Subhypergraph.embeddedEdges]

/-- Inclusion order `F ⊆ H` on concrete subhypergraphs of `G`. -/
def Subhypergraph.le {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} (F H : Subhypergraph G) : Prop :=
  F.verts ⊆ H.verts ∧ F.embeddedEdges ⊆ H.embeddedEdges

/-- `LE` instance for concrete subhypergraphs of `G`. -/
instance instLESubhypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) : LE (Subhypergraph G) :=
  ⟨Subhypergraph.le⟩

/-- Characterization of `F ≤ H` on `Subhypergraph G`. -/
lemma Subhypergraph.le_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {F H : Subhypergraph G} :
    F ≤ H ↔ F.verts ⊆ H.verts ∧ F.embeddedEdges ⊆ H.embeddedEdges := by rfl

/-- Reflexivity of inclusion on `Subhypergraph G`. -/
theorem Subhypergraph.le_refl {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} (F : Subhypergraph G) : F ≤ F :=
  Subhypergraph.le_iff.mpr ⟨Subset.rfl, Subset.rfl⟩

/-- Transitivity of inclusion on `Subhypergraph G`. -/
theorem Subhypergraph.le_trans {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {F₁ F₂ F₃ : Subhypergraph G}
    (h₁₂ : F₁ ≤ F₂) (h₂₃ : F₂ ≤ F₃) : F₁ ≤ F₃ :=
  Subhypergraph.le_iff.mpr
    ⟨(Subhypergraph.le_iff.mp h₁₂).1.trans (Subhypergraph.le_iff.mp h₂₃).1,
      (Subhypergraph.le_iff.mp h₁₂).2.trans (Subhypergraph.le_iff.mp h₂₃).2⟩

/-- Full subhypergraph `G` itself as a `Subhypergraph G`. -/
def Subhypergraph.top {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) : Subhypergraph G where
  verts := Finset.univ
  graph := ⟨G.edges.image (Finset.subtype (· ∈ (Finset.univ : Finset V))), fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    convert G.edge_card f hf using 2
    ext x
    simp⟩
  edges_subset e he := by
    rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
    convert hf
    ext x
    simp

/-- Vertex set of `Subhypergraph.top G`. -/
@[simp] lemma Subhypergraph.top_verts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) : (Subhypergraph.top G).verts = Finset.univ := by rfl

/-- Edge membership characterization for `(Subhypergraph.top G).graph`. -/
@[simp] lemma Subhypergraph.mem_top_graph_edges_iff {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : UniformHypergraph r V} {e : Finset ↥(Subhypergraph.top G).verts} :
    e ∈ (Subhypergraph.top G).graph.edges ↔
      e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges := by
  refine ⟨fun he ↦ (Subhypergraph.top G).edges_subset e he, fun he ↦ ?_⟩
  refine Finset.mem_image.mpr ⟨_, he, ?_⟩
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ (Subtype.ext hax : a = ⟨x, hx⟩) ▸ ha,
    fun ha ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩

/-- Every `Subhypergraph G` is `≤ Subhypergraph.top G`. -/
theorem Subhypergraph.le_top {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} (F : Subhypergraph G) : F ≤ Subhypergraph.top G := by
  refine ⟨Finset.subset_univ _, fun e he ↦ ?_⟩
  rcases Subhypergraph.mem_embeddedEdges_iff.mp he with ⟨e', he', rfl⟩
  have heG : e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges := F.edges_subset e' he'
  refine Subhypergraph.mem_embeddedEdges_iff.mpr
    ⟨_, Finset.mem_image.mpr ⟨_, heG, rfl⟩, ?_⟩
  ext x
  dsimp only [Subhypergraph.top]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype]
  constructor
  · rintro ⟨⟨a, _⟩, ha, rfl⟩
    exact ha
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b.1, Finset.mem_univ _⟩, ⟨b, hb, rfl⟩, rfl⟩

/-- Canonical isomorphism between `(Subhypergraph.top G).graph` and `G`. -/
def Subhypergraph.topIso {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) : (Subhypergraph.top G).graph.Iso G where
  toFun := Subtype.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv v := by cases v; rfl
  right_inv _ := rfl
  mem_edges_iff {e} _ := by
    constructor
    · intro he
      exact (Subhypergraph.top G).edges_subset e he
    · intro he
      refine Finset.mem_image.mpr ⟨e.map ⟨Subtype.val, Subtype.val_injective⟩, he, ?_⟩
      ext ⟨x, hx⟩
      simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ (Subtype.ext hax : a = ⟨x, hx⟩) ▸ ha,
        fun ha ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩

/-- Forward evaluation of `Subhypergraph.topIso`. -/
@[simp] lemma Subhypergraph.topIso_apply {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (v : ↥(Subhypergraph.top G).verts) :
    (Subhypergraph.topIso G) v = v.1 := by rfl

/-- Underlying vertex value of `(Subhypergraph.topIso G).symm v`. -/
@[simp] lemma Subhypergraph.topIso_symm_val {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (v : V) :
    ((Subhypergraph.topIso G).symm v).1 = v := by
  rw [← Iso.coe_toEquiv, Iso.symm_toEquiv]; rfl

end Subhypergraphs

/-! ### 3. Bounded-witness elimination and finite-basis reduction -/

section BoundedWitnessElimination

/-- Order bound `w * ∑_{j=0}^{|M|} (|M| * w)^j` for bounded-witness finite bases. -/
def boundedWitnessOrderBound (M : Type*) [Fintype M] (w : ℕ) : ℕ :=
  w * ∑ j ∈ Finset.range (Fintype.card M + 1), (Fintype.card M * w) ^ j

/-- Definitional unfolding of `boundedWitnessOrderBound`. -/
lemma boundedWitnessOrderBound_def (M : Type*) [Fintype M] (w : ℕ) :
    boundedWitnessOrderBound M w =
      w * ∑ j ∈ Finset.range (Fintype.card M + 1), (Fintype.card M * w) ^ j := by rfl

/-- Rooted-isomorphism invariance of an admissibility predicate `Adm`. -/
def IsRootedIsoInvariant {r : ℕ} {M : Type*}
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) : Prop :=
  ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : UniformHypergraph r V₁} {μ₁ : PartialRooting M V₁}
    {G₂ : UniformHypergraph r V₂} {μ₂ : PartialRooting M V₂},
    RootedIso G₁ μ₁ G₂ μ₂ → (Adm G₁ μ₁ ↔ Adm G₂ μ₂)

/-- Definitional unfolding of `IsRootedIsoInvariant`. -/
lemma isRootedIsoInvariant_def {r : ℕ} {M : Type*}
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) :
    IsRootedIsoInvariant Adm =
      ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
        {G₁ : UniformHypergraph r V₁} {μ₁ : PartialRooting M V₁}
        {G₂ : UniformHypergraph r V₂} {μ₂ : PartialRooting M V₂},
        RootedIso G₁ μ₁ G₂ μ₂ → (Adm G₁ μ₁ ↔ Adm G₂ μ₂) := by rfl

/-- Admissible class `𝒟 = {G : Adm G μ for some partial M-rooting μ}`. -/
def admissibleClass (r : ℕ) {M : Type*}
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | ∃ μ : PartialRooting M (Fin G.1), Adm G.2 μ}

/-- Membership characterization for `admissibleClass`. -/
@[simp] lemma mem_admissibleClass_iff {r : ℕ} {M : Type*}
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ admissibleClass r Adm ↔ ∃ μ : PartialRooting M (Fin G.1), Adm G.2 μ := by rfl

/-- The `w`-bounded-witness property for an admissibility predicate `Adm` on finite `r`-graphs
with partial `M`-rootings. -/
def HasBoundedWitness (r : ℕ) (M : Type*) [Fintype M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) (w : ℕ) : Prop :=
  1 ≤ w ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : UniformHypergraph r V) (μ : PartialRooting M V),
      ¬ Adm G μ →
      ∃ Fμ : Subhypergraph G, Fμ.verts.card ≤ w ∧
        ∀ (H : Subhypergraph G) (ν : PartialRooting M ↥H.verts),
          Fμ ≤ H →
          extendsRooting (ν.map Subtype.val Subtype.val_injective) μ →
          Adm H.graph ν →
          ∃ a : M, μ a = none ∧ ∃ v : ↥H.verts, ν a = some v ∧ v.1 ∈ Fμ.verts ∧
            v.1 ∉ μ.im

/-- Definitional unfolding of `HasBoundedWitness`. -/
lemma hasBoundedWitness_def (r : ℕ) (M : Type*) [Fintype M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) (w : ℕ) :
    HasBoundedWitness r M Adm w =
      (1 ≤ w ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (G : UniformHypergraph r V) (μ : PartialRooting M V),
          ¬ Adm G μ →
          ∃ Fμ : Subhypergraph G, Fμ.verts.card ≤ w ∧
            ∀ (H : Subhypergraph G) (ν : PartialRooting M ↥H.verts),
              Fμ ≤ H →
              extendsRooting (ν.map Subtype.val Subtype.val_injective) μ →
              Adm H.graph ν →
              ∃ a : M, μ a = none ∧ ∃ v : ↥H.verts, ν a = some v ∧ v.1 ∈ Fμ.verts ∧
                v.1 ∉ μ.im) := by rfl

private lemma mem_edges_embedded_subset {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {F : Subhypergraph G} {e : Finset V}
    (he : e ∈ F.embeddedEdges) : e ∈ G.edges ∧ e ⊆ F.verts := by
  rcases Subhypergraph.mem_embeddedEdges_iff.mp he with ⟨e', he', rfl⟩
  refine ⟨F.edges_subset e' he', fun v hv ↦ ?_⟩
  rcases mem_map.mp hv with ⟨w, -, rfl⟩; exact w.2

private lemma subtype_map_val_eq {V : Type*} [DecidableEq V] {S e : Finset V} (he : e ⊆ S) :
    (e.subtype (· ∈ S)).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  ext v
  simp only [mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨he hv, hv⟩⟩

private def subFromEdges {r : ℕ} {V : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    (S : Finset V) (E : Finset (Finset V)) (hE : ∀ e ∈ E, e ∈ G.edges ∧ e ⊆ S) :
    Subhypergraph G where
  verts := S
  graph := ⟨E.image (Finset.subtype (· ∈ S)), fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, subtype_map_val_eq (hE f hf).2]
    exact G.edge_card f (hE f hf).1⟩
  edges_subset _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rw [subtype_map_val_eq (hE f hf).2]; exact (hE f hf).1

private def subUnion {r : ℕ} {V : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    (F₁ F₂ : Subhypergraph G) : Subhypergraph G :=
  subFromEdges (F₁.verts ∪ F₂.verts) (F₁.embeddedEdges ∪ F₂.embeddedEdges) fun _ hf ↦ by
    rcases mem_union.mp hf with hf₁ | hf₂
    · exact ⟨(mem_edges_embedded_subset hf₁).1,
        (mem_edges_embedded_subset hf₁).2.trans subset_union_left⟩
    · exact ⟨(mem_edges_embedded_subset hf₂).1,
        (mem_edges_embedded_subset hf₂).2.trans subset_union_right⟩

private lemma le_subUnion_left {r : ℕ} {V : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    (F₁ F₂ : Subhypergraph G) : F₁ ≤ subUnion F₁ F₂ := by
  refine Subhypergraph.le_iff.mpr ⟨subset_union_left, fun f hf ↦ ?_⟩
  rw [Subhypergraph.mem_embeddedEdges_iff]
  exact ⟨f.subtype (· ∈ F₁.verts ∪ F₂.verts), mem_image_of_mem _ (mem_union_left _ hf),
    subtype_map_val_eq ((mem_edges_embedded_subset hf).2.trans subset_union_left)⟩

private lemma le_subUnion_right {r : ℕ} {V : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    (F₁ F₂ : Subhypergraph G) : F₂ ≤ subUnion F₁ F₂ := by
  refine Subhypergraph.le_iff.mpr ⟨subset_union_right, fun f hf ↦ ?_⟩
  rw [Subhypergraph.mem_embeddedEdges_iff]
  exact ⟨f.subtype (· ∈ F₁.verts ∪ F₂.verts), mem_image_of_mem _ (mem_union_right _ hf),
    subtype_map_val_eq ((mem_edges_embedded_subset hf).2.trans subset_union_right)⟩

private def subBiUnion {r : ℕ} {V ι : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    (s : Finset ι) (f : ι → Subhypergraph G) : Subhypergraph G :=
  subFromEdges (s.biUnion (fun i ↦ (f i).verts)) (s.biUnion (fun i ↦ (f i).embeddedEdges))
    fun _ he ↦ by
      rcases mem_biUnion.mp he with ⟨i, hi, hei⟩
      have heG := mem_edges_embedded_subset hei
      exact ⟨heG.1, heG.2.trans (subset_biUnion_of_mem (fun j ↦ (f j).verts) hi)⟩

private lemma le_subBiUnion {r : ℕ} {V ι : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    {s : Finset ι} {f : ι → Subhypergraph G} {i : ι} (hi : i ∈ s) :
    f i ≤ subBiUnion s f := by
  refine Subhypergraph.le_iff.mpr ⟨subset_biUnion_of_mem (fun j ↦ (f j).verts) hi, fun e he ↦ ?_⟩
  rw [Subhypergraph.mem_embeddedEdges_iff]
  have hesub : e ⊆ s.biUnion (fun j ↦ (f j).verts) :=
    (mem_edges_embedded_subset he).2.trans (subset_biUnion_of_mem (fun j ↦ (f j).verts) hi)
  exact ⟨e.subtype (· ∈ s.biUnion (fun j ↦ (f j).verts)),
    mem_image_of_mem _ (mem_biUnion.mpr ⟨i, hi, he⟩), subtype_map_val_eq hesub⟩

private abbrev WitnessOracle (r : ℕ) {M : Type*} [Fintype M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop) (w : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (μ : PartialRooting M V),
    ¬ Adm G μ →
    ∃ Fμ : Subhypergraph G, Fμ.verts.card ≤ w ∧
      ∀ (H : Subhypergraph G) (ν : PartialRooting M ↥H.verts),
        Fμ ≤ H → extendsRooting (ν.map Subtype.val Subtype.val_injective) μ → Adm H.graph ν →
        ∃ a : M, μ a = none ∧ ∃ v : ↥H.verts, ν a = some v ∧ v.1 ∈ Fμ.verts ∧ v.1 ∉ μ.im

private noncomputable def buildWitnessTree {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ) :
    ℕ → PartialRooting M (Fin n) → Subhypergraph G
  | 0, μ => (hw G μ (hG μ)).choose
  | d + 1, μ =>
      let Fμ := (hw G μ (hG μ)).choose
      subUnion Fμ (subBiUnion ((univ \ μ.dom) ×ˢ (Fμ.verts \ μ.im)) fun p ↦
        if hp : ∀ b, μ b ≠ some p.2 then buildWitnessTree hw G hG d (μ.insert p.1 p.2 hp)
        else Fμ)

private lemma buildWitnessTree_succ {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ)
    (d : ℕ) (μ : PartialRooting M (Fin n)) :
    buildWitnessTree hw G hG (d + 1) μ =
      let Fμ := (hw G μ (hG μ)).choose
      subUnion Fμ (subBiUnion ((univ \ μ.dom) ×ˢ (Fμ.verts \ μ.im)) fun p ↦
        if hp : ∀ b, μ b ≠ some p.2 then buildWitnessTree hw G hG d (μ.insert p.1 p.2 hp)
        else Fμ) := rfl

private lemma witness_le_buildWitnessTree {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ)
    (d : ℕ) (μ : PartialRooting M (Fin n)) :
    (hw G μ (hG μ)).choose ≤ buildWitnessTree hw G hG d μ := by
  cases d with
  | zero => exact Subhypergraph.le_refl _
  | succ d => rw [buildWitnessTree_succ]; exact le_subUnion_left _ _

private lemma child_le_buildWitnessTree {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ)
    (d : ℕ) (μ : PartialRooting M (Fin n)) {a : M} {v : Fin n}
    (ha : a ∉ μ.dom) (hvF : v ∈ (hw G μ (hG μ)).choose.verts) (hvim : v ∉ μ.im)
    (hv : ∀ b, μ b ≠ some v) :
    buildWitnessTree hw G hG d (μ.insert a v hv) ≤ buildWitnessTree hw G hG (d + 1) μ := by
  rw [buildWitnessTree_succ]
  set Fμ := (hw G μ (hG μ)).choose
  let child : M × Fin n → Subhypergraph G := fun p ↦
    if hp : ∀ b, μ b ≠ some p.2 then buildWitnessTree hw G hG d (μ.insert p.1 p.2 hp) else Fμ
  have hch : child (a, v) = buildWitnessTree hw G hG d (μ.insert a v hv) := dite_eq_left hv
  have hp : (a, v) ∈ (univ \ μ.dom) ×ˢ (Fμ.verts \ μ.im) :=
    mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ a, ha⟩, mem_sdiff.mpr ⟨hvF, hvim⟩⟩
  rw [← hch]
  exact Subhypergraph.le_trans (le_subBiUnion hp) (le_subUnion_right Fμ (subBiUnion _ child))

private lemma card_verts_buildWitnessTree_le {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ) :
    ∀ (d : ℕ) (μ : PartialRooting M (Fin n)),
      (buildWitnessTree hw G hG d μ).verts.card ≤
        w * ∑ j ∈ range (d + 1), (Fintype.card M * w) ^ j := by
  intro d; induction d with
  | zero => intro μ; simpa [buildWitnessTree] using (hw G μ (hG μ)).choose_spec.1
  | succ d ih =>
      intro μ; rw [buildWitnessTree_succ]
      set Fμ := (hw G μ (hG μ)).choose
      set pairs := (univ \ μ.dom) ×ˢ (Fμ.verts \ μ.im)
      have hFμ : Fμ.verts.card ≤ w := (hw G μ (hG μ)).choose_spec.1
      have hpairs : pairs.card ≤ Fintype.card M * w := by
        rw [card_product]
        exact Nat.mul_le_mul ((card_le_card sdiff_subset).trans_eq card_univ)
          ((card_le_card sdiff_subset).trans hFμ)
      have hchild : ∀ p : M × Fin n, (if hp : ∀ b, μ b ≠ some p.2 then
          buildWitnessTree hw G hG d (μ.insert p.1 p.2 hp) else Fμ).verts.card ≤
          w * ∑ j ∈ range (d + 1), (Fintype.card M * w) ^ j := fun p ↦ by
        split_ifs
        · exact ih _
        · exact (hFμ.trans_eq (by simp)).trans (Nat.mul_le_mul_left w
            (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.succ_pos d))))
      have hsum : (∑ p ∈ pairs, _) ≤
          pairs.card * (w * ∑ j ∈ range (d + 1), (Fintype.card M * w) ^ j) :=
        (sum_le_sum fun p _ ↦ hchild p).trans_eq (by rw [sum_const, smul_eq_mul])
      calc (subUnion Fμ (subBiUnion pairs _)).verts.card
          ≤ Fμ.verts.card + (subBiUnion pairs _).verts.card := card_union_le _ _
        _ ≤ Fμ.verts.card + ∑ p ∈ pairs, _ := Nat.add_le_add_left card_biUnion_le _
        _ ≤ w + (Fintype.card M * w) * (w * ∑ j ∈ range (d + 1), (Fintype.card M * w) ^ j) :=
            Nat.add_le_add hFμ (hsum.trans (Nat.mul_le_mul_right _ hpairs))
        _ = w * (1 + (Fintype.card M * w) * ∑ j ∈ range (d + 1), (Fintype.card M * w) ^ j) := by
            ring
        _ = w * ∑ j ∈ range (d + 2), (Fintype.card M * w) ^ j := by
            congr 1; rw [Finset.mul_sum]; simp only [← pow_succ']
            conv_rhs => rw [sum_range_succ', pow_zero, add_comm]

private lemma card_dom_insert_of_notMem {M V : Type*} [Fintype M] [DecidableEq M]
    {μ : PartialRooting M V} {a : M} {v : V} (ha : a ∉ μ.dom) (hv : ∀ b, μ b ≠ some v) :
    (μ.insert a v hv).dom.card = μ.dom.card + 1 := by
  have hdom : (μ.insert a v hv).dom = insert a μ.dom := by
    ext b; simp only [PartialRooting.mem_dom_iff, PartialRooting.insert_apply, mem_insert]
    by_cases hba : b = a <;> simp [hba]
  rw [hdom, card_insert_of_notMem ha]

private lemma not_adm_of_buildWitnessTree_le {r n : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    {Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop}
    {w : ℕ} (hw : WitnessOracle r Adm w) (G : UniformHypergraph r (Fin n))
    (hG : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ) :
    ∀ (d : ℕ) (μ : PartialRooting M (Fin n)) (H : Subhypergraph G)
      (ν : PartialRooting M ↥H.verts),
      Fintype.card M ≤ μ.dom.card + d → buildWitnessTree hw G hG d μ ≤ H →
      extendsRooting (ν.map Subtype.val Subtype.val_injective) μ → Adm H.graph ν → False := by
  intro d; induction d with
  | zero =>
      intro μ H ν hcard hle hext hadm
      have hdom : μ.dom = univ := eq_univ_of_card μ.dom (le_antisymm (card_le_univ _) (by omega))
      obtain ⟨a, ha, _⟩ := (hw G μ (hG μ)).choose_spec.2 H ν hle hext hadm
      have hadom : a ∈ μ.dom := hdom ▸ mem_univ a
      rw [PartialRooting.mem_dom_iff, ha] at hadom; simp at hadom
  | succ d ih =>
      intro μ H ν hcard hle hext hadm
      have hFμ_le : (hw G μ (hG μ)).choose ≤ H :=
        Subhypergraph.le_trans (witness_le_buildWitnessTree hw G hG (d + 1) μ) hle
      obtain ⟨a, ha, v, hva, hvF, hvim⟩ :=
        (hw G μ (hG μ)).choose_spec.2 H ν hFμ_le hext hadm
      have hadom : a ∉ μ.dom := by simp [PartialRooting.mem_dom_iff, ha]
      have hv : ∀ b, μ b ≠ some v.1 := fun b hb ↦ hvim (PartialRooting.mem_im_iff.mpr ⟨b, hb⟩)
      have hext' :
          extendsRooting (ν.map Subtype.val Subtype.val_injective) (μ.insert a v.1 hv) := by
        rw [extendsRooting_iff]; intro b u hbu; rw [PartialRooting.insert_apply] at hbu
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte, Option.some.injEq] at hbu; subst hbu
          simp [PartialRooting.map_apply, hva]
        · simp only [hba, ↓reduceIte] at hbu; exact (extendsRooting_iff.mp hext) hbu
      exact ih (μ.insert a v.1 hv) H ν
        (by rw [card_dom_insert_of_notMem hadom hv]; omega)
        (Subhypergraph.le_trans (child_le_buildWitnessTree hw G hG d μ hadom hvF hvim hv) hle)
        hext' hadm

private lemma exists_inadmissible_subhypergraph_of_not_mem {r n : ℕ} {M : Type*}
    [Fintype M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    (w : ℕ) (hiso : IsRootedIsoInvariant Adm)
    (hw : HasBoundedWitness r M Adm w) {G : UniformHypergraph r (Fin n)}
    (hG : ⟨n, G⟩ ∉ admissibleClass r Adm) :
    ∃ F : Σ m : ℕ, UniformHypergraph r (Fin m),
      F.1 ≤ boundedWitnessOrderBound M w ∧ F ∉ admissibleClass r Adm ∧
        IsCanonIsoRep F.2 ∧ F.2.Embeds G := by
  classical
  have hw' : WitnessOracle r Adm w := ((hasBoundedWitness_def r M Adm w).mp hw).2
  have hG' : ∀ μ : PartialRooting M (Fin n), ¬ Adm G μ := by
    simpa [mem_admissibleClass_iff] using hG
  let F : Subhypergraph G :=
    buildWitnessTree hw' G hG' (Fintype.card M) (PartialRooting.empty M (Fin n))
  let e : ↥F.verts ≃ Fin F.verts.card := (F.verts.orderIsoOfFin rfl).symm.toEquiv
  let F₁ : UniformHypergraph r (Fin F.verts.card) := F.graph.mapEquiv e
  obtain ⟨σ, hcanon⟩ := exists_canonIsoRep F₁
  let e' : ↥F.verts ≃ Fin F.verts.card := e.trans σ
  let F₂ : UniformHypergraph r (Fin F.verts.card) := F.graph.mapEquiv e'
  have hF₂_eq : F₂ = F₁.mapEquiv σ := by dsimp only [F₂, F₁, e']; rw [mapEquiv_trans]
  have hnot : ∀ ν : PartialRooting M ↥F.verts, ¬ Adm F.graph ν := fun ν hν ↦
    not_adm_of_buildWitnessTree_le hw' G hG' (Fintype.card M)
      (PartialRooting.empty M (Fin n)) F ν (by omega) (Subhypergraph.le_refl F)
      (extendsRooting_iff.mpr fun a v h ↦ by simp at h) hν
  have hF₂_not : ⟨F.verts.card, F₂⟩ ∉ admissibleClass r Adm := by
    rw [mem_admissibleClass_iff]; rintro ⟨μ, hμ⟩
    let ν : PartialRooting M ↥F.verts := μ.map e'.symm e'.symm.injective
    have hri : RootedIso F.graph ν F₂ μ := by
      refine rootedIso_iff.mpr ⟨F.graph.isoMapEquiv e', fun a ↦ ?_⟩
      simp only [ν, PartialRooting.map_apply]
      cases μ a with
      | none => rfl
      | some v => rw [Option.map_some, Option.map_some, isoMapEquiv_apply, e'.apply_symm_apply]
    exact hnot ν (((isRootedIsoInvariant_def Adm).mp hiso hri).mpr hμ)
  have hF₂_emb : F₂.Embeds G := by
    let f : Fin F.verts.card → Fin n := fun i ↦ (e'.symm i).1
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp e'.symm.injective, isHom_iff.mpr fun edge hedge ↦ ?_⟩⟩
    have hedge' : edge.map e'.symm.toEmbedding ∈ F.graph.edges := mem_mapEquiv_edges_iff.mp hedge
    have himg : edge.image f =
        (edge.map e'.symm.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext x; simp only [f, mem_image, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨(e'.symm a).1, (e'.symm a).2, ⟨a, ha, rfl⟩, hax⟩,
        fun ⟨_, _, ⟨a, ha, rfl⟩, hax⟩ ↦ ⟨a, ha, hax⟩⟩
    rw [himg]; exact F.edges_subset _ hedge'
  refine ⟨⟨F.verts.card, F₂⟩, ?_, hF₂_not, hF₂_eq ▸ hcanon, hF₂_emb⟩
  rw [boundedWitnessOrderBound_def]
  exact card_verts_buildWitnessTree_le hw' G hG' (Fintype.card M)
    (PartialRooting.empty M (Fin n))

/-- **Bounded-witness finite-basis elimination**: if an admissibility predicate `Adm` is
invariant under rooted isomorphisms, defines a monotone class `admissibleClass r Adm`, and
satisfies the `w`-bounded-witness property (`1 ≤ w`), then `admissibleClass r Adm = forbClass r 𝒜`
for a finite family `𝒜` of `r`-uniform hypergraphs of order at most
`boundedWitnessOrderBound M w`. -/
theorem boundedWitness_finite_basis (r : ℕ) (M : Type*) [Fintype M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    (w : ℕ) (hiso : IsRootedIsoInvariant Adm)
    (hmono : IsMonotoneClass r (admissibleClass r Adm))
    (hw : HasBoundedWitness r M Adm w) :
    ∃ 𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), 𝒜.Finite ∧
      (∀ F ∈ 𝒜, F.1 ≤ boundedWitnessOrderBound M w) ∧
      admissibleClass r Adm = forbClass r 𝒜 := by
  let B := boundedWitnessOrderBound M w
  let 𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
    {Q | Q.1 ≤ B ∧ Q ∉ admissibleClass r Adm ∧ IsCanonIsoRep Q.2}
  have h𝒜fin : 𝒜.Finite := (allHypergraphsUpTo r B).finite_toSet.subset fun _ hQ ↦
    mem_coe.mpr (mem_allHypergraphsUpTo_iff.mpr hQ.1)
  refine ⟨𝒜, h𝒜fin, fun _ hF ↦ hF.1, ?_⟩
  ext ⟨n, G⟩; rw [mem_forbClass_iff, isFree_iff]
  refine ⟨fun hG F hF hFG ↦ hF.2.1 ((isMonotoneClass_def r _).mp hmono hG hFG), fun hfree ↦ ?_⟩
  by_contra hG
  obtain ⟨F, hFB, hFnot, hFcan, hFG⟩ :=
    exists_inadmissible_subhypergraph_of_not_mem Adm w hiso hw hG
  exact hfree F ⟨hFB, hFnot, hFcan⟩ hFG

/-- Computable finite basis of canonical isomorphism representatives up to
`boundedWitnessOrderBound M w` when `Adm` is uniformly decidable on finite inputs. -/
def boundedWitnessBasisFinset (r : ℕ) (M : Type*) [Fintype M] [DecidableEq M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    [∀ (V : Type) [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
      (μ : PartialRooting M V), Decidable (Adm G μ)]
    (w : ℕ) : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  (allHypergraphsUpTo r (boundedWitnessOrderBound M w)).filter fun Q ↦
    (¬ ∃ μ : PartialRooting M (Fin Q.1), Adm Q.2 μ) ∧
      decide (∀ σ : Equiv.Perm (Fin Q.1),
        hypergraphBitCode Q.2 ≤ hypergraphBitCode (Q.2.mapEquiv σ)) = true

/-- Definitional unfolding of `boundedWitnessBasisFinset`. -/
lemma boundedWitnessBasisFinset_def (r : ℕ) (M : Type*) [Fintype M] [DecidableEq M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    [∀ (V : Type) [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
      (μ : PartialRooting M V), Decidable (Adm G μ)]
    (w : ℕ) :
    boundedWitnessBasisFinset r M Adm w =
      (allHypergraphsUpTo r (boundedWitnessOrderBound M w)).filter fun Q ↦
        (¬ ∃ μ : PartialRooting M (Fin Q.1), Adm Q.2 μ) ∧
          decide (∀ σ : Equiv.Perm (Fin Q.1),
            hypergraphBitCode Q.2 ≤ hypergraphBitCode (Q.2.mapEquiv σ)) = true := by rfl

/-- Membership characterization for `boundedWitnessBasisFinset`. -/
@[simp] theorem mem_boundedWitnessBasisFinset_iff (r : ℕ) (M : Type*) [Fintype M] [DecidableEq M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    [∀ (V : Type) [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
      (μ : PartialRooting M V), Decidable (Adm G μ)]
    (w : ℕ) (Q : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    Q ∈ boundedWitnessBasisFinset r M Adm w ↔
      Q.1 ≤ boundedWitnessOrderBound M w ∧
        (¬ ∃ μ : PartialRooting M (Fin Q.1), Adm Q.2 μ) ∧ IsCanonIsoRep Q.2 := by
  rw [boundedWitnessBasisFinset_def, mem_filter, mem_allHypergraphsUpTo_iff,
    decide_eq_true_eq, isCanonIsoRep_def]

/-- Specification of the computable basis `boundedWitnessBasisFinset`: every member satisfies the
bounded-witness order bound and is a canonical isomorphism representative, and its forbidden class
equals `admissibleClass r Adm`. -/
theorem boundedWitnessBasisFinset_spec (r : ℕ) (M : Type*) [Fintype M] [DecidableEq M]
    (Adm : ∀ {V : Type} [Fintype V] [DecidableEq V],
      UniformHypergraph r V → PartialRooting M V → Prop)
    [∀ (V : Type) [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
      (μ : PartialRooting M V), Decidable (Adm G μ)]
    (w : ℕ) (hiso : IsRootedIsoInvariant Adm)
    (hmono : IsMonotoneClass r (admissibleClass r Adm))
    (hw : HasBoundedWitness r M Adm w) :
    (∀ F ∈ boundedWitnessBasisFinset r M Adm w, F.1 ≤ boundedWitnessOrderBound M w) ∧
      (∀ F ∈ boundedWitnessBasisFinset r M Adm w, IsCanonIsoRep F.2) ∧
      admissibleClass r Adm =
        forbClass r
          (boundedWitnessBasisFinset r M Adm w :
            Set (Σ m : ℕ, UniformHypergraph r (Fin m))) := by
  refine ⟨fun F hF ↦ (mem_boundedWitnessBasisFinset_iff r M Adm w F).mp hF |>.1,
    fun F hF ↦ (mem_boundedWitnessBasisFinset_iff r M Adm w F).mp hF |>.2.2, ?_⟩
  ext ⟨n, G⟩; rw [mem_forbClass_iff, isFree_iff]; constructor
  · intro hG F hF hFG
    have hF' := (mem_boundedWitnessBasisFinset_iff r M Adm w F).mp (mem_coe.mp hF)
    exact hF'.2.1 (by simpa [mem_admissibleClass_iff] using
      (isMonotoneClass_def r _).mp hmono hG hFG)
  · intro hfree; by_contra hG
    obtain ⟨F, hFB, hFnot, hFcan, hFG⟩ :=
      exists_inadmissible_subhypergraph_of_not_mem Adm w hiso hw hG
    exact hfree F (mem_coe.mpr ((mem_boundedWitnessBasisFinset_iff r M Adm w F).mpr
      ⟨hFB, by simpa [mem_admissibleClass_iff] using hFnot, hFcan⟩)) hFG

end BoundedWitnessElimination

end Hypergraph
