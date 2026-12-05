module

public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.BarrusWest

/-!
# Tyshkevich Decomposition and Barrus–West Component Characterization

Develops Tyshkevich split inversion (`SimpleGraph.splitInversion`), Tyshkevich join algebra,
bipartite split graphs (`SimpleGraph.BipartiteSplitGraph`), iterated Tyshkevich decompositions
(`SimpleGraph.TyshkevichDecomp`), Tyshkevich's canonical existence and uniqueness theorems
(`SimpleGraph.exists_tyshkevichDecomp`, `SimpleGraph.TyshkevichDecomp.equiv_of_iso`), and the
Barrus–West component characterization
(`SimpleGraph.TyshkevichDecomp.factorVertexSets_eq_alternatingFour_components`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### 1. Split inversion -/

section SplitInversion

variable {V : Type*} {G : SimpleGraph V}

/-- The *split inversion* of `G` with respect to `(K, I)`: makes `I` a clique, makes `K` an
independent set, and preserves all other edges. -/
def splitInversion (G : SimpleGraph V) (K I : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ I ∧ v ∈ I) ∨ (G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)
    (fun ⟨hadj, hn⟩ ↦ Or.inr ⟨hadj.symm, fun ⟨hv, hu⟩ ↦ hn ⟨hu, hv⟩⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.splitInversion`. -/
instance instDecidableRelSplitInversion (G : SimpleGraph V) (K I : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ K)] [DecidablePred (· ∈ I)] :
    DecidableRel (G.splitInversion K I).Adj := fun u v ↦ inferInstanceAs
  (Decidable (u ≠ v ∧ ((u ∈ I ∧ v ∈ I) ∨ (G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K)))))

lemma splitInversion_def (G : SimpleGraph V) (K I : Set V) : G.splitInversion K I =
    { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ I ∧ v ∈ I) ∨ (G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K)))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)
        (fun ⟨hadj, hn⟩ ↦ Or.inr ⟨hadj.symm, fun ⟨hv, hu⟩ ↦ hn ⟨hu, hv⟩⟩)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.splitInversion`. -/
@[simp, grind =] theorem splitInversion_adj {K I : Set V} {u v : V} :
    (G.splitInversion K I).Adj u v ↔
      u ≠ v ∧ ((u ∈ I ∧ v ∈ I) ∨ (G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K))) := Iff.rfl

/-- If `(K, I)` is a split partition of `G`, then `(I, K)` is one of `G.splitInversion K I`. -/
theorem IsSplitPartition.splitInversion {K I : Set V} (hKI : G.IsSplitPartition K I) :
    (G.splitInversion K I).IsSplitPartition I K := by
  refine isSplitPartition_iff.mpr ⟨hKI.disjoint.symm, Set.union_comm I K ▸ hKI.union_eq_univ,
    fun u hu v hv hne ↦ ⟨hne, Or.inl ⟨hu, hv⟩⟩, fun u hu v hv _ hadj ↦ ?_⟩
  exact hadj.2.elim (fun ⟨huI, _⟩ ↦ Set.disjoint_left.mp hKI.disjoint hu huI)
    fun ⟨_, hnK⟩ ↦ hnK ⟨hu, hv⟩

/-- Split inversion along a split partition `(K, I)` is involutive. -/
theorem IsSplitPartition.splitInversion_involutive {K I : Set V} (hKI : G.IsSplitPartition K I) :
    (G.splitInversion K I).splitInversion I K = G := by
  ext u v; simp only [splitInversion_adj]
  refine ⟨?_, fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
  · rintro ⟨hne, ⟨huK, hvK⟩ | ⟨⟨_, ⟨huI, hvI⟩ | ⟨hadj, _⟩⟩, hnI⟩⟩
    · exact hKI.isClique huK hvK hne
    · exact absurd ⟨huI, hvI⟩ hnI
    · exact hadj
  · rcases hKI.mem_or_mem u with huK | huI <;> rcases hKI.mem_or_mem v with hvK | hvI
    · exact Or.inl ⟨huK, hvK⟩
    · exact Or.inr ⟨⟨hadj.ne, Or.inr ⟨hadj, fun ⟨_, hvK⟩ ↦ Set.disjoint_left.mp
        hKI.disjoint hvK hvI⟩⟩, fun ⟨huI, _⟩ ↦ Set.disjoint_left.mp hKI.disjoint huK huI⟩
    · exact Or.inr ⟨⟨hadj.ne, Or.inr ⟨hadj, fun ⟨huK, _⟩ ↦ Set.disjoint_left.mp
        hKI.disjoint huK huI⟩⟩, fun ⟨_, hvI⟩ ↦ Set.disjoint_left.mp hKI.disjoint hvK hvI⟩
    · exact absurd hadj (hKI.isIndepSet huI hvI hadj.ne)

/-- Split inversion commutes with graph complementation along a split partition `(K, I)`. -/
theorem IsSplitPartition.splitInversion_compl_comm {K I : Set V} (hKI : G.IsSplitPartition K I) :
    (G.splitInversion K I)ᶜ = Gᶜ.splitInversion I K := by
  ext u v; simp only [compl_adj, splitInversion_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    rcases hKI.mem_or_mem u with huK | huI <;> rcases hKI.mem_or_mem v with hvK | hvI
    · simp [huK, hvK, Set.disjoint_left.mp hKI.disjoint huK, hKI.isClique huK hvK huv]
    · simp [Set.disjoint_left.mp hKI.disjoint huK, Set.disjoint_right.mp hKI.disjoint hvI]
    · simp [Set.disjoint_right.mp hKI.disjoint huI, Set.disjoint_left.mp hKI.disjoint hvK]
    · simp [huI, hvI, Set.disjoint_right.mp hKI.disjoint huI, hKI.isIndepSet huI hvI huv]

/-- For `v ∈ I`, `(G.splitInversion K I)ᶜ.neighborSet v = K \ G.neighborSet v`. -/
theorem IsSplitPartition.neighborSet_compl_splitInversion {K I : Set V}
    (hKI : G.IsSplitPartition K I) {v : V} (hv : v ∈ I) :
    (G.splitInversion K I)ᶜ.neighborSet v = K \ G.neighborSet v := by
  have hvK : v ∉ K := Set.disjoint_right.mp hKI.disjoint hv
  ext u; simp only [mem_neighborSet, compl_adj, splitInversion_adj, Set.mem_sdiff]
  by_cases huI : u ∈ I
  · have huK : u ∉ K := Set.disjoint_right.mp hKI.disjoint huI
    by_cases hvu : v = u
    · subst hvu; simp [huK]
    · simp [hvu, hv, huI, huK]
  · have huK : u ∈ K := (hKI.mem_or_mem u).resolve_right huI
    simp [show v ≠ u from fun h ↦ huI (h ▸ hv), hvK, huI, huK]

end SplitInversion

/-! ### 2. Tyshkevich join algebra -/

section JoinAlgebra

variable {V₁ V₂ V₃ : Type*}

/-- If `(K, I)` is a split partition of `Sp`, then `Sp.tyshkevichJoin K H` is split iff `H` is. -/
theorem IsSplit.tyshkevichJoin_iff {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hSp : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) :
    (Sp.tyshkevichJoin K H).IsSplit ↔ H.IsSplit :=
  ⟨fun hJoin ↦ SimpleGraph.Embedding.isSplit
    ⟨⟨Sum.inr, Sum.inr_injective⟩, tyshkevichJoin_adj_inr_inr⟩ hJoin, hSp.isSplit_tyshkevichJoin⟩

/-- Associativity isomorphism for `SimpleGraph.tyshkevichJoin`. -/
def tyshkevichJoinAssocIso (Sp₁ : SimpleGraph V₁) (K₁ : Set V₁)
    (Sp₂ : SimpleGraph V₂) (K₂ : Set V₂) (H : SimpleGraph V₃) :
    ((Sp₁.tyshkevichJoin K₁ Sp₂).tyshkevichJoin (Sum.inl '' K₁ ∪ Sum.inr '' K₂) H) ≃g
      Sp₁.tyshkevichJoin K₁ (Sp₂.tyshkevichJoin K₂ H) where
  toEquiv := Equiv.sumAssoc V₁ V₂ V₃
  map_rel_iff' := by
    rintro ((x | y) | z) ((x' | y') | z') <;>
      simp [tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr,
        tyshkevichJoin_adj_inr_inl, tyshkevichJoin_adj_inr_inr]

lemma tyshkevichJoinAssocIso_def (Sp₁ : SimpleGraph V₁) (K₁ : Set V₁)
    (Sp₂ : SimpleGraph V₂) (K₂ : Set V₂) (H : SimpleGraph V₃) :
    tyshkevichJoinAssocIso Sp₁ K₁ Sp₂ K₂ H = ⟨Equiv.sumAssoc V₁ V₂ V₃, by
      rintro ((x | y) | z) ((x' | y') | z') <;> simp [tyshkevichJoin_adj_inl_inl,
        tyshkevichJoin_adj_inl_inr, tyshkevichJoin_adj_inr_inl, tyshkevichJoin_adj_inr_inr]⟩ := rfl

@[simp] theorem tyshkevichJoinAssocIso_apply (Sp₁ : SimpleGraph V₁) (K₁ : Set V₁)
    (Sp₂ : SimpleGraph V₂) (K₂ : Set V₂) (H : SimpleGraph V₃) (x : (V₁ ⊕ V₂) ⊕ V₃) :
    tyshkevichJoinAssocIso Sp₁ K₁ Sp₂ K₂ H x = Equiv.sumAssoc V₁ V₂ V₃ x := rfl

@[simp] theorem tyshkevichJoinAssocIso_symm_apply (Sp₁ : SimpleGraph V₁) (K₁ : Set V₁)
    (Sp₂ : SimpleGraph V₂) (K₂ : Set V₂) (H : SimpleGraph V₃) (x : V₁ ⊕ (V₂ ⊕ V₃)) :
    (tyshkevichJoinAssocIso Sp₁ K₁ Sp₂ K₂ H).symm x = (Equiv.sumAssoc V₁ V₂ V₃).symm x := rfl

private noncomputable def sumSubtypeEqNeEquiv {V : Type u} (v₀ : V) :
    V ≃ {x : V // x = v₀} ⊕ {x : V // x ≠ v₀} where
  toFun x := by classical exact if hx : x = v₀ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  invFun | .inl x => x.1 | .inr x => x.1
  left_inv x := by classical dsimp only; split_ifs <;> rfl
  right_inv | .inl ⟨x, hx⟩ => by classical simp [hx] | .inr ⟨x, hx⟩ => by classical simp [hx]

/-- Every complete graph on a nontrivial vertex type is Tyshkevich decomposable. -/
theorem isTyshkevichDecomposable_top_of_nontrivial {V : Type u} [Nontrivial V] :
    (⊤ : SimpleGraph V).IsTyshkevichDecomposable := by
  classical
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty; obtain ⟨v₁, hne⟩ := exists_ne v₀
  exact ⟨{x : V // x = v₀}, {x : V // x ≠ v₀}, ⟨⟨v₀, rfl⟩⟩, ⟨⟨v₁, hne⟩⟩, ⊤, Set.univ, ∅, ⊤,
    isSplitPartition_top, ⟨⟨sumSubtypeEqNeEquiv v₀, fun {x y} ↦ by
      dsimp only [sumSubtypeEqNeEquiv, Equiv.coe_fn_mk]; split_ifs with hx hy hy
      · simp only [top_adj, tyshkevichJoin_adj_inl_inl, ne_eq, Subtype.ext_iff]
      · simp only [top_adj, tyshkevichJoin_adj_inl_inr, Set.mem_univ]
        exact (iff_true_intro fun h ↦ hy (hx ▸ h.symm)).symm
      · simp only [top_adj, tyshkevichJoin_adj_inr_inl, Set.mem_univ]
        exact (iff_true_intro fun h ↦ hx (hy ▸ h)).symm
      · simp only [top_adj, tyshkevichJoin_adj_inr_inr, ne_eq, Subtype.ext_iff]⟩⟩⟩

/-- Every empty graph on a nontrivial vertex type is Tyshkevich decomposable. -/
theorem isTyshkevichDecomposable_bot_of_nontrivial {V : Type u} [Nontrivial V] :
    (⊥ : SimpleGraph V).IsTyshkevichDecomposable := by
  classical
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty; obtain ⟨v₁, hne⟩ := exists_ne v₀
  exact ⟨{x : V // x = v₀}, {x : V // x ≠ v₀}, ⟨⟨v₀, rfl⟩⟩, ⟨⟨v₁, hne⟩⟩, ⊥, ∅, Set.univ, ⊥,
    isSplitPartition_bot, ⟨⟨sumSubtypeEqNeEquiv v₀, fun {x y} ↦ by
      dsimp only [sumSubtypeEqNeEquiv, Equiv.coe_fn_mk]; split_ifs <;> simp only [bot_adj,
        tyshkevichJoin_adj_inl_inl, tyshkevichJoin_adj_inl_inr, tyshkevichJoin_adj_inr_inl,
        tyshkevichJoin_adj_inr_inr, Set.mem_empty_iff_false]⟩⟩⟩

/-- Every nontrivial finite Tyshkevich-indecomposable graph is an active graph. -/
theorem isActiveGraph_of_isTyshkevichIndecomposable_of_nontrivial {V : Type u} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (h : G.IsTyshkevichIndecomposable) : G.IsActiveGraph := by
  have hconn := isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mp h
  intro v; obtain ⟨w, hwv⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v w
  cases p with | nil => exact absurd rfl hwv | @cons _ u _ hadj _ =>
    exact isActiveVertex_iff_exists_alternatingFourGraph_adj.mpr ⟨u, hadj⟩

/-- Every nontrivial finite Tyshkevich-indecomposable split graph is split-balanced. -/
theorem isSplitBalanced_of_isTyshkevichIndecomposable_of_nontrivial {V : Type u} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (hS : G.IsSplit) (h : G.IsTyshkevichIndecomposable) :
    G.IsSplitBalanced :=
  hS.isSplitBalanced_of_isActiveGraph (isActiveGraph_of_isTyshkevichIndecomposable_of_nontrivial h)

end JoinAlgebra

/-! ### 3. Bipartite split graphs and iterated Tyshkevich decompositions -/

section BipartiteSplitAndDecomp

/-- A *bipartite split graph* consists of `V`, `G`, and a split partition `(K, I)` of `G`. -/
structure BipartiteSplitGraph : Type (u + 1) where
  /-- The underlying vertex type of the bipartite split graph. -/
  V : Type u
  /-- The underlying simple graph on `V`. -/
  G : SimpleGraph V
  /-- The clique part of the fixed split partition. -/
  K : Set V
  /-- The independent-set part of the fixed split partition. -/
  I : Set V
  /-- Proof that `(K, I)` is a split partition of `G`. -/
  isSplitPartition : G.IsSplitPartition K I

namespace BipartiteSplitGraph

theorem disjoint (S : BipartiteSplitGraph.{u}) : Disjoint S.K S.I := S.isSplitPartition.disjoint

theorem union_eq_univ (S : BipartiteSplitGraph.{u}) :
    S.K ∪ S.I = Set.univ := S.isSplitPartition.union_eq_univ

theorem isClique (S : BipartiteSplitGraph.{u}) : S.G.IsClique S.K := S.isSplitPartition.isClique

theorem isIndepSet (S : BipartiteSplitGraph.{u}) :
    S.G.IsIndepSet S.I := S.isSplitPartition.isIndepSet

theorem mem_or_mem (S : BipartiteSplitGraph.{u}) (v : S.V) :
    v ∈ S.K ∨ v ∈ S.I := S.isSplitPartition.mem_or_mem v

/-- The complement `(S.V, S.Gᶜ, S.I, S.K)` of a bipartite split graph `S`. -/
def compl (S : BipartiteSplitGraph.{u}) : BipartiteSplitGraph.{u} :=
  ⟨S.V, S.Gᶜ, S.I, S.K, S.isSplitPartition.compl⟩

lemma compl_def (S : BipartiteSplitGraph.{u}) :
    S.compl = ⟨S.V, S.Gᶜ, S.I, S.K, S.isSplitPartition.compl⟩ := rfl

@[simp] theorem compl_V (S : BipartiteSplitGraph.{u}) : S.compl.V = S.V := rfl

@[simp] theorem compl_G (S : BipartiteSplitGraph.{u}) : S.compl.G = S.Gᶜ := rfl

@[simp] theorem compl_K (S : BipartiteSplitGraph.{u}) : S.compl.K = S.I := rfl

@[simp] theorem compl_I (S : BipartiteSplitGraph.{u}) : S.compl.I = S.K := rfl

@[simp] theorem compl_compl (S : BipartiteSplitGraph.{u}) : S.compl.compl = S := by
  cases S; simp [compl_def]

/-- An isomorphism of bipartite split graphs preserves `G` and `K`. -/
@[ext]
structure Iso (S₁ S₂ : BipartiteSplitGraph.{u}) : Type u where
  /-- Underlying graph isomorphism between `S₁.G` and `S₂.G`. -/
  toIso : S₁.G ≃g S₂.G
  /-- Compatibility condition preserving the designated clique part. -/
  map_K : ∀ v, toIso v ∈ S₂.K ↔ v ∈ S₁.K

@[simp] theorem Iso.mem_K_iff {S₁ S₂ : BipartiteSplitGraph.{u}} (e : S₁.Iso S₂) (v : S₁.V) :
    e.toIso v ∈ S₂.K ↔ v ∈ S₁.K := e.map_K v

@[simp] theorem Iso.map_I {S₁ S₂ : BipartiteSplitGraph.{u}} (e : S₁.Iso S₂) (v : S₁.V) :
    e.toIso v ∈ S₂.I ↔ v ∈ S₁.I := by
  rw [S₂.isSplitPartition.eq_compl_right, S₁.isSplitPartition.eq_compl_right, Set.mem_compl_iff,
    Set.mem_compl_iff, e.map_K]

/-- Identity isomorphism of a bipartite split graph. -/
def Iso.refl (S : BipartiteSplitGraph.{u}) : S.Iso S := ⟨SimpleGraph.Iso.refl, fun _ ↦ Iff.rfl⟩

@[simp] theorem Iso.refl_toIso (S : BipartiteSplitGraph.{u}) :
    (Iso.refl S).toIso = SimpleGraph.Iso.refl := rfl

/-- Inverse of an isomorphism of bipartite split graphs. -/
def Iso.symm {S₁ S₂ : BipartiteSplitGraph.{u}} (e : S₁.Iso S₂) : S₂.Iso S₁ := ⟨e.toIso.symm,
  fun w ↦ by simpa only [e.toIso.apply_symm_apply] using (e.map_K (e.toIso.symm w)).symm⟩

@[simp] theorem Iso.symm_toIso {S₁ S₂ : BipartiteSplitGraph.{u}} (e : S₁.Iso S₂) :
    e.symm.toIso = e.toIso.symm := rfl

/-- Composition of isomorphisms of bipartite split graphs. -/
def Iso.trans {S₁ S₂ S₃ : BipartiteSplitGraph.{u}} (e₁ : S₁.Iso S₂) (e₂ : S₂.Iso S₃) :
    S₁.Iso S₃ := ⟨e₁.toIso.trans e₂.toIso, fun v ↦ (e₂.map_K (e₁.toIso v)).trans (e₁.map_K v)⟩

@[simp] theorem Iso.trans_toIso {S₁ S₂ S₃ : BipartiteSplitGraph.{u}}
    (e₁ : S₁.Iso S₂) (e₂ : S₂.Iso S₃) : (e₁.trans e₂).toIso = e₁.toIso.trans e₂.toIso := rfl

end BipartiteSplitGraph

/-- An iterated right-nested *Tyshkevich decomposition* `S₁ ∘ ... ∘ S_{k-1} ∘ G_k`. -/
inductive TyshkevichDecomp : Type (u + 1)
  | base (V : Type u) (G : SimpleGraph V) : TyshkevichDecomp
  | cons (S : BipartiteSplitGraph.{u}) (rest : TyshkevichDecomp) : TyshkevichDecomp

namespace TyshkevichDecomp

/-- The total vertex type of a `TyshkevichDecomp`. -/
@[reducible] def Vertex : TyshkevichDecomp.{u} → Type u
  | .base V _ => V | .cons S rest => S.V ⊕ rest.Vertex

lemma vertex_def (D : TyshkevichDecomp.{u}) : D.Vertex = match D with
    | .base V _ => V | .cons S rest => S.V ⊕ rest.Vertex := by cases D <;> rfl

theorem vertex_base (V : Type u) (G : SimpleGraph V) : (base V G).Vertex = V := rfl

theorem vertex_cons (S : BipartiteSplitGraph.{u}) (rest : TyshkevichDecomp.{u}) :
    (cons S rest).Vertex = (S.V ⊕ rest.Vertex) := rfl

/-- Evaluating a `TyshkevichDecomp` produces a `SimpleGraph` on `D.Vertex`. -/
def eval : (D : TyshkevichDecomp.{u}) → SimpleGraph D.Vertex
  | .base _ G => G | .cons S rest => S.G.tyshkevichJoin S.K rest.eval

lemma eval_def (D : TyshkevichDecomp.{u}) : D.eval = TyshkevichDecomp.rec
    (motive := fun D ↦ SimpleGraph D.Vertex) (fun _ G ↦ G) (fun S _ rEval ↦
      S.G.tyshkevichJoin S.K rEval) D := by
  induction D with | base _ _ => rfl | cons _ _ ih => simp only [eval, ih]

@[simp] theorem eval_base (V : Type u) (G : SimpleGraph V) : (base V G).eval = G := rfl

@[simp] theorem eval_cons (S : BipartiteSplitGraph.{u}) (rest : TyshkevichDecomp.{u}) :
    (cons S rest).eval = S.G.tyshkevichJoin S.K rest.eval := rfl

/-- The number of factors in a `TyshkevichDecomp` (at least `1`). -/
def length : TyshkevichDecomp.{u} → ℕ
  | .base _ _ => 1 | .cons _ rest => rest.length + 1

lemma length_def (D : TyshkevichDecomp.{u}) : D.length = match D with
    | .base _ _ => 1 | .cons _ rest => rest.length + 1 := by cases D <;> rfl

@[simp] theorem length_base (V : Type u) (G : SimpleGraph V) : (base V G).length = 1 := rfl

@[simp] theorem length_cons (S : BipartiteSplitGraph.{u}) (rest : TyshkevichDecomp.{u}) :
    (cons S rest).length = rest.length + 1 := rfl

theorem length_pos (D : TyshkevichDecomp.{u}) : 0 < D.length := by cases D <;> simp

/-- A `TyshkevichDecomp` is *canonical* if every factor is nonempty, finite, and indecomposable. -/
def IsCanonical : TyshkevichDecomp.{u} → Prop
  | .base V G => Nonempty V ∧ Finite V ∧ G.IsTyshkevichIndecomposable
  | .cons S rest => Nonempty S.V ∧ Finite S.V ∧ S.G.IsTyshkevichIndecomposable ∧ rest.IsCanonical

lemma isCanonical_def (D : TyshkevichDecomp.{u}) : D.IsCanonical = match D with
    | .base V G => Nonempty V ∧ Finite V ∧ G.IsTyshkevichIndecomposable | .cons S rest =>
      Nonempty S.V ∧ Finite S.V ∧ S.G.IsTyshkevichIndecomposable ∧ rest.IsCanonical := by
  cases D <;> rfl

@[simp] theorem isCanonical_base {V : Type u} {G : SimpleGraph V} :
    (base V G).IsCanonical ↔ Nonempty V ∧ Finite V ∧ G.IsTyshkevichIndecomposable := Iff.rfl

@[simp] theorem isCanonical_cons {S : BipartiteSplitGraph.{u}} {rest : TyshkevichDecomp.{u}} :
    (cons S rest).IsCanonical ↔
      Nonempty S.V ∧ Finite S.V ∧ S.G.IsTyshkevichIndecomposable ∧ rest.IsCanonical := Iff.rfl

/-- The total vertex type of a canonical `TyshkevichDecomp` is finite. -/
theorem IsCanonical.finite_vertex {D : TyshkevichDecomp.{u}} (hD : D.IsCanonical) :
    Finite D.Vertex := by
  induction D with
  | base _ _ => exact hD.2.1
  | cons _ _ ih => have := hD.2.1; have := ih hD.2.2.2; exact inferInstance

/-- The total vertex type of a canonical `TyshkevichDecomp` is nonempty. -/
theorem IsCanonical.nonempty_vertex {D : TyshkevichDecomp.{u}} (hD : D.IsCanonical) :
    Nonempty D.Vertex := by
  cases D with | base _ _ => exact hD.1 | cons _ _ => exact ⟨Sum.inl hD.1.some⟩

/-- The ordered list of factor vertex subsets in `D.Vertex`. -/
def factorVertexSets : (D : TyshkevichDecomp.{u}) → List (Set D.Vertex)
  | .base _ _ => [Set.univ]
  | .cons _ rest => (Sum.inl '' Set.univ) :: rest.factorVertexSets.map (fun A ↦ Sum.inr '' A)

lemma factorVertexSets_def (D : TyshkevichDecomp.{u}) : D.factorVertexSets =
    TyshkevichDecomp.rec (motive := fun D ↦ List (Set D.Vertex)) (fun _ _ ↦ [Set.univ])
      (fun _ _ rSets ↦ (Sum.inl '' Set.univ) :: rSets.map (fun A ↦ Sum.inr '' A)) D := by
  induction D with | base _ _ => rfl | cons _ _ ih => simp only [factorVertexSets, ih]

@[simp] theorem factorVertexSets_base (V : Type u) (G : SimpleGraph V) :
    (base V G).factorVertexSets = [Set.univ] := rfl

@[simp] theorem factorVertexSets_cons (S : BipartiteSplitGraph.{u}) (rest : TyshkevichDecomp.{u}) :
    (cons S rest).factorVertexSets =
      (Sum.inl '' Set.univ) :: rest.factorVertexSets.map (fun A ↦ Sum.inr '' A) := rfl

@[simp] theorem length_factorVertexSets (D : TyshkevichDecomp.{u}) :
    D.factorVertexSets.length = D.length := by
  induction D with | base _ _ => rfl | cons _ _ ih => simp [ih]

/-- Equivalence of `TyshkevichDecomp` trees. -/
def Equiv : TyshkevichDecomp.{u} → TyshkevichDecomp.{u} → Prop
  | .base _ G₁, .base _ G₂ => Nonempty (G₁ ≃g G₂)
  | .cons S₁ r₁, .cons S₂ r₂ => Nonempty (S₁.Iso S₂) ∧ r₁.Equiv r₂
  | _, _ => False

lemma equiv_def (D₁ D₂ : TyshkevichDecomp.{u}) : D₁.Equiv D₂ = match D₁, D₂ with
    | .base _ G₁, .base _ G₂ => Nonempty (G₁ ≃g G₂)
    | .cons S₁ r₁, .cons S₂ r₂ => Nonempty (S₁.Iso S₂) ∧ r₁.Equiv r₂ | _, _ => False := by
  cases D₁ <;> cases D₂ <;> rfl

@[simp] theorem equiv_base_base {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    (base V₁ G₁).Equiv (base V₂ G₂) ↔ Nonempty (G₁ ≃g G₂) := Iff.rfl

@[simp] theorem equiv_cons_cons {S₁ S₂ : BipartiteSplitGraph.{u}} {r₁ r₂ : TyshkevichDecomp.{u}} :
    (cons S₁ r₁).Equiv (cons S₂ r₂) ↔ Nonempty (S₁.Iso S₂) ∧ r₁.Equiv r₂ := Iff.rfl

@[simp] theorem not_equiv_base_cons {V : Type u} {G : SimpleGraph V}
    {S : BipartiteSplitGraph.{u}} {r : TyshkevichDecomp.{u}} : ¬ (base V G).Equiv (cons S r) := id

@[simp] theorem not_equiv_cons_base {S : BipartiteSplitGraph.{u}} {r : TyshkevichDecomp.{u}}
    {V : Type u} {G : SimpleGraph V} : ¬ (cons S r).Equiv (base V G) := id

theorem Equiv.refl (D : TyshkevichDecomp.{u}) : D.Equiv D := by
  induction D with
  | base _ _ => exact ⟨SimpleGraph.Iso.refl⟩
  | cons S _ ih => exact ⟨⟨BipartiteSplitGraph.Iso.refl S⟩, ih⟩

theorem Equiv.symm {D₁ D₂ : TyshkevichDecomp.{u}} (h : D₁.Equiv D₂) : D₂.Equiv D₁ := by
  induction D₁ generalizing D₂ with
  | base => cases D₂ with | base => exact ⟨h.some.symm⟩ | cons => exact h.elim
  | cons _ _ ih => cases D₂ with | base => exact h.elim | cons => exact ⟨⟨h.1.some.symm⟩, ih h.2⟩

theorem Equiv.trans {D₁ D₂ D₃ : TyshkevichDecomp.{u}} (h₁₂ : D₁.Equiv D₂) (h₂₃ : D₂.Equiv D₃) :
    D₁.Equiv D₃ := by
  induction D₁ generalizing D₂ D₃ with
  | base => cases D₂ with
    | base => cases D₃ with | base => exact ⟨h₁₂.some.trans h₂₃.some⟩ | cons => exact h₂₃.elim
    | cons => exact h₁₂.elim
  | cons _ _ ih => cases D₂ with
    | base => exact h₁₂.elim
    | cons => cases D₃ with | base => exact h₂₃.elim | cons =>
      exact ⟨⟨h₁₂.1.some.trans h₂₃.1.some⟩, ih h₁₂.2 h₂₃.2⟩

theorem Equiv.length_eq {D₁ D₂ : TyshkevichDecomp.{u}} (h : D₁.Equiv D₂) :
    D₁.length = D₂.length := by
  induction D₁ generalizing D₂ with
  | base => cases D₂ with | base => rfl | cons => exact h.elim
  | cons _ _ ih => cases D₂ with | base => exact h.elim | cons => simp [ih h.2]

end TyshkevichDecomp

end BipartiteSplitAndDecomp

/-! ### 4. Main theorems: existence, `A_4`-components, and uniqueness -/

section MainTheorems

variable {V₁ V₂ : Type*}

private def tyshkevichJoinCongrRight {V₃ : Type*} (Sp : SimpleGraph V₁) (K : Set V₁)
    {H₁ : SimpleGraph V₂} {H₂ : SimpleGraph V₃} (e : H₁ ≃g H₂) :
    Sp.tyshkevichJoin K H₁ ≃g Sp.tyshkevichJoin K H₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl V₁) e.toEquiv
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp [e.map_adj_iff]

private lemma exists_tyshkevichDecomp_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = n → ∃ D : TyshkevichDecomp.{u}, D.IsCanonical ∧ Nonempty (G ≃g D.eval) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G hcard
    by_cases hInd : G.IsTyshkevichIndecomposable
    · exact ⟨.base V G, ⟨‹_›, inferInstance, hInd⟩, ⟨SimpleGraph.Iso.refl⟩⟩
    · have hnot : ¬ G.alternatingFourGraph.Preconnected :=
        isTyshkevichIndecomposable_iff_preconnected_alternatingFourGraph.not.mp hInd
      obtain ⟨c, K, I, hd, hu, hcl, hi, hadj⟩ :=
        exists_leftmost_split_factor_of_not_preconnected_alternatingFourGraph hnot
      have hc_ne : Nonempty ↥c.supp := c.nonempty_supp.to_subtype
      have hcomp_ne : Nonempty ↥(c.supp)ᶜ := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        have huniv : c.supp = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
          by_contra fun hx ↦ hempty.false ⟨x, hx⟩
        exact hnot fun u v ↦ ConnectedComponent.exact ((huniv ▸ Set.mem_univ u).trans
          (huniv ▸ Set.mem_univ v).symm)
      have hKI₁ : (G.induce c.supp).IsSplitPartition {x | x.1 ∈ K} {x | x.1 ∈ I} :=
        isSplitPartition_iff.mpr ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hd h1 h2,
          by ext ⟨x, hx⟩; simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
               using (Set.mem_union _ _ _).mp (hu.symm ▸ hx),
          fun _ hx _ hy hne ↦ hcl hx hy fun h ↦ hne (Subtype.ext h),
          fun _ hx _ hy hne ↦ hi hx hy fun h ↦ hne (Subtype.ext h)⟩
      let S : BipartiteSplitGraph.{u} := ⟨↥c.supp, G.induce c.supp, {x | x.1 ∈ K},
        {x | x.1 ∈ I}, hKI₁⟩
      classical
      have hlt : Fintype.card ↥(c.supp)ᶜ < n := by
        have hpos : 0 < Fintype.card ↥c.supp := Fintype.card_pos
        have hsum : Fintype.card ↥c.supp + Fintype.card ↥(c.supp)ᶜ = n := by
          rw [← hcard, ← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ c.supp))
        omega
      obtain ⟨rest, hrest_can, ⟨e_rest⟩⟩ := ih (Fintype.card ↥(c.supp)ᶜ) hlt
        (G.induce (c.supp)ᶜ) rfl
      have e_join : G ≃g S.G.tyshkevichJoin S.K (G.induce (c.supp)ᶜ) :=
        { toFun := fun x ↦ if hx : x ∈ c.supp then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
          invFun := fun | Sum.inl x => x.1 | Sum.inr x => x.1
          left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
          right_inv := fun
            | .inl ⟨x, hx⟩ => by simp [hx] | .inr ⟨x, hx⟩ => by simp [show x ∉ c.supp from hx]
          map_rel_iff' := fun {x y} ↦ by
            dsimp only [Equiv.coe_fn_mk]; split_ifs with hx hy hy
            · rfl
            · exact (hadj x hx y hy).symm
            · exact (hadj y hy x hx).symm.trans (G.adj_comm y x)
            · rfl }
      exact ⟨.cons S rest, ⟨hc_ne, inferInstance,
        isTyshkevichIndecomposable_induce_connectedComponent_supp
        G c, hrest_can⟩, ⟨e_join.trans (tyshkevichJoinCongrRight S.G S.K e_rest)⟩⟩

/-- **Tyshkevich Existence Theorem (2000)**: Every nonempty finite simple graph `G` admits a
canonical iterated Tyshkevich decomposition `D` with `G ≃g D.eval`. -/
theorem exists_tyshkevichDecomp {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ D : TyshkevichDecomp.{u}, D.IsCanonical ∧ Nonempty (G ≃g D.eval) := by
  have := Fintype.ofFinite V; exact exists_tyshkevichDecomp_aux (Fintype.card V) G rfl

/-- The factor vertex sets in `D.factorVertexSets` are pairwise disjoint. -/
theorem TyshkevichDecomp.factorVertexSets_pairwise_disjoint (D : TyshkevichDecomp.{u}) :
    D.factorVertexSets.Pairwise Disjoint := by
  induction D with
  | base _ _ => exact List.Pairwise.cons (fun _ h ↦ (List.not_mem_nil h).elim) List.Pairwise.nil
  | cons _ _ ih =>
    rw [factorVertexSets_cons, List.pairwise_cons]
    refine ⟨?_, List.pairwise_map.mpr (ih.imp fun h ↦
      (Set.disjoint_image_iff Sum.inr_injective).mpr h)⟩
    intro A hA; obtain ⟨B, _, rfl⟩ := List.mem_map.mp hA
    rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩; exact Sum.inl_ne_inr h.symm

/-- The factor vertex sets of `D` are pairwise disjoint as a family of subsets of `D.Vertex`. -/
theorem TyshkevichDecomp.pairwiseDisjoint_factorVertexSets (D : TyshkevichDecomp.{u}) :
    {A : Set D.Vertex | A ∈ D.factorVertexSets}.PairwiseDisjoint id := by
  intro A hA B hB hne; dsimp only [Function.onFun, id_eq]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact List.pairwise_iff_getElem.mp D.factorVertexSets_pairwise_disjoint i j hi hj hlt
  · exact absurd rfl hne
  · exact (List.pairwise_iff_getElem.mp D.factorVertexSets_pairwise_disjoint j i hj hi hgt).symm

/-- The union of all factor vertex sets of `D` is `Set.univ`. -/
theorem TyshkevichDecomp.sUnion_factorVertexSets (D : TyshkevichDecomp.{u}) :
    ⋃₀ {A : Set D.Vertex | A ∈ D.factorVertexSets} = Set.univ := by
  ext x; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  induction D with
  | base _ _ => exact ⟨Set.univ, List.Mem.head _, Set.mem_univ x⟩
  | cons _ _ ih =>
    cases x with
    | inl u => exact ⟨Sum.inl '' Set.univ, List.Mem.head _, u, Set.mem_univ u, rfl⟩
    | inr v =>
      obtain ⟨A, hA, hvA⟩ := ih v
      exact ⟨Sum.inr '' A, List.Mem.tail _ (List.mem_map_of_mem hA), v, hvA, rfl⟩

private lemma eq_inl_of_quad {Sp : SimpleGraph V₁} {K I : Set V₁} (hKI : Sp.IsSplitPartition K I)
    (H : SimpleGraph V₂) {a b x y p : V₁ ⊕ V₂}
    (hq : (Sp.tyshkevichJoin K H).IsTwoSwitchQuad a b x y)
    {u : V₁} (hu : Sum.inl u = a ∨ Sum.inl u = b ∨ Sum.inl u = x ∨ Sum.inl u = y)
    (hp : p = a ∨ p = b ∨ p = x ∨ p = y) : ∃ w : V₁, p = .inl w := by
  cases p with
  | inl w => exact ⟨w, rfl⟩
  | inr v => exact absurd (alternatingFourGraph_adj.mpr ⟨Sum.inl_ne_inr, a, b, x, y, hq, hu, hp⟩) <|
      not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u v

private lemma eq_inr_of_quad {Sp : SimpleGraph V₁} {K I : Set V₁} (hKI : Sp.IsSplitPartition K I)
    (H : SimpleGraph V₂) {a b x y p : V₁ ⊕ V₂}
    (hq : (Sp.tyshkevichJoin K H).IsTwoSwitchQuad a b x y)
    {v : V₂} (hv : Sum.inr v = a ∨ Sum.inr v = b ∨ Sum.inr v = x ∨ Sum.inr v = y)
    (hp : p = a ∨ p = b ∨ p = x ∨ p = y) : ∃ w : V₂, p = .inr w := by
  cases p with
  | inr w => exact ⟨w, rfl⟩
  | inl u => exact absurd (alternatingFourGraph_adj.mpr ⟨Sum.inl_ne_inr, a, b, x, y, hq, hp, hv⟩) <|
      not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u v

private lemma alternatingFourGraph_tyshkevichJoin_inl_iff {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) {u₁ u₂ : V₁} :
    (Sp.tyshkevichJoin K H).alternatingFourGraph.Adj (.inl u₁) (.inl u₂) ↔
      Sp.alternatingFourGraph.Adj u₁ u₂ := by
  simp only [alternatingFourGraph_adj, ne_eq, Sum.inl.injEq]
  refine and_congr Iff.rfl ⟨fun ⟨a, b, x, y, hq, hu₁, hu₂⟩ ↦ ?_, fun ⟨a, b, x, y, hq, hu₁, hu₂⟩ ↦
    ⟨.inl a, .inl b, .inl x, .inl y, ⟨(hq.nodup.map Sum.inl_injective : [Sum.inl a, Sum.inl b,
      Sum.inl x, Sum.inl y].Nodup), hq.adj_ab, hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩,
      by simpa only [Sum.inl.injEq] using hu₁, by simpa only [Sum.inl.injEq] using hu₂⟩⟩
  obtain ⟨a', rfl⟩ := eq_inl_of_quad hKI H hq hu₁ (Or.inl rfl)
  obtain ⟨b', rfl⟩ := eq_inl_of_quad hKI H hq hu₁ (Or.inr (Or.inl rfl))
  obtain ⟨x', rfl⟩ := eq_inl_of_quad hKI H hq hu₁ (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨y', rfl⟩ := eq_inl_of_quad hKI H hq hu₁ (Or.inr (Or.inr (Or.inr rfl)))
  exact ⟨a', b', x', y', ⟨@List.Nodup.of_map _ _ Sum.inl [a', b', x', y'] hq.nodup, hq.adj_ab,
    hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩, by simpa only [Sum.inl.injEq] using hu₁,
    by simpa only [Sum.inl.injEq] using hu₂⟩

private lemma alternatingFourGraph_tyshkevichJoin_inr_iff {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) {v₁ v₂ : V₂} :
    (Sp.tyshkevichJoin K H).alternatingFourGraph.Adj (.inr v₁) (.inr v₂) ↔
      H.alternatingFourGraph.Adj v₁ v₂ := by
  simp only [alternatingFourGraph_adj, ne_eq, Sum.inr.injEq]
  refine and_congr Iff.rfl ⟨fun ⟨a, b, x, y, hq, hv₁, hv₂⟩ ↦ ?_, fun ⟨a, b, x, y, hq, hv₁, hv₂⟩ ↦
    ⟨.inr a, .inr b, .inr x, .inr y, ⟨(hq.nodup.map Sum.inr_injective : [Sum.inr a, Sum.inr b,
      .inr x, .inr y].Nodup), hq.adj_ab, hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩,
      by simpa only [Sum.inr.injEq] using hv₁, by simpa only [Sum.inr.injEq] using hv₂⟩⟩
  obtain ⟨a', rfl⟩ := eq_inr_of_quad hKI H hq hv₁ (Or.inl rfl)
  obtain ⟨b', rfl⟩ := eq_inr_of_quad hKI H hq hv₁ (Or.inr (Or.inl rfl))
  obtain ⟨x', rfl⟩ := eq_inr_of_quad hKI H hq hv₁ (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨y', rfl⟩ := eq_inr_of_quad hKI H hq hv₁ (Or.inr (Or.inr (Or.inr rfl)))
  exact ⟨a', b', x', y', ⟨@List.Nodup.of_map _ _ Sum.inr [a', b', x', y'] hq.nodup, hq.adj_ab,
    hq.adj_xy, hq.not_adj_ax, hq.not_adj_by⟩, by simpa only [Sum.inr.injEq] using hv₁,
    by simpa only [Sum.inr.injEq] using hv₂⟩

private lemma not_reachable_tyshkevichJoin_inl_inr {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) (u : V₁) (v : V₂) :
    ¬ (Sp.tyshkevichJoin K H).alternatingFourGraph.Reachable (.inl u) (.inr v) := by
  rintro ⟨p⟩; generalize hx : (Sum.inl u : V₁ ⊕ V₂) = x at p
  generalize hy : (Sum.inr v : V₁ ⊕ V₂) = y at p
  induction p generalizing u v with
  | nil => exact absurd (hx.trans hy.symm) Sum.inl_ne_inr
  | @cons _ z _ hadj _ ih => subst hx; cases z with
    | inl u' => exact ih u' v rfl hy
    | inr v' => exact not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u v' hadj

private lemma reachable_tyshkevichJoin_inl_iff {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) (u₁ u₂ : V₁) :
    (Sp.tyshkevichJoin K H).alternatingFourGraph.Reachable (.inl u₁) (.inl u₂) ↔
      Sp.alternatingFourGraph.Reachable u₁ u₂ := by
  constructor
  · rintro ⟨p⟩; generalize hx : (Sum.inl u₁ : V₁ ⊕ V₂) = x at p
    generalize hy : (Sum.inl u₂ : V₁ ⊕ V₂) = y at p
    induction p generalizing u₁ u₂ with
    | nil => cases hx.trans hy.symm; exact Reachable.refl u₁
    | @cons _ z _ hadj _ ih => subst hx; cases z with
      | inl u' => exact ((alternatingFourGraph_tyshkevichJoin_inl_iff hKI H).mp
          hadj).reachable.trans (ih u' u₂ rfl hy)
      | inr v' =>
        exact absurd hadj (not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u₁ v')
  · rintro ⟨p⟩; induction p with | nil => exact Reachable.refl _ | @cons a b _ hadj _ ih =>
    exact ((alternatingFourGraph_tyshkevichJoin_inl_iff hKI H (u₁ := a) (u₂ := b)).mpr
      hadj).reachable.trans ih

private lemma reachable_tyshkevichJoin_inr_iff {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) (v₁ v₂ : V₂) :
    (Sp.tyshkevichJoin K H).alternatingFourGraph.Reachable (.inr v₁) (.inr v₂) ↔
      H.alternatingFourGraph.Reachable v₁ v₂ := by
  constructor
  · rintro ⟨p⟩; generalize hx : (Sum.inr v₁ : V₁ ⊕ V₂) = x at p
    generalize hy : (Sum.inr v₂ : V₁ ⊕ V₂) = y at p
    induction p generalizing v₁ v₂ with
    | nil => cases hx.trans hy.symm; exact Reachable.refl v₁
    | @cons _ z _ hadj _ ih => subst hx; cases z with
      | inl u' =>
        exact absurd hadj.symm (not_alternatingFourGraph_adj_tyshkevichJoin_inl_inr hKI H u' v₁)
      | inr v' => exact ((alternatingFourGraph_tyshkevichJoin_inr_iff hKI H).mp
          hadj).reachable.trans (ih v' v₂ rfl hy)
  · rintro ⟨p⟩; induction p with | nil => exact Reachable.refl _ | @cons a b _ hadj _ ih =>
    exact ((alternatingFourGraph_tyshkevichJoin_inr_iff hKI H (v₁ := a) (v₂ := b)).mpr
      hadj).reachable.trans ih

private lemma supp_mk_inl_tyshkevichJoin {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (hconn : Sp.alternatingFourGraph.Connected)
    (H : SimpleGraph V₂) (u₀ : V₁) :
    ((Sp.tyshkevichJoin K H).alternatingFourGraph.connectedComponentMk (.inl u₀)).supp =
      Sum.inl '' Set.univ := by
  ext (u | v)
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      reachable_tyshkevichJoin_inl_iff hKI H, Set.mem_image, Set.mem_univ, true_and, Sum.inl.injEq]
    exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ hconn.preconnected u u₀⟩
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      Set.mem_univ, true_and, reduceCtorEq, exists_false, iff_false]
    exact fun h ↦ not_reachable_tyshkevichJoin_inl_inr hKI H u₀ v h.symm

private lemma supp_mk_inr_tyshkevichJoin {Sp : SimpleGraph V₁} {K I : Set V₁}
    (hKI : Sp.IsSplitPartition K I) (H : SimpleGraph V₂) (v₀ : V₂) :
    ((Sp.tyshkevichJoin K H).alternatingFourGraph.connectedComponentMk (.inr v₀)).supp =
      Sum.inr '' (H.alternatingFourGraph.connectedComponentMk v₀).supp := by
  ext (u | v)
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      reduceCtorEq, and_false, exists_false, iff_false]
    exact not_reachable_tyshkevichJoin_inl_inr hKI H u v₀
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      reachable_tyshkevichJoin_inr_iff hKI H, Set.mem_image, Sum.inr.injEq, exists_eq_right]

/-- **Barrus–West Component Theorem (2012)**: For any canonical Tyshkevich decomposition `D`, the
factor vertex sets of `D` coincide with the connected components of `A_4(D.eval)`. -/
theorem TyshkevichDecomp.factorVertexSets_eq_alternatingFour_components {D : TyshkevichDecomp.{u}}
    (hD : D.IsCanonical) :
    {A : Set D.Vertex | A ∈ D.factorVertexSets} =
      Set.range (fun c : D.eval.alternatingFourGraph.ConnectedComponent ↦ c.supp) := by
  induction D with
  | base V G =>
    have : Nonempty V := hD.1; have : Finite V := hD.2.1; obtain ⟨v₀⟩ := hD.1
    have hconn := isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mp hD.2.2
    ext A; simp only [factorVertexSets_base, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro rfl; refine ⟨G.alternatingFourGraph.connectedComponentMk v₀, ?_⟩
      ext x; exact ⟨fun _ ↦ Set.mem_univ x,
        fun _ ↦ ConnectedComponent.sound (hconn.preconnected x v₀)⟩
    · rintro ⟨c, rfl⟩; obtain ⟨u, rfl⟩ := c.exists_rep
      ext x; exact ⟨fun _ ↦ Set.mem_univ x,
        fun _ ↦ ConnectedComponent.sound (hconn.preconnected x u)⟩
  | cons S rest ih =>
    have : Nonempty S.V := hD.1; have : Finite S.V := hD.2.1; obtain ⟨u₀⟩ := hD.1
    have hconn := isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mp hD.2.2.1
    have ih' := Set.ext_iff.mp (ih hD.2.2.2)
    change {A : Set (S.V ⊕ rest.Vertex) | A ∈ (TyshkevichDecomp.cons S rest).factorVertexSets} =
      Set.range (fun c :
        (S.G.tyshkevichJoin S.K rest.eval).alternatingFourGraph.ConnectedComponent ↦ c.supp)
    ext A; rw [Set.mem_ofPred_eq, factorVertexSets_cons, List.mem_cons, List.mem_map, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨B, hB, rfl⟩)
      · exact ⟨_, supp_mk_inl_tyshkevichJoin S.isSplitPartition hconn rest.eval u₀⟩
      · obtain ⟨c, rfl⟩ := (ih' B).mp hB; obtain ⟨v₀, rfl⟩ := c.exists_rep
        exact ⟨_, supp_mk_inr_tyshkevichJoin S.isSplitPartition rest.eval v₀⟩
    · rintro ⟨c, rfl⟩; obtain ⟨u | v, hu⟩ := c.exists_rep
      · change (S.G.tyshkevichJoin S.K rest.eval).alternatingFourGraph.connectedComponentMk
          (.inl u) = c at hu; rw [← hu]
        exact Or.inl (supp_mk_inl_tyshkevichJoin S.isSplitPartition hconn rest.eval u)
      · change (S.G.tyshkevichJoin S.K rest.eval).alternatingFourGraph.connectedComponentMk
          (.inr v) = c at hu; rw [← hu]
        exact Or.inr ⟨_, (ih' _).mpr ⟨rest.eval.alternatingFourGraph.connectedComponentMk v, rfl⟩,
          (supp_mk_inr_tyshkevichJoin S.isSplitPartition rest.eval v).symm⟩

/-- Transported Barrus–West component theorem for `e : G ≃g D.eval`. -/
theorem TyshkevichDecomp.factorVertexSets_preimage_eq_alternatingFour_components {V : Type*}
    {G : SimpleGraph V} {D : TyshkevichDecomp.{u}} (hD : D.IsCanonical) (e : G ≃g D.eval) :
    {e ⁻¹' A | A ∈ D.factorVertexSets} =
      Set.range (fun c : G.alternatingFourGraph.ConnectedComponent ↦ c.supp) := by
  have hmain := Set.ext_iff.mp (D.factorVertexSets_eq_alternatingFour_components hD)
  have hsupp : ∀ v : V, e ⁻¹' (D.eval.alternatingFourGraph.connectedComponentMk (e v)).supp =
      (G.alternatingFourGraph.connectedComponentMk v).supp := fun v ↦ by
    ext x; rw [Set.mem_preimage, ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq, ConnectedComponent.eq, ← e.alternatingFourGraphIso.reachable_iff]
    simp only [Iso.alternatingFourGraphIso_apply]
  have himg : {e ⁻¹' A | A ∈ D.factorVertexSets} =
      Set.range (fun c : D.eval.alternatingFourGraph.ConnectedComponent ↦ e ⁻¹' c.supp) := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨c.supp, (hmain c.supp).mpr ⟨c, rfl⟩, hc⟩⟩
    rintro ⟨A, hA, rfl⟩; obtain ⟨c, hc⟩ := (hmain A).mp hA; exact ⟨c, hc ▸ rfl⟩
  rw [himg]; ext B; simp only [Set.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩; obtain ⟨w, hw⟩ := c.exists_rep
    change D.eval.alternatingFourGraph.connectedComponentMk w = c at hw; rw [← hw]
    exact ⟨_, by simpa only [e.apply_symm_apply] using (hsupp (e.symm w)).symm⟩
  · rintro ⟨c, rfl⟩; obtain ⟨v, hv⟩ := c.exists_rep
    change G.alternatingFourGraph.connectedComponentMk v = c at hv; rw [← hv]
    exact ⟨D.eval.alternatingFourGraph.connectedComponentMk (e v), hsupp v⟩

private lemma isTwin_or_eq_of_isUniversalVertex {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.IsUniversalVertex u) (hv : G.IsUniversalVertex v) : u = v ∨ G.IsTwin u v :=
  by_cases (fun huv : u = v ↦ Or.inl huv) fun huv ↦ Or.inr ((isTwin_iff_forall_adj_of_ne G u v).mpr
    ⟨huv, fun w hwu hwv ↦ ⟨fun _ ↦ hv w hwv, fun _ ↦ hu w hwu⟩⟩)

private lemma isTwin_or_eq_of_neighborSet_eq_empty {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.neighborSet u = ∅) (hv : G.neighborSet v = ∅) : u = v ∨ G.IsTwin u v :=
  by_cases (fun huv : u = v ↦ Or.inl huv) fun huv ↦ Or.inr (Or.inl ⟨huv, hu.trans hv.symm⟩)

private lemma subsingleton_of_eq_top {V : Type u} {G : SimpleGraph V}
    (hInd : G.IsTyshkevichIndecomposable) (htop : G = ⊤) : Subsingleton V := by
  by_contra hnot; rw [not_subsingleton_iff_nontrivial] at hnot
  exact hInd (htop ▸ isTyshkevichDecomposable_top_of_nontrivial)

private lemma not_iso_base_cons {V : Type u} {G : SimpleGraph V}
    (h1 : (TyshkevichDecomp.base V G).IsCanonical) {S : BipartiteSplitGraph.{u}}
    {r : TyshkevichDecomp.{u}} (h2 : (TyshkevichDecomp.cons S r).IsCanonical)
    (e : G ≃g S.G.tyshkevichJoin S.K r.eval) : False := by
  obtain ⟨_, _, hInd⟩ := h1; obtain ⟨u⟩ := h2.1; obtain ⟨v⟩ := h2.2.2.2.nonempty_vertex
  exact not_reachable_tyshkevichJoin_inl_inr S.isSplitPartition r.eval u v <| by
    simpa only [Iso.alternatingFourGraphIso_apply, e.apply_symm_apply] using
      e.alternatingFourGraphIso.reachable_iff.mpr
        ((isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mp hInd).preconnected
          (e.symm (.inl u)) (e.symm (.inr v)))

private lemma inl_reachable_inl {S : BipartiteSplitGraph.{u}} (r : TyshkevichDecomp.{u})
    (hS : Nonempty S.V ∧ Finite S.V ∧ S.G.IsTyshkevichIndecomposable) (x x₀ : S.V) :
    (S.G.tyshkevichJoin S.K r.eval).alternatingFourGraph.Reachable (.inl x) (.inl x₀) := by
  obtain ⟨_, _, hInd⟩ := hS
  exact (reachable_tyshkevichJoin_inl_iff S.isSplitPartition r.eval x x₀).mpr
    ((isTyshkevichIndecomposable_iff_connected_alternatingFourGraph.mp hInd).preconnected x x₀)

private lemma inl_image_of_iso_inl {S₁ S₂ : BipartiteSplitGraph.{u}} {r₁ r₂ : TyshkevichDecomp.{u}}
    (h₁ : (TyshkevichDecomp.cons S₁ r₁).IsCanonical)
    (e : (S₁.G.tyshkevichJoin S₁.K r₁.eval) ≃g (S₂.G.tyshkevichJoin S₂.K r₂.eval))
    {x₀ : S₁.V} {y₀ : S₂.V} (hxy : e (.inl x₀) = .inl y₀) (x : S₁.V) :
    ∃ x' : S₂.V, e (.inl x) = .inl x' := by
  have hr3 : (S₂.G.tyshkevichJoin S₂.K r₂.eval).alternatingFourGraph.Reachable
      (e (.inl x)) (.inl y₀) := by
    simpa only [Iso.alternatingFourGraphIso_apply, hxy] using
      e.alternatingFourGraphIso.reachable_iff.mpr
        (inl_reachable_inl r₁ ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩ x x₀)
  cases hx : e (.inl x) with
  | inl x' => exact ⟨x', rfl⟩
  | inr v =>
    rw [hx] at hr3
    exact absurd hr3.symm (not_reachable_tyshkevichJoin_inl_inr S₂.isSplitPartition r₂.eval y₀ v)

private lemma inr_image_of_inl_bwd {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : SimpleGraph (α₁ ⊕ β₁)} {G₂ : SimpleGraph (α₂ ⊕ β₂)} (e : G₁ ≃g G₂)
    (h : ∀ y : α₂, ∃ y' : α₁, e.symm (.inl y) = .inl y') (z : β₁) :
    ∃ z' : β₂, e (.inr z) = .inr z' := by
  cases hz : e (.inr z) with
  | inr z' => exact ⟨z', rfl⟩
  | inl y =>
    obtain ⟨y', hy'⟩ := h y
    exact absurd ((e.symm_apply_apply (.inr z)).symm.trans ((congrArg e.symm hz).trans hy'))
      Sum.inr_ne_inl

private lemma cons_equiv_of_iso_mem {S₁ S₂ : BipartiteSplitGraph.{u}}
    {r₁ r₂ : TyshkevichDecomp.{u}}
    (h₁ : (TyshkevichDecomp.cons S₁ r₁).IsCanonical)
    (h₂ : (TyshkevichDecomp.cons S₂ r₂).IsCanonical)
    (ih : Nonempty (r₁.eval ≃g r₂.eval) → r₁.Equiv r₂)
    (e : (S₁.G.tyshkevichJoin S₁.K r₁.eval) ≃g (S₂.G.tyshkevichJoin S₂.K r₂.eval))
    {x₀ : S₁.V} {y₀ : S₂.V} (hxy : e (.inl x₀) = .inl y₀) :
    (TyshkevichDecomp.cons S₁ r₁).Equiv (TyshkevichDecomp.cons S₂ r₂) := by
  classical
  choose fL hfL using inl_image_of_iso_inl h₁ e hxy
  choose gL hgL using inl_image_of_iso_inl h₂ e.symm (e.symm_apply_eq.mpr hxy.symm)
  choose fR hfR using inr_image_of_inl_bwd e (fun y ↦ ⟨gL y, hgL y⟩)
  choose gR hgR using inr_image_of_inl_bwd e.symm (fun x ↦ ⟨fL x, hfL x⟩)
  let eL : S₁.G ≃g S₂.G := ⟨⟨fL, gL, fun x ↦ Sum.inl.inj (by rw [← hgL, ← hfL, e.symm_apply_apply]),
    fun y ↦ Sum.inl.inj (by rw [← hfL, ← hgL, e.apply_symm_apply])⟩, fun {x₁ x₂} ↦ by
    change S₂.G.Adj (fL x₁) (fL x₂) ↔ S₁.G.Adj x₁ x₂
    rw [← tyshkevichJoin_adj_inl_inl (Sp := S₂.G) (K := S₂.K) (H := r₂.eval), ← hfL x₁, ← hfL x₂,
      e.map_adj_iff, tyshkevichJoin_adj_inl_inl]⟩
  let eR : r₁.eval ≃g r₂.eval :=
    ⟨⟨fR, gR, fun z ↦ Sum.inr.inj (by rw [← hgR, ← hfR, e.symm_apply_apply]),
      fun w ↦ Sum.inr.inj (by rw [← hfR, ← hgR, e.apply_symm_apply])⟩, fun {z₁ z₂} ↦ by
    change r₂.eval.Adj (fR z₁) (fR z₂) ↔ r₁.eval.Adj z₁ z₂
    rw [← tyshkevichJoin_adj_inr_inr (Sp := S₂.G) (K := S₂.K) (H := r₂.eval), ← hfR z₁, ← hfR z₂,
      e.map_adj_iff, tyshkevichJoin_adj_inr_inr]⟩
  obtain ⟨z₀⟩ := h₁.2.2.2.nonempty_vertex
  have hmap_K : ∀ x : S₁.V, eL x ∈ S₂.K ↔ x ∈ S₁.K := fun x ↦ by
    change fL x ∈ S₂.K ↔ x ∈ S₁.K
    rw [← tyshkevichJoin_adj_inl_inr (Sp := S₂.G) (K := S₂.K) (H := r₂.eval) (v := fR z₀), ← hfL x,
      ← hfR z₀, e.map_adj_iff, tyshkevichJoin_adj_inl_inr]
  exact ⟨⟨⟨eL, hmap_K⟩⟩, ih ⟨eR⟩⟩

private lemma isUniversalVertex_inl_of_mem_K (S : BipartiteSplitGraph.{u})
    (hInd : S.G.IsTyshkevichIndecomposable) {W : Type*} (H : SimpleGraph W)
    (hK : ∀ x : S.V, x ∈ S.K) (x₀ : S.V) :
    (S.G.tyshkevichJoin S.K H).IsUniversalVertex (.inl x₀) := by
  have hsub := subsingleton_of_eq_top hInd
    (by ext a b; exact ⟨fun h ↦ h.ne, fun hne ↦ S.isClique (hK a) (hK b) hne⟩)
  rintro (x' | v') hne
  · exact absurd (congrArg Sum.inl (Subsingleton.elim x' x₀)) hne
  · exact tyshkevichJoin_adj_inl_inr.mpr (hK x₀)

private lemma neighborSet_inl_eq_empty_of_not_mem_K (S : BipartiteSplitGraph.{u})
    {W : Type*} (H : SimpleGraph W) (hK : ∀ x : S.V, x ∉ S.K) (x₀ : S.V) :
    (S.G.tyshkevichJoin S.K H).neighborSet (.inl x₀) = ∅ := by
  ext (x' | v')
  · simp only [mem_neighborSet, tyshkevichJoin_adj_inl_inl, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ S.isIndepSet ((S.mem_or_mem x₀).resolve_left (hK x₀))
      ((S.mem_or_mem x').resolve_left (hK x')) hadj.ne hadj
  · simp [hK x₀]

private lemma cons_equiv_of_iso {S₁ S₂ : BipartiteSplitGraph.{u}}
    {r₁ r₂ : TyshkevichDecomp.{u}}
    (h₁ : (TyshkevichDecomp.cons S₁ r₁).IsCanonical)
    (h₂ : (TyshkevichDecomp.cons S₂ r₂).IsCanonical)
    (ih : Nonempty (r₁.eval ≃g r₂.eval) → r₁.Equiv r₂)
    (e : (S₁.G.tyshkevichJoin S₁.K r₁.eval) ≃g (S₂.G.tyshkevichJoin S₂.K r₂.eval)) :
    (TyshkevichDecomp.cons S₁ r₁).Equiv (TyshkevichDecomp.cons S₂ r₂) := by
  have hne₁ : Nonempty S₁.V := h₁.1; have hfin₁ : Finite S₁.V := h₁.2.1
  have hInd₁ : S₁.G.IsTyshkevichIndecomposable := h₁.2.2.1; obtain ⟨x₀⟩ := h₁.1
  cases hx₀ : e (.inl x₀) with
  | inl y₀ => exact cons_equiv_of_iso_mem h₁ h₂ ih e hx₀
  | inr v₀ =>
    have hinl_inr : ∀ x : S₁.V, ∃ u : r₂.Vertex, e (.inl x) = .inr u := fun x ↦ by
      have hr3 : (S₂.G.tyshkevichJoin S₂.K r₂.eval).alternatingFourGraph.Reachable
          (e (.inl x)) (.inr v₀) := by
        simpa only [Iso.alternatingFourGraphIso_apply, hx₀] using
          e.alternatingFourGraphIso.reachable_iff.mpr
            (inl_reachable_inl r₁ ⟨hne₁, hfin₁, hInd₁⟩ x x₀)
      cases hx : e (.inl x) with
      | inr u => exact ⟨u, rfl⟩
      | inl y' =>
        rw [hx] at hr3
        exact absurd hr3 (not_reachable_tyshkevichJoin_inl_inr S₂.isSplitPartition r₂.eval y' v₀)
    have hinl_bwd_inr : ∀ y : S₂.V, ∃ w : r₁.Vertex, e.symm (.inl y) = .inr w := fun y ↦ by
      cases hy : e.symm (.inl y) with
      | inr w => exact ⟨w, rfl⟩
      | inl x =>
        obtain ⟨u, hu⟩ := hinl_inr x
        exact absurd ((e.apply_symm_apply (.inl y)).symm.trans ((congrArg e hy).trans hu))
          Sum.inl_ne_inr
    have hK_iff : ∀ (x : S₁.V) (y : S₂.V), x ∈ S₁.K ↔ y ∈ S₂.K := fun x y ↦ by
      obtain ⟨u, hu⟩ := hinl_inr x; obtain ⟨w, hw⟩ := hinl_bwd_inr y
      rw [← tyshkevichJoin_adj_inl_inr (Sp := S₁.G) (K := S₁.K) (H := r₁.eval) (v := w), ← hw,
        ← e.map_adj_iff, hu, e.apply_symm_apply, tyshkevichJoin_adj_inr_inl]
    have hInd₂ : S₂.G.IsTyshkevichIndecomposable := h₂.2.2.1; obtain ⟨y₀⟩ := h₂.1
    have hpq : (Sum.inl x₀ : S₁.V ⊕ r₁.Vertex) = e.symm (.inl y₀) ∨
        (S₁.G.tyshkevichJoin S₁.K r₁.eval).IsTwin (.inl x₀) (e.symm (.inl y₀)) := by
      by_cases hx₀K : x₀ ∈ S₁.K
      · exact isTwin_or_eq_of_isUniversalVertex (isUniversalVertex_inl_of_mem_K S₁ hInd₁ r₁.eval
          (fun x ↦ (hK_iff x y₀).mpr ((hK_iff x₀ y₀).mp hx₀K)) x₀) (e.symm.isUniversalVertex_iff.mpr
          (isUniversalVertex_inl_of_mem_K S₂ hInd₂ r₂.eval (fun y ↦ (hK_iff x₀ y).mp hx₀K) y₀))
      · have hiso₁ := neighborSet_inl_eq_empty_of_not_mem_K S₁ r₁.eval
          (fun x hx ↦ hx₀K ((hK_iff x₀ y₀).mpr ((hK_iff x y₀).mp hx))) x₀
        have hiso₂ := neighborSet_inl_eq_empty_of_not_mem_K S₂ r₂.eval
          (fun y hy ↦ hx₀K ((hK_iff x₀ y).mpr hy)) y₀
        have hiso₂' : (S₁.G.tyshkevichJoin S₁.K r₁.eval).neighborSet (e.symm (.inl y₀)) = ∅ := by
          ext z; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]; intro hadj
          exact Set.eq_empty_iff_forall_notMem.mp hiso₂ (e z)
            (by simpa only [mem_neighborSet, e.apply_symm_apply] using e.map_adj_iff.mpr hadj)
        exact isTwin_or_eq_of_neighborSet_eq_empty hiso₁ hiso₂'
    let e' := (twinSwapIso hpq).trans e
    exact cons_equiv_of_iso_mem h₁ h₂ ih e' (show e' (.inl x₀) = .inl y₀ by simp [e'])

/-- **Tyshkevich Uniqueness Theorem (2000)**: Two canonical Tyshkevich decompositions with
isomorphic evaluated graphs are equivalent (`D₁.Equiv D₂`). -/
theorem TyshkevichDecomp.equiv_of_iso {D₁ D₂ : TyshkevichDecomp.{u}} (h₁ : D₁.IsCanonical)
    (h₂ : D₂.IsCanonical) (hiso : Nonempty (D₁.eval ≃g D₂.eval)) : D₁.Equiv D₂ := by
  induction D₁ generalizing D₂ with
  | base _ _ => cases D₂ with
    | base _ _ => exact hiso | cons _ _ => exact False.elim (not_iso_base_cons h₁ h₂ hiso.some)
  | cons _ _ ih => cases D₂ with
    | base _ _ => exact False.elim (not_iso_base_cons h₂ h₁ hiso.some.symm)
    | cons _ _ => exact cons_equiv_of_iso h₁ h₂ (ih h₁.2.2.2 h₂.2.2.2) hiso.some

end MainTheorems

/-! ### 5. Non-degenerate witnesses -/

section Witnesses

/-- Canonical single-factor Tyshkevich decomposition of `pathGraph 4`. -/
def pathFourDecomp : TyshkevichDecomp.{0} := .base (Fin 4) (pathGraph 4)

lemma pathFourDecomp_def : pathFourDecomp = TyshkevichDecomp.base (Fin 4) (pathGraph 4) := rfl

theorem isCanonical_pathFourDecomp :
    pathFourDecomp.IsCanonical := ⟨⟨0⟩, inferInstance, isTyshkevichIndecomposable_pathGraph_four⟩

theorem length_pathFourDecomp : pathFourDecomp.length = 1 := rfl

/-- Bipartite split graph structure on `pathGraph 4` with partition `({1, 2}, {0, 3})`. -/
def pathFourSplit : BipartiteSplitGraph.{0} :=
  ⟨Fin 4, pathGraph 4, {1, 2}, {0, 3}, isSplitPartition_pathGraph_four⟩

lemma pathFourSplit_def :
    pathFourSplit = ⟨Fin 4, pathGraph 4, {1, 2}, {0, 3}, isSplitPartition_pathGraph_four⟩ := rfl

/-- Canonical two-factor Tyshkevich decomposition `P₄ ∘ C₄`. -/
def pathFourCompCycleFourDecomp : TyshkevichDecomp.{0} :=
  .cons pathFourSplit (.base (Fin 4) (cycleGraph 4))

lemma pathFourCompCycleFourDecomp_def : pathFourCompCycleFourDecomp =
    TyshkevichDecomp.cons pathFourSplit (.base (Fin 4) (cycleGraph 4)) := rfl

theorem isCanonical_pathFourCompCycleFourDecomp : pathFourCompCycleFourDecomp.IsCanonical :=
  ⟨⟨(0 : Fin 4)⟩, inferInstanceAs (Finite (Fin 4)), isTyshkevichIndecomposable_pathGraph_four,
    ⟨0⟩, inferInstance, isTyshkevichIndecomposable_cycleGraph_four⟩

theorem length_pathFourCompCycleFourDecomp : pathFourCompCycleFourDecomp.length = 2 := rfl

/-- In `P₄ ∘ C₄`, `.inl 0` and `.inr 0` belong to distinct connected components of `A_4`. -/
theorem not_reachable_alternatingFourGraph_pathFourCompCycleFour :
    ¬ pathFourCompCycleFourDecomp.eval.alternatingFourGraph.Reachable (.inl (0 : Fin 4))
      (.inr (0 : Fin 4)) :=
  not_reachable_tyshkevichJoin_inl_inr isSplitPartition_pathGraph_four (cycleGraph 4) 0 0

/-- Negative witness: `.base (Fin 4) diamondGraph` is not canonical. -/
theorem not_isCanonical_base_diamondGraph :
    ¬ (TyshkevichDecomp.base (Fin 4) diamondGraph).IsCanonical :=
  fun ⟨_, _, h⟩ ↦ h isTyshkevichDecomposable_diamondGraph

/-- Split inversion witness on `pathGraph 4`. -/
theorem isSplitPartition_splitInversion_pathGraph_four : ((pathGraph 4).splitInversion {1, 2}
    {0, 3}).IsSplitPartition {0, 3} {1, 2} := isSplitPartition_pathGraph_four.splitInversion

theorem splitInversion_involutive_pathGraph_four : ((pathGraph 4).splitInversion {1, 2}
    {0, 3}).splitInversion {0, 3} {1, 2} = pathGraph 4 :=
  isSplitPartition_pathGraph_four.splitInversion_involutive

end Witnesses

end SimpleGraph
