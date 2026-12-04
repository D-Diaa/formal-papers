module

public import PaperLib.Combinatorics.GraphMinor.HalinSFunction

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced-Subgraph Halin S-Functions, Clique-Prime Graphs, and Prime-Kernel Generation

This module develops R. Halin's axiomatic theory of **induced-subgraph graph S-functions** and
their canonical separating-clique decomposition into clique-prime induced subgraphs on
`SimpleGraph` carriers under standard Lean axioms:

1. **Induced-subgraph S-functions and ground producers (`SimpleGraph.InducedSubgraphSFunction`,
   `SimpleGraph.InducedSubgraphSFunction.eval`)**: canonical representation on `SimpleGraph (Fin n)`
   satisfying vanishing on the empty graph (**H1**), induced-subgraph isotonicity (**H2**), unit
   apex increment (**H3**), and clique-sum `max` distributivity (**H4**), together with polymorphic
   evaluation, chordality (`SimpleGraph.IsChordal.eval_inducedSubgraphSFunction_eq_cliqueNum`), and
   concrete ground producers (`SimpleGraph.HalinSFunction.toInducedSubgraphSFunction`,
   `SimpleGraph.cliqueNumInducedSFunction`, `SimpleGraph.hadwigerInducedSFunction`,
   `SimpleGraph.bagWidthInducedSFunction`).
2. **Clique-prime graphs and separating-clique decomposition (`SimpleGraph.IsCliquePrime`,
   `SimpleGraph.InducedSubgraphSFunction.eval_eq_sSup_isCliquePrime`)**: intrinsic characterization
   of graphs without proper separating cliques, invariance under apex extensions
   (`SimpleGraph.isCliquePrime_join_completeGraph_fin1_iff`), factorization of clique-prime induced
   embeddings across clique-sums (`SimpleGraph.IsCliquePrime.nonempty_embedding_of_cliqueSum`), and
   exact evaluation of every induced-subgraph S-function as the maximum across clique-prime induced
   subgraphs.
3. **Prime-kernel generator (`SimpleGraph.InducedSubgraphSFunction.ofPrimeKernel`,
   `SimpleGraph.InducedSubgraphSFunction.ofPrimeKernel_eval`)**: free construction of an
   `InducedSubgraphSFunction` from any isomorphism-invariant finite graph kernel vanishing on empty
   types and incrementing by `1` under universal apex extensions.

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186, Sections 1–4.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Sections 12.3–12.4.

## Main declarations

* `SimpleGraph.InducedSubgraphSFunction`, `SimpleGraph.InducedSubgraphSFunction.eval`,
  `SimpleGraph.Iso.eval_inducedSubgraphSFunction_eq`,
  `SimpleGraph.InducedSubgraphSFunction.eval_of_isEmpty`,
  `SimpleGraph.InducedSubgraphSFunction.eval_mono_embedding`,
  `SimpleGraph.InducedSubgraphSFunction.eval_apex`,
  `SimpleGraph.InducedSubgraphSFunction.eval_cliqueSum`,
  `SimpleGraph.InducedSubgraphSFunction.ofPolymorphic`,
  `SimpleGraph.InducedSubgraphSFunction.eval_completeGraph`,
  `SimpleGraph.InducedSubgraphSFunction.cliqueNum_le_eval`,
  `SimpleGraph.IsChordal.eval_inducedSubgraphSFunction_eq_cliqueNum`.
* `SimpleGraph.HalinSFunction.toInducedSubgraphSFunction`,
  `SimpleGraph.cliqueNumInducedSFunction`, `SimpleGraph.hadwigerInducedSFunction`,
  `SimpleGraph.bagWidthInducedSFunction`.
* `SimpleGraph.IsCliquePrime`, `SimpleGraph.Iso.isCliquePrime_iff`,
  `SimpleGraph.isCliquePrime_of_isEmpty`, `SimpleGraph.isCliquePrime_completeGraph`,
  `SimpleGraph.isCliquePrime_cycleGraph_four`,
  `SimpleGraph.isCliquePrime_join_completeGraph_fin1_iff`,
  `SimpleGraph.IsCliquePrime.nonempty_embedding_of_cliqueSum`,
  `SimpleGraph.InducedSubgraphSFunction.exists_isCliquePrime_induce_eval_eq`,
  `SimpleGraph.InducedSubgraphSFunction.eval_eq_sSup_isCliquePrime`.
* `SimpleGraph.InducedSubgraphSFunction.ofPrimeKernel`,
  `SimpleGraph.InducedSubgraphSFunction.ofPrimeKernel_eval`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Induced-subgraph S-functions, chordal uniqueness, and ground producers -/

section InducedDefsAndProducers

/-- An **induced-subgraph Halin S-function**, represented canonically on `SimpleGraph (Fin n)` and
extended to arbitrary finite simple graphs via `InducedSubgraphSFunction.eval`. -/
@[ext]
structure InducedSubgraphSFunction : Type where
  /-- Canonical value on simple graphs over `Fin n`. -/
  onFin : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ
  /-- **Axiom H1**: the empty graph on `Fin 0` evaluates to `0`. -/
  onFin_zero : ∀ G : SimpleGraph (Fin 0), onFin 0 G = 0
  /-- **Axiom H2**: isotonicity with respect to induced subgraph embeddings. -/
  mono_embedding : ∀ {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
    Nonempty (H ↪g G) → onFin m H ≤ onFin n G
  /-- **Axiom H3**: adjoining a universal apex vertex increases the value by `1`. -/
  onFin_apex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
    (G' ≃g G.join (completeGraph (Fin 1))) → onFin (n + 1) G' = 1 + onFin n G
  /-- **Axiom H4**: maximum law across clique-sums along complete graphs. -/
  onFin_cliqueSum : ∀ {k n₁ n₂ m : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂)
    {G : SimpleGraph (Fin m)},
    (G ≃g cliqueSum g₁ g₂) → onFin m G = max (onFin n₁ G₁) (onFin n₂ G₂)

private lemma onFin_congr (f : InducedSubgraphSFunction) {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} (e : G ≃g H) : f.onFin m G = f.onFin n H :=
  le_antisymm (f.mono_embedding ⟨e.toEmbedding⟩) (f.mono_embedding ⟨e.symm.toEmbedding⟩)

/-- Universe-polymorphic evaluation of an `InducedSubgraphSFunction` on any finite simple graph. -/
noncomputable def InducedSubgraphSFunction.eval {V : Type*} [Finite V]
    (f : InducedSubgraphSFunction) (G : SimpleGraph V) : ℕ :=
  f.onFin (Nat.card V) (G.map (Finite.equivFin V))

/-- Definitional expansion of `SimpleGraph.InducedSubgraphSFunction.eval`. -/
lemma InducedSubgraphSFunction.eval_def {V : Type*} [Finite V] (f : InducedSubgraphSFunction)
    (G : SimpleGraph V) : f.eval G = f.onFin (Nat.card V) (G.map (Finite.equivFin V)) := by
  rfl

@[simp]
theorem InducedSubgraphSFunction.eval_fin (f : InducedSubgraphSFunction) {n : ℕ}
    (G : SimpleGraph (Fin n)) : f.eval G = f.onFin n G :=
  onFin_congr f (Iso.map (Finite.equivFin (Fin n)) G).symm

/-- Graph isomorphisms preserve the evaluation of every `InducedSubgraphSFunction`. -/
theorem Iso.eval_inducedSubgraphSFunction_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : InducedSubgraphSFunction) :
    f.eval G = f.eval H :=
  onFin_congr f ((Iso.map (Finite.equivFin V) G).symm.trans
    (e.trans (Iso.map (Finite.equivFin W) H)))

/-- **Polymorphic Axiom H1**: every `InducedSubgraphSFunction` vanishes on empty vertex types. -/
@[simp]
theorem InducedSubgraphSFunction.eval_of_isEmpty {V : Type*} [IsEmpty V]
    (f : InducedSubgraphSFunction) (G : SimpleGraph V) : f.eval G = 0 := by
  rw [(Iso.map (Equiv.equivOfIsEmpty V (Fin 0)) G).eval_inducedSubgraphSFunction_eq f,
    eval_fin, f.onFin_zero]

/-- **Polymorphic Axiom H2**: every `InducedSubgraphSFunction` is monotone under induced subgraph
embeddings across arbitrary finite vertex types. -/
theorem InducedSubgraphSFunction.eval_mono_embedding (f : InducedSubgraphSFunction)
    {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ↪g G) : f.eval H ≤ f.eval G :=
  f.mono_embedding
    ⟨((Iso.map (Finite.equivFin V) G).toEmbedding.comp e).comp
      (Iso.map (Finite.equivFin W) H).symm.toEmbedding⟩

/-- **Polymorphic Axiom H3**: adjoining a universal apex vertex increments any
`InducedSubgraphSFunction` by `1`. -/
@[simp]
theorem InducedSubgraphSFunction.eval_apex {V : Type*} [Finite V] (f : InducedSubgraphSFunction)
    (G : SimpleGraph V) : f.eval (G.join (completeGraph (Fin 1))) = 1 + f.eval G := by
  set G₀ : SimpleGraph (Fin (Nat.card V)) := G.map (Finite.equivFin V)
  have eApex : G.join (completeGraph (Fin 1)) ≃g
      (G₀.join (completeGraph (Fin 1))).map finSumFinEquiv :=
    (Iso.joinCongr (Iso.map (Finite.equivFin V) G) Iso.refl).trans
      (Iso.map finSumFinEquiv (G₀.join (completeGraph (Fin 1))))
  rw [eApex.eval_inducedSubgraphSFunction_eq f, eval_fin,
    f.onFin_apex G₀ (Iso.map finSumFinEquiv (G₀.join (completeGraph (Fin 1)))).symm]
  rfl

private noncomputable def hSumIsoCongr {U U' V₁ V₁' V₂ V₂' : Type*}
    {H : SimpleGraph U} {H' : SimpleGraph U'} {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    (g₁ : Copy H G₁) (g₂ : Copy H G₂) (g₁' : Copy H' G₁') (g₂' : Copy H' G₂')
    (eH : H ≃g H') (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (hc₁ : e₁.toCopy.comp g₁ = g₁'.comp eH.toCopy)
    (hc₂ : e₂.toCopy.comp g₂ = g₂'.comp eH.toCopy) :
    hSum g₁ g₂ ≃g hSum g₁' g₂' := by
  have hcomm₁ : ((hSumInl g₁' g₂').toHom.comp e₁.toHom).comp g₁.toHom =
      ((hSumInr g₁' g₂').toHom.comp e₂.toHom).comp g₂.toHom := by
    ext u
    have h1 : e₁ (g₁ u) = g₁' (eH u) := DFunLike.congr_fun hc₁ u
    have h2 : e₂ (g₂ u) = g₂' (eH u) := DFunLike.congr_fun hc₂ u
    change hSumInl g₁' g₂' (e₁ (g₁ u)) = hSumInr g₁' g₂' (e₂ (g₂ u))
    rw [hSumInl_apply, hSumInr_apply, h1, h2, amalgInl_apply_f₁_eq_amalgInr]
  have hcomm₂ : ((hSumInl g₁ g₂).toHom.comp e₁.symm.toHom).comp g₁'.toHom =
      ((hSumInr g₁ g₂).toHom.comp e₂.symm.toHom).comp g₂'.toHom := by
    ext u'
    have h1' : e₁.symm (g₁' u') = g₁ (eH.symm u') := by
      simpa using congrArg e₁.symm (DFunLike.congr_fun hc₁ (eH.symm u')).symm
    have h2' : e₂.symm (g₂' u') = g₂ (eH.symm u') := by
      simpa using congrArg e₂.symm (DFunLike.congr_fun hc₂ (eH.symm u')).symm
    change hSumInl g₁ g₂ (e₁.symm (g₁' u')) = hSumInr g₁ g₂ (e₂.symm (g₂' u'))
    rw [hSumInl_apply, hSumInr_apply, h1', h2', amalgInl_apply_f₁_eq_amalgInr]
  let fwd := hSumDesc g₁ g₂ ((hSumInl g₁' g₂').toHom.comp e₁.toHom)
    ((hSumInr g₁' g₂').toHom.comp e₂.toHom) hcomm₁
  let bwd := hSumDesc g₁' g₂' ((hSumInl g₁ g₂).toHom.comp e₁.symm.toHom)
    ((hSumInr g₁ g₂).toHom.comp e₂.symm.toHom) hcomm₂
  have hlinv : ∀ q, bwd (fwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  have hrinv : ∀ q, fwd (bwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  exact
    { toEquiv := { toFun := fwd, invFun := bwd, left_inv := hlinv, right_inv := hrinv }
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          have hb : (hSum g₁ g₂).Adj (bwd (fwd a)) (bwd (fwd b)) := bwd.map_rel h
          rwa [hlinv a, hlinv b] at hb, fwd.map_rel⟩ }

/-- **Polymorphic Axiom H4**: every `InducedSubgraphSFunction` distributes as `max` across
clique-sums over arbitrary finite vertex and adhesion types. -/
@[simp]
theorem InducedSubgraphSFunction.eval_cliqueSum {U V₁ V₂ : Type*} [Finite U] [Finite V₁]
    [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    (f : InducedSubgraphSFunction) :
    f.eval (cliqueSum g₁ g₂) = max (f.eval G₁) (f.eval G₂) := by
  let eH := Iso.completeGraph (Finite.equivFin U)
  let e₁ := Iso.map (Finite.equivFin V₁) G₁
  let e₂ := Iso.map (Finite.equivFin V₂) G₂
  let g₁' := (e₁.toCopy.comp g₁).comp eH.symm.toCopy
  let g₂' := (e₂.toCopy.comp g₂).comp eH.symm.toCopy
  have hc₁ : e₁.toCopy.comp g₁ = g₁'.comp eH.toCopy := by
    ext u
    simp [g₁', eH]
  have hc₂ : e₂.toCopy.comp g₂ = g₂'.comp eH.toCopy := by
    ext u
    simp [g₂', eH]
  have eSum := hSumIsoCongr g₁ g₂ g₁' g₂' eH e₁ e₂ hc₁ hc₂
  have eGm :=
    (Iso.map (Finite.equivFin (Quotient (amalgSetoid g₁' g₂'))) (cliqueSum g₁' g₂')).symm
  rw [eSum.eval_inducedSubgraphSFunction_eq f, eGm.symm.eval_inducedSubgraphSFunction_eq f,
    eval_fin, f.onFin_cliqueSum g₁' g₂' eGm]
  rfl

/-- Constructs an `InducedSubgraphSFunction` from a polymorphic graph invariant on `Type`
satisfying vanishing on `Fin 0`, induced-embedding monotonicity, unit apex increment, and
clique-sum `max` distributivity. -/
def InducedSubgraphSFunction.ofPolymorphic (F : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (h_zero : ∀ G : SimpleGraph (Fin 0), F G = 0)
    (h_emb : ∀ {W V : Type} [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V},
      (H ↪g G) → F H ≤ F G)
    (h_apex : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      F (G.join (completeGraph (Fin 1))) = 1 + F G)
    (h_cliqueSum : ∀ {k : ℕ} {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
      {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂),
      F (cliqueSum g₁ g₂) = max (F G₁) (F G₂)) : InducedSubgraphSFunction where
  onFin _ G := F G
  onFin_zero := h_zero
  mono_embedding h := h.elim fun e ↦ h_emb e
  onFin_apex {_} G {_} e :=
    (le_antisymm (h_emb e.toEmbedding) (h_emb e.symm.toEmbedding)).trans (h_apex G)
  onFin_cliqueSum {_ _ _ _ _ _} g₁ g₂ {_} e :=
    (le_antisymm (h_emb e.toEmbedding) (h_emb e.symm.toEmbedding)).trans (h_cliqueSum g₁ g₂)

@[simp]
theorem InducedSubgraphSFunction.ofPolymorphic_onFin
    (F : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (h_zero h_emb h_apex h_cliqueSum) (n : ℕ) (G : SimpleGraph (Fin n)) :
    (ofPolymorphic F h_zero h_emb h_apex h_cliqueSum).onFin n G = F G := by
  rfl

private def isoCompleteGraphFinSuccJoin (n : ℕ) :
    completeGraph (Fin (n + 1)) ≃g (completeGraph (Fin n)).join (completeGraph (Fin 1)) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {a b} :=
    ⟨fun h hab ↦ h.ne (congrArg finSumFinEquiv.symm hab), fun h ↦ by
      cases ha : finSumFinEquiv.symm a with
      | inl u =>
        cases hb : finSumFinEquiv.symm b with
        | inl v =>
          exact join_adj_inl.mpr fun huv ↦
            h (finSumFinEquiv.symm.injective (by rw [ha, hb, huv]))
        | inr w => exact join_adj_inl_inr u w
      | inr w =>
        cases hb : finSumFinEquiv.symm b with
        | inl u => exact join_adj_inr_inl w u
        | inr z =>
          exact (h (finSumFinEquiv.symm.injective
            (by rw [ha, hb, Subsingleton.elim w z]))).elim⟩

/-- Every `InducedSubgraphSFunction` evaluates `completeGraph (Fin n)` to `n`. -/
theorem InducedSubgraphSFunction.eval_completeGraph_fin (f : InducedSubgraphSFunction) (n : ℕ) :
    f.eval (completeGraph (Fin n)) = n := by
  induction n with
  | zero => exact f.eval_of_isEmpty _
  | succ n ih =>
    rw [(isoCompleteGraphFinSuccJoin n).eval_inducedSubgraphSFunction_eq f, f.eval_apex, ih]
    omega

/-- Every `InducedSubgraphSFunction` evaluates the complete graph on `V` to `Nat.card V`. -/
theorem InducedSubgraphSFunction.eval_completeGraph (f : InducedSubgraphSFunction)
    {V : Type*} [Finite V] : f.eval (completeGraph V) = Nat.card V := by
  rw [(Iso.completeGraph (Finite.equivFin V)).eval_inducedSubgraphSFunction_eq f,
    eval_completeGraph_fin]

@[simp]
theorem InducedSubgraphSFunction.eval_top (f : InducedSubgraphSFunction)
    {V : Type*} [Finite V] : f.eval (⊤ : SimpleGraph V) = Nat.card V :=
  f.eval_completeGraph

/-- Every `InducedSubgraphSFunction` is bounded below by the clique number `G.cliqueNum`. -/
theorem InducedSubgraphSFunction.cliqueNum_le_eval (f : InducedSubgraphSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) : G.cliqueNum ≤ f.eval G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have htop : G.induce (s : Set V) = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
    exact ⟨fun h ↦ Subtype.ext_iff.not.mpr (G.ne_of_adj h),
      fun h ↦ hs.isClique hx hy (Subtype.ext_iff.not.mp h)⟩
  have heval : f.eval (G.induce (s : Set V)) = G.cliqueNum := by
    rw [htop, f.eval_top, Nat.card_coe_set_eq, Set.ncard_coe_finset, hs.card_eq]
  exact heval ▸ f.eval_mono_embedding (Embedding.induce (s : Set V))

private def sepCopyLeft {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V}
    (hcl : G.IsClique (U₁ ∩ U₂)) :
    Copy (completeGraph ↑(U₁ ∩ U₂)) (G.induce U₁) where
  toHom :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      map_rel' := fun {x y} hxy ↦ hcl x.2 y.2 (Subtype.ext_iff.not.mp hxy) }
  injective' _ _ h := Subtype.ext (congrArg (Subtype.val : ↑U₁ → V) h)

private def sepCopyRight {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V}
    (hcl : G.IsClique (U₁ ∩ U₂)) :
    Copy (completeGraph ↑(U₁ ∩ U₂)) (G.induce U₂) where
  toHom :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩
      map_rel' := fun {x y} hxy ↦ hcl x.2 y.2 (Subtype.ext_iff.not.mp hxy) }
  injective' _ _ h := Subtype.ext (congrArg (Subtype.val : ↑U₂ → V) h)

private noncomputable def isoCliqueSumOfSep {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hcl : G.IsClique (U₁ ∩ U₂))
    (hedg : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂)) :
    cliqueSum (sepCopyLeft hcl) (sepCopyRight hcl) ≃g G := by
  classical
  let g₁ := sepCopyLeft hcl
  let g₂ := sepCopyRight hcl
  let z₁ : G.induce U₁ →g G := (Embedding.induce U₁).toHom
  let z₂ : G.induce U₂ →g G := (Embedding.induce U₂).toHom
  have hcomm : z₁.comp g₁.toHom = z₂.comp g₂.toHom := by
    ext x
    rfl
  let fwd : cliqueSum g₁ g₂ →g G := hSumDesc g₁ g₂ z₁ z₂ hcomm
  have hc_inl : ∀ x, fwd (amalgInl g₁ g₂ x) = x.1 := fun x ↦ hSumDesc_apply_amalgInl _ _ _ _ _ x
  have hc_inr : ∀ y, fwd (amalgInr g₁ g₂ y) = y.1 := fun y ↦ hSumDesc_apply_amalgInr _ _ _ _ _ y
  have hinj : Function.Injective fwd := by
    intro p q hpq
    rcases exists_amalgInl_or_amalgInr p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rcases exists_amalgInl_or_amalgInr q with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · rw [hc_inl, hc_inl] at hpq
        exact congrArg _ (Subtype.ext hpq)
      · rw [hc_inl, hc_inr] at hpq
        exact (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mpr
          ⟨⟨x.1, ⟨x.2, hpq.symm ▸ y'.2⟩⟩, Subtype.ext rfl, Subtype.ext hpq⟩
    · rcases exists_amalgInl_or_amalgInr q with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · rw [hc_inr, hc_inl] at hpq
        exact ((amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mpr
          ⟨⟨x'.1, ⟨x'.2, hpq ▸ y.2⟩⟩, Subtype.ext rfl, Subtype.ext hpq.symm⟩).symm
      · rw [hc_inr, hc_inr] at hpq
        exact congrArg _ (Subtype.ext hpq)
  have hsurj : Function.Surjective fwd := fun v ↦
    if hv₁ : v ∈ U₁ then ⟨amalgInl g₁ g₂ ⟨v, hv₁⟩, hc_inl _⟩
    else ⟨amalgInr g₁ g₂ ⟨v, (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁⟩, hc_inr _⟩
  refine
    { toEquiv := Equiv.ofBijective fwd ⟨hinj, hsurj⟩
      map_rel_iff' := fun {p q} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ fwd.map_rel hadj⟩ }
  change G.Adj (fwd p) (fwd q) at hadj
  rcases hedg hadj with ⟨hp₁, hq₁⟩ | ⟨hp₂, hq₂⟩
  · have hp_eq : p = amalgInl g₁ g₂ ⟨fwd p, hp₁⟩ := hinj (hc_inl ⟨fwd p, hp₁⟩).symm
    have hq_eq : q = amalgInl g₁ g₂ ⟨fwd q, hq₁⟩ := hinj (hc_inl ⟨fwd q, hq₁⟩).symm
    rw [hp_eq, hq_eq, hSum_adj_iff]
    exact Or.inl ⟨⟨fwd p, hp₁⟩, ⟨fwd q, hq₁⟩, hadj, rfl, rfl⟩
  · have hp_eq : p = amalgInr g₁ g₂ ⟨fwd p, hp₂⟩ := hinj (hc_inr ⟨fwd p, hp₂⟩).symm
    have hq_eq : q = amalgInr g₁ g₂ ⟨fwd q, hq₂⟩ := hinj (hc_inr ⟨fwd q, hq₂⟩).symm
    rw [hp_eq, hq_eq, hSum_adj_iff]
    exact Or.inr ⟨⟨fwd p, hp₂⟩, ⟨fwd q, hq₂⟩, hadj, rfl, rfl⟩

/-- Every `InducedSubgraphSFunction` evaluates any finite chordal simple graph `G` to `G.cliqueNum`
by simplicial elimination and clique-sum decomposition. -/
theorem IsChordal.eval_inducedSubgraphSFunction_eq_cliqueNum {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) (f : InducedSubgraphSFunction) :
    f.eval G = G.cliqueNum := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsChordal → f.eval H = H.cliqueNum from
    this (Nat.card V) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hH
    by_cases hne : Nonempty W
    · obtain ⟨s, hs⟩ := hH.exists_isSimplicial
      let V₁ : Set W := insert s (H.neighborSet s)
      let V₂ : Set W := {s}ᶜ
      have hcov : V₁ ∪ V₂ = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by
          by_cases hws : w = s
          · exact Or.inl (Or.inl hws)
          · exact Or.inr hws
      have hcl_inter : H.IsClique (V₁ ∩ V₂) :=
        fun x hx y hy hxy ↦
          (isSimplicial_iff.mp hs) (hx.1.resolve_left hx.2) (hy.1.resolve_left hy.2) hxy
      have hedg : ∀ ⦃x y : W⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
        intro x y hadj
        by_cases hxs : x = s
        · exact Or.inl ⟨Or.inl hxs, Or.inr (hxs ▸ hadj)⟩
        · by_cases hys : y = s
          · exact Or.inl ⟨Or.inr (hys ▸ hadj.symm), Or.inl hys⟩
          · exact Or.inr ⟨hxs, hys⟩
      have hcl₁ : H.IsClique V₁ := by
        intro x hx y hy hxy
        rcases hx with rfl | hxS
        · rcases hy with rfl | hyS
          · exact (hxy rfl).elim
          · exact hyS
        · rcases hy with rfl | hyS
          · exact hxS.symm
          · exact (isSimplicial_iff.mp hs) hxS hyS hxy
      have htop₁ : H.induce V₁ = ⊤ := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
        exact ⟨fun h ↦ Subtype.ext_iff.not.mpr (H.ne_of_adj h),
          fun h ↦ hcl₁ hx hy (Subtype.ext_iff.not.mp h)⟩
      have heval₁ : f.eval (H.induce V₁) = (H.induce V₁).cliqueNum := by
        rw [htop₁, f.eval_top, cliqueNum_top]
      have hcard₂ : Nat.card V₂ < n := by
        have := Fintype.ofFinite W
        have := Fintype.ofFinite V₂
        have hsub : Finset.univ.image (Subtype.val : V₂ → W) ⊂ Finset.univ :=
          (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
            ⟨s, Finset.mem_univ s, by simp [V₂]⟩
        simpa [← hcard, Nat.card_eq_fintype_card,
          Finset.card_image_of_injective _ Subtype.val_injective] using Finset.card_lt_card hsub
      have heval₂ : f.eval (H.induce V₂) = (H.induce V₂).cliqueNum :=
        ih (Nat.card V₂) hcard₂ (H.induce V₂) rfl (hH.induce V₂)
      have : Finite ↑(V₁ ∩ V₂) := Subtype.finite
      let eIso := isoCliqueSumOfSep hcov hcl_inter hedg
      rw [← eIso.eval_inducedSubgraphSFunction_eq f, f.eval_cliqueSum, heval₁, heval₂,
        ← cliqueNum_cliqueSum, cliqueNum_congr eIso]
    · have : IsEmpty W := not_nonempty_iff.mp hne
      rw [f.eval_of_isEmpty, cliqueNum_of_isEmpty]

/-- Every minor-monotone `HalinSFunction` restricts to an `InducedSubgraphSFunction`, since every
induced subgraph embedding exhibits a graph minor. -/
def HalinSFunction.toInducedSubgraphSFunction (f : HalinSFunction) : InducedSubgraphSFunction where
  onFin := f.onFin
  onFin_zero := f.onFin_zero
  mono_embedding h := h.elim fun e ↦ f.mono_isMinor e.isMinor
  onFin_apex := f.onFin_apex
  onFin_cliqueSum := f.onFin_cliqueSum

@[simp]
theorem HalinSFunction.toInducedSubgraphSFunction_onFin (f : HalinSFunction) (n : ℕ)
    (G : SimpleGraph (Fin n)) : f.toInducedSubgraphSFunction.onFin n G = f.onFin n G := by
  rfl

@[simp]
theorem HalinSFunction.toInducedSubgraphSFunction_eval (f : HalinSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    f.toInducedSubgraphSFunction.eval G = f.eval G := by
  rw [InducedSubgraphSFunction.eval_def, HalinSFunction.eval_def,
    toInducedSubgraphSFunction_onFin]

private lemma cliqueNum_le_of_emb {W V : Type*} [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ↪g G) : H.cliqueNum ≤ G.cliqueNum := by
  have : Finite W := Finite.of_injective e e.injective
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  have hcl : G.IsClique ((s.map e.toEmbedding : Finset V) : Set V) := by
    intro a ha b hb hne
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact e.map_adj_iff.mpr (hs.isClique hx hy fun h ↦ hne (congrArg e h))
  simpa [hs.card_eq] using hcl.card_le_cliqueNum

/-- The **clique number** $\omega(G)$, bundled as an `InducedSubgraphSFunction`. -/
noncomputable def cliqueNumInducedSFunction : InducedSubgraphSFunction :=
  InducedSubgraphSFunction.ofPolymorphic (@fun _ _ G ↦ G.cliqueNum)
    (fun G ↦ G.cliqueNum_of_isEmpty)
    (fun e ↦ cliqueNum_le_of_emb e)
    (fun G ↦ cliqueNum_apex G)
    (fun g₁ g₂ ↦ cliqueNum_cliqueSum g₁ g₂)

@[simp]
theorem cliqueNumInducedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueNumInducedSFunction.onFin n G = G.cliqueNum := by
  rfl

@[simp]
theorem cliqueNumInducedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    cliqueNumInducedSFunction.eval G = G.cliqueNum := by
  rw [InducedSubgraphSFunction.eval_def, cliqueNumInducedSFunction_onFin]
  exact (cliqueNum_congr (Iso.map (Finite.equivFin V) G)).symm

/-- The **Hadwiger number** $\eta(G)$ viewed as an `InducedSubgraphSFunction`. -/
noncomputable def hadwigerInducedSFunction : InducedSubgraphSFunction :=
  hadwigerSFunction.toInducedSubgraphSFunction

@[simp]
theorem hadwigerInducedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    hadwigerInducedSFunction.onFin n G = G.hadwigerNum := by
  rw [hadwigerInducedSFunction, HalinSFunction.toInducedSubgraphSFunction_onFin,
    hadwigerSFunction_onFin]

@[simp]
theorem hadwigerInducedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    hadwigerInducedSFunction.eval G = G.hadwigerNum := by
  rw [hadwigerInducedSFunction, HalinSFunction.toInducedSubgraphSFunction_eval,
    hadwigerSFunction_eval]

/-- The **bag-width** $\Delta(G)$ (`treewidth + 1` on nonempty graphs, `0` on empty graphs) viewed
as an `InducedSubgraphSFunction`. -/
noncomputable def bagWidthInducedSFunction : InducedSubgraphSFunction :=
  treewidthSFunction.toInducedSubgraphSFunction

@[simp]
theorem bagWidthInducedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    bagWidthInducedSFunction.onFin n G = G.bagWidth := by
  rw [bagWidthInducedSFunction, HalinSFunction.toInducedSubgraphSFunction_onFin,
    treewidthSFunction_onFin]

@[simp]
theorem bagWidthInducedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    bagWidthInducedSFunction.eval G = G.bagWidth := by
  rw [bagWidthInducedSFunction, HalinSFunction.toInducedSubgraphSFunction_eval,
    treewidthSFunction_eval]

end InducedDefsAndProducers

/-! ### 2. Clique-prime graphs and separating-clique decomposition -/

section CliquePrimeDecomposition

/-- A simple graph `P` is **clique-prime** (admits no proper separating clique) if every vertex
cover `U₁ ∪ U₂ = Set.univ` whose overlap `U₁ ∩ U₂` is a clique in `P` and across which every edge
of `P` lies inside `U₁` or `U₂` satisfies `U₁ = Set.univ ∨ U₂ = Set.univ`. -/
def IsCliquePrime {V : Type*} (P : SimpleGraph V) : Prop :=
  ∀ ⦃U₁ U₂ : Set V⦄, U₁ ∪ U₂ = Set.univ → P.IsClique (U₁ ∩ U₂) →
    (∀ ⦃x y : V⦄, P.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂)) →
    U₁ = Set.univ ∨ U₂ = Set.univ

/-- Definitional expansion of `SimpleGraph.IsCliquePrime`. -/
lemma isCliquePrime_def {V : Type*} (P : SimpleGraph V) :
    IsCliquePrime P =
      (∀ ⦃U₁ U₂ : Set V⦄, U₁ ∪ U₂ = Set.univ → P.IsClique (U₁ ∩ U₂) →
        (∀ ⦃x y : V⦄, P.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂)) →
        U₁ = Set.univ ∨ U₂ = Set.univ) := by
  rfl

/-- Characterization of `SimpleGraph.IsCliquePrime` via absence of proper clique separations. -/
theorem isCliquePrime_iff {V : Type*} {P : SimpleGraph V} :
    IsCliquePrime P ↔
      ∀ ⦃U₁ U₂ : Set V⦄, U₁ ∪ U₂ = Set.univ → P.IsClique (U₁ ∩ U₂) →
        (∀ ⦃x y : V⦄, P.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂)) →
        U₁ = Set.univ ∨ U₂ = Set.univ := by
  rfl

private lemma isCliquePrime_of_iso {V W : Type*} {P : SimpleGraph V} {Q : SimpleGraph W}
    (e : P ≃g Q) (hP : IsCliquePrime P) : IsCliquePrime Q := by
  intro U₁ U₂ hcov hcl hedg
  have hcov' : e ⁻¹' U₁ ∪ e ⁻¹' U₂ = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ Set.eq_univ_iff_forall.mp hcov (e v)
  have hcl' : P.IsClique (e ⁻¹' U₁ ∩ e ⁻¹' U₂) :=
    fun u hu v hv huv ↦ e.map_adj_iff.mp (hcl hu hv (e.injective.ne huv))
  have hedg' : ∀ ⦃x y : V⦄, P.Adj x y →
      (x ∈ e ⁻¹' U₁ ∧ y ∈ e ⁻¹' U₁) ∨ (x ∈ e ⁻¹' U₂ ∧ y ∈ e ⁻¹' U₂) :=
    fun _ _ hadj ↦ hedg (e.map_adj_iff.mpr hadj)
  rcases hP hcov' hcl' hedg' with h₁ | h₂
  · exact Or.inl (Set.eq_univ_of_forall fun w ↦ by
      simpa using Set.eq_univ_iff_forall.mp h₁ (e.symm w))
  · exact Or.inr (Set.eq_univ_of_forall fun w ↦ by
      simpa using Set.eq_univ_iff_forall.mp h₂ (e.symm w))

/-- Graph isomorphisms preserve `SimpleGraph.IsCliquePrime`. -/
theorem Iso.isCliquePrime_iff {V W : Type*} {P : SimpleGraph V} {Q : SimpleGraph W}
    (e : P ≃g Q) : IsCliquePrime P ↔ IsCliquePrime Q :=
  ⟨isCliquePrime_of_iso e, isCliquePrime_of_iso e.symm⟩

/-- Every graph on an empty vertex type is clique-prime. -/
theorem isCliquePrime_of_isEmpty {V : Type*} [IsEmpty V] (P : SimpleGraph V) :
    IsCliquePrime P :=
  fun _ _ _ _ _ ↦ Or.inl (Set.eq_univ_of_forall isEmptyElim)

/-- Every complete graph `completeGraph V` is clique-prime. -/
theorem isCliquePrime_completeGraph (V : Type*) : IsCliquePrime (completeGraph V) := by
  intro U₁ U₂ hcov _ hedg
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx₁⟩ := Classical.not_forall.mp (hnot.1 ∘ Set.eq_univ_of_forall)
  obtain ⟨y, hy₂⟩ := Classical.not_forall.mp (hnot.2 ∘ Set.eq_univ_of_forall)
  have hx₂ : x ∈ U₂ := (Set.eq_univ_iff_forall.mp hcov x).resolve_left hx₁
  have hxy : x ≠ y := fun h ↦ hy₂ (h ▸ hx₂)
  rcases hedg hxy with ⟨hx, _⟩ | ⟨_, hy⟩
  · exact hx₁ hx
  · exact hy₂ hy

/-- The `4`-cycle `cycleGraph 4` is clique-prime. -/
theorem isCliquePrime_cycleGraph_four : IsCliquePrime (cycleGraph 4) := by
  intro U₁ U₂ hcov hcl hedg
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx₁⟩ := Classical.not_forall.mp (hnot.1 ∘ Set.eq_univ_of_forall)
  obtain ⟨y, hy₂⟩ := Classical.not_forall.mp (hnot.2 ∘ Set.eq_univ_of_forall)
  have hx₂ : x ∈ U₂ := (Set.eq_univ_iff_forall.mp hcov x).resolve_left hx₁
  have hxy : x ≠ y := fun h ↦ hy₂ (h ▸ hx₂)
  have hnadj : ¬ (cycleGraph 4).Adj x y := fun hadj ↦
    (hedg hadj).elim (fun h ↦ hx₁ h.1) (fun h ↦ hy₂ h.2)
  have h4 : ∀ u v : Fin 4, u ≠ v → ¬ (cycleGraph 4).Adj u v →
      ∃ a b : Fin 4, a ≠ b ∧ ¬ (cycleGraph 4).Adj a b ∧
        (cycleGraph 4).Adj a u ∧ (cycleGraph 4).Adj a v ∧
        (cycleGraph 4).Adj b u ∧ (cycleGraph 4).Adj b v := by decide
  obtain ⟨a, b, hab, hnab, hax, hay, hbx, hby⟩ := h4 x y hxy hnadj
  have ha₁ : a ∈ U₁ := (hedg hay).elim (fun h ↦ h.1) (fun h ↦ (hy₂ h.2).elim)
  have ha₂ : a ∈ U₂ := (hedg hax).elim (fun h ↦ (hx₁ h.2).elim) (fun h ↦ h.1)
  have hb₁ : b ∈ U₁ := (hedg hby).elim (fun h ↦ h.1) (fun h ↦ (hy₂ h.2).elim)
  have hb₂ : b ∈ U₂ := (hedg hbx).elim (fun h ↦ (hx₁ h.2).elim) (fun h ↦ h.1)
  exact hnab (hcl ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ hab)

private def apexExtendSet {V : Type*} (U : Set V) : Set (V ⊕ Fin 1) :=
  {x : V ⊕ Fin 1 | match x with | .inl v => v ∈ U | .inr _ => True}

/-- Adjoining a universal apex vertex preserves and reflects clique-primality:
`IsCliquePrime (P.join (completeGraph (Fin 1))) ↔ IsCliquePrime P`. -/
theorem isCliquePrime_join_completeGraph_fin1_iff {V : Type*} {P : SimpleGraph V} :
    IsCliquePrime (P.join (completeGraph (Fin 1))) ↔ IsCliquePrime P := by
  refine ⟨fun hP' W₁ W₂ hcov hcl hedg ↦ ?_, fun hP U₁ U₂ hcov hcl hedg ↦ ?_⟩
  · let U₁ := apexExtendSet W₁
    let U₂ := apexExtendSet W₂
    have hcov' : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun
      | .inl v => Set.eq_univ_iff_forall.mp hcov v
      | .inr _ => Or.inl trivial
    have hcl' : (P.join (completeGraph (Fin 1))).IsClique (U₁ ∩ U₂) := by
      rintro (u | z₁) hu (v | z₂) hv hne
      · exact join_adj_inl.mpr (hcl hu hv fun h ↦ hne (congrArg Sum.inl h))
      · exact join_adj_inl_inr u z₂
      · exact join_adj_inr_inl z₁ v
      · exact (hne (congrArg Sum.inr (Subsingleton.elim z₁ z₂))).elim
    have hedg' : ∀ ⦃x y : V ⊕ Fin 1⦄, (P.join (completeGraph (Fin 1))).Adj x y →
        (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂) := by
      rintro (u | z₁) (v | z₂) hadj
      · exact hedg (join_adj_inl.mp hadj)
      · exact (Set.eq_univ_iff_forall.mp hcov u).elim
          (fun hu ↦ Or.inl ⟨hu, trivial⟩) (fun hu ↦ Or.inr ⟨hu, trivial⟩)
      · exact (Set.eq_univ_iff_forall.mp hcov v).elim
          (fun hv ↦ Or.inl ⟨trivial, hv⟩) (fun hv ↦ Or.inr ⟨trivial, hv⟩)
      · exact (hadj.ne (congrArg Sum.inr (Subsingleton.elim z₁ z₂))).elim
    rcases hP' hcov' hcl' hedg' with h₁ | h₂
    · exact Or.inl (Set.eq_univ_of_forall fun v ↦ Set.eq_univ_iff_forall.mp h₁ (Sum.inl v))
    · exact Or.inr (Set.eq_univ_of_forall fun v ↦ Set.eq_univ_iff_forall.mp h₂ (Sum.inl v))
  · by_cases hr₁ : Sum.inr (0 : Fin 1) ∈ U₁
    · by_cases hr₂ : Sum.inr (0 : Fin 1) ∈ U₂
      · have hcov₀ : Sum.inl ⁻¹' U₁ ∪ Sum.inl ⁻¹' U₂ = Set.univ :=
          Set.eq_univ_of_forall fun v ↦ Set.eq_univ_iff_forall.mp hcov (Sum.inl v)
        have hcl₀ : P.IsClique (Sum.inl ⁻¹' U₁ ∩ Sum.inl ⁻¹' U₂) :=
          fun u hu v hv huv ↦ join_adj_inl.mp (hcl hu hv (Sum.inl_injective.ne huv))
        have hedg₀ : ∀ ⦃u v : V⦄, P.Adj u v →
            (u ∈ Sum.inl ⁻¹' U₁ ∧ v ∈ Sum.inl ⁻¹' U₁) ∨
              (u ∈ Sum.inl ⁻¹' U₂ ∧ v ∈ Sum.inl ⁻¹' U₂) :=
          fun _ _ hadj ↦ hedg (join_adj_inl.mpr hadj)
        rcases hP hcov₀ hcl₀ hedg₀ with h₁ | h₂
        · exact Or.inl (Set.eq_univ_of_forall fun
            | .inl v => Set.eq_univ_iff_forall.mp h₁ v
            | .inr w => Subsingleton.elim w 0 ▸ hr₁)
        · exact Or.inr (Set.eq_univ_of_forall fun
            | .inl v => Set.eq_univ_iff_forall.mp h₂ v
            | .inr w => Subsingleton.elim w 0 ▸ hr₂)
      · exact Or.inl (Set.eq_univ_of_forall fun
          | .inl v => (hedg (join_adj_inl_inr v 0)).elim (fun h ↦ h.1) (fun h ↦ (hr₂ h.2).elim)
          | .inr w => Subsingleton.elim w 0 ▸ hr₁)
    · have hr₂ : Sum.inr (0 : Fin 1) ∈ U₂ :=
        (Set.eq_univ_iff_forall.mp hcov (Sum.inr 0)).resolve_left hr₁
      exact Or.inr (Set.eq_univ_of_forall fun
        | .inl v => (hedg (join_adj_inl_inr v 0)).elim (fun h ↦ (hr₁ h.2).elim) (fun h ↦ h.1)
        | .inr w => Subsingleton.elim w 0 ▸ hr₂)

/-- Every induced embedding of a clique-prime graph `P` into `cliqueSum g₁ g₂` factors as an
induced embedding into `G₁` or into `G₂`. -/
theorem IsCliquePrime.nonempty_embedding_of_cliqueSum {W U V₁ V₂ : Type*}
    {P : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hP : IsCliquePrime P) (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    (e : P ↪g cliqueSum g₁ g₂) : Nonempty (P ↪g G₁) ∨ Nonempty (P ↪g G₂) := by
  classical
  let U₁ : Set W := e ⁻¹' Set.range (amalgInl g₁ g₂)
  let U₂ : Set W := e ⁻¹' Set.range (amalgInr g₁ g₂)
  have hcov : U₁ ∪ U₂ = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ exists_amalgInl_or_amalgInr (e w)
  have hcl : P.IsClique (U₁ ∩ U₂) := by
    intro a ha b hb hab
    have haS : e a ∈ hSumSep g₁ g₂ := (hSumSep_eq_range_inter_range g₁ g₂).symm ▸ ha
    have hbS : e b ∈ hSumSep g₁ g₂ := (hSumSep_eq_range_inter_range g₁ g₂).symm ▸ hb
    exact e.map_adj_iff.mp (isClique_hSumSep_cliqueSum g₁ g₂ haS hbS (e.injective.ne hab))
  have hedg : ∀ ⦃a b : W⦄, P.Adj a b → (a ∈ U₁ ∧ b ∈ U₁) ∨ (a ∈ U₂ ∧ b ∈ U₂) := by
    intro a b hadj
    rcases hSum_adj_iff.mp (e.map_adj_iff.mpr hadj) with
      ⟨x₁, x₂, _, hx₁, hx₂⟩ | ⟨y₁, y₂, _, hy₁, hy₂⟩
    · exact Or.inl ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    · exact Or.inr ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
  rcases hP hcov hcl hedg with h₁ | h₂
  · have hall : ∀ w : W, ∃ x : V₁, amalgInl g₁ g₂ x = e w :=
      fun w ↦ Set.eq_univ_iff_forall.mp h₁ w
    let fL : W → V₁ := fun w ↦ (hall w).choose
    have hfL : ∀ w : W, amalgInl g₁ g₂ (fL w) = e w := fun w ↦ (hall w).choose_spec
    refine Or.inl ⟨{ toFun := fL, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro a b hab
      exact e.injective (((hfL a).symm.trans (congrArg (amalgInl g₁ g₂) hab)).trans (hfL b))
    · intro a b
      change G₁.Adj (fL a) (fL b) ↔ P.Adj a b
      rw [← (cliqueSumInlEmbedding g₁ g₂).map_adj_iff, cliqueSumInlEmbedding_apply,
        cliqueSumInlEmbedding_apply, hfL a, hfL b, e.map_adj_iff]
  · have hall : ∀ w : W, ∃ y : V₂, amalgInr g₁ g₂ y = e w :=
      fun w ↦ Set.eq_univ_iff_forall.mp h₂ w
    let fR : W → V₂ := fun w ↦ (hall w).choose
    have hfR : ∀ w : W, amalgInr g₁ g₂ (fR w) = e w := fun w ↦ (hall w).choose_spec
    refine Or.inr ⟨{ toFun := fR, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro a b hab
      exact e.injective (((hfR a).symm.trans (congrArg (amalgInr g₁ g₂) hab)).trans (hfR b))
    · intro a b
      change G₂.Adj (fR a) (fR b) ↔ P.Adj a b
      rw [← (cliqueSumInrEmbedding g₁ g₂).map_adj_iff, cliqueSumInrEmbedding_apply,
        cliqueSumInrEmbedding_apply, hfR a, hfR b, e.map_adj_iff]

private def isoInduceUniv {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

private noncomputable def isoInduceImage {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ↪g G) (U : Set W) : H.induce U ≃g G.induce (e '' U) where
  toEquiv := Equiv.Set.image e U e.injective
  map_rel_iff' := by simp [e.map_adj_iff]

private def primeSubsets {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {U : Set V | IsCliquePrime (G.induce U)}

private lemma primeSubsets_nonempty {V : Type*} (G : SimpleGraph V) :
    (primeSubsets G).Nonempty :=
  ⟨∅, isCliquePrime_of_isEmpty (G.induce ∅)⟩

private lemma natCard_lt_of_ne_univ {V : Type*} [Finite V] {U : Set V} (hU : U ≠ Set.univ) :
    Nat.card U < Nat.card V := by
  classical
  obtain ⟨x, hx⟩ := Classical.not_forall.mp (hU ∘ Set.eq_univ_of_forall)
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  have hsub : Finset.univ.image (Subtype.val : U → V) ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨x, Finset.mem_univ x, by simp [hx]⟩
  simpa [Nat.card_eq_fintype_card,
    Finset.card_image_of_injective _ Subtype.val_injective] using Finset.card_lt_card hsub

/-- For every `InducedSubgraphSFunction` `f` and finite simple graph `G`, there exists `U : Set V`
such that `G.induce U` is clique-prime and `f.eval (G.induce U) = f.eval G`. -/
theorem InducedSubgraphSFunction.exists_isCliquePrime_induce_eval_eq
    (f : InducedSubgraphSFunction) {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ U : Set V, IsCliquePrime (G.induce U) ∧ f.eval (G.induce U) = f.eval G := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n →
        ∃ U : Set W, IsCliquePrime (H.induce U) ∧ f.eval (H.induce U) = f.eval H from
    this (Nat.card V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard
    by_cases hprime : IsCliquePrime H
    · exact ⟨Set.univ, (isoInduceUniv H).isCliquePrime_iff.mpr hprime,
        (isoInduceUniv H).eval_inducedSubgraphSFunction_eq f⟩
    · simp only [IsCliquePrime, not_forall] at hprime
      obtain ⟨U₁, U₂, hcov, hcl, hedg, hnot⟩ := hprime
      push Not at hnot
      have : Finite ↑(U₁ ∩ U₂) := Subtype.finite
      let eIso := isoCliqueSumOfSep hcov hcl hedg
      have hsum : f.eval H = max (f.eval (H.induce U₁)) (f.eval (H.induce U₂)) := by
        rw [← eIso.eval_inducedSubgraphSFunction_eq f, f.eval_cliqueSum]
      rcases max_choice (f.eval (H.induce U₁)) (f.eval (H.induce U₂)) with hmax | hmax
      · obtain ⟨T, hTprime, hTeval⟩ :=
          ih (Nat.card U₁) (hcard ▸ natCard_lt_of_ne_univ hnot.1) (H.induce U₁) rfl
        let emb₁ : H.induce U₁ ↪g H := Embedding.induce U₁
        refine ⟨emb₁ '' T, (isoInduceImage emb₁ T).isCliquePrime_iff.mp hTprime, ?_⟩
        rw [← (isoInduceImage emb₁ T).eval_inducedSubgraphSFunction_eq f, hTeval, hsum, hmax]
      · obtain ⟨T, hTprime, hTeval⟩ :=
          ih (Nat.card U₂) (hcard ▸ natCard_lt_of_ne_univ hnot.2) (H.induce U₂) rfl
        let emb₂ : H.induce U₂ ↪g H := Embedding.induce U₂
        refine ⟨emb₂ '' T, (isoInduceImage emb₂ T).isCliquePrime_iff.mp hTprime, ?_⟩
        rw [← (isoInduceImage emb₂ T).eval_inducedSubgraphSFunction_eq f, hTeval, hsum, hmax]

/-- **Separating-Clique Evaluation Formula**: every `InducedSubgraphSFunction` evaluates any finite
simple graph `G` to the supremum of its values across all clique-prime induced subgraphs of `G`. -/
theorem InducedSubgraphSFunction.eval_eq_sSup_isCliquePrime (f : InducedSubgraphSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    f.eval G =
      sSup ((fun U : Set V ↦ f.eval (G.induce U)) '' {U | IsCliquePrime (G.induce U)}) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, heq⟩ := f.exists_isCliquePrime_induce_eval_eq G
    rw [← heq]
    exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hU)
  · refine csSup_le ((primeSubsets_nonempty G).image _) ?_
    rintro _ ⟨U, _, rfl⟩
    exact f.eval_mono_embedding (Embedding.induce U)

end CliquePrimeDecomposition

/-! ### 3. Prime-kernel generator -/

section PrimeKernel

private def isoInduceApexOfMem {V : Type*} (G : SimpleGraph V) {U' : Set (V ⊕ Fin 1)}
    (hr : Sum.inr (0 : Fin 1) ∈ U') :
    (G.induce (Sum.inl ⁻¹' U')).join (completeGraph (Fin 1)) ≃g
      (G.join (completeGraph (Fin 1))).induce U' where
  toEquiv :=
    { toFun := fun
        | .inl u => ⟨.inl u.1, u.2⟩
        | .inr w => ⟨.inr w, Subsingleton.elim w 0 ▸ hr⟩
      invFun := fun ⟨z, hz⟩ ↦
        match z, hz with
        | .inl v, hv => .inl ⟨v, hv⟩
        | .inr w, _ => .inr w
      left_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl
      right_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, _⟩ => rfl }
  map_rel_iff' {a b} :=
    match a, b with
    | .inl _, .inl _ => by simp
    | .inl _, .inr _ => by simp [join_adj_inl_inr]
    | .inr _, .inl _ => by simp [join_adj_inr_inl]
    | .inr w, .inr z => by simp [Subsingleton.elim w z]

private def isoInduceAvoidApex {V : Type*} (G : SimpleGraph V) {U' : Set (V ⊕ Fin 1)}
    (hnot : Sum.inr (0 : Fin 1) ∉ U') :
    G.induce (Sum.inl ⁻¹' U') ≃g (G.join (completeGraph (Fin 1))).induce U' where
  toEquiv :=
    { toFun := fun u ↦ ⟨.inl u.1, u.2⟩
      invFun := fun ⟨z, hz⟩ ↦
        match z, hz with
        | .inl v, hv => ⟨v, hv⟩
        | .inr w, hw => (hnot (Subsingleton.elim w 0 ▸ hw)).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr w, hw⟩ => (hnot (Subsingleton.elim w 0 ▸ hw)).elim }
  map_rel_iff' := by simp

private noncomputable def primeKernelSup (K : ∀ {W : Type}, [Finite W] → SimpleGraph W → ℕ)
    {V : Type} [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup ((fun U : Set V ↦ K (G.induce U)) '' primeSubsets G)

private lemma le_primeKernelSup {K : ∀ {W : Type}, [Finite W] → SimpleGraph W → ℕ}
    {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V} (hU : U ∈ primeSubsets G) :
    K (G.induce U) ≤ primeKernelSup K G :=
  le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem (fun T : Set V ↦ K (G.induce T)) hU)

private lemma primeKernelSup_mono_emb {K : ∀ {W : Type}, [Finite W] → SimpleGraph W → ℕ}
    (h_iso : ∀ {W V : Type} [Finite W] [Finite V] {P : SimpleGraph W} {Q : SimpleGraph V},
      (P ≃g Q) → K P = K Q)
    {W V : Type} [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V} (e : H ↪g G) :
    primeKernelSup K H ≤ primeKernelSup K G := by
  refine csSup_le ((primeSubsets_nonempty H).image _) ?_
  rintro _ ⟨U, hU, rfl⟩
  dsimp only
  rw [h_iso (isoInduceImage e U)]
  exact le_primeKernelSup ((isoInduceImage e U).isCliquePrime_iff.mp hU)

/-- **Prime-Kernel Generator**: any isomorphism-invariant finite graph invariant `K` vanishing on
empty vertex types and incrementing by `1` under adjoining a universal apex vertex generates an
`InducedSubgraphSFunction` by taking the maximum of `K` across clique-prime induced subgraphs. -/
noncomputable def InducedSubgraphSFunction.ofPrimeKernel
    (K : ∀ {W : Type}, [Finite W] → SimpleGraph W → ℕ)
    (h_empty : ∀ {W : Type} [Finite W] [IsEmpty W] (P : SimpleGraph W), K P = 0)
    (h_iso : ∀ {W V : Type} [Finite W] [Finite V] {P : SimpleGraph W} {Q : SimpleGraph V},
      (P ≃g Q) → K P = K Q)
    (h_apex : ∀ {W : Type} [Finite W] (P : SimpleGraph W),
      K (P.join (completeGraph (Fin 1))) = 1 + K P) : InducedSubgraphSFunction :=
  InducedSubgraphSFunction.ofPolymorphic (@fun _ _ G ↦ primeKernelSup K G)
    (fun G ↦ by
      refine Nat.eq_zero_of_le_zero (csSup_le ((primeSubsets_nonempty G).image _) ?_)
      rintro _ ⟨U, _, rfl⟩
      exact (h_empty (G.induce U)).le)
    (fun e ↦ primeKernelSup_mono_emb h_iso e)
    (fun {V} _ G ↦ by
      set G' := G.join (completeGraph (Fin 1))
      refine le_antisymm ?_ ?_
      · refine csSup_le ((primeSubsets_nonempty G').image _) ?_
        rintro _ ⟨U', hU', rfl⟩
        dsimp only
        by_cases hr : Sum.inr (0 : Fin 1) ∈ U'
        · have eIso := isoInduceApexOfMem G hr
          have hU : Sum.inl ⁻¹' U' ∈ primeSubsets G :=
            isCliquePrime_join_completeGraph_fin1_iff.mp (eIso.isCliquePrime_iff.mpr hU')
          rw [← h_iso eIso, h_apex]
          exact Nat.add_le_add_left (le_primeKernelSup hU) 1
        · have eIso := isoInduceAvoidApex G hr
          have hU : Sum.inl ⁻¹' U' ∈ primeSubsets G := eIso.isCliquePrime_iff.mpr hU'
          rw [← h_iso eIso]
          exact (le_primeKernelSup hU).trans (Nat.le_add_left _ 1)
      · obtain ⟨U, hU, hU_eq⟩ :=
          (Set.mem_image _ _ _).mp
            (Nat.sSup_mem ((primeSubsets_nonempty G).image _) (Set.toFinite _).bddAbove)
        let U' := apexExtendSet U
        have eIso := isoInduceApexOfMem G (U' := U') trivial
        have hpre : Sum.inl ⁻¹' U' = U := rfl
        have hU' : U' ∈ primeSubsets G' :=
          eIso.isCliquePrime_iff.mp (isCliquePrime_join_completeGraph_fin1_iff.mpr (hpre ▸ hU))
        change 1 + sSup ((fun T : Set V ↦ K (G.induce T)) '' primeSubsets G) ≤ primeKernelSup K G'
        rw [← hU_eq, ← h_apex (G.induce U), ← hpre, h_iso eIso]
        exact le_primeKernelSup hU')
    (fun g₁ g₂ ↦ by
      refine le_antisymm ?_
        (max_le (primeKernelSup_mono_emb h_iso (cliqueSumInlEmbedding g₁ g₂))
          (primeKernelSup_mono_emb h_iso (cliqueSumInrEmbedding g₁ g₂)))
      refine csSup_le ((primeSubsets_nonempty _).image _) ?_
      rintro _ ⟨U, hU, rfl⟩
      dsimp only
      rcases hU.nonempty_embedding_of_cliqueSum g₁ g₂ (Embedding.induce U) with h₁ | h₂
      · obtain ⟨e₁⟩ := h₁
        have hIso : (cliqueSum g₁ g₂).induce U ≃g _ :=
          (isoInduceUniv ((cliqueSum g₁ g₂).induce U)).symm.trans (isoInduceImage e₁ Set.univ)
        rw [h_iso hIso]
        exact (le_primeKernelSup (hIso.isCliquePrime_iff.mp hU)).trans (le_max_left _ _)
      · obtain ⟨e₂⟩ := h₂
        have hIso : (cliqueSum g₁ g₂).induce U ≃g _ :=
          (isoInduceUniv ((cliqueSum g₁ g₂).induce U)).symm.trans (isoInduceImage e₂ Set.univ)
        rw [h_iso hIso]
        exact (le_primeKernelSup (hIso.isCliquePrime_iff.mp hU)).trans (le_max_right _ _))

/-- Polymorphic evaluation formula for `InducedSubgraphSFunction.ofPrimeKernel` across all finite
simple graphs. -/
theorem InducedSubgraphSFunction.ofPrimeKernel_eval
    (K : ∀ {W : Type}, [Finite W] → SimpleGraph W → ℕ)
    (h_empty h_iso h_apex) {V : Type*} [Finite V] (G : SimpleGraph V) :
    (ofPrimeKernel K h_empty h_iso h_apex).eval G =
      sSup ((fun U : Set V ↦ K ((G.induce U).map (Finite.equivFin U))) ''
        {U : Set V | IsCliquePrime (G.induce U)}) := by
  rw [eval_def]
  change primeKernelSup K (G.map (Finite.equivFin V)) = _
  let e := Iso.map (Finite.equivFin V) G
  refine le_antisymm
    (csSup_le ((primeSubsets_nonempty _).image _) ?_)
    (csSup_le ((primeSubsets_nonempty G).image _) ?_)
  · rintro _ ⟨T, hT, rfl⟩
    dsimp only
    let U : Set V := e.symm '' T
    have eUT : (G.map (Finite.equivFin V)).induce T ≃g G.induce U :=
      isoInduceImage e.symm.toEmbedding T
    have hU : U ∈ {S : Set V | IsCliquePrime (G.induce S)} := eUT.isCliquePrime_iff.mp hT
    have eFin : (G.map (Finite.equivFin V)).induce T ≃g
        (G.induce U).map (Finite.equivFin U) :=
      eUT.trans (Iso.map (Finite.equivFin U) (G.induce U))
    rw [h_iso eFin]
    exact le_csSup (Set.toFinite _).bddAbove
      (Set.mem_image_of_mem (fun S : Set V ↦ K ((G.induce S).map (Finite.equivFin S))) hU)
  · rintro _ ⟨U, hU, rfl⟩
    dsimp only
    let T : Set (Fin (Nat.card V)) := e '' U
    have eTU : G.induce U ≃g (G.map (Finite.equivFin V)).induce T :=
      isoInduceImage e.toEmbedding U
    have hT : T ∈ primeSubsets (G.map (Finite.equivFin V)) := eTU.isCliquePrime_iff.mp hU
    have eFin : (G.induce U).map (Finite.equivFin U) ≃g
        (G.map (Finite.equivFin V)).induce T :=
      (Iso.map (Finite.equivFin U) (G.induce U)).symm.trans eTU
    rw [h_iso eFin]
    exact le_primeKernelSup hT

end PrimeKernel

end SimpleGraph
