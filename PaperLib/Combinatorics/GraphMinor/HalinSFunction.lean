module

public import PaperLib.Combinatorics.GraphMinor.CliqueSum
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Order.CompleteBooleanAlgebra

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.Kneser
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Halin Graph S-Functions, Extremal Width Invariants, and Complete Lattice Theory

This module develops R. Halin's axiomatic theory of **graph S-functions** for finite undirected
simple graphs on canonical `SimpleGraph` carriers:

1. **Bundled S-functions and polymorphic evaluation (`SimpleGraph.HalinSFunction`,
   `SimpleGraph.HalinSFunction.eval`)**: canonical representation on `SimpleGraph (Fin n)` subject
   to vanishing on the empty graph (**H1**), minor isotonicity (**H2**), unit apex increment
   (**H3**), and clique-sum `max` distributivity (**H4**), extended to arbitrary `[Finite V]` with
   `f.eval (completeGraph V) = Nat.card V` and `f.eval G ≤ Nat.card V` under standard Lean axioms.
2. **Hadwiger number (`SimpleGraph.hadwigerNum`, `SimpleGraph.hadwigerSFunction`)**: verification
   of **H1**–**H4** via clique-boundary minor-model restriction and proof that `hadwigerSFunction`
   is a lower bound for every `HalinSFunction` under standard Lean axioms.
3. **Chordal uniqueness and bag-width (`SimpleGraph.IsChordal.eval_halinSFunction_eq_cliqueNum`,
   `SimpleGraph.bagWidth`, `SimpleGraph.treewidthSFunction`)**: proof via simplicial elimination
   and clique-sum gluing that every Halin S-function evaluates any finite chordal graph `G` to
   `G.cliqueNum`, verification of **H1**–**H4** for `G.bagWidth`, and proof that
   `treewidthSFunction` bounds every `HalinSFunction` above under standard Lean axioms.
4. **Complete lattice (`SimpleGraph.instCompleteLatticeHalinSFunction`)**: pointwise order,
   nonempty supremum attainment (`SimpleGraph.HalinSFunction.sSupOfNonempty`), and a
   `CompleteLattice` with `⊥ = hadwigerSFunction` and `⊤ = treewidthSFunction` under standard Lean
   axioms.
5. **Sharpness and strict separation**: under standard Lean axioms, `cliqueNum` satisfies **H1**,
   **H3**, **H4** yet fails **H2** on $K_3 \preceq C_4$; `Nat.card` satisfies **H1**–**H3** yet
   fails **H4** on $K_2 \oplus_{K_1} K_2$; and the octahedron $C_4 \star \overline{K}_2$ has
   `hadwigerNum = 4 < 5 = bagWidth`, giving `hadwigerSFunction < treewidthSFunction`. (Under minor
   isotonicity **H2**, `HalinSFunction` is not distributive; see `HalinNonDistrib` for the
   counterexample and `HalinSubgraphLattice` for bounded induced-subgraph S-functions.)

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186, Sections 1–4
  (Satz 1–Satz 4).
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017, §§12.3–
  12.4.

## Main declarations

* `SimpleGraph.HalinSFunction`, `SimpleGraph.HalinSFunction.eval`, `SimpleGraph.Iso.eval_eq`,
  `SimpleGraph.HalinSFunction.eval_of_isEmpty`, `SimpleGraph.HalinSFunction.eval_mono_isMinor`,
  `SimpleGraph.HalinSFunction.eval_apex`, `SimpleGraph.HalinSFunction.eval_cliqueSum`,
  `SimpleGraph.HalinSFunction.ofPolymorphic`, `SimpleGraph.HalinSFunction.eval_completeGraph`,
  `SimpleGraph.HalinSFunction.eval_le_natCard`.
* `SimpleGraph.hadwigerNum`, `SimpleGraph.hasCliqueMinor_hadwigerNum`,
  `SimpleGraph.le_hadwigerNum_iff`, `SimpleGraph.IsMinor.hadwigerNum_le`,
  `SimpleGraph.hadwigerNum_apex`, `SimpleGraph.hadwigerNum_cliqueSum`,
  `SimpleGraph.hadwigerSFunction`, `SimpleGraph.hadwigerNum_le_eval`.
* `SimpleGraph.IsChordal.eval_halinSFunction_eq_cliqueNum`, `SimpleGraph.cliqueNum_apex`,
  `SimpleGraph.bagWidth`, `SimpleGraph.IsMinor.bagWidth_le`, `SimpleGraph.bagWidth_apex`,
  `SimpleGraph.bagWidth_cliqueSum`, `SimpleGraph.treewidthSFunction`,
  `SimpleGraph.eval_le_bagWidth`.
* `SimpleGraph.instPartialOrderHalinSFunction`, `SimpleGraph.hadwigerSFunction_le`,
  `SimpleGraph.le_treewidthSFunction`, `SimpleGraph.HalinSFunction.sSupOfNonempty`,
  `SimpleGraph.instCompleteLatticeHalinSFunction`,
  `SimpleGraph.HalinSFunction.bot_eq_hadwigerSFunction`,
  `SimpleGraph.HalinSFunction.top_eq_treewidthSFunction`, `SimpleGraph.HalinSFunction.sup_eval`.
* `SimpleGraph.HalinSFunction.eval_cycleGraph_four`,
  `SimpleGraph.cliqueNum_not_minor_monotone_cycleGraph_four`,
  `SimpleGraph.not_exists_halinSFunction_eq_cliqueNum`,
  `SimpleGraph.natCard_cliqueSum_completeGraph_fin2_gt_max`,
  `SimpleGraph.not_exists_halinSFunction_eq_natCard`,
  `SimpleGraph.hadwigerNum_cycleGraph_four_join_bot_fin2`,
  `SimpleGraph.bagWidth_cycleGraph_four_join_bot_fin2`,
  `SimpleGraph.hadwigerSFunction_lt_treewidthSFunction`,
  `SimpleGraph.instNontrivialHalinSFunction`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Bundled Halin S-functions and universe-polymorphic evaluation -/

section DefsAndPolymorphic

/-- A **Halin graph S-function** (Halin 1976), represented canonically on `SimpleGraph (Fin n)`
and extended to arbitrary finite simple graphs via `HalinSFunction.eval`.

An invariant `f` assigning natural numbers to finite simple graphs is an S-function when:
1. `f(K₀) = 0` (`onFin_zero`);
2. `f(H) ≤ f(G)` whenever `H` is a minor of `G` (`mono_isMinor`);
3. `f(G ⋆ K₁) = 1 + f(G)` upon adjoining a universal apex vertex (`onFin_apex`); and
4. `f(G₁ ⊕_{K_k} G₂) = max (f G₁) (f G₂)` for every clique-sum along `K_k` (`onFin_cliqueSum`). -/
@[ext]
structure HalinSFunction : Type where
  /-- Canonical value on simple graphs over `Fin n`. -/
  onFin : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ
  /-- **Axiom H1**: the empty graph on `Fin 0` evaluates to `0`. -/
  onFin_zero : ∀ G : SimpleGraph (Fin 0), onFin 0 G = 0
  /-- **Axiom H2**: isotonicity with respect to graph minors. -/
  mono_isMinor : ∀ {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
    IsMinor H G → onFin m H ≤ onFin n G
  /-- **Axiom H3**: adjoining a universal apex vertex increases the value by `1`. -/
  onFin_apex : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {G' : SimpleGraph (Fin (n + 1))},
    (G' ≃g G.join (completeGraph (Fin 1))) → onFin (n + 1) G' = 1 + onFin n G
  /-- **Axiom H4**: maximum law across clique-sums along complete graphs. -/
  onFin_cliqueSum : ∀ {k n₁ n₂ m : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂)
    {G : SimpleGraph (Fin m)},
    (G ≃g cliqueSum g₁ g₂) → onFin m G = max (onFin n₁ G₁) (onFin n₂ G₂)

private lemma isMinor_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMinor G H :=
  IsMinor.of_injective_of_adj e.injective fun _ _ h ↦ e.map_adj_iff.mpr h

private lemma onFin_congr (f : HalinSFunction) {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} (e : G ≃g H) : f.onFin m G = f.onFin n H :=
  le_antisymm (f.mono_isMinor (isMinor_of_iso e)) (f.mono_isMinor (isMinor_of_iso e.symm))

/-- Universe-polymorphic evaluation of a `HalinSFunction` on any finite simple graph `G`. -/
noncomputable def HalinSFunction.eval {V : Type*} [Finite V] (f : HalinSFunction)
    (G : SimpleGraph V) : ℕ :=
  f.onFin (Nat.card V) (G.map (Finite.equivFin V))

lemma HalinSFunction.eval_def {V : Type*} [Finite V] (f : HalinSFunction) (G : SimpleGraph V) :
    f.eval G = f.onFin (Nat.card V) (G.map (Finite.equivFin V)) := by rfl

@[simp]
theorem HalinSFunction.eval_fin (f : HalinSFunction) {n : ℕ} (G : SimpleGraph (Fin n)) :
    f.eval G = f.onFin n G :=
  onFin_congr f (Iso.map (Finite.equivFin (Fin n)) G).symm

/-- Graph isomorphisms preserve the evaluation of every Halin S-function. -/
theorem Iso.eval_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : HalinSFunction) : f.eval G = f.eval H :=
  onFin_congr f ((Iso.map (Finite.equivFin V) G).symm.trans
    (e.trans (Iso.map (Finite.equivFin W) H)))

/-- **Polymorphic Axiom H1**: every Halin S-function vanishes on empty vertex types. -/
@[simp]
theorem HalinSFunction.eval_of_isEmpty {V : Type*} [IsEmpty V] (f : HalinSFunction)
    (G : SimpleGraph V) : f.eval G = 0 := by
  rw [(Iso.map (Equiv.equivOfIsEmpty V (Fin 0)) G).eval_eq f, eval_fin, f.onFin_zero]

/-- **Polymorphic Axiom H2**: every Halin S-function is minor-monotone across arbitrary finite
vertex types. -/
theorem HalinSFunction.eval_mono_isMinor {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) (f : HalinSFunction) : f.eval H ≤ f.eval G :=
  f.mono_isMinor (((Iso.map (Finite.equivFin V) G).isMinor_congr_right).mp
    (((Iso.map (Finite.equivFin W) H).isMinor_congr_left (G := G)).mp h))

/-- Spanning-subgraph monotonicity for Halin S-functions. -/
theorem HalinSFunction.eval_mono_le {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (f : HalinSFunction) : f.eval G₁ ≤ f.eval G₂ :=
  f.eval_mono_isMinor (IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hle h)

/-- **Polymorphic Axiom H3**: adjoining a universal apex vertex increments any Halin S-function by
`1`. -/
@[simp]
theorem HalinSFunction.eval_apex {V : Type*} [Finite V] (f : HalinSFunction)
    (G : SimpleGraph V) : f.eval (G.join (completeGraph (Fin 1))) = 1 + f.eval G := by
  set G₀ : SimpleGraph (Fin (Nat.card V)) := G.map (Finite.equivFin V)
  have eApex : G.join (completeGraph (Fin 1)) ≃g
      (G₀.join (completeGraph (Fin 1))).map finSumFinEquiv :=
    (Iso.joinCongr (Iso.map (Finite.equivFin V) G) Iso.refl).trans
      (Iso.map finSumFinEquiv (G₀.join (completeGraph (Fin 1))))
  rw [Iso.eval_eq eApex f, eval_fin,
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
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [fwd, bwd]
  have hrinv : ∀ q, fwd (bwd q) = q := fun q ↦ by
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp [fwd, bwd]
  exact
    { toEquiv := { toFun := fwd, invFun := bwd, left_inv := hlinv, right_inv := hrinv }
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          have hb : (hSum g₁ g₂).Adj (bwd (fwd a)) (bwd (fwd b)) := bwd.map_rel h
          rwa [hlinv a, hlinv b] at hb, fwd.map_rel⟩ }

/-- **Polymorphic Axiom H4**: every Halin S-function distributes as `max` across clique-sums over
arbitrary finite vertex and adhesion types. -/
@[simp]
theorem HalinSFunction.eval_cliqueSum {U V₁ V₂ : Type*} [Finite U] [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g₁ : Copy (completeGraph U) G₁)
    (g₂ : Copy (completeGraph U) G₂) (f : HalinSFunction) :
    f.eval (cliqueSum g₁ g₂) = max (f.eval G₁) (f.eval G₂) := by
  let eH := Iso.completeGraph (Finite.equivFin U)
  let e₁ := Iso.map (Finite.equivFin V₁) G₁
  let e₂ := Iso.map (Finite.equivFin V₂) G₂
  let g₁' := (e₁.toCopy.comp g₁).comp eH.symm.toCopy
  let g₂' := (e₂.toCopy.comp g₂).comp eH.symm.toCopy
  have hc₁ : e₁.toCopy.comp g₁ = g₁'.comp eH.toCopy := by ext u; simp [g₁', eH]
  have hc₂ : e₂.toCopy.comp g₂ = g₂'.comp eH.toCopy := by ext u; simp [g₂', eH]
  have eSum := hSumIsoCongr g₁ g₂ g₁' g₂' eH e₁ e₂ hc₁ hc₂
  have eGm :=
    (Iso.map (Finite.equivFin (Quotient (amalgSetoid g₁' g₂'))) (cliqueSum g₁' g₂')).symm
  rw [Iso.eval_eq eSum f, Iso.eval_eq eGm.symm f, eval_fin, f.onFin_cliqueSum g₁' g₂' eGm]
  rfl

/-- Constructs a `HalinSFunction` from a polymorphic graph invariant on `Type` satisfying Halin's
four axioms **H1**–**H4**. -/
def HalinSFunction.ofPolymorphic (F : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (h_zero : ∀ G : SimpleGraph (Fin 0), F G = 0)
    (h_minor : ∀ {W V : Type} [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V},
      IsMinor H G → F H ≤ F G)
    (h_apex : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      F (G.join (completeGraph (Fin 1))) = 1 + F G)
    (h_cliqueSum : ∀ {k : ℕ} {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
      {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      (g₁ : Copy (completeGraph (Fin k)) G₁) (g₂ : Copy (completeGraph (Fin k)) G₂),
      F (cliqueSum g₁ g₂) = max (F G₁) (F G₂)) : HalinSFunction where
  onFin _ G := F G
  onFin_zero := h_zero
  mono_isMinor h := h_minor h
  onFin_apex {_} G {_} e :=
    (le_antisymm (h_minor (isMinor_of_iso e)) (h_minor (isMinor_of_iso e.symm))).trans (h_apex G)
  onFin_cliqueSum {_ _ _ _ _ _} g₁ g₂ {_} e :=
    (le_antisymm (h_minor (isMinor_of_iso e)) (h_minor (isMinor_of_iso e.symm))).trans
      (h_cliqueSum g₁ g₂)

@[simp]
theorem HalinSFunction.ofPolymorphic_onFin (F : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (h_zero h_minor h_apex h_cliqueSum) (n : ℕ) (G : SimpleGraph (Fin n)) :
    (ofPolymorphic F h_zero h_minor h_apex h_cliqueSum).onFin n G = F G := by rfl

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

theorem HalinSFunction.eval_completeGraph_fin (f : HalinSFunction) (n : ℕ) :
    f.eval (completeGraph (Fin n)) = n := by
  induction n with
  | zero => exact f.eval_of_isEmpty _
  | succ n ih =>
    rw [Iso.eval_eq (isoCompleteGraphFinSuccJoin n) f, f.eval_apex, ih]
    omega

/-- Every Halin S-function evaluates the complete graph on `V` to `Nat.card V`. -/
theorem HalinSFunction.eval_completeGraph (f : HalinSFunction) {V : Type*} [Finite V] :
    f.eval (completeGraph V) = Nat.card V := by
  rw [(Iso.completeGraph (Finite.equivFin V)).eval_eq f, eval_completeGraph_fin]

@[simp]
theorem HalinSFunction.eval_top (f : HalinSFunction) {V : Type*} [Finite V] :
    f.eval (⊤ : SimpleGraph V) = Nat.card V :=
  f.eval_completeGraph

/-- Every Halin S-function is bounded above by the vertex cardinality `Nat.card V`. -/
theorem HalinSFunction.eval_le_natCard (f : HalinSFunction) {V : Type*} [Finite V]
    (G : SimpleGraph V) : f.eval G ≤ Nat.card V :=
  (f.eval_mono_le le_top).trans_eq f.eval_top

end DefsAndPolymorphic

/-! ### 2. Hadwiger number and the least Halin S-function -/

section Hadwiger

/-- The **Hadwiger number** $\eta(G)$ of a finite simple graph: the largest integer `k` for which
$K_k$ is a minor of `G`. -/
noncomputable def hadwigerNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | G.HasCliqueMinor k}

lemma hadwigerNum_def {V : Type*} (G : SimpleGraph V) :
    G.hadwigerNum = sSup {k : ℕ | G.HasCliqueMinor k} := by rfl

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected :=
  { preconnected := fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a
    nonempty := ⟨⟨x, rfl⟩⟩ }

private lemma hasCliqueMinor_zero {V : Type*} (G : SimpleGraph V) : G.HasCliqueMinor 0 := by
  rw [hasCliqueMinor_iff, isMinor_iff]
  exact ⟨Fin.elim0, (isMinorModel_iff _ _ _).mpr
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

private lemma hasCliqueMinor_anti {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact IsMinor.trans
    (IsMinor.of_injective_of_adj (Fin.castLE_injective hk) fun _ _ hadj ↦
      (Fin.castLE_injective hk).ne hadj) h

private lemma bddAbove_hasCliqueMinor {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.HasCliqueMinor k} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ hk ↦ hk.le_card⟩

/-- Every finite simple graph `G` contains a clique minor of order `G.hadwigerNum`. -/
theorem hasCliqueMinor_hadwigerNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasCliqueMinor G.hadwigerNum :=
  Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ (bddAbove_hasCliqueMinor G)

/-- A natural number `k` is at most `G.hadwigerNum` if and only if `G` has a $K_k$ minor. -/
theorem le_hadwigerNum_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.hadwigerNum ↔ G.HasCliqueMinor k :=
  ⟨fun hk ↦ hasCliqueMinor_anti hk (hasCliqueMinor_hadwigerNum G),
   fun hk ↦ le_csSup (bddAbove_hasCliqueMinor G) hk⟩

/-- The Hadwiger number of a finite graph is bounded above by `Nat.card V`. -/
theorem hadwigerNum_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.hadwigerNum ≤ Nat.card V := by
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using (hasCliqueMinor_hadwigerNum G).le_card

@[simp]
theorem hadwigerNum_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.hadwigerNum = 0 :=
  Nat.eq_zero_of_le_zero ((hadwigerNum_le_natCard G).trans_eq (by simp))

/-- The Hadwiger number is minor-monotone across finite simple graphs. -/
theorem IsMinor.hadwigerNum_le {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : H.hadwigerNum ≤ G.hadwigerNum := by
  rw [le_hadwigerNum_iff, hasCliqueMinor_iff]
  exact IsMinor.trans ((hasCliqueMinor_iff _ _).mp (hasCliqueMinor_hadwigerNum H)) h

/-- Graph isomorphisms preserve the Hadwiger number. -/
theorem Iso.hadwigerNum_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.hadwigerNum = H.hadwigerNum :=
  le_antisymm (isMinor_of_iso e).hadwigerNum_le (isMinor_of_iso e.symm).hadwigerNum_le

theorem hadwigerNum_completeGraph {V : Type*} [Finite V] :
    (completeGraph V).hadwigerNum = Nat.card V := by
  refine le_antisymm (hadwigerNum_le_natCard _) ?_
  rw [le_hadwigerNum_iff, hasCliqueMinor_iff]
  exact isMinor_of_iso (Iso.completeGraph (Finite.equivFin V).symm)

@[simp]
theorem hadwigerNum_top {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).hadwigerNum = Nat.card V :=
  hadwigerNum_completeGraph

/-- Adjoining a universal apex vertex increases the Hadwiger number by `1`. -/
@[simp]
theorem hadwigerNum_apex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.join (completeGraph (Fin 1))).hadwigerNum = 1 + G.hadwigerNum := by
  refine le_antisymm ?_ ?_
  · cases hM : (G.join (completeGraph (Fin 1))).hadwigerNum with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hm : (G.join (completeGraph (Fin 1))).HasCliqueMinor (m + 1) := by
        rw [← le_hadwigerNum_iff, hM]
      obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp ((hasCliqueMinor_iff _ _).mp hm)
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), ∀ i ≠ i₀, Sum.inr (0 : Fin 1) ∉ B i := by
        by_cases hex : ∃ i₀, Sum.inr (0 : Fin 1) ∈ B i₀
        · obtain ⟨i₀, hmem⟩ := hex
          exact ⟨i₀, fun i hne hi ↦ (hB.disjoint hne).le_bot ⟨hi, hmem⟩⟩
        · push Not at hex; exact ⟨0, fun i _ ↦ hex i⟩
      let emb : Fin m ↪ Fin (m + 1) := i₀.succAboveEmb
      have hsub : ∀ j : Fin m, B (emb j) ⊆ Set.range Sum.inl := fun j x hx ↦ by
        rcases x with u | w; · exact ⟨u, rfl⟩
        · exact (hi₀ (emb j) (Fin.succAbove_ne i₀ j)
            (by simpa [Subsingleton.elim w 0] using hx)).elim
      let B₀ : Fin m → Set V := fun j ↦ Sum.inl ⁻¹' B (emb j)
      have himg : ∀ j : Fin m, (Sum.inl : V → V ⊕ Fin 1) '' B₀ j = B (emb j) := fun j ↦ by
        ext x; refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hx ↦ ?_⟩
        obtain ⟨u, rfl⟩ := hsub j hx; exact ⟨u, hx, rfl⟩
      have hmodel : IsMinorModel (completeGraph (Fin m)) G B₀ := by
        rw [isMinorModel_iff]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ hadj ↦ ?_⟩
        · obtain ⟨x, hx⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 (emb j)
          obtain ⟨u, rfl⟩ := hsub j hx; exact ⟨u, hx⟩
        · have heq : Set.range ((Embedding.joinInl (G := G)
              (H := completeGraph (Fin 1))).comp (Embedding.induce (B₀ j))) = B (emb j) := by
            ext x; simp [← himg j]
          exact ((Embedding.joinInl (G := G)
            (H := completeGraph (Fin 1))).comp
            (Embedding.induce (B₀ j))).isoInduceRange.connected_iff.mpr (heq ▸ hB.connected _)
        · exact Set.disjoint_iff.mpr fun u ⟨hu₁, hu₂⟩ ↦
            (hB.disjoint (emb.injective.ne hne)).le_bot ⟨hu₁, hu₂⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := (isMinorModel_iff _ _ _).mp hB |>.2.2.2
            (emb.injective.ne hadj)
          obtain ⟨u, rfl⟩ := hsub j₁ hx; obtain ⟨v, rfl⟩ := hsub j₂ hy
          exact ⟨u, hx, v, hy, by simpa using hxy⟩
      have hm_le : m ≤ G.hadwigerNum :=
        le_hadwigerNum_iff.mpr ((hasCliqueMinor_iff _ _).mpr ((isMinor_iff _ _).mpr ⟨B₀, hmodel⟩))
      omega
  · set m := G.hadwigerNum
    obtain ⟨B, hB⟩ :=
      (isMinor_iff _ _).mp ((hasCliqueMinor_iff G m).mp (hasCliqueMinor_hadwigerNum G))
    rw [Nat.add_comm, le_hadwigerNum_iff, hasCliqueMinor_iff]
    refine ((Iso.completeGraph finSumFinEquiv).isMinor_congr_left).mp ((isMinor_iff _ _).mpr ?_)
    let B' : Fin m ⊕ Fin 1 → Set (V ⊕ Fin 1)
      | .inl j => Sum.inl '' B j
      | .inr _ => {Sum.inr 0}
    refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (j | _)
      · obtain ⟨u, hu⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 j; exact ⟨Sum.inl u, u, hu, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
    · rintro (j | _)
      · have heq : Set.range ((Embedding.joinInl (G := G)
            (H := completeGraph (Fin 1))).comp (Embedding.induce (B j))) =
            B' (.inl j) := by ext x; simp [B']
        rw [← heq]
        exact ((Embedding.joinInl (G := G) (H := completeGraph (Fin 1))).comp
          (Embedding.induce (B j))).isoInduceRange.symm.connected_iff.mpr (hB.connected j)
      · exact connected_singleton _ (Sum.inr 0)
    · rintro (j₁ | w₁) (j₂ | w₂) hne
      · exact Set.disjoint_image_of_injective Sum.inl_injective
          (hB.disjoint fun h ↦ hne (congrArg Sum.inl h))
      · simp [B']
      · simp [B']
      · exact (hne (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim
    · rintro (j₁ | w₁) (j₂ | w₂) hadj
      · obtain ⟨u, hu, v, hv, huv⟩ := (isMinorModel_iff _ _ _).mp hB |>.2.2.2
          (fun h ↦ hadj (congrArg Sum.inl h))
        exact ⟨Sum.inl u, ⟨u, hu, rfl⟩, Sum.inl v, ⟨v, hv, rfl⟩, join_adj_inl.mpr huv⟩
      · obtain ⟨u, hu⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 j₁
        exact ⟨Sum.inl u, ⟨u, hu, rfl⟩, Sum.inr 0, rfl, join_adj_inl_inr u 0⟩
      · obtain ⟨u, hu⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 j₂
        exact ⟨Sum.inr 0, rfl, Sum.inl u, ⟨u, hu, rfl⟩, join_adj_inr_inl 0 u⟩
      · exact (hadj (congrArg Sum.inr (Subsingleton.elim w₁ w₂))).elim

private lemma walk_induce_first_exit {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {S : Set V}
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S)
    {T : Set V} {x y : T} (p : (G.induce T).Walk x y)
    (u : V₀) (heu : e u = x.1) (hy : y.1 ∉ Set.range e) :
    ∃ (a : V₀) (hu : u ∈ e ⁻¹' T) (ha : a ∈ e ⁻¹' T),
      e a ∈ S ∧ (G₀.induce (e ⁻¹' T)).Reachable ⟨u, hu⟩ ⟨a, ha⟩ := by
  induction p generalizing u with
  | nil => exact (hy ⟨u, heu⟩).elim
  | @cons x z y hadj q ih =>
    have hu : u ∈ e ⁻¹' T := by change e u ∈ T; rw [heu]; exact x.2
    by_cases hw : z.1 ∈ Set.range e
    · obtain ⟨w, hw_eq⟩ := hw
      obtain ⟨a, hwT, haT, haS, hreach⟩ := ih w hw_eq hy
      have hadj₀ : (G₀.induce (e ⁻¹' T)).Adj ⟨u, hu⟩ ⟨w, hwT⟩ :=
        e.map_adj_iff.mp (by rw [heu, hw_eq]; exact hadj : G.Adj (e u) (e w))
      exact ⟨a, hu, haT, haS, (Adj.reachable hadj₀).trans hreach⟩
    · exact ⟨u, hu, hu, hbnd ⟨u, rfl⟩ hw (by rw [heu]; exact hadj), Reachable.refl _⟩

private lemma walk_induce_stay_in_range {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {T : Set V} {x y : T} (p : (G.induce T).Walk x y)
    (hT : ∀ z ∈ p.support, z.1 ∈ Set.range e) (u v : V₀) (heu : e u = x.1) (hev : e v = y.1) :
    ∃ (hu : u ∈ e ⁻¹' T) (hv : v ∈ e ⁻¹' T),
      (G₀.induce (e ⁻¹' T)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p generalizing u with
  | @nil z =>
    obtain rfl := e.injective (heu.trans hev.symm)
    have hu : u ∈ e ⁻¹' T := by change e u ∈ T; rw [heu]; exact z.2
    exact ⟨hu, hu, Reachable.refl _⟩
  | @cons x z y hadj q ih =>
    have hu : u ∈ e ⁻¹' T := by change e u ∈ T; rw [heu]; exact x.2
    obtain ⟨w, hw_eq⟩ := hT z (List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨hwT, hv, hreach⟩ := ih (fun x' hx' ↦ hT x' (List.mem_cons_of_mem _ hx')) w hw_eq hev
    have hadj₀ : (G₀.induce (e ⁻¹' T)).Adj ⟨u, hu⟩ ⟨w, hwT⟩ :=
      e.map_adj_iff.mp (by rw [heu, hw_eq]; exact hadj : G.Adj (e u) (e w))
    exact ⟨hu, hv, (Adj.reachable hadj₀).trans hreach⟩

private lemma isMinorModel_preimage_of_clique_boundary {W V₀ V : Type*} {H : SimpleGraph W}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (e : G₀ ↪g G) {S : Set V} (hS_cl : G.IsClique S)
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S)
    {B : W → Set V} (hB : IsMinorModel H G B) (hmeet : ∀ w : W, (B w ∩ Set.range e).Nonempty) :
    IsMinorModel H G₀ (fun w ↦ e ⁻¹' B w) := by
  have hhit : ∀ (w : W) (c : V), c ∈ B w → c ∉ Set.range e →
      ∃ a : V₀, a ∈ e ⁻¹' B w ∧ e a ∈ S := fun w c hc hc_not ↦ by
    obtain ⟨_, hwB, u₀, rfl⟩ := hmeet w
    obtain ⟨pInd⟩ := (hB.connected w).preconnected ⟨e u₀, hwB⟩ ⟨c, hc⟩
    obtain ⟨a, _, ha, haS, _⟩ := walk_induce_first_exit e hbnd pInd u₀ rfl hc_not
    exact ⟨a, ha, haS⟩
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ by obtain ⟨_, hwB, u, rfl⟩ := hmeet w; exact ⟨u, hwB⟩, fun w ↦ ?_,
    fun w₁ w₂ hne ↦ Set.disjoint_iff.mpr fun _ ⟨h₁, h₂⟩ ↦ (hB.disjoint hne).le_bot ⟨h₁, h₂⟩, ?_⟩
  · obtain ⟨_, hw₀, u₀, rfl⟩ := hmeet w
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨u₀, hw₀⟩⟩ }
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨e u, hu⟩ ⟨e v, hv⟩
    classical
    by_cases hall : ∀ z ∈ p.support, z.1 ∈ Set.range e
    · exact (walk_induce_stay_in_range e p hall u v rfl rfl).2.2
    · push Not at hall; obtain ⟨z, hz_mem, hz_not⟩ := hall
      obtain ⟨a, _, ha, haS, hra⟩ :=
        walk_induce_first_exit e hbnd (p.takeUntil z hz_mem) u rfl hz_not
      obtain ⟨b, _, hb, hbS, hrb⟩ :=
        walk_induce_first_exit e hbnd (p.dropUntil z hz_mem).reverse v rfl hz_not
      have hab : (G₀.induce (e ⁻¹' B w)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        if heq : a = b then heq ▸ Reachable.refl _
        else Adj.reachable (G := G₀.induce (e ⁻¹' B w))
          (e.map_adj_iff.mp (hS_cl haS hbS (e.injective.ne heq)))
      exact hra.trans (hab.trans hrb.symm)
  · intro w₁ w₂ hadj
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := (isMinorModel_iff _ _ _).mp hB |>.2.2.2 hadj
    by_cases h₁ : c₁ ∈ Set.range e <;> by_cases h₂ : c₂ ∈ Set.range e
    · obtain ⟨u, rfl⟩ := h₁; obtain ⟨v, rfl⟩ := h₂
      exact ⟨u, hc₁, v, hc₂, e.map_adj_iff.mp hc₁₂⟩
    · obtain ⟨u, rfl⟩ := h₁; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
      exact ⟨u, hc₁, b, hb, e.map_adj_iff.mp (hS_cl (hbnd ⟨u, rfl⟩ h₂ hc₁₂) hbS
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨hc₁, h ▸ hb⟩)⟩
    · obtain ⟨v, rfl⟩ := h₂; obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h₁
      exact ⟨a, ha, v, hc₂, e.map_adj_iff.mp (hS_cl haS (hbnd ⟨v, rfl⟩ h₁ hc₁₂.symm)
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h.symm ▸ hc₂⟩)⟩
    · obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h₁; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
      exact ⟨a, ha, b, hb, e.map_adj_iff.mp (hS_cl haS hbS
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h ▸ hb⟩)⟩

/-- The Hadwiger number distributes as `max` over clique-sums along complete graphs. -/
@[simp]
theorem hadwigerNum_cliqueSum {U V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂) :
    (cliqueSum g₁ g₂).hadwigerNum = max G₁.hadwigerNum G₂.hadwigerNum := by
  refine le_antisymm ?_ (max_le (isMinor_left_cliqueSum g₁ g₂).hadwigerNum_le
    (isMinor_right_cliqueSum g₁ g₂).hadwigerNum_le)
  set m := (cliqueSum g₁ g₂).hadwigerNum
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp
    ((hasCliqueMinor_iff _ _).mp (hasCliqueMinor_hadwigerNum (cliqueSum g₁ g₂)))
  let L := Set.range (cliqueSumInlEmbedding g₁ g₂)
  let R := Set.range (cliqueSumInrEmbedding g₁ g₂)
  have hR_eq : R = Set.range (amalgInr g₁ g₂) := by ext c; simp [R]
  have hbndL : ∀ ⦃c₁ c₂⦄, c₁ ∈ L → c₂ ∉ L → (cliqueSum g₁ g₂).Adj c₁ c₂ →
      c₁ ∈ hSumSep g₁ g₂ := by
    rintro _ c₂ ⟨x, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr c₂ with ⟨x', rfl⟩ | ⟨y, rfl⟩
    · exact (hc₂ ⟨x', by simp⟩).elim
    · rw [cliqueSumInlEmbedding_apply] at hadj ⊢
      exact amalgInl_mem_hSumSep_iff.mpr (by_contra fun hx ↦ not_hSum_adj_of_notMem_range hx
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₁ u, by simp [← hu, amalgInl_apply_f₁_eq_amalgInr]⟩) hadj)
  have hbndR : ∀ ⦃c₁ c₂⦄, c₁ ∈ R → c₂ ∉ R → (cliqueSum g₁ g₂).Adj c₁ c₂ →
      c₁ ∈ hSumSep g₁ g₂ := by
    rintro _ c₂ ⟨y, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr c₂ with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · rw [cliqueSumInrEmbedding_apply] at hadj ⊢
      exact amalgInr_mem_hSumSep_iff.mpr (by_contra fun hy ↦ not_hSum_adj_of_notMem_range
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₂ u, by simp [← hu, ← amalgInl_apply_f₁_eq_amalgInr]⟩) hy hadj.symm)
    · exact (hc₂ ⟨y', by simp⟩).elim
  have hor : (∀ i : Fin m, (B i ∩ L).Nonempty) ∨ (∀ i : Fin m, (B i ∩ R).Nonempty) := by
    by_contra! hnot; obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot
    obtain ⟨x₀, hx₀⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 i
    have hx₀R : x₀ ∈ R := (exists_amalgInl_or_amalgInr x₀).elim
      (fun ⟨x, hx⟩ ↦ (hi.subset ⟨hx₀, x, by simp [hx]⟩).elim) (fun ⟨y, hy⟩ ↦ ⟨y, by simp [hy]⟩)
    obtain ⟨c₁, hc₁, c₂, hc₂, hadj⟩ := (isMinorModel_iff _ _ _).mp hB |>.2.2.2
      (fun h : i = j ↦ hj.subset ⟨h ▸ hx₀, hx₀R⟩)
    have hc₁_notL : c₁ ∉ L := fun h ↦ hi.subset ⟨hc₁, h⟩
    have hc₂_notR : c₂ ∉ R := fun h ↦ hj.subset ⟨hc₂, h⟩
    have hc₂L : c₂ ∈ L := (exists_amalgInl_or_amalgInr c₂).elim
      (fun ⟨x, hx⟩ ↦ ⟨x, by simp [hx]⟩) (fun ⟨y, hy⟩ ↦ (hc₂_notR ⟨y, by simp [hy]⟩).elim)
    have hc₂_sep : c₂ ∈ hSumSep g₁ g₂ := hbndL hc₂L hc₁_notL hadj.symm
    rw [hSumSep_eq_range_inter_range, ← hR_eq] at hc₂_sep; exact hc₂_notR hc₂_sep.2
  rcases hor with hL | hR
  · exact (le_hadwigerNum_iff.mpr ((hasCliqueMinor_iff _ _).mpr ((isMinor_iff _ _).mpr
      ⟨_, isMinorModel_preimage_of_clique_boundary (cliqueSumInlEmbedding g₁ g₂)
        (isClique_hSumSep_cliqueSum g₁ g₂) hbndL hB hL⟩))).trans (le_max_left _ _)
  · exact (le_hadwigerNum_iff.mpr ((hasCliqueMinor_iff _ _).mpr ((isMinor_iff _ _).mpr
      ⟨_, isMinorModel_preimage_of_clique_boundary (cliqueSumInrEmbedding g₁ g₂)
        (isClique_hSumSep_cliqueSum g₁ g₂) hbndR hB hR⟩))).trans (le_max_right _ _)

/-- The **Hadwiger S-function** $\eta$, bundled as a `HalinSFunction`. -/
noncomputable def hadwigerSFunction : HalinSFunction :=
  HalinSFunction.ofPolymorphic (@fun _ _ G ↦ G.hadwigerNum)
    (fun G ↦ hadwigerNum_of_isEmpty G)
    (fun h ↦ h.hadwigerNum_le)
    (fun G ↦ hadwigerNum_apex G)
    (fun g₁ g₂ ↦ hadwigerNum_cliqueSum g₁ g₂)

@[simp]
theorem hadwigerSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    hadwigerSFunction.onFin n G = G.hadwigerNum := by rfl

@[simp]
theorem hadwigerSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    hadwigerSFunction.eval G = G.hadwigerNum :=
  (Iso.map (Finite.equivFin V) G).hadwigerNum_eq.symm

/-- Every Halin S-function is bounded below by the Hadwiger number. -/
theorem hadwigerNum_le_eval (f : HalinSFunction) {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.hadwigerNum ≤ f.eval G := by
  have hminor : IsMinor (completeGraph (Fin G.hadwigerNum)) G :=
    (hasCliqueMinor_iff G _).mp (hasCliqueMinor_hadwigerNum G)
  simpa using f.eval_mono_isMinor hminor

end Hadwiger

/-! ### 3. Uniqueness on chordal graphs, bag-width, and the greatest Halin S-function -/

section ChordalAndTreewidth

private def simplicialCopyLeft {V : Type*} {G : SimpleGraph V} {s : V} (hs : G.IsSimplicial s) :
    Copy (completeGraph (G.neighborSet s)) (G.induce (insert s (G.neighborSet s))) where
  toHom :=
    { toFun := fun x ↦ ⟨x.1, Or.inr x.2⟩
      map_rel' := fun {x y} hxy ↦
        (isSimplicial_iff.mp hs) x.2 y.2 (Subtype.ext_iff.not.mp hxy) }
  injective' _ _ h :=
    Subtype.ext (congrArg (Subtype.val : ↑(insert s (G.neighborSet s)) → V) h)

private def simplicialCopyRight {V : Type*} {G : SimpleGraph V} {s : V} (hs : G.IsSimplicial s) :
    Copy (completeGraph (G.neighborSet s)) (G.induce ({s}ᶜ : Set V)) where
  toHom :=
    { toFun := fun x ↦ ⟨x.1, (G.ne_of_adj x.2).symm⟩
      map_rel' := fun {x y} hxy ↦
        (isSimplicial_iff.mp hs) x.2 y.2 (Subtype.ext_iff.not.mp hxy) }
  injective' _ _ h := Subtype.ext (congrArg (Subtype.val : ↑({s}ᶜ : Set V) → V) h)

private noncomputable def isoCliqueSumOfSimplicial {V : Type*} {G : SimpleGraph V} {s : V}
    (hs : G.IsSimplicial s) :
    cliqueSum (simplicialCopyLeft hs) (simplicialCopyRight hs) ≃g G := by
  classical
  let g₁ := simplicialCopyLeft hs
  let g₂ := simplicialCopyRight hs
  let z₁ : (G.induce (insert s (G.neighborSet s))) →g G := (Embedding.induce _).toHom
  let z₂ : (G.induce ({s}ᶜ : Set V)) →g G := (Embedding.induce _).toHom
  have hcomm : z₁.comp g₁.toHom = z₂.comp g₂.toHom := by ext x; rfl
  let fwd : cliqueSum g₁ g₂ →g G := hSumDesc g₁ g₂ z₁ z₂ hcomm
  have hc_inl : ∀ x, fwd (amalgInl g₁ g₂ x) = x.1 := fun x ↦ hSumDesc_apply_amalgInl _ _ _ _ _ x
  have hc_inr : ∀ y, fwd (amalgInr g₁ g₂ y) = y.1 := fun y ↦ hSumDesc_apply_amalgInr _ _ _ _ _ y
  have hinj : Function.Injective fwd := by
    intro p q hpq
    rcases exists_amalgInl_or_amalgInr p with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases exists_amalgInl_or_amalgInr q with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [hc_inl, hc_inl] at hpq; exact congrArg _ (Subtype.ext hpq)
    · rw [hc_inl, hc_inr] at hpq
      rcases x.2 with hxs | hvS
      · exact (y'.2 (hpq.symm.trans hxs)).elim
      · exact (amalgInl_eq_amalgInr_iff (f₁ := g₁) (f₂ := g₂) g₁.injective g₂.injective).mpr
          ⟨⟨x.1, hvS⟩, Subtype.ext rfl, Subtype.ext hpq⟩
    · rw [hc_inr, hc_inl] at hpq
      rcases x'.2 with hxs | hvS
      · exact (y.2 (hpq.trans hxs)).elim
      · exact ((amalgInl_eq_amalgInr_iff (f₁ := g₁) (f₂ := g₂) g₁.injective g₂.injective).mpr
          ⟨⟨x'.1, hvS⟩, Subtype.ext rfl, Subtype.ext hpq.symm⟩).symm
    · rw [hc_inr, hc_inr] at hpq; exact congrArg _ (Subtype.ext hpq)
  have hsurj : Function.Surjective fwd := fun v ↦
    if hvs : v = s then ⟨amalgInl g₁ g₂ ⟨v, Or.inl hvs⟩, hc_inl _⟩
    else ⟨amalgInr g₁ g₂ ⟨v, hvs⟩, hc_inr _⟩
  refine
    { toEquiv := Equiv.ofBijective fwd ⟨hinj, hsurj⟩
      map_rel_iff' := fun {p q} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ fwd.map_rel hadj⟩ }
  change G.Adj (fwd p) (fwd q) at hadj
  by_cases hp : fwd p = s
  · have hadj_s : G.Adj s (fwd q) := Eq.ndrec (motive := fun v ↦ G.Adj v (fwd q)) hadj hp
    have hp_eq : p = amalgInl g₁ g₂ ⟨s, Or.inl rfl⟩ :=
      hinj (hp.trans (hc_inl ⟨s, Or.inl rfl⟩).symm)
    have hq_eq : q = amalgInl g₁ g₂ ⟨fwd q, Or.inr hadj_s⟩ :=
      hinj (hc_inl ⟨fwd q, Or.inr hadj_s⟩).symm
    rw [hp_eq, hq_eq, hSum_adj_iff]
    exact Or.inl ⟨⟨s, Or.inl rfl⟩, ⟨fwd q, Or.inr hadj_s⟩, hadj_s, rfl, rfl⟩
  · by_cases hq : fwd q = s
    · have hadj_s : G.Adj (fwd p) s := Eq.ndrec (motive := fun v ↦ G.Adj (fwd p) v) hadj hq
      have hp_eq : p = amalgInl g₁ g₂ ⟨fwd p, Or.inr hadj_s.symm⟩ :=
        hinj (hc_inl ⟨fwd p, Or.inr hadj_s.symm⟩).symm
      have hq_eq : q = amalgInl g₁ g₂ ⟨s, Or.inl rfl⟩ :=
        hinj (hq.trans (hc_inl ⟨s, Or.inl rfl⟩).symm)
      rw [hp_eq, hq_eq, hSum_adj_iff]
      exact Or.inl ⟨⟨fwd p, Or.inr hadj_s.symm⟩, ⟨s, Or.inl rfl⟩, hadj_s, rfl, rfl⟩
    · have hp_eq : p = amalgInr g₁ g₂ ⟨fwd p, hp⟩ := hinj (hc_inr ⟨fwd p, hp⟩).symm
      have hq_eq : q = amalgInr g₁ g₂ ⟨fwd q, hq⟩ := hinj (hc_inr ⟨fwd q, hq⟩).symm
      rw [hp_eq, hq_eq, hSum_adj_iff]
      exact Or.inr ⟨⟨fwd p, hp⟩, ⟨fwd q, hq⟩, hadj, rfl, rfl⟩

/-- Every Halin S-function evaluates any finite chordal simple graph `G` to its clique number
`G.cliqueNum`. -/
theorem IsChordal.eval_halinSFunction_eq_cliqueNum {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (f : HalinSFunction) : f.eval G = G.cliqueNum := by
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
      have hcl₁ : H.IsClique V₁ := by
        intro x hx y hy hxy
        rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hyS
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
      let eIso := isoCliqueSumOfSimplicial hs
      rw [← eIso.eval_eq f, f.eval_cliqueSum, heval₁, heval₂, ← cliqueNum_cliqueSum,
        cliqueNum_congr eIso]
    · have : IsEmpty W := not_nonempty_iff.mp hne
      obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
      rw [f.eval_of_isEmpty, ← hs.2, Finset.eq_empty_of_isEmpty s, Finset.card_empty]

/-- Adjoining a universal apex vertex increases `cliqueNum` by `1` on every finite simple graph
(verifying **H3** for `cliqueNum`). -/
theorem cliqueNum_apex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.join (completeGraph (Fin 1))).cliqueNum = 1 + G.cliqueNum := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (G.join (completeGraph (Fin 1))).exists_isNClique_cliqueNum
    let sL : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ s
    have hsL_cl : G.IsClique (sL : Set V) := by
      intro u hu v hv huv
      simp only [sL, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact join_adj_inl.mp (hs.1 hu hv (Sum.inl_injective.ne huv))
    have hs_sub : s ⊆ sL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0} := by
      rintro (u | w) hx
      · simp [sL, hx]
      · simp [Subsingleton.elim w 0]
    have hcard_le : s.card ≤ sL.card + 1 :=
      (Finset.card_le_card hs_sub).trans ((Finset.card_union_le _ _).trans (by simp))
    have hsL_le : sL.card ≤ G.cliqueNum := hsL_cl.card_le_cliqueNum
    have : (G.join (completeGraph (Fin 1))).cliqueNum = s.card := hs.2.symm
    omega
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    let s' : Finset (V ⊕ Fin 1) := s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0}
    have hs'_cl : (G.join (completeGraph (Fin 1))).IsClique (s' : Set (V ⊕ Fin 1)) := by
      intro x hx y hy hxy
      simp only [s', Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
        Finset.coe_singleton, Set.mem_union, Set.mem_image, Finset.mem_coe,
        Set.mem_singleton_iff] at hx hy
      rcases hx with ⟨u, hu, rfl⟩ | rfl <;> rcases hy with ⟨v, hv, rfl⟩ | rfl
      · exact join_adj_inl.mpr (hs.1 hu hv fun h ↦ hxy (congrArg Sum.inl h))
      · exact join_adj_inl_inr u 0
      · exact join_adj_inr_inl 0 v
      · exact (hxy rfl).elim
    have hs'_card : s'.card = 1 + G.cliqueNum := by
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_singleton, hs.2,
        Nat.add_comm]
      simp
    exact hs'_card ▸ hs'_cl.card_le_cliqueNum

private lemma isChordal_join_completeGraph_fin1 {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) : (G.join (completeGraph (Fin 1))).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun emb ↦ ?_⟩
  by_cases hex : ∃ k : Fin m, emb k = Sum.inr 0
  · obtain ⟨k, hk⟩ := hex
    let bad : Finset (Fin m) := {k, k + (1 : Fin m), k - (1 : Fin m)}
    have hbad : bad.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hne : (Finset.univ \ bad).Nonempty :=
      Finset.nonempty_of_ne_empty fun he ↦ by
        have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ bad)
        rw [he, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hsd
        omega
    obtain ⟨k', hk'⟩ := hne
    rw [Finset.mem_sdiff] at hk'
    have hk'not := hk'.2
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hk'not
    have hnadj : ¬ (cycleGraph m).Adj k k' := fun hadj ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact hk'not.2.1 h
      · exact hk'not.2.2 (by rw [h, add_sub_cancel_right])
    rcases hk'eq : emb k' with u | w
    · have hadj : (G.join (completeGraph (Fin 1))).Adj (emb k) (emb k') := by
        rw [hk, hk'eq]; exact join_adj_inr_inl 0 u
      exact hnadj (emb.map_adj_iff.mp hadj)
    · exact hk'not.1 (emb.injective (by rw [hk'eq, hk, Subsingleton.elim w 0]))
  · have hall : ∀ i : Fin m, ∃ u : V, emb i = Sum.inl u := fun i ↦ by
      rcases hi : emb i with u | w
      · exact ⟨u, rfl⟩
      · exact (hex ⟨i, by simpa [Subsingleton.elim w 0] using hi⟩).elim
    let fV : Fin m → V := fun i ↦ (hall i).choose
    have hfV : ∀ i, Sum.inl (fV i) = emb i := fun i ↦ (hall i).choose_spec.symm
    let embG : cycleGraph m ↪g G :=
      { toFun := fV
        inj' := fun i j hij ↦ emb.injective (by rw [← hfV i, ← hfV j, hij])
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (fV i) (fV j) ↔ (cycleGraph m).Adj i j
          rw [← join_adj_inl (H := completeGraph (Fin 1)), hfV i, hfV j]
          exact emb.map_adj_iff }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG m hm).false embG

/-- The **bag-width** $\Delta(G)$ of a finite simple graph: `G.treewidth + 1` when `V` is
nonempty, and `0` when `V` is empty. -/
noncomputable def bagWidth {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  @ite ℕ (Nonempty V) (Classical.propDecidable (Nonempty V)) (G.treewidth + 1) 0

lemma bagWidth_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.bagWidth =
      @ite ℕ (Nonempty V) (Classical.propDecidable (Nonempty V)) (G.treewidth + 1) 0 := by rfl

@[simp]
theorem bagWidth_of_nonempty {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.bagWidth = G.treewidth + 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h ‹Nonempty V›).elim

@[simp]
theorem bagWidth_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.bagWidth = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (not_nonempty_iff.mpr ‹IsEmpty V› h).elim

/-- Bag-width is minor-monotone across finite simple graphs. -/
theorem IsMinor.bagWidth_le {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : H.bagWidth ≤ G.bagWidth := by
  by_cases hW : Nonempty W
  · have ⟨w₀⟩ := hW
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
    obtain ⟨v₀, _⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 w₀
    have : Nonempty V := ⟨v₀⟩
    rw [bagWidth_of_nonempty, bagWidth_of_nonempty]
    exact Nat.add_le_add_right h.treewidth_le 1
  · have : IsEmpty W := not_nonempty_iff.mp hW
    simp

/-- Graph isomorphisms preserve bag-width. -/
theorem Iso.bagWidth_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.bagWidth = H.bagWidth :=
  le_antisymm (isMinor_of_iso e).bagWidth_le (isMinor_of_iso e.symm).bagWidth_le

/-- Adjoining a universal apex vertex to a nonempty finite graph increases treewidth by `1`. -/
theorem treewidth_apex_of_nonempty {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G.join (completeGraph (Fin 1))).treewidth = G.treewidth + 1 := by
  refine le_antisymm ?_ ?_
  · rw [treewidth_le_iff_exists_isChordal_supergraph]
    obtain ⟨G', hGG', hG'ch, hG'cl⟩ :=
      treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
    refine ⟨G'.join (completeGraph (Fin 1)), ?_, isChordal_join_completeGraph_fin1 hG'ch, ?_⟩
    · rintro (u | w) (v | z) hxy
      · exact join_adj_inl.mpr (hGG' (join_adj_inl.mp hxy))
      · exact join_adj_inl_inr u z
      · exact join_adj_inr_inl w v
      · exact join_adj_inr.mpr (join_adj_inr.mp hxy)
    · rw [cliqueNum_apex]; omega
  · have := Fintype.ofFinite V
    obtain ⟨H, hle, hHch, hHcl⟩ := treewidth_le_iff_exists_isChordal_supergraph.mp
      (le_refl (G.join (completeGraph (Fin 1))).treewidth)
    let G' : SimpleGraph V := H.comap Sum.inl
    have hGG' : G ≤ G' := fun _ _ huv ↦ hle (join_adj_inl.mpr huv)
    have hG'ch : G'.IsChordal := (Embedding.comap ⟨Sum.inl, Sum.inl_injective⟩ H).isChordal hHch
    have hs_pos : 1 ≤ G'.cliqueNum := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hcl : G'.IsClique (({v₀} : Finset V) : Set V) := by simp
      simpa using hcl.card_le_cliqueNum
    have hH_ge : G'.join (completeGraph (Fin 1)) ≤ H := by
      rintro (u | w) (v | z) hxy
      · exact (join_adj_inl (G := G') (H := completeGraph (Fin 1))).mp hxy
      · exact hle (join_adj_inl_inr u z)
      · exact hle (join_adj_inr_inl w v)
      · exact (hxy.ne (congrArg Sum.inr (Subsingleton.elim w z))).elim
    have hcl_le : 1 + G'.cliqueNum ≤ H.cliqueNum :=
      (cliqueNum_apex G') ▸ cliqueNum_mono hH_ge
    have htwG : G.treewidth ≤ G'.cliqueNum - 1 :=
      treewidth_le_iff_exists_isChordal_supergraph.mpr ⟨G', hGG', hG'ch, by omega⟩
    omega

/-- Adjoining a universal apex vertex increases `bagWidth` by `1` on every finite simple graph. -/
theorem bagWidth_apex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.join (completeGraph (Fin 1))).bagWidth = 1 + G.bagWidth := by
  by_cases hV : Nonempty V
  · have : Nonempty (V ⊕ Fin 1) := ⟨Sum.inr 0⟩
    rw [bagWidth_of_nonempty, bagWidth_of_nonempty, treewidth_apex_of_nonempty]
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Nonempty (V ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have hcard : Nat.card (V ⊕ Fin 1) = 1 := by simp
    have htw : (G.join (completeGraph (Fin 1))).treewidth = 0 := by
      have := treewidth_le_natCard_sub_one (G.join (completeGraph (Fin 1)))
      omega
    rw [bagWidth_of_nonempty, bagWidth_of_isEmpty, htw]

/-- Bag-width distributes as `max` across clique-sums over arbitrary finite vertex and adhesion
types. -/
@[simp]
theorem bagWidth_cliqueSum {U V₁ V₂ : Type*} [Finite U] [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂) :
    (cliqueSum g₁ g₂).bagWidth = max G₁.bagWidth G₂.bagWidth := by
  by_cases h₁ : Nonempty V₁ <;> by_cases h₂ : Nonempty V₂
  · have ⟨v₁⟩ := h₁; have : Nonempty (Quotient (amalgSetoid g₁ g₂)) := ⟨amalgInl g₁ g₂ v₁⟩
    rw [bagWidth_of_nonempty, bagWidth_of_nonempty, bagWidth_of_nonempty, treewidth_cliqueSum]
    omega
  · have ⟨v₁⟩ := h₁; have : IsEmpty V₂ := not_nonempty_iff.mp h₂
    have : Nonempty (Quotient (amalgSetoid g₁ g₂)) := ⟨amalgInl g₁ g₂ v₁⟩
    rw [bagWidth_of_nonempty, bagWidth_of_nonempty, bagWidth_of_isEmpty, treewidth_cliqueSum,
      (Subsingleton.elim G₂ ⊥ : G₂ = ⊥), treewidth_bot]; omega
  · have ⟨v₂⟩ := h₂; have : IsEmpty V₁ := not_nonempty_iff.mp h₁
    have : Nonempty (Quotient (amalgSetoid g₁ g₂)) := ⟨amalgInr g₁ g₂ v₂⟩
    rw [bagWidth_of_nonempty, bagWidth_of_isEmpty, bagWidth_of_nonempty, treewidth_cliqueSum,
      (Subsingleton.elim G₁ ⊥ : G₁ = ⊥), treewidth_bot]; omega
  · have : IsEmpty V₁ := not_nonempty_iff.mp h₁; have : IsEmpty V₂ := not_nonempty_iff.mp h₂
    have : IsEmpty (Quotient (amalgSetoid g₁ g₂)) :=
      ⟨fun q ↦ (exists_amalgInl_or_amalgInr q).elim (fun ⟨x, _⟩ ↦ isEmptyElim x)
        (fun ⟨y, _⟩ ↦ isEmptyElim y)⟩
    simp

/-- Halin's **treewidth / chordal-completion S-function** $\Delta(G) = \mathrm{bagWidth}(G)$,
bundled as a `HalinSFunction`. -/
noncomputable def treewidthSFunction : HalinSFunction :=
  HalinSFunction.ofPolymorphic (@fun _ _ G ↦ G.bagWidth)
    (fun G ↦ bagWidth_of_isEmpty G)
    (fun h ↦ h.bagWidth_le)
    (fun G ↦ bagWidth_apex G)
    (fun g₁ g₂ ↦ bagWidth_cliqueSum g₁ g₂)

@[simp]
theorem treewidthSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    treewidthSFunction.onFin n G = G.bagWidth := by rfl

@[simp]
theorem treewidthSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    treewidthSFunction.eval G = G.bagWidth :=
  (Iso.map (Finite.equivFin V) G).bagWidth_eq.symm

/-- Every Halin S-function is bounded above by `G.bagWidth`. -/
theorem eval_le_bagWidth (f : HalinSFunction) {V : Type*} [Finite V] (G : SimpleGraph V) :
    f.eval G ≤ G.bagWidth := by
  by_cases hV : Nonempty V
  · obtain ⟨G', hGG', hG'ch, hG'cl⟩ :=
      treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
    rw [bagWidth_of_nonempty]
    exact (f.eval_mono_le hGG').trans ((hG'ch.eval_halinSFunction_eq_cliqueNum f).trans_le hG'cl)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

end ChordalAndTreewidth

/-! ### 4. Complete lattice structure on `HalinSFunction` -/

section CompleteLattice

/-- Pointwise partial order on `HalinSFunction`. -/
instance instPartialOrderHalinSFunction : PartialOrder HalinSFunction where
  le f g := ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n G := (h₁ n G).trans (h₂ n G)
  le_antisymm _ _ h₁ h₂ := HalinSFunction.ext (funext fun n ↦ funext fun G ↦
    le_antisymm (h₁ n G) (h₂ n G))

lemma HalinSFunction.le_def {f g : HalinSFunction} :
    (f ≤ g) = ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by rfl

/-- Pointwise characterization of `≤` on `HalinSFunction` over `SimpleGraph (Fin n)`. -/
theorem HalinSFunction.le_iff {f g : HalinSFunction} :
    f ≤ g ↔ ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by rfl

/-- Monotonicity of `HalinSFunction.eval` in the S-function argument. -/
theorem HalinSFunction.eval_le_eval {f g : HalinSFunction} (h : f ≤ g) {V : Type*} [Finite V]
    (G : SimpleGraph V) : f.eval G ≤ g.eval G :=
  h (Nat.card V) (G.map (Finite.equivFin V))

/-- `f ≤ g` holds if and only if `f.eval G ≤ g.eval G` for all finite simple graphs `G`. -/
theorem HalinSFunction.le_iff_forall_eval {f g : HalinSFunction} :
    f ≤ g ↔ ∀ {V : Type u} [Finite V] (G : SimpleGraph V), f.eval G ≤ g.eval G :=
  ⟨fun h _ _ G ↦ HalinSFunction.eval_le_eval h G, fun h _ G ↦ by
    have e : G.comap ULift.down.{u} ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
    simpa [e.eval_eq] using h (G.comap ULift.down.{u})⟩

/-- `hadwigerSFunction` is the least Halin S-function. -/
theorem hadwigerSFunction_le (f : HalinSFunction) : hadwigerSFunction ≤ f :=
  fun _ G ↦ by simpa using hadwigerNum_le_eval f G

/-- `treewidthSFunction` is the greatest Halin S-function. -/
theorem le_treewidthSFunction (f : HalinSFunction) : f ≤ treewidthSFunction :=
  fun _ G ↦ by simpa using eval_le_bagWidth f G

private lemma bddAbove_image_onFin (s : Set HalinSFunction) (n : ℕ) (G : SimpleGraph (Fin n)) :
    BddAbove ((fun f : HalinSFunction ↦ f.onFin n G) '' s) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  simpa using f.eval_le_natCard G

private lemma exists_mem_eq_sSup_onFin {s : Set HalinSFunction} (hs : s.Nonempty) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    ∃ f ∈ s, f.onFin n G = sSup ((fun g : HalinSFunction ↦ g.onFin n G) '' s) :=
  Set.mem_image _ _ _ |>.mp (Nat.sSup_mem (hs.image _) (bddAbove_image_onFin s n G))

/-- Pointwise supremum of a nonempty set of Halin S-functions, which remains a Halin S-function
because natural-number values bounded by `n` attain their supremum on `SimpleGraph (Fin n)`. -/
noncomputable def HalinSFunction.sSupOfNonempty {s : Set HalinSFunction} (hs : s.Nonempty) :
    HalinSFunction where
  onFin n G := sSup ((fun f : HalinSFunction ↦ f.onFin n G) '' s)
  onFin_zero G := by
    obtain ⟨f, _, hf⟩ := exists_mem_eq_sSup_onFin hs 0 G
    rw [← hf, f.onFin_zero]
  mono_isMinor {m n H G} h := by
    obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs m H
    rw [← hf]
    exact (f.mono_isMinor h).trans (le_csSup (bddAbove_image_onFin s n G) ⟨f, hfs, rfl⟩)
  onFin_apex {n} G {G'} e := by
    refine le_antisymm ?_ ?_
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs (n + 1) G'
      rw [← hf, f.onFin_apex G e]
      exact Nat.add_le_add_left (le_csSup (bddAbove_image_onFin s n G) ⟨f, hfs, rfl⟩) 1
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs n G
      rw [← hf, ← f.onFin_apex G e]
      exact le_csSup (bddAbove_image_onFin s (n + 1) G') ⟨f, hfs, rfl⟩
  onFin_cliqueSum {k n₁ n₂ m G₁ G₂} g₁ g₂ {G} e := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs m G
      rw [← hf, f.onFin_cliqueSum g₁ g₂ e]
      exact max_le_max (le_csSup (bddAbove_image_onFin s n₁ G₁) ⟨f, hfs, rfl⟩)
        (le_csSup (bddAbove_image_onFin s n₂ G₂) ⟨f, hfs, rfl⟩)
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs n₁ G₁
      rw [← hf]
      exact (le_max_left _ (f.onFin n₂ G₂)).trans
        ((f.onFin_cliqueSum g₁ g₂ e).symm.trans_le
          (le_csSup (bddAbove_image_onFin s m G) ⟨f, hfs, rfl⟩))
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs n₂ G₂
      rw [← hf]
      exact (le_max_right (f.onFin n₁ G₁) _).trans
        ((f.onFin_cliqueSum g₁ g₂ e).symm.trans_le
          (le_csSup (bddAbove_image_onFin s m G) ⟨f, hfs, rfl⟩))

/-- Supremum operation on `HalinSFunction`: pointwise supremum on nonempty sets and
`hadwigerSFunction` on the empty set. -/
noncomputable instance instSupSetHalinSFunction : SupSet HalinSFunction where
  sSup s := @dite HalinSFunction s.Nonempty (Classical.propDecidable s.Nonempty)
    (fun hs ↦ HalinSFunction.sSupOfNonempty hs) (fun _ ↦ hadwigerSFunction)

private lemma isLUB_sSup_halinSFunction (s : Set HalinSFunction) : IsLUB s (sSup s) := by
  classical
  change IsLUB s (if hs : s.Nonempty then HalinSFunction.sSupOfNonempty hs else hadwigerSFunction)
  split_ifs with hs
  · refine ⟨fun f hfs n G ↦ le_csSup (bddAbove_image_onFin s n G) ⟨f, hfs, rfl⟩,
      fun u hu n G ↦ ?_⟩
    obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_onFin hs n G
    change sSup ((fun g : HalinSFunction ↦ g.onFin n G) '' s) ≤ u.onFin n G
    rw [← hf]; exact hu hfs n G
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨by simp, fun u _ ↦ hadwigerSFunction_le u⟩

/-- Complete lattice structure on `HalinSFunction` proved under standard Lean axioms. -/
noncomputable instance instCompleteLatticeHalinSFunction : CompleteLattice HalinSFunction :=
  completeLatticeOfSup HalinSFunction (by exact isLUB_sSup_halinSFunction)

@[simp]
theorem HalinSFunction.bot_eq_hadwigerSFunction :
    (⊥ : HalinSFunction) = hadwigerSFunction :=
  (le_bot_iff.mp (hadwigerSFunction_le ⊥)).symm

@[simp]
theorem HalinSFunction.top_eq_treewidthSFunction :
    (⊤ : HalinSFunction) = treewidthSFunction :=
  (top_le_iff.mp (le_treewidthSFunction ⊤)).symm

/-- Evaluation of `sSup s` for a nonempty family `s` of Halin S-functions is the pointwise
supremum of evaluations. -/
theorem HalinSFunction.sSup_eval_of_nonempty {s : Set HalinSFunction} (hs : s.Nonempty)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (sSup s).eval G = sSup ((fun f : HalinSFunction ↦ f.eval G) '' s) := by
  classical
  change (if h : s.Nonempty then sSupOfNonempty h else hadwigerSFunction).eval G = _
  split_ifs; rfl

/-- Binary join `f ⊔ g` of two Halin S-functions evaluates as pointwise `max`. -/
@[simp]
theorem HalinSFunction.sup_eval (f g : HalinSFunction) {V : Type*} [Finite V]
    (G : SimpleGraph V) : (f ⊔ g).eval G = max (f.eval G) (g.eval G) := by
  have hsup : f ⊔ g = sSup {f, g} := sSup_pair.symm
  rw [hsup, sSup_eval_of_nonempty ⟨f, by simp⟩]
  have himg : (fun h : HalinSFunction ↦ h.eval G) '' ({f, g} : Set HalinSFunction) =
      {f.eval G, g.eval G} := by ext x; simp
  rw [himg, csSup_pair]

/-- Binary meet `f ⊓ g` of two Halin S-functions is bounded above by pointwise `min`. -/
theorem HalinSFunction.inf_eval_le (f g : HalinSFunction) {V : Type*} [Finite V]
    (G : SimpleGraph V) : (f ⊓ g).eval G ≤ min (f.eval G) (g.eval G) :=
  le_min (HalinSFunction.eval_le_eval inf_le_left G)
    (HalinSFunction.eval_le_eval inf_le_right G)

end CompleteLattice

/-! ### 5. Hypothesis-sharpness and strict separation witnesses under standard Lean axioms -/

section SharpnessAndSeparation

/-- Every Halin S-function evaluates the `4`-cycle `cycleGraph 4` to `3`. -/
theorem HalinSFunction.eval_cycleGraph_four (f : HalinSFunction) :
    f.eval (cycleGraph 4) = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := eval_le_bagWidth f (cycleGraph 4)
    rwa [bagWidth_of_nonempty, treewidth_cycleGraph_four] at hle
  · simpa using f.eval_mono_isMinor isStepMinor_completeGraph_fin3_cycleGraph_four.isMinor

/-- **Sharpness of Axiom H2**: `cliqueNum` satisfies **H1**, **H3** (`cliqueNum_apex`), and **H4**
(`cliqueNum_cliqueSum`), yet violates minor isotonicity **H2** because $K_3 \preceq C_4$ while
$\omega(C_4) = 2 < 3 = \omega(K_3)$. -/
theorem cliqueNum_not_minor_monotone_cycleGraph_four :
    IsMinor (completeGraph (Fin 3)) (cycleGraph 4) ∧
      (cycleGraph 4).cliqueNum < (completeGraph (Fin 3)).cliqueNum := by
  refine ⟨isStepMinor_completeGraph_fin3_cycleGraph_four.isMinor, ?_⟩
  have hc3 : (completeGraph (Fin 3)).cliqueNum = 3 := by simp [cliqueNum_top]
  obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNClique_cliqueNum
  have hs_le : s.card ≤ 2 := by
    have h02 : ¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s) := fun ⟨h0, h2⟩ ↦
      (by decide : ¬ (cycleGraph 4).Adj 0 2) (hs.1 h0 h2 (by decide))
    have h13 : ¬ ((1 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := fun ⟨h1, h3⟩ ↦
      (by decide : ¬ (cycleGraph 4).Adj 1 3) (hs.1 h1 h3 (by decide))
    exact (by decide : ∀ t : Finset (Fin 4), ¬ ((0 : Fin 4) ∈ t ∧ (2 : Fin 4) ∈ t) →
      ¬ ((1 : Fin 4) ∈ t ∧ (3 : Fin 4) ∈ t) → t.card ≤ 2) s h02 h13
  have hscard : s.card = (cycleGraph 4).cliqueNum := hs.2
  omega

/-- No Halin S-function agrees with `cliqueNum` on all finite simple graphs. -/
theorem not_exists_halinSFunction_eq_cliqueNum :
    ¬ ∃ f : HalinSFunction, ∀ n (G : SimpleGraph (Fin n)), f.eval G = G.cliqueNum := by
  rintro ⟨f, hf⟩
  have h1 := f.eval_cycleGraph_four
  have h2 := hf 4 (cycleGraph 4)
  have hlt := cliqueNum_not_minor_monotone_cycleGraph_four.2
  have hc3 : (completeGraph (Fin 3)).cliqueNum = 3 := by simp [cliqueNum_top]
  omega

/-- **Sharpness of Axiom H4**: vertex cardinality `Nat.card` satisfies **H1**, **H2**, and **H3**,
yet violates **H4** on the clique-sum $K_2 \oplus_{K_1} K_2 \cong P_3$ of order `3 > max 2 2`. -/
theorem natCard_cliqueSum_completeGraph_fin2_gt_max :
    ∃ g : Copy (completeGraph (Fin 1)) (completeGraph (Fin 2)),
      Nat.card (Quotient (amalgSetoid g g)) = 3 ∧
        max (Nat.card (Fin 2)) (Nat.card (Fin 2)) = 2 := by
  let g : Copy (completeGraph (Fin 1)) (completeGraph (Fin 2)) :=
    { toHom :=
        { toFun := fun _ ↦ 0
          map_rel' := fun {a b} h ↦ (h (Subsingleton.elim a b)).elim }
      injective' := fun a b _ ↦ Subsingleton.elim a b }
  refine ⟨g, ?_, by simp⟩
  let eqv : Quotient (amalgSetoid g g) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun x : Fin 2 ⊕ Fin 2 ↦
        match x with | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 0 | .inr 1 => 2)
        (fun a b hab ↦ by
          change (amalgSetoid g g).r a b at hab
          rw [amalgSetoid_rel_iff_of_injective g.injective g.injective] at hab
          rcases hab with rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> rfl)
      invFun := fun | 0 => amalgInl g g 0 | 1 => amalgInl g g 1 | 2 => amalgInr g g 1
      left_inv := fun q ↦ by
        rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · fin_cases x <;> simp [amalgInl_def]
        · fin_cases y
          · simp only [Fin.zero_eta, amalgInr_def, Quotient.lift_mk]
            exact (amalgInl_apply_f₁_eq_amalgInr g g 0).trans (congrFun (amalgInr_def g g) 0)
          · simp [amalgInr_def]
      right_inv := fun i ↦ by fin_cases i <;> simp [amalgInl_def, amalgInr_def] }
  simpa using Nat.card_congr eqv

/-- No Halin S-function agrees with vertex cardinality on all finite simple graphs. -/
theorem not_exists_halinSFunction_eq_natCard :
    ¬ ∃ f : HalinSFunction, ∀ n (G : SimpleGraph (Fin n)), f.eval G = n := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 (⊥ : SimpleGraph (Fin 2))
  have h2 := eval_le_bagWidth f (⊥ : SimpleGraph (Fin 2))
  rw [bagWidth_of_nonempty, treewidth_bot] at h2
  omega

/-- The octahedron graph $(C_4 \star \overline{K}_2)$ has Hadwiger number `4`. -/
theorem hadwigerNum_cycleGraph_four_join_bot_fin2 :
    ((cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))).hadwigerNum = 4 := by
  classical
  set O := (cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    obtain ⟨B, hB⟩ :=
      (isMinor_iff _ _).mp ((hasCliqueMinor_iff _ _).mp (le_hadwigerNum_iff.mp hgt))
    let Bf : Fin 5 → Finset (Fin 4 ⊕ Fin 2) := fun i ↦ (B i).toFinset
    have hpos : ∀ i : Fin 5, 1 ≤ (Bf i).card := fun i ↦
      let ⟨x, hx⟩ := (isMinorModel_iff _ _ _).mp hB |>.1 i
      Finset.one_le_card.mpr ⟨x, Set.mem_toFinset.mpr hx⟩
    have hdisj : Pairwise fun i j ↦ Disjoint (Bf i) (Bf j) := fun _ _ hij ↦
      Finset.disjoint_coe.mp (by simpa [Bf] using hB.disjoint hij)
    have hsum_le : ∑ i : Fin 5, (Bf i).card ≤ 6 :=
      (Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)).symm.trans_le
        ((Finset.card_le_univ _).trans_eq (by decide))
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, ∀ i ≠ i₀, (Bf i).card = 1 := by
      by_cases hex : ∃ i₀ : Fin 5, 2 ≤ (Bf i₀).card
      · obtain ⟨i₀, hc₀⟩ := hex; refine ⟨i₀, fun i hne ↦ ?_⟩; by_contra! hne1
        have hc₁ : 2 ≤ (Bf i).card := by have := hpos i; omega
        have hsub : ({i₀, i} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard3 : (Finset.univ \ ({i₀, i} : Finset (Fin 5))).card = 3 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne.symm]; decide
        have hrest : 3 ≤ ∑ j ∈ Finset.univ \ {i₀, i}, (Bf j).card :=
          (by simp [hcard3] : 3 = ∑ _j ∈ Finset.univ \ {i₀, i}, 1).trans_le
            (Finset.sum_le_sum fun j _ ↦ hpos j)
        rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne.symm] at hsum_le; omega
      · push Not at hex; exact ⟨0, fun i _ ↦ le_antisymm (Nat.lt_succ_iff.mp (hex i)) (hpos i)⟩
    let emb : Fin 4 ↪ Fin 5 := i₀.succAboveEmb
    have hcard1 : ∀ k : Fin 4, (Bf (emb k)).card = 1 :=
      fun k ↦ hi₀ (emb k) (Fin.succAbove_ne i₀ k)
    let w : Fin 4 → Fin 4 ⊕ Fin 2 := fun k ↦ (Finset.card_eq_one.mp (hcard1 k)).choose
    have hw_eq : ∀ k : Fin 4, B (emb k) = {w k} := fun k ↦ by
      ext x; simpa [Bf] using Finset.ext_iff.mp (Finset.card_eq_one.mp (hcard1 k)).choose_spec x
    let col : Fin 4 ⊕ Fin 2 → Fin 3
      | .inl i => ⟨i.val % 2, by omega⟩
      | .inr _ => 2
    have hC4_col : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → i.val % 2 ≠ j.val % 2 := by decide
    have hproper : ∀ {x y}, O.Adj x y → col x ≠ col y := by
      rintro (i | a) (j | b) hxy
      · exact fun heq ↦ hC4_col i j (join_adj_inl.mp hxy) (congrArg Fin.val heq)
      · fin_cases i <;> simp [col]
      · fin_cases j <;> simp [col]
      · exact (bot_adj _ _ |>.mp (join_adj_inr.mp hxy)).elim
    obtain ⟨k₁, k₂, hne, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt (col ∘ w) (by decide)
    obtain ⟨x, hx, y, hy, hxy⟩ := (isMinorModel_iff _ _ _).mp hB |>.2.2.2 (emb.injective.ne hne)
    rw [hw_eq k₁, Set.mem_singleton_iff] at hx; rw [hw_eq k₂, Set.mem_singleton_iff] at hy
    subst hx hy; exact hproper hxy hcol
  · have hemb : (cycleGraph 4).join (completeGraph (Fin 1)) ↪g O :=
      Embedding.join Embedding.refl
        { toFun := fun _ ↦ 0, inj' := fun a b _ ↦ Subsingleton.elim a b
          map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
    have hmin : IsMinor ((cycleGraph 4).join (completeGraph (Fin 1))) O :=
      IsMinor.of_injective_of_adj hemb.injective fun _ _ h ↦ hemb.map_adj_iff.mpr h
    have hc4 : 3 ≤ (cycleGraph 4).hadwigerNum := le_hadwigerNum_iff.mpr
      ((hasCliqueMinor_iff _ _).mpr isStepMinor_completeGraph_fin3_cycleGraph_four.isMinor)
    have hapex := hadwigerNum_apex (cycleGraph 4); have hle := hmin.hadwigerNum_le; omega

private lemma eval_join_completeGraph_fin (f : HalinSFunction) {V : Type*} [Finite V]
    (G : SimpleGraph V) (n : ℕ) :
    f.eval (G.join (completeGraph (Fin n))) = n + f.eval G := by
  induction n with
  | zero =>
    have e0 : G.join (completeGraph (Fin 0)) ≃g G :=
      { toEquiv :=
          { toFun := fun | .inl u => u | .inr w => w.elim0, invFun := Sum.inl
            left_inv := fun | .inl _ => rfl | .inr w => w.elim0, right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {a b} ↦ match a, b with
          | .inl _, .inl _ => by simp
          | .inl _, .inr z => z.elim0
          | .inr w, _ => w.elim0 }
    simpa using e0.eval_eq f
  | succ n ih =>
    have eAss : G.join (completeGraph (Fin (n + 1))) ≃g
        (G.join (completeGraph (Fin n))).join (completeGraph (Fin 1)) :=
      (Iso.joinCongr Iso.refl (isoCompleteGraphFinSuccJoin n)).trans Iso.joinAssoc.symm
    rw [eAss.eval_eq f, f.eval_apex, ih]; omega

/-- The octahedron graph $(C_4 \star \overline{K}_2)$ has bag-width `5` (treewidth `4`). -/
theorem bagWidth_cycleGraph_four_join_bot_fin2 :
    ((cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))).bagWidth = 5 := by
  set O := (cycleGraph 4).join (⊥ : SimpleGraph (Fin 2))
  refine le_antisymm ?_ ?_
  · have hle : O ≤ (completeGraph (Fin 4)).join (⊥ : SimpleGraph (Fin 2)) := by
      rintro (i | a) (j | b) hxy
      · exact join_adj_inl.mpr ((cycleGraph 4).ne_of_adj (join_adj_inl.mp hxy))
      · exact join_adj_inl_inr i b
      · exact join_adj_inr_inl a j
      · exact join_adj_inr.mpr (join_adj_inr.mp hxy)
    have hbw1 :
        O.bagWidth ≤ ((completeGraph (Fin 4)).join (⊥ : SimpleGraph (Fin 2))).bagWidth := by
      simpa using treewidthSFunction.eval_mono_le hle
    have hbw2 : ((completeGraph (Fin 4)).join (⊥ : SimpleGraph (Fin 2))).bagWidth = 5 := by
      rw [← treewidthSFunction_eval,
        (Iso.joinComm : (completeGraph (Fin 4)).join (⊥ : SimpleGraph (Fin 2)) ≃g _).eval_eq,
        eval_join_completeGraph_fin, treewidthSFunction_eval, bagWidth_of_nonempty, treewidth_bot]
    omega
  · rw [bagWidth_of_nonempty]; by_contra! hlt
    obtain ⟨G', hOG', hG'ch, hG'cl⟩ :=
      treewidth_le_iff_exists_isChordal_supergraph.mp (by omega : O.treewidth ≤ 3)
    by_cases h_inr : G'.Adj (Sum.inr 0) (Sum.inr 1)
    · let GL : SimpleGraph (Fin 4) := G'.comap Sum.inl
      have hC4 : cycleGraph 4 ≤ GL := fun _ _ h ↦ hOG' (join_adj_inl.mpr h)
      have hGLch : GL.IsChordal :=
        (Embedding.comap ⟨Sum.inl, Sum.inl_injective⟩ G').isChordal hG'ch
      have hGLcl : 3 ≤ GL.cliqueNum := by
        have htw2 : 2 ≤ GL.treewidth := treewidth_cycleGraph_four ▸ treewidth_mono hC4
        have := hGLch.treewidth_eq_cliqueNum_sub_one; omega
      obtain ⟨s, hs⟩ := GL.exists_isNClique_cliqueNum
      let s' : Finset (Fin 4 ⊕ Fin 2) :=
        s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0, Sum.inr 1}
      have hs'_cl : G'.IsClique (s' : Set (Fin 4 ⊕ Fin 2)) := by
        rintro (u | a) hx (v | b) hy hxy
        · simp only [s', Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
            Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_image, Finset.mem_coe,
            Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false,
            exists_eq_right] at hx hy
          exact hs.1 hx hy fun h ↦ hxy (congrArg Sum.inl h)
        · exact hOG' (join_adj_inl_inr u b)
        · exact hOG' (join_adj_inr_inl a v)
        · fin_cases a <;> fin_cases b
          · exact (hxy rfl).elim
          · exact h_inr
          · exact h_inr.symm
          · exact (hxy rfl).elim
      have hs'_card : s'.card = GL.cliqueNum + 2 := by
        rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_pair (by decide), hs.2]
        simp [Finset.disjoint_left]
      have := hs'_card ▸ hs'_cl.card_le_cliqueNum; omega
    · have hall : ∀ i j : Fin 4, i ≠ j → G'.Adj (Sum.inl i) (Sum.inl j) := by
        intro i j hij; by_contra hnij
        have hnij' : ¬ G'.Adj (Sum.inl j) (Sum.inl i) := fun h ↦ hnij h.symm
        have h_inr' : ¬ G'.Adj (Sum.inr 1) (Sum.inr 0) := fun h ↦ h_inr h.symm
        let f4 : Fin 4 → Fin 4 ⊕ Fin 2
          | 0 => Sum.inl i | 1 => Sum.inr 0 | 2 => Sum.inl j | 3 => Sum.inr 1
        have hc4 : ∀ x y : Fin 4, (cycleGraph 4).Adj x y ↔
            (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨
            (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨ (x = 3 ∧ y = 2) := by decide
        let emb : cycleGraph 4 ↪g G' :=
          { toFun := f4, inj' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [f4]
            map_rel_iff' := fun {a b} ↦ by
              change G'.Adj (f4 a) (f4 b) ↔ (cycleGraph 4).Adj a b; rw [hc4]
              fin_cases a <;> fin_cases b <;>
                simp [f4, hOG' (join_adj_inl_inr i 0), hOG' (join_adj_inl_inr i 1),
                  hOG' (join_adj_inl_inr j 0), hOG' (join_adj_inl_inr j 1),
                  hOG' (join_adj_inr_inl 0 i), hOG' (join_adj_inr_inl 0 j),
                  hOG' (join_adj_inr_inl 1 i), hOG' (join_adj_inr_inl 1 j),
                  hnij, hnij', h_inr, h_inr'] }
        exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG'ch 4 (by omega)).false emb
      let s5 : Finset (Fin 4 ⊕ Fin 2) :=
        {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 0}
      have hs5_cl : G'.IsClique (s5 : Set (Fin 4 ⊕ Fin 2)) := by
        rintro (i | a) hx (j | b) hy hxy
        · exact hall i j fun h ↦ hxy (congrArg Sum.inl h)
        · exact hOG' (join_adj_inl_inr i b)
        · exact hOG' (join_adj_inr_inl a j)
        · simp only [s5, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hx hy
          exact (hxy (by rw [hx, hy])).elim
      have hs5_card : s5.card = 5 := by decide
      have := hs5_card ▸ hs5_cl.card_le_cliqueNum; omega

/-- Strict separation between the least and greatest Halin S-functions (`⊥ < ⊤`), witnessed by the
octahedron graph $C_4 \star \overline{K}_2$. -/
theorem hadwigerSFunction_lt_treewidthSFunction :
    hadwigerSFunction < treewidthSFunction := by
  refine lt_of_le_of_ne (hadwigerSFunction_le treewidthSFunction) fun heq ↦ ?_
  have h := congrArg
    (fun f : HalinSFunction ↦ f.eval ((cycleGraph 4).join (⊥ : SimpleGraph (Fin 2)))) heq
  simp only [hadwigerSFunction_eval, treewidthSFunction_eval,
    hadwigerNum_cycleGraph_four_join_bot_fin2, bagWidth_cycleGraph_four_join_bot_fin2] at h
  omega

/-- The lattice of Halin S-functions is nontrivial. -/
instance instNontrivialHalinSFunction : Nontrivial HalinSFunction :=
  ⟨⟨hadwigerSFunction, treewidthSFunction, hadwigerSFunction_lt_treewidthSFunction.ne⟩⟩

end SharpnessAndSeparation

end SimpleGraph
