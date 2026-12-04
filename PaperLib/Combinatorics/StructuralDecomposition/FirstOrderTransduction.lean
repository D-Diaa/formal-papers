module

public import Mathlib.ModelTheory.Graph
public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeed
import CslibFrontier.Logics.FirstOrder.Interpretation
import Mathlib.Tactic.FinCases

/-!
# Relational Graph Signatures and First-Order Graph Transductions

This module formalizes relational first-order graph transductions over `FirstOrder.Language`
(`Bonnet, Kim, Thomassé, and Watrigant, J. ACM 2022`), including the relational signature
`graphWithColors t` with `t` unary color predicates, one binary adjacency predicate, and one
binary clone-equivalence predicate (`sameOrigin`), `m`-copy blowups, nondeterministic colorings,
symmetric irreflexive binary formula interpretations, and induced-subgraph closures on
`PaperLib.SimpleGraph.GraphFamily` under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.GraphWithColorsRel`, `PaperLib.SimpleGraph.graphWithColors`,
  `PaperLib.SimpleGraph.graphToGraphWithColors`, `PaperLib.SimpleGraph.coloredEqvGraphStructure`,
  `PaperLib.SimpleGraph.coloredGraphStructure`, `PaperLib.SimpleGraph.copiedGraphStructure`:
  relational first-order language of colored graphs with clone equivalence and its canonical
  structures.
* `PaperLib.SimpleGraph.blowupGraph`, `PaperLib.SimpleGraph.FirstOrderGraphTransduction`,
  `PaperLib.SimpleGraph.FirstOrderGraphTransduction.WellFormed`,
  `PaperLib.SimpleGraph.FirstOrderGraphTransduction.interpret`,
  `PaperLib.SimpleGraph.FirstOrderGraphTransduction.applyFamily`,
  `PaperLib.SimpleGraph.IsFOTransductionOf`: first-order graph transductions on graph families.
* `PaperLib.SimpleGraph.bipartiteDoubleCover`, `PaperLib.SimpleGraph.bipartiteDoubleCoverFamily`,
  `PaperLib.SimpleGraph.formulaGraph`, `PaperLib.SimpleGraph.formulaGraphFamily`: bipartite double
  covers $\mathrm{bip}(G)$ and first-order formula interpretations $G^\phi$.

## Main results

* `PaperLib.SimpleGraph.FirstOrderGraphTransduction.applyFamily_isHereditary`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.refl`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.mono`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.mono_right`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.trans`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure_left`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure_right`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure_left_iff`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure_right_iff`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure_self`,
  `PaperLib.SimpleGraph.IsFOTransductionOf.hereditaryClosure`: structural closure properties of
  first-order graph transductions.
* `PaperLib.SimpleGraph.isFOTransductionOf_hereditaryClosure_bipartiteDoubleCoverFamily`: for every
  graph family `ℱ`, the hereditary closure of `bipartiteDoubleCoverFamily ℱ` is a valid first-order
  transduction of `ℱ`.
* `PaperLib.SimpleGraph.formulaGraph_adj_iff_of_symm`,
  `PaperLib.SimpleGraph.isFOTransductionOf_formulaGraphFamily`: for every binary graph formula `φ`,
  `formulaGraphFamily ℱ φ` is a valid first-order transduction of `ℱ`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Section 8, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

/-- Relation symbols for the language of simple graphs equipped with `t` unary color predicates,
one binary adjacency predicate, and one binary clone-equivalence (`sameOrigin`) predicate. -/
inductive GraphWithColorsRel (t : ℕ) : ℕ → Type
  | color : Fin t → GraphWithColorsRel t 1
  | adj : GraphWithColorsRel t 2
  | sameOrigin : GraphWithColorsRel t 2
  deriving DecidableEq

/-- First-order relational language consisting of `t` unary color predicates, one binary
adjacency predicate, and one binary clone-equivalence predicate. -/
@[expose]
def graphWithColors (t : ℕ) : FirstOrder.Language where
  Functions _ := Empty
  Relations := GraphWithColorsRel t

/-- Canonical language homomorphism embedding `FirstOrder.Language.graph` into
`graphWithColors t`. -/
@[expose]
def graphToGraphWithColors (t : ℕ) : FirstOrder.Language.graph →ᴸ graphWithColors t where
  onFunction := fun {_} f ↦ isEmptyElim f
  onRelation := fun
    | _, .adj => .adj

/-- General `(graphWithColors t).Structure` on `V` induced by `G : SimpleGraph V`, a binary
clone-equivalence relation `sameOrigin : V → V → Prop`, and unary colors `c : Fin t → Set V`. -/
@[expose, instance_reducible]
def coloredEqvGraphStructure {V : Type*} {t : ℕ} (G : SimpleGraph V)
    (sameOrigin : V → V → Prop) (c : Fin t → Set V) :
    (graphWithColors t).Structure V where
  funMap := fun {_} f _ ↦ Empty.elim f
  RelMap := fun {_} r xs ↦
    match r with
    | .color i => xs 0 ∈ c i
    | .adj => G.Adj (xs 0) (xs 1)
    | .sameOrigin => sameOrigin (xs 0) (xs 1)

/-- Canonical `(graphWithColors t).Structure` on `V` induced by `G : SimpleGraph V` and `t` unary
subsets `c : Fin t → Set V`, interpreting `sameOrigin` as vertex equality. -/
@[expose, instance_reducible]
def coloredGraphStructure {V : Type*} {t : ℕ} (G : SimpleGraph V) (c : Fin t → Set V) :
    (graphWithColors t).Structure V :=
  coloredEqvGraphStructure G (· = ·) c

/-- The `m`-copy blowup of `G : SimpleGraph V` on `V × Fin m`, in which `(u, i)` and `(v, j)` are
adjacent if and only if `G.Adj u v`. -/
@[expose]
def blowupGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

@[simp]
theorem blowupGraph_adj {V : Type*} (G : SimpleGraph V) (m : ℕ) (p q : V × Fin m) :
    (blowupGraph G m).Adj p q ↔ G.Adj p.1 q.1 := Iff.rfl

/-- Canonical `(graphWithColors t).Structure` on the `m`-copy blowup `V × Fin m` of
`G : SimpleGraph V` with unary colors `c : Fin t → Set (V × Fin m)`, interpreting adjacency as
`(blowupGraph G m).Adj` and `sameOrigin` as `(xs 0).1 = (xs 1).1`. -/
@[expose, instance_reducible]
def copiedGraphStructure {V : Type*} {t : ℕ} (G : SimpleGraph V) (m : ℕ)
    (c : Fin t → Set (V × Fin m)) :
    (graphWithColors t).Structure (V × Fin m) :=
  coloredEqvGraphStructure (blowupGraph G m) (fun p q ↦ p.1 = q.1) c

/-- Specification of a first-order graph transduction: an `m`-copy blowup parameter `blowup`,
`numColors` unary color predicates, and a binary first-order formula `formula` in
`graphWithColors numColors`. -/
structure FirstOrderGraphTransduction where
  /-- Number of vertex copies per input vertex in the blowup step. -/
  blowup : ℕ
  /-- Number of nondeterministically chosen unary color relations. -/
  numColors : ℕ
  /-- Binary FO formula defining the interpreted edge relation. -/
  formula : (graphWithColors numColors).Formula (Fin 2)

namespace FirstOrderGraphTransduction

/-- Well-formedness of a `FirstOrderGraphTransduction`: `blowup ≥ 1` and `formula` is symmetric
and irreflexive on every valid `blowup`-copied colored graph structure `copiedGraphStructure`. -/
@[expose]
def WellFormed.{u} (T : FirstOrderGraphTransduction) : Prop :=
  0 < T.blowup ∧
    (∀ {W : Type u} (G : SimpleGraph W) (c : Fin T.numColors → Set (W × Fin T.blowup))
      (a b : W × Fin T.blowup),
      @FirstOrder.Language.Formula.Realize _ (W × Fin T.blowup)
        (copiedGraphStructure G T.blowup c) _ T.formula ![a, b] ↔
        @FirstOrder.Language.Formula.Realize _ (W × Fin T.blowup)
          (copiedGraphStructure G T.blowup c) _ T.formula ![b, a]) ∧
    (∀ {W : Type u} (G : SimpleGraph W) (c : Fin T.numColors → Set (W × Fin T.blowup))
      (a : W × Fin T.blowup),
      ¬@FirstOrder.Language.Formula.Realize _ (W × Fin T.blowup)
        (copiedGraphStructure G T.blowup c) _ T.formula ![a, a])

/-- The simple graph interpreted by a well-formed transduction `T` on `G : SimpleGraph V` with unary
coloring `c : Fin T.numColors → Set (V × Fin T.blowup)`. -/
@[expose]
def interpret.{u} (T : FirstOrderGraphTransduction) (hT : T.WellFormed.{u}) {V : Type u}
    (G : SimpleGraph V) (c : Fin T.numColors → Set (V × Fin T.blowup)) :
    SimpleGraph (V × Fin T.blowup) where
  Adj p q :=
    @FirstOrder.Language.Formula.Realize _ (V × Fin T.blowup)
      (copiedGraphStructure G T.blowup c) _ T.formula ![p, q]
  symm := ⟨fun p q h ↦ (hT.2.1 G c p q).mp h⟩
  loopless := ⟨fun p h ↦ hT.2.2 G c p h⟩

/-- Image of a `GraphFamily` under a well-formed first-order graph transduction `T` (including the
final induced-subgraph operation and isomorphism closure). -/
@[expose]
def applyFamily (T : FirstOrderGraphTransduction) (hT : T.WellFormed.{0}) (ℱ : GraphFamily) :
    GraphFamily where
  slice n :=
    {H : SimpleGraph (Fin n) |
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)), G ∈ ℱ.slice m ∧
        ∃ (c : Fin T.numColors → Set (Fin m × Fin T.blowup))
          (S : Set (Fin m × Fin T.blowup)),
          Nonempty (H ≃g (T.interpret hT G c).induce S)}
  iso_closed := by
    rintro n H₁ H₂ ⟨e⟩
    constructor
    · rintro ⟨m, G, hG, c, S, ⟨f⟩⟩
      exact ⟨m, G, hG, c, S, ⟨e.symm.trans f⟩⟩
    · rintro ⟨m, G, hG, c, S, ⟨f⟩⟩
      exact ⟨m, G, hG, c, S, ⟨e.trans f⟩⟩

/-- For every well-formed transduction `T` and graph family `ℱ`, `T.applyFamily hT ℱ` is
hereditary. -/
theorem applyFamily_isHereditary (T : FirstOrderGraphTransduction) (hT : T.WellFormed.{0})
    (ℱ : GraphFamily) : (T.applyFamily hT ℱ).IsHereditary := by
  rintro k n H G ⟨emb⟩ ⟨m, G₀, hG₀, c, S, ⟨e⟩⟩
  let embT : H ↪g T.interpret hT G₀ c :=
    (SimpleGraph.Embedding.induce S).comp (e.toEmbedding.comp emb)
  refine ⟨m, G₀, hG₀, c, Set.range embT, ⟨?_⟩⟩
  exact
    { toEquiv := Equiv.ofInjective embT embT.injective
      map_rel_iff' := fun {_ _} ↦ embT.map_rel_iff }

end FirstOrderGraphTransduction

/-- A graph family `𝒟` is a *first-order transduction* of `𝒞` if `𝒟 ≤ T.applyFamily hT 𝒞` for some
well-formed `FirstOrderGraphTransduction` `T`. -/
@[expose]
def IsFOTransductionOf (𝒟 𝒞 : GraphFamily) : Prop :=
  ∃ (T : FirstOrderGraphTransduction) (hT : T.WellFormed.{0}), 𝒟 ≤ T.applyFamily hT 𝒞

/-! ### Structural API for `IsFOTransductionOf` -/

private lemma graphWithColors_isRelational (t : ℕ) : (graphWithColors t).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private def castTermRel {t₁ t₂ : ℕ} {β : Type*} :
    (graphWithColors t₁).Term β → (graphWithColors t₂).Term β
  | .var x => .var x
  | .func f _ => Empty.elim f

private noncomputable def liftRel {t₁ t : ℕ} (colMap : Fin t₁ → Fin t)
    {α : Type*} {k l : ℕ} (R : (graphWithColors t₁).Relations l)
    (ts : Fin l → (graphWithColors t₁).Term (α ⊕ Fin k)) :
    (graphWithColors t).BoundedFormula α k :=
  match (R : GraphWithColorsRel t₁ l), ts with
  | .color i, ts =>
    FirstOrder.Language.BoundedFormula.rel
      (GraphWithColorsRel.color (colMap i) : (graphWithColors t).Relations 1)
      (fun j ↦ (castTermRel (ts j) : (graphWithColors t).Term _))
  | .adj, ts =>
    FirstOrder.Language.BoundedFormula.rel
      (GraphWithColorsRel.adj : (graphWithColors t).Relations 2)
      (fun j ↦ (castTermRel (ts j) : (graphWithColors t).Term _))
  | .sameOrigin, ts =>
    FirstOrder.Language.BoundedFormula.rel
      (GraphWithColorsRel.sameOrigin : (graphWithColors t).Relations 2)
      (fun j ↦ (castTermRel (ts j) : (graphWithColors t).Term _))

private noncomputable def liftOuterFormula {t₁ t : ℕ}
    (colMap : Fin t₁ → Fin t)
    (eq₂ : (graphWithColors t).Formula (Fin 2)) {α : Type*} :
    ∀ {k : ℕ}, (graphWithColors t₁).BoundedFormula α k →
      (graphWithColors t).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal s₁ s₂ =>
    (eq₂.subst ![castTermRel s₁, castTermRel s₂]).relabel id
  | _, .rel R ts => liftRel colMap R ts
  | _, .imp φ ψ =>
    .imp (liftOuterFormula colMap eq₂ φ) (liftOuterFormula colMap eq₂ ψ)
  | _, .all φ => .all (liftOuterFormula colMap eq₂ φ)

private lemma realize_liftOuterFormula {t₁ t m₁ m : ℕ} {V W : Type*}
    (G : SimpleGraph V) (c₁ : Fin t₁ → Set (V × Fin m₁)) (c : Fin t → Set (V × Fin m))
    (colMap : Fin t₁ → Fin t) (eq₂ : (graphWithColors t).Formula (Fin 2))
    (π : V × Fin m → V × Fin m₁) (hπ_surj : Function.Surjective π)
    (hπ_fst : ∀ p : V × Fin m, (π p).1 = p.1)
    (hcol : ∀ i p, p ∈ c (colMap i) ↔ π p ∈ c₁ i)
    (heq₂ : ∀ p q : V × Fin m,
      @FirstOrder.Language.Formula.Realize _ (V × Fin m) (copiedGraphStructure G m c) _ eq₂
        ![p, q] ↔ π p = π q)
    {k : ℕ} (φ : (graphWithColors t₁).BoundedFormula W k)
    (v : W → V × Fin m) (xs : Fin k → V × Fin m) :
    @FirstOrder.Language.BoundedFormula.Realize _ (V × Fin m)
      (copiedGraphStructure G m c) _ _ (liftOuterFormula colMap eq₂ φ) v xs ↔
    @FirstOrder.Language.BoundedFormula.Realize _ (V × Fin m₁)
      (copiedGraphStructure G m₁ c₁) _ _ φ (π ∘ v) (π ∘ xs) := by
  let _ : (graphWithColors t).Structure (V × Fin m) := copiedGraphStructure G m c
  let _ : (graphWithColors t₁).Structure (V × Fin m₁) := copiedGraphStructure G m₁ c₁
  induction φ with
  | falsum => rfl
  | @equal k s₁ s₂ =>
    have h0 : xs ∘ (Fin.natAdd k : Fin 0 → Fin (k + 0)) = default := Subsingleton.elim _ _
    have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ id = Sum.elim v xs := rfl
    change (@FirstOrder.Language.BoundedFormula.Realize (graphWithColors t) (V × Fin m)
        (copiedGraphStructure G m c) W k
        ((eq₂.subst ![castTermRel s₁, castTermRel s₂]).relabel id) v xs) ↔ _
    rw [FirstOrder.Language.BoundedFormula.realize_relabel, h0, h1,
      FirstOrder.Language.BoundedFormula.realize_subst]
    have htup : (fun a : Fin 2 ↦
        @FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
          (copiedGraphStructure G m c) _ (Sum.elim v xs)
          (![castTermRel s₁, castTermRel s₂] a)) =
        ![@FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
            (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s₁),
          @FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
            (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s₂)] := by
      funext a; fin_cases a <;> rfl
    change FirstOrder.Language.Formula.Realize eq₂ _ ↔ _
    rw [htup, heq₂]
    have hreal : ∀ s : (graphWithColors t₁).Term (W ⊕ Fin k),
        π (@FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
          (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s)) =
        @FirstOrder.Language.Term.realize (graphWithColors t₁) (V × Fin m₁)
          (copiedGraphStructure G m₁ c₁) _ (Sum.elim (π ∘ v) (π ∘ xs)) s := by
      intro s
      cases s with
      | var x => rcases x with w | j <;> rfl
      | func f _ => exact Empty.elim f
    change π (@FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
        (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s₁)) =
        π (@FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
          (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s₂)) ↔ _
    rw [hreal s₁, hreal s₂]
    rfl
  | @rel k l R ts =>
    have hreal : ∀ s : (graphWithColors t₁).Term (W ⊕ Fin k),
        π (@FirstOrder.Language.Term.realize (graphWithColors t) (V × Fin m)
          (copiedGraphStructure G m c) _ (Sum.elim v xs) (castTermRel s)) =
        @FirstOrder.Language.Term.realize (graphWithColors t₁) (V × Fin m₁)
          (copiedGraphStructure G m₁ c₁) _ (Sum.elim (π ∘ v) (π ∘ xs)) s := by
      intro s
      cases s with
      | var x => rcases x with w | j <;> rfl
      | func f _ => exact Empty.elim f
    cases R with
    | color i =>
      change @FirstOrder.Language.Term.realize _ (V × Fin m) (copiedGraphStructure G m c) _
          (Sum.elim v xs) (castTermRel (ts 0)) ∈ c (colMap i) ↔
        @FirstOrder.Language.Term.realize _ (V × Fin m₁) (copiedGraphStructure G m₁ c₁) _
          (Sum.elim (π ∘ v) (π ∘ xs)) (ts 0) ∈ c₁ i
      rw [hcol, hreal (ts 0)]
    | adj =>
      change G.Adj
          (@FirstOrder.Language.Term.realize _ (V × Fin m) (copiedGraphStructure G m c) _
            (Sum.elim v xs) (castTermRel (ts 0))).1
          (@FirstOrder.Language.Term.realize _ (V × Fin m) (copiedGraphStructure G m c) _
            (Sum.elim v xs) (castTermRel (ts 1))).1 ↔
        G.Adj
          (@FirstOrder.Language.Term.realize _ (V × Fin m₁) (copiedGraphStructure G m₁ c₁) _
            (Sum.elim (π ∘ v) (π ∘ xs)) (ts 0)).1
          (@FirstOrder.Language.Term.realize _ (V × Fin m₁) (copiedGraphStructure G m₁ c₁) _
            (Sum.elim (π ∘ v) (π ∘ xs)) (ts 1)).1
      rw [← hπ_fst, ← hπ_fst, hreal (ts 0), hreal (ts 1)]
    | sameOrigin =>
      change (@FirstOrder.Language.Term.realize _ (V × Fin m) (copiedGraphStructure G m c) _
            (Sum.elim v xs) (castTermRel (ts 0))).1 =
          (@FirstOrder.Language.Term.realize _ (V × Fin m) (copiedGraphStructure G m c) _
            (Sum.elim v xs) (castTermRel (ts 1))).1 ↔
        (@FirstOrder.Language.Term.realize _ (V × Fin m₁) (copiedGraphStructure G m₁ c₁) _
            (Sum.elim (π ∘ v) (π ∘ xs)) (ts 0)).1 =
          (@FirstOrder.Language.Term.realize _ (V × Fin m₁) (copiedGraphStructure G m₁ c₁) _
            (Sum.elim (π ∘ v) (π ∘ xs)) (ts 1)).1
      rw [← hπ_fst, ← hπ_fst, hreal (ts 0), hreal (ts 1)]
  | imp φ ψ ih₁ ih₂ =>
    change ((liftOuterFormula colMap eq₂ φ).Realize v xs →
        (liftOuterFormula colMap eq₂ ψ).Realize v xs) ↔
      (φ.Realize (π ∘ v) (π ∘ xs) → ψ.Realize (π ∘ v) (π ∘ xs))
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | @all k φ ih =>
    simp only [liftOuterFormula, FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro h q
      obtain ⟨p, rfl⟩ := hπ_surj q
      have hsnoc : π ∘ Fin.snoc xs p = Fin.snoc (π ∘ xs) (π p) := by
        funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc]
      exact hsnoc ▸ (ih (Fin.snoc xs p)).mp (h p)
    · intro h p
      have hsnoc : π ∘ Fin.snoc xs p = Fin.snoc (π ∘ xs) (π p) := by
        funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc]
      exact (ih (Fin.snoc xs p)).mpr (hsnoc ▸ h (π p))

private noncomputable def irreflFormula {t : ℕ}
    (ψ : (graphWithColors t).Formula (Fin 2)) : (graphWithColors t).Formula (Fin 2) :=
  ψ ⊓ ((FirstOrder.Language.Term.var 0).equal (FirstOrder.Language.Term.var 1)).not

private noncomputable def symmetrizeIrreflFormula {t : ℕ}
    (raw : (graphWithColors t).Formula (Fin 2)) : (graphWithColors t).Formula (Fin 2) :=
  irreflFormula (raw ⊔ raw.relabel ![1, 0])

private lemma realize_symmetrizeIrreflFormula {W : Type*} {t m : ℕ} (G : SimpleGraph W)
    (c : Fin t → Set (W × Fin m)) (raw : (graphWithColors t).Formula (Fin 2))
    (a b : W × Fin m) :
    @FirstOrder.Language.Formula.Realize _ (W × Fin m) (copiedGraphStructure G m c) _
        (symmetrizeIrreflFormula raw) ![a, b] ↔
      ((@FirstOrder.Language.Formula.Realize _ (W × Fin m) (copiedGraphStructure G m c) _
          raw ![a, b] ∨
        @FirstOrder.Language.Formula.Realize _ (W × Fin m) (copiedGraphStructure G m c) _
          raw ![b, a]) ∧ a ≠ b) := by
  let _ : (graphWithColors t).Structure (W × Fin m) := copiedGraphStructure G m c
  have hswap : (![a, b] ∘ (![1, 0] : Fin 2 → Fin 2)) = ![b, a] := by
    funext i; fin_cases i <;> rfl
  simp only [symmetrizeIrreflFormula, irreflFormula, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.Formula.realize_sup, FirstOrder.Language.Formula.realize_not,
    FirstOrder.Language.Formula.realize_equal, FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, hswap]

private lemma wellFormed_irreflFormula {m t : ℕ} (hm : 0 < m)
    (ψ : (graphWithColors t).Formula (Fin 2))
    (hsymm : ∀ {W : Type} (G : SimpleGraph W) (c : Fin t → Set (W × Fin m)) (a b : W × Fin m),
      @FirstOrder.Language.Formula.Realize _ (W × Fin m) (copiedGraphStructure G m c) _
        ψ ![a, b] ↔
      @FirstOrder.Language.Formula.Realize _ (W × Fin m) (copiedGraphStructure G m c) _
        ψ ![b, a]) :
    ({ blowup := m, numColors := t,
       formula := irreflFormula ψ } : FirstOrderGraphTransduction).WellFormed.{0} := by
  refine ⟨hm, fun {W} G c a b ↦ ?_, fun {W} G c a ↦ ?_⟩
  · let _ : (graphWithColors t).Structure (W × Fin m) := copiedGraphStructure G m c
    simp only [irreflFormula, FirstOrder.Language.Formula.realize_inf,
      FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal,
      FirstOrder.Language.Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr (hsymm G c a b) ⟨fun h heq ↦ h heq.symm, fun h heq ↦ h heq.symm⟩
  · let _ : (graphWithColors t).Structure (W × Fin m) := copiedGraphStructure G m c
    simp only [irreflFormula, FirstOrder.Language.Formula.realize_inf,
      FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal,
      FirstOrder.Language.Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      not_true_eq_false, and_false, not_false_eq_true]

private lemma wellFormed_symmetrizeIrreflFormula {m t : ℕ} (hm : 0 < m)
    (raw : (graphWithColors t).Formula (Fin 2)) :
    ({ blowup := m, numColors := t,
       formula := symmetrizeIrreflFormula raw } :
        FirstOrderGraphTransduction).WellFormed.{0} :=
  wellFormed_irreflFormula hm _ fun {W} G c a b ↦ by
    let _ : (graphWithColors t).Structure (W × Fin m) := copiedGraphStructure G m c
    have hswap : ∀ u v : W × Fin m, (![u, v] ∘ (![1, 0] : Fin 2 → Fin 2)) = ![v, u] := by
      intro u v; funext i; fin_cases i <;> rfl
    simp only [FirstOrder.Language.Formula.realize_sup,
      FirstOrder.Language.Formula.realize_relabel, hswap]
    exact or_comm

/-- First-order graph transduction is reflexive: `IsFOTransductionOf 𝒞 𝒞`. -/
theorem IsFOTransductionOf.refl (𝒞 : GraphFamily) : IsFOTransductionOf 𝒞 𝒞 := by
  let x0 : (graphWithColors 0).Term (Fin 2 ⊕ Fin 0) := FirstOrder.Language.Term.var (Sum.inl 0)
  let y0 : (graphWithColors 0).Term (Fin 2 ⊕ Fin 0) := FirstOrder.Language.Term.var (Sum.inl 1)
  let adjXY : (graphWithColors 0).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 0) .adj ![x0, y0]
  let T : FirstOrderGraphTransduction := ⟨1, 0, adjXY⟩
  have hT : T.WellFormed.{0} := by
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · intro W G c a b
      change (blowupGraph G 1).Adj a b ↔ (blowupGraph G 1).Adj b a
      exact SimpleGraph.adj_comm _ _ _
    · intro W G c a
      change ¬(blowupGraph G 1).Adj a a
      exact (blowupGraph G 1).loopless.irrefl a
  refine ⟨T, hT, fun n H hH ↦ ?_⟩
  let c : Fin 0 → Set (Fin n × Fin 1) := fun i ↦ i.elim0
  let eqv : Fin n ≃ (Set.univ : Set (Fin n × Fin 1)) :=
    { toFun := fun u ↦ ⟨(u, 0), trivial⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, i⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim 0 i)) }
  refine ⟨n, H, hH, c, Set.univ, ⟨?_⟩⟩
  exact
    { toEquiv := eqv
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }

/-- First-order graph transduction is downward monotone on the target family. -/
theorem IsFOTransductionOf.mono {𝒟' 𝒟 𝒞 : GraphFamily} (hsub : 𝒟' ≤ 𝒟)
    (h : IsFOTransductionOf 𝒟 𝒞) : IsFOTransductionOf 𝒟' 𝒞 := by
  obtain ⟨T, hT, hle⟩ := h
  exact ⟨T, hT, hsub.trans hle⟩

/-- First-order graph transduction is monotone on the source family. -/
theorem IsFOTransductionOf.mono_right {𝒟 𝒞 𝒞' : GraphFamily} (h : IsFOTransductionOf 𝒟 𝒞)
    (hsub : 𝒞 ≤ 𝒞') : IsFOTransductionOf 𝒟 𝒞' := by
  obtain ⟨T, hT, hle⟩ := h
  refine ⟨T, hT, fun n H hH ↦ ?_⟩
  obtain ⟨m, G, hG, c, S, e⟩ := hle n hH
  exact ⟨m, G, hsub m hG, c, S, e⟩

/-- First-order graph transduction is transitive: if `ℰ` is a transduction of `𝒟` and `𝒟` is a
transduction of `𝒞`, then `ℰ` is a transduction of `𝒞`. -/
theorem IsFOTransductionOf.trans {ℰ 𝒟 𝒞 : GraphFamily}
    (h₂ : IsFOTransductionOf ℰ 𝒟) (h₁ : IsFOTransductionOf 𝒟 𝒞) :
    IsFOTransductionOf ℰ 𝒞 := by
  obtain ⟨T₁, hT₁, hle₁⟩ := h₁
  obtain ⟨T₂, hT₂, hle₂⟩ := h₂
  let m₁ := T₁.blowup
  let t₁ := T₁.numColors
  let m₂ := T₂.blowup
  let t₂ := T₂.numColors
  have hm₁ : 0 < m₁ := hT₁.1
  have hm₂ : 0 < m₂ := hT₂.1
  let m := m₁ * m₂
  let t := t₁ + t₂ + m₁ + 1
  let col₁Idx (i : Fin t₁) : Fin t := ⟨i.1, by omega⟩
  let col₂Idx (j : Fin t₂) : Fin t := ⟨t₁ + j.1, by omega⟩
  let copy₁Idx (a : Fin m₁) : Fin t := ⟨t₁ + t₂ + a.1, by omega⟩
  let domIdx : Fin t := ⟨t₁ + t₂ + m₁, by omega⟩
  let sameCopyFormula : (graphWithColors t).Formula (Fin 2) :=
    FirstOrder.Language.Formula.iSup fun a : Fin m₁ ↦
      FirstOrder.Language.BoundedFormula.rel (L := graphWithColors t) (.color (copy₁Idx a))
          ![FirstOrder.Language.Term.var (Sum.inl 0)] ⊓
        FirstOrder.Language.BoundedFormula.rel (L := graphWithColors t) (.color (copy₁Idx a))
          ![FirstOrder.Language.Term.var (Sum.inl 1)]
  let sameOrigin₂Formula : (graphWithColors t).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors t) .sameOrigin
        ![FirstOrder.Language.Term.var (Sum.inl 0), FirstOrder.Language.Term.var (Sum.inl 1)] ⊓
      sameCopyFormula
  let φ₁' : (graphWithColors t).Formula (Fin 2) :=
    liftOuterFormula col₁Idx sameOrigin₂Formula T₁.formula
  let _ : (graphWithColors t₂).IsRelational := graphWithColors_isRelational t₂
  let I : Cslib.Logic.FO.Interpretation (graphWithColors t) (graphWithColors t₂) Unit :=
    { domain :=
        FirstOrder.Language.BoundedFormula.rel (L := graphWithColors t) (.color domIdx)
          ![FirstOrder.Language.Term.var (Sum.inl ())]
      rel := fun {_} r ↦
        match (r : GraphWithColorsRel t₂ _) with
        | .color j =>
          FirstOrder.Language.BoundedFormula.rel
            (GraphWithColorsRel.color (col₂Idx j) : (graphWithColors t).Relations 1)
            ![FirstOrder.Language.Term.var (Sum.inl (0, ()))]
        | .adj => φ₁'.relabel (fun i ↦ (i, ()))
        | .sameOrigin => sameOrigin₂Formula.relabel (fun i ↦ (i, ())) }
  let rawComp : (graphWithColors t).Formula (Fin 2) :=
    (I.onFormula T₂.formula).relabel Prod.fst
  let φ : (graphWithColors t).Formula (Fin 2) := symmetrizeIrreflFormula rawComp
  let T : FirstOrderGraphTransduction := ⟨m, t, φ⟩
  have hT : T.WellFormed.{0} := wellFormed_symmetrizeIrreflFormula (Nat.mul_pos hm₁ hm₂) rawComp
  refine ⟨T, hT, fun n H hH ↦ ?_⟩
  obtain ⟨k, G₂, hG₂, c₂, S₂, ⟨e₂⟩⟩ := hle₂ n hH
  obtain ⟨r, G, hG, c₁, S₁, ⟨e₁⟩⟩ := hle₁ k hG₂
  let proj : Fin r × Fin m → Fin r × Fin m₁ := fun p ↦ (p.1, (finProdFinEquiv.symm p.2).1)
  let copy₂ : Fin r × Fin m → Fin m₂ := fun p ↦ (finProdFinEquiv.symm p.2).2
  let c : Fin t → Set (Fin r × Fin m) := fun idx ↦
    if h1 : idx.1 < t₁ then
      {p | proj p ∈ c₁ ⟨idx.1, h1⟩}
    else if h2 : idx.1 < t₁ + t₂ then
      {p | ∃ hS : proj p ∈ S₁, (e₁.symm ⟨proj p, hS⟩, copy₂ p) ∈ c₂ ⟨idx.1 - t₁, by omega⟩}
    else if h3 : idx.1 < t₁ + t₂ + m₁ then
      {p | (proj p).2 = ⟨idx.1 - (t₁ + t₂), by omega⟩}
    else
      {p | proj p ∈ S₁}
  have hc₁ : ∀ i p, p ∈ c (col₁Idx i) ↔ proj p ∈ c₁ i := fun i p ↦ by
    simp [c, col₁Idx, i.2]
  have hc₂ : ∀ j p, p ∈ c (col₂Idx j) ↔
      ∃ hS : proj p ∈ S₁, (e₁.symm ⟨proj p, hS⟩, copy₂ p) ∈ c₂ j := fun j p ↦ by
    have hn1 : ¬(t₁ + j.1 < t₁) := by omega
    have h2 : t₁ + j.1 < t₁ + t₂ := by have := j.2; omega
    simp [c, col₂Idx, hn1, h2]
  have hcopy₁ : ∀ a p, p ∈ c (copy₁Idx a) ↔ (proj p).2 = a := fun a p ↦ by
    have hn1 : ¬(t₁ + t₂ + a.1 < t₁) := by omega
    have hn2 : ¬(t₁ + t₂ + a.1 < t₁ + t₂) := by omega
    have h3 : t₁ + t₂ + a.1 < t₁ + t₂ + m₁ := by have := a.2; omega
    simp [c, copy₁Idx, hn1, hn2, h3]
  have hdom : ∀ p, p ∈ c domIdx ↔ proj p ∈ S₁ := fun p ↦ by
    have hn1 : ¬(t₁ + t₂ + m₁ < t₁) := by omega
    have hn2 : ¬(t₁ + t₂ + m₁ < t₁ + t₂) := by omega
    simp [c, domIdx, hn1, hn2]
  have hproj_surj : Function.Surjective proj := fun q ↦
    ⟨(q.1, finProdFinEquiv (q.2, ⟨0, hm₂⟩)),
      Prod.ext rfl (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (q.2, ⟨0, hm₂⟩)))⟩
  have heq₂ : ∀ p q : Fin r × Fin m,
      @FirstOrder.Language.Formula.Realize _ (Fin r × Fin m)
        (copiedGraphStructure G m c) _ sameOrigin₂Formula ![p, q] ↔ proj p = proj q := by
    intro p q
    let _ : (graphWithColors t).Structure (Fin r × Fin m) := copiedGraphStructure G m c
    simp only [sameOrigin₂Formula, sameCopyFormula, FirstOrder.Language.Formula.realize_inf,
      FirstOrder.Language.Formula.realize_iSup]
    change (p.1 = q.1 ∧ ∃ a : Fin m₁, p ∈ c (copy₁Idx a) ∧ q ∈ c (copy₁Idx a)) ↔
      proj p = proj q
    simp only [hcopy₁]
    constructor
    · rintro ⟨hfst, a, ha, hb⟩
      exact Prod.ext hfst (ha.trans hb.symm)
    · intro h
      refine ⟨by simpa [proj] using congrArg Prod.fst h, (proj p).2, rfl,
        (congrArg Prod.snd h).symm⟩
  have hφ₁' : ∀ p q : Fin r × Fin m,
      @FirstOrder.Language.Formula.Realize _ (Fin r × Fin m)
        (copiedGraphStructure G m c) _ φ₁' ![p, q] ↔
        (T₁.interpret hT₁ G c₁).Adj (proj p) (proj q) := by
    intro p q
    have hr := realize_liftOuterFormula G c₁ c col₁Idx sameOrigin₂Formula proj hproj_surj
      (fun _ ↦ rfl) hc₁ heq₂ T₁.formula ![p, q] default
    have hv : (proj ∘ ![p, q] : Fin 2 → Fin r × Fin m₁) = ![proj p, proj q] := by
      funext i; fin_cases i <;> rfl
    change @FirstOrder.Language.BoundedFormula.Realize _ _ (copiedGraphStructure G m c) _ _
        (liftOuterFormula col₁Idx sameOrigin₂Formula T₁.formula) ![p, q] default ↔
      @FirstOrder.Language.BoundedFormula.Realize _ _ (copiedGraphStructure G m₁ c₁) _ _
        T₁.formula ![proj p, proj q] default
    have hdef : (proj ∘ (default : Fin 0 → Fin r × Fin m)) = default := Subsingleton.elim _ _
    exact (hv ▸ hdef ▸ hr)
  let _ : (graphWithColors t).Structure (Fin r × Fin m) := copiedGraphStructure G m c
  let _ : (graphWithColors t₂).Structure (Fin k × Fin m₂) := copiedGraphStructure G₂ m₂ c₂
  let toModelFun : Fin k × Fin m₂ → Fin r × Fin m := fun x ↦
    ((e₁ x.1).1.1, finProdFinEquiv ((e₁ x.1).1.2, x.2))
  have htoModel_proj (x : Fin k × Fin m₂) : proj (toModelFun x) = (e₁ x.1).1 :=
    Prod.ext rfl (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply ((e₁ x.1).1.2, x.2)))
  have htoModel_copy (x : Fin k × Fin m₂) : copy₂ (toModelFun x) = x.2 :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((e₁ x.1).1.2, x.2))
  have htoModel_dom (x : Fin k × Fin m₂) :
      I.domain.Realize (fun _ : Unit ↦ toModelFun x) := by
    change toModelFun x ∈ c domIdx
    rw [hdom, htoModel_proj]
    exact (e₁ x.1).2
  let toModel : Fin k × Fin m₂ → I.Model (Fin r × Fin m) := fun x ↦
    Cslib.Logic.FO.Interpretation.Model.mk (fun _ ↦ toModelFun x) (htoModel_dom x)
  have hmodel_mem : ∀ z : I.Model (Fin r × Fin m), proj (z.1 ()) ∈ S₁ := fun z ↦
    (hdom (z.1 ())).mp z.2
  let fromModelFun (z : I.Model (Fin r × Fin m)) : Fin k × Fin m₂ :=
    (e₁.symm ⟨proj (z.1 ()), hmodel_mem z⟩, copy₂ (z.1 ()))
  let modelEquiv :
      @FirstOrder.Language.Equiv (graphWithColors t₂) (Fin k × Fin m₂) (I.Model (Fin r × Fin m))
        (copiedGraphStructure G₂ m₂ c₂) inferInstance :=
    { toFun := toModel
      invFun := fromModelFun
      left_inv := fun ⟨v, j₂⟩ ↦ by
        apply Prod.ext
        · dsimp [fromModelFun, toModel]
          simp only [htoModel_proj, Subtype.coe_eta]
          exact e₁.symm_apply_apply v
        · dsimp [fromModelFun, toModel]
          exact htoModel_copy (v, j₂)
      right_inv := fun z ↦ by
        apply Cslib.Logic.FO.Interpretation.Model.ext
        funext u
        cases u
        dsimp [toModel, fromModelFun, toModelFun]
        have he1 : (e₁ (e₁.symm ⟨proj (z.1 ()), hmodel_mem z⟩)).1 = proj (z.1 ()) :=
          congrArg Subtype.val (e₁.apply_symm_apply ⟨proj (z.1 ()), hmodel_mem z⟩)
        apply Prod.ext
        · dsimp only
          exact congrArg Prod.fst he1
        · dsimp [proj]
          rw [congrArg Prod.snd he1]
          exact finProdFinEquiv.apply_symm_apply (z.1 ()).2
      map_fun' := fun f _ ↦ isEmptyElim f
      map_rel' := fun {l} R xs ↦ by
        cases R with
        | color j =>
          change toModelFun (xs 0) ∈ c (col₂Idx j) ↔ xs 0 ∈ c₂ j
          rw [hc₂]
          constructor
          · rintro ⟨_, hx⟩
            simpa [htoModel_proj, htoModel_copy] using hx
          · intro hx
            have hS : proj (toModelFun (xs 0)) ∈ S₁ := by
              rw [htoModel_proj]
              exact (e₁ (xs 0).1).2
            refine ⟨hS, ?_⟩
            simpa [htoModel_proj, htoModel_copy] using hx
        | adj =>
          change (φ₁'.relabel (fun i ↦ (i, ()))).Realize
              (fun p ↦ toModelFun (xs p.1)) ↔
            (blowupGraph G₂ m₂).Adj (xs 0) (xs 1)
          rw [FirstOrder.Language.Formula.realize_relabel]
          have hfn' : ((fun p : Fin 2 × Unit ↦ toModelFun (xs p.1)) ∘ fun i : Fin 2 ↦ (i, ())) =
              ![toModelFun (xs 0), toModelFun (xs 1)] := by
            funext i; fin_cases i <;> rfl
          rw [hfn', hφ₁', htoModel_proj, htoModel_proj]
          exact e₁.map_rel_iff
        | sameOrigin =>
          change (sameOrigin₂Formula.relabel (fun i ↦ (i, ()))).Realize
              (fun p ↦ toModelFun (xs p.1)) ↔
            (xs 0).1 = (xs 1).1
          rw [FirstOrder.Language.Formula.realize_relabel]
          have hfn' : ((fun p : Fin 2 × Unit ↦ toModelFun (xs p.1)) ∘ fun i : Fin 2 ↦ (i, ())) =
              ![toModelFun (xs 0), toModelFun (xs 1)] := by
            funext i; fin_cases i <;> rfl
          rw [hfn', heq₂, htoModel_proj, htoModel_proj]
          exact ⟨fun h ↦ e₁.injective (Subtype.ext h), fun h ↦ by rw [h]⟩ }
  have hRaw : ∀ u v : Fin k × Fin m₂,
      rawComp.Realize ![toModelFun u, toModelFun v] ↔
        (T₂.interpret hT₂ G₂ c₂).Adj u v := by
    intro u v
    dsimp only [rawComp]
    rw [FirstOrder.Language.Formula.realize_relabel]
    have heqArg : (![toModelFun u, toModelFun v] ∘ Prod.fst) =
        (fun p : Fin 2 × Unit ↦ (![toModel u, toModel v] p.1).1 p.2) := by
      funext ⟨i, w⟩; cases w; fin_cases i <;> rfl
    rw [heqArg, I.realize_onFormula T₂.formula ![toModel u, toModel v]]
    have hmap : (modelEquiv ∘ ![u, v] : Fin 2 → I.Model (Fin r × Fin m)) =
        ![toModel u, toModel v] := by
      funext i; fin_cases i <;> rfl
    rw [← hmap]
    exact FirstOrder.Language.StrongHomClass.realize_formula modelEquiv T₂.formula
  have hPhi : ∀ u v : Fin k × Fin m₂,
      φ.Realize ![toModelFun u, toModelFun v] ↔ (T₂.interpret hT₂ G₂ c₂).Adj u v := by
    intro u v
    have hinj : Function.Injective toModelFun := fun a b hab ↦ by
      have h1 : toModel a = toModel b :=
        Cslib.Logic.FO.Interpretation.Model.ext (funext fun _ ↦ hab)
      exact modelEquiv.injective h1
    rw [show φ = symmetrizeIrreflFormula rawComp from rfl,
      realize_symmetrizeIrreflFormula G c rawComp (toModelFun u) (toModelFun v),
      hRaw u v, hRaw v u, hinj.ne_iff]
    constructor
    · rintro ⟨hxy | hyx, _⟩
      · exact hxy
      · exact hyx.symm
    · intro hxy
      exact ⟨Or.inl hxy, (T₂.interpret hT₂ G₂ c₂).ne_of_adj hxy⟩
  let S : Set (Fin r × Fin m) :=
    {p | ∃ hS : proj p ∈ S₁, (e₁.symm ⟨proj p, hS⟩, copy₂ p) ∈ S₂}
  have htoModel_mem : ∀ z, z ∈ S₂ ↔ toModelFun z ∈ S := fun z ↦ by
    dsimp [S]
    constructor
    · intro hz
      have hS : proj (toModelFun z) ∈ S₁ := by
        rw [htoModel_proj]
        exact (e₁ z.1).2
      refine ⟨hS, ?_⟩
      simpa [htoModel_proj, htoModel_copy] using hz
    · rintro ⟨_, hz⟩
      simpa [htoModel_proj, htoModel_copy] using hz
  let subEquiv : S₂ ≃ S :=
    { toFun := fun z ↦ ⟨toModelFun z.1, (htoModel_mem z.1).mp z.2⟩
      invFun := fun z ↦ ⟨(e₁.symm ⟨proj z.1, z.2.1⟩, copy₂ z.1), z.2.2⟩
      left_inv := fun ⟨⟨v, j₂⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (by simp [htoModel_proj]) (htoModel_copy (v, j₂))
      right_inv := fun z ↦ Subtype.ext <| by
        dsimp [toModelFun]
        have he1 : (e₁ (e₁.symm ⟨proj z.1, z.2.1⟩)).1 = proj z.1 :=
          congrArg Subtype.val (e₁.apply_symm_apply ⟨proj z.1, z.2.1⟩)
        apply Prod.ext
        · dsimp only
          exact congrArg Prod.fst he1
        · dsimp [proj]
          rw [congrArg Prod.snd he1]
          exact finProdFinEquiv.apply_symm_apply z.1.2 }
  have hIso : (T₂.interpret hT₂ G₂ c₂).induce S₂ ≃g (T.interpret hT G c).induce S :=
    { toEquiv := subEquiv
      map_rel_iff' := fun {a b} ↦ hPhi a.1 b.1 }
  exact ⟨r, G, hG, c, S, ⟨e₂.trans hIso⟩⟩

/-- If `𝒟` is a first-order transduction of `𝒞`, then so is `𝒟.hereditaryClosure`. -/
theorem IsFOTransductionOf.hereditaryClosure_left {𝒟 𝒞 : GraphFamily}
    (h : IsFOTransductionOf 𝒟 𝒞) : IsFOTransductionOf 𝒟.hereditaryClosure 𝒞 := by
  obtain ⟨T, hT, hle⟩ := h
  refine ⟨T, hT, fun n H ⟨k, G, hG, ⟨emb⟩⟩ ↦ ?_⟩
  exact (T.applyFamily_isHereditary hT 𝒞) ⟨emb⟩ (hle k hG)

/-- A graph family `𝒟` is a first-order transduction of `𝒞.hereditaryClosure` only if `𝒟` is a
first-order transduction of `𝒞`. -/
theorem IsFOTransductionOf.hereditaryClosure_right {𝒟 𝒞 : GraphFamily}
    (h : IsFOTransductionOf 𝒟 𝒞.hereditaryClosure) : IsFOTransductionOf 𝒟 𝒞 := by
  obtain ⟨T₀, hT₀, hle⟩ := h
  let m₀ := T₀.blowup
  let t₀ := T₀.numColors
  let t := t₀ + 1
  let _ : (graphWithColors t₀).IsRelational := graphWithColors_isRelational t₀
  let I : Cslib.Logic.FO.Interpretation (graphWithColors t) (graphWithColors t₀) Unit :=
    { domain :=
        FirstOrder.Language.BoundedFormula.rel
          (GraphWithColorsRel.color (Fin.last t₀) : (graphWithColors t).Relations 1)
          ![FirstOrder.Language.Term.var (Sum.inl ())]
      rel := fun {_} r ↦
        match (r : GraphWithColorsRel t₀ _) with
        | .color i =>
          FirstOrder.Language.BoundedFormula.rel
            (GraphWithColorsRel.color i.castSucc : (graphWithColors t).Relations 1)
            ![FirstOrder.Language.Term.var (Sum.inl (0, ()))]
        | .adj =>
          FirstOrder.Language.BoundedFormula.rel
            (GraphWithColorsRel.adj : (graphWithColors t).Relations 2)
            ![FirstOrder.Language.Term.var (Sum.inl (0, ())),
              FirstOrder.Language.Term.var (Sum.inl (1, ()))]
        | .sameOrigin =>
          FirstOrder.Language.BoundedFormula.rel
            (GraphWithColorsRel.sameOrigin : (graphWithColors t).Relations 2)
            ![FirstOrder.Language.Term.var (Sum.inl (0, ())),
              FirstOrder.Language.Term.var (Sum.inl (1, ()))] }
  let raw : (graphWithColors t).Formula (Fin 2) :=
    (I.onFormula T₀.formula).relabel Prod.fst
  let φ : (graphWithColors t).Formula (Fin 2) := symmetrizeIrreflFormula raw
  let T : FirstOrderGraphTransduction := ⟨m₀, t, φ⟩
  have hT : T.WellFormed.{0} := wellFormed_symmetrizeIrreflFormula hT₀.1 raw
  refine ⟨T, hT, fun n H hH ↦ ?_⟩
  obtain ⟨k, G', ⟨r, G, hG, ⟨emb⟩⟩, c₀, S₀, ⟨e₀⟩⟩ := hle n hH
  let col : Fin t → Set (Fin r × Fin m₀) := fun i ↦
    if hi : i.1 < t₀ then
      {p | ∃ v : Fin k, emb v = p.1 ∧ (v, p.2) ∈ c₀ ⟨i.1, hi⟩}
    else
      {p | p.1 ∈ Set.range emb}
  let _ : (graphWithColors t).Structure (Fin r × Fin m₀) := copiedGraphStructure G m₀ col
  let _ : (graphWithColors t₀).Structure (Fin k × Fin m₀) := copiedGraphStructure G' m₀ c₀
  let toModelFun : Fin k × Fin m₀ → Fin r × Fin m₀ := fun p ↦ (emb p.1, p.2)
  have htoModel_dom (p : Fin k × Fin m₀) :
      I.domain.Realize (fun _ : Unit ↦ toModelFun p) := by
    change toModelFun p ∈ col (Fin.last t₀)
    simp [col, toModelFun]
  let toModel : Fin k × Fin m₀ → I.Model (Fin r × Fin m₀) := fun p ↦
    Cslib.Logic.FO.Interpretation.Model.mk (fun _ ↦ toModelFun p) (htoModel_dom p)
  have hrange : ∀ z : I.Model (Fin r × Fin m₀), (z.1 ()).1 ∈ Set.range emb := fun z ↦ by
    have hmem := z.2
    change z.1 () ∈ col (Fin.last t₀) at hmem
    simpa [col] using hmem
  let modelEquiv :
      @FirstOrder.Language.Equiv (graphWithColors t₀) (Fin k × Fin m₀) (I.Model (Fin r × Fin m₀))
        (copiedGraphStructure G' m₀ c₀) inferInstance :=
    { toFun := toModel
      invFun := fun z ↦ (Classical.choose (hrange z), (z.1 ()).2)
      left_inv := fun ⟨v, j⟩ ↦ Prod.ext (emb.injective (Classical.choose_spec (hrange _))) rfl
      right_inv := fun z ↦ by
        apply Cslib.Logic.FO.Interpretation.Model.ext
        funext u; cases u
        dsimp [toModel, toModelFun]
        exact Prod.ext (Classical.choose_spec (hrange z)) rfl
      map_fun' := fun f _ ↦ isEmptyElim f
      map_rel' := fun {l} R xs ↦ by
        cases R with
        | color i =>
          change toModelFun (xs 0) ∈ col (i.castSucc) ↔ xs 0 ∈ c₀ i
          simp only [col, Fin.val_castSucc, i.2, ↓reduceDIte, toModelFun, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨v, hv, hmem⟩
            obtain rfl := emb.injective hv
            exact hmem
          · intro hmem
            exact ⟨(xs 0).1, rfl, hmem⟩
        | adj =>
          change G.Adj (emb (xs 0).1) (emb (xs 1).1) ↔ G'.Adj (xs 0).1 (xs 1).1
          exact emb.map_rel_iff
        | sameOrigin =>
          change emb (xs 0).1 = emb (xs 1).1 ↔ (xs 0).1 = (xs 1).1
          exact emb.injective.eq_iff }
  have hRaw : ∀ a b : Fin k × Fin m₀,
      raw.Realize ![toModelFun a, toModelFun b] ↔ (T₀.interpret hT₀ G' c₀).Adj a b := by
    intro a b
    have heqArg : (![toModelFun a, toModelFun b] ∘ Prod.fst) =
        (fun p : Fin 2 × Unit ↦ (![toModel a, toModel b] p.1).1 p.2) := by
      funext ⟨i, u⟩; cases u; fin_cases i <;> rfl
    dsimp only [raw]
    rw [FirstOrder.Language.Formula.realize_relabel, heqArg,
      I.realize_onFormula T₀.formula ![toModel a, toModel b]]
    have hmap : (modelEquiv ∘ ![a, b] : Fin 2 → I.Model (Fin r × Fin m₀)) =
        ![toModel a, toModel b] := by
      funext i; fin_cases i <;> rfl
    rw [← hmap]
    exact FirstOrder.Language.StrongHomClass.realize_formula modelEquiv T₀.formula
  have hinj : Function.Injective toModelFun := fun p q h ↦
    Prod.ext (emb.injective (congrArg (fun z : Fin r × Fin m₀ ↦ z.1) h))
      (congrArg (fun z : Fin r × Fin m₀ ↦ z.2) h)
  have hPhi : ∀ a b : Fin k × Fin m₀,
      φ.Realize ![toModelFun a, toModelFun b] ↔ (T₀.interpret hT₀ G' c₀).Adj a b := by
    intro a b
    rw [show φ = symmetrizeIrreflFormula raw from rfl,
      realize_symmetrizeIrreflFormula G col raw (toModelFun a) (toModelFun b),
      hRaw a b, hRaw b a, hinj.ne_iff]
    constructor
    · rintro ⟨hab | hba, _⟩
      · exact hab
      · exact hba.symm
    · intro hab
      exact ⟨Or.inl hab, (T₀.interpret hT₀ G' c₀).ne_of_adj hab⟩
  let S : Set (Fin r × Fin m₀) := toModelFun '' S₀
  let subEquiv : S₀ ≃ S :=
    { toFun := fun a ↦ ⟨toModelFun a.1, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
      left_inv := fun a ↦ Subtype.ext <|
        hinj (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : toModelFun a.1 ∈ S)).2
      right_inv := fun z ↦ Subtype.ext (Classical.choose_spec z.2).2 }
  have hIso : (T₀.interpret hT₀ G' c₀).induce S₀ ≃g (T.interpret hT G col).induce S :=
    { toEquiv := subEquiv
      map_rel_iff' := fun {a b} ↦ hPhi a.1 b.1 }
  exact ⟨r, G, hG, col, S, ⟨e₀.trans hIso⟩⟩

/-- `𝒟.hereditaryClosure` is a first-order transduction of `𝒞` iff `𝒟` is. -/
theorem IsFOTransductionOf.hereditaryClosure_left_iff {𝒟 𝒞 : GraphFamily} :
    IsFOTransductionOf 𝒟.hereditaryClosure 𝒞 ↔ IsFOTransductionOf 𝒟 𝒞 :=
  ⟨fun h ↦ h.mono (GraphFamily.le_hereditaryClosure 𝒟), IsFOTransductionOf.hereditaryClosure_left⟩

/-- `𝒟` is a first-order transduction of `𝒞.hereditaryClosure` iff `𝒟` is a first-order
transduction of `𝒞`. -/
theorem IsFOTransductionOf.hereditaryClosure_right_iff {𝒟 𝒞 : GraphFamily} :
    IsFOTransductionOf 𝒟 𝒞.hereditaryClosure ↔ IsFOTransductionOf 𝒟 𝒞 :=
  ⟨IsFOTransductionOf.hereditaryClosure_right,
    fun h ↦ h.mono_right (GraphFamily.le_hereditaryClosure 𝒞)⟩

/-- Every family's hereditary closure is a first-order transduction of the family itself. -/
theorem IsFOTransductionOf.hereditaryClosure_self (𝒞 : GraphFamily) :
    IsFOTransductionOf 𝒞.hereditaryClosure 𝒞 :=
  (IsFOTransductionOf.refl 𝒞).hereditaryClosure_left

/-- First-order graph transduction is preserved under passing to hereditary closures on both
sides. -/
theorem IsFOTransductionOf.hereditaryClosure {𝒟 𝒞 : GraphFamily}
    (h : IsFOTransductionOf 𝒟 𝒞) :
    IsFOTransductionOf 𝒟.hereditaryClosure 𝒞.hereditaryClosure :=
  h.hereditaryClosure_left.mono_right (GraphFamily.le_hereditaryClosure 𝒞)

/-- Bipartite double cover $\mathrm{bip}(G)$ on `V ⊕ V`, in which `Sum.inl u` and
`Sum.inr v` are adjacent if and only if `G.Adj u v`. -/
@[expose]
def bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | Sum.inl u, Sum.inr v => G.Adj u v
    | Sum.inr v, Sum.inl u => G.Adj u v
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with u | u <;> rcases v with v | v <;> exact h⟩
  loopless := ⟨fun u ↦ by rcases u with u | u <;> simp⟩

@[simp]
theorem bipartiteDoubleCover_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬(bipartiteDoubleCover G).Adj (Sum.inl u) (Sum.inl v) := not_false

@[simp]
theorem bipartiteDoubleCover_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (bipartiteDoubleCover G).Adj (Sum.inl u) (Sum.inr v) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem bipartiteDoubleCover_adj_inr_inl {V : Type*} (G : SimpleGraph V) (v u : V) :
    (bipartiteDoubleCover G).Adj (Sum.inr v) (Sum.inl u) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem bipartiteDoubleCover_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬(bipartiteDoubleCover G).Adj (Sum.inr u) (Sum.inr v) := not_false

/-- Isomorphism-closed family
$\mathrm{bip}(\mathcal{F}) = \{\mathrm{bip}(G) : G \in \mathcal{F}\}$. -/
@[expose]
def bipartiteDoubleCoverFamily (ℱ : GraphFamily) : GraphFamily where
  slice n :=
    {H : SimpleGraph (Fin n) |
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)), G ∈ ℱ.slice m ∧
        Nonempty (H ≃g bipartiteDoubleCover G)}
  iso_closed := by
    rintro n H₁ H₂ ⟨e⟩
    constructor
    · rintro ⟨m, G, hG, ⟨f⟩⟩; exact ⟨m, G, hG, ⟨e.symm.trans f⟩⟩
    · rintro ⟨m, G, hG, ⟨f⟩⟩; exact ⟨m, G, hG, ⟨e.trans f⟩⟩

/-- The hereditary closure of $\mathrm{bip}(\mathcal{F})$ is a first-order transduction of
$\mathcal{F}$. -/
theorem isFOTransductionOf_hereditaryClosure_bipartiteDoubleCoverFamily (ℱ : GraphFamily) :
    IsFOTransductionOf (bipartiteDoubleCoverFamily ℱ).hereditaryClosure ℱ := by
  let x0 : (graphWithColors 2).Term (Fin 2 ⊕ Fin 0) := FirstOrder.Language.Term.var (Sum.inl 0)
  let y0 : (graphWithColors 2).Term (Fin 2 ⊕ Fin 0) := FirstOrder.Language.Term.var (Sum.inl 1)
  let adjXY : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) .adj ![x0, y0]
  let adjYX : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) .adj ![y0, x0]
  let u0X : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) (.color 0) ![x0]
  let u1X : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) (.color 1) ![x0]
  let u0Y : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) (.color 0) ![y0]
  let u1Y : (graphWithColors 2).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 2) (.color 1) ![y0]
  let ψ : (graphWithColors 2).Formula (Fin 2) :=
    (adjXY ⊔ adjYX) ⊓ ((u0X ⊓ u1Y) ⊔ (u1X ⊓ u0Y))
  let φ : (graphWithColors 2).Formula (Fin 2) := irreflFormula ψ
  let T : FirstOrderGraphTransduction := ⟨2, 2, φ⟩
  have hT : T.WellFormed.{0} :=
    wellFormed_irreflFormula (Nat.zero_lt_succ 1) ψ fun {W} G c a b ↦ by
      let _ : (graphWithColors 2).Structure (W × Fin 2) := copiedGraphStructure G 2 c
      simp only [ψ, adjXY, adjYX, u0X, u1X, u0Y, u1Y,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_sup]
      dsimp only [FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.Realize]
      have hxy (u v : W × Fin 2) :
          (fun i : Fin 2 ↦
            FirstOrder.Language.Term.realize (Sum.elim ![u, v] default) (![x0, y0] i)) =
          ![u, v] := by
        funext i; fin_cases i <;> rfl
      have hyx (u v : W × Fin 2) :
          (fun i : Fin 2 ↦
            FirstOrder.Language.Term.realize (Sum.elim ![u, v] default) (![y0, x0] i)) =
          ![v, u] := by
        funext i; fin_cases i <;> rfl
      have hx1 (u v : W × Fin 2) :
          (fun i : Fin 1 ↦
            FirstOrder.Language.Term.realize (Sum.elim ![u, v] default) (![x0] i)) = ![u] := by
        funext i; fin_cases i; rfl
      have hy1 (u v : W × Fin 2) :
          (fun i : Fin 1 ↦
            FirstOrder.Language.Term.realize (Sum.elim ![u, v] default) (![y0] i)) = ![v] := by
        funext i; fin_cases i; rfl
      simp only [hxy, hyx, hx1, hy1]
      tauto
  refine ⟨T, hT, fun n H hH ↦ ?_⟩
  obtain ⟨k, B, ⟨m, G, hG, ⟨eB⟩⟩, ⟨emb⟩⟩ := hH
  let embB : H ↪g bipartiteDoubleCover G := eB.toEmbedding.comp emb
  let c : Fin 2 → Set (Fin m × Fin 2) := fun i ↦ {p | p.2 = i}
  let toBlowup : Fin m ⊕ Fin m ≃ Fin m × Fin 2 :=
    { toFun := fun s ↦ match s with | Sum.inl u => (u, 0) | Sum.inr v => (v, 1)
      invFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := by rintro (u | v) <;> rfl
      right_inv := by
        rintro ⟨u, i⟩
        fin_cases i <;> rfl }
  have hIso : bipartiteDoubleCover G ≃g T.interpret hT G c :=
    { toEquiv := toBlowup
      map_rel_iff' := by
        intro s₁ s₂
        change @FirstOrder.Language.Formula.Realize _ (Fin m × Fin 2)
          (copiedGraphStructure G 2 c) _ φ ![toBlowup s₁, toBlowup s₂] ↔ _
        let _ : (graphWithColors 2).Structure (Fin m × Fin 2) := copiedGraphStructure G 2 c
        simp only [φ, irreflFormula, ψ, adjXY, adjYX, u0X, u1X, u0Y, u1Y,
          FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_sup,
          FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal]
        change ((G.Adj (toBlowup s₁).1 (toBlowup s₂).1 ∨ G.Adj (toBlowup s₂).1 (toBlowup s₁).1) ∧
          (((toBlowup s₁).2 = 0 ∧ (toBlowup s₂).2 = 1) ∨
            ((toBlowup s₁).2 = 1 ∧ (toBlowup s₂).2 = 0))) ∧
          toBlowup s₁ ≠ toBlowup s₂ ↔ (bipartiteDoubleCover G).Adj s₁ s₂
        rcases s₁ with u₁ | v₁ <;> rcases s₂ with u₂ | v₂
        · simp [toBlowup, bipartiteDoubleCover]
        · dsimp [toBlowup, bipartiteDoubleCover]
          constructor
          · rintro ⟨⟨h | h, _⟩, _⟩
            · exact h
            · exact h.symm
          · intro h
            exact ⟨⟨Or.inl h, Or.inl ⟨rfl, rfl⟩⟩, fun hc ↦ by cases hc⟩
        · dsimp [toBlowup, bipartiteDoubleCover]
          constructor
          · rintro ⟨⟨h | h, _⟩, _⟩
            · exact h.symm
            · exact h
          · intro h
            exact ⟨⟨Or.inr h, Or.inr ⟨rfl, rfl⟩⟩, fun hc ↦ by cases hc⟩
        · simp [toBlowup, bipartiteDoubleCover] }
  let embT : H ↪g T.interpret hT G c := hIso.toEmbedding.comp embB
  let S : Set (Fin m × Fin 2) := Set.range embT
  have hRangeIso : H ≃g (T.interpret hT G c).induce S :=
    { toEquiv := Equiv.ofInjective embT embT.injective
      map_rel_iff' := fun {_ _} ↦ embT.map_rel_iff }
  exact ⟨m, G, hG, c, S, ⟨hRangeIso⟩⟩

/-- Simple graph $G^\phi$ interpreted on `V` by a first-order graph formula
`φ : FirstOrder.Language.graph.Formula (Fin 2)` (symmetrized on off-diagonal pairs). -/
@[expose]
def formulaGraph {V : Type*} (G : SimpleGraph V)
    (φ : FirstOrder.Language.graph.Formula (Fin 2)) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ (@FirstOrder.Language.Formula.Realize _ V G.structure _ φ ![u, v] ∨
      @FirstOrder.Language.Formula.Realize _ V G.structure _ φ ![v, u])
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- When `φ` is symmetric on `G.structure`, `(formulaGraph G φ).Adj u v` holds on distinct vertices
if and only if `G ⊨ φ(u, v)`. -/
theorem formulaGraph_adj_iff_of_symm {V : Type*} (G : SimpleGraph V)
    (φ : FirstOrder.Language.graph.Formula (Fin 2))
    (hsymm : ∀ u v : V, @FirstOrder.Language.Formula.Realize _ V G.structure _ φ ![u, v] ↔
      @FirstOrder.Language.Formula.Realize _ V G.structure _ φ ![v, u])
    {u v : V} :
    (formulaGraph G φ).Adj u v ↔
      u ≠ v ∧ @FirstOrder.Language.Formula.Realize _ V G.structure _ φ ![u, v] := by
  simp [formulaGraph, hsymm v u]

/-- Graph family $\mathcal{F}^\phi = \{G^\phi : G \in \mathcal{F}\}$ defined by a first-order
formula `φ` over `{E}`. -/
@[expose]
def formulaGraphFamily (ℱ : GraphFamily)
    (φ : FirstOrder.Language.graph.Formula (Fin 2)) : GraphFamily where
  slice n :=
    {H : SimpleGraph (Fin n) |
      ∃ G ∈ ℱ.slice n, Nonempty (H ≃g formulaGraph G φ)}
  iso_closed := by
    rintro n H₁ H₂ ⟨e⟩
    constructor
    · rintro ⟨G, hG, ⟨f⟩⟩; exact ⟨G, hG, ⟨e.symm.trans f⟩⟩
    · rintro ⟨G, hG, ⟨f⟩⟩; exact ⟨G, hG, ⟨e.trans f⟩⟩

/-- For every first-order graph formula `φ`, `formulaGraphFamily ℱ φ` is a first-order transduction
of `ℱ`. -/
theorem isFOTransductionOf_formulaGraphFamily (ℱ : GraphFamily)
    (φ : FirstOrder.Language.graph.Formula (Fin 2)) :
    IsFOTransductionOf (formulaGraphFamily ℱ φ) ℱ := by
  let φ₀ : (graphWithColors 0).Formula (Fin 2) := (graphToGraphWithColors 0).onFormula φ
  let ψ : (graphWithColors 0).Formula (Fin 2) := symmetrizeIrreflFormula φ₀
  let T : FirstOrderGraphTransduction := ⟨1, 0, ψ⟩
  have hT : T.WellFormed.{0} := wellFormed_symmetrizeIrreflFormula Nat.zero_lt_one φ₀
  refine ⟨T, hT, fun n H ⟨G, hG, ⟨eH⟩⟩ ↦ ?_⟩
  let c : Fin 0 → Set (Fin n × Fin 1) := fun i ↦ i.elim0
  have hExp : @FirstOrder.Language.LHom.IsExpansionOn _ _ (graphToGraphWithColors 0)
      (Fin n × Fin 1) (blowupGraph G 1).structure (copiedGraphStructure G 1 c) :=
    @FirstOrder.Language.LHom.IsExpansionOn.mk FirstOrder.Language.graph (graphWithColors 0)
      (graphToGraphWithColors 0) (Fin n × Fin 1) (blowupGraph G 1).structure
      (copiedGraphStructure G 1 c)
      (fun {_} f _ ↦ isEmptyElim f)
      (fun {_} R _ ↦ by cases R; rfl)
  let eqv1 : Fin n ≃ Fin n × Fin 1 :=
    { toFun := fun u ↦ (u, 0)
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, i⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 i) }
  have hTerm : ∀ {α : Type} (t : FirstOrder.Language.graph.Term α) (v : α → Fin n),
      @FirstOrder.Language.Term.realize _ (Fin n × Fin 1) (blowupGraph G 1).structure _
        (eqv1 ∘ v) t =
      eqv1 (@FirstOrder.Language.Term.realize _ (Fin n) G.structure _ v t) := by
    intro α t v
    cases t with
    | var _ => rfl
    | func f _ => exact isEmptyElim f
  have hBF : ∀ {k : ℕ} (θ : FirstOrder.Language.graph.BoundedFormula (Fin 2) k)
      (v : Fin 2 → Fin n) (xs : Fin k → Fin n),
      @FirstOrder.Language.BoundedFormula.Realize _ _ (blowupGraph G 1).structure _ _ θ
        (eqv1 ∘ v) (eqv1 ∘ xs) ↔
      @FirstOrder.Language.BoundedFormula.Realize _ _ G.structure _ _ θ v xs := by
    intro k θ
    induction θ with
    | falsum => intros; rfl
    | equal t₁ t₂ =>
      intro v xs
      have hsum : Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs) = eqv1 ∘ Sum.elim v xs := by
        funext s; rcases s with a | b <;> rfl
      change @FirstOrder.Language.Term.realize _ _ (blowupGraph G 1).structure _
          (Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs)) t₁ =
        @FirstOrder.Language.Term.realize _ _ (blowupGraph G 1).structure _
          (Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs)) t₂ ↔
        @FirstOrder.Language.Term.realize _ _ G.structure _ (Sum.elim v xs) t₁ =
        @FirstOrder.Language.Term.realize _ _ G.structure _ (Sum.elim v xs) t₂
      rw [hsum, hTerm, hTerm, eqv1.injective.eq_iff]
    | rel R ts =>
      intro v xs
      cases R
      have hsum : Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs) = eqv1 ∘ Sum.elim v xs := by
        funext s; rcases s with a | b <;> rfl
      change (blowupGraph G 1).Adj
          (@FirstOrder.Language.Term.realize _ _ (blowupGraph G 1).structure _
            (Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs)) (ts 0))
          (@FirstOrder.Language.Term.realize _ _ (blowupGraph G 1).structure _
            (Sum.elim (eqv1 ∘ v) (eqv1 ∘ xs)) (ts 1)) ↔
        G.Adj
          (@FirstOrder.Language.Term.realize _ _ G.structure _ (Sum.elim v xs) (ts 0))
          (@FirstOrder.Language.Term.realize _ _ G.structure _ (Sum.elim v xs) (ts 1))
      rw [hsum, hTerm, hTerm]
      rfl
    | imp f₁ f₂ ih₁ ih₂ =>
      intro v xs
      exact imp_congr (ih₁ v xs) (ih₂ v xs)
    | all f ih =>
      intro v xs
      constructor
      · intro hall a
        have hsnoc : Fin.snoc (eqv1 ∘ xs) (eqv1 a) = eqv1 ∘ Fin.snoc xs a := by
          funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc]
        exact (ih v (Fin.snoc xs a)).mp (hsnoc ▸ hall (eqv1 a))
      · intro hall p
        have hsnoc : Fin.snoc (eqv1 ∘ xs) p = eqv1 ∘ Fin.snoc xs (eqv1.symm p) := by
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [Fin.snoc_last, Function.comp_apply]
            exact eqv1.right_inv p |>.symm
          · simp [Fin.snoc]
        exact hsnoc ▸ (ih v (Fin.snoc xs (eqv1.symm p))).mpr (hall (eqv1.symm p))
  have hRealize : ∀ u v : Fin n,
      @FirstOrder.Language.Formula.Realize _ (Fin n × Fin 1)
        (copiedGraphStructure G 1 c) _ φ₀ ![eqv1 u, eqv1 v] ↔
      @FirstOrder.Language.Formula.Realize _ (Fin n) G.structure _ φ ![u, v] := by
    intro u v
    have h1 := @FirstOrder.Language.LHom.realize_onFormula FirstOrder.Language.graph
      (graphWithColors 0) (Fin n × Fin 1) (blowupGraph G 1).structure (Fin 2)
      (copiedGraphStructure G 1 c) (graphToGraphWithColors 0) hExp φ
      ![eqv1 u, eqv1 v]
    have hv : (![eqv1 u, eqv1 v] : Fin 2 → Fin n × Fin 1) = eqv1 ∘ ![u, v] := by
      funext i; fin_cases i <;> rfl
    have hdef : (eqv1 ∘ (default : Fin 0 → Fin n)) = default := Subsingleton.elim _ _
    have h3 : @FirstOrder.Language.Formula.Realize _ (Fin n × Fin 1) (blowupGraph G 1).structure
        _ φ ![eqv1 u, eqv1 v] ↔
      @FirstOrder.Language.Formula.Realize _ (Fin n) G.structure _ φ ![u, v] := by
      change @FirstOrder.Language.BoundedFormula.Realize _ _ (blowupGraph G 1).structure _ _ φ
          ![eqv1 u, eqv1 v] default ↔
        @FirstOrder.Language.BoundedFormula.Realize _ _ G.structure _ _ φ ![u, v] default
      rw [hv, ← hdef]
      exact hBF φ ![u, v] default
    exact h1.trans h3
  have hIso : formulaGraph G φ ≃g (T.interpret hT G c).induce Set.univ :=
    { toEquiv := eqv1.trans (Equiv.Set.univ (Fin n × Fin 1)).symm
      map_rel_iff' := by
        intro u v
        change @FirstOrder.Language.Formula.Realize _ (Fin n × Fin 1)
          (copiedGraphStructure G 1 c) _ ψ ![eqv1 u, eqv1 v] ↔
          (formulaGraph G φ).Adj u v
        rw [show ψ = symmetrizeIrreflFormula φ₀ from rfl,
          realize_symmetrizeIrreflFormula G c φ₀ (eqv1 u) (eqv1 v),
          hRealize u v, hRealize v u, eqv1.injective.ne_iff, formulaGraph, and_comm] }
  exact ⟨n, G, hG, c, Set.univ, ⟨eH.trans hIso⟩⟩

/-! ### Non-Vacuity Witness: Matchings From Edgeless Graphs via `sameOrigin` -/

/-- The `0`-color `2`-copy transduction `sameOrigin x y ∧ x ≠ y` produces arbitrarily large
matchings `k K_2` from the family of edgeless graphs (`⊥`), witnessing why `sameOrigin` is
required for transitivity. -/
example (k : ℕ) :
    let edgeless : GraphFamily :=
      { slice := fun n ↦ {G : SimpleGraph (Fin n) | G = ⊥}
        iso_closed := by
          rintro n G H ⟨e⟩
          constructor
          · rintro rfl; ext u v
            exact iff_of_false (fun hadj ↦ e.symm.map_rel_iff.mpr hadj) not_false
          · rintro rfl; ext u v
            exact iff_of_false (fun hadj ↦ e.map_rel_iff.mpr hadj) not_false }
    let matching : SimpleGraph (Fin k × Fin 2) :=
      { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
    ∃ 𝒟 : GraphFamily, IsFOTransductionOf 𝒟 edgeless ∧ 𝒟.Mem matching := by
  intro edgeless matching
  let sameXY : (graphWithColors 0).Formula (Fin 2) :=
    FirstOrder.Language.BoundedFormula.rel (L := graphWithColors 0) .sameOrigin
      ![FirstOrder.Language.Term.var (Sum.inl 0), FirstOrder.Language.Term.var (Sum.inl 1)]
  let φ : (graphWithColors 0).Formula (Fin 2) := irreflFormula sameXY
  let T : FirstOrderGraphTransduction := ⟨2, 0, φ⟩
  have hT : T.WellFormed.{0} :=
    wellFormed_irreflFormula (Nat.zero_lt_succ 1) sameXY fun G c a b ↦ by
      change (a.1 = b.1) ↔ (b.1 = a.1)
      exact eq_comm
  refine ⟨T.applyFamily hT edgeless, ⟨T, hT, le_rfl⟩, ?_⟩
  let c : Fin 0 → Set (Fin k × Fin 2) := fun i ↦ i.elim0
  have hIso : matching ≃g (T.interpret hT (⊥ : SimpleGraph (Fin k)) c).induce Set.univ :=
    { toEquiv := (Equiv.Set.univ (Fin k × Fin 2)).symm
      map_rel_iff' := by
        intro p q
        let _ : (graphWithColors 0).Structure (Fin k × Fin 2) :=
          copiedGraphStructure (⊥ : SimpleGraph (Fin k)) 2 c
        simp only [T, φ, irreflFormula, sameXY, SimpleGraph.induce_adj,
          FirstOrderGraphTransduction.interpret, FirstOrder.Language.Formula.realize_inf,
          FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal,
          FirstOrder.Language.Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (p.1 = q.1 ∧ ¬p = q) ↔ (p.1 = q.1 ∧ p.2 ≠ q.2)
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Prod.ext h1 h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (congrArg Prod.snd h)⟩⟩ }
  let eFin : Fin (k * 2) ≃ Fin k × Fin 2 := finProdFinEquiv.symm
  let H : SimpleGraph (Fin (k * 2)) :=
    { Adj := fun i j ↦ matching.Adj (eFin i) (eFin j)
      symm := ⟨fun _ _ h ↦ matching.adj_symm h⟩
      loopless := ⟨fun _ h ↦ matching.loopless.irrefl _ h⟩ }
  have heH : H ≃g (T.interpret hT (⊥ : SimpleGraph (Fin k)) c).induce Set.univ :=
    { toEquiv := eFin.trans hIso.toEquiv
      map_rel_iff' := fun {i j} ↦ hIso.map_rel_iff }
  refine ⟨k * 2, H, ⟨k, ⊥, rfl, c, Set.univ, ⟨heH⟩⟩, ⟨?_⟩⟩
  exact
    { toEquiv := eFin.symm
      map_rel_iff' := fun {p q} ↦ by simp [H] }

end PaperLib.SimpleGraph
