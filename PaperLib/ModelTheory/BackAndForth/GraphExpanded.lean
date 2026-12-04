module

public import TauCeti.ModelTheory.BackAndForth.AtomicType
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Language
public import TauCeti.ModelTheory.Infinitary.IndexCoding

/-!
# Graph-Expanded Carriers, Isomorphism Bijection, and Atomic-Type Correspondence

This module introduces the canonical carrier synonym `FirstOrder.Language.GraphExpanded` equipping
any `L`-structure `M` with `TauCeti`'s relational `L.graphLanguage`-structure
`FirstOrder.Language.graphExpansion L M`. It constructs the explicit bijection
`FirstOrder.Language.equivGraphExpandedEquiv` between `L`-isomorphisms `M ≃[L] N` and
`L.graphLanguage`-isomorphisms `L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N`, and
characterizes `TauCeti.SameAtomicType` on graph expansions in terms of variable equations, flat
function-graph equations, and base relations
(`FirstOrder.Language.sameAtomicType_graphExpanded_iff`).

## Main declarations

- `FirstOrder.Language.GraphExpanded`, `FirstOrder.Language.toGraphExpanded`,
  `FirstOrder.Language.ofGraphExpanded`, `FirstOrder.Language.instStructureGraphExpanded`,
  `FirstOrder.Language.indexCodingGraphExpanded`
- `FirstOrder.Language.Equiv.toGraphExpanded`, `FirstOrder.Language.Equiv.ofGraphExpanded`,
  `FirstOrder.Language.equivGraphExpandedEquiv`,
  `FirstOrder.Language.nonempty_equiv_graphExpanded_iff`
- `FirstOrder.Language.sameAtomicType_graphExpanded_iff`
-/

@[expose] public section

namespace FirstOrder.Language

section GraphExpanded

universe u v w w' w'' uκ

/-- Type synonym equipping the carrier `M` of an `L`-structure with its canonical relational
`L.graphLanguage`-structure `FirstOrder.Language.graphExpansion L M`. -/
def GraphExpanded : Language.{u, v} → Type w → Type w :=
  Function.const (Language.{u, v}) id

variable (L : Language.{u, v})

/-- Canonical bijection from `M` onto its graph-expanded carrier `L.GraphExpanded M`. -/
def toGraphExpanded {M : Type w} : M ≃ L.GraphExpanded M := _root_.Equiv.refl M

/-- Canonical bijection from the graph-expanded carrier `L.GraphExpanded M` back onto `M`. -/
def ofGraphExpanded {M : Type w} : L.GraphExpanded M ≃ M := _root_.Equiv.refl M

variable {L}

/-- The inverse of `L.toGraphExpanded` is `L.ofGraphExpanded`. -/
@[simp, grind =] theorem toGraphExpanded_symm {M : Type w} :
    (L.toGraphExpanded (M := M)).symm = L.ofGraphExpanded := rfl

/-- The inverse of `L.ofGraphExpanded` is `L.toGraphExpanded`. -/
@[simp, grind =] theorem ofGraphExpanded_symm {M : Type w} :
    (L.ofGraphExpanded (M := M)).symm = L.toGraphExpanded := rfl

/-- Applying `L.ofGraphExpanded` after `L.toGraphExpanded` is the identity on `M`. -/
@[simp, grind =] theorem ofGraphExpanded_toGraphExpanded {M : Type w} (x : M) :
    L.ofGraphExpanded (L.toGraphExpanded x) = x := rfl

/-- Applying `L.toGraphExpanded` after `L.ofGraphExpanded` is the identity on
`L.GraphExpanded M`. -/
@[simp, grind =] theorem toGraphExpanded_ofGraphExpanded {M : Type w} (x : L.GraphExpanded M) :
    L.toGraphExpanded (L.ofGraphExpanded x) = x := rfl

/-- Point-free left-inverse identity `L.ofGraphExpanded ∘ L.toGraphExpanded = id`. -/
@[simp] theorem ofGraphExpanded_comp_toGraphExpanded {M : Type w} :
    (L.ofGraphExpanded (M := M)) ∘ L.toGraphExpanded = id := rfl

/-- Point-free right-inverse identity `L.toGraphExpanded ∘ L.ofGraphExpanded = id`. -/
@[simp] theorem toGraphExpanded_comp_ofGraphExpanded {M : Type w} :
    (L.toGraphExpanded (M := M)) ∘ L.ofGraphExpanded = id := rfl

/-- `L.GraphExpanded M` inherits `Nonempty` from `M`. -/
instance instNonemptyGraphExpanded {M : Type w} [Nonempty M] : Nonempty (L.GraphExpanded M) :=
  ‹Nonempty M›

/-- `L.GraphExpanded M` inherits `IsEmpty` from `M`. -/
instance instIsEmptyGraphExpanded {M : Type w} [IsEmpty M] : IsEmpty (L.GraphExpanded M) :=
  ‹IsEmpty M›

/-- `L.GraphExpanded M` inherits `Subsingleton` from `M`. -/
instance instSubsingletonGraphExpanded {M : Type w} [Subsingleton M] :
    Subsingleton (L.GraphExpanded M) := ‹Subsingleton M›

/-- `L.GraphExpanded M` inherits `Nontrivial` from `M`. -/
instance instNontrivialGraphExpanded {M : Type w} [Nontrivial M] :
    Nontrivial (L.GraphExpanded M) := ‹Nontrivial M›

/-- `L.GraphExpanded M` inherits `Finite` from `M`. -/
instance instFiniteGraphExpanded {M : Type w} [Finite M] : Finite (L.GraphExpanded M) := ‹Finite M›

/-- `L.GraphExpanded M` inherits `Infinite` from `M`. -/
instance instInfiniteGraphExpanded {M : Type w} [Infinite M] : Infinite (L.GraphExpanded M) :=
  ‹Infinite M›

/-- `L.GraphExpanded M` inherits `Countable` from `M`. -/
instance instCountableGraphExpanded {M : Type w} [Countable M] : Countable (L.GraphExpanded M) :=
  ‹Countable M›

/-- `L.GraphExpanded M` inherits `Encodable` from `M`. -/
instance instEncodableGraphExpanded {M : Type w} [Encodable M] : Encodable (L.GraphExpanded M) :=
  ‹Encodable M›

/-- Transport an `IndexCoding` of `N` into `κ` to `L.GraphExpanded N`. -/
def indexCodingGraphExpanded (L : Language.{u, v}) {N : Type w'} {κ : Type uκ}
    (c : TauCeti.IndexCoding N κ) : TauCeti.IndexCoding (L.GraphExpanded N) κ where
  encode x := c.encode (L.ofGraphExpanded x)
  decode k := (c.decode k).map L.toGraphExpanded
  decode_encode x := by simp

/-- Encoding in `L.indexCodingGraphExpanded c` applies `c.encode` after `L.ofGraphExpanded`. -/
@[simp, grind =] theorem indexCodingGraphExpanded_encode {N : Type w'} {κ : Type uκ}
    (c : TauCeti.IndexCoding N κ) (x : L.GraphExpanded N) :
    (L.indexCodingGraphExpanded c).encode x = c.encode (L.ofGraphExpanded x) := rfl

/-- Decoding in `L.indexCodingGraphExpanded c` maps `L.toGraphExpanded` over `c.decode`. -/
@[simp, grind =] theorem indexCodingGraphExpanded_decode {N : Type w'} {κ : Type uκ}
    (c : TauCeti.IndexCoding N κ) (k : κ) :
    (L.indexCodingGraphExpanded c).decode k = (c.decode k).map L.toGraphExpanded := rfl

/-- Canonical relational `L.graphLanguage`-structure on `L.GraphExpanded M`, interpreting
`GraphRelation.base R` as `R` and `GraphRelation.graph f` as the graph `f(x₀, …, x_{k-1}) = y`. -/
instance instStructureGraphExpanded {M : Type w} [L.Structure M] :
    L.graphLanguage.Structure (L.GraphExpanded M) :=
  graphExpansion L M

/-- Base relations `GraphRelation.base R` in `L.GraphExpanded M` evaluate `R` on `M`. -/
@[simp, grind =] theorem relMap_graphExpanded_base {M : Type w} [L.Structure M] {l : ℕ}
    (R : L.Relations l) (xs : Fin l → L.GraphExpanded M) :
    Structure.RelMap (L := L.graphLanguage) (GraphRelation.base R) xs ↔
      Structure.RelMap (L := L) R (L.ofGraphExpanded ∘ xs) :=
  @graphExpansion_relMap_base L M _ l R (L.ofGraphExpanded ∘ xs)

/-- Graph relations `GraphRelation.graph f` in `L.GraphExpanded M` test whether `f` applied to the
initial `k` arguments equals the last argument. -/
@[simp, grind =] theorem relMap_graphExpanded_graph {M : Type w} [L.Structure M] {k : ℕ}
    (f : L.Functions k) (xs : Fin (k + 1) → L.GraphExpanded M) :
    Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) xs ↔
      Structure.funMap (L := L) f (Fin.init (L.ofGraphExpanded ∘ xs)) =
        L.ofGraphExpanded (xs (Fin.last k)) :=
  @graphExpansion_relMap_graph L M _ k f (L.ofGraphExpanded ∘ xs)

/-- Push an `L`-isomorphism `M ≃[L] N` forward to an `L.graphLanguage`-isomorphism between the
graph-expanded structures `L.GraphExpanded M` and `L.GraphExpanded N`. -/
def Equiv.toGraphExpanded {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N where
  toEquiv := L.ofGraphExpanded.trans (e.toEquiv.trans L.toGraphExpanded)
  map_fun' f := PEmpty.elim f
  map_rel' {m} S xs := by
    cases S with
    | base R =>
      rw [relMap_graphExpanded_base, relMap_graphExpanded_base]
      exact e.map_rel R (L.ofGraphExpanded ∘ xs)
    | @graph k f =>
      rw [relMap_graphExpanded_graph, relMap_graphExpanded_graph]
      have hinit : Fin.init (e.toFun ∘ (L.ofGraphExpanded ∘ xs)) =
          e ∘ Fin.init (L.ofGraphExpanded ∘ xs) := rfl
      change Structure.funMap (L := L) f (Fin.init (e.toFun ∘ (L.ofGraphExpanded ∘ xs))) =
          e (L.ofGraphExpanded (xs (Fin.last k))) ↔ _
      rw [hinit, ← e.map_fun, e.injective.eq_iff]

/-- Pull an `L.graphLanguage`-isomorphism `L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N`
back to an `L`-isomorphism `M ≃[L] N`. -/
def Equiv.ofGraphExpanded {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) : M ≃[L] N where
  toEquiv := L.toGraphExpanded.trans (e.toEquiv.trans L.ofGraphExpanded)
  map_fun' {k} f xs := by
    have h := (e.map_rel (GraphRelation.graph f)
      (Fin.snoc (L.toGraphExpanded ∘ xs) (L.toGraphExpanded (Structure.funMap f xs)))).mpr
      (by simp [relMap_graphExpanded_graph, Fin.init_def])
    rw [relMap_graphExpanded_graph] at h
    have hinit :
        Fin.init (L.ofGraphExpanded ∘ e ∘
          Fin.snoc (L.toGraphExpanded ∘ xs) (L.toGraphExpanded (Structure.funMap f xs))) =
          (fun x ↦ L.ofGraphExpanded (e (L.toGraphExpanded x))) ∘ xs := by
      funext i
      simp [Fin.init_def]
    have hlast :
        L.ofGraphExpanded ((e ∘ Fin.snoc (L.toGraphExpanded ∘ xs)
          (L.toGraphExpanded (Structure.funMap f xs))) (Fin.last k)) =
          L.ofGraphExpanded (e (L.toGraphExpanded (Structure.funMap f xs))) := by
      simp
    rw [hinit, hlast] at h
    exact h.symm
  map_rel' {l} R xs := by
    have h := e.map_rel (GraphRelation.base R) (L.toGraphExpanded ∘ xs)
    rw [relMap_graphExpanded_base, relMap_graphExpanded_base] at h
    exact h

/-- Evaluating `e.toGraphExpanded` conjugates `e` by `L.ofGraphExpanded` and `L.toGraphExpanded`. -/
@[simp, grind =] theorem Equiv.toGraphExpanded_apply {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (x : L.GraphExpanded M) :
    e.toGraphExpanded x = L.toGraphExpanded (e (L.ofGraphExpanded x)) := rfl

/-- Evaluating `Equiv.ofGraphExpanded e` conjugates `e` by `L.toGraphExpanded` and
`L.ofGraphExpanded`. -/
@[simp, grind =] theorem Equiv.ofGraphExpanded_apply {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) (x : M) :
    Equiv.ofGraphExpanded e x = L.ofGraphExpanded (e (L.toGraphExpanded x)) := rfl

/-- Pulling back `e.toGraphExpanded` recovers `e`. -/
@[simp, grind =] theorem Equiv.ofGraphExpanded_toGraphExpanded {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    Equiv.ofGraphExpanded e.toGraphExpanded = e := by ext x; rfl

/-- Pushing forward `Equiv.ofGraphExpanded e` recovers `e`. -/
@[simp, grind =] theorem Equiv.toGraphExpanded_ofGraphExpanded {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) :
    (Equiv.ofGraphExpanded e).toGraphExpanded = e := by ext x; rfl

/-- `Equiv.toGraphExpanded` preserves the identity isomorphism. -/
@[simp, grind =] theorem Equiv.toGraphExpanded_refl (M : Type w) [L.Structure M] :
    (Equiv.refl L M).toGraphExpanded = Equiv.refl L.graphLanguage (L.GraphExpanded M) := by
  ext x; rfl

/-- `Equiv.toGraphExpanded` commutes with inversion of isomorphisms. -/
@[simp, grind =] theorem Equiv.toGraphExpanded_symm {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    e.symm.toGraphExpanded = e.toGraphExpanded.symm := by ext x; rfl

/-- `Equiv.toGraphExpanded` commutes with composition of isomorphisms. -/
@[simp, grind =] theorem Equiv.toGraphExpanded_comp {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] (e₁ : M ≃[L] N) (e₂ : N ≃[L] P) :
    (e₂.comp e₁).toGraphExpanded = e₂.toGraphExpanded.comp e₁.toGraphExpanded := by ext x; rfl

/-- Explicit bijection between `L`-isomorphisms `M ≃[L] N` and `L.graphLanguage`-isomorphisms
`L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N`. -/
def equivGraphExpandedEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (M ≃[L] N) ≃ (L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) where
  toFun := Equiv.toGraphExpanded
  invFun := Equiv.ofGraphExpanded
  left_inv := Equiv.ofGraphExpanded_toGraphExpanded
  right_inv := Equiv.toGraphExpanded_ofGraphExpanded

/-- Applying `equivGraphExpandedEquiv` to `e` yields `e.toGraphExpanded`. -/
@[simp, grind =] theorem equivGraphExpandedEquiv_apply {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    equivGraphExpandedEquiv e = e.toGraphExpanded := rfl

/-- Applying the inverse of `equivGraphExpandedEquiv` to `e` yields `Equiv.ofGraphExpanded e`. -/
@[simp, grind =] theorem equivGraphExpandedEquiv_symm_apply {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N]
    (e : L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) :
    equivGraphExpandedEquiv.symm e = Equiv.ofGraphExpanded e := rfl

/-- Two `L`-structures are isomorphic if and only if their graph expansions are isomorphic over
`L.graphLanguage`. -/
theorem nonempty_equiv_graphExpanded_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    Nonempty (L.GraphExpanded M ≃[L.graphLanguage] L.GraphExpanded N) ↔ Nonempty (M ≃[L] N) :=
  equivGraphExpandedEquiv.symm.nonempty_congr

/-- Two `n`-tuples `a` in `M` and `b` in `N` have the same atomic type in `L.GraphExpanded M` and
`L.GraphExpanded N` if and only if they agree on all variable equations, all flat function-graph
equations `f(a_{g(0)}, …, a_{g(k-1)}) = a_r`, and all base relations
`R(a_{g(0)}, …, a_{g(l-1)})`. -/
theorem sameAtomicType_graphExpanded_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    TauCeti.SameAtomicType (L := L.graphLanguage)
      (L.toGraphExpanded ∘ a) (L.toGraphExpanded ∘ b) ↔
      (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
      (∀ {k : ℕ} (f : L.Functions k) (g : Fin k → Fin n) (r : Fin n),
        Structure.funMap (L := L) f (a ∘ g) = a r ↔
          Structure.funMap (L := L) f (b ∘ g) = b r) ∧
      (∀ {l : ℕ} (R : L.Relations l) (g : Fin l → Fin n),
        Structure.RelMap (L := L) R (a ∘ g) ↔ Structure.RelMap (L := L) R (b ∘ g)) := by
  rw [TauCeti.sameAtomicType_iff]
  constructor
  · rintro ⟨heq, hrel⟩
    refine ⟨heq, fun {k} f g r ↦ ?_, fun {l} R g ↦ ?_⟩
    · have h := hrel (GraphRelation.graph f) (Fin.snoc g r)
      rw [relMap_graphExpanded_graph, relMap_graphExpanded_graph] at h
      have ha : Fin.init (L.ofGraphExpanded ∘ (L.toGraphExpanded ∘ a) ∘ Fin.snoc g r) = a ∘ g := by
        funext i; simp [Fin.init_def]
      have hb : Fin.init (L.ofGraphExpanded ∘ (L.toGraphExpanded ∘ b) ∘ Fin.snoc g r) = b ∘ g := by
        funext i; simp [Fin.init_def]
      simpa only [ha, hb, Function.comp_apply, Fin.snoc_last, ofGraphExpanded_toGraphExpanded]
        using h
    · have h := hrel (GraphRelation.base R) g
      rw [relMap_graphExpanded_base, relMap_graphExpanded_base] at h
      exact h
  · rintro ⟨heq, hfun, hbase⟩
    refine ⟨heq, fun {m} S h ↦ ?_⟩
    cases S with
    | base R =>
      rw [relMap_graphExpanded_base, relMap_graphExpanded_base]
      exact hbase R h
    | @graph k f =>
      rw [relMap_graphExpanded_graph, relMap_graphExpanded_graph]
      exact hfun f (Fin.init h) (h (Fin.last k))

end GraphExpanded

end FirstOrder.Language
