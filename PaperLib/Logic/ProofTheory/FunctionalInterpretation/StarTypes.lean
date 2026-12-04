module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.SetNotation
public import Mathlib.Data.Finset.Max
public import PaperLib.Computability.TypeTheory.SimpleType

/-!
# Multi-Sorted Finite Types, Star Types, and Non-Empty Finite Sets

This module develops the type-theoretic and set-theoretic foundations for higher-order functional
interpretations with star witnessing types:

- `FunctionalInterpretation.NonemptyFinSet`: non-empty finite subsets of an arbitrary type $\alpha$,
  without requiring decidable equality on $\alpha$, equipped with singleton, binary union, indexed
  union, and the natural-number maximum functional `NonemptyFinSet.natMax`.
- `FunctionalInterpretation.FiniteType`: multi-sorted finite types generated from an arbitrary
  collection of ground sorts $S$ via the function-space arrow, together with their full
  set-theoretic interpretation `FiniteType.eval` and equivalence `FiniteType.equivSimpleType` with
  single-sorted `SimpleType` when $S = \mathrm{PUnit}$.
- `FunctionalInterpretation.StarType`: witnessing star types generated from ground witnessing sorts
  $W$ via arrow and finite-set star constructors, together with their full set-theoretic
  interpretation `StarType.eval` and canonical default inhabitants `StarType.defaultVal`.
- `FunctionalInterpretation.TupleVal`: right-nested heterogeneous products interpreting tuples
  `List (StarType W)` of witnessing types, together with curried tuple function types `arrowList`,
  `funTuple`, star-lifted tuples `starTuple`, component-wise membership `TupleVal.mem`, singleton
  tuples, union tuples, and indexed-union tuples.

## Main declarations

- `FunctionalInterpretation.NonemptyFinSet`, `FunctionalInterpretation.NonemptyFinSet.singleton`,
  `FunctionalInterpretation.NonemptyFinSet.union`,
  `FunctionalInterpretation.NonemptyFinSet.biUnion`,
  `FunctionalInterpretation.NonemptyFinSet.biUnion_singleton`,
  `FunctionalInterpretation.NonemptyFinSet.biUnion_union`,
  `FunctionalInterpretation.NonemptyFinSet.natMax`,
  `FunctionalInterpretation.NonemptyFinSet.natIic`.
- `FunctionalInterpretation.FiniteType`, `FunctionalInterpretation.FiniteType.eval`,
  `FunctionalInterpretation.FiniteType.order`, `FunctionalInterpretation.FiniteType.defaultVal`,
  `FunctionalInterpretation.FiniteType.equivSimpleType`.
- `FunctionalInterpretation.StarType`, `FunctionalInterpretation.StarType.ofFiniteType`,
  `FunctionalInterpretation.StarType.eval`, `FunctionalInterpretation.StarType.defaultVal`.
- `FunctionalInterpretation.arrowList`, `FunctionalInterpretation.funTuple`,
  `FunctionalInterpretation.starTuple`, `FunctionalInterpretation.TupleVal`,
  `FunctionalInterpretation.TupleVal.applyArrowList`,
  `FunctionalInterpretation.TupleVal.curryArrowList`,
  `FunctionalInterpretation.TupleVal.applyTuple`, `FunctionalInterpretation.TupleVal.mem`,
  `FunctionalInterpretation.TupleVal.singletonTuple`,
  `FunctionalInterpretation.TupleVal.unionTuple`,
  `FunctionalInterpretation.TupleVal.tupleBiUnion`,
  `FunctionalInterpretation.TupleVal.biUnionTuple`,
  `FunctionalInterpretation.TupleVal.defaultTuple`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w

/-! ### Non-empty finite sets -/

/-- A non-empty finite subset of an arbitrary type `α`, represented via its underlying `Set α`
so that higher-order function types require no decidable equality instance. -/
@[ext]
structure NonemptyFinSet (α : Type u) : Type u where
  /-- The underlying set of elements. -/
  carrier : Set α
  /-- Finiteness of the underlying set. -/
  finite : carrier.Finite
  /-- Non-emptiness of the underlying set. -/
  nonempty : carrier.Nonempty

namespace NonemptyFinSet

/-- Membership in a `NonemptyFinSet α` is membership in its underlying set. -/
instance instMembership {α : Type u} : Membership α (NonemptyFinSet α) where
  mem s x := x ∈ s.carrier

/-- Unfolding lemma for membership in a `NonemptyFinSet`. -/
lemma mem_def {α : Type u} {s : NonemptyFinSet α} {x : α} :
    (x ∈ s) = (x ∈ s.carrier) := rfl

/-- Characterization of membership in a `NonemptyFinSet`. -/
lemma mem_iff {α : Type u} {s : NonemptyFinSet α} {x : α} :
    x ∈ s ↔ x ∈ s.carrier := Iff.rfl

/-- Extensionality for `NonemptyFinSet` in terms of membership. -/
@[ext]
theorem ext_mem {α : Type u} {s t : NonemptyFinSet α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  apply NonemptyFinSet.ext
  ext x
  exact h x

/-- Every `NonemptyFinSet` contains at least one element. -/
theorem exists_mem {α : Type u} (s : NonemptyFinSet α) : ∃ x : α, x ∈ s :=
  s.nonempty

/-- The singleton non-empty finite set $\{x\}$. -/
def singleton {α : Type u} (x : α) : NonemptyFinSet α where
  carrier := {x}
  finite := Set.finite_singleton x
  nonempty := Set.singleton_nonempty x

/-- Unfolding lemma for the carrier of `singleton`. -/
@[simp]
lemma singleton_carrier {α : Type u} (x : α) : (singleton x).carrier = {x} := rfl

/-- Membership in a singleton non-empty finite set. -/
@[simp]
theorem mem_singleton {α : Type u} {x y : α} : y ∈ singleton x ↔ y = x :=
  Set.mem_singleton_iff

/-- Binary union $s \cup t$ of two non-empty finite sets. -/
def union {α : Type u} (s t : NonemptyFinSet α) : NonemptyFinSet α where
  carrier := s.carrier ∪ t.carrier
  finite := s.finite.union t.finite
  nonempty := s.nonempty.mono Set.subset_union_left

/-- Unfolding lemma for the carrier of `union`. -/
@[simp]
lemma union_carrier {α : Type u} (s t : NonemptyFinSet α) :
    (union s t).carrier = s.carrier ∪ t.carrier := rfl

/-- Membership in a binary union of non-empty finite sets. -/
@[simp]
theorem mem_union {α : Type u} {s t : NonemptyFinSet α} {x : α} :
    x ∈ union s t ↔ x ∈ s ∨ x ∈ t :=
  Set.mem_union x s.carrier t.carrier

/-- Commutativity of binary union of non-empty finite sets. -/
theorem union_comm {α : Type u} (s t : NonemptyFinSet α) : union s t = union t s := by
  ext x
  simp [or_comm]

/-- Associativity of binary union of non-empty finite sets. -/
theorem union_assoc {α : Type u} (r s t : NonemptyFinSet α) :
    union (union r s) t = union r (union s t) := by
  ext x
  simp [or_assoc]

/-- Idempotence of binary union of non-empty finite sets. -/
@[simp]
theorem union_self {α : Type u} (s : NonemptyFinSet α) : union s s = s := by
  ext x
  simp

/-- Left inclusion into a binary union. -/
theorem mem_union_left {α : Type u} {s t : NonemptyFinSet α} {x : α} (hx : x ∈ s) :
    x ∈ union s t :=
  mem_union.mpr (Or.inl hx)

/-- Right inclusion into a binary union. -/
theorem mem_union_right {α : Type u} {s t : NonemptyFinSet α} {x : α} (hx : x ∈ t) :
    x ∈ union s t :=
  mem_union.mpr (Or.inr hx)

/-- Indexed union $\bigcup_{x \in s} f(x)$ of non-empty finite sets. -/
def biUnion {α : Type u} {β : Type v} (s : NonemptyFinSet α)
    (f : α → NonemptyFinSet β) : NonemptyFinSet β where
  carrier := ⋃ x ∈ s.carrier, (f x).carrier
  finite := s.finite.biUnion fun x _ ↦ (f x).finite
  nonempty := by
    obtain ⟨x, hx⟩ := s.nonempty
    obtain ⟨y, hy⟩ := (f x).nonempty
    exact ⟨y, Set.mem_biUnion hx hy⟩

/-- Unfolding lemma for the carrier of `biUnion`. -/
@[simp]
lemma biUnion_carrier {α : Type u} {β : Type v} (s : NonemptyFinSet α)
    (f : α → NonemptyFinSet β) :
    (biUnion s f).carrier = ⋃ x ∈ s.carrier, (f x).carrier := rfl

/-- Membership in an indexed union of non-empty finite sets. -/
@[simp]
theorem mem_biUnion {α : Type u} {β : Type v} {s : NonemptyFinSet α}
    {f : α → NonemptyFinSet β} {y : β} :
    y ∈ biUnion s f ↔ ∃ x, x ∈ s ∧ y ∈ f x := by
  simp [mem_iff]

/-- Star-calculus reduction law $\bigcup_{y \in \{x\}} f(y) = f(x)$. -/
@[simp]
theorem biUnion_singleton {α : Type u} {β : Type v} (x : α) (f : α → NonemptyFinSet β) :
    biUnion (singleton x) f = f x := by
  ext y
  simp

/-- Star-calculus reduction law
$\bigcup_{z \in s \cup t} f(z) = (\bigcup_{z \in s} f(z)) \cup (\bigcup_{z \in t} f(z))$. -/
@[simp]
theorem biUnion_union {α : Type u} {β : Type v} (s t : NonemptyFinSet α)
    (f : α → NonemptyFinSet β) :
    biUnion (union s t) f = union (biUnion s f) (biUnion t f) := by
  ext y
  simp only [mem_biUnion, mem_union]
  constructor
  · rintro ⟨x, hx | hx, hy⟩
    · exact Or.inl ⟨x, hx, hy⟩
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
    · exact ⟨x, Or.inl hx, hy⟩
    · exact ⟨x, Or.inr hx, hy⟩

/-- The maximum element $\mathrm{m}(s)$ of a non-empty finite set $s \subseteq \mathbb{N}$. -/
noncomputable def natMax (s : NonemptyFinSet ℕ) : ℕ :=
  s.finite.toFinset.max' (by
    obtain ⟨n, hn⟩ := s.nonempty
    exact ⟨n, s.finite.mem_toFinset.mpr hn⟩)

/-- Unfolding lemma for `natMax`. -/
lemma natMax_def (s : NonemptyFinSet ℕ) :
    natMax s = s.finite.toFinset.max' (by
      obtain ⟨n, hn⟩ := s.nonempty
      exact ⟨n, s.finite.mem_toFinset.mpr hn⟩) := rfl

/-- The maximum `natMax s` belongs to `s`. -/
theorem natMax_mem (s : NonemptyFinSet ℕ) : natMax s ∈ s := by
  have h := Finset.max'_mem s.finite.toFinset (by
    obtain ⟨n, hn⟩ := s.nonempty
    exact ⟨n, s.finite.mem_toFinset.mpr hn⟩)
  exact s.finite.mem_toFinset.mp h

/-- Every element of a non-empty finite set of natural numbers is bounded by `natMax`. -/
theorem le_natMax {s : NonemptyFinSet ℕ} {n : ℕ} (hn : n ∈ s) : n ≤ natMax s := by
  exact Finset.le_max' s.finite.toFinset n (s.finite.mem_toFinset.mpr hn)

/-- The maximum of a singleton natural-number set $\{n\}$ is $n$. -/
@[simp]
theorem natMax_singleton (n : ℕ) : natMax (singleton n) = n := by
  apply le_antisymm
  · have hm : natMax (singleton n) ∈ singleton n := natMax_mem (singleton n)
    exact le_of_eq (mem_singleton.mp hm)
  · exact le_natMax (mem_singleton.mpr rfl)

/-- The maximum of a union of two non-empty finite sets of natural numbers is the maximum of
their maxima. -/
@[simp]
theorem natMax_union (s t : NonemptyFinSet ℕ) :
    natMax (union s t) = max (natMax s) (natMax t) := by
  apply le_antisymm
  · have hm : natMax (union s t) ∈ union s t := natMax_mem (union s t)
    rcases mem_union.mp hm with hs | ht
    · exact le_max_of_le_left (le_natMax hs)
    · exact le_max_of_le_right (le_natMax ht)
  · exact max_le (le_natMax (mem_union_left (natMax_mem s)))
      (le_natMax (mem_union_right (natMax_mem t)))

/-- The non-empty finite initial segment $\{0, 1, \dots, n\} \subseteq \mathbb{N}$. -/
def natIic (n : ℕ) : NonemptyFinSet ℕ where
  carrier := Set.Iic n
  finite := (Finset.range (n + 1)).finite_toSet.subset fun _ hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  nonempty := ⟨0, Nat.zero_le n⟩

/-- Membership in `natIic n` is equivalent to $k \le n$. -/
@[simp]
theorem mem_natIic {n k : ℕ} : k ∈ natIic n ↔ k ≤ n := Iff.rfl

/-- The maximum of $\{0, 1, \dots, n\}$ is $n$. -/
@[simp]
theorem natMax_natIic (n : ℕ) : natMax (natIic n) = n := by
  apply le_antisymm
  · exact mem_natIic.mp (natMax_mem (natIic n))
  · exact le_natMax (mem_natIic.mpr (le_refl n))

end NonemptyFinSet

/-! ### Multi-sorted finite types -/

/-- Multi-sorted finite types over a collection of ground sorts `S`. -/
inductive FiniteType (S : Type u) : Type u
  /-- A ground sort $X \in S$. -/
  | ground : S → FiniteType S
  /-- A function type $\sigma \to \tau$. -/
  | arrow : FiniteType S → FiniteType S → FiniteType S
  deriving Repr, DecidableEq

namespace FiniteType

/-- Every ground sort makes `FiniteType S` inhabited. -/
instance instInhabited {S : Type u} [Inhabited S] : Inhabited (FiniteType S) :=
  ⟨.ground default⟩

/-- Full set-theoretic function-space interpretation of a multi-sorted finite type over an
assignment `G : S → Type v` of ground carriers. -/
def eval {S : Type u} (G : S → Type v) : FiniteType S → Type v
  | .ground X => G X
  | .arrow σ τ => σ.eval G → τ.eval G

/-- Unfolding lemma for `FiniteType.eval` on ground sorts. -/
@[simp]
lemma eval_ground {S : Type u} (G : S → Type v) (X : S) :
    (FiniteType.ground X).eval G = G X := rfl

/-- Unfolding lemma for `FiniteType.eval` on arrow types. -/
@[simp]
lemma eval_arrow {S : Type u} (G : S → Type v) (σ τ : FiniteType S) :
    (FiniteType.arrow σ τ).eval G = (σ.eval G → τ.eval G) := rfl

/-- Order (level) of a multi-sorted finite type: ground sorts have order $0$ and
$\mathrm{order}(\sigma \to \tau) = \max(\mathrm{order}(\sigma) + 1, \mathrm{order}(\tau))$. -/
def order {S : Type u} : FiniteType S → ℕ
  | .ground _ => 0
  | .arrow σ τ => max (σ.order + 1) τ.order

/-- Order of a ground sort is $0$. -/
@[simp]
lemma order_ground {S : Type u} (X : S) : (FiniteType.ground X).order = 0 := rfl

/-- Order of an arrow type. -/
@[simp]
lemma order_arrow {S : Type u} (σ τ : FiniteType S) :
    (FiniteType.arrow σ τ).order = max (σ.order + 1) τ.order := rfl

/-- Canonical constant inhabitant of every finite type induced by ground inhabitants `e`. -/
def defaultVal {S : Type u} {G : S → Type v} (e : ∀ X, G X) :
    (σ : FiniteType S) → σ.eval G
  | .ground X => e X
  | .arrow _ τ => fun _ ↦ defaultVal e τ

/-- Unfolding lemma for `defaultVal` at a ground sort. -/
@[simp]
lemma defaultVal_ground {S : Type u} {G : S → Type v} (e : ∀ X, G X) (X : S) :
    defaultVal e (.ground X) = e X := rfl

/-- Unfolding lemma for `defaultVal` at an arrow type. -/
@[simp]
lemma defaultVal_arrow {S : Type u} {G : S → Type v} (e : ∀ X, G X)
    (σ τ : FiniteType S) :
    defaultVal e (.arrow σ τ) = fun _ ↦ defaultVal e τ := rfl

/-- Embedding of single-sorted `SimpleType` into `FiniteType PUnit`. -/
def ofSimpleType : SimpleType → FiniteType PUnit
  | .base => .ground PUnit.unit
  | .arrow σ τ => .arrow (ofSimpleType σ) (ofSimpleType τ)

/-- Conversion from `FiniteType PUnit` back to `SimpleType`. -/
def toSimpleType : FiniteType PUnit → SimpleType
  | .ground _ => .base
  | .arrow σ τ => .arrow (toSimpleType σ) (toSimpleType τ)

/-- Unfolding lemma for `ofSimpleType` on `.base`. -/
@[simp]
lemma ofSimpleType_base : ofSimpleType .base = .ground PUnit.unit := rfl

/-- Unfolding lemma for `ofSimpleType` on `.arrow`. -/
@[simp]
lemma ofSimpleType_arrow (σ τ : SimpleType) :
    ofSimpleType (.arrow σ τ) = .arrow (ofSimpleType σ) (ofSimpleType τ) := rfl

/-- Unfolding lemma for `toSimpleType` on `.ground`. -/
@[simp]
lemma toSimpleType_ground (u : PUnit) : toSimpleType (.ground u) = .base := rfl

/-- Unfolding lemma for `toSimpleType` on `.arrow`. -/
@[simp]
lemma toSimpleType_arrow (σ τ : FiniteType PUnit) :
    toSimpleType (.arrow σ τ) = .arrow (toSimpleType σ) (toSimpleType τ) := rfl

/-- Left inverse identity `toSimpleType (ofSimpleType σ) = σ`. -/
@[simp]
theorem toSimpleType_ofSimpleType (σ : SimpleType) : toSimpleType (ofSimpleType σ) = σ := by
  induction σ with
  | base => rfl
  | arrow σ τ ihσ ihτ => simp [ihσ, ihτ]

/-- Right inverse identity `ofSimpleType (toSimpleType σ) = σ`. -/
@[simp]
theorem ofSimpleType_toSimpleType (σ : FiniteType PUnit) :
    ofSimpleType (toSimpleType σ) = σ := by
  induction σ with
  | ground u => cases u; rfl
  | arrow σ τ ihσ ihτ => simp [ihσ, ihτ]

/-- Equivalence between `FiniteType PUnit` and `SimpleType`. -/
def equivSimpleType : FiniteType PUnit ≃ SimpleType where
  toFun := toSimpleType
  invFun := ofSimpleType
  left_inv := ofSimpleType_toSimpleType
  right_inv := toSimpleType_ofSimpleType

/-- The interpretation of `ofSimpleType σ` over a constant ground family `fun _ ↦ B` agrees
definitionally with `SimpleType.interp B σ`. -/
@[simp]
theorem eval_ofSimpleType {B : Type v} (σ : SimpleType) :
    (ofSimpleType σ).eval (fun _ ↦ B) = σ.interp B := by
  induction σ with
  | base => rfl
  | arrow σ τ ihσ ihτ => simp [ihσ, ihτ]

end FiniteType

/-! ### Star witnessing types -/

/-- Witnessing star types $\mathcal{W}^\omega_*$ generated from ground witnessing sorts `W`
by function-space arrow and non-empty finite-set star constructors. -/
inductive StarType (W : Type u) : Type u
  /-- A ground witnessing type $W_0 \in W$. -/
  | ground : W → StarType W
  /-- A function witnessing type $\rho \to \tau$. -/
  | arrow : StarType W → StarType W → StarType W
  /-- A non-empty finite-set witnessing type $\rho^*$. -/
  | star : StarType W → StarType W
  deriving Repr, DecidableEq

namespace StarType

/-- Every ground witnessing sort makes `StarType W` inhabited. -/
instance instInhabited {W : Type u} [Inhabited W] : Inhabited (StarType W) :=
  ⟨.ground default⟩

/-- Embedding of multi-sorted finite types into star types. -/
def ofFiniteType {W : Type u} : FiniteType W → StarType W
  | .ground w => .ground w
  | .arrow σ τ => .arrow (ofFiniteType σ) (ofFiniteType τ)

/-- Unfolding lemma for `ofFiniteType` on ground sorts. -/
@[simp]
lemma ofFiniteType_ground {W : Type u} (w : W) :
    ofFiniteType (.ground w) = .ground w := rfl

/-- Unfolding lemma for `ofFiniteType` on arrow types. -/
@[simp]
lemma ofFiniteType_arrow {W : Type u} (σ τ : FiniteType W) :
    ofFiniteType (.arrow σ τ) = .arrow (ofFiniteType σ) (ofFiniteType τ) := rfl

/-- Full set-theoretic interpretation of star types over ground witnessing carriers `G`. -/
def eval {W : Type u} (G : W → Type v) : StarType W → Type v
  | .ground w => G w
  | .arrow ρ τ => ρ.eval G → τ.eval G
  | .star ρ => NonemptyFinSet (ρ.eval G)

/-- Unfolding lemma for `StarType.eval` on ground witnessing types. -/
@[simp]
lemma eval_ground {W : Type u} (G : W → Type v) (w : W) :
    (StarType.ground w).eval G = G w := rfl

/-- Unfolding lemma for `StarType.eval` on arrow witnessing types. -/
@[simp]
lemma eval_arrow {W : Type u} (G : W → Type v) (ρ τ : StarType W) :
    (StarType.arrow ρ τ).eval G = (ρ.eval G → τ.eval G) := rfl

/-- Unfolding lemma for `StarType.eval` on star witnessing types. -/
@[simp]
lemma eval_star {W : Type u} (G : W → Type v) (ρ : StarType W) :
    (StarType.star ρ).eval G = NonemptyFinSet (ρ.eval G) := rfl

/-- The star-type interpretation of an embedded finite type coincides with `FiniteType.eval`. -/
@[simp]
theorem eval_ofFiniteType {W : Type u} (G : W → Type v) (σ : FiniteType W) :
    (ofFiniteType σ).eval G = σ.eval G := by
  induction σ with
  | ground w => rfl
  | arrow σ τ ihσ ihτ => simp [ihσ, ihτ]

/-- Canonical closed inhabitant $e_\tau$ of every star type $\tau \in \mathcal{W}^\omega_*$,
defined by $e_{\rho \to \tau} = \lambda x^\rho.\, e_\tau$ and $e_{\rho^*} = \{e_\rho\}$. -/
def defaultVal {W : Type u} {G : W → Type v} (e : ∀ w, G w) :
    (τ : StarType W) → τ.eval G
  | .ground w => e w
  | .arrow _ τ => fun _ ↦ defaultVal e τ
  | .star ρ => NonemptyFinSet.singleton (defaultVal e ρ)

/-- Unfolding lemma for `StarType.defaultVal` on ground types. -/
@[simp]
lemma defaultVal_ground {W : Type u} {G : W → Type v} (e : ∀ w, G w) (w : W) :
    defaultVal e (.ground w) = e w := rfl

/-- Unfolding lemma for `StarType.defaultVal` on arrow types. -/
@[simp]
lemma defaultVal_arrow {W : Type u} {G : W → Type v} (e : ∀ w, G w) (ρ τ : StarType W) :
    defaultVal e (.arrow ρ τ) = fun _ ↦ defaultVal e τ := rfl

/-- Unfolding lemma for `StarType.defaultVal` on star types. -/
@[simp]
lemma defaultVal_star {W : Type u} {G : W → Type v} (e : ∀ w, G w) (ρ : StarType W) :
    defaultVal e (.star ρ) = NonemptyFinSet.singleton (defaultVal e ρ) := rfl

end StarType

/-! ### Tuples of witnessing types and heterogeneous witness values -/

/-- Curried arrow type $\sigma_1 \to \dots \to \sigma_k \to \tau$ associated with a tuple of
argument star types `σs` and a result star type `τ`. -/
def arrowList {W : Type u} (σs : List (StarType W)) (τ : StarType W) : StarType W :=
  σs.foldr StarType.arrow τ

/-- Unfolding lemma for `arrowList` on the empty list. -/
@[simp]
lemma arrowList_nil {W : Type u} (τ : StarType W) :
    arrowList ([] : List (StarType W)) τ = τ := rfl

/-- Unfolding lemma for `arrowList` on a cons list. -/
@[simp]
lemma arrowList_cons {W : Type u} (σ : StarType W) (σs : List (StarType W)) (τ : StarType W) :
    arrowList (σ :: σs) τ = StarType.arrow σ (arrowList σs τ) := rfl

/-- Currying over a concatenated list of argument types. -/
@[simp]
theorem arrowList_append {W : Type u} (σs τs : List (StarType W)) (ρ : StarType W) :
    arrowList (σs ++ τs) ρ = arrowList σs (arrowList τs ρ) := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- Tuple of curried function types from tuple `σs` to tuple `τs`. Note that `funTuple σs [] = []`
and `funTuple [] τs = τs`. -/
def funTuple {W : Type u} (σs τs : List (StarType W)) : List (StarType W) :=
  τs.map (arrowList σs)

/-- Unfolding lemma for `funTuple`. -/
lemma funTuple_def {W : Type u} (σs τs : List (StarType W)) :
    funTuple σs τs = τs.map (arrowList σs) := rfl

/-- `funTuple` with empty codomain is empty. -/
@[simp]
lemma funTuple_nil_right {W : Type u} (σs : List (StarType W)) :
    funTuple σs ([] : List (StarType W)) = [] := rfl

/-- `funTuple` with empty domain is the identity on the codomain. -/
@[simp]
theorem funTuple_nil_left {W : Type u} (τs : List (StarType W)) :
    funTuple ([] : List (StarType W)) τs = τs := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    change arrowList [] τ :: funTuple [] τs = τ :: τs
    rw [arrowList_nil, ih]

/-- `funTuple` distributes over cons in the codomain. -/
@[simp]
lemma funTuple_cons_right {W : Type u} (σs : List (StarType W)) (τ : StarType W)
    (τs : List (StarType W)) :
    funTuple σs (τ :: τs) = arrowList σs τ :: funTuple σs τs := rfl

/-- `funTuple` distributes over append in the codomain. -/
@[simp]
theorem funTuple_append_right {W : Type u} (σs τs ρs : List (StarType W)) :
    funTuple σs (τs ++ ρs) = funTuple σs τs ++ funTuple σs ρs := by
  simp [funTuple]

/-- Currying law `funTuple (αs ++ βs) γs = funTuple αs (funTuple βs γs)`. -/
@[simp]
theorem funTuple_append_left {W : Type u} (αs βs γs : List (StarType W)) :
    funTuple (αs ++ βs) γs = funTuple αs (funTuple βs γs) := by
  induction γs with
  | nil => rfl
  | cons γ γs ih => simp [ih]

/-- Component-wise star lift $(\tau_1^*, \dots, \tau_k^*)$ of a witnessing type tuple. Note that
`starTuple [] = []`. -/
def starTuple {W : Type u} (τs : List (StarType W)) : List (StarType W) :=
  τs.map StarType.star

/-- Unfolding lemma for `starTuple`. -/
lemma starTuple_def {W : Type u} (τs : List (StarType W)) :
    starTuple τs = τs.map StarType.star := rfl

/-- `starTuple` of the empty tuple is empty. -/
@[simp]
lemma starTuple_nil {W : Type u} :
    starTuple ([] : List (StarType W)) = [] := rfl

/-- `starTuple` on a cons tuple. -/
@[simp]
lemma starTuple_cons {W : Type u} (τ : StarType W) (τs : List (StarType W)) :
    starTuple (τ :: τs) = StarType.star τ :: starTuple τs := rfl

/-- `starTuple` distributes over append. -/
@[simp]
theorem starTuple_append {W : Type u} (σs τs : List (StarType W)) :
    starTuple (σs ++ τs) = starTuple σs ++ starTuple τs := by
  simp [starTuple]

/-- Right-nested heterogeneous product interpreting a tuple of witnessing star types. -/
def TupleVal {W : Type u} (G : W → Type v) : List (StarType W) → Type v
  | [] => PUnit
  | τ :: τs => τ.eval G × TupleVal G τs

namespace TupleVal

/-- Unfolding lemma for `TupleVal` on the empty list. -/
@[simp]
lemma nil_eq {W : Type u} (G : W → Type v) :
    TupleVal G ([] : List (StarType W)) = PUnit := rfl

/-- Unfolding lemma for `TupleVal` on a cons list. -/
@[simp]
lemma cons_eq {W : Type u} (G : W → Type v) (τ : StarType W) (τs : List (StarType W)) :
    TupleVal G (τ :: τs) = (τ.eval G × TupleVal G τs) := rfl

/-- Concatenation of two witness value tuples. -/
def append {W : Type u} {G : W → Type v} :
    {σs τs : List (StarType W)} → TupleVal G σs → TupleVal G τs → TupleVal G (σs ++ τs)
  | [], _, _, b => b
  | _ :: _, _, (x, a), b => (x, append a b)

/-- Left projection from a concatenated witness value tuple. -/
def splitLeft {W : Type u} {G : W → Type v} :
    {σs τs : List (StarType W)} → TupleVal G (σs ++ τs) → TupleVal G σs
  | [], _, _ => PUnit.unit
  | _ :: _, _, (x, ab) => (x, splitLeft ab)

/-- Right projection from a concatenated witness value tuple. -/
def splitRight {W : Type u} {G : W → Type v} :
    {σs τs : List (StarType W)} → TupleVal G (σs ++ τs) → TupleVal G τs
  | [], _, ab => ab
  | _ :: _, _, (_, ab) => splitRight ab

/-- Unfolding lemma for `splitLeft` on an empty left tuple. -/
lemma splitLeft_nil {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (ab : TupleVal G τs) :
    splitLeft (σs := []) ab = PUnit.unit := rfl

/-- Unfolding lemma for `splitLeft` on a cons left tuple. -/
lemma splitLeft_cons {W : Type u} {G : W → Type v} {σ : StarType W} {σs τs : List (StarType W)}
    (x : σ.eval G) (ab : TupleVal G (σs ++ τs)) :
    splitLeft (σs := σ :: σs) (x, ab) = (x, splitLeft ab) := rfl

/-- Unfolding lemma for `splitRight` on an empty left tuple. -/
lemma splitRight_nil {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (ab : TupleVal G τs) :
    splitRight (σs := []) ab = ab := rfl

/-- Unfolding lemma for `splitRight` on a cons left tuple. -/
lemma splitRight_cons {W : Type u} {G : W → Type v} {σ : StarType W} {σs τs : List (StarType W)}
    (x : σ.eval G) (ab : TupleVal G (σs ++ τs)) :
    splitRight (σs := σ :: σs) (x, ab) = splitRight ab := rfl

/-- Unfolding lemma for `append` on an empty left tuple. -/
@[simp]
lemma append_nil {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (a : TupleVal G []) (b : TupleVal G τs) :
    append a b = b := rfl

/-- Unfolding lemma for `append` on a cons left tuple. -/
@[simp]
lemma append_cons {W : Type u} {G : W → Type v} {σ : StarType W} {σs τs : List (StarType W)}
    (x : σ.eval G) (a : TupleVal G σs) (b : TupleVal G τs) :
    append (σs := σ :: σs) (x, a) b = (x, append a b) := rfl

/-- `splitLeft` recovers the left component of `append`. -/
@[simp]
theorem splitLeft_append {W : Type u} {G : W → Type v} {σs τs : List (StarType W)}
    (a : TupleVal G σs) (b : TupleVal G τs) :
    splitLeft (append a b) = a := by
  induction σs with
  | nil => cases a; rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    simp [splitLeft, ih]

/-- `splitRight` recovers the right component of `append`. -/
@[simp]
theorem splitRight_append {W : Type u} {G : W → Type v} {σs τs : List (StarType W)}
    (a : TupleVal G σs) (b : TupleVal G τs) :
    splitRight (append a b) = b := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    simp [splitRight, ih]

/-- Reconstructing a concatenated tuple from `splitLeft` and `splitRight`. -/
@[simp]
theorem append_splitLeft_splitRight {W : Type u} {G : W → Type v} {σs τs : List (StarType W)}
    (ab : TupleVal G (σs ++ τs)) :
    append (splitLeft ab) (splitRight ab) = ab := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    rcases ab with ⟨x, ab⟩
    simp [splitLeft, splitRight, ih]

/-- Applying a curried function of type `arrowList σs τ` to a tuple of arguments in `σs`. -/
def applyArrowList {W : Type u} {G : W → Type v} :
    {σs : List (StarType W)} → {τ : StarType W} →
    (arrowList σs τ).eval G → TupleVal G σs → τ.eval G
  | [], _, f, _ => f
  | _ :: _, _, f, (x, a) => applyArrowList (f x) a

/-- Currying a tuple-valued function `TupleVal G σs → τ.eval G` into `(arrowList σs τ).eval G`. -/
def curryArrowList {W : Type u} {G : W → Type v} :
    {σs : List (StarType W)} → {τ : StarType W} →
    (TupleVal G σs → τ.eval G) → (arrowList σs τ).eval G
  | [], _, f => f PUnit.unit
  | _ :: _, _, f => fun x ↦ curryArrowList (fun a ↦ f (x, a))

/-- Unfolding lemma for `curryArrowList` on an empty argument tuple. -/
lemma curryArrowList_nil {W : Type u} {G : W → Type v} {τ : StarType W}
    (f : TupleVal G [] → τ.eval G) :
    curryArrowList (σs := []) f = f PUnit.unit := rfl

/-- Unfolding lemma for `curryArrowList` on a cons argument tuple. -/
lemma curryArrowList_cons {W : Type u} {G : W → Type v} {σ : StarType W}
    {σs : List (StarType W)} {τ : StarType W}
    (f : TupleVal G (σ :: σs) → τ.eval G) :
    curryArrowList (σs := σ :: σs) f = fun x ↦ curryArrowList (fun a ↦ f (x, a)) := rfl

/-- Unfolding lemma for `applyArrowList` on an empty argument tuple. -/
@[simp]
lemma applyArrowList_nil {W : Type u} {G : W → Type v} {τ : StarType W}
    (f : τ.eval G) (u : TupleVal G []) :
    applyArrowList (σs := []) f u = f := rfl

/-- Unfolding lemma for `applyArrowList` on a cons argument tuple. -/
@[simp]
lemma applyArrowList_cons {W : Type u} {G : W → Type v} {σ : StarType W}
    {σs : List (StarType W)} {τ : StarType W}
    (f : (arrowList (σ :: σs) τ).eval G) (x : σ.eval G) (a : TupleVal G σs) :
    applyArrowList (σs := σ :: σs) f (x, a) = applyArrowList (f x) a := rfl

/-- `applyArrowList` is left-inverse to `curryArrowList`. -/
@[simp]
theorem applyArrowList_curryArrowList {W : Type u} {G : W → Type v}
    {σs : List (StarType W)} {τ : StarType W}
    (f : TupleVal G σs → τ.eval G) (a : TupleVal G σs) :
    applyArrowList (curryArrowList f) a = f a := by
  induction σs with
  | nil => cases a; rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    exact ih (fun a' ↦ f (x, a')) a

private lemma cast_fun_apply {α β γ : Type v} (h : β = γ) (f : α → β) (x : α) :
    cast (congrArg (fun δ ↦ α → δ) h) f x = cast h (f x) := by
  cases h; rfl

private lemma cast_prod_snd {α β γ : Type v} (h : β = γ) (x : α) (y : β) :
    cast (congrArg (fun δ ↦ α × δ) h) (x, y) = (x, cast h y) := by
  cases h; rfl

/-- `applyArrowList` on concatenated argument tuples corresponds to iterated application. -/
theorem applyArrowList_append {W : Type u} {G : W → Type v}
    {σs τs : List (StarType W)} {ρ : StarType W}
    (f : (arrowList (σs ++ τs) ρ).eval G) (a : TupleVal G σs) (b : TupleVal G τs) :
    applyArrowList f (append a b) =
      applyArrowList (applyArrowList (σs := σs) (τ := arrowList τs ρ)
        (cast (by rw [arrowList_append]) f) a) b := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    have hstep :
        cast (congrArg (StarType.eval G) (arrowList_append (σ :: σs) τs ρ)) f x =
          cast (congrArg (StarType.eval G) (arrowList_append σs τs ρ)) (f x) :=
      cast_fun_apply (congrArg (StarType.eval G) (arrowList_append σs τs ρ)) f x
    simpa only [append_cons, applyArrowList_cons, hstep] using ih (f x) a

/-- Component-wise application of a tuple of curried functions in `funTuple σs τs` to an
argument tuple in `σs`. -/
def applyTuple {W : Type u} {G : W → Type v} {σs : List (StarType W)} :
    {τs : List (StarType W)} → TupleVal G (funTuple σs τs) → TupleVal G σs → TupleVal G τs
  | [], _, _ => PUnit.unit
  | _ :: _, (f, fs), a => (applyArrowList f a, applyTuple fs a)

/-- Unfolding lemma for `applyTuple` on an empty codomain tuple. -/
@[simp]
lemma applyTuple_nil {W : Type u} {G : W → Type v} {σs : List (StarType W)}
    (fs : TupleVal G (funTuple σs [])) (a : TupleVal G σs) :
    applyTuple fs a = PUnit.unit := rfl

/-- Unfolding lemma for `applyTuple` on a cons codomain tuple. -/
@[simp]
lemma applyTuple_cons {W : Type u} {G : W → Type v} {σs : List (StarType W)}
    {τ : StarType W} {τs : List (StarType W)}
    (f : (arrowList σs τ).eval G) (fs : TupleVal G (funTuple σs τs)) (a : TupleVal G σs) :
    applyTuple (τs := τ :: τs) (f, fs) a = (applyArrowList f a, applyTuple fs a) := rfl

/-- `applyTuple` distributes over append in the codomain tuple. -/
theorem applyTuple_append {W : Type u} {G : W → Type v} {σs τs ρs : List (StarType W)}
    (fs : TupleVal G (funTuple σs τs)) (gs : TupleVal G (funTuple σs ρs))
    (a : TupleVal G σs) :
    applyTuple (τs := τs ++ ρs) (cast (by rw [funTuple_append_right]) (append fs gs)) a =
      append (applyTuple fs a) (applyTuple gs a) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    rcases fs with ⟨f, fs⟩
    have hcast :
        cast (congrArg (TupleVal G) (funTuple_append_right σs (τ :: τs) ρs).symm)
          (append (σs := funTuple σs (τ :: τs)) (f, fs) gs) =
          (f, cast (congrArg (TupleVal G) (funTuple_append_right σs τs ρs).symm)
            (append fs gs)) :=
      cast_prod_snd (congrArg (TupleVal G) (funTuple_append_right σs τs ρs).symm) f (append fs gs)
    rw [hcast]
    exact Prod.ext rfl (ih fs)

/-- Component-wise membership $\boldsymbol{b} \in \boldsymbol{B}$ between a witness tuple in
`τs` and a finite-set tuple in `starTuple τs`. -/
def mem {W : Type u} {G : W → Type v} :
    {τs : List (StarType W)} → TupleVal G τs → TupleVal G (starTuple τs) → Prop
  | [], _, _ => True
  | τ :: _, (x, a), (S, Ss) =>
    @Membership.mem (τ.eval G) (NonemptyFinSet (τ.eval G)) NonemptyFinSet.instMembership S x ∧
      mem a Ss

/-- Unfolding lemma for `TupleVal.mem` on empty tuples. -/
@[simp]
lemma mem_nil {W : Type u} {G : W → Type v} (a : TupleVal G [])
    (S : TupleVal G (starTuple [])) :
    mem a S = True := rfl

/-- Unfolding lemma for `TupleVal.mem` on cons tuples. -/
@[simp]
lemma mem_cons {W : Type u} {G : W → Type v} {τ : StarType W} {τs : List (StarType W)}
    (x : τ.eval G) (a : TupleVal G τs)
    (S : NonemptyFinSet (τ.eval G)) (Ss : TupleVal G (starTuple τs)) :
    mem (τs := τ :: τs) (x, a) (S, Ss) = (x ∈ S ∧ mem a Ss) := rfl

/-- Component-wise membership distributes over tuple concatenation. -/
theorem mem_append {W : Type u} {G : W → Type v} {σs τs : List (StarType W)}
    (a : TupleVal G σs) (b : TupleVal G τs)
    (S : TupleVal G (starTuple σs)) (T : TupleVal G (starTuple τs)) :
    mem (τs := σs ++ τs) (append a b) (cast (by rw [starTuple_append]) (append S T)) ↔
      mem a S ∧ mem b T := by
  induction σs with
  | nil =>
    cases a; cases S
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    rcases S with ⟨S₀, Ss⟩
    have hcast :
        cast (congrArg (TupleVal G) (starTuple_append (σ :: σs) τs).symm)
          (append (σs := starTuple (σ :: σs)) (S₀, Ss) T) =
          (S₀, cast (congrArg (TupleVal G) (starTuple_append σs τs).symm)
            (append Ss T)) :=
      cast_prod_snd (congrArg (TupleVal G) (starTuple_append σs τs).symm) S₀ (append Ss T)
    rw [append_cons, hcast]
    exact (and_congr_right fun _ ↦ ih a Ss).trans and_assoc.symm

/-- Every tuple of non-empty finite sets has a member tuple. -/
theorem exists_mem {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (S : TupleVal G (starTuple τs)) :
    ∃ a : TupleVal G τs, mem a S := by
  induction τs with
  | nil => exact ⟨PUnit.unit, trivial⟩
  | cons τ τs ih =>
    rcases S with ⟨S₀, Ss⟩
    obtain ⟨x, hx⟩ := (S₀ : NonemptyFinSet (τ.eval G)).exists_mem
    obtain ⟨a, ha⟩ := ih Ss
    exact ⟨(x, a), hx, ha⟩

/-- Component-wise singleton tuple $\{\boldsymbol{a}\}$. -/
def singletonTuple {W : Type u} {G : W → Type v} :
    {τs : List (StarType W)} → TupleVal G τs → TupleVal G (starTuple τs)
  | [], _ => PUnit.unit
  | _ :: _, (x, a) => (NonemptyFinSet.singleton x, singletonTuple a)

/-- Unfolding lemma for `singletonTuple` on empty tuples. -/
@[simp]
lemma singletonTuple_nil {W : Type u} {G : W → Type v} (a : TupleVal G []) :
    singletonTuple a = PUnit.unit := rfl

/-- Unfolding lemma for `singletonTuple` on cons tuples. -/
@[simp]
lemma singletonTuple_cons {W : Type u} {G : W → Type v} {τ : StarType W}
    {τs : List (StarType W)} (x : τ.eval G) (a : TupleVal G τs) :
    singletonTuple (τs := τ :: τs) (x, a) =
      (NonemptyFinSet.singleton x, singletonTuple a) := rfl

/-- Membership in a singleton tuple is exact equality. -/
@[simp]
theorem mem_singletonTuple {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (a b : TupleVal G τs) :
    mem a (singletonTuple b) ↔ a = b := by
  induction τs with
  | nil =>
    cases a; cases b
    exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  | cons τ τs ih =>
    rcases a with ⟨x, a⟩
    rcases b with ⟨y, b⟩
    exact (and_congr NonemptyFinSet.mem_singleton (ih a b)).trans
      ⟨fun ⟨hx, ha⟩ ↦ Prod.ext hx ha, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Component-wise binary union $\boldsymbol{S} \cup \boldsymbol{T}$ of finite-set tuples. -/
def unionTuple {W : Type u} {G : W → Type v} :
    {τs : List (StarType W)} →
    TupleVal G (starTuple τs) → TupleVal G (starTuple τs) → TupleVal G (starTuple τs)
  | [], _, _ => PUnit.unit
  | _ :: _, (S, Ss), (T, Ts) => (NonemptyFinSet.union S T, unionTuple Ss Ts)

/-- Unfolding lemma for `unionTuple` on empty tuples. -/
@[simp]
lemma unionTuple_nil {W : Type u} {G : W → Type v} (S T : TupleVal G (starTuple [])) :
    unionTuple S T = PUnit.unit := rfl

/-- Unfolding lemma for `unionTuple` on cons tuples. -/
@[simp]
lemma unionTuple_cons {W : Type u} {G : W → Type v} {τ : StarType W}
    {τs : List (StarType W)}
    (S T : NonemptyFinSet (τ.eval G)) (Ss Ts : TupleVal G (starTuple τs)) :
    unionTuple (τs := τ :: τs) (S, Ss) (T, Ts) =
      (NonemptyFinSet.union S T, unionTuple Ss Ts) := rfl

/-- Commutativity of `unionTuple`. -/
theorem unionTuple_comm {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    (S T : TupleVal G (starTuple τs)) :
    unionTuple S T = unionTuple T S := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    rcases S with ⟨S₀, Ss⟩
    rcases T with ⟨T₀, Ts⟩
    exact Prod.ext
      (NonemptyFinSet.union_comm (S₀ : NonemptyFinSet (τ.eval G)) (T₀ : NonemptyFinSet (τ.eval G)))
      (ih Ss Ts)

/-- Left monotonicity of component-wise membership under `unionTuple`. -/
theorem mem_unionTuple_left {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    {a : TupleVal G τs} {S T : TupleVal G (starTuple τs)} (h : mem a S) :
    mem a (unionTuple S T) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
    rcases a with ⟨x, a⟩
    rcases S with ⟨S₀, Ss⟩
    rcases T with ⟨T₀, Ts⟩
    exact ⟨NonemptyFinSet.mem_union_left h.1, ih h.2⟩

/-- Right monotonicity of component-wise membership under `unionTuple`. -/
theorem mem_unionTuple_right {W : Type u} {G : W → Type v} {τs : List (StarType W)}
    {a : TupleVal G τs} {S T : TupleVal G (starTuple τs)} (h : mem a T) :
    mem a (unionTuple S T) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
    rcases a with ⟨x, a⟩
    rcases S with ⟨S₀, Ss⟩
    rcases T with ⟨T₀, Ts⟩
    exact ⟨NonemptyFinSet.mem_union_right h.1, ih h.2⟩

/-- Iterated indexed union $\bigcup_{\boldsymbol{x} \in \boldsymbol{S}} f(\boldsymbol{x})$
producing a single non-empty finite set of type $\tau^*$. -/
def tupleBiUnion {W : Type u} {G : W → Type v} :
    {σs : List (StarType W)} → {τ : StarType W} →
    TupleVal G (starTuple σs) → (arrowList σs (.star τ)).eval G → NonemptyFinSet (τ.eval G)
  | [], _, _, f => f
  | _ :: _, _, (S, Ss), f => NonemptyFinSet.biUnion S (fun x ↦ tupleBiUnion Ss (f x))

/-- Unfolding lemma for `tupleBiUnion` on an empty index tuple. -/
@[simp]
lemma tupleBiUnion_nil {W : Type u} {G : W → Type v} {τ : StarType W}
    (S : TupleVal G (starTuple [])) (f : NonemptyFinSet (τ.eval G)) :
    tupleBiUnion (σs := []) S f = f := rfl

/-- Unfolding lemma for `tupleBiUnion` on a cons index tuple. -/
@[simp]
lemma tupleBiUnion_cons {W : Type u} {G : W → Type v} {σ : StarType W}
    {σs : List (StarType W)} {τ : StarType W}
    (S : NonemptyFinSet (σ.eval G)) (Ss : TupleVal G (starTuple σs))
    (f : (arrowList (σ :: σs) (.star τ)).eval G) :
    tupleBiUnion (σs := σ :: σs) (S, Ss) f =
      NonemptyFinSet.biUnion S (fun x ↦ tupleBiUnion Ss (f x)) := rfl

/-- Exact membership characterization for `tupleBiUnion`. -/
@[simp]
theorem mem_tupleBiUnion {W : Type u} {G : W → Type v}
    {σs : List (StarType W)} {τ : StarType W}
    {S : TupleVal G (starTuple σs)} {f : (arrowList σs (.star τ)).eval G} {y : τ.eval G} :
    y ∈ tupleBiUnion S f ↔
      ∃ a : TupleVal G σs, mem a S ∧
        @Membership.mem (τ.eval G) (NonemptyFinSet (τ.eval G))
          NonemptyFinSet.instMembership (applyArrowList f a) y := by
  induction σs with
  | nil =>
    exact ⟨fun hy ↦ ⟨PUnit.unit, trivial, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  | cons σ σs ih =>
    rcases S with ⟨S₀, Ss⟩
    let S₀' : NonemptyFinSet (σ.eval G) := S₀
    have hmem : y ∈ NonemptyFinSet.biUnion S₀' (fun x ↦ tupleBiUnion Ss (f x)) ↔
        ∃ x, x ∈ S₀' ∧ y ∈ tupleBiUnion Ss (f x) :=
      NonemptyFinSet.mem_biUnion
    constructor
    · intro hy
      obtain ⟨x, hx, hy'⟩ := hmem.mp hy
      obtain ⟨a, ha, hy''⟩ := (ih (S := Ss) (f := f x)).mp hy'
      exact ⟨(x, a), ⟨hx, ha⟩, hy''⟩
    · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, hy''⟩
      exact hmem.mpr ⟨x, hx, (ih (S := Ss) (f := f x)).mpr ⟨a, ha, hy''⟩⟩

/-- Component-wise indexed union $\bigcup_{\boldsymbol{x} \in \boldsymbol{S}}
\boldsymbol{F}(\boldsymbol{x})$ on tuples of non-empty finite sets. -/
def biUnionTuple {W : Type u} {G : W → Type v} {σs : List (StarType W)} :
    {τs : List (StarType W)} →
    TupleVal G (starTuple σs) →
    TupleVal G (funTuple σs (starTuple τs)) →
    TupleVal G (starTuple τs)
  | [], _, _ => PUnit.unit
  | _ :: _, S, (f, fs) => (tupleBiUnion S f, biUnionTuple S fs)

/-- Unfolding lemma for `biUnionTuple` on an empty codomain tuple. -/
@[simp]
lemma biUnionTuple_nil {W : Type u} {G : W → Type v} {σs : List (StarType W)}
    (S : TupleVal G (starTuple σs)) (fs : TupleVal G (funTuple σs (starTuple []))) :
    biUnionTuple S fs = PUnit.unit := rfl

/-- Unfolding lemma for `biUnionTuple` on a cons codomain tuple. -/
@[simp]
lemma biUnionTuple_cons {W : Type u} {G : W → Type v} {σs : List (StarType W)}
    {τ : StarType W} {τs : List (StarType W)}
    (S : TupleVal G (starTuple σs))
    (f : (arrowList σs (.star τ)).eval G)
    (fs : TupleVal G (funTuple σs (starTuple τs))) :
    biUnionTuple (τs := τ :: τs) S (f, fs) = (tupleBiUnion S f, biUnionTuple S fs) := rfl

/-- Soundness of `biUnionTuple`: if $\boldsymbol{a} \in \boldsymbol{S}$ and
$\boldsymbol{b} \in \boldsymbol{F}(\boldsymbol{a})$, then
$\boldsymbol{b} \in \bigcup_{\boldsymbol{x} \in \boldsymbol{S}} \boldsymbol{F}(\boldsymbol{x})$. -/
theorem mem_biUnionTuple_of_mem {W : Type u} {G : W → Type v}
    {σs τs : List (StarType W)}
    {S : TupleVal G (starTuple σs)} {fs : TupleVal G (funTuple σs (starTuple τs))}
    {a : TupleVal G σs} {b : TupleVal G τs}
    (ha : mem a S) (hb : mem b (applyTuple fs a)) :
    mem b (biUnionTuple S fs) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
    rcases fs with ⟨f, fs⟩
    rcases b with ⟨y, b⟩
    exact ⟨mem_tupleBiUnion.mpr ⟨a, ha, hb.1⟩, ih hb.2⟩

/-- Canonical default value tuple induced by ground witnessing inhabitants `e`. -/
def defaultTuple {W : Type u} {G : W → Type v} (e : ∀ w, G w) :
    (τs : List (StarType W)) → TupleVal G τs
  | [] => PUnit.unit
  | τ :: τs => (StarType.defaultVal e τ, defaultTuple e τs)

/-- Unfolding lemma for `defaultTuple` on an empty list. -/
@[simp]
lemma defaultTuple_nil {W : Type u} {G : W → Type v} (e : ∀ w, G w) :
    defaultTuple e ([] : List (StarType W)) = PUnit.unit := rfl

/-- Unfolding lemma for `defaultTuple` on a cons list. -/
@[simp]
lemma defaultTuple_cons {W : Type u} {G : W → Type v} (e : ∀ w, G w)
    (τ : StarType W) (τs : List (StarType W)) :
    defaultTuple e (τ :: τs) = (StarType.defaultVal e τ, defaultTuple e τs) := rfl

/-- Pointwise satisfaction of a family of predicates `P` across all components of a tuple. -/
def allMem {W : Type u} {G : W → Type v} (P : ∀ τ : StarType W, τ.eval G → Prop) :
    {τs : List (StarType W)} → TupleVal G τs → Prop
  | [], _ => True
  | τ :: _, (x, a) => P τ x ∧ allMem P a

/-- Unfolding lemma for `allMem` on an empty tuple. -/
@[simp]
lemma allMem_nil {W : Type u} {G : W → Type v}
    (P : ∀ τ : StarType W, τ.eval G → Prop) (a : TupleVal G []) :
    allMem P a = True := rfl

/-- Unfolding lemma for `allMem` on a cons tuple. -/
@[simp]
lemma allMem_cons {W : Type u} {G : W → Type v}
    (P : ∀ τ : StarType W, τ.eval G → Prop) {τ : StarType W} {τs : List (StarType W)}
    (x : τ.eval G) (a : TupleVal G τs) :
    allMem P (τs := τ :: τs) (x, a) = (P τ x ∧ allMem P a) := rfl

/-- `allMem` distributes over tuple concatenation. -/
@[simp]
theorem allMem_append {W : Type u} {G : W → Type v}
    (P : ∀ τ : StarType W, τ.eval G → Prop) {σs τs : List (StarType W)}
    (a : TupleVal G σs) (b : TupleVal G τs) :
    allMem P (append a b) ↔ allMem P a ∧ allMem P b := by
  induction σs with
  | nil => simp
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    simp [ih, and_assoc]

/-- Left projection preserves `allMem`. -/
theorem allMem_splitLeft {W : Type u} {G : W → Type v}
    {P : ∀ τ : StarType W, τ.eval G → Prop} {σs τs : List (StarType W)}
    {ab : TupleVal G (σs ++ τs)} (h : allMem P ab) :
    allMem P (splitLeft ab) := by
  rw [← append_splitLeft_splitRight ab] at h
  exact (allMem_append P (splitLeft ab) (splitRight ab)).mp h |>.1

/-- Right projection preserves `allMem`. -/
theorem allMem_splitRight {W : Type u} {G : W → Type v}
    {P : ∀ τ : StarType W, τ.eval G → Prop} {σs τs : List (StarType W)}
    {ab : TupleVal G (σs ++ τs)} (h : allMem P ab) :
    allMem P (splitRight ab) := by
  rw [← append_splitLeft_splitRight ab] at h
  exact (allMem_append P (splitLeft ab) (splitRight ab)).mp h |>.2

end TupleVal

end FunctionalInterpretation
