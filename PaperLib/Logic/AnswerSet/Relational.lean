module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.SetNotation

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Insert
import Mathlib.Order.Bounds.Basic

/-!
# Relational Signatures, Terms, Atoms, Instances, Databases, and Homomorphisms

This module provides a unified foundation for relational signatures, first-order relational atoms
and terms, relational instances over constants and labelled nulls, finite ground databases, and
constant-preserving homomorphisms and isomorphisms, serving both relational Answer Set Programming
and finite/countable relational model theory under standard Lean axioms.

## Main definitions

- `PaperLib.RelModelTheory.RelSignature`, `PaperLib.RelModelTheory.RelSignature.sigArity`,
  `PaperLib.RelModelTheory.RelSignature.IsBinary`: relational signatures `(Pred, arity)`, maximum
  signature arity, and binary-signature predicate.
- `PaperLib.RelModelTheory.RelAtom`, `PaperLib.RelModelTheory.RelAtom.map`,
  `PaperLib.RelModelTheory.RelAtom.toSum`, `PaperLib.RelModelTheory.RelAtom.IsGround`,
  `PaperLib.RelModelTheory.ExtAtom`: relational atoms (covering ground Herbrand atoms), functorial
  term mapping, constant lifting into `C ⊕ N`, and extended domain atoms.
- `PaperLib.AnswerSet.Term`, `PaperLib.AnswerSet.Term.equivSum`, `PaperLib.AnswerSet.Term.subst`,
  `PaperLib.AnswerSet.Term.map`, `PaperLib.AnswerSet.Term.consts`, `PaperLib.AnswerSet.Atom`,
  `PaperLib.AnswerSet.Atom.subst`, `PaperLib.AnswerSet.Atom.map`,
  `PaperLib.AnswerSet.Atom.consts`, `PaperLib.AnswerSet.Atom.toGround`,
  `PaperLib.RelModelTheory.RelAtom.toAtom`, `PaperLib.AnswerSet.Atom.emptyEquivRelAtom`:
  variable-or-constant terms, non-ground relational atoms, ground substitution into `RelAtom`,
  and the canonical bijection between closed atoms and ground `RelAtom`s.
- `PaperLib.RelModelTheory.RelInstance`, `PaperLib.RelModelTheory.RelInstance.activeDomainOfFacts`,
  `PaperLib.RelModelTheory.RelInstance.activeDomain`, `PaperLib.RelModelTheory.RelInstance.ofFacts`,
  `PaperLib.RelModelTheory.RelInstance.iUnion`, `PaperLib.RelModelTheory.RelInstance.sUnion`,
  `PaperLib.RelModelTheory.RelInstance.IsCountable`, `PaperLib.RelModelTheory.RelInstance.IsFinite`,
  `PaperLib.RelModelTheory.RelInstance.IsGround`,
  `PaperLib.RelModelTheory.RelInstance.restrictDomain`,
  `PaperLib.RelModelTheory.RelInstance.unaryReplace`: relational instances over `C ⊕ N` with
  tracked active domain, lattice/order API, countability, finiteness, and domain operations.
- `PaperLib.RelModelTheory.Database`, `PaperLib.RelModelTheory.Database.toRelInstance`: finite
  ground databases and their canonical instance embeddings.
- `PaperLib.RelModelTheory.RelInstance.Hom`, `PaperLib.RelModelTheory.RelInstance.Iso`,
  `PaperLib.RelModelTheory.RelInstance.Isomorphic`: constant-preserving homomorphisms and
  isomorphisms across arbitrary null universes.
- Concrete witnesses: `PaperLib.RelModelTheory.chainSig`, `PaperLib.RelModelTheory.chainInstance`,
  `PaperLib.RelModelTheory.singletonDatabase`.

## Main results

- `PaperLib.RelModelTheory.RelSignature.arity_le_sigArity`,
  `PaperLib.RelModelTheory.RelSignature.isBinary_iff_sigArity_le_two`: signature arity bounds.
- `PaperLib.AnswerSet.Term.map_comp`, `PaperLib.AnswerSet.Term.subst_map`,
  `PaperLib.AnswerSet.Atom.mem_consts_iff`, `PaperLib.RelModelTheory.RelAtom.subst_toAtom`,
  `PaperLib.RelModelTheory.RelAtom.toGround_toAtom`, `PaperLib.AnswerSet.Atom.toAtom_toGround`:
  functoriality and grounding round-trips.
- `PaperLib.RelModelTheory.RelInstance.IsCountable.facts_countable`,
  `PaperLib.RelModelTheory.RelInstance.isFinite_ofFacts_iff`,
  `PaperLib.RelModelTheory.Database.toRelInstance_isFinite`,
  `PaperLib.RelModelTheory.Database.toRelInstance_isGround`,
  `PaperLib.RelModelTheory.RelInstance.Isomorphic.refl`,
  `PaperLib.RelModelTheory.RelInstance.Isomorphic.symm`,
  `PaperLib.RelModelTheory.RelInstance.Isomorphic.trans`: instance cardinality, database
  properties, and isomorphism equivalence/preservation laws.
- `PaperLib.RelModelTheory.chainInstance_isCountable`,
  `PaperLib.RelModelTheory.chainInstance_not_isFinite`,
  `PaperLib.RelModelTheory.singletonDatabase_isFinite_and_isGround`: separation witnesses.

## References

- V. W. Marek, A. Nerode, J. B. Remmel, *The Stable Models of a Predicate Logic Program*,
  J. Logic Programming **21** (1994), 129–154, DOI: `10.1016/s0743-1066(14)80008-3`.
- V. W. Marek, M. Truszczyński, *Stable Models and an Alternative Logic Programming Paradigm*,
  in *The Logic Programming Paradigm*, Springer, 1999, 375–398,
  DOI: `10.1007/978-3-642-60085-2_17`.
- S. Abiteboul, R. Hull, V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  ISBN: `0-201-53771-0`.
- R. Fagin, P. G. Kolaitis, R. J. Miller, L. Popa, *Data exchange: semantics and query answering*,
  Theoret. Comput. Sci. **336** (2005), 89–124, DOI: `10.1016/j.tcs.2004.10.033`.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004,
  DOI: `10.1007/978-3-662-07003-1`.
- H.-D. Ebbinghaus, J. Flum, *Finite Model Theory*, Springer, 1995,
  DOI: `10.1007/3-540-28788-4`.
-/

public section

namespace PaperLib

universe u v w w₁ w₂ w₃

namespace RelModelTheory

/-! ### 1. Relational Signatures and Relational Atoms -/

section SignaturesAndAtoms

/-- A first-order relational signature `(Pred, arity)` specifying a type of predicate symbols
`Pred` and an arity assignment `arity : Pred → ℕ`. -/
structure RelSignature : Type (u + 1) where
  /-- The type of predicate symbols of the signature. -/
  Pred : Type u
  /-- The arity of each predicate symbol. -/
  arity : Pred → ℕ

namespace RelSignature

/-- Maximum arity of a relational signature `sig`, defined as `sSup (Set.range sig.arity)`. -/
@[expose]
noncomputable def sigArity (sig : RelSignature.{u}) : ℕ :=
  sSup (Set.range sig.arity)

/-- Definitional unfolding of `RelSignature.sigArity`. -/
theorem sigArity_def (sig : RelSignature.{u}) :
    sig.sigArity = sSup (Set.range sig.arity) := rfl

/-- Over a finite predicate set, every predicate's arity is bounded above by `sigArity`. -/
theorem arity_le_sigArity (sig : RelSignature.{u}) [Finite sig.Pred] (P : sig.Pred) :
    sig.arity P ≤ sig.sigArity :=
  le_csSup (Set.finite_range sig.arity).bddAbove ⟨P, rfl⟩

/-- `sigArity` is bounded by `k` when every predicate has arity at most `k`. -/
theorem sigArity_le {sig : RelSignature.{u}} {k : ℕ} (h : ∀ P : sig.Pred, sig.arity P ≤ k) :
    sig.sigArity ≤ k := by
  by_cases hne : (Set.range sig.arity).Nonempty
  · exact csSup_le hne fun _ ⟨P, hP⟩ ↦ hP ▸ h P
  · classical
    rw [sigArity, Nat.sSup_def ⟨0, fun _ hx ↦ False.elim (hne ⟨_, hx⟩)⟩]
    exact (Nat.find_min' _ (fun _ hx ↦ False.elim (hne ⟨_, hx⟩))).trans (Nat.zero_le k)

/-- Characterization of `sig.sigArity ≤ k` when `sig.Pred` is finite. -/
theorem sigArity_le_iff (sig : RelSignature.{u}) [Finite sig.Pred] {k : ℕ} :
    sig.sigArity ≤ k ↔ ∀ P : sig.Pred, sig.arity P ≤ k :=
  ⟨fun h P ↦ (sig.arity_le_sigArity P).trans h, sigArity_le⟩

/-- A relational signature `sig` is *binary* if every predicate symbol has arity at most `2`. -/
@[expose]
def IsBinary (sig : RelSignature.{u}) : Prop :=
  ∀ P : sig.Pred, sig.arity P ≤ 2

/-- Characterization of `RelSignature.IsBinary`. -/
@[grind =]
theorem isBinary_iff {sig : RelSignature.{u}} :
    sig.IsBinary ↔ ∀ P : sig.Pred, sig.arity P ≤ 2 := Iff.rfl

/-- Every binary signature satisfies `sig.sigArity ≤ 2`. -/
theorem IsBinary.sigArity_le_two {sig : RelSignature.{u}} (h : sig.IsBinary) :
    sig.sigArity ≤ 2 :=
  sigArity_le h

/-- Over a finite signature, `sig.IsBinary` is equivalent to `sig.sigArity ≤ 2`. -/
theorem isBinary_iff_sigArity_le_two (sig : RelSignature.{u}) [Finite sig.Pred] :
    sig.IsBinary ↔ sig.sigArity ≤ 2 :=
  (sig.sigArity_le_iff).symm

end RelSignature

/-- A relational atom `P(t₁, ..., tₙ)` over signature `sig` and term type `T` (in particular,
ground relational atoms over `Const`, forming the Herbrand base `B_{Σ, C}`). -/
@[ext]
structure RelAtom (sig : RelSignature.{u}) (T : Type w) : Type (max u w) where
  /-- Predicate symbol of the atom. -/
  pred : sig.Pred
  /-- Tuple of argument terms indexed by `Fin (sig.arity pred)`. -/
  args : Fin (sig.arity pred) → T

/-- Decidable equality on `RelAtom sig T` whenever predicates and terms have decidable
equality. -/
instance instDecidableEqRelAtom {sig : RelSignature.{u}} {T : Type w}
    [DecidableEq sig.Pred] [DecidableEq T] :
    DecidableEq (RelAtom sig T) := by
  rintro ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases ha : ∀ i : Fin (sig.arity p₁), a₁ i = a₂ i
    · exact isTrue (congrArg (RelAtom.mk p₁) (funext ha))
    · exact isFalse (fun h ↦ ha (fun i ↦ by cases h; rfl))
  · exact isFalse (fun h ↦ hp (by cases h; rfl))

namespace RelAtom

variable {sig : RelSignature.{u}} {T₁ T₂ T₃ : Type*}

/-- Functorial action mapping terms in a relational atom along `f : T₁ → T₂`. -/
@[expose]
def map (f : T₁ → T₂) (a : RelAtom sig T₁) : RelAtom sig T₂ where
  pred := a.pred
  args := f ∘ a.args

/-- Definitional unfolding of `RelAtom.map`. -/
theorem map_def (f : T₁ → T₂) (a : RelAtom sig T₁) :
    a.map f = ⟨a.pred, f ∘ a.args⟩ := rfl

/-- The predicate symbol of `a.map f` equals `a.pred`. -/
@[simp, grind =]
theorem map_pred (f : T₁ → T₂) (a : RelAtom sig T₁) : (a.map f).pred = a.pred := rfl

/-- The arguments of `a.map f` equal `f ∘ a.args`. -/
@[simp, grind =]
theorem map_args (f : T₁ → T₂) (a : RelAtom sig T₁) : (a.map f).args = f ∘ a.args := rfl

/-- Mapping along `id` fixes every relational atom. -/
@[simp]
theorem map_id (a : RelAtom sig T₁) : a.map id = a := rfl

/-- Mapping along a composition factors as successive `RelAtom.map` applications. -/
theorem map_comp (g : T₂ → T₃) (f : T₁ → T₂) (a : RelAtom sig T₁) :
    a.map (g ∘ f) = (a.map f).map g := rfl

/-- Lift a constant-only atom to a term atom over `C ⊕ N`. -/
@[expose]
def toSum {C : Type v} (N : Type w) (a : RelAtom sig C) : RelAtom sig (C ⊕ N) :=
  a.map Sum.inl

/-- Definitional unfolding of `RelAtom.toSum`. -/
theorem toSum_def {C : Type v} (N : Type w) (a : RelAtom sig C) :
    a.toSum N = a.map Sum.inl := rfl

/-- Predicate of `a.toSum N` agrees with `a.pred`. -/
@[simp]
theorem toSum_pred {C : Type v} (N : Type w) (a : RelAtom sig C) :
    (a.toSum N).pred = a.pred := rfl

/-- Arguments of `a.toSum N` are `Sum.inl ∘ a.args`. -/
@[simp]
theorem toSum_args {C : Type v} (N : Type w) (a : RelAtom sig C) :
    (a.toSum N).args = Sum.inl ∘ a.args := rfl

/-- Lifting constant atoms into `C ⊕ N` is injective. -/
theorem toSum_injective {C : Type v} (N : Type w) :
    Function.Injective (toSum (sig := sig) (C := C) N) := by
  intro a b hab
  rcases a with ⟨pa, ha⟩
  rcases b with ⟨pb, hb⟩
  have hp : pa = pb := congrArg (fun x : RelAtom sig (C ⊕ N) ↦ x.pred) hab
  subst hp
  congr 1
  funext i
  have h1 := (RelAtom.ext_iff.mp hab).2
  have h2 : (fun j ↦ Sum.inl (ha j)) = fun j ↦ Sum.inl (hb j) := eq_of_heq h1
  exact Sum.inl.inj (congrFun h2 i)

/-- An atom over `C ⊕ N` is *ground* if every argument is a constant in `C`. -/
@[expose]
def IsGround {C : Type v} {N : Type w} (a : RelAtom sig (C ⊕ N)) : Prop :=
  ∀ i : Fin (sig.arity a.pred), ∃ c : C, a.args i = Sum.inl c

/-- Characterization of `RelAtom.IsGround`. -/
@[grind =]
theorem isGround_iff {C : Type v} {N : Type w} (a : RelAtom sig (C ⊕ N)) :
    a.IsGround ↔ ∀ i : Fin (sig.arity a.pred), ∃ c : C, a.args i = Sum.inl c := Iff.rfl

/-- Every constant-lifted atom `a.toSum N` is ground. -/
theorem toSum_isGround {C : Type v} (N : Type w) (a : RelAtom sig C) :
    (a.toSum N).IsGround :=
  fun i ↦ ⟨a.args i, rfl⟩

end RelAtom

/-- An extended atom over signature `sig` and terms `T`: either a `sig`-atom or a unary
domain-top assertion `⊤(t)`. -/
inductive ExtAtom (sig : RelSignature.{u}) (T : Type w) : Type (max u w)
  /-- A relational atom over `sig`. -/
  | pred (atom : RelAtom sig T) : ExtAtom sig T
  /-- The universal domain predicate `⊤` applied to term `t`. -/
  | top (elem : T) : ExtAtom sig T

namespace ExtAtom

variable {sig : RelSignature.{u}} {T₁ T₂ T₃ : Type*}

/-- Functorial action mapping terms in an extended atom along `f : T₁ → T₂`. -/
@[expose]
def map (f : T₁ → T₂) : ExtAtom sig T₁ → ExtAtom sig T₂
  | .pred a => .pred (a.map f)
  | .top t => .top (f t)

/-- Mapping `ExtAtom.pred a` along `f`. -/
@[simp]
theorem map_pred (f : T₁ → T₂) (a : RelAtom sig T₁) :
    (ExtAtom.pred a).map f = ExtAtom.pred (a.map f) := rfl

/-- Mapping `ExtAtom.top t` along `f`. -/
@[simp]
theorem map_top (f : T₁ → T₂) (t : T₁) :
    (ExtAtom.top (sig := sig) t).map f = ExtAtom.top (f t) := rfl

/-- Mapping an extended atom along `id` acts as the identity. -/
@[simp]
theorem map_id (x : ExtAtom sig T₁) : x.map id = x := by
  cases x <;> rfl

/-- Composition law for `ExtAtom.map`. -/
theorem map_comp (g : T₂ → T₃) (f : T₁ → T₂) (x : ExtAtom sig T₁) :
    x.map (g ∘ f) = (x.map f).map g := by
  cases x <;> rfl

end ExtAtom

end SignaturesAndAtoms

/-! ### 2. Relational Instances and Databases -/

section InstancesAndDatabases

/-- A relational instance over signature `sig`, constants `C`, and nulls `N`, storing its set of
facts together with its domain of terms containing all arguments occurring in `facts`. Tracking
`domain` explicitly accommodates both pure active-domain instances (`RelInstance.ofFacts`) and
instances carrying isolated `⊤(t)` elements. -/
@[ext]
structure RelInstance (sig : RelSignature.{u}) (C : Type v) (N : Type w) :
    Type (max u v w) where
  /-- The set of relational facts of the instance. -/
  facts : Set (RelAtom sig (C ⊕ N))
  /-- The domain of terms (`C ⊕ N`) of the instance. -/
  domain : Set (C ⊕ N)
  /-- Every term occurring as an argument of a fact in `facts` belongs to `domain`. -/
  mem_domain_of_mem_facts : ∀ {a : RelAtom sig (C ⊕ N)}, a ∈ facts → ∀ i, a.args i ∈ domain

namespace RelInstance

section BasicAPI

variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- Active domain induced solely by a set of facts `F`. -/
@[expose]
def activeDomainOfFacts (F : Set (RelAtom sig (C ⊕ N))) : Set (C ⊕ N) :=
  {t | ∃ a ∈ F, ∃ i, a.args i = t}

/-- Membership characterization for `RelInstance.activeDomainOfFacts`. -/
@[grind =]
theorem mem_activeDomainOfFacts_iff {F : Set (RelAtom sig (C ⊕ N))} {t : C ⊕ N} :
    t ∈ activeDomainOfFacts F ↔ ∃ a ∈ F, ∃ i, a.args i = t := Iff.rfl

/-- Active domain of facts of an instance `I`. -/
@[expose]
def activeDomain (I : RelInstance sig C N) : Set (C ⊕ N) :=
  activeDomainOfFacts I.facts

/-- Membership characterization for `RelInstance.activeDomain`. -/
@[grind =]
theorem mem_activeDomain_iff {I : RelInstance sig C N} {t : C ⊕ N} :
    t ∈ I.activeDomain ↔ ∃ a ∈ I.facts, ∃ i, a.args i = t := Iff.rfl

/-- Every term in the active domain of `I.facts` belongs to `I.domain`. -/
theorem activeDomain_subset_domain (I : RelInstance sig C N) :
    I.activeDomain ⊆ I.domain := by
  rintro t ⟨a, ha, i, rfl⟩
  exact I.mem_domain_of_mem_facts ha i

/-- Construct the instance determined by a set of facts `F`, taking `activeDomainOfFacts F` as
its domain. -/
@[expose]
def ofFacts (F : Set (RelAtom sig (C ⊕ N))) : RelInstance sig C N where
  facts := F
  domain := activeDomainOfFacts F
  mem_domain_of_mem_facts ha i := ⟨_, ha, i, rfl⟩

/-- The facts of `ofFacts F` equal `F`. -/
@[simp, grind =]
theorem ofFacts_facts (F : Set (RelAtom sig (C ⊕ N))) : (ofFacts F).facts = F := rfl

/-- The domain of `ofFacts F` equals `activeDomainOfFacts F`. -/
@[simp, grind =]
theorem ofFacts_domain (F : Set (RelAtom sig (C ⊕ N))) :
    (ofFacts F).domain = activeDomainOfFacts F := rfl

/-- `ofFacts` is injective. -/
theorem ofFacts_injective : Function.Injective (ofFacts (sig := sig) (C := C) (N := N)) := by
  intro F G h
  exact congrArg facts h

/-- Inclusion relation on relational instances: `I ⊆ J` iff both `I.facts ⊆ J.facts` and
`I.domain ⊆ J.domain`. -/
instance instHasSubsetRelInstance : HasSubset (RelInstance sig C N) where
  Subset I J := I.facts ⊆ J.facts ∧ I.domain ⊆ J.domain

/-- Characterization of `I ⊆ J` on relational instances. -/
@[grind =]
theorem subset_iff {I J : RelInstance sig C N} :
    I ⊆ J ↔ I.facts ⊆ J.facts ∧ I.domain ⊆ J.domain := Iff.rfl

/-- Inclusion partial order on relational instances matching `⊆`. -/
instance instPartialOrderRelInstance : PartialOrder (RelInstance sig C N) where
  le I J := I ⊆ J
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 :=
    RelInstance.ext (Set.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h1.2 h2.2)

/-- Characterization of `≤` on relational instances in terms of `⊆`. -/
@[simp, grind =]
theorem le_iff_subset {I J : RelInstance sig C N} : I ≤ J ↔ I ⊆ J := Iff.rfl

/-- Inclusion of `ofFacts F` into `I` reduces to `F ⊆ I.facts`. -/
theorem ofFacts_subset_iff {F : Set (RelAtom sig (C ⊕ N))} {I : RelInstance sig C N} :
    ofFacts F ⊆ I ↔ F ⊆ I.facts := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro t ⟨a, ha, i, rfl⟩
  exact I.mem_domain_of_mem_facts (h ha) i

/-- The empty relational instance. -/
instance instEmptyCollectionRelInstance : EmptyCollection (RelInstance sig C N) where
  emptyCollection := ⟨∅, ∅, fun h ↦ h.elim⟩

/-- Facts of the empty instance. -/
@[simp, grind =]
theorem empty_facts : (∅ : RelInstance sig C N).facts = ∅ := rfl

/-- Domain of the empty instance. -/
@[simp, grind =]
theorem empty_domain : (∅ : RelInstance sig C N).domain = ∅ := rfl

/-- The empty instance is contained in every instance. -/
theorem empty_subset (I : RelInstance sig C N) : ∅ ⊆ I :=
  ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Binary union of relational instances. -/
instance instUnionRelInstance : Union (RelInstance sig C N) where
  union I J :=
    { facts := I.facts ∪ J.facts
      domain := I.domain ∪ J.domain
      mem_domain_of_mem_facts := by
        rintro a (ha | ha) i
        · exact Or.inl (I.mem_domain_of_mem_facts ha i)
        · exact Or.inr (J.mem_domain_of_mem_facts ha i) }

/-- Facts of `I ∪ J`. -/
@[simp, grind =]
theorem union_facts (I J : RelInstance sig C N) : (I ∪ J).facts = I.facts ∪ J.facts := rfl

/-- Domain of `I ∪ J`. -/
@[simp, grind =]
theorem union_domain (I J : RelInstance sig C N) : (I ∪ J).domain = I.domain ∪ J.domain := rfl

/-- Union of an indexed family of relational instances. -/
@[expose]
def iUnion {ι : Type*} (f : ι → RelInstance sig C N) : RelInstance sig C N where
  facts := ⋃ i, (f i).facts
  domain := ⋃ i, (f i).domain
  mem_domain_of_mem_facts ha k := by
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (f i).mem_domain_of_mem_facts hi k⟩

/-- Facts of an indexed union `RelInstance.iUnion f`. -/
@[simp, grind =]
theorem iUnion_facts {ι : Type*} (f : ι → RelInstance sig C N) :
    (iUnion f).facts = ⋃ i, (f i).facts := rfl

/-- Domain of an indexed union `RelInstance.iUnion f`. -/
@[simp, grind =]
theorem iUnion_domain {ι : Type*} (f : ι → RelInstance sig C N) :
    (iUnion f).domain = ⋃ i, (f i).domain := rfl

/-- Union of a set of relational instances. -/
@[expose]
def sUnion (S : Set (RelInstance sig C N)) : RelInstance sig C N where
  facts := ⋃ I ∈ S, I.facts
  domain := ⋃ I ∈ S, I.domain
  mem_domain_of_mem_facts ha i := by
    rcases Set.mem_iUnion₂.mp ha with ⟨I, hI, haI⟩
    exact Set.mem_iUnion₂.mpr ⟨I, hI, I.mem_domain_of_mem_facts haI i⟩

/-- Facts of `RelInstance.sUnion S`. -/
@[simp, grind =]
theorem sUnion_facts (S : Set (RelInstance sig C N)) :
    (sUnion S).facts = ⋃ I ∈ S, I.facts := rfl

/-- Domain of `RelInstance.sUnion S`. -/
@[simp, grind =]
theorem sUnion_domain (S : Set (RelInstance sig C N)) :
    (sUnion S).domain = ⋃ I ∈ S, I.domain := rfl

/-- A relational instance is *countable* if its domain is countable. -/
@[expose]
def IsCountable (I : RelInstance sig C N) : Prop :=
  I.domain.Countable

/-- Characterization of `RelInstance.IsCountable`. -/
@[grind =]
theorem isCountable_iff {I : RelInstance sig C N} :
    I.IsCountable ↔ I.domain.Countable := Iff.rfl

/-- Every instance over countable constants and nulls is countable. -/
theorem isCountable_of_countable [Countable C] [Countable N] (I : RelInstance sig C N) :
    I.IsCountable :=
  Set.to_countable I.domain

/-- Over a countable signature, any countable instance also has a countable set of facts. -/
theorem IsCountable.facts_countable (sig : RelSignature.{u}) {C : Type v} {N : Type w}
    [Countable sig.Pred] {I : RelInstance sig C N} (hI : I.IsCountable) : I.facts.Countable := by
  have : Countable I.domain := hI.to_subtype
  let embed : I.facts → Σ P : sig.Pred, Fin (sig.arity P) → I.domain :=
    fun ⟨a, ha⟩ ↦ ⟨a.pred, fun i ↦ ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩⟩
  have hinj : Function.Injective embed := by
    rintro ⟨⟨pa, fa⟩, ha⟩ ⟨⟨pb, fb⟩, hb⟩ hab
    have hp : pa = pb := congrArg Sigma.fst hab
    subst hp
    refine Subtype.ext (RelAtom.ext rfl (heq_of_eq (funext fun i ↦ ?_)))
    have h2 := (Sigma.ext_iff.mp hab).2
    exact congrArg Subtype.val (congrFun (eq_of_heq h2) i)
  exact hinj.countable.to_set

/-- The empty instance is countable. -/
theorem empty_isCountable : (∅ : RelInstance sig C N).IsCountable :=
  Set.countable_empty

/-- The binary union of countable instances is countable. -/
theorem IsCountable.union {I J : RelInstance sig C N}
    (hI : I.IsCountable) (hJ : J.IsCountable) : (I ∪ J).IsCountable :=
  Set.Countable.union hI hJ

/-- The countable indexed union of countable instances is countable. -/
theorem IsCountable.iUnion {ι : Type*} [Countable ι] {f : ι → RelInstance sig C N}
    (hf : ∀ i, (f i).IsCountable) : (iUnion f).IsCountable :=
  Set.countable_iUnion hf

/-- A relational instance is *finite* if both its set of facts and its domain are finite. -/
@[expose]
def IsFinite (I : RelInstance sig C N) : Prop :=
  I.facts.Finite ∧ I.domain.Finite

/-- Characterization of `RelInstance.IsFinite`. -/
@[grind =]
theorem isFinite_iff {I : RelInstance sig C N} :
    I.IsFinite ↔ I.facts.Finite ∧ I.domain.Finite := Iff.rfl

/-- Every finite instance is countable. -/
theorem IsFinite.isCountable {I : RelInstance sig C N} (hI : I.IsFinite) : I.IsCountable :=
  hI.2.countable

/-- Any instance constructed from a finite set of facts via `ofFacts` is finite. -/
theorem isFinite_ofFacts {F : Set (RelAtom sig (C ⊕ N))} (hF : F.Finite) :
    (ofFacts F).IsFinite := by
  refine ⟨hF, ?_⟩
  have hsub : (ofFacts F).domain = ⋃ a ∈ F, Set.range a.args := by
    ext t
    simp [mem_activeDomainOfFacts_iff]
  rw [hsub]
  exact hF.biUnion fun a _ ↦ Set.finite_range a.args

/-- Characterization of finiteness for `ofFacts F`. -/
theorem isFinite_ofFacts_iff {F : Set (RelAtom sig (C ⊕ N))} :
    (ofFacts F).IsFinite ↔ F.Finite :=
  ⟨fun h ↦ h.1, isFinite_ofFacts⟩

/-- A relational instance is *ground* if every fact is ground and every domain element is a
constant. -/
@[expose]
def IsGround (I : RelInstance sig C N) : Prop :=
  (∀ a ∈ I.facts, a.IsGround) ∧ (∀ t ∈ I.domain, ∃ c : C, t = Sum.inl c)

/-- Characterization of `RelInstance.IsGround`. -/
@[grind =]
theorem isGround_iff {I : RelInstance sig C N} :
    I.IsGround ↔
      (∀ a ∈ I.facts, a.IsGround) ∧ (∀ t ∈ I.domain, ∃ c : C, t = Sum.inl c) := Iff.rfl

/-- Restricting an instance `I` to a subset `S` of its terms preserves domain containment. -/
@[expose]
def restrictDomain (I : RelInstance sig C N) (S : Set (C ⊕ N)) : RelInstance sig C N where
  facts := {a ∈ I.facts | ∀ i, a.args i ∈ S}
  domain := I.domain ∩ S
  mem_domain_of_mem_facts ha i := ⟨I.mem_domain_of_mem_facts ha.1 i, ha.2 i⟩

/-- Facts of `I.restrictDomain S`. -/
@[simp, grind =]
theorem restrictDomain_facts (I : RelInstance sig C N) (S : Set (C ⊕ N)) :
    (I.restrictDomain S).facts = {a ∈ I.facts | ∀ i, a.args i ∈ S} := rfl

/-- Domain of `I.restrictDomain S`. -/
@[simp, grind =]
theorem restrictDomain_domain (I : RelInstance sig C N) (S : Set (C ⊕ N)) :
    (I.restrictDomain S).domain = I.domain ∩ S := rfl

/-- `I.restrictDomain S` is always a subinstance of `I`. -/
theorem restrictDomain_subset (I : RelInstance sig C N) (S : Set (C ⊕ N)) :
    I.restrictDomain S ⊆ I :=
  ⟨fun _ ha ↦ ha.1, Set.inter_subset_left⟩

/-- Unary replacement replacing all `P`-facts (for unary predicate `P`) by `{P(t) | t ∈ T}`,
keeping `domain = I.domain`. -/
@[expose]
def unaryReplace (I : RelInstance sig C N) (P : sig.Pred) (_hP : sig.arity P = 1)
    (T : Set (C ⊕ N)) (hT : T ⊆ I.domain) : RelInstance sig C N where
  facts := {a ∈ I.facts | a.pred ≠ P} ∪ {a | a.pred = P ∧ ∀ i, a.args i ∈ T}
  domain := I.domain
  mem_domain_of_mem_facts := by
    rintro a (ha | ha) i
    · exact I.mem_domain_of_mem_facts ha.1 i
    · exact hT (ha.2 i)

/-- Facts of `I.unaryReplace P hP T hT`. -/
theorem unaryReplace_facts (I : RelInstance sig C N) (P : sig.Pred) (hP : sig.arity P = 1)
    (T : Set (C ⊕ N)) (hT : T ⊆ I.domain) :
    (I.unaryReplace P hP T hT).facts =
      {a ∈ I.facts | a.pred ≠ P} ∪ {a | a.pred = P ∧ ∀ i, a.args i ∈ T} := rfl

/-- Domain of `I.unaryReplace P hP T hT` equals `I.domain`. -/
@[simp, grind =]
theorem unaryReplace_domain (I : RelInstance sig C N) (P : sig.Pred) (hP : sig.arity P = 1)
    (T : Set (C ⊕ N)) (hT : T ⊆ I.domain) :
    (I.unaryReplace P hP T hT).domain = I.domain := rfl

/-- Fact membership in `I.unaryReplace P hP T hT`. -/
theorem mem_unaryReplace_facts_iff (I : RelInstance sig C N) (P : sig.Pred)
    (hP : sig.arity P = 1) (T : Set (C ⊕ N)) (hT : T ⊆ I.domain)
    {a : RelAtom sig (C ⊕ N)} :
    a ∈ (I.unaryReplace P hP T hT).facts ↔
      (a ∈ I.facts ∧ a.pred ≠ P) ∨ (a.pred = P ∧ ∀ i, a.args i ∈ T) := Iff.rfl

end BasicAPI

end RelInstance

/-- A finite ground database over signature `sig` and constants `C`. -/
@[ext]
structure Database (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Finite set of ground atoms in the database. -/
  atoms : Finset (RelAtom sig C)

namespace Database

variable {sig : RelSignature.{u}} {C : Type v}

/-- View a finite ground database `D : Database sig C` as a relational instance with null type
`N` via `RelInstance.ofFacts`. -/
@[expose]
def toRelInstance (D : Database sig C) (N : Type w) : RelInstance sig C N :=
  RelInstance.ofFacts (RelAtom.toSum N '' (D.atoms : Set (RelAtom sig C)))

/-- Definitional unfolding of `Database.toRelInstance`. -/
theorem toRelInstance_def (D : Database sig C) (N : Type w) :
    D.toRelInstance N =
      RelInstance.ofFacts (RelAtom.toSum N '' (D.atoms : Set (RelAtom sig C))) := rfl

/-- Fact membership in `D.toRelInstance N`. -/
theorem mem_toRelInstance_facts_iff (D : Database sig C) (N : Type w)
    {a : RelAtom sig (C ⊕ N)} :
    a ∈ (D.toRelInstance N).facts ↔ ∃ d ∈ D.atoms, d.toSum N = a := by
  simp [toRelInstance]

/-- Every database instance `D.toRelInstance N` is finite. -/
theorem toRelInstance_isFinite (D : Database sig C) (N : Type w) :
    (D.toRelInstance N).IsFinite :=
  RelInstance.isFinite_ofFacts (D.atoms.finite_toSet.image _)

/-- Every database instance `D.toRelInstance N` is countable. -/
theorem toRelInstance_isCountable (D : Database sig C) (N : Type w) :
    (D.toRelInstance N).IsCountable :=
  (D.toRelInstance_isFinite N).isCountable

/-- Every database instance `D.toRelInstance N` is ground. -/
theorem toRelInstance_isGround (D : Database sig C) (N : Type w) :
    (D.toRelInstance N).IsGround := by
  refine ⟨?_, ?_⟩
  · rintro a ⟨d, _, rfl⟩
    exact RelAtom.toSum_isGround N d
  · rintro t ⟨a, ⟨d, _, rfl⟩, i, rfl⟩
    exact ⟨d.args i, rfl⟩

/-- `D.toRelInstance N ⊆ I` holds iff every atom `d ∈ D.atoms` appears in `I.facts`. -/
theorem toRelInstance_subset_iff (D : Database sig C) {N : Type w} {I : RelInstance sig C N} :
    D.toRelInstance N ⊆ I ↔ ∀ d ∈ D.atoms, d.toSum N ∈ I.facts := by
  rw [toRelInstance, RelInstance.ofFacts_subset_iff]
  constructor
  · intro h d hd
    exact h ⟨d, hd, rfl⟩
  · rintro h _ ⟨d, hd, rfl⟩
    exact h d hd

end Database

end InstancesAndDatabases

/-! ### 3. Homomorphisms and Isomorphisms -/

section HomAndIso

namespace RelInstance

variable {sig : RelSignature.{u}} {C : Type v}
  {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}

/-- A homomorphism `h : I → J` between relational instances over `(sig, C)` is a function
`toFun : I.domain → J.domain` fixing all constants in `I.domain` and preserving facts. Using the
subtype domain ensures `Hom.ext` has no junk off `I.domain` and allows maps between distinct
null types `N₁`, `N₂` (including empty instances). -/
@[ext]
structure Hom (I : RelInstance sig C N₁) (J : RelInstance sig C N₂) :
    Type (max u v w₁ w₂) where
  /-- Underlying map between active domains. -/
  toFun : I.domain → J.domain
  /-- Every constant in `I.domain` is mapped to itself. -/
  map_const : ∀ (c : C) (hc : Sum.inl c ∈ I.domain), (toFun ⟨Sum.inl c, hc⟩).1 = Sum.inl c
  /-- Every fact in `I.facts` is mapped to a fact in `J.facts`. -/
  map_fact :
    ∀ {a : RelAtom sig (C ⊕ N₁)} (ha : a ∈ I.facts),
      ⟨a.pred, fun i ↦ (toFun ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩).1⟩ ∈ J.facts

instance instCoeFunHom (I : RelInstance sig C N₁) (J : RelInstance sig C N₂) :
    CoeFun (Hom I J) (fun _ ↦ I.domain → J.domain) :=
  ⟨Hom.toFun⟩

namespace Hom

/-- Image of a fact `a ∈ I.facts` under a homomorphism `h : Hom I J`. -/
@[expose]
def mapAtom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : Hom I J) (a : RelAtom sig (C ⊕ N₁)) (ha : a ∈ I.facts) : RelAtom sig (C ⊕ N₂) :=
  ⟨a.pred, fun i ↦ (h ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩).1⟩

/-- Definitional unfolding of `Hom.mapAtom`. -/
theorem mapAtom_def {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : Hom I J) (a : RelAtom sig (C ⊕ N₁)) (ha : a ∈ I.facts) :
    h.mapAtom a ha = ⟨a.pred, fun i ↦ (h ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩).1⟩ := rfl

/-- Every mapped fact `h.mapAtom a ha` belongs to `J.facts`. -/
theorem mapAtom_mem {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : Hom I J) {a : RelAtom sig (C ⊕ N₁)} (ha : a ∈ I.facts) :
    h.mapAtom a ha ∈ J.facts :=
  h.map_fact ha

/-- Identity homomorphism on a relational instance. -/
@[expose]
def id (I : RelInstance sig C N₁) : Hom I I where
  toFun x := x
  map_const _ _ := rfl
  map_fact {_} ha := ha

/-- Evaluation of `Hom.id` on domain elements. -/
@[simp]
theorem id_apply {I : RelInstance sig C N₁} (x : I.domain) : Hom.id I x = x := rfl

/-- Composition of homomorphisms `g : Hom J K` and `f : Hom I J`. -/
@[expose]
def comp {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} {K : RelInstance sig C N₃}
    (g : Hom J K) (f : Hom I J) : Hom I K where
  toFun x := g (f x)
  map_const c hc := by
    have hfx : (f ⟨Sum.inl c, hc⟩).1 = Sum.inl c := f.map_const c hc
    have hcJ : Sum.inl c ∈ J.domain := hfx ▸ (f ⟨Sum.inl c, hc⟩).2
    have hfeq : f ⟨Sum.inl c, hc⟩ = ⟨Sum.inl c, hcJ⟩ := Subtype.ext hfx
    rw [hfeq, g.map_const c hcJ]
  map_fact {_} ha := g.map_fact (f.map_fact ha)

/-- Evaluation of `g.comp f` on domain elements. -/
@[simp]
theorem comp_apply {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {K : RelInstance sig C N₃} (g : Hom J K) (f : Hom I J) (x : I.domain) :
    (g.comp f) x = g (f x) := rfl

/-- Associativity of homomorphism composition. -/
theorem comp_assoc {N₄ : Type*} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {K : RelInstance sig C N₃} {M : RelInstance sig C N₄}
    (h : Hom K M) (g : Hom J K) (f : Hom I J) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Left identity law for homomorphism composition. -/
@[simp]
theorem id_comp {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (f : Hom I J) :
    (Hom.id J).comp f = f := rfl

/-- Right identity law for homomorphism composition. -/
@[simp]
theorem comp_id {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (f : Hom I J) :
    f.comp (Hom.id I) = f := rfl

/-- Construct a homomorphism from an inclusion `I ⊆ J`. -/
@[expose]
def ofSubset {I J : RelInstance sig C N₁} (hIJ : I ⊆ J) : Hom I J where
  toFun x := ⟨x.1, hIJ.2 x.2⟩
  map_const _ _ := rfl
  map_fact {_} ha := hIJ.1 ha

/-- Evaluation of `Hom.ofSubset`. -/
@[simp]
theorem ofSubset_apply {I J : RelInstance sig C N₁} (hIJ : I ⊆ J) (x : I.domain) :
    (ofSubset hIJ x).1 = x.1 := rfl

/-- Construct a homomorphism from a total term map `f : C ⊕ N₁ → C ⊕ N₂` preserving domain,
constants, and facts. -/
@[expose]
def ofTotal {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (f : C ⊕ N₁ → C ⊕ N₂)
    (hf_dom : ∀ {t : C ⊕ N₁}, t ∈ I.domain → f t ∈ J.domain)
    (hf_const : ∀ c : C, Sum.inl c ∈ I.domain → f (Sum.inl c) = Sum.inl c)
    (hf_fact : ∀ {a : RelAtom sig (C ⊕ N₁)}, a ∈ I.facts → a.map f ∈ J.facts) :
    Hom I J where
  toFun x := ⟨f x.1, hf_dom x.2⟩
  map_const c hc := hf_const c hc
  map_fact {_} ha := hf_fact ha

/-- Evaluation of `Hom.ofTotal`. -/
@[simp]
theorem ofTotal_apply {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (f : C ⊕ N₁ → C ⊕ N₂) (hf_dom : ∀ {t}, t ∈ I.domain → f t ∈ J.domain)
    (hf_const : ∀ c : C, Sum.inl c ∈ I.domain → f (Sum.inl c) = Sum.inl c)
    (hf_fact : ∀ {a : RelAtom sig (C ⊕ N₁)}, a ∈ I.facts → a.map f ∈ J.facts)
    (x : I.domain) :
    (ofTotal f hf_dom hf_const hf_fact x).1 = f x.1 := rfl

end Hom

/-- An isomorphism `e : Iso I J` between relational instances is a bijection
`toEquiv : I.domain ≃ J.domain` such that both `toEquiv` and `toEquiv.symm` fix constants in
their respective domains and facts correspond bijectively under `toEquiv`. -/
@[ext]
structure Iso (I : RelInstance sig C N₁) (J : RelInstance sig C N₂) :
    Type (max u v w₁ w₂) where
  /-- Bijection between active domains. -/
  toEquiv : I.domain ≃ J.domain
  /-- Every constant in `I.domain` is fixed by `toEquiv`. -/
  map_const : ∀ (c : C) (hc : Sum.inl c ∈ I.domain), (toEquiv ⟨Sum.inl c, hc⟩).1 = Sum.inl c
  /-- Every constant in `J.domain` is fixed by `toEquiv.symm`. -/
  inv_const :
    ∀ (c : C) (hc : Sum.inl c ∈ J.domain), (toEquiv.symm ⟨Sum.inl c, hc⟩).1 = Sum.inl c
  /-- Facts in `I.facts` correspond bijectively via `toEquiv` to facts in `J.facts`. -/
  map_fact_iff :
    ∀ {a : RelAtom sig (C ⊕ N₁)} (ha : ∀ i, a.args i ∈ I.domain),
      a ∈ I.facts ↔ ⟨a.pred, fun i ↦ (toEquiv ⟨a.args i, ha i⟩).1⟩ ∈ J.facts

namespace Iso

/-- Underlying forward homomorphism of an isomorphism. -/
@[expose]
def toHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) : Hom I J where
  toFun := e.toEquiv
  map_const := e.map_const
  map_fact {_} ha := (e.map_fact_iff (I.mem_domain_of_mem_facts ha)).mp ha

/-- Evaluation of `Iso.toHom`. -/
@[simp]
theorem toHom_apply {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) (x : I.domain) :
    e.toHom x = e.toEquiv x := rfl

/-- Constant containment is preserved and reflected by an isomorphism. -/
theorem mem_domain_inl_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) (c : C) : Sum.inl c ∈ I.domain ↔ Sum.inl c ∈ J.domain := by
  constructor
  · intro hcI
    have h := e.map_const c hcI
    exact h ▸ (e.toEquiv ⟨Sum.inl c, hcI⟩).2
  · intro hcJ
    have h := e.inv_const c hcJ
    exact h ▸ (e.toEquiv.symm ⟨Sum.inl c, hcJ⟩).2

/-- Reflexivity isomorphism on a relational instance. -/
@[expose]
def refl (I : RelInstance sig C N₁) : Iso I I where
  toEquiv := Equiv.refl I.domain
  map_const _ _ := rfl
  inv_const _ _ := rfl
  map_fact_iff _ := Iff.rfl

/-- Underlying equivalence of `Iso.refl`. -/
@[simp]
theorem toEquiv_refl (I : RelInstance sig C N₁) : (Iso.refl I).toEquiv = Equiv.refl I.domain := rfl

/-- Inverse isomorphism `e.symm : Iso J I`. -/
@[expose]
def symm {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) : Iso J I where
  toEquiv := e.toEquiv.symm
  map_const := e.inv_const
  inv_const := e.map_const
  map_fact_iff {b} hb := by
    let a : RelAtom sig (C ⊕ N₁) :=
      ⟨b.pred, fun i ↦ (e.toEquiv.symm ⟨b.args i, hb i⟩).1⟩
    have ha : ∀ i, a.args i ∈ I.domain := fun i ↦ (e.toEquiv.symm ⟨b.args i, hb i⟩).2
    have hiff := e.map_fact_iff ha
    have heq :
        (⟨a.pred, fun i ↦ (e.toEquiv ⟨a.args i, ha i⟩).1⟩ : RelAtom sig (C ⊕ N₂)) = b := by
      ext1
      · rfl
      · refine heq_of_eq (funext fun i ↦ ?_)
        change (e.toEquiv (e.toEquiv.symm ⟨b.args i, hb i⟩)).1 = b.args i
        simp
    rw [heq] at hiff
    exact hiff.symm

/-- Underlying equivalence of `e.symm`. -/
@[simp]
theorem toEquiv_symm {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) :
    e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Underlying inverse homomorphism of an isomorphism. -/
@[expose]
def invHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) : Hom J I :=
  e.symm.toHom

/-- Evaluation of `Iso.invHom`. -/
@[simp]
theorem invHom_apply {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) (y : J.domain) :
    e.invHom y = e.toEquiv.symm y := rfl

/-- Left inverse identity for `Iso.toHom` and `Iso.invHom`. -/
@[simp]
theorem invHom_comp_toHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) :
    e.invHom.comp e.toHom = Hom.id I := by
  ext x
  simp

/-- Right inverse identity for `Iso.toHom` and `Iso.invHom`. -/
@[simp]
theorem toHom_comp_invHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : Iso I J) :
    e.toHom.comp e.invHom = Hom.id J := by
  ext y
  simp

/-- Composition of isomorphisms. -/
@[expose]
def trans {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} {K : RelInstance sig C N₃}
    (e₁ : Iso I J) (e₂ : Iso J K) : Iso I K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_const c hc := by
    have h1 := e₁.map_const c hc
    have hcJ : Sum.inl c ∈ J.domain := h1 ▸ (e₁.toEquiv ⟨Sum.inl c, hc⟩).2
    have h1eq : e₁.toEquiv ⟨Sum.inl c, hc⟩ = ⟨Sum.inl c, hcJ⟩ := Subtype.ext h1
    change (e₂.toEquiv (e₁.toEquiv ⟨Sum.inl c, hc⟩)).1 = Sum.inl c
    rw [h1eq]
    exact e₂.map_const c hcJ
  inv_const c hc := by
    have h2 := e₂.inv_const c hc
    have hcJ : Sum.inl c ∈ J.domain := h2 ▸ (e₂.toEquiv.symm ⟨Sum.inl c, hc⟩).2
    have h2eq : e₂.toEquiv.symm ⟨Sum.inl c, hc⟩ = ⟨Sum.inl c, hcJ⟩ := Subtype.ext h2
    change (e₁.toEquiv.symm (e₂.toEquiv.symm ⟨Sum.inl c, hc⟩)).1 = Sum.inl c
    rw [h2eq]
    exact e₁.inv_const c hcJ
  map_fact_iff {a} ha := by
    have haJ : ∀ i, (e₁.toEquiv ⟨a.args i, ha i⟩).1 ∈ J.domain :=
      fun i ↦ (e₁.toEquiv ⟨a.args i, ha i⟩).2
    refine (e₁.map_fact_iff ha).trans (e₂.map_fact_iff haJ)

/-- Underlying equivalence of `e₁.trans e₂`. -/
@[simp]
theorem toEquiv_trans {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {K : RelInstance sig C N₃} (e₁ : Iso I J) (e₂ : Iso J K) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

/-- Build an isomorphism from mutually inverse homomorphisms `f : Hom I J` and `g : Hom J I`. -/
@[expose]
def ofHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (f : Hom I J) (g : Hom J I) (hgf : g.comp f = Hom.id I) (hfg : f.comp g = Hom.id J) :
    Iso I J where
  toEquiv :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ congrArg (fun h : Hom I I ↦ h x) hgf
      right_inv := fun y ↦ congrArg (fun h : Hom J J ↦ h y) hfg }
  map_const := f.map_const
  inv_const := g.map_const
  map_fact_iff {a} ha := by
    constructor
    · exact fun hmem ↦ f.map_fact hmem
    · intro hmem
      have hmem' : (⟨a.pred, fun i ↦ (f ⟨a.args i, ha i⟩).1⟩ : RelAtom sig (C ⊕ N₂)) ∈ J.facts :=
        hmem
      have hback := g.map_fact hmem'
      have heq :
          (⟨a.pred, fun i ↦ (g ⟨(f ⟨a.args i, ha i⟩).1, (f ⟨a.args i, ha i⟩).2⟩).1⟩ :
            RelAtom sig (C ⊕ N₁)) = a := by
        ext1
        · rfl
        · refine heq_of_eq (funext fun i ↦ ?_)
          change ((g.comp f) ⟨a.args i, ha i⟩).1 = a.args i
          rw [hgf]
          rfl
      exact heq ▸ hback

/-- Construct an isomorphism from a total bijection `(f : C ⊕ N₁ → C ⊕ N₂)` and `g` preserving
domains, constants, and facts. -/
@[expose]
def ofTotal {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (f : C ⊕ N₁ → C ⊕ N₂) (g : C ⊕ N₂ → C ⊕ N₁)
    (hdom₁ : ∀ {t}, t ∈ I.domain → f t ∈ J.domain)
    (hdom₂ : ∀ {t}, t ∈ J.domain → g t ∈ I.domain)
    (hl : ∀ {t}, t ∈ I.domain → g (f t) = t)
    (hr : ∀ {t}, t ∈ J.domain → f (g t) = t)
    (hc₁ : ∀ c : C, Sum.inl c ∈ I.domain → f (Sum.inl c) = Sum.inl c)
    (hc₂ : ∀ c : C, Sum.inl c ∈ J.domain → g (Sum.inl c) = Sum.inl c)
    (hf₁ : ∀ {a : RelAtom sig (C ⊕ N₁)}, a ∈ I.facts → a.map f ∈ J.facts)
    (hf₂ : ∀ {b : RelAtom sig (C ⊕ N₂)}, b ∈ J.facts → b.map g ∈ I.facts) :
    Iso I J :=
  ofHom
    (Hom.ofTotal f hdom₁ hc₁ hf₁)
    (Hom.ofTotal g hdom₂ hc₂ hf₂)
    (by ext x; exact congrArg Subtype.val (Subtype.ext (hl x.2)))
    (by ext y; exact congrArg Subtype.val (Subtype.ext (hr y.2)))

end Iso

/-- Two relational instances over `(sig, C)` are *isomorphic* (`I.Isomorphic J`) if there exists
an isomorphism `Iso I J`. -/
@[expose]
def Isomorphic (I : RelInstance sig C N₁) (J : RelInstance sig C N₂) : Prop :=
  Nonempty (Iso I J)

/-- Characterization of `RelInstance.Isomorphic`. -/
@[grind =]
theorem isomorphic_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} :
    I.Isomorphic J ↔ Nonempty (Iso I J) := Iff.rfl

/-- Reflexivity of `RelInstance.Isomorphic`. -/
theorem Isomorphic.refl (I : RelInstance sig C N₁) : I.Isomorphic I :=
  ⟨Iso.refl I⟩

/-- Symmetry of `RelInstance.Isomorphic`. -/
theorem Isomorphic.symm {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) : J.Isomorphic I :=
  ⟨h.some.symm⟩

/-- Transitivity of `RelInstance.Isomorphic`. -/
theorem Isomorphic.trans {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {K : RelInstance sig C N₃} (h₁ : I.Isomorphic J) (h₂ : J.Isomorphic K) :
    I.Isomorphic K :=
  ⟨h₁.some.trans h₂.some⟩

/-- Isomorphic instances share countability. -/
theorem Isomorphic.isCountable_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) : I.IsCountable ↔ J.IsCountable := by
  rcases h with ⟨e⟩
  have heq : Countable I.domain ↔ Countable J.domain := Equiv.countable_iff e.toEquiv
  exact ⟨fun hI ↦ (@Set.countable_coe_iff _ J.domain).mp (heq.mp hI.to_subtype),
    fun hJ ↦ (@Set.countable_coe_iff _ I.domain).mp (heq.mpr hJ.to_subtype)⟩

/-- Isomorphic instances share domain finiteness. -/
theorem Isomorphic.domain_finite_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) : I.domain.Finite ↔ J.domain.Finite := by
  rcases h with ⟨e⟩
  exact ⟨fun hI ↦ (@Set.finite_coe_iff _ J.domain).mp
    (@Finite.of_equiv _ _ hI.to_subtype e.toEquiv),
    fun hJ ↦ (@Set.finite_coe_iff _ I.domain).mp
    (@Finite.of_equiv _ _ hJ.to_subtype e.toEquiv.symm)⟩

end RelInstance

end HomAndIso

/-! ### 4. Terms and Non-Ground Relational Atoms (ASP Grounding Bridge) -/

end RelModelTheory

namespace AnswerSet

open RelModelTheory (RelSignature RelAtom)

section TermsAndNonGroundAtoms

/-- A first-order relational term over variable type `Var` and constant type `Const`, forming
the disjoint union `Var ⊔ Const`. -/
inductive Term (Var : Type v) (Const : Type w) : Type (max v w)
  /-- A variable symbol. -/
  | var (v : Var) : Term Var Const
  /-- A constant symbol. -/
  | const (c : Const) : Term Var Const
  deriving DecidableEq

namespace Term

/-- Equivalence between `Term Var Const` and the disjoint sum `Var ⊕ Const`. -/
@[expose]
def equivSum (Var : Type v) (Const : Type w) : Term Var Const ≃ Var ⊕ Const where
  toFun
    | .var v => .inl v
    | .const c => .inr c
  invFun
    | .inl v => .var v
    | .inr c => .const c
  left_inv
    | .var _ => rfl
    | .const _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- Applying `Term.equivSum` to a variable returns `Sum.inl`. -/
@[simp, grind =]
lemma equivSum_var {Var : Type v} {Const : Type w} (v : Var) :
    equivSum Var Const (.var v) = .inl v := rfl

/-- Applying `Term.equivSum` to a constant returns `Sum.inr`. -/
@[simp, grind =]
lemma equivSum_const {Var : Type v} {Const : Type w} (c : Const) :
    equivSum Var Const (.const c) = .inr c := rfl

/-- Applying `(Term.equivSum Var Const).symm` to `Sum.inl v` returns `Term.var v`. -/
@[simp, grind =]
lemma equivSum_symm_inl {Var : Type v} {Const : Type w} (v : Var) :
    (equivSum Var Const).symm (.inl v) = .var v := rfl

/-- Applying `(Term.equivSum Var Const).symm` to `Sum.inr c` returns `Term.const c`. -/
@[simp, grind =]
lemma equivSum_symm_inr {Var : Type v} {Const : Type w} (c : Const) :
    (equivSum Var Const).symm (.inr c) = .const c := rfl

/-- Evaluates a term under a ground variable substitution `θ : Var → Const`. -/
@[expose]
def subst {Var : Type v} {Const : Type w} (θ : Var → Const) : Term Var Const → Const
  | .var v => θ v
  | .const c => c

/-- Definitional unfolding of `Term.subst`. -/
lemma subst_def {Var : Type v} {Const : Type w} (θ : Var → Const) (t : Term Var Const) :
    t.subst θ = match t with | .var v => θ v | .const c => c := rfl

/-- Ground substitution evaluates a variable `v` to `θ v`. -/
@[simp, grind =]
lemma subst_var {Var : Type v} {Const : Type w} (θ : Var → Const) (v : Var) :
    subst θ (.var v) = θ v := rfl

/-- Ground substitution leaves a constant `c` unchanged. -/
@[simp, grind =]
lemma subst_const {Var : Type v} {Const : Type w} (θ : Var → Const) (c : Const) :
    subst θ (.const c) = c := rfl

/-- Maps variable and constant symbols inside a term. -/
@[expose]
def map {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) : Term Var₁ Const₁ → Term Var₂ Const₂
  | .var v => .var (fv v)
  | .const c => .const (fc c)

/-- Mapping over a variable yields a mapped variable. -/
@[simp, grind =]
lemma map_var {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (v : Var₁) :
    map fv fc (.var v) = .var (fv v) := rfl

/-- Mapping over a constant yields a mapped constant. -/
@[simp, grind =]
lemma map_const {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (c : Const₁) :
    map fv fc (.const c) = .const (fc c) := rfl

/-- Mapping with identity functions leaves a term unchanged. -/
@[simp]
lemma map_id {Var : Type v} {Const : Type w} (t : Term Var Const) :
    t.map id id = t := by
  cases t with
  | var _ => rfl
  | const _ => rfl

/-- Composition law for `Term.map`. -/
lemma map_comp {Var₁ Var₂ Var₃ Const₁ Const₂ Const₃ : Type*}
    (gv : Var₂ → Var₃) (gc : Const₂ → Const₃)
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (t : Term Var₁ Const₁) :
    (t.map fv fc).map gv gc = t.map (gv ∘ fv) (gc ∘ fc) := by
  cases t with
  | var _ => rfl
  | const _ => rfl

/-- Ground substitution after `Term.map`. -/
lemma subst_map {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (θ : Var₂ → Const₂) (t : Term Var₁ Const₁) :
    (t.map fv fc).subst θ = match t with | .var v => θ (fv v) | .const c => fc c := by
  cases t with
  | var _ => rfl
  | const _ => rfl

/-- Set of constant symbols occurring in a term. -/
@[expose]
def consts {Var : Type v} {Const : Type w} : Term Var Const → Set Const
  | .var _ => ∅
  | .const c => {c}

/-- A variable term contains no constants. -/
@[simp, grind =]
lemma consts_var {Var : Type v} {Const : Type w} (v : Var) :
    (Term.var v : Term Var Const).consts = ∅ := rfl

/-- A constant term `.const c` contains the singleton `{c}`. -/
@[simp, grind =]
lemma consts_const {Var : Type v} {Const : Type w} (c : Const) :
    (Term.const c : Term Var Const).consts = {c} := rfl

end Term

/-- A non-ground relational atom `p(t₀, …, t_{k-1})` over signature `Sig`, variable type `Var`,
and constant type `Const`. -/
@[ext]
structure Atom (Sig : RelSignature.{u}) (Var : Type v) (Const : Type w) :
    Type (max u v w) where
  /-- Predicate symbol of the atom. -/
  pred : Sig.Pred
  /-- Tuple of argument terms indexed by the arity of `pred`. -/
  args : Fin (Sig.arity pred) → Term Var Const

/-- Decidable equality on `Atom Sig Var Const` whenever predicates, variables, and constants have
decidable equality. -/
instance instDecidableEqAtom {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    [DecidableEq Sig.Pred] [DecidableEq Var] [DecidableEq Const] :
    DecidableEq (Atom Sig Var Const) := by
  rintro ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases ha : ∀ i : Fin (Sig.arity p₁), a₁ i = a₂ i
    · exact isTrue (congrArg (Atom.mk p₁) (funext ha))
    · exact isFalse (fun h ↦ ha (fun i ↦ by cases h; rfl))
  · exact isFalse (fun h ↦ hp (by cases h; rfl))

namespace Atom

/-- Applies a ground substitution `θ : Var → Const` componentwise to a relational atom, yielding a
ground `RelAtom Sig Const`. -/
@[expose]
def subst {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : Atom Sig Var Const) : RelAtom Sig Const where
  pred := a.pred
  args i := (a.args i).subst θ

/-- Definitional unfolding of `Atom.subst`. -/
lemma subst_def {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : Atom Sig Var Const) :
    a.subst θ = ⟨a.pred, fun i ↦ (a.args i).subst θ⟩ := rfl

/-- Ground substitution preserves the predicate symbol of an atom. -/
@[simp, grind =]
lemma subst_pred {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : Atom Sig Var Const) :
    (a.subst θ).pred = a.pred := rfl

/-- Ground substitution acts pointwise on the argument tuple of an atom. -/
@[simp, grind =]
lemma subst_args {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : Atom Sig Var Const) :
    (a.subst θ).args = fun i ↦ (a.args i).subst θ := rfl

/-- Ground substitution on an explicitly constructed atom `⟨p, ts⟩`. -/
@[simp, grind =]
lemma subst_mk {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (p : Sig.Pred) (ts : Fin (Sig.arity p) → Term Var Const) :
    (Atom.mk p ts).subst θ = ⟨p, fun i ↦ (ts i).subst θ⟩ := rfl

/-- Maps variable and constant symbols across an atom. -/
@[expose]
def map {Sig : RelSignature.{u}} {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (a : Atom Sig Var₁ Const₁) :
    Atom Sig Var₂ Const₂ where
  pred := a.pred
  args i := (a.args i).map fv fc

/-- `Atom.map` preserves the predicate symbol. -/
@[simp, grind =]
lemma map_pred {Sig : RelSignature.{u}} {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (a : Atom Sig Var₁ Const₁) :
    (a.map fv fc).pred = a.pred := rfl

/-- `Atom.map` acts pointwise on arguments. -/
@[simp, grind =]
lemma map_args {Sig : RelSignature.{u}} {Var₁ Var₂ Const₁ Const₂ : Type*}
    (fv : Var₁ → Var₂) (fc : Const₁ → Const₂) (a : Atom Sig Var₁ Const₁) :
    (a.map fv fc).args = fun i ↦ (a.args i).map fv fc := rfl

/-- Mapping with identity functions leaves an atom unchanged. -/
@[simp]
lemma map_id {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (a : Atom Sig Var Const) :
    a.map id id = a := by
  ext
  · rfl
  · simp

/-- Set of constant symbols occurring in an atom. -/
@[expose]
def consts {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (a : Atom Sig Var Const) : Set Const :=
  { c | ∃ i, c ∈ (a.args i).consts }

/-- Membership characterization for `Atom.consts`. -/
@[grind =]
lemma mem_consts_iff {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (a : Atom Sig Var Const) (c : Const) :
    c ∈ a.consts ↔ ∃ i, a.args i = .const c := by
  simp only [consts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    cases harg : a.args i with
    | var v => simp [harg] at hi
    | const c' =>
      rw [harg, Term.consts_const, Set.mem_singleton_iff] at hi
      subst hi
      exact ⟨i, harg⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩

/-- Embeds a variable-free atom `Atom Sig Empty Const` into `RelAtom Sig Const`. -/
@[expose]
def toGround {Sig : RelSignature.{u}} {Const : Type w}
    (a : Atom Sig Empty Const) : RelAtom Sig Const :=
  a.subst Empty.elim

/-- Definitional unfolding of `Atom.toGround`. -/
lemma toGround_def {Sig : RelSignature.{u}} {Const : Type w}
    (a : Atom Sig Empty Const) :
    a.toGround = a.subst Empty.elim := rfl

end Atom

end TermsAndNonGroundAtoms

end AnswerSet

namespace RelModelTheory

open AnswerSet (Term Atom)

namespace RelAtom

/-- Lifts a ground atom `RelAtom Sig Const` to a non-ground `Atom Sig Var Const`. -/
@[expose]
def toAtom {Sig : RelSignature.{u}} (Var : Type v) {Const : Type w}
    (a : RelAtom Sig Const) : Atom Sig Var Const where
  pred := a.pred
  args i := .const (a.args i)

/-- Definitional unfolding of `RelAtom.toAtom`. -/
lemma toAtom_def {Sig : RelSignature.{u}} (Var : Type v) {Const : Type w}
    (a : RelAtom Sig Const) :
    a.toAtom Var = ⟨a.pred, fun i ↦ .const (a.args i)⟩ := rfl

/-- `RelAtom.toAtom` preserves the predicate symbol. -/
@[simp, grind =]
lemma toAtom_pred {Sig : RelSignature.{u}} (Var : Type v) {Const : Type w}
    (a : RelAtom Sig Const) :
    (a.toAtom Var).pred = a.pred := rfl

/-- `RelAtom.toAtom` wraps every argument as `Term.const`. -/
@[simp, grind =]
lemma toAtom_args {Sig : RelSignature.{u}} (Var : Type v) {Const : Type w}
    (a : RelAtom Sig Const) :
    (a.toAtom Var).args = fun i ↦ .const (a.args i) := rfl

/-- Ground substitution is a left inverse to `RelAtom.toAtom`. -/
@[simp, grind =]
lemma subst_toAtom {Sig : RelSignature.{u}} {Var : Type v} {Const : Type w}
    (θ : Var → Const) (a : RelAtom Sig Const) :
    (a.toAtom Var).subst θ = a := by
  ext
  · rfl
  · rfl

/-- Converting a lifted ground atom over `Empty` back to `RelAtom` recovers the original. -/
@[simp, grind =]
lemma toGround_toAtom {Sig : RelSignature.{u}} {Const : Type w}
    (a : RelAtom Sig Const) :
    (a.toAtom Empty).toGround = a := by
  rw [Atom.toGround_def, subst_toAtom]

end RelAtom

end RelModelTheory

namespace AnswerSet.Atom

open RelModelTheory (RelSignature RelAtom)

/-- Converting a variable-free atom to a ground `RelAtom` and back yields the original atom. -/
@[simp, grind =]
lemma toAtom_toGround {Sig : RelSignature.{u}} {Const : Type w}
    (a : Atom Sig Empty Const) :
    a.toGround.toAtom Empty = a := by
  ext
  · rfl
  · refine heq_of_eq (funext fun i ↦ ?_)
    cases h : a.args i with
    | var v => exact Empty.elim v
    | const c => simp [toGround_def, h]

/-- Canonical equivalence between variable-free atoms `Atom Sig Empty Const` and ground atoms
`RelAtom Sig Const`. -/
@[expose]
def emptyEquivRelAtom (Sig : RelSignature.{u}) (Const : Type w) :
    Atom Sig Empty Const ≃ RelAtom Sig Const where
  toFun := Atom.toGround
  invFun := RelAtom.toAtom Empty
  left_inv := Atom.toAtom_toGround
  right_inv := RelAtom.toGround_toAtom

/-- Evaluation of `Atom.emptyEquivRelAtom`. -/
@[simp]
lemma emptyEquivRelAtom_apply {Sig : RelSignature.{u}} {Const : Type w}
    (a : Atom Sig Empty Const) :
    emptyEquivRelAtom Sig Const a = a.toGround := rfl

/-- Evaluation of `(Atom.emptyEquivRelAtom Sig Const).symm`. -/
@[simp]
lemma emptyEquivRelAtom_symm_apply {Sig : RelSignature.{u}} {Const : Type w}
    (a : RelAtom Sig Const) :
    (emptyEquivRelAtom Sig Const).symm a = a.toAtom Empty := rfl

end AnswerSet.Atom

/-! ### 5. Concrete Non-Vacuity Witnesses -/

namespace RelModelTheory

section Witnesses

/-- Binary signature `{S}` with `arity () = 2` representing a directed successor relation. -/
@[expose]
def chainSig : RelSignature.{0} where
  Pred := Unit
  arity _ := 2

/-- Decidable equality on predicates of `chainSig`. -/
instance : DecidableEq chainSig.Pred := inferInstanceAs (DecidableEq Unit)

/-- Arity of the unique predicate of `chainSig` is `2`. -/
@[simp]
theorem chainSig_arity (u : Unit) : chainSig.arity u = 2 := rfl

/-- `chainSig` is a binary signature. -/
theorem chainSig_isBinary : chainSig.IsBinary :=
  fun _ ↦ le_rfl

/-- The infinite successor chain instance `{S(n, n + 1) | n ∈ ℕ}` over `Empty` constants and `ℕ`
nulls. -/
@[expose]
def chainInstance : RelInstance chainSig Empty ℕ :=
  RelInstance.ofFacts {a | ∃ n : ℕ, a = ⟨(), ![Sum.inr n, Sum.inr (n + 1)]⟩}

/-- The domain of `chainInstance` contains every natural number null `Sum.inr n`. -/
theorem sum_inr_mem_chainInstance_domain (n : ℕ) : Sum.inr n ∈ chainInstance.domain :=
  ⟨⟨(), ![Sum.inr n, Sum.inr (n + 1)]⟩, ⟨n, rfl⟩, (0 : Fin 2), rfl⟩

/-- `chainInstance` is countable. -/
theorem chainInstance_isCountable : chainInstance.IsCountable :=
  RelInstance.isCountable_of_countable chainInstance

/-- `chainInstance` is infinite (not finite). -/
theorem chainInstance_not_isFinite : ¬ chainInstance.IsFinite := by
  intro hfin
  have hsub : Set.range (Sum.inr : ℕ → Empty ⊕ ℕ) ⊆ chainInstance.domain := by
    rintro _ ⟨n, rfl⟩
    exact sum_inr_mem_chainInstance_domain n
  have hrange : (Set.range (Sum.inr : ℕ → Empty ⊕ ℕ)).Finite := hfin.2.subset hsub
  have hinf : (Set.range (Sum.inr : ℕ → Empty ⊕ ℕ)).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  exact hinf hrange

/-- Concrete singleton ground database over `chainSig` with constant set `Fin 2`, storing
`S(0, 1)`. -/
@[expose]
def singletonDatabase : Database chainSig (Fin 2) where
  atoms := {⟨(), ![0, 1]⟩}

/-- The relational instance of `singletonDatabase` is finite and ground. -/
theorem singletonDatabase_isFinite_and_isGround :
    (singletonDatabase.toRelInstance Empty).IsFinite ∧
      (singletonDatabase.toRelInstance Empty).IsGround :=
  ⟨singletonDatabase.toRelInstance_isFinite Empty, singletonDatabase.toRelInstance_isGround Empty⟩

end Witnesses

end RelModelTheory

end PaperLib
