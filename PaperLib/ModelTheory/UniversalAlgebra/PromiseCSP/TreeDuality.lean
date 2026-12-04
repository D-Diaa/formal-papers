module

public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Basic
public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.StandardMinions
public import Mathlib.ModelTheory.Substructures

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Consistency Structure, Width 1 (Tree Duality), and Homomorphism Compactness

This module formalizes the relational-consistency semantics, width-$1$ (tree-duality) templates,
and compactness properties of promise and classical constraint satisfaction over relational
first-order languages:

1. **Cyclic and totally symmetric polymorphisms**
   (`PaperLib.FirstOrder.Language.IsCyclicPolymorphism`,
   `PaperLib.FirstOrder.Language.HasCyclicPolymorphism`,
   `PaperLib.FirstOrder.Language.IsTotallySymmetricPolymorphism`,
   `PaperLib.FirstOrder.Language.HasAllTotallySymmetricPolymorphisms`): invariant operations under
   cyclic coordinate shifts and under arbitrary coordinate identifications
   (`Set.range a = Set.range b`), with every totally symmetric polymorphism being cyclic.
2. **Consistency-set structure $\mathcal{U}(A)$ and width $1$**
   (`PaperLib.FirstOrder.Language.ConsistencySet`,
   `PaperLib.FirstOrder.Language.consistencyStructure`,
   `PaperLib.FirstOrder.Language.HasWidthOne`): the structure on nonempty subsets of $A$ where an
   $r$-tuple $(S_0, \dots, S_{r-1})$ satisfies a relation $R$ iff $R^A \cap \prod_j S_j$ is
   nonempty and projects surjectively onto each $S_i$; an $L$-structure $A$ has width $1$ when
   $\mathcal{U}(A)$ admits an $L$-homomorphism into $A$.
3. **Dalmau–Pearson polymorphism characterization and arc-consistency equivalence**
   (`PaperLib.FirstOrder.Language.hasWidthOne_iff_hasAllTotallySymmetricPolymorphisms`,
   `PaperLib.FirstOrder.Language.acceptsAC_iff_nonempty_hom_consistencySet`,
   `PaperLib.FirstOrder.Language.hasWidthOne_iff_forall_acceptsAC`): over a finite relational
   signature without $0$-ary relation symbols, a finite structure $A$ has width $1$ iff $A$ admits
   totally symmetric polymorphisms of all positive arities; moreover, arc consistency
   `AcceptsAC L X A` holds iff $X$ maps homomorphically into $\mathcal{U}(A)$, so $A$ has width $1$
   iff arc consistency solves every instance over $A$.
4. **Rossman–Tardif–Wrochna compactness for width-$1$ structures**
   (`PaperLib.FirstOrder.Language.consistencyMap`,
   `PaperLib.FirstOrder.Language.isHomCompact_of_hasWidthOne`): for every finite width-$1$
   relational structure $A$ and every $L$-structure $X$ whose finite substructures map into $A$,
   the finite-substructure consistency sets `consistencyMap L X A x` assemble into a homomorphism
   $X \to[L] \mathcal{U}(A)$, yielding `IsHomCompact L A` under standard Lean axioms.

## Main declarations

- `PaperLib.FirstOrder.Language.IsCyclicPolymorphism`,
  `PaperLib.FirstOrder.Language.isCyclicPolymorphism_def`,
  `PaperLib.FirstOrder.Language.isCyclicPolymorphism_iff`,
  `PaperLib.FirstOrder.Language.HasCyclicPolymorphism`,
  `PaperLib.FirstOrder.Language.hasCyclicPolymorphism_def`,
  `PaperLib.FirstOrder.Language.hasCyclicPolymorphism_iff`,
  `PaperLib.FirstOrder.Language.IsCyclicPolymorphism.hasCyclicPolymorphism`,
  `PaperLib.FirstOrder.Language.IsTotallySymmetricPolymorphism`,
  `PaperLib.FirstOrder.Language.isTotallySymmetricPolymorphism_def`,
  `PaperLib.FirstOrder.Language.isTotallySymmetricPolymorphism_iff`,
  `PaperLib.FirstOrder.Language.IsTotallySymmetricPolymorphism.isCyclicPolymorphism`,
  `PaperLib.FirstOrder.Language.HasAllTotallySymmetricPolymorphisms`,
  `PaperLib.FirstOrder.Language.hasAllTotallySymmetricPolymorphisms_def`,
  `PaperLib.FirstOrder.Language.hasAllTotallySymmetricPolymorphisms_iff`,
  `PaperLib.FirstOrder.Language.HasAllTotallySymmetricPolymorphisms.hasCyclicPolymorphism`.
- `PaperLib.FirstOrder.Language.ConsistencySet`,
  `PaperLib.FirstOrder.Language.ConsistencySet.instSetLike`,
  `PaperLib.FirstOrder.Language.ConsistencySet.mem_carrier`,
  `PaperLib.FirstOrder.Language.ConsistencySet.coe_mk`,
  `PaperLib.FirstOrder.Language.ConsistencySet.mem_mk`,
  `PaperLib.FirstOrder.Language.ConsistencySet.ext_iff_mem`,
  `PaperLib.FirstOrder.Language.ConsistencySet.instFinite`,
  `PaperLib.FirstOrder.Language.ConsistencySet.instNonempty`,
  `PaperLib.FirstOrder.Language.ConsistencySet.singleton`,
  `PaperLib.FirstOrder.Language.ConsistencySet.singleton_def`,
  `PaperLib.FirstOrder.Language.ConsistencySet.coe_singleton`,
  `PaperLib.FirstOrder.Language.ConsistencySet.mem_singleton_iff`,
  `PaperLib.FirstOrder.Language.consistencyStructure`,
  `PaperLib.FirstOrder.Language.consistencySet_relMap`,
  `PaperLib.FirstOrder.Language.consistencySet_relMap_one`,
  `PaperLib.FirstOrder.Language.HasWidthOne`, `PaperLib.FirstOrder.Language.hasWidthOne_def`,
  `PaperLib.FirstOrder.Language.hasWidthOne_iff`.
- `PaperLib.FirstOrder.Language.hasWidthOne_iff_hasAllTotallySymmetricPolymorphisms`,
  `PaperLib.FirstOrder.Language.acceptsAC_iff_nonempty_hom_consistencySet`,
  `PaperLib.FirstOrder.Language.hasWidthOne_iff_forall_acceptsAC`.
- `PaperLib.FirstOrder.Language.consistencyMap`,
  `PaperLib.FirstOrder.Language.consistencyMap_def`,
  `PaperLib.FirstOrder.Language.mem_consistencyMap_iff`,
  `PaperLib.FirstOrder.Language.isHomCompact_of_hasWidthOne`.
-/

public section

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-! ### 1. Cyclic and Totally Symmetric Polymorphisms -/

section SymmetricPolymorphisms
universe u v w

/-- An `n`-ary polymorphism `f : Polymorphism L A A n` is *cyclic* if it is invariant under cyclic
rotation `i ↦ (i + 1) mod n` of coordinates. -/
def IsCyclicPolymorphism {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (f : Polymorphism L A A n) : Prop :=
  ∀ a : Fin n → A, f (fun i ↦ a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = f a

/-- Definitional unfolding of `IsCyclicPolymorphism`. -/
theorem isCyclicPolymorphism_def {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (f : Polymorphism L A A n) :
    IsCyclicPolymorphism f =
      ∀ a : Fin n → A, f (fun i ↦ a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = f a := by rfl

/-- Logical characterization of `IsCyclicPolymorphism`. -/
@[grind =] theorem isCyclicPolymorphism_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {n : ℕ} (f : Polymorphism L A A n) :
    IsCyclicPolymorphism f ↔
      ∀ a : Fin n → A, f (fun i ↦ a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = f a := Iff.rfl

/-- An `L`-structure `A` admits an `n`-ary cyclic polymorphism. -/
def HasCyclicPolymorphism (L : Language.{u, v}) (A : Type w) [L.Structure A] (n : ℕ) : Prop :=
  ∃ f : Polymorphism L A A n, IsCyclicPolymorphism f

/-- Definitional unfolding of `HasCyclicPolymorphism`. -/
theorem hasCyclicPolymorphism_def (L : Language.{u, v}) (A : Type w) [L.Structure A] (n : ℕ) :
    HasCyclicPolymorphism L A n = ∃ f : Polymorphism L A A n, IsCyclicPolymorphism f := by rfl

/-- Logical characterization of `HasCyclicPolymorphism`. -/
@[grind =] theorem hasCyclicPolymorphism_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {n : ℕ} :
    HasCyclicPolymorphism L A n ↔ ∃ f : Polymorphism L A A n, IsCyclicPolymorphism f := Iff.rfl

/-- Witnessing `HasCyclicPolymorphism L A n` from a cyclic `n`-ary polymorphism. -/
theorem IsCyclicPolymorphism.hasCyclicPolymorphism {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {n : ℕ} {f : Polymorphism L A A n} (hf : IsCyclicPolymorphism f) :
    HasCyclicPolymorphism L A n :=
  ⟨f, hf⟩

/-- An `n`-ary polymorphism `f : Polymorphism L A A n` is *totally symmetric* if `f a = f b`
whenever `a` and `b` have the same image set `Set.range a = Set.range b`. -/
def IsTotallySymmetricPolymorphism {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (f : Polymorphism L A A n) : Prop :=
  ∀ a b : Fin n → A, Set.range a = Set.range b → f a = f b

/-- Definitional unfolding of `IsTotallySymmetricPolymorphism`. -/
theorem isTotallySymmetricPolymorphism_def {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} (f : Polymorphism L A A n) :
    IsTotallySymmetricPolymorphism f =
      ∀ a b : Fin n → A, Set.range a = Set.range b → f a = f b := by rfl

/-- Logical characterization of `IsTotallySymmetricPolymorphism`. -/
@[grind =] theorem isTotallySymmetricPolymorphism_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {n : ℕ} (f : Polymorphism L A A n) :
    IsTotallySymmetricPolymorphism f ↔
      ∀ a b : Fin n → A, Set.range a = Set.range b → f a = f b := Iff.rfl

/-- Every totally symmetric polymorphism is invariant under cyclic coordinate rotation. -/
theorem IsTotallySymmetricPolymorphism.isCyclicPolymorphism {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {n : ℕ} {f : Polymorphism L A A n}
    (hf : IsTotallySymmetricPolymorphism f) : IsCyclicPolymorphism f := by
  intro a
  refine hf (fun i ↦ a ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) a (Set.ext fun x ↦ ?_)
  simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · let j : Fin n := ⟨n - 1, Nat.sub_lt i.pos zero_lt_one⟩
    have hstep : (⟨(j.val + 1) % n, Nat.mod_lt _ j.pos⟩ : Fin n) = i := by
      ext
      have hpos := i.pos
      have h1 : j.val + 1 = n := Nat.sub_add_cancel hpos
      simp only [h1, Nat.mod_self, hi0]
    exact ⟨j, by simpa [hstep] using hi⟩
  · let j : Fin n := ⟨i.val - 1, by omega⟩
    have hstep : (⟨(j.val + 1) % n, Nat.mod_lt _ j.pos⟩ : Fin n) = i := by
      ext
      have h1 : j.val + 1 = i.val := by dsimp [j]; omega
      simp only [h1, Nat.mod_eq_of_lt i.isLt]
    exact ⟨j, by simpa [hstep] using hi⟩

/-- An `L`-structure `A` admits totally symmetric polymorphisms of every positive arity `0 < n`. -/
def HasAllTotallySymmetricPolymorphisms (L : Language.{u, v}) (A : Type w)
    [L.Structure A] : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f : Polymorphism L A A n, IsTotallySymmetricPolymorphism f

/-- Definitional unfolding of `HasAllTotallySymmetricPolymorphisms`. -/
theorem hasAllTotallySymmetricPolymorphisms_def (L : Language.{u, v}) (A : Type w)
    [L.Structure A] :
    HasAllTotallySymmetricPolymorphisms L A =
      ∀ n : ℕ, 0 < n → ∃ f : Polymorphism L A A n, IsTotallySymmetricPolymorphism f := by rfl

/-- Logical characterization of `HasAllTotallySymmetricPolymorphisms`. -/
@[grind =] theorem hasAllTotallySymmetricPolymorphisms_iff {L : Language.{u, v}}
    {A : Type w} [L.Structure A] :
    HasAllTotallySymmetricPolymorphisms L A ↔
      ∀ n : ℕ, 0 < n → ∃ f : Polymorphism L A A n, IsTotallySymmetricPolymorphism f := Iff.rfl

/-- Having totally symmetric polymorphisms of all positive arities yields a cyclic polymorphism
at every positive arity `0 < n`. -/
theorem HasAllTotallySymmetricPolymorphisms.hasCyclicPolymorphism {L : Language.{u, v}}
    {A : Type w} [L.Structure A] (h : HasAllTotallySymmetricPolymorphisms L A)
    {n : ℕ} (hn : 0 < n) : HasCyclicPolymorphism L A n := by
  obtain ⟨_, hf⟩ := h n hn
  exact hf.isCyclicPolymorphism.hasCyclicPolymorphism

end SymmetricPolymorphisms

/-! ### 2. Consistency-Set Structure $\mathcal{U}(A)$ and Width 1 -/

section ConsistencySet
universe u v w

/-- A nonempty subset of `A`, forming the carrier element type of the consistency-set structure
$\mathcal{U}(A)$. -/
@[ext]
structure ConsistencySet (A : Type w) where
  /-- The underlying nonempty subset of `A`. -/
  carrier : Set A
  /-- Witness that `carrier` is nonempty. -/
  nonempty : carrier.Nonempty

instance ConsistencySet.instSetLike {A : Type w} : SetLike (ConsistencySet A) A where
  coe := ConsistencySet.carrier
  coe_injective _ _ h := ConsistencySet.ext h

/-- Membership in `S.carrier` coincides with membership in `S`. -/
@[simp] theorem ConsistencySet.mem_carrier {A : Type w} {S : ConsistencySet A} {a : A} :
    a ∈ S.carrier ↔ a ∈ S := Iff.rfl

/-- Coercion of `⟨s, hs⟩ : ConsistencySet A` to `Set A` recovers `s`. -/
@[simp] theorem ConsistencySet.coe_mk {A : Type w} (s : Set A) (hs : s.Nonempty) :
    ((⟨s, hs⟩ : ConsistencySet A) : Set A) = s := rfl

/-- Membership in `⟨s, hs⟩ : ConsistencySet A` coincides with membership in `s`. -/
@[simp] theorem ConsistencySet.mem_mk {A : Type w} {s : Set A} {hs : s.Nonempty} {a : A} :
    a ∈ (⟨s, hs⟩ : ConsistencySet A) ↔ a ∈ s := Iff.rfl

/-- Extensionality of `ConsistencySet A` in terms of element membership. -/
theorem ConsistencySet.ext_iff_mem {A : Type w} {S T : ConsistencySet A} :
    S = T ↔ ∀ a : A, a ∈ S ↔ a ∈ T :=
  SetLike.ext_iff

instance ConsistencySet.instFinite {A : Type w} [Finite A] : Finite (ConsistencySet A) :=
  Finite.of_injective ConsistencySet.carrier fun _ _ h ↦ ConsistencySet.ext h

instance ConsistencySet.instNonempty {A : Type w} [Nonempty A] : Nonempty (ConsistencySet A) :=
  let ⟨a⟩ := ‹Nonempty A›
  ⟨⟨{a}, Set.singleton_nonempty a⟩⟩

/-- The singleton consistency set `{a} : ConsistencySet A` for `a : A`. -/
def ConsistencySet.singleton {A : Type w} (a : A) : ConsistencySet A where
  carrier := {a}
  nonempty := Set.singleton_nonempty a

/-- Definitional unfolding of `ConsistencySet.singleton`. -/
theorem ConsistencySet.singleton_def {A : Type w} (a : A) :
    ConsistencySet.singleton a = ⟨{a}, Set.singleton_nonempty a⟩ := by rfl

/-- The underlying set of `ConsistencySet.singleton a` is `{a}`. -/
@[simp] theorem ConsistencySet.coe_singleton {A : Type w} (a : A) :
    (ConsistencySet.singleton a : Set A) = {a} := by
  rw [ConsistencySet.singleton_def]
  rfl

/-- Membership in `ConsistencySet.singleton a` characterizes equality with `a`. -/
@[simp] theorem ConsistencySet.mem_singleton_iff {A : Type w} {a b : A} :
    b ∈ ConsistencySet.singleton a ↔ b = a := by
  rw [ConsistencySet.singleton_def]
  exact Set.mem_singleton_iff

/-- Canonical relational `L`-structure $\mathcal{U}(A)$ on `ConsistencySet A`: an `n`-tuple of
nonempty subsets `(S_0, ..., S_{n-1})` satisfies `R` iff `R` holds on at least one tuple inside
`∏ j, S j` and every `a ∈ S i` extends to a satisfying tuple inside `∏ j, S j`. -/
@[instance_reducible]
instance consistencyStructure (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsRelational] : L.Structure (ConsistencySet A) where
  funMap {_} := isEmptyElim
  RelMap {n} R S :=
    (∃ t : Fin n → A, Structure.RelMap R t ∧ ∀ j : Fin n, t j ∈ S j) ∧
    ∀ (i : Fin n) (a : A), a ∈ S i →
      ∃ t : Fin n → A, Structure.RelMap R t ∧ t i = a ∧ ∀ j : Fin n, t j ∈ S j

/-- Characterization of relation satisfaction in `ConsistencySet A`. -/
@[simp, grind =] theorem consistencySet_relMap {L : Language.{u, v}} {A : Type w}
    [L.Structure A] [L.IsRelational] {n : ℕ} (R : L.Relations n)
    (S : Fin n → ConsistencySet A) :
    Structure.RelMap R S ↔
      (∃ t : Fin n → A, Structure.RelMap R t ∧ ∀ j : Fin n, t j ∈ S j) ∧
      ∀ (i : Fin n) (a : A), a ∈ S i →
        ∃ t : Fin n → A, Structure.RelMap R t ∧ t i = a ∧ ∀ j : Fin n, t j ∈ S j :=
  Iff.rfl

/-- For a unary relation `R : L.Relations 1`, `Structure.RelMap R S` in `ConsistencySet A` holds iff
every element of `S 0` satisfies `R` in `A`. -/
theorem consistencySet_relMap_one {L : Language.{u, v}} {A : Type w}
    [L.Structure A] [L.IsRelational] (R : L.Relations 1) (S : Fin 1 → ConsistencySet A) :
    Structure.RelMap R S ↔ ∀ a ∈ S 0, Structure.RelMap R (fun _ : Fin 1 ↦ a) := by
  rw [consistencySet_relMap]
  constructor
  · rintro ⟨_, h⟩ a ha
    obtain ⟨t, ht, ht0, _⟩ := h 0 a ha
    have heq : t = fun _ : Fin 1 ↦ a := funext fun j ↦ by rw [Fin.eq_zero j, ht0]
    rwa [← heq]
  · intro h
    obtain ⟨a₀, ha₀⟩ := (S 0).nonempty
    refine ⟨⟨fun _ ↦ a₀, h a₀ ha₀, fun j ↦ by rw [Fin.eq_zero j]; exact ha₀⟩, fun i a ha ↦ ?_⟩
    rw [Fin.eq_zero i] at ha
    exact ⟨fun _ ↦ a, h a ha, rfl, fun j ↦ by rw [Fin.eq_zero j]; exact ha⟩

/-- A relational `L`-structure `A` has *width 1* (tree duality) if the consistency-set structure
$\mathcal{U}(A)$ admits an `L`-homomorphism into `A`. -/
def HasWidthOne (L : Language.{u, v}) (A : Type w) [L.Structure A] [L.IsRelational] : Prop :=
  Nonempty (ConsistencySet A →[L] A)

/-- Definitional unfolding of `HasWidthOne`. -/
theorem hasWidthOne_def (L : Language.{u, v}) (A : Type w) [L.Structure A] [L.IsRelational] :
    HasWidthOne L A = Nonempty (ConsistencySet A →[L] A) := by rfl

/-- Logical characterization of `HasWidthOne`. -/
@[simp, grind =] theorem hasWidthOne_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] [L.IsRelational] :
    HasWidthOne L A ↔ Nonempty (ConsistencySet A →[L] A) := Iff.rfl

end ConsistencySet

/-! ### 3. Dalmau–Pearson Characterization via Totally Symmetric Polymorphisms -/

section DalmauPearson
universe u v w

private noncomputable def rangeTupleOfConsistencySet {A : Type w} [Fintype A]
    (N : ℕ) (S : ConsistencySet A) : Fin N → A := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hpos : 0 < Fintype.card S := @Fintype.card_pos S _ S.nonempty.to_subtype
  exact fun j ↦ (e.symm (if hj : j.val < Fintype.card S then ⟨j.val, hj⟩ else ⟨0, hpos⟩) : A)

private lemma range_rangeTupleOfConsistencySet {A : Type w} [Fintype A]
    (N : ℕ) (hcard : Fintype.card A ≤ N) (S : ConsistencySet A) :
    Set.range (rangeTupleOfConsistencySet N S) = (S : Set A) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hle : Fintype.card S ≤ N := (Fintype.card_subtype_le _).trans hcard
  ext a
  simp only [Set.mem_range, rangeTupleOfConsistencySet, SetLike.mem_coe]
  constructor
  · rintro ⟨j, rfl⟩
    exact (e.symm _).2
  · intro ha
    let k : Fin (Fintype.card S) := e ⟨a, ha⟩
    let j : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hle⟩
    refine ⟨j, ?_⟩
    dsimp only [j]
    split_ifs with h
    · exact congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
    · exact absurd k.isLt h

private lemma hasWidthOne_of_hasAllTotallySymmetricPolymorphisms_nonempty
    (L : Language.{u, v}) (A : Type w) [L.Structure A] [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ n, L.Relations n)] [Finite A] [Nonempty A]
    (h : HasAllTotallySymmetricPolymorphisms L A) : HasWidthOne L A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (Σ n, L.Relations n) := Fintype.ofFinite (Σ n, L.Relations n)
  let Wmax := Σ (p : Σ n, L.Relations n) (_ : Fin p.1), A
  let _ : Fintype Wmax :=
    inferInstanceAs (Fintype (Σ (p : Σ n, L.Relations n) (_ : Fin p.1), A))
  let N : ℕ := Fintype.card A + Fintype.card Wmax
  have hN : 0 < N := Nat.add_pos_left Fintype.card_pos _
  have hcardA : Fintype.card A ≤ N := Nat.le_add_right _ _
  obtain ⟨f, hf⟩ := h N hN
  let u : ConsistencySet A → (Fin N → A) := rangeTupleOfConsistencySet N
  refine ⟨⟨fun S ↦ f (u S), fun {_} ↦ isEmptyElim, fun {r} R S hRel ↦ ?_⟩⟩
  cases r with
  | zero => exact isEmptyElim R
  | succ m =>
    let W := Σ (k : Fin (m + 1)), { a : A // a ∈ S k }
    have hW_ne : Nonempty W :=
      let ⟨a₀, ha₀⟩ := (S 0).nonempty
      ⟨⟨0, ⟨a₀, ha₀⟩⟩⟩
    let _ : Fintype W :=
      inferInstanceAs (Fintype (Σ (k : Fin (m + 1)), { a : A // a ∈ S k }))
    have hW_pos : 0 < Fintype.card W := Fintype.card_pos
    have hW_le : Fintype.card W ≤ N := by
      have hinj : Function.Injective (fun w : W ↦ (⟨⟨m + 1, R⟩, w.1, w.2.1⟩ : Wmax)) := by
        rintro ⟨k₁, ⟨a₁, _⟩⟩ ⟨k₂, ⟨a₂, _⟩⟩ h
        cases h
        rfl
      exact (Fintype.card_le_of_injective _ hinj).trans (Nat.le_add_left _ _)
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let σ : Fin N → W := fun j ↦
      eW.symm (if hj : j.val < Fintype.card W then ⟨j.val, hj⟩ else ⟨0, hW_pos⟩)
    have hσ_surj : Function.Surjective σ := by
      intro w
      let k : Fin (Fintype.card W) := eW w
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hW_le⟩, ?_⟩
      dsimp only [σ]
      split_ifs with h
      · exact eW.symm_apply_apply w
      · exact absurd k.isLt h
    have hw_ex : ∀ w : W, ∃ t : Fin (m + 1) → A,
        Structure.RelMap R t ∧ t w.1 = w.2.1 ∧ ∀ k : Fin (m + 1), t k ∈ S k :=
      fun w ↦ hRel.2 w.1 w.2.1 w.2.2
    let t : Fin N → (Fin (m + 1) → A) := fun j ↦ Classical.choose (hw_ex (σ j))
    have ht_rel : ∀ j : Fin N, Structure.RelMap R (t j) :=
      fun j ↦ (Classical.choose_spec (hw_ex (σ j))).1
    have ht_eq : ∀ j : Fin N, t j (σ j).1 = (σ j).2.1 :=
      fun j ↦ (Classical.choose_spec (hw_ex (σ j))).2.1
    have ht_mem : ∀ (j : Fin N) (k : Fin (m + 1)), t j k ∈ S k :=
      fun j k ↦ (Classical.choose_spec (hw_ex (σ j))).2.2 k
    have hmap : Structure.RelMap R (fun k : Fin (m + 1) ↦ f (fun j : Fin N ↦ t j k)) :=
      f.map_rel R (fun k j ↦ t j k) ((pi_relMap R _).mpr ht_rel)
    have heq_f : (fun k : Fin (m + 1) ↦ f (fun j : Fin N ↦ t j k)) =
        (fun k : Fin (m + 1) ↦ f (u (S k))) := by
      funext k
      refine hf (fun j ↦ t j k) (u (S k)) ?_
      rw [range_rangeTupleOfConsistencySet N hcardA (S k)]
      ext a
      simp only [Set.mem_range, SetLike.mem_coe]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ht_mem j k, fun ha ↦ ?_⟩
      obtain ⟨j, hj⟩ := hσ_surj ⟨k, ⟨a, ha⟩⟩
      refine ⟨j, ?_⟩
      have h1 := ht_eq j
      rw [hj] at h1
      exact h1
    change Structure.RelMap R (fun k : Fin (m + 1) ↦ f (u (S k)))
    rwa [← heq_f]

/-- **Dalmau–Pearson Theorem**: over a finite relational language without $0$-ary relation symbols,
a finite structure `A` has width $1$ if and only if `A` admits totally symmetric polymorphisms of
every positive arity. -/
theorem hasWidthOne_iff_hasAllTotallySymmetricPolymorphisms (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsRelational] [IsEmpty (L.Relations 0)]
    [Finite (Σ n, L.Relations n)] [Finite A] :
    HasWidthOne L A ↔ HasAllTotallySymmetricPolymorphisms L A := by
  constructor
  · rintro ⟨h⟩ n hn
    let mkSet : (Fin n → A) → ConsistencySet A :=
      fun a ↦ ⟨Set.range a, ⟨a ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩⟩
    let f : Polymorphism L A A n :=
      { toFun := fun a ↦ h (mkSet a)
        map_fun' := fun {_} ↦ isEmptyElim
        map_rel' := fun {r} R x hx ↦ by
          have hcol := (pi_relMap R x).mp hx
          refine h.map_rel R (fun i ↦ mkSet (x i)) ⟨?_, ?_⟩
          · refine ⟨fun k ↦ x k ⟨0, hn⟩, hcol ⟨0, hn⟩, fun k ↦ ⟨⟨0, hn⟩, rfl⟩⟩
          · rintro i _ ⟨j, rfl⟩
            exact ⟨fun k ↦ x k j, hcol j, rfl, fun k ↦ ⟨j, rfl⟩⟩ }
    refine ⟨f, fun a b hab ↦ ?_⟩
    have hset : mkSet a = mkSet b := ConsistencySet.ext hab
    exact congrArg h hset
  · intro h
    by_cases hA : Nonempty A
    · exact hasWidthOne_of_hasAllTotallySymmetricPolymorphisms_nonempty L A h
    · have : IsEmpty A := not_nonempty_iff.mp hA
      have : IsEmpty (ConsistencySet A) :=
        ⟨fun S ↦ let ⟨a, _⟩ := S.nonempty; isEmptyElim a⟩
      refine ⟨⟨isEmptyElim, fun {_} ↦ isEmptyElim, fun {r} R x _ ↦ ?_⟩⟩
      cases r with
      | zero => exact isEmptyElim R
      | succ k => exact isEmptyElim (x 0)

end DalmauPearson

/-! ### 4. Equivalence with Arc Consistency (`AcceptsAC`) -/

section ArcConsistency
universe u v w w'

/-- Over any relational language `L` and finite target `A`, the arc-consistency relaxation
`AcceptsAC L X A` accepts `X` if and only if `X` admits an `L`-homomorphism into the
consistency-set structure $\mathcal{U}(A)$. -/
theorem acceptsAC_iff_nonempty_hom_consistencySet (L : Language.{u, v}) (X : Type w') (A : Type w)
    [L.Structure X] [L.Structure A] [L.IsRelational] [Finite A] :
    AcceptsAC L X A ↔ Nonempty (X →[L] ConsistencySet A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [acceptsAC_iff]
  constructor
  · rintro ⟨sol⟩
    refine ⟨⟨fun x ↦ ⟨(sol.varSet x : Set A), sol.varSet_nonempty x⟩,
      fun {_} ↦ isEmptyElim, fun {r} R x hx ↦ ?_⟩⟩
    let tx : RelTuple L X R := ⟨x, hx⟩
    obtain ⟨b₀, hb₀⟩ := sol.relSet_nonempty R tx
    refine ⟨⟨b₀.1, b₀.2, fun j ↦ (sol.mem_varSet_iff R tx j (b₀.1 j)).mpr ⟨b₀, hb₀, rfl⟩⟩,
      fun i a ha ↦ ?_⟩
    obtain ⟨b, hb, hba⟩ := (sol.mem_varSet_iff R tx i a).mp ha
    exact ⟨b.1, b.2, hba, fun j ↦ (sol.mem_varSet_iff R tx j (b.1 j)).mpr ⟨b, hb, rfl⟩⟩
  · rintro ⟨φ⟩
    let relCand : ∀ {r : ℕ} (R : L.Relations r), RelTuple L X R → Finset (RelTuple L A R) :=
      fun {r} R tx ↦ Finset.univ.filter fun b : RelTuple L A R ↦ ∀ j : Fin r, b.1 j ∈ φ (tx.1 j)
    have hrel_ne : ∀ {r : ℕ} (R : L.Relations r) (tx : RelTuple L X R),
        (relCand R tx).Nonempty := by
      intro r R tx
      obtain ⟨⟨t, ht, hmem⟩, _⟩ := φ.map_rel R tx.1 tx.2
      exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
    refine ⟨{
      varSet := fun x ↦ (φ x : Set A).toFinset
      varSet_nonempty := fun x ↦ Set.toFinset_nonempty.mpr (φ x).nonempty
      relSet := relCand
      relSet_nonempty := hrel_ne
      marginal := fun {r} R tx i ↦ Finset.ext fun a ↦ by
        simp only [relCand, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_toFinset, SetLike.mem_coe]
        constructor
        · rintro ⟨b, hmem, rfl⟩
          exact hmem i
        · intro ha
          obtain ⟨_, hmem_ex⟩ := φ.map_rel R tx.1 tx.2
          obtain ⟨t, ht, hti, hmem⟩ := hmem_ex i a ha
          exact ⟨⟨t, ht⟩, hmem, hti⟩ }⟩

/-- A finite relational `L`-structure `A` has width $1$ if and only if arc consistency solves
every instance `X` (in the same universe) over `A`. -/
theorem hasWidthOne_iff_forall_acceptsAC (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsRelational] [Finite A] :
    HasWidthOne L A ↔ ∀ (X : Type w) [L.Structure X], AcceptsAC L X A → Nonempty (X →[L] A) := by
  constructor
  · rintro ⟨h⟩ X _ hac
    obtain ⟨φ⟩ := (acceptsAC_iff_nonempty_hom_consistencySet L X A).mp hac
    exact ⟨h.comp φ⟩
  · intro hall
    have hac : AcceptsAC L (ConsistencySet A) A :=
      (acceptsAC_iff_nonempty_hom_consistencySet L (ConsistencySet A) A).mpr
        ⟨_root_.FirstOrder.Language.Hom.id L (ConsistencySet A)⟩
    exact hall (ConsistencySet A) hac

end ArcConsistency

/-! ### 5. Rossman–Tardif–Wrochna Compactness for Width-1 Structures -/

section WidthOneCompactness
universe u v w w'

/-- The finite-substructure consistency set `consistencyMap L X A x : Set A` consisting of all
target elements `a : A` that can be realized at `x` by an `L`-homomorphism out of every finite
substructure `S : L.Substructure X` containing `x`. -/
def consistencyMap (L : Language.{u, v}) (X : Type w') (A : Type w)
    [L.Structure X] [L.Structure A] (x : X) : Set A :=
  { a : A | ∀ (S : L.Substructure X), Finite S → ∀ hx : x ∈ S, ∃ f : S →[L] A, f ⟨x, hx⟩ = a }

/-- Definitional unfolding of `consistencyMap`. -/
theorem consistencyMap_def (L : Language.{u, v}) (X : Type w') (A : Type w)
    [L.Structure X] [L.Structure A] (x : X) :
    consistencyMap L X A x =
      { a : A | ∀ (S : L.Substructure X), Finite S → ∀ hx : x ∈ S,
        ∃ f : S →[L] A, f ⟨x, hx⟩ = a } := by rfl

/-- Membership characterization for `consistencyMap L X A x`. -/
theorem mem_consistencyMap_iff {L : Language.{u, v}} {X : Type w'} {A : Type w}
    [L.Structure X] [L.Structure A] {x : X} {a : A} :
    a ∈ consistencyMap L X A x ↔
      ∀ (S : L.Substructure X), Finite S → ∀ hx : x ∈ S, ∃ f : S →[L] A, f ⟨x, hx⟩ = a :=
  Iff.rfl

private lemma consistencyMap_nonempty {L : Language.{u, v}} {X : Type w'} {A : Type w}
    [L.Structure X] [L.Structure A] [L.IsRelational] [Finite A]
    (hfin : ∀ (S : L.Substructure X), Finite S → Nonempty (S →[L] A)) (x : X) :
    (consistencyMap L X A x).Nonempty := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let P := { S : L.Substructure X // Finite S ∧ x ∈ S }
  let val : P → Finset A :=
    fun p ↦ Finset.univ.filter fun a : A ↦ ∃ f : p.1 →[L] A, f ⟨x, p.2.2⟩ = a
  let ℱ : Finset (Finset A) := (Set.range val).toFinite.toFinset
  have hpick : ∀ F ∈ ℱ, ∃ p : P, val p = F := by
    intro F hF
    simpa [ℱ] using hF
  let pOf : ∀ F ∈ ℱ, P := fun F hF ↦ Classical.choose (hpick F hF)
  have hpOf : ∀ F (hF : F ∈ ℱ), val (pOf F hF) = F :=
    fun F hF ↦ Classical.choose_spec (hpick F hF)
  let U : Set X := insert x (⋃ F ∈ (ℱ : Set (Finset A)),
    if hF : F ∈ ℱ then ((pOf F hF).1 : Set X) else ∅)
  have hU_fin : U.Finite := by
    refine Set.Finite.insert x (ℱ.finite_toSet.biUnion fun F _ ↦ ?_)
    split_ifs with h
    · have _ : Finite (pOf F h).1 := (pOf F h).2.1
      exact Set.toFinite _
    · exact Set.finite_empty
  let SU : L.Substructure X := Substructure.ofSet L U
  have hSU_fin : Finite SU := Substructure.finite_ofSet hU_fin
  have hxU : x ∈ SU := (Substructure.mem_ofSet).mpr (Set.mem_insert x _)
  obtain ⟨fU⟩ := hfin SU hSU_fin
  refine ⟨fU ⟨x, hxU⟩, fun S hS hx ↦ ?_⟩
  let p : P := ⟨S, hS, hx⟩
  have hmemℱ : val p ∈ ℱ := (Set.Finite.mem_toFinset _).mpr ⟨p, rfl⟩
  let q : P := pOf (val p) hmemℱ
  have hq_le : q.1 ≤ SU := by
    intro y hy
    refine (Substructure.mem_ofSet).mpr (Set.mem_insert_of_mem x ?_)
    refine Set.mem_biUnion hmemℱ ?_
    split_ifs
    exact hy
  let fq : q.1 →[L] A := fU.comp (_root_.FirstOrder.Language.Substructure.inclusion hq_le).toHom
  have ha_mem : fU ⟨x, hxU⟩ ∈ val q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fq, rfl⟩⟩
  rw [hpOf (val p) hmemℱ] at ha_mem
  exact (Finset.mem_filter.mp ha_mem).2

private lemma exists_tuple_in_consistencyMap {L : Language.{u, v}} {X : Type w'} {A : Type w}
    [L.Structure X] [L.Structure A] [L.IsRelational] [Finite A]
    {n : ℕ} (x : Fin n → X) (Ptuple : (Fin n → A) → Prop)
    (hex_sub : ∀ (S : L.Substructure X) (_ : Finite S) (hxS : ∀ j : Fin n, x j ∈ S),
      ∃ f : S →[L] A, Ptuple fun j ↦ f ⟨x j, hxS j⟩) :
    ∃ t : Fin n → A, Ptuple t ∧ ∀ j : Fin n, t j ∈ consistencyMap L X A (x j) := by
  classical
  by_contra hnone
  push Not at hnone
  have hbad : ∀ t : { t : Fin n → A // Ptuple t },
      ∃ (j : Fin n) (S : L.Substructure X) (hxS : x j ∈ S), Finite S ∧
        ∀ f : S →[L] A, f ⟨x j, hxS⟩ ≠ t.1 j := by
    rintro ⟨t, ht⟩
    obtain ⟨j, hj⟩ := hnone t ht
    simp only [mem_consistencyMap_iff, not_forall, not_exists] at hj
    obtain ⟨S, hS, hxS, hno⟩ := hj
    exact ⟨j, S, hxS, hS, hno⟩
  let jOf : { t : Fin n → A // Ptuple t } → Fin n := fun t ↦ Classical.choose (hbad t)
  let SOf : { t : Fin n → A // Ptuple t } → L.Substructure X :=
    fun t ↦ Classical.choose (Classical.choose_spec (hbad t))
  have hSOf_mem : ∀ t, x (jOf t) ∈ SOf t :=
    fun t ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hbad t)))
  have hSOf_fin : ∀ t, Finite (SOf t) :=
    fun t ↦ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbad t)))).1
  have hSOf_no : ∀ t (f : SOf t →[L] A), f ⟨x (jOf t), hSOf_mem t⟩ ≠ t.1 (jOf t) :=
    fun t ↦ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbad t)))).2
  have _ : Finite { t : Fin n → A // Ptuple t } := Subtype.finite
  let U : Set X := Set.range x ∪ ⋃ t : { t : Fin n → A // Ptuple t }, (SOf t : Set X)
  have hU_fin : U.Finite := by
    refine (Set.finite_range x).union (Set.finite_iUnion fun t ↦ ?_)
    have _ : Finite (SOf t) := hSOf_fin t
    exact Set.toFinite _
  let SU : L.Substructure X := Substructure.ofSet L U
  have hSU_fin : Finite SU := Substructure.finite_ofSet hU_fin
  have hxU : ∀ j : Fin n, x j ∈ SU :=
    fun j ↦ (Substructure.mem_ofSet).mpr (Or.inl ⟨j, rfl⟩)
  obtain ⟨fU, hfU⟩ := hex_sub SU hSU_fin hxU
  let t₀ : Fin n → A := fun j ↦ fU ⟨x j, hxU j⟩
  let t₀' : { t : Fin n → A // Ptuple t } := ⟨t₀, hfU⟩
  have hle : SOf t₀' ≤ SU :=
    fun y hy ↦ (Substructure.mem_ofSet).mpr (Or.inr (Set.mem_iUnion.mpr ⟨t₀', hy⟩))
  let fSub : SOf t₀' →[L] A := fU.comp (_root_.FirstOrder.Language.Substructure.inclusion hle).toHom
  exact hSOf_no t₀' fSub rfl

/-- **Rossman–Tardif–Wrochna Compactness Theorem**: every finite width-$1$ relational
$L$-structure `A` is homomorphism-compact (`IsHomCompact L A`). -/
theorem isHomCompact_of_hasWidthOne (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsRelational] [Finite A] (h : HasWidthOne L A) :
    IsHomCompact.{u, v, w, w'} L A := by
  obtain ⟨hWidth⟩ := h
  intro X _ hfin
  let φ : X →[L] ConsistencySet A :=
    { toFun := fun x ↦ ⟨consistencyMap L X A x, consistencyMap_nonempty hfin x⟩
      map_fun' := fun {_} ↦ isEmptyElim
      map_rel' := fun {n} R x hx ↦ by
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht, hmem⟩ := exists_tuple_in_consistencyMap x
            (fun t : Fin n → A ↦ Structure.RelMap R t)
            (fun S hS hxS ↦ let ⟨f⟩ := hfin S hS
              ⟨f, f.map_rel R (fun j ↦ ⟨x j, hxS j⟩) ((Substructure.relMap_ofSet R _).mpr hx)⟩)
          exact ⟨t, ht, hmem⟩
        · intro i a ha
          obtain ⟨t, ⟨ht, hti⟩, hmem⟩ := exists_tuple_in_consistencyMap x
            (fun t : Fin n → A ↦ Structure.RelMap R t ∧ t i = a)
            (fun S hS hxS ↦ let ⟨f, hfa⟩ := ha S hS (hxS i)
              ⟨f, f.map_rel R (fun j ↦ ⟨x j, hxS j⟩) ((Substructure.relMap_ofSet R _).mpr hx), hfa⟩)
          exact ⟨t, ht, hti, hmem⟩ }
  exact ⟨hWidth.comp φ⟩

end WidthOneCompactness

end PaperLib.FirstOrder.Language
