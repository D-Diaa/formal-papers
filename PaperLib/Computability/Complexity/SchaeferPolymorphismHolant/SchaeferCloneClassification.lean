module

public import PaperLib.Algebra.Universal.Clone.FinitelyRelated

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Tactic.FinCases

/-!
# Polymorphism Clones, the `Pol–Inv` Galois Connection, and Post–Schaefer Boolean Clone Reduction

This module develops, under standard Lean axioms, the universal-algebraic and clone-theoretic
foundations for Boolean constraint satisfaction complexity:

1. **Polymorphism clones and the Geiger–Bodnárčuk–Kalužnin–Kotov–Romov `Pol–Inv` Galois
   connection**: `IsPolymorphismOf` (aliasing canonical `OpPreservesRel`), `polymorphismClone`,
   `invariantRelations`, `IsPPDefinable`, closure of primitive-positive definability under minors,
   finite intersections, and existential projection,
   `subset_invariantRelations_iff_le_polymorphismClone`, and
   `mem_invariantRelations_polymorphismClone_iff`.
2. **Schaefer Boolean operations, canonical hardness relations, and Post clone reduction**:
   `constFalseOp`, `constTrueOp`, `notOp`, `andOp`, `orOp`, `majOp`, `affineOp`,
   `IsSchaeferClone`, `IsSchaeferTractable`, `nae3Rel`, `oneInThreeRel`, `threeSATClauseRel`,
   `isPPDefinable_nae3Rel_of_not_isSchaefer`, and gadget reductions to `oneInThreeRel` and
   `threeSATClauseRel`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.IsPolymorphismOf`,
  `PaperLib.Computability.SchaeferHolantKernel.polymorphismClone`,
  `PaperLib.Computability.SchaeferHolantKernel.invariantRelations`,
  `PaperLib.Computability.SchaeferHolantKernel.IsPPDefinable`: polymorphisms, polymorphism clones,
  invariant relations, and primitive-positive definability.
- `PaperLib.Computability.SchaeferHolantKernel.constFalseOp`,
  `PaperLib.Computability.SchaeferHolantKernel.constTrueOp`,
  `PaperLib.Computability.SchaeferHolantKernel.notOp`,
  `PaperLib.Computability.SchaeferHolantKernel.andOp`,
  `PaperLib.Computability.SchaeferHolantKernel.orOp`,
  `PaperLib.Computability.SchaeferHolantKernel.majOp`,
  `PaperLib.Computability.SchaeferHolantKernel.affineOp`,
  `PaperLib.Computability.SchaeferHolantKernel.IsSchaeferClone`,
  `PaperLib.Computability.SchaeferHolantKernel.IsSchaeferTractable`,
  `PaperLib.Computability.SchaeferHolantKernel.nae3Rel`: Boolean clone operations, Schaefer
  tractability predicates, and canonical hardness relations.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel`:
  `galoisConnection_polymorphismClone_invariantRelations`: antitone `Pol–Inv` Galois connection
  on clones and relational signatures.
- `PaperLib.Computability.SchaeferHolantKernel.mem_invariantRelations_polymorphismClone_iff`:
  finite-domain Geiger–Bodnárčuk–Kalužnin–Kotov–Romov `Pol–Inv` theorem.
- `PaperLib.Computability.SchaeferHolantKernel.isPPDefinable_nae3Rel_of_not_isSchaefer`: Post's
  clone reduction producing a PP-definition of `nae3Rel` for non-Schaefer languages.

## References

- D. Geiger, *Closed systems of functions and predicates*, Pacific J. Math. **27** (1968),
  95–100, doi:10.2140/pjm.1968.27.95.
- V. G. Bodnarchuk, L. A. Kaluzhnin, V. N. Kotov, and B. A. Romov, *Galois theory for Post
  algebras. I, II*, Cybernetics **5** (1969), 243–252, 531–539, doi:10.1007/BF01070906.
- E. L. Post, *The Two-Valued Iterative Systems of Mathematical Logic*, Annals of Mathematics
  Studies **5**, Princeton University Press (1941), ISBN 978-0-691-09586-8.
-/

public section

namespace PaperLib.Computability.SchaeferHolantKernel

open PaperLib

universe u

section PolymorphismGalois

variable {D : Type u}

/-- A `k`-ary operation `f : (Fin k → D) → D` is a polymorphism of an `r`-ary relation
`R : Set (Fin r → D)` if applying `f` coordinatewise to any `k` tuples in `R` produces a tuple
in `R`. This aliases the canonical relational preservation predicate `OpPreservesRel`. -/
abbrev IsPolymorphismOf {k r : ℕ} (f : (Fin k → D) → D) (R : Set (Fin r → D)) : Prop :=
  OpPreservesRel f R

/-- Definitional unfolding of `IsPolymorphismOf`. -/
lemma isPolymorphismOf_def {k r : ℕ} (f : (Fin k → D) → D) (R : Set (Fin r → D)) :
    IsPolymorphismOf f R =
      ∀ M : Fin k → Fin r → D, (∀ i, M i ∈ R) → (fun j ↦ f (fun i ↦ M i j)) ∈ R :=
  opPreservesRel_def f R

/-- Characterization of `IsPolymorphismOf f R`. -/
@[grind =]
lemma isPolymorphismOf_iff {k r : ℕ} {f : (Fin k → D) → D} {R : Set (Fin r → D)} :
    IsPolymorphismOf f R ↔
      ∀ M : Fin k → Fin r → D, (∀ i, M i ∈ R) → (fun j ↦ f (fun i ↦ M i j)) ∈ R :=
  opPreservesRel_iff

/-- Every coordinate projection is a polymorphism of every relation `R`. -/
theorem isPolymorphismOf_proj {k r : ℕ} (i : Fin k) (R : Set (Fin r → D)) :
    IsPolymorphismOf (fun x : Fin k → D ↦ x i) R :=
  opPreservesRel_proj i R

/-- Superposition of polymorphisms of `R` is again a polymorphism of `R`. -/
theorem IsPolymorphismOf.comp {n k r : ℕ} {f : (Fin n → D) → D} {g : Fin n → (Fin k → D) → D}
    {R : Set (Fin r → D)} (hf : IsPolymorphismOf f R) (hg : ∀ i, IsPolymorphismOf (g i) R) :
    IsPolymorphismOf (fun x ↦ f (fun i ↦ g i x)) R :=
  OpPreservesRel.comp hf hg

/-- Every operation is a polymorphism of the full relation `Set.univ`. -/
theorem isPolymorphismOf_univ {k r : ℕ} (f : (Fin k → D) → D) :
    IsPolymorphismOf f (Set.univ : Set (Fin r → D)) ↔ True :=
  opPreservesRel_univ f

/-- The polymorphism clone `Pol(Γ)` of a relational constraint language `Γ` on `D`, consisting of
all positive-arity operations preserving every relation in `Γ`. -/
def polymorphismClone (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) : Clone D where
  ops k := {f | 0 < k ∧ ∀ r, ∀ R ∈ Γ r, IsPolymorphismOf f R}
  ops_zero := by ext f; simp
  proj_mem i := ⟨Fin.pos i, fun _ R _ ↦ isPolymorphismOf_proj i R⟩
  comp_mem {_ _ _ _} hf hg :=
    ⟨(hg ⟨0, hf.1⟩).1, fun r R hR ↦ (hf.2 r R hR).comp fun i ↦ (hg i).2 r R hR⟩

/-- Definitional unfolding of `polymorphismClone`. -/
lemma polymorphismClone_def (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) (k : ℕ) :
    (polymorphismClone Γ).ops k = {f | 0 < k ∧ ∀ r, ∀ R ∈ Γ r, IsPolymorphismOf f R} := by
  rfl

/-- Membership characterization for `polymorphismClone Γ` at arity `k`. -/
@[grind =]
lemma mem_polymorphismClone_ops_iff {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {k : ℕ}
    {f : (Fin k → D) → D} :
    f ∈ (polymorphismClone Γ).ops k ↔ 0 < k ∧ ∀ r, ∀ R ∈ Γ r, IsPolymorphismOf f R := by
  rfl

/-- `polymorphismClone` is antitone in the constraint language `Γ`. -/
theorem polymorphismClone_anti {Γ₁ Γ₂ : ∀ r : ℕ, Set (Set (Fin r → D))}
    (h : ∀ r, Γ₁ r ⊆ Γ₂ r) : polymorphismClone Γ₂ ≤ polymorphismClone Γ₁ :=
  fun _ _ hf ↦ ⟨hf.1, fun r R hR ↦ hf.2 r R (h r hR)⟩

/-- The set of `r`-ary relations invariant under every operation of a clone `C`. -/
def invariantRelations (C : Clone D) (r : ℕ) : Set (Set (Fin r → D)) :=
  {R | ∀ k, ∀ f ∈ C.ops k, IsPolymorphismOf f R}

/-- Definitional unfolding of `invariantRelations`. -/
lemma invariantRelations_def (C : Clone D) (r : ℕ) :
    invariantRelations C r = {R | ∀ k, ∀ f ∈ C.ops k, IsPolymorphismOf f R} := by
  rfl

/-- Membership characterization for `invariantRelations C r`. -/
@[grind =]
lemma mem_invariantRelations_iff {C : Clone D} {r : ℕ} {R : Set (Fin r → D)} :
    R ∈ invariantRelations C r ↔ ∀ k, ∀ f ∈ C.ops k, IsPolymorphismOf f R := by
  rfl

/-- `invariantRelations` is antitone in the clone `C`. -/
theorem invariantRelations_anti {C₁ C₂ : Clone D} (h : C₁ ≤ C₂) (r : ℕ) :
    invariantRelations C₂ r ⊆ invariantRelations C₁ r :=
  fun _ hR k f hf ↦ hR k f (h k hf)

/-- Primitive-positive definability of an `r`-ary relation `R : Set (Fin r → D)` from a
constraint language `Γ`: `R` is obtained by existentially quantifying `m` auxiliary variables over
a finite conjunction of `q` equality atoms and `p` relation atoms drawn from `Γ`. -/
def IsPPDefinable (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) {r : ℕ} (R : Set (Fin r → D)) : Prop :=
  ∃ (m p q : ℕ)
    (lhs rhs : Fin q → Fin r ⊕ Fin m)
    (ar : Fin p → ℕ)
    (rel : ∀ j : Fin p, Set (Fin (ar j) → D))
    (_ : ∀ j : Fin p, rel j ∈ Γ (ar j))
    (args : ∀ j : Fin p, Fin (ar j) → Fin r ⊕ Fin m),
    ∀ x : Fin r → D, x ∈ R ↔
      ∃ y : Fin m → D,
        (∀ i : Fin q, Sum.elim x y (lhs i) = Sum.elim x y (rhs i)) ∧
        (∀ j : Fin p, (fun t ↦ Sum.elim x y (args j t)) ∈ rel j)

/-- Definitional unfolding of `IsPPDefinable`. -/
lemma isPPDefinable_def (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) {r : ℕ} (R : Set (Fin r → D)) :
    IsPPDefinable Γ R =
      ∃ (m p q : ℕ)
        (lhs rhs : Fin q → Fin r ⊕ Fin m)
        (ar : Fin p → ℕ)
        (rel : ∀ j : Fin p, Set (Fin (ar j) → D))
        (_ : ∀ j : Fin p, rel j ∈ Γ (ar j))
        (args : ∀ j : Fin p, Fin (ar j) → Fin r ⊕ Fin m),
        ∀ x : Fin r → D, x ∈ R ↔
          ∃ y : Fin m → D,
            (∀ i : Fin q, Sum.elim x y (lhs i) = Sum.elim x y (rhs i)) ∧
            (∀ j : Fin p, (fun t ↦ Sum.elim x y (args j t)) ∈ rel j) := by
  rfl

/-- Characterization of `IsPPDefinable Γ R`. -/
lemma isPPDefinable_iff {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ} {R : Set (Fin r → D)} :
    IsPPDefinable Γ R ↔
      ∃ (m p q : ℕ)
        (lhs rhs : Fin q → Fin r ⊕ Fin m)
        (ar : Fin p → ℕ)
        (rel : ∀ j : Fin p, Set (Fin (ar j) → D))
        (_ : ∀ j : Fin p, rel j ∈ Γ (ar j))
        (args : ∀ j : Fin p, Fin (ar j) → Fin r ⊕ Fin m),
        ∀ x : Fin r → D, x ∈ R ↔
          ∃ y : Fin m → D,
            (∀ i : Fin q, Sum.elim x y (lhs i) = Sum.elim x y (rhs i)) ∧
            (∀ j : Fin p, (fun t ↦ Sum.elim x y (args j t)) ∈ rel j) := by
  rfl

/-- Transport of `IsPPDefinable` across pointwise-equivalent relations. -/
theorem IsPPDefinable.of_iff {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ}
    {R₁ R₂ : Set (Fin r → D)} (h₁ : IsPPDefinable Γ R₁) (heq : ∀ x, x ∈ R₁ ↔ x ∈ R₂) :
    IsPPDefinable Γ R₂ := by
  rcases h₁ with ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  exact ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, fun x ↦ (heq x).symm.trans (hiff x)⟩

/-- Monotonicity of primitive-positive definability with respect to the constraint language. -/
theorem IsPPDefinable.mono {Γ₁ Γ₂ : ∀ r : ℕ, Set (Set (Fin r → D))}
    (h : ∀ r, Γ₁ r ⊆ Γ₂ r) {r : ℕ} {R : Set (Fin r → D)} (hR : IsPPDefinable Γ₁ R) :
    IsPPDefinable Γ₂ R := by
  rcases hR with ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  exact ⟨m, p, q, lhs, rhs, ar, rel, fun j ↦ h (ar j) (hmem j), args, hiff⟩

/-- Every relation belonging to `Γ` is primitive-positively definable from `Γ`. -/
theorem IsPPDefinable.mem {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ} {R : Set (Fin r → D)}
    (hR : R ∈ Γ r) : IsPPDefinable Γ R := by
  refine ⟨0, 1, 0, Fin.elim0, Fin.elim0, fun _ ↦ r, fun _ ↦ R, fun _ ↦ hR,
    fun _ ↦ Sum.inl, fun x ↦ ?_⟩
  constructor
  · intro hx
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ ↦ by simpa using hx⟩
  · rintro ⟨_, _, hrel⟩
    simpa using hrel 0

/-- The full relation `Set.univ` is primitive-positively definable from any `Γ`. -/
theorem IsPPDefinable.univ (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) (r : ℕ) :
    IsPPDefinable Γ (Set.univ : Set (Fin r → D)) := by
  refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun x ↦ ?_⟩
  simp only [Set.mem_univ, true_iff]
  exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

/-- The binary equality relation `{x : Fin 2 → D | x 0 = x 1}` is primitive-positively definable
from any `Γ`. -/
theorem IsPPDefinable.eq_rel (Γ : ∀ r : ℕ, Set (Set (Fin r → D))) :
    IsPPDefinable Γ {x : Fin 2 → D | x 0 = x 1} := by
  refine ⟨0, 0, 1, fun _ ↦ Sum.inl 0, fun _ ↦ Sum.inl 1, Fin.elim0, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun x ↦ ?_⟩
  constructor
  · intro hx
    exact ⟨Fin.elim0, fun _ ↦ hx, fun j ↦ Fin.elim0 j⟩
  · rintro ⟨_, heq, _⟩
    exact heq 0

/-- Primitive-positive definability is closed under taking relational minors (variable
substitution, identification, permutation, and dummy coordinates). -/
theorem IsPPDefinable.minor {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r r' : ℕ}
    {R : Set (Fin r → D)} (hR : IsPPDefinable Γ R) (σ : Fin r → Fin r') :
    IsPPDefinable Γ {x : Fin r' → D | x ∘ σ ∈ R} := by
  rcases hR with ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  refine ⟨m, p, q, fun i ↦ Sum.map σ id (lhs i), fun i ↦ Sum.map σ id (rhs i),
    ar, rel, hmem, fun j t ↦ Sum.map σ id (args j t), fun x ↦ ?_⟩
  have hcomp : ∀ y : Fin m → D, ∀ u : Fin r ⊕ Fin m,
      Sum.elim x y (Sum.map σ id u) = Sum.elim (x ∘ σ) y u := by
    intro y u
    cases u with
    | inl i => rfl
    | inr k => rfl
  change (x ∘ σ) ∈ R ↔ _
  simpa [hcomp] using hiff (x ∘ σ)

private lemma cast_mem_set_fin {n m : ℕ} (h : n = m)
    (hSet : Set (Fin m → D) = Set (Fin n → D)) (hFin : Fin n = Fin m)
    (S : Set (Fin m → D)) (f : Fin m → D) :
    (fun t : Fin n ↦ f (cast hFin t)) ∈ cast hSet S ↔ f ∈ S := by
  subst h; rfl

private lemma cast_mem_lang {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {n m : ℕ} (h : n = m)
    (hSet : Set (Fin m → D) = Set (Fin n → D))
    {S : Set (Fin m → D)} (hS : S ∈ Γ m) : cast hSet S ∈ Γ n := by
  subst h; exact hS

/-- Primitive-positive definability is closed under binary intersection. -/
theorem IsPPDefinable.inter {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ}
    {R₁ R₂ : Set (Fin r → D)} (h₁ : IsPPDefinable Γ R₁) (h₂ : IsPPDefinable Γ R₂) :
    IsPPDefinable Γ (R₁ ∩ R₂) := by
  rcases h₁ with ⟨m₁, p₁, q₁, lhs₁, rhs₁, ar₁, rel₁, hmem₁, args₁, hiff₁⟩
  rcases h₂ with ⟨m₂, p₂, q₂, lhs₂, rhs₂, ar₂, rel₂, hmem₂, args₂, hiff₂⟩
  let mapL : Fin r ⊕ Fin m₁ → Fin r ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.castAdd m₂)
  let mapR : Fin r ⊕ Fin m₂ → Fin r ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.natAdd m₁)
  let lhs : Fin (q₁ + q₂) → Fin r ⊕ Fin (m₁ + m₂) := fun i ↦
    if h : i.1 < q₁ then mapL (lhs₁ ⟨i.1, h⟩) else mapR (lhs₂ ⟨i.1 - q₁, by omega⟩)
  let rhs : Fin (q₁ + q₂) → Fin r ⊕ Fin (m₁ + m₂) := fun i ↦
    if h : i.1 < q₁ then mapL (rhs₁ ⟨i.1, h⟩) else mapR (rhs₂ ⟨i.1 - q₁, by omega⟩)
  let ar : Fin (p₁ + p₂) → ℕ := fun j ↦
    if h : j.1 < p₁ then ar₁ ⟨j.1, h⟩ else ar₂ ⟨j.1 - p₁, by omega⟩
  have harL : ∀ (j : Fin (p₁ + p₂)) (h : j.1 < p₁), ar j = ar₁ ⟨j.1, h⟩ :=
    fun j h ↦ dite_eq_left_of_eq_true (eq_true h)
  have harR : ∀ (j : Fin (p₁ + p₂)) (h : ¬ j.1 < p₁), ar j = ar₂ ⟨j.1 - p₁, by omega⟩ :=
    fun j h ↦ dite_eq_right_of_eq_false (eq_false h)
  let rel : ∀ j : Fin (p₁ + p₂), Set (Fin (ar j) → D) := fun j ↦
    if h : j.1 < p₁ then
      cast (congrArg (fun k ↦ Set (Fin k → D)) (harL j h).symm) (rel₁ ⟨j.1, h⟩)
    else
      cast (congrArg (fun k ↦ Set (Fin k → D)) (harR j h).symm) (rel₂ ⟨j.1 - p₁, by omega⟩)
  have hmem : ∀ j : Fin (p₁ + p₂), rel j ∈ Γ (ar j) := fun j ↦ by
    by_cases h : j.1 < p₁
    · simp only [rel, h, ↓reduceDIte]
      exact cast_mem_lang (harL j h) _ (hmem₁ ⟨j.1, h⟩)
    · simp only [rel, h, ↓reduceDIte]
      exact cast_mem_lang (harR j h) _ (hmem₂ ⟨j.1 - p₁, by omega⟩)
  let args : ∀ j : Fin (p₁ + p₂), Fin (ar j) → Fin r ⊕ Fin (m₁ + m₂) := fun j t ↦
    if h : j.1 < p₁ then
      mapL (args₁ ⟨j.1, h⟩ (cast (congrArg Fin (harL j h)) t))
    else
      mapR (args₂ ⟨j.1 - p₁, by omega⟩ (cast (congrArg Fin (harR j h)) t))
  refine ⟨m₁ + m₂, p₁ + p₂, q₁ + q₂, lhs, rhs, ar, rel, hmem, args, fun x ↦ ?_⟩
  constructor
  · rintro ⟨hx₁, hx₂⟩
    rcases (hiff₁ x).mp hx₁ with ⟨y₁, heq₁, hrel₁⟩
    rcases (hiff₂ x).mp hx₂ with ⟨y₂, heq₂, hrel₂⟩
    let y : Fin (m₁ + m₂) → D := fun k ↦
      if h : k.1 < m₁ then y₁ ⟨k.1, h⟩ else y₂ ⟨k.1 - m₁, by omega⟩
    have hL : ∀ u, Sum.elim x y (mapL u) = Sum.elim x y₁ u := fun u ↦ by
      cases u with
      | inl i => rfl
      | inr k => simp [mapL, y, k.isLt]
    have hR : ∀ u, Sum.elim x y (mapR u) = Sum.elim x y₂ u := fun u ↦ by
      cases u with
      | inl i => rfl
      | inr k => simp [mapR, y]
    refine ⟨y, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases h : i.1 < q₁
      · simp only [lhs, rhs, h, ↓reduceDIte, hL]
        exact heq₁ ⟨i.1, h⟩
      · simp only [lhs, rhs, h, ↓reduceDIte, hR]
        exact heq₂ ⟨i.1 - q₁, by omega⟩
    · by_cases h : j.1 < p₁
      · simp only [rel, args, h, ↓reduceDIte, hL]
        exact (cast_mem_set_fin (harL j h) _ _ (rel₁ ⟨j.1, h⟩) _).mpr (hrel₁ ⟨j.1, h⟩)
      · simp only [rel, args, h, ↓reduceDIte, hR]
        exact (cast_mem_set_fin (harR j h) _ _ (rel₂ ⟨j.1 - p₁, by omega⟩) _).mpr
          (hrel₂ ⟨j.1 - p₁, by omega⟩)
  · rintro ⟨y, heq, hrel⟩
    let y₁ : Fin m₁ → D := fun k ↦ y (Fin.castAdd m₂ k)
    let y₂ : Fin m₂ → D := fun k ↦ y (Fin.natAdd m₁ k)
    have hL : ∀ u, Sum.elim x y₁ u = Sum.elim x y (mapL u) := fun u ↦ by
      cases u <;> rfl
    have hR : ∀ u, Sum.elim x y₂ u = Sum.elim x y (mapR u) := fun u ↦ by
      cases u <;> rfl
    refine ⟨(hiff₁ x).mpr ⟨y₁, fun i ↦ ?_, fun j ↦ ?_⟩,
      (hiff₂ x).mpr ⟨y₂, fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · have hi := heq ⟨i.1, by omega⟩
      simp only [lhs, rhs, i.isLt, ↓reduceDIte] at hi
      simpa [hL] using hi
    · have hj := hrel ⟨j.1, by omega⟩
      simp only [rel, args, j.isLt, ↓reduceDIte] at hj
      have hj' := (cast_mem_set_fin (harL ⟨j.1, by omega⟩ j.isLt) _ _ (rel₁ ⟨j.1, j.isLt⟩)
        (fun t ↦ Sum.elim x y (mapL (args₁ ⟨j.1, j.isLt⟩ t)))).mp hj
      simpa [hL] using hj'
    · have hi := heq ⟨q₁ + i.1, by omega⟩
      have hnot : ¬ (q₁ + i.1 < q₁) := by omega
      simp only [lhs, rhs, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hi
      simpa [hR] using hi
    · have hj := hrel ⟨p₁ + j.1, by omega⟩
      have hnot : ¬ (p₁ + j.1 < p₁) := by omega
      simp only [rel, args, hnot, ↓reduceDIte] at hj
      have hj' := (cast_mem_set_fin (harR ⟨p₁ + j.1, by omega⟩ hnot) _ _
        (rel₂ ⟨p₁ + j.1 - p₁, by omega⟩)
        (fun t ↦ Sum.elim x y (mapR (args₂ ⟨p₁ + j.1 - p₁, by omega⟩ t)))).mp hj
      have hjIdx : (⟨p₁ + j.1 - p₁, by omega⟩ : Fin p₂) = j := by
        ext; exact Nat.add_sub_cancel_left p₁ j.1
      rw [hjIdx] at hj'
      simpa [hR] using hj'

/-- Primitive-positive definability is closed under finite indexed intersections. -/
theorem IsPPDefinable.iInter_fin {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r k : ℕ}
    {R : Fin k → Set (Fin r → D)} (hR : ∀ i : Fin k, IsPPDefinable Γ (R i)) :
    IsPPDefinable Γ (⋂ i : Fin k, R i) := by
  induction k with
  | zero =>
    exact (IsPPDefinable.univ Γ r).of_iff fun x ↦ by simp
  | succ k ih =>
    have hsub : IsPPDefinable Γ (R 0 ∩ ⋂ i : Fin k, R i.succ) :=
      (hR 0).inter (ih fun i ↦ hR i.succ)
    exact hsub.of_iff fun x ↦ by
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun hi ↦ ⟨hi 0, fun i ↦ hi i.succ⟩⟩

/-- Primitive-positive definability is closed under existentially projecting away the last
coordinate. -/
theorem IsPPDefinable.exists_last {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ}
    {R : Set (Fin (r + 1) → D)} (hR : IsPPDefinable Γ R) :
    IsPPDefinable Γ {x : Fin r → D | ∃ z : D, Fin.snoc x z ∈ R} := by
  rcases hR with ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  let shift : Fin (r + 1) ⊕ Fin m → Fin r ⊕ Fin (m + 1) := fun u ↦ match u with
    | Sum.inl i => if h : i.1 < r then Sum.inl ⟨i.1, h⟩ else Sum.inr 0
    | Sum.inr k => Sum.inr k.succ
  refine ⟨m + 1, p, q, fun i ↦ shift (lhs i), fun i ↦ shift (rhs i), ar, rel, hmem,
    fun j t ↦ shift (args j t), fun x ↦ ?_⟩
  have hcons : ∀ (z : D) (y : Fin m → D) (u : Fin (r + 1) ⊕ Fin m),
      Sum.elim x (Fin.cons z y) (shift u) = Sum.elim (Fin.snoc x z) y u := by
    intro z y u
    cases u with
    | inl i =>
      by_cases hi : i.1 < r
      · simp [shift, hi, Fin.snoc, Fin.castLT]
      · have hil : i = Fin.last r := by ext; simp [Fin.last]; omega
        subst hil
        simp [shift, Fin.snoc]
    | inr k => simp [shift, Fin.cons]
  constructor
  · rintro ⟨z, hz⟩
    rcases (hiff (Fin.snoc x z)).mp hz with ⟨y, heq, hrel⟩
    refine ⟨Fin.cons z y, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [hcons z y] using heq i
    · simpa [hcons z y] using hrel j
  · rintro ⟨y', heq, hrel⟩
    have hswap : Fin.cons (y' 0) (fun k : Fin m ↦ y' k.succ) = y' := by
      ext k; cases k using Fin.cases <;> rfl
    refine ⟨y' 0, (hiff (Fin.snoc x (y' 0))).mpr ⟨fun k ↦ y' k.succ, fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · rw [← hswap] at heq
      simpa [hcons (y' 0) (fun k ↦ y' k.succ)] using heq i
    · rw [← hswap] at hrel
      simpa [hcons (y' 0) (fun k ↦ y' k.succ)] using hrel j

/-- Every relation primitive-positively definable from `Γ` is invariant under
`polymorphismClone Γ`. -/
theorem invariantRelations_polymorphismClone_of_isPPDefinable
    {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ} {R : Set (Fin r → D)}
    (hR : IsPPDefinable Γ R) :
    R ∈ invariantRelations (polymorphismClone Γ) r := by
  classical
  rcases hR with ⟨m, p, q, lhs, rhs, ar, rel, hmem, args, hiff⟩
  intro k f hf M hM
  rcases (mem_polymorphismClone_ops_iff).mp hf with ⟨_, hpol⟩
  choose Y hYeq hYrel using fun a ↦ (hiff (M a)).mp (hM a)
  let x' : Fin r → D := fun j ↦ f (fun a ↦ M a j)
  let y' : Fin m → D := fun z ↦ f (fun a ↦ Y a z)
  have hsum : ∀ u : Fin r ⊕ Fin m,
      Sum.elim x' y' u = f (fun a ↦ Sum.elim (M a) (Y a) u) := by
    intro u
    cases u <;> rfl
  refine (hiff x').mpr ⟨y', fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [hsum]
    exact congrArg f (funext fun a ↦ hYeq a i)
  · simp only [hsum]
    exact hpol (ar j) (rel j) (hmem j) (fun a t ↦ Sum.elim (M a) (Y a) (args j t))
      fun a ↦ hYrel a j

/-- Antitone `Pol–Inv` Galois connection between sets of relations `Γ` and clones `C` on `D`. -/
theorem subset_invariantRelations_iff_le_polymorphismClone
    {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {C : Clone D} :
    (∀ r, Γ r ⊆ invariantRelations C r) ↔ C ≤ polymorphismClone Γ := by
  constructor
  · intro h k f hf
    exact ⟨C.pos_of_mem hf, fun r R hR ↦ h r hR k f hf⟩
  · intro h r R hR k f hf
    exact (h k hf).2 r R hR

/-- Order-theoretic `GaloisConnection` packaging of `polymorphismClone` and
`invariantRelations`. -/
theorem galoisConnection_polymorphismClone_invariantRelations (D : Type u) :
    GaloisConnection
      (fun C : Clone D ↦ OrderDual.toDual (invariantRelations C))
      (fun Γ : (∀ r : ℕ, Set (Set (Fin r → D)))ᵒᵈ ↦
        polymorphismClone (OrderDual.ofDual Γ)) :=
  fun _ _ ↦ (OrderDual.toDual_le).trans subset_invariantRelations_iff_le_polymorphismClone

/-- Geiger–Bodnárčuk–Kalužnin–Kotov–Romov theorem on any finite domain `D`: a nonempty relation
`R` is invariant under `polymorphismClone Γ` if and only if `R` is primitive-positively
definable from `Γ`. -/
theorem mem_invariantRelations_polymorphismClone_iff [Finite D]
    {Γ : ∀ r : ℕ, Set (Set (Fin r → D))} {r : ℕ} {R : Set (Fin r → D)} (hR : R.Nonempty) :
    R ∈ invariantRelations (polymorphismClone Γ) r ↔ IsPPDefinable Γ R := by
  classical
  have : Fintype D := Fintype.ofFinite D
  refine ⟨fun hinv ↦ ?_, invariantRelations_polymorphismClone_of_isPPDefinable⟩
  have : Fintype R := Fintype.ofFinite R
  let k : ℕ := Fintype.card R
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨hR.some, hR.some_mem⟩⟩
  let eR : Fin k ≃ R := (Fintype.equivFin R).symm
  let M_R : Fin k → Fin r → D := fun i ↦ (eR i).1
  let N : ℕ := Fintype.card (Fin k → D)
  let eFun : Fin N ≃ (Fin k → D) := (Fintype.equivFin (Fin k → D)).symm
  let Bad := {f : (Fin k → D) → D // f ∉ (polymorphismClone Γ).ops k}
  let p : ℕ := Fintype.card Bad
  let eBad : Fin p ≃ Bad := (Fintype.equivFin Bad).symm
  have hbadSpec : ∀ j : Fin p, ∃ (s : ℕ) (S : Set (Fin s → D)) (_ : S ∈ Γ s)
      (M : Fin k → Fin s → D), (∀ i, M i ∈ S) ∧
        (fun t ↦ (eBad j).1 (fun i ↦ M i t)) ∉ S := by
    intro j
    have hnot : ¬ (0 < k ∧ ∀ s, ∀ S ∈ Γ s, IsPolymorphismOf (eBad j).1 S) := by
      simpa [mem_polymorphismClone_ops_iff] using (eBad j).2
    push Not at hnot
    rcases hnot hk with ⟨s, S, hS, hnotpol⟩
    simp only [isPolymorphismOf_iff, not_forall] at hnotpol
    rcases hnotpol with ⟨M, hMin, hMout⟩
    exact ⟨s, S, hS, M, hMin, hMout⟩
  choose ar rel hmem M_bad hM_bad hnot_bad using hbadSpec
  let lhs : Fin r → Fin r ⊕ Fin N := Sum.inl
  let rhs : Fin r → Fin r ⊕ Fin N := fun j ↦ Sum.inr (eFun.symm (fun i ↦ M_R i j))
  let args : ∀ j : Fin p, Fin (ar j) → Fin r ⊕ Fin N :=
    fun j t ↦ Sum.inr (eFun.symm (fun i ↦ M_bad j i t))
  refine ⟨N, p, r, lhs, rhs, ar, rel, hmem, args, fun x ↦ ?_⟩
  constructor
  · intro hx
    let i₀ : Fin k := eR.symm ⟨x, hx⟩
    let y : Fin N → D := fun a ↦ eFun a i₀
    refine ⟨y, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [lhs, rhs, Sum.elim_inl, Sum.elim_inr, y, Equiv.apply_symm_apply]
      have hi₀ : M_R i₀ = x := congrArg Subtype.val (eR.apply_symm_apply ⟨x, hx⟩)
      exact (congrFun hi₀ j).symm
    · have hrow : (fun t ↦ Sum.elim x y (args j t)) = M_bad j i₀ := funext fun t ↦ by
        simp [args, y, Equiv.apply_symm_apply]
      rw [hrow]
      exact hM_bad j i₀
  · rintro ⟨y, heq, hrel⟩
    let f : (Fin k → D) → D := fun v ↦ y (eFun.symm v)
    have hf : f ∈ (polymorphismClone Γ).ops k := by
      by_contra hfnot
      let j : Fin p := eBad.symm ⟨f, hfnot⟩
      have hbadf : (eBad j).1 = f := congrArg Subtype.val (eBad.apply_symm_apply ⟨f, hfnot⟩)
      have hnot := hnot_bad j
      rw [hbadf] at hnot
      exact hnot (hrel j)
    have hpres := hinv k f hf M_R fun i ↦ (eR i).2
    have hx : x = fun j ↦ f (fun i ↦ M_R i j) := funext fun j ↦ by
      simpa [lhs, rhs, f] using heq j
    rwa [hx]

end PolymorphismGalois

section SchaeferBooleanOps

/-- The constant-`false` unary Boolean operation. -/
def constFalseOp : (Fin 1 → Bool) → Bool := fun _ ↦ false

/-- Definitional unfolding of `constFalseOp`. -/
lemma constFalseOp_def : constFalseOp = fun _ : Fin 1 → Bool ↦ false := by rfl

/-- Evaluation rule for `constFalseOp`. -/
@[simp, grind =] lemma constFalseOp_apply (x : Fin 1 → Bool) : constFalseOp x = false := by rfl

/-- The constant-`true` unary Boolean operation. -/
def constTrueOp : (Fin 1 → Bool) → Bool := fun _ ↦ true

/-- Definitional unfolding of `constTrueOp`. -/
lemma constTrueOp_def : constTrueOp = fun _ : Fin 1 → Bool ↦ true := by rfl

/-- Evaluation rule for `constTrueOp`. -/
@[simp, grind =] lemma constTrueOp_apply (x : Fin 1 → Bool) : constTrueOp x = true := by rfl

/-- The unary Boolean negation operation. -/
def notOp : (Fin 1 → Bool) → Bool := fun x ↦ !(x 0)

/-- Definitional unfolding of `notOp`. -/
lemma notOp_def : notOp = fun x : Fin 1 → Bool ↦ !(x 0) := by rfl

/-- Evaluation rule for `notOp`. -/
@[simp, grind =] lemma notOp_apply (x : Fin 1 → Bool) : notOp x = !(x 0) := by rfl

/-- The binary Boolean conjunction operation. -/
def andOp : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1

/-- Definitional unfolding of `andOp`. -/
lemma andOp_def : andOp = fun x : Fin 2 → Bool ↦ x 0 && x 1 := by rfl

/-- Evaluation rule for `andOp`. -/
@[simp, grind =] lemma andOp_apply (x : Fin 2 → Bool) : andOp x = (x 0 && x 1) := by rfl

/-- The binary Boolean disjunction operation. -/
def orOp : (Fin 2 → Bool) → Bool := fun x ↦ x 0 || x 1

/-- Definitional unfolding of `orOp`. -/
lemma orOp_def : orOp = fun x : Fin 2 → Bool ↦ x 0 || x 1 := by rfl

/-- Evaluation rule for `orOp`. -/
@[simp, grind =] lemma orOp_apply (x : Fin 2 → Bool) : orOp x = (x 0 || x 1) := by rfl

/-- The ternary Boolean majority operation. -/
def majOp : (Fin 3 → Bool) → Bool := fun x ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Definitional unfolding of `majOp`. -/
lemma majOp_def :
    majOp = fun x : Fin 3 → Bool ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) := by rfl

/-- Evaluation rule for `majOp`. -/
@[simp, grind =]
lemma majOp_apply (x : Fin 3 → Bool) :
    majOp x = ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := by rfl

/-- The ternary Boolean affine (parity) operation `x₀ ⊕ x₁ ⊕ x₂`. -/
def affineOp : (Fin 3 → Bool) → Bool := fun x ↦ xor (xor (x 0) (x 1)) (x 2)

/-- Definitional unfolding of `affineOp`. -/
lemma affineOp_def : affineOp = fun x : Fin 3 → Bool ↦ xor (xor (x 0) (x 1)) (x 2) := by rfl

/-- Evaluation rule for `affineOp`. -/
@[simp, grind =]
lemma affineOp_apply (x : Fin 3 → Bool) : affineOp x = xor (xor (x 0) (x 1)) (x 2) := by rfl

/-- A Boolean clone `C` is a Schaefer clone if it contains at least one of the six canonical
Schaefer operations (`constFalseOp`, `constTrueOp`, `andOp`, `orOp`, `majOp`, `affineOp`). -/
def IsSchaeferClone (C : Clone Bool) : Prop :=
  constFalseOp ∈ C.ops 1 ∨ constTrueOp ∈ C.ops 1 ∨ andOp ∈ C.ops 2 ∨
  orOp ∈ C.ops 2 ∨ majOp ∈ C.ops 3 ∨ affineOp ∈ C.ops 3

/-- Definitional unfolding of `IsSchaeferClone`. -/
lemma isSchaeferClone_def (C : Clone Bool) :
    IsSchaeferClone C =
      (constFalseOp ∈ C.ops 1 ∨ constTrueOp ∈ C.ops 1 ∨ andOp ∈ C.ops 2 ∨
        orOp ∈ C.ops 2 ∨ majOp ∈ C.ops 3 ∨ affineOp ∈ C.ops 3) := by rfl

/-- Characterization of `IsSchaeferClone`. -/
@[simp, grind =]
lemma isSchaeferClone_iff {C : Clone Bool} :
    IsSchaeferClone C ↔
      constFalseOp ∈ C.ops 1 ∨ constTrueOp ∈ C.ops 1 ∨ andOp ∈ C.ops 2 ∨
        orOp ∈ C.ops 2 ∨ majOp ∈ C.ops 3 ∨ affineOp ∈ C.ops 3 := by rfl

/-- A Boolean constraint language `Γ` is Schaefer-tractable if its polymorphism clone contains
at least one of the six canonical Schaefer polymorphisms. -/
def IsSchaeferTractable (Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))) : Prop :=
  IsSchaeferClone (polymorphismClone Γ)

/-- Definitional unfolding of `IsSchaeferTractable`. -/
lemma isSchaeferTractable_def (Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))) :
    IsSchaeferTractable Γ = IsSchaeferClone (polymorphismClone Γ) := by rfl

/-- Characterization of `IsSchaeferTractable`. -/
@[simp, grind =]
lemma isSchaeferTractable_iff {Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))} :
    IsSchaeferTractable Γ ↔
      constFalseOp ∈ (polymorphismClone Γ).ops 1 ∨
      constTrueOp ∈ (polymorphismClone Γ).ops 1 ∨
      andOp ∈ (polymorphismClone Γ).ops 2 ∨
      orOp ∈ (polymorphismClone Γ).ops 2 ∨
      majOp ∈ (polymorphismClone Γ).ops 3 ∨
      affineOp ∈ (polymorphismClone Γ).ops 3 := by rfl

/-- The ternary Not-All-Equal relation `NAE-3SAT` on `Bool`. -/
def nae3Rel : Set (Fin 3 → Bool) := {x | ¬ (x 0 = x 1 ∧ x 1 = x 2)}

/-- Definitional unfolding of `nae3Rel`. -/
lemma nae3Rel_def : nae3Rel = {x : Fin 3 → Bool | ¬ (x 0 = x 1 ∧ x 1 = x 2)} := by rfl

/-- Membership characterization for `nae3Rel`. -/
@[simp, grind =]
lemma mem_nae3Rel_iff {x : Fin 3 → Bool} : x ∈ nae3Rel ↔ ¬ (x 0 = x 1 ∧ x 1 = x 2) := by rfl

/-- `nae3Rel` is nonempty. -/
theorem nae3Rel_nonempty : nae3Rel.Nonempty := ⟨![true, false, false], by simp⟩

/-- The ternary `1-in-3-SAT` relation on `Bool`. -/
def oneInThreeRel : Set (Fin 3 → Bool) :=
  {x | (x 0 = true ∧ x 1 = false ∧ x 2 = false) ∨
       (x 0 = false ∧ x 1 = true ∧ x 2 = false) ∨
       (x 0 = false ∧ x 1 = false ∧ x 2 = true)}

/-- Definitional unfolding of `oneInThreeRel`. -/
lemma oneInThreeRel_def :
    oneInThreeRel =
      {x : Fin 3 → Bool |
        (x 0 = true ∧ x 1 = false ∧ x 2 = false) ∨
        (x 0 = false ∧ x 1 = true ∧ x 2 = false) ∨
        (x 0 = false ∧ x 1 = false ∧ x 2 = true)} := by rfl

/-- Membership characterization for `oneInThreeRel`. -/
@[simp, grind =]
lemma mem_oneInThreeRel_iff {x : Fin 3 → Bool} :
    x ∈ oneInThreeRel ↔
      (x 0 = true ∧ x 1 = false ∧ x 2 = false) ∨
      (x 0 = false ∧ x 1 = true ∧ x 2 = false) ∨
      (x 0 = false ∧ x 1 = false ∧ x 2 = true) := by rfl

/-- `oneInThreeRel` is nonempty. -/
theorem oneInThreeRel_nonempty : oneInThreeRel.Nonempty := ⟨![true, false, false], by simp⟩

/-- The positive ternary 3-SAT clause relation `{x | x 0 = true ∨ x 1 = true ∨ x 2 = true}`. -/
def threeSATClauseRel : Set (Fin 3 → Bool) := {x | x 0 = true ∨ x 1 = true ∨ x 2 = true}

/-- Definitional unfolding of `threeSATClauseRel`. -/
lemma threeSATClauseRel_def :
    threeSATClauseRel = {x : Fin 3 → Bool | x 0 = true ∨ x 1 = true ∨ x 2 = true} := by rfl

/-- Membership characterization for `threeSATClauseRel`. -/
@[simp, grind =]
lemma mem_threeSATClauseRel_iff {x : Fin 3 → Bool} :
    x ∈ threeSATClauseRel ↔ x 0 = true ∨ x 1 = true ∨ x 2 = true := by rfl

/-- `threeSATClauseRel` is nonempty. -/
theorem threeSATClauseRel_nonempty : threeSATClauseRel.Nonempty := ⟨![true, false, false], by simp⟩

/-- Signed ternary 3-SAT clause relation with polarity vector `p : Fin 3 → Bool`. -/
def threeSATSignedClauseRel (p : Fin 3 → Bool) : Set (Fin 3 → Bool) :=
  {x | x 0 = p 0 ∨ x 1 = p 1 ∨ x 2 = p 2}

/-- Definitional unfolding of `threeSATSignedClauseRel`. -/
lemma threeSATSignedClauseRel_def (p : Fin 3 → Bool) :
    threeSATSignedClauseRel p = {x : Fin 3 → Bool | x 0 = p 0 ∨ x 1 = p 1 ∨ x 2 = p 2} := by rfl

/-- Membership characterization for `threeSATSignedClauseRel`. -/
@[simp, grind =]
lemma mem_threeSATSignedClauseRel_iff {p x : Fin 3 → Bool} :
    x ∈ threeSATSignedClauseRel p ↔ x 0 = p 0 ∨ x 1 = p 1 ∨ x 2 = p 2 := by rfl

/-- `threeSATSignedClauseRel p` is nonempty for every polarity pattern `p`. -/
theorem threeSATSignedClauseRel_nonempty (p : Fin 3 → Bool) :
    (threeSATSignedClauseRel p).Nonempty := ⟨p, Or.inl rfl⟩

/-- None of the six Schaefer operations preserves `nae3Rel`. -/
theorem not_isPolymorphismOf_schaefer_nae3Rel :
    ¬ IsPolymorphismOf constFalseOp nae3Rel ∧ ¬ IsPolymorphismOf constTrueOp nae3Rel ∧
    ¬ IsPolymorphismOf andOp nae3Rel ∧ ¬ IsPolymorphismOf orOp nae3Rel ∧
    ¬ IsPolymorphismOf majOp nae3Rel ∧ ¬ IsPolymorphismOf affineOp nae3Rel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hr := h (fun _ ↦ ![true, false, false]) (fun _ ↦ by simp)
    simp [constFalseOp_apply] at hr
  · intro h; have hr := h (fun _ ↦ ![true, false, false]) (fun _ ↦ by simp)
    simp [constTrueOp_apply] at hr
  · intro h; have hr := h ![ ![true, false, false], ![false, true, false] ]
      (fun i ↦ by fin_cases i <;> simp); simp [andOp_apply] at hr
  · intro h; have hr := h ![ ![true, false, true], ![false, true, true] ]
      (fun i ↦ by fin_cases i <;> simp); simp [orOp_apply] at hr
  · intro h; have hr := h ![ ![true, true, false], ![true, false, true], ![false, true, true] ]
      (fun i ↦ by fin_cases i <;> simp); simp [majOp_apply] at hr
  · intro h; have hr := h ![ ![true, true, false], ![true, false, true], ![false, true, true] ]
      (fun i ↦ by fin_cases i <;> simp); simp [affineOp_apply] at hr

/-- Every negated projection preserves `nae3Rel`. -/
theorem isPolymorphismOf_negProj_nae3Rel {k : ℕ} (i : Fin k) :
    IsPolymorphismOf (fun x : Fin k → Bool ↦ !(x i)) nae3Rel := by
  intro M hM hbad; have hi := hM i; simp only [mem_nae3Rel_iff] at hi hbad
  exact hi ⟨by simpa using congrArg Bool.not hbad.1, by simpa using congrArg Bool.not hbad.2⟩

private lemma bool_fun1_ext {f g : (Fin 1 → Bool) → Bool} (h : ∀ a, f ![a] = g ![a]) : f = g :=
  funext fun x ↦ (show x = ![x 0] from funext fun i ↦ by fin_cases i; rfl) ▸ h (x 0)

private lemma bool_fun2_ext {f g : (Fin 2 → Bool) → Bool} (h : ∀ a b, f ![a, b] = g ![a, b]) :
    f = g :=
  funext fun x ↦ (show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl) ▸ h (x 0) (x 1)

private lemma bool_fun3_ext {f g : (Fin 3 → Bool) → Bool}
    (h : ∀ a b c, f ![a, b, c] = g ![a, b, c]) : f = g :=
  funext fun x ↦
    (show x = ![x 0, x 1, x 2] from funext fun i ↦ by fin_cases i <;> rfl) ▸ h (x 0) (x 1) (x 2)

private lemma unary_mem_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C)
    {g : (Fin 1 → Bool) → Bool} (hg : g ∈ C.ops 1) : g = (fun x ↦ x 0) ∨ g = notOp := by
  simp only [isSchaeferClone_iff, not_or] at hC; rcases hC with ⟨hcf, hct, _⟩
  cases h0 : g ![false] <;> cases h1 : g ![true]
  · exfalso; apply hcf; convert hg using 1
    exact bool_fun1_ext fun a ↦ by cases a <;> simp [constFalseOp_apply, h0, h1]
  · left; exact bool_fun1_ext fun a ↦ by cases a <;> simp [h0, h1]
  · right; exact bool_fun1_ext fun a ↦ by cases a <;> simp [notOp_apply, h0, h1]
  · exfalso; apply hct; convert hg using 1
    exact bool_fun1_ext fun a ↦ by cases a <;> simp [constTrueOp_apply, h0, h1]

private lemma idempotent_binary_mem_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C)
    {g : (Fin 2 → Bool) → Bool} (hg : g ∈ C.ops 2) (hid : ∀ b : Bool, g (fun _ ↦ b) = b) :
    g = (fun x ↦ x 0) ∨ g = (fun x ↦ x 1) := by
  have hff : g ![false, false] = false :=
    (show (![false, false] : Fin 2 → Bool) = fun _ ↦ false by ext i; fin_cases i <;> rfl) ▸
      hid false
  have htt : g ![true, true] = true :=
    (show (![true, true] : Fin 2 → Bool) = fun _ ↦ true by ext i; fin_cases i <;> rfl) ▸ hid true
  simp only [isSchaeferClone_iff, not_or] at hC; rcases hC with ⟨_, _, hand, hor, _⟩
  cases hft : g ![false, true] <;> cases htf : g ![true, false]
  · exfalso; apply hand; convert hg using 1
    exact bool_fun2_ext fun a b ↦ by cases a <;> cases b <;> simp [andOp_apply, hff, hft, htf, htt]
  · left; exact bool_fun2_ext fun a b ↦ by cases a <;> cases b <;> simp [hff, hft, htf, htt]
  · right; exact bool_fun2_ext fun a b ↦ by cases a <;> cases b <;> simp [hff, hft, htf, htt]
  · exfalso; apply hor; convert hg using 1
    exact bool_fun2_ext fun a b ↦ by cases a <;> cases b <;> simp [orOp_apply, hff, hft, htf, htt]

private lemma bool_ternary_eq_of_minors {f : (Fin 3 → Bool) → Bool}
    (hfff : f ![false, false, false] = false) (httt : f ![true, true, true] = true)
    {b01 b02 b12 : Bool} (e01 : ∀ x y, f ![x, x, y] = if b01 then y else x)
    (e02 : ∀ x y, f ![x, y, x] = if b02 then y else x)
    (e12 : ∀ x y, f ![x, y, y] = if b12 then y else x) (a b c : Bool) :
    f ![a, b, c] = if a = b then (if a = c then a else (if b01 then c else a))
      else if a = c then (if b02 then b else a) else (if b12 then b else a) := by
  cases a <;> cases b <;> cases c <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
  · exact hfff
  · exact e01 false true
  · exact e02 false true
  · exact e12 false true
  · exact e12 true false
  · exact e02 true false
  · exact e01 true false
  · exact httt

private lemma minor2_bool_eq_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C)
    {f : (Fin 3 → Bool) → Bool} (hf : f ∈ C.ops 3) (hid : ∀ b : Bool, f (fun _ ↦ b) = b)
    (σ : Fin 3 → Fin 2) :
    ∃ b : Bool, ∀ x y, f (![x, y] ∘ σ) = if b then y else x := by
  have hm : minorOp f σ ∈ C.ops 2 := C.minorOp_mem hf σ
  rcases idempotent_binary_mem_of_not_isSchaefer hC hm
    (fun b ↦ by change f ((fun _ ↦ b) ∘ σ) = b; exact hid b) with h | h
  · exact ⟨false, fun x y ↦ by simpa [minorOp_apply] using congrFun h ![x, y]⟩
  · exact ⟨true, fun x y ↦ by simpa [minorOp_apply] using congrFun h ![x, y]⟩

private lemma comp3_slot_mem {C : Clone Bool} {f : (Fin 3 → Bool) → Bool} (hf : f ∈ C.ops 3)
    (g0 g1 g2 : (Fin 3 → Bool) → Bool) (h0 : g0 ∈ C.ops 3) (h1 : g1 ∈ C.ops 3)
    (h2 : g2 ∈ C.ops 3) : (fun x : Fin 3 → Bool ↦ f ![g0 x, g1 x, g2 x]) ∈ C.ops 3 := by
  let gs : Fin 3 → (Fin 3 → Bool) → Bool := fun i ↦ match i with | 0 => g0 | 1 => g1 | 2 => g2
  have hc := C.comp_mem hf (g := gs) fun i ↦ by fin_cases i <;> assumption
  convert hc using 1; ext x; congr 1; ext i; fin_cases i <;> rfl

private lemma idempotent_ternary_mem_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C)
    {f : (Fin 3 → Bool) → Bool} (hf : f ∈ C.ops 3) (hid : ∀ b : Bool, f (fun _ ↦ b) = b) :
    ∃ i : Fin 3, f = fun x ↦ x i := by
  have hfff : f ![false, false, false] = false :=
    (show (![false, false, false] : Fin 3 → Bool) = fun _ ↦ false by ext i; fin_cases i <;> rfl) ▸
      hid false
  have httt : f ![true, true, true] = true :=
    (show (![true, true, true] : Fin 3 → Bool) = fun _ ↦ true by ext i; fin_cases i <;> rfl) ▸
      hid true
  have hmaj_not : majOp ∉ C.ops 3 := fun hm ↦ hC (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hm)
  have haff_not : affineOp ∉ C.ops 3 :=
    fun ha ↦ hC (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ha)
  rcases minor2_bool_eq_of_not_isSchaefer hC hf hid ![0, 0, 1] with ⟨b01, e01⟩
  rcases minor2_bool_eq_of_not_isSchaefer hC hf hid ![0, 1, 0] with ⟨b02, e02⟩
  rcases minor2_bool_eq_of_not_isSchaefer hC hf hid ![0, 1, 1] with ⟨b12, e12⟩
  have hval := bool_ternary_eq_of_minors hfff httt
    (fun x y ↦ by convert e01 x y using 2; ext i; fin_cases i <;> rfl)
    (fun x y ↦ by convert e02 x y using 2; ext i; fin_cases i <;> rfl)
    (fun x y ↦ by convert e12 x y using 2; ext i; fin_cases i <;> rfl)
  cases b01 <;> cases b02 <;> cases b12
  · exact ⟨0, bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [hval]⟩
  · exfalso; apply hmaj_not; convert hf using 1
    exact bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [majOp_apply, hval]
  · exfalso; apply hmaj_not
    convert comp3_slot_mem hf (fun x ↦ x 0) (fun x ↦ x 1) f (C.proj_mem 0) (C.proj_mem 1) hf
      using 1
    exact bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [majOp_apply, hval]
  · exact ⟨1, bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [hval]⟩
  · exfalso; apply hmaj_not
    convert comp3_slot_mem hf (fun x ↦ x 0) f (fun x ↦ x 2) (C.proj_mem 0) hf (C.proj_mem 2)
      using 1
    exact bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [majOp_apply, hval]
  · exact ⟨2, bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [hval]⟩
  · exfalso; apply haff_not; convert hf using 1
    exact bool_fun3_ext fun a b c ↦ by
      cases a <;> cases b <;> cases c <;> simp [affineOp_apply, hval]
  · exfalso; apply hmaj_not
    convert comp3_slot_mem hf f (fun x ↦ x 1) (fun x ↦ x 2) hf (C.proj_mem 1) (C.proj_mem 2)
      using 1
    exact bool_fun3_ext fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [majOp_apply, hval]

private def mergeLT {k : ℕ} (a b : Fin (k + 1)) (hab : a < b) (i : Fin (k + 1)) : Fin k :=
  if h : i.1 < b.1 then ⟨i.1, Nat.lt_of_lt_of_le h (Nat.lt_succ_iff.mp b.isLt)⟩
  else if hi : i = b then ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩
  else ⟨i.1 - 1, by
    have hlt : b.1 < i.1 :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun h' ↦ hi (Fin.ext h'.symm))
    omega⟩

private lemma mergeLT_eq_of_lt {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) :
    mergeLT a b hab a = mergeLT a b hab b := by
  have h1 : a.1 < b.1 := hab
  ext; simp [mergeLT, h1]

private def unmergeLT {k : ℕ} (b : Fin (k + 1)) (t : Fin k) : Fin (k + 1) :=
  if h : t.1 < b.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩

private lemma mergeLT_unmergeLT {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) (t : Fin k) :
    mergeLT a b hab (unmergeLT b t) = t := by
  by_cases h : t.1 < b.1
  · have hu : unmergeLT b t = ⟨t.1, by omega⟩ := dite_eq_left_of_eq_true (eq_true h)
    have h1 : (⟨t.1, by omega⟩ : Fin (k + 1)).1 < b.1 := h
    ext; rw [hu]; simp [mergeLT, h1]
  · have hu : unmergeLT b t = ⟨t.1 + 1, by omega⟩ := dite_eq_right_of_eq_false (eq_false h)
    have h1 : ¬ (⟨t.1 + 1, by omega⟩ : Fin (k + 1)).1 < b.1 := by dsimp; omega
    have h2 : (⟨t.1 + 1, by omega⟩ : Fin (k + 1)) ≠ b := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    ext; rw [hu]; simp [mergeLT, h1, h2]

private lemma unmergeLT_mergeLT {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) (i : Fin (k + 1)) :
    unmergeLT b (mergeLT a b hab i) = if i = b then a else i := by
  by_cases hlt : i.1 < b.1
  · have hne : i ≠ b := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
    have hm : mergeLT a b hab i = ⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b.isLt)⟩ :=
      dite_eq_left_of_eq_true (eq_true hlt)
    have hu : (⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b.isLt)⟩ : Fin k).1 < b.1 := hlt
    simp only [hne, ↓reduceIte]
    ext; rw [hm]; simp [unmergeLT, hu]
  · by_cases heq : i = b
    · have hm : mergeLT a b hab b = ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩ := by
        simp [mergeLT]
      have hu : (⟨a.1, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩ : Fin k).1 < b.1 :=
        hab
      simp only [heq, ↓reduceIte]
      ext; rw [hm]; simp [unmergeLT, hu]
    · have hgt : b.1 < i.1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h' ↦ heq (Fin.ext h'.symm))
      have hm : mergeLT a b hab i = ⟨i.1 - 1, by omega⟩ := by
        simp [mergeLT, hlt, heq]
      have hu : ¬ (⟨i.1 - 1, by omega⟩ : Fin k).1 < b.1 := by dsimp; omega
      simp only [heq, ↓reduceIte]
      ext; rw [hm]; simp [unmergeLT, hu]; omega

private lemma eq_proj_of_mergeLT_unique {C : Clone Bool} {n : ℕ} {f : (Fin (n + 4) → Bool) → Bool}
    (hf : f ∈ C.ops (n + 4))
    (ih : ∀ g ∈ C.ops (n + 3), (∀ b, g (fun _ ↦ b) = b) → ∃ r : Fin (n + 3), g = fun y ↦ y r)
    (hid : ∀ b : Bool, f (fun _ ↦ b) = b)
    {a₀ b₀ i₀ : Fin (n + 4)} (_hab₀ : a₀ < b₀) (ha₀ : i₀ ≠ a₀) (hb₀ : i₀ ≠ b₀)
    (hagree : ∀ x : Fin (n + 4) → Bool, x a₀ = x b₀ → f x = x i₀) :
    ∃ i : Fin (n + 4), f = fun x ↦ x i := by
  refine ⟨i₀, funext fun x ↦ ?_⟩
  let f0 : Fin (n + 4) := ⟨0, by omega⟩
  let f1 : Fin (n + 4) := ⟨1, by omega⟩
  let f2 : Fin (n + 4) := ⟨2, by omega⟩
  let f3 : Fin (n + 4) := ⟨3, by omega⟩
  have h01 : f0 < f1 := Fin.mk_lt_mk.mpr (by omega)
  have h02 : f0 < f2 := Fin.mk_lt_mk.mpr (by omega)
  have h12 : f1 < f2 := Fin.mk_lt_mk.mpr (by omega)
  have h13 : f1 < f3 := Fin.mk_lt_mk.mpr (by omega)
  have h23 : f2 < f3 := Fin.mk_lt_mk.mpr (by omega)
  have h3 : ∃ u v w : Fin (n + 4), u < v ∧ v < w ∧ i₀ ≠ u ∧ i₀ ≠ v ∧ i₀ ≠ w := by
    by_cases h0 : i₀ = f0
    · refine ⟨f1, f2, f3, h12, h23, ?_, ?_, ?_⟩ <;>
        exact fun h ↦ by subst h0; cases congrArg Fin.val h
    · by_cases h1 : i₀ = f1
      · refine ⟨f0, f2, f3, h02, h23, ?_, ?_, ?_⟩ <;>
          exact fun h ↦ by subst h1; cases congrArg Fin.val h
      · by_cases h2 : i₀ = f2
        · refine ⟨f0, f1, f3, h01, h13, ?_, ?_, ?_⟩ <;>
            exact fun h ↦ by subst h2; cases congrArg Fin.val h
        · exact ⟨f0, f1, f2, h01, h12, h0, h1, h2⟩
  rcases h3 with ⟨u, v, w, huv, hvw, hiu, hiv, hiw⟩
  have hpair : ∀ {p q : Fin (n + 4)}, p < q → i₀ ≠ p → i₀ ≠ q → x p = x q → f x = x i₀ := by
    intro p q hpq hip hiq hxpq
    let π := mergeLT p q hpq
    have hg_mem : minorOp f π ∈ C.ops (n + 3) := C.minorOp_mem hf π
    have hg_id : ∀ b, minorOp f π (fun _ ↦ b) = b := fun b ↦ by
      change f ((fun _ ↦ b) ∘ π) = b; exact hid b
    rcases ih (minorOp f π) hg_mem hg_id with ⟨r, hr⟩
    have hfactor : ∀ z : Fin (n + 4) → Bool, z p = z q →
        (z ∘ unmergeLT q) ∘ π = z := by
      intro z hz; ext i
      dsimp only [Function.comp_apply]
      rw [unmergeLT_mergeLT hpq i]
      split_ifs with hi
      · exact hi ▸ hz
      · rfl
    let xstar : Fin (n + 4) → Bool := fun i ↦ decide (i = i₀)
    have hx_star : f xstar = true := by
      have heq : xstar a₀ = xstar b₀ := by simp [xstar, ha₀.symm, hb₀.symm]
      rw [hagree xstar heq]; simp [xstar]
    have hx_pq : xstar p = xstar q := by simp [xstar, hip.symm, hiq.symm]
    have hy0_r : (xstar ∘ unmergeLT q) r = true := by
      have h1 := congrFun hr (xstar ∘ unmergeLT q)
      change f ((xstar ∘ unmergeLT q) ∘ π) = (xstar ∘ unmergeLT q) r at h1
      rw [hfactor xstar hx_pq, hx_star] at h1
      exact h1.symm
    have hpre : π i₀ = r := by
      have hidx : unmergeLT q r = i₀ := by simpa [xstar] using hy0_r
      rw [← hidx]
      exact mergeLT_unmergeLT hpq r
    have hfx := congrFun hr (x ∘ unmergeLT q)
    change f ((x ∘ unmergeLT q) ∘ π) = (x ∘ unmergeLT q) r at hfx
    rw [hfactor x hxpq, ← hpre] at hfx
    have hun : unmergeLT q (π i₀) = i₀ := by
      rw [unmergeLT_mergeLT hpq i₀]; simp [hiq]
    simpa [hun] using hfx
  by_cases huv_eq : x u = x v
  · exact hpair huv hiu hiv huv_eq
  · by_cases huw_eq : x u = x w
    · exact hpair (huv.trans hvw) hiu hiw huw_eq
    · have hvw_eq : x v = x w := by
        cases h1 : x u <;> cases h2 : x v <;> cases h3 : x w <;> simp_all
      exact hpair hvw hiv hiw hvw_eq

private lemma idempotent_mem_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C) :
    ∀ n : ℕ, ∀ f ∈ C.ops n, (∀ b : Bool, f (fun _ ↦ b) = b) →
      ∃ i : Fin n, f = fun x ↦ x i := by
  intro n
  induction n with
  | zero => intro f hf; exact (C.notMem_ops_zero f hf).elim
  | succ n ih =>
    cases n with
    | zero =>
      intro f hf hid
      refine ⟨0, bool_fun1_ext fun a ↦ ?_⟩
      have h0 : (![false] : Fin 1 → Bool) = fun _ ↦ false := by ext i; fin_cases i; rfl
      have h1 : (![true] : Fin 1 → Bool) = fun _ ↦ true := by ext i; fin_cases i; rfl
      cases a
      · rw [h0]; exact hid false
      · rw [h1]; exact hid true
    | succ n =>
      cases n with
      | zero =>
        intro f hf hid
        rcases idempotent_binary_mem_of_not_isSchaefer hC hf hid with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      | succ n =>
        cases n with
        | zero => exact fun f hf hid ↦ idempotent_ternary_mem_of_not_isSchaefer hC hf hid
        | succ m =>
          intro f hf hid
          let f0 : Fin (m + 4) := ⟨0, by omega⟩
          let f1 : Fin (m + 4) := ⟨1, by omega⟩
          let f2 : Fin (m + 4) := ⟨2, by omega⟩
          let f3 : Fin (m + 4) := ⟨3, by omega⟩
          have h01lt : f0 < f1 := Fin.mk_lt_mk.mpr (by omega)
          have h23lt : f2 < f3 := Fin.mk_lt_mk.mpr (by omega)
          let g01 := minorOp f (mergeLT f0 f1 h01lt)
          let g23 := minorOp f (mergeLT f2 f3 h23lt)
          rcases ih g01 (C.minorOp_mem hf _) (fun b ↦ by
            change f ((fun _ ↦ b) ∘ _) = b; exact hid b) with ⟨r1, hr1⟩
          rcases ih g23 (C.minorOp_mem hf _) (fun b ↦ by
            change f ((fun _ ↦ b) ∘ _) = b; exact hid b) with ⟨r2, hr2⟩
          have hfactor01 : ∀ x : Fin (m + 4) → Bool, x f0 = x f1 →
              f x = x (unmergeLT f1 r1) := fun x hx ↦ by
            have h1 := congrFun hr1 (x ∘ unmergeLT f1)
            change f ((x ∘ unmergeLT f1) ∘ mergeLT f0 f1 h01lt) = (x ∘ unmergeLT f1) r1 at h1
            have hfac : (x ∘ unmergeLT f1) ∘ mergeLT f0 f1 h01lt = x := by
              ext i; dsimp; rw [unmergeLT_mergeLT h01lt i]
              split_ifs with hi
              · exact hi ▸ hx
              · rfl
            rwa [hfac] at h1
          have hfactor23 : ∀ x : Fin (m + 4) → Bool, x f2 = x f3 →
              f x = x (unmergeLT f3 r2) := fun x hx ↦ by
            have h1 := congrFun hr2 (x ∘ unmergeLT f3)
            change f ((x ∘ unmergeLT f3) ∘ mergeLT f2 f3 h23lt) = (x ∘ unmergeLT f3) r2 at h1
            have hfac : (x ∘ unmergeLT f3) ∘ mergeLT f2 f3 h23lt = x := by
              ext i; dsimp; rw [unmergeLT_mergeLT h23lt i]
              split_ifs with hi
              · exact hi ▸ hx
              · rfl
            rwa [hfac] at h1
          by_cases hr1z : r1.1 ≠ 0
          · let i0 := unmergeLT f1 r1
            have hi0_0 : i0 ≠ f0 := by
              intro h
              have := congrArg (mergeLT f0 f1 h01lt) h
              rw [mergeLT_unmergeLT h01lt r1] at this
              exact hr1z (by simpa [mergeLT, f0, f1] using congrArg Fin.val this)
            have hi0_1 : i0 ≠ f1 := by
              intro h
              have := congrArg (mergeLT f0 f1 h01lt) h
              rw [mergeLT_unmergeLT h01lt r1, ← mergeLT_eq_of_lt h01lt] at this
              exact hr1z (by simpa [mergeLT, f0, f1] using congrArg Fin.val this)
            exact eq_proj_of_mergeLT_unique hf ih hid h01lt hi0_0 hi0_1 hfactor01
          · have hr10 : r1.1 = 0 := not_ne_iff.mp hr1z
            by_cases hr2t : r2.1 ≠ 2
            · let i0 := unmergeLT f3 r2
              have hi0_2 : i0 ≠ f2 := by
                intro h
                have := congrArg (mergeLT f2 f3 h23lt) h
                rw [mergeLT_unmergeLT h23lt r2] at this
                exact hr2t (by simpa [mergeLT, f2, f3] using congrArg Fin.val this)
              have hi0_3 : i0 ≠ f3 := by
                intro h
                have := congrArg (mergeLT f2 f3 h23lt) h
                rw [mergeLT_unmergeLT h23lt r2, ← mergeLT_eq_of_lt h23lt] at this
                exact hr2t (by simpa [mergeLT, f2, f3] using congrArg Fin.val this)
              exact eq_proj_of_mergeLT_unique hf ih hid h23lt hi0_2 hi0_3 hfactor23
            · exfalso
              have hr22 : r2.1 = 2 := not_ne_iff.mp hr2t
              let xbad : Fin (m + 4) → Bool := fun i ↦ decide (i.1 = 0 ∨ i.1 = 1)
              have hx01 : xbad f0 = xbad f1 := rfl
              have hx23 : xbad f2 = xbad f3 := rfl
              have hf1 := hfactor01 xbad hx01
              have hf2 := hfactor23 xbad hx23
              have hu1 : unmergeLT f1 r1 = f0 := by
                ext; simp [unmergeLT, hr10, f0, f1]
              have hu2 : unmergeLT f3 r2 = f2 := by
                ext; simp [unmergeLT, hr22, f2, f3]
              rw [hu1] at hf1
              rw [hu2] at hf2
              have : xbad f0 = xbad f2 := hf1.symm.trans hf2
              simp [xbad, f0, f2] at this

private lemma mem_of_not_isSchaefer {C : Clone Bool} (hC : ¬ IsSchaeferClone C)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.ops n) :
    (∃ i : Fin n, f = fun x ↦ x i) ∨ (∃ i : Fin n, f = fun x ↦ !(x i)) := by
  let u : (Fin 1 → Bool) → Bool := minorOp f (fun _ ↦ (0 : Fin 1))
  have hu : u ∈ C.ops 1 := C.minorOp_mem hf _
  rcases unary_mem_of_not_isSchaefer hC hu with hid | hnot
  · left
    refine idempotent_mem_of_not_isSchaefer hC n f hf fun b ↦ ?_
    exact congrFun hid (fun _ : Fin 1 ↦ b)
  · right
    have hnotMem : notOp ∈ C.ops 1 := hnot ▸ hu
    let g : (Fin n → Bool) → Bool := fun x ↦ notOp (fun _ ↦ f x)
    have hgMem : g ∈ C.ops n := C.comp_mem hnotMem (g := fun _ ↦ f) (fun _ ↦ hf)
    have hgId : ∀ b : Bool, g (fun _ ↦ b) = b := fun b ↦ by
      have h1 := congrFun hnot (fun _ : Fin 1 ↦ b)
      have hb : f (fun _ ↦ b) = !b := by
        change u (fun _ ↦ b) = !b; rw [h1]; rfl
      simp [g, notOp_apply, hb]
    rcases idempotent_mem_of_not_isSchaefer hC n g hgMem hgId with ⟨i, hi⟩
    refine ⟨i, funext fun x ↦ ?_⟩
    have hx := congrFun hi x
    simp only [g, notOp_apply] at hx
    simpa using congrArg Bool.not hx

/-- If `Γ`'s polymorphism clone is not Schaefer-tractable, then `nae3Rel` is invariant under
`polymorphismClone Γ`. -/
theorem nae3Rel_mem_invariantRelations_of_not_isSchaefer
    {Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))} (hΓ : ¬ IsSchaeferTractable Γ) :
    nae3Rel ∈ invariantRelations (polymorphismClone Γ) 3 := by
  intro k f hf
  rcases mem_of_not_isSchaefer hΓ hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact isPolymorphismOf_proj i nae3Rel
  · exact isPolymorphismOf_negProj_nae3Rel i

/-- Post–Schaefer clone reduction: if `Γ` is not Schaefer-tractable, then `nae3Rel` is
primitive-positively definable from `Γ`. -/
theorem isPPDefinable_nae3Rel_of_not_isSchaefer
    {Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))} (hΓ : ¬ IsSchaeferTractable Γ) :
    IsPPDefinable Γ nae3Rel :=
  (mem_invariantRelations_polymorphismClone_iff nae3Rel_nonempty).mp
    (nae3Rel_mem_invariantRelations_of_not_isSchaefer hΓ)

private lemma mem_nae3_apply {f : Fin 3 → Bool} (h : ¬ (f 0 = f 1 ∧ f 1 = f 2)) :
    f ∈ nae3Rel :=
  mem_nae3Rel_iff.mpr h

private lemma fin3_fun_ext_mem {R : Set (Fin 3 → Bool)} {f g : Fin 3 → Bool}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (hg : g ∈ R) : f ∈ R := by
  have heq : f = g := funext fun t ↦ by fin_cases t <;> assumption
  rwa [heq]

/-- `oneInThreeRel` is primitive-positively definable from `nae3Rel` together with the constant
relation `{x : Fin 1 → Bool | x 0 = true}`. -/
theorem isPPDefinable_oneInThreeRel_of_nae3Rel_constTrue
    {Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))}
    (hnae : nae3Rel ∈ Γ 3) (htrue : {x : Fin 1 → Bool | x 0 = true} ∈ Γ 1) :
    IsPPDefinable Γ oneInThreeRel := by
  let ar : Fin 5 → ℕ := fun j ↦ match j with | ⟨4, _⟩ => 1 | _ => 3
  let rel : ∀ j : Fin 5, Set (Fin (ar j) → Bool) := fun j ↦ match j with
    | ⟨0, _⟩ => nae3Rel
    | ⟨1, _⟩ => nae3Rel
    | ⟨2, _⟩ => nae3Rel
    | ⟨3, _⟩ => nae3Rel
    | ⟨4, _⟩ => {x : Fin 1 → Bool | x 0 = true}
  have hmem : ∀ j : Fin 5, rel j ∈ Γ (ar j) := fun j ↦ by
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact hnae
    | 1 => exact hnae
    | 2 => exact hnae
    | 3 => exact hnae
    | 4 => exact htrue
  let args : ∀ j : Fin 5, Fin (ar j) → Fin 3 ⊕ Fin 1 := fun j ↦ match j with
    | ⟨0, _⟩ => ![Sum.inl 0, Sum.inl 1, Sum.inl 2]
    | ⟨1, _⟩ => ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
    | ⟨2, _⟩ => ![Sum.inl 0, Sum.inl 2, Sum.inr 0]
    | ⟨3, _⟩ => ![Sum.inl 1, Sum.inl 2, Sum.inr 0]
    | ⟨4, _⟩ => ![Sum.inr 0]
  refine ⟨1, 5, 0, Fin.elim0, Fin.elim0, ar, rel, hmem, args, fun x ↦ ?_⟩
  constructor
  · intro hx
    refine ⟨fun _ ↦ true, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    rcases mem_oneInThreeRel_iff.mp hx with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    all_goals
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact mem_nae3_apply (by simp [args, h0, h1, h2])
      | 1 => exact mem_nae3_apply (by simp [args, h0, h1])
      | 2 => exact mem_nae3_apply (by simp [args, h0, h2])
      | 3 => exact mem_nae3_apply (by simp [args, h1, h2])
      | 4 => exact rfl
  · rintro ⟨y, _, hrel⟩
    have hy0 : y 0 = true := hrel ⟨4, by decide⟩
    have h0 : ![x 0, x 1, x 2] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨0, by decide⟩)
    have h1 : ![x 0, x 1, y 0] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨1, by decide⟩)
    have h2 : ![x 0, x 2, y 0] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨2, by decide⟩)
    have h3 : ![x 1, x 2, y 0] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨3, by decide⟩)
    simp only [mem_nae3Rel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hy0] at h0 h1 h2 h3
    simp only [mem_oneInThreeRel_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp_all

/-- `threeSATClauseRel` is primitive-positively definable from `nae3Rel` together with the
constant relation `{x : Fin 1 → Bool | x 0 = false}`. -/
theorem isPPDefinable_threeSATClauseRel_of_nae3Rel_constFalse
    {Γ : ∀ r : ℕ, Set (Set (Fin r → Bool))}
    (hnae : nae3Rel ∈ Γ 3) (hfalse : {x : Fin 1 → Bool | x 0 = false} ∈ Γ 1) :
    IsPPDefinable Γ threeSATClauseRel := by
  let ar : Fin 4 → ℕ := fun j ↦ match j with | ⟨3, _⟩ => 1 | _ => 3
  let rel : ∀ j : Fin 4, Set (Fin (ar j) → Bool) := fun j ↦ match j with
    | ⟨0, _⟩ => nae3Rel
    | ⟨1, _⟩ => nae3Rel
    | ⟨2, _⟩ => nae3Rel
    | ⟨3, _⟩ => {x : Fin 1 → Bool | x 0 = false}
  have hmem : ∀ j : Fin 4, rel j ∈ Γ (ar j) := fun j ↦ by
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact hnae
    | 1 => exact hnae
    | 2 => exact hnae
    | 3 => exact hfalse
  let args : ∀ j : Fin 4, Fin (ar j) → Fin 3 ⊕ Fin 3 := fun j ↦ match j with
    | ⟨0, _⟩ => ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
    | ⟨1, _⟩ => ![Sum.inr 0, Sum.inr 1, Sum.inr 1]
    | ⟨2, _⟩ => ![Sum.inr 1, Sum.inl 2, Sum.inr 2]
    | ⟨3, _⟩ => ![Sum.inr 2]
  refine ⟨3, 4, 0, Fin.elim0, Fin.elim0, ar, rel, hmem, args, fun x ↦ ?_⟩
  constructor
  · intro hx
    have h : x 0 = true ∨ x 1 = true ∨ x 2 = true := mem_threeSATClauseRel_iff.mp hx
    by_cases h01 : x 0 = true ∨ x 1 = true
    · refine ⟨![false, true, false], fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact mem_nae3_apply (by simp only [args]; rcases h01 with h | h <;> simp [h])
      | 1 => exact mem_nae3_apply (by simp [args])
      | 2 => exact mem_nae3_apply (by simp [args])
      | 3 => exact rfl
    · have h2 : x 2 = true := by tauto
      have hx0 : x 0 = false := by cases h0 : x 0 <;> simp_all
      refine ⟨![true, false, false], fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact mem_nae3_apply (by simp [args, hx0])
      | 1 => exact mem_nae3_apply (by simp [args])
      | 2 => exact mem_nae3_apply (by simp [args, h2])
      | 3 => exact rfl
  · rintro ⟨y, _, hrel⟩
    have hy2 : y 2 = false := hrel ⟨3, by decide⟩
    have h0 : ![x 0, x 1, y 0] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨0, by decide⟩)
    have h1 : ![y 0, y 1, y 1] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨1, by decide⟩)
    have h2 : ![y 1, x 2, y 2] ∈ nae3Rel :=
      fin3_fun_ext_mem rfl rfl rfl (hrel ⟨2, by decide⟩)
    simp only [mem_nae3Rel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hy2] at h0 h1 h2
    simp only [mem_threeSATClauseRel_iff]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all

end SchaeferBooleanOps

end PaperLib.Computability.SchaeferHolantKernel
