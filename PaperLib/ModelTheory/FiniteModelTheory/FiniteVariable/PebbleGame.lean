module

public import PaperLib.ModelTheory.FiniteModelTheory.FiniteVariable.Infinitary

import TauCeti.ModelTheory.Syntax

/-!
# Finite-Variable Pebble Games ($k$-Pebble Back-and-Forth Systems)

This module formalizes $k$-pebble back-and-forth equivalence (`PebbleEquiv`) over arbitrary
relational first-order signatures and arbitrary (including empty) structures across independent
universes. Partial pebble configurations `Fin k → Option M` and `Fin k → Option N` are compared
for partial atomic-type agreement (`SamePebbleAtomicType`, including $0$-ary relation symbols at the
empty board), closed under single-pebble moves (`IsPebbleBFSystem`), and proved sound for both
finitary $FO^k$ equivalence (`PebbleEquiv.finVarEquiv`) and infinitary $L_{\infty\omega}^k$
equivalence (`PebbleEquiv.finVarInfEquiv`). Concrete `Fin 2` vs `Fin 3` complete-graph witnesses
demonstrate `PebbleEquiv Language.graph 2` together with `FinVarDistinguishable Language.graph 3`
and `¬ PebbleEquiv Language.graph 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.FirstOrder.Language.SamePebbleAtomicType`: partial atomic-type agreement of
  `Fin k → Option M` and `Fin k → Option N` (matching defined slots, equalities, and relations of
  all arities), with reflexivity, symmetry, and transitivity.
- `PaperLib.FirstOrder.Language.IsPebbleBFSystem`, `PaperLib.FirstOrder.Language.PebbleEquiv`:
  $k$-pebble back-and-forth systems and equivalence with `PebbleEquiv.refl`, `PebbleEquiv.symm`,
  `PebbleEquiv.trans`, `PebbleEquiv.mono`, and `PaperLib.FirstOrder.Language.Equiv.pebbleEquiv`.
- `PaperLib.FirstOrder.Language.IsPebbleBFSystem.realizeAt_iff`,
  `PaperLib.FirstOrder.Language.PebbleEquiv.finVarInfEquiv`,
  `PaperLib.FirstOrder.Language.PebbleEquiv.finVarEquiv`: soundness of the $k$-pebble game for
  $L_{\infty\omega}^k$ and $FO^k$ across arbitrary (including empty) structures.
- `PaperLib.FirstOrder.Language.pebbleEquiv_two_top_fin_two_fin_three`,
  `PaperLib.FirstOrder.Language.finVarDistinguishable_three_top_fin_two_fin_three`,
  `PaperLib.FirstOrder.Language.not_pebbleEquiv_three_top_fin_two_fin_three`,
  `PaperLib.FirstOrder.Language.exists_pebbleEquiv_separation_fin_two_fin_three`: nontrivial
  `Fin 2` / `Fin 3` complete-graph separation witnesses at `k = 2` vs `k = 3`.

## References

- J. Barwise (1977), *On Moschovakis closure ordinals*, Journal of Symbolic Logic **42**(2),
  292–296, `doi:10.2307/2272133`.
- N. Immerman and D. Kozen (1989), *Definability with bounded number of bound variables*,
  Information and Computation **83**(2), 121–139, `doi:10.1016/0890-5401(89)90055-2`.
- H.-D. Ebbinghaus and J. Flum (1995), *Finite Model Theory*, Springer,
  `doi:10.1007/3-540-28788-4`.
- L. Libkin (2004), *Elements of Finite Model Theory*, Springer,
  `doi:10.1007/978-3-662-07003-1`.
-/

public section

universe u v w w' w'' o

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Partial atomic types for pebble assignments -/

section PartialAtomicType

/-- Two partial pebble assignments `a : Fin k → Option M` and `b : Fin k → Option N` in a
relational language have the same partial atomic type (`SamePebbleAtomicType`) when they place
pebbles on the same variable slots `Fin k`, satisfy the same equalities on placed pebbles, and
satisfy the same relations across all arities (including nullary relations at the empty board). -/
@[expose]
def SamePebbleAtomicType (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}
    (a : Fin k → Option M) (b : Fin k → Option N) : Prop :=
  (∀ i, (a i).isSome ↔ (b i).isSome) ∧
    (∀ i j m₁ m₂ n₁ n₂, a i = some m₁ → a j = some m₂ →
      b i = some n₁ → b j = some n₂ → (m₁ = m₂ ↔ n₁ = n₂)) ∧
    (∀ {l} (R : L.Relations l) (f : Fin l → Fin k) (ms : Fin l → M) (ns : Fin l → N),
      (∀ r, a (f r) = some (ms r)) → (∀ r, b (f r) = some (ns r)) →
      (Structure.RelMap R ms ↔ Structure.RelMap R ns))

variable {L : Language.{u, v}}
variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-- Definitional unfolding of `SamePebbleAtomicType`. -/
theorem samePebbleAtomicType_def (a : Fin k → Option M) (b : Fin k → Option N) :
    SamePebbleAtomicType L a b =
      ((∀ i, (a i).isSome ↔ (b i).isSome) ∧
        (∀ i j m₁ m₂ n₁ n₂, a i = some m₁ → a j = some m₂ →
          b i = some n₁ → b j = some n₂ → (m₁ = m₂ ↔ n₁ = n₂)) ∧
        (∀ {l} (R : L.Relations l) (f : Fin l → Fin k) (ms : Fin l → M) (ns : Fin l → N),
          (∀ r, a (f r) = some (ms r)) → (∀ r, b (f r) = some (ns r)) →
          (Structure.RelMap R ms ↔ Structure.RelMap R ns))) := rfl

/-- Three-clause characterization of `SamePebbleAtomicType`. -/
@[grind =] theorem samePebbleAtomicType_iff (a : Fin k → Option M) (b : Fin k → Option N) :
    SamePebbleAtomicType L a b ↔
      (∀ i, (a i).isSome ↔ (b i).isSome) ∧
        (∀ i j m₁ m₂ n₁ n₂, a i = some m₁ → a j = some m₂ →
          b i = some n₁ → b j = some n₂ → (m₁ = m₂ ↔ n₁ = n₂)) ∧
        (∀ {l} (R : L.Relations l) (f : Fin l → Fin k) (ms : Fin l → M) (ns : Fin l → N),
          (∀ r, a (f r) = some (ms r)) → (∀ r, b (f r) = some (ns r)) →
          (Structure.RelMap R ms ↔ Structure.RelMap R ns)) := Iff.rfl

namespace SamePebbleAtomicType

variable {a : Fin k → Option M} {b : Fin k → Option N} {c : Fin k → Option P}

/-- Placed-slot equivalence extracted from `SamePebbleAtomicType`. -/
theorem isSome_iff (h : SamePebbleAtomicType L a b) (i : Fin k) :
    (a i).isSome ↔ (b i).isSome := h.1 i

/-- Equality agreement extracted from `SamePebbleAtomicType`. -/
theorem eq_iff (h : SamePebbleAtomicType L a b) {i j : Fin k} {m₁ m₂ : M} {n₁ n₂ : N}
    (ha₁ : a i = some m₁) (ha₂ : a j = some m₂) (hb₁ : b i = some n₁) (hb₂ : b j = some n₂) :
    m₁ = m₂ ↔ n₁ = n₂ := h.2.1 i j m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂

/-- Relational agreement extracted from `SamePebbleAtomicType`. -/
theorem rel_iff (h : SamePebbleAtomicType L a b) {l : ℕ} (R : L.Relations l) (f : Fin l → Fin k)
    {ms : Fin l → M} {ns : Fin l → N} (ha : ∀ r, a (f r) = some (ms r))
    (hb : ∀ r, b (f r) = some (ns r)) :
    Structure.RelMap R ms ↔ Structure.RelMap R ns := h.2.2 R f ms ns ha hb

/-- Every partial pebble assignment has the same partial atomic type as itself. -/
@[refl] theorem refl (a : Fin k → Option M) : SamePebbleAtomicType L a a := by
  refine ⟨fun _ ↦ Iff.rfl, fun i j m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
    fun R f ms ns ha hb ↦ ?_⟩
  · have h₁ : m₁ = n₁ := Option.some.inj (ha₁.symm.trans hb₁)
    have h₂ : m₂ = n₂ := Option.some.inj (ha₂.symm.trans hb₂)
    subst h₁ h₂
    rfl
  · have hms : ms = ns := funext fun r ↦ Option.some.inj ((ha r).symm.trans (hb r))
    subst hms
    rfl

/-- `SamePebbleAtomicType` is symmetric across independent structure universes. -/
@[symm] theorem symm (h : SamePebbleAtomicType L a b) : SamePebbleAtomicType L b a :=
  ⟨fun i ↦ (h.isSome_iff i).symm,
    fun _ _ _ _ _ _ hb₁ hb₂ ha₁ ha₂ ↦ (h.eq_iff ha₁ ha₂ hb₁ hb₂).symm,
    fun R f _ _ hb ha ↦ (h.rel_iff R f ha hb).symm⟩

/-- `SamePebbleAtomicType` is transitive across three structures. -/
@[trans] theorem trans (hab : SamePebbleAtomicType L a b) (hbc : SamePebbleAtomicType L b c) :
    SamePebbleAtomicType L a c := by
  refine ⟨fun i ↦ (hab.isSome_iff i).trans (hbc.isSome_iff i), ?_, ?_⟩
  · intro i j m₁ m₂ p₁ p₂ ha₁ ha₂ hc₁ hc₂
    obtain ⟨n₁, hb₁⟩ := Option.isSome_iff_exists.mp ((hab.isSome_iff i).mp (by simp [ha₁]))
    obtain ⟨n₂, hb₂⟩ := Option.isSome_iff_exists.mp ((hab.isSome_iff j).mp (by simp [ha₂]))
    exact (hab.eq_iff ha₁ ha₂ hb₁ hb₂).trans (hbc.eq_iff hb₁ hb₂ hc₁ hc₂)
  · intro l R f ms ps ha hc
    have hnex : ∀ r : Fin l, ∃ n : N, b (f r) = some n := fun r ↦
      Option.isSome_iff_exists.mp ((hab.isSome_iff (f r)).mp (by simp [ha r]))
    let ns : Fin l → N := fun r ↦ Classical.choose (hnex r)
    have hb : ∀ r, b (f r) = some (ns r) := fun r ↦ Classical.choose_spec (hnex r)
    exact (hab.rel_iff R f ha hb).trans (hbc.rel_iff R f hb hc)

end SamePebbleAtomicType

end PartialAtomicType

/-! ### $k$-pebble back-and-forth systems and equivalence -/

section PebbleSystem

/-- A relation `R` between partial `k`-pebble configurations on `M` and `N` is a **$k$-pebble
back-and-forth system** when it starts at the empty board `fun _ ↦ none`, preserves partial atomic
types, and satisfies the one-pebble forth and back extension properties. -/
@[expose]
def IsPebbleBFSystem (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (k : ℕ)
    (R : (Fin k → Option M) → (Fin k → Option N) → Prop) : Prop :=
  R (fun _ ↦ none) (fun _ ↦ none) ∧
    (∀ a b, R a b → SamePebbleAtomicType L a b) ∧
    (∀ a b, R a b → ∀ (i : Fin k) (x : M),
      ∃ y : N, R (Function.update a i (some x)) (Function.update b i (some y))) ∧
    (∀ a b, R a b → ∀ (i : Fin k) (y : N),
      ∃ x : M, R (Function.update a i (some x)) (Function.update b i (some y)))

section IsPebbleBFSystemAPI

variable {L : Language.{u, v}}
variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-- Definitional unfolding of `IsPebbleBFSystem`. -/
theorem isPebbleBFSystem_def (R : (Fin k → Option M) → (Fin k → Option N) → Prop) :
    IsPebbleBFSystem L k R =
      (R (fun _ ↦ none) (fun _ ↦ none) ∧
        (∀ a b, R a b → SamePebbleAtomicType L a b) ∧
        (∀ a b, R a b → ∀ (i : Fin k) (x : M),
          ∃ y : N, R (Function.update a i (some x)) (Function.update b i (some y))) ∧
        (∀ a b, R a b → ∀ (i : Fin k) (y : N),
          ∃ x : M, R (Function.update a i (some x)) (Function.update b i (some y)))) := rfl

/-- Four-clause characterization of `IsPebbleBFSystem`. -/
@[grind =] theorem isPebbleBFSystem_iff
    (R : (Fin k → Option M) → (Fin k → Option N) → Prop) :
    IsPebbleBFSystem L k R ↔
      R (fun _ ↦ none) (fun _ ↦ none) ∧
        (∀ a b, R a b → SamePebbleAtomicType L a b) ∧
        (∀ a b, R a b → ∀ (i : Fin k) (x : M),
          ∃ y : N, R (Function.update a i (some x)) (Function.update b i (some y))) ∧
        (∀ a b, R a b → ∀ (i : Fin k) (y : N),
          ∃ x : M, R (Function.update a i (some x)) (Function.update b i (some y))) := Iff.rfl

namespace IsPebbleBFSystem

variable {R : (Fin k → Option M) → (Fin k → Option N) → Prop}

/-- Initial empty-board membership of a `k`-pebble back-and-forth system. -/
theorem init (hR : IsPebbleBFSystem L k R) : R (fun _ ↦ none) (fun _ ↦ none) := hR.1

/-- Partial atomic-type preservation in a `k`-pebble back-and-forth system. -/
theorem atomic (hR : IsPebbleBFSystem L k R) {a : Fin k → Option M} {b : Fin k → Option N}
    (hab : R a b) : SamePebbleAtomicType L a b := hR.2.1 a b hab

/-- Forth extension property in a `k`-pebble back-and-forth system. -/
theorem forth (hR : IsPebbleBFSystem L k R) {a : Fin k → Option M} {b : Fin k → Option N}
    (hab : R a b) (i : Fin k) (x : M) :
    ∃ y : N, R (Function.update a i (some x)) (Function.update b i (some y)) :=
  hR.2.2.1 a b hab i x

/-- Back extension property in a `k`-pebble back-and-forth system. -/
theorem back (hR : IsPebbleBFSystem L k R) {a : Fin k → Option M} {b : Fin k → Option N}
    (hab : R a b) (i : Fin k) (y : N) :
    ∃ x : M, R (Function.update a i (some x)) (Function.update b i (some y)) :=
  hR.2.2.2 a b hab i y

/-- Flipping a `k`-pebble back-and-forth system yields one in the opposite direction. -/
theorem symm (hR : IsPebbleBFSystem L k R) :
    IsPebbleBFSystem L k (fun b a ↦ R a b) :=
  ⟨hR.init, fun _ _ hab ↦ (hR.atomic hab).symm,
    fun _ _ hab i y ↦ hR.back hab i y, fun _ _ hab i x ↦ hR.forth hab i x⟩

end IsPebbleBFSystem

end IsPebbleBFSystemAPI

/-- Two `L`-structures `M` and `N` are **$k$-pebble equivalent** (`PebbleEquiv L k M N`) when
there exists a $k$-pebble back-and-forth system between them. -/
@[expose]
def PebbleEquiv (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ R : (Fin k → Option M) → (Fin k → Option N) → Prop, IsPebbleBFSystem L k R

/-- Definitional unfolding of `PebbleEquiv`. -/
theorem pebbleEquiv_def {L : Language.{u, v}} (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    PebbleEquiv L k M N =
      ∃ R : (Fin k → Option M) → (Fin k → Option N) → Prop, IsPebbleBFSystem L k R := rfl

/-- Characterization of `PebbleEquiv` as existence of a `k`-pebble back-and-forth system. -/
@[grind =] theorem pebbleEquiv_iff {L : Language.{u, v}} {k : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    PebbleEquiv L k M N ↔
      ∃ R : (Fin k → Option M) → (Fin k → Option N) → Prop, IsPebbleBFSystem L k R := Iff.rfl

section PebbleEquivOps

variable {L : Language.{u, v}}

namespace PebbleEquiv

/-- $k$-pebble equivalence is reflexive. -/
@[refl] theorem refl (k : ℕ) (M : Type w) [L.Structure M] : PebbleEquiv L k M M :=
  ⟨fun a b ↦ a = b, rfl, fun _ _ h ↦ h ▸ SamePebbleAtomicType.refl _,
    fun _ _ h _ x ↦ ⟨x, h ▸ rfl⟩, fun _ _ h _ y ↦ ⟨y, h ▸ rfl⟩⟩

section Ops

variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-- $k$-pebble equivalence is symmetric across universes. -/
@[symm] theorem symm (h : PebbleEquiv L k M N) : PebbleEquiv L k N M :=
  let ⟨R, hR⟩ := h
  ⟨fun b a ↦ R a b, hR.symm⟩

/-- $k$-pebble equivalence is transitive across three universes. -/
@[trans] theorem trans (h₁ : PebbleEquiv L k M N) (h₂ : PebbleEquiv L k N P) :
    PebbleEquiv L k M P := by
  rcases h₁ with ⟨R₁, hR₁⟩
  rcases h₂ with ⟨R₂, hR₂⟩
  refine ⟨fun a c ↦ ∃ b, R₁ a b ∧ R₂ b c, ⟨fun _ ↦ none, hR₁.init, hR₂.init⟩, ?_, ?_, ?_⟩
  · rintro a c ⟨b, hab, hbc⟩
    exact (hR₁.atomic hab).trans (hR₂.atomic hbc)
  · rintro a c ⟨b, hab, hbc⟩ i x
    obtain ⟨y, hy⟩ := hR₁.forth hab i x
    obtain ⟨z, hz⟩ := hR₂.forth hbc i y
    exact ⟨z, Function.update b i (some y), hy, hz⟩
  · rintro a c ⟨b, hab, hbc⟩ i z
    obtain ⟨y, hy⟩ := hR₂.back hbc i z
    obtain ⟨x, hx⟩ := hR₁.back hab i y
    exact ⟨x, Function.update b i (some y), hx, hy⟩

private def padNone {α : Type*} {m n : ℕ} (a : Fin m → Option α) : Fin n → Option α :=
  fun j ↦ if hj : (j : ℕ) < m then a ⟨j, hj⟩ else none

private lemma padNone_none {α : Type*} {m n : ℕ} :
    padNone (α := α) (m := m) (n := n) (fun _ ↦ none) = fun _ ↦ none := by
  funext j
  dsimp [padNone]
  split_ifs <;> rfl

private lemma padNone_castLE {α : Type*} {m n : ℕ} (h : m ≤ n) (a : Fin m → Option α)
    (i : Fin m) : padNone (n := n) a (Fin.castLE h i) = a i := by
  simp [padNone, i.isLt]

private lemma padNone_update {α : Type*} {m n : ℕ} (h : m ≤ n) (a : Fin m → Option α)
    (i : Fin m) (x : Option α) :
    padNone (n := n) (Function.update a i x) =
      Function.update (padNone (n := n) a) (Fin.castLE h i) x := by
  funext j
  by_cases hj : j = Fin.castLE h i
  · subst hj
    simp [padNone, i.isLt]
  · simp only [Function.update_of_ne hj, padNone]
    split_ifs with hlt
    · have hne : (⟨j, hlt⟩ : Fin m) ≠ i := fun heq ↦
        hj (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [hne]
    · rfl

/-- $k$-pebble equivalence is downward monotone in the number of pebbles. -/
theorem mono {m n : ℕ} (h : m ≤ n) (hEquiv : PebbleEquiv L n M N) : PebbleEquiv L m M N := by
  rcases hEquiv with ⟨R, hR⟩
  refine ⟨fun a b ↦ R (padNone a) (padNone b), ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [padNone_none, padNone_none]
    exact hR.init
  · intro a b hab
    have hsat := hR.atomic hab
    refine ⟨fun i ↦ ?_, fun i j m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R' f ms ns ha hb ↦ ?_⟩
    · simpa only [padNone_castLE h] using hsat.isSome_iff (Fin.castLE h i)
    · rw [← padNone_castLE h a i] at ha₁
      rw [← padNone_castLE h a j] at ha₂
      rw [← padNone_castLE h b i] at hb₁
      rw [← padNone_castLE h b j] at hb₂
      exact hsat.eq_iff ha₁ ha₂ hb₁ hb₂
    · exact hsat.rel_iff R' (Fin.castLE h ∘ f)
        (fun r ↦ by simp [padNone_castLE h, ha r])
        (fun r ↦ by simp [padNone_castLE h, hb r])
  · intro a b hab i x
    obtain ⟨y, hy⟩ := hR.forth hab (Fin.castLE h i) x
    refine ⟨y, ?_⟩
    dsimp only
    rwa [padNone_update h, padNone_update h]
  · intro a b hab i y
    obtain ⟨x, hx⟩ := hR.back hab (Fin.castLE h i) y
    refine ⟨x, ?_⟩
    dsimp only
    rwa [padNone_update h, padNone_update h]

end Ops

end PebbleEquiv

/-- Isomorphic structures are `k`-pebble equivalent for every `k`. -/
theorem Equiv.pebbleEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (k : ℕ) : PebbleEquiv L k M N := by
  refine ⟨fun a b ↦ b = fun i ↦ (a i).map e, rfl, ?_, ?_, ?_⟩
  · rintro a _ rfl
    refine ⟨fun i ↦ by simp, fun i j m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R f ms ns ha hb ↦ ?_⟩
    · dsimp only at hb₁ hb₂
      rw [ha₁, Option.map_some, Option.some.injEq] at hb₁
      rw [ha₂, Option.map_some, Option.some.injEq] at hb₂
      subst hb₁ hb₂
      exact e.injective.eq_iff.symm
    · have hns : ns = e ∘ ms := funext fun r ↦ by
        have hbr := hb r
        dsimp only at hbr
        rw [ha r, Option.map_some, Option.some.injEq] at hbr
        exact hbr.symm
      subst hns
      exact (e.map_rel R ms).symm
  · rintro a _ rfl i x
    refine ⟨e x, ?_⟩
    funext j
    by_cases hj : j = i <;> simp [hj]
  · rintro a _ rfl i y
    refine ⟨e.symm y, ?_⟩
    funext j
    by_cases hj : j = i <;> simp [hj]

end PebbleEquivOps

end PebbleSystem

/-! ### Soundness of the $k$-pebble game for $L_{\infty\omega}^k$ and $FO^k$ -/

section Soundness

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}

/-- **Soundness invariant for partial pebble evaluation**: pairs in a `k`-pebble back-and-forth
system satisfy the exact same `FinVarInfFormula L ι k` formulas whose free variables are all
currently pebbled. -/
theorem IsPebbleBFSystem.realizeAt_iff {R : (Fin k → Option M) → (Fin k → Option N) → Prop}
    (hR : IsPebbleBFSystem L k R) {ι : Type o} (φ : FinVarInfFormula L ι k)
    {a : Fin k → Option M} {b : Fin k → Option N} (hab : R a b)
    (hc : ∀ i ∈ φ.freeVarSet, (a i).isSome) :
    φ.RealizeAt a ↔ φ.RealizeAt b := by
  induction φ generalizing a b with
  | falsum => simp
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := Term.exists_eq_var_of_isRelational t₁
    obtain ⟨j, rfl⟩ := Term.exists_eq_var_of_isRelational t₂
    have hsat := hR.atomic hab
    have hai : (a i).isSome := hc i (by simp)
    have haj : (a j).isSome := hc j (by simp)
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp hai
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp haj
    obtain ⟨n₁, hn₁⟩ := Option.isSome_iff_exists.mp ((hsat.isSome_iff i).mp hai)
    obtain ⟨n₂, hn₂⟩ := Option.isSome_iff_exists.mp ((hsat.isSome_iff j).mp haj)
    simp only [FinVarInfFormula.realizeAt_equal, Term.evalOption_var, hm₁, hm₂, hn₁, hn₂,
      Option.some.injEq]
    constructor
    · rintro ⟨m₁', m₂', rfl, rfl, rfl⟩
      exact ⟨n₁, n₂, rfl, rfl, (hsat.eq_iff hm₁ hm₂ hn₁ hn₂).mp rfl⟩
    · rintro ⟨n₁', n₂', rfl, rfl, rfl⟩
      exact ⟨m₁, m₂, rfl, rfl, (hsat.eq_iff hm₁ hm₂ hn₁ hn₂).mpr rfl⟩
  | rel R' ts =>
    rename_i l
    choose f hf using fun r : Fin l ↦ Term.exists_eq_var_of_isRelational (ts r)
    have hts : ts = fun r ↦ Term.var (f r) := funext hf
    subst hts
    have hsat := hR.atomic hab
    have haex : ∀ r : Fin l, ∃ m : M, a (f r) = some m := fun r ↦
      Option.isSome_iff_exists.mp (hc (f r) (by simp))
    have hbex : ∀ r : Fin l, ∃ n : N, b (f r) = some n := fun r ↦
      Option.isSome_iff_exists.mp ((hsat.isSome_iff (f r)).mp (hc (f r) (by simp)))
    let ms : Fin l → M := fun r ↦ Classical.choose (haex r)
    let ns : Fin l → N := fun r ↦ Classical.choose (hbex r)
    have hms : ∀ r, a (f r) = some (ms r) := fun r ↦ Classical.choose_spec (haex r)
    have hns : ∀ r, b (f r) = some (ns r) := fun r ↦ Classical.choose_spec (hbex r)
    simp only [FinVarInfFormula.realizeAt_rel, Term.evalOption_var]
    constructor
    · rintro ⟨ms', hms', hrel⟩
      have heq : ms = ms' := funext fun r ↦ Option.some.inj ((hms r).symm.trans (hms' r))
      subst heq
      exact ⟨ns, hns, (hsat.rel_iff R' f hms hns).mp hrel⟩
    · rintro ⟨ns', hns', hrel⟩
      have heq : ns = ns' := funext fun r ↦ Option.some.inj ((hns r).symm.trans (hns' r))
      subst heq
      exact ⟨ms, hms, (hsat.rel_iff R' f hms hns).mpr hrel⟩
  | imp φ ψ ihφ ihψ =>
    simp only [FinVarInfFormula.realizeAt_imp]
    exact imp_congr
      (ihφ hab fun i hi ↦ hc i (Set.mem_union_left _ hi))
      (ihψ hab fun i hi ↦ hc i (Set.mem_union_right _ hi))
  | all i φ ih =>
    simp only [FinVarInfFormula.realizeAt_all]
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := hR.back hab i y
      refine (ih hx fun j hj ↦ ?_).mp (h x)
      by_cases hji : j = i
      · simp [hji]
      · simp only [Function.update_of_ne hji]
        exact hc j ⟨hj, hji⟩
    · intro h x
      obtain ⟨y, hy⟩ := hR.forth hab i x
      refine (ih hy fun j hj ↦ ?_).mpr (h y)
      by_cases hji : j = i
      · simp [hji]
      · simp only [Function.update_of_ne hji]
        exact hc j ⟨hj, hji⟩
  | iSup φs ih =>
    simp only [FinVarInfFormula.realizeAt_iSup]
    exact exists_congr fun idx ↦ ih idx hab fun i hi ↦ hc i (Set.mem_iUnion.mpr ⟨idx, hi⟩)
  | iInf φs ih =>
    simp only [FinVarInfFormula.realizeAt_iInf]
    exact forall_congr' fun idx ↦ ih idx hab fun i hi ↦ hc i (Set.mem_iUnion.mpr ⟨idx, hi⟩)

/-- **$k$-pebble soundness for $L_{\infty\omega}^k$**: $k$-pebble equivalent relational structures
satisfy the same infinitary $k$-variable sentences over every branching carrier `ι` (including on
empty structures). -/
theorem PebbleEquiv.finVarInfEquiv (h : PebbleEquiv L k M N) (ι : Type o) :
    FinVarInfEquiv L ι k M N := by
  rcases h with ⟨R, hR⟩
  intro φ
  rw [FinVarInfSentence.realize_iff_realizeAt_none φ M,
    FinVarInfSentence.realize_iff_realizeAt_none φ N]
  exact hR.realizeAt_iff φ.1 hR.init fun i hi ↦ by simp [φ.2] at hi

/-- **$k$-pebble soundness for $FO^k$**: $k$-pebble equivalent relational structures are
`FO^k`-equivalent (including empty structures). -/
theorem PebbleEquiv.finVarEquiv (h : PebbleEquiv L k M N) : FinVarEquiv L k M N :=
  (h.finVarInfEquiv Empty).finVarEquiv

end Soundness

/-! ### Nontrivial `Fin 2` / `Fin 3` witnesses for `PebbleEquiv` -/

section NontrivialWitnesses

private lemma other_fin_two (i : Fin 2) : ∃ j : Fin 2, j ≠ i ∧ ∀ k : Fin 2, k ≠ i → k = j := by
  match i with
  | 0 => exact ⟨1, by decide, fun k hk ↦ by match k with | 0 => exact absurd rfl hk | 1 => rfl⟩
  | 1 => exact ⟨0, by decide, fun k hk ↦ by match k with | 0 => rfl | 1 => exact absurd rfl hk⟩

private lemma pebble_top_fin_two_fin_three_step {V₁ V₂ : Type} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (hG₁ : ∀ x y : V₁, G₁.Adj x y ↔ x ≠ y)
    (hG₂ : ∀ x y : V₂, G₂.Adj x y ↔ x ≠ y) (hcard : Nonempty V₂ ∧ ∀ w : V₂, ∃ z' : V₂, z' ≠ w)
    {a : Fin 2 → Option V₁} {b : Fin 2 → Option V₂}
    (hab : @SamePebbleAtomicType Language.graph V₁ V₂ G₁.structure G₂.structure 2 a b)
    (i : Fin 2) (x : V₁) :
    ∃ y : V₂, @SamePebbleAtomicType Language.graph V₁ V₂ G₁.structure G₂.structure 2
      (Function.update a i (some x)) (Function.update b i (some y)) := by
  let _ := G₁.structure
  let _ := G₂.structure
  obtain ⟨j, hji, hjuniq⟩ := other_fin_two i
  rcases hbj : b j with _ | n
  · obtain ⟨⟨y⟩, _⟩ := hcard
    refine ⟨y, fun p ↦ ?_, fun p q m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R f ms ns ha hb ↦ ?_⟩
    · by_cases hpi : p = i
      · subst hpi; simp
      · have hpj : p = j := hjuniq p hpi
        rw [hpj, Function.update_of_ne hji, Function.update_of_ne hji]
        exact hab.isSome_iff j
    · have hpi : p = i := by
        by_contra hne
        have hpj : p = j := hjuniq p hne
        rw [hpj, Function.update_of_ne hji, hbj] at hb₁
        cases hb₁
      have hqi : q = i := by
        by_contra hne
        have hqj : q = j := hjuniq q hne
        rw [hqj, Function.update_of_ne hji, hbj] at hb₂
        cases hb₂
      subst hpi hqi
      simp only [Function.update_self, Option.some.injEq] at ha₁ ha₂ hb₁ hb₂
      subst ha₁ ha₂ hb₁ hb₂
      simp
    · cases R with
      | adj =>
        have hf0 : f 0 = i := by
          by_contra hne
          have h0j : f 0 = j := hjuniq (f 0) hne
          have hb0 := hb 0
          rw [h0j, Function.update_of_ne hji, hbj] at hb0
          cases hb0
        have hf1 : f 1 = i := by
          by_contra hne
          have h1j : f 1 = j := hjuniq (f 1) hne
          have hb1 := hb 1
          rw [h1j, Function.update_of_ne hji, hbj] at hb1
          cases hb1
        have ha0 := ha 0; have ha1 := ha 1; have hb0 := hb 0; have hb1 := hb 1
        simp only [hf0, hf1, Function.update_self, Option.some.injEq] at ha0 ha1 hb0 hb1
        change G₁.Adj (ms 0) (ms 1) ↔ G₂.Adj (ns 0) (ns 1)
        rw [← ha0, ← ha1, ← hb0, ← hb1]
        simp
  · obtain ⟨m, ham⟩ := Option.isSome_iff_exists.mp ((hab.isSome_iff j).mpr (by simp [hbj]))
    have hy_ex : ∃ y : V₂, (x = m → y = n) ∧ (x ≠ m → y ≠ n) := by
      by_cases hxm : x = m
      · exact ⟨n, fun _ ↦ rfl, fun h ↦ absurd hxm h⟩
      · obtain ⟨_, hz'⟩ := hcard
        obtain ⟨y, hy⟩ := hz' n
        exact ⟨y, fun h ↦ absurd h hxm, fun _ ↦ hy⟩
    obtain ⟨y, hy_eq, hy_ne⟩ := hy_ex
    refine ⟨y, fun p ↦ ?_, fun p q m₁ m₂ n₁ n₂ ha₁ ha₂ hb₁ hb₂ ↦ ?_,
      fun R f ms ns ha hb ↦ ?_⟩
    · by_cases hpi : p = i
      · subst hpi; simp
      · have hpj : p = j := hjuniq p hpi
        rw [hpj, Function.update_of_ne hji, Function.update_of_ne hji, ham, hbj]
        simp
    · have hpair : ∀ {p : Fin 2} {m₀ : V₁} {n₀ : V₂},
          Function.update a i (some x) p = some m₀ →
          Function.update b i (some y) p = some n₀ →
          (p = i ∧ m₀ = x ∧ n₀ = y) ∨ (p = j ∧ m₀ = m ∧ n₀ = n) := by
        intro p m₀ n₀ hpa hpb
        by_cases hpi : p = i
        · subst hpi
          simp only [Function.update_self, Option.some.injEq] at hpa hpb
          exact Or.inl ⟨rfl, hpa.symm, hpb.symm⟩
        · have hpj : p = j := hjuniq p hpi
          rw [hpj, Function.update_of_ne hji, ham, Option.some.injEq] at hpa
          rw [hpj, Function.update_of_ne hji, hbj, Option.some.injEq] at hpb
          exact Or.inr ⟨hpj, hpa.symm, hpb.symm⟩
      rcases hpair ha₁ hb₁ with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        rcases hpair ha₂ hb₂ with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · simp
      · constructor <;> intro h'
        · exact hy_eq h'
        · by_contra hne
          exact hy_ne hne h'
      · constructor <;> intro h'
        · exact (hy_eq h'.symm).symm
        · by_contra hne
          exact hy_ne (fun heq ↦ hne heq.symm) h'.symm
      · simp
    · cases R with
      | adj =>
        change G₁.Adj (ms 0) (ms 1) ↔ G₂.Adj (ns 0) (ns 1)
        rw [hG₁, hG₂]
        have heq01 : ms 0 = ms 1 ↔ ns 0 = ns 1 := by
          have ha0 := ha 0; have ha1 := ha 1; have hb0 := hb 0; have hb1 := hb 1
          by_cases hf0 : f 0 = i <;> by_cases hf1 : f 1 = i
          · simp only [hf0, hf1, Function.update_self, Option.some.injEq] at ha0 ha1 hb0 hb1
            rw [← ha0, ← ha1, ← hb0, ← hb1]
            simp
          · have h1j := hjuniq (f 1) hf1
            simp only [hf0, h1j, Function.update_self, Function.update_of_ne hji, ham, hbj,
              Option.some.injEq] at ha0 ha1 hb0 hb1
            rw [← ha0, ← ha1, ← hb0, ← hb1]
            exact ⟨hy_eq, fun h' ↦ by_contra fun hne ↦ hy_ne hne h'⟩
          · have h0j := hjuniq (f 0) hf0
            simp only [h0j, hf1, Function.update_self, Function.update_of_ne hji, ham, hbj,
              Option.some.injEq] at ha0 ha1 hb0 hb1
            rw [← ha0, ← ha1, ← hb0, ← hb1]
            exact ⟨fun h' ↦ (hy_eq h'.symm).symm,
              fun h' ↦ by_contra fun hne ↦ hy_ne (fun heq ↦ hne heq.symm) h'.symm⟩
          · have h0j := hjuniq (f 0) hf0
            have h1j := hjuniq (f 1) hf1
            simp only [h0j, h1j, Function.update_of_ne hji, ham, hbj, Option.some.injEq]
              at ha0 ha1 hb0 hb1
            rw [← ha0, ← ha1, ← hb0, ← hb1]
            simp
        exact not_congr heq01

/-- Positive nontrivial witness: under `Language.graph`, the complete graphs `K₂` on `Fin 2` and
`K₃` on `Fin 3` are `2`-pebble equivalent. -/
theorem pebbleEquiv_two_top_fin_two_fin_three :
    @PebbleEquiv Language.graph 2 (Fin 2) (Fin 3)
      (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure := by
  let S2 := (⊤ : SimpleGraph (Fin 2)).structure
  let S3 := (⊤ : SimpleGraph (Fin 3)).structure
  refine ⟨@SamePebbleAtomicType Language.graph (Fin 2) (Fin 3) S2 S3 2,
    ⟨fun _ ↦ Iff.rfl, fun _ _ _ _ _ _ h ↦ by simp at h, fun R _ _ _ ha _ ↦ by
      cases R with | adj => simp at ha⟩,
    fun _ _ hab ↦ hab, ?_, ?_⟩
  · intro a b hab i x
    exact pebble_top_fin_two_fin_three_step (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      ⟨⟨0⟩, fun w ↦ if hw : w = 0 then ⟨1, by rw [hw]; decide⟩ else ⟨0, fun h ↦ hw h.symm⟩⟩
      hab i x
  · intro a b hab i y
    obtain ⟨x, hx⟩ := pebble_top_fin_two_fin_three_step (⊤ : SimpleGraph (Fin 3))
      (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      ⟨⟨0⟩, fun w ↦ if hw : w = 0 then ⟨1, by rw [hw]; decide⟩ else ⟨0, fun h ↦ hw h.symm⟩⟩
      (@SamePebbleAtomicType.symm Language.graph (Fin 2) (Fin 3) S2 S3 2 a b hab) i y
    exact ⟨x, @SamePebbleAtomicType.symm Language.graph (Fin 3) (Fin 2) S3 S2 2 _ _ hx⟩

/-- Under `Language.graph`, `K₂` and `K₃` are `FO^3`-distinguishable via the triangle sentence
$\exists x_0 \exists x_1 \exists x_2\, (\mathrm{adj}(x_0, x_1) \land \mathrm{adj}(x_1, x_2) \land
\mathrm{adj}(x_2, x_0))$. -/
theorem finVarDistinguishable_three_top_fin_two_fin_three :
    @FinVarDistinguishable Language.graph 3 (Fin 2) (Fin 3)
      (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure := by
  let triBody : FinVarFormula Language.graph 3 :=
    FinVarFormula.rel Language.adj ![.var 0, .var 1] ⊓
      FinVarFormula.rel Language.adj ![.var 1, .var 2] ⊓
      FinVarFormula.rel Language.adj ![.var 2, .var 0]
  let triSentence : FinVarSentence Language.graph 3 :=
    ⟨(FinVarFormula.ex 0 (FinVarFormula.ex 1 (FinVarFormula.ex 2 triBody))).not, by
      ext x
      match x with
      | 0 | 1 | 2 => simp [triBody]⟩
  refine ⟨triSentence, ?_, ?_⟩
  · rw [(@FinVarSentence.realize_iff_formula Language.graph 3 triSentence (Fin 2)
        (⊤ : SimpleGraph (Fin 2)).structure (fun _ ↦ 0))]
    let _ := (⊤ : SimpleGraph (Fin 2)).structure
    simp only [triSentence, triBody, FinVarFormula.realize_not, FinVarFormula.realize_ex,
      FinVarFormula.realize_inf, FinVarFormula.realize_rel]
    rintro ⟨x₀, x₁, x₂, ⟨h01, h12⟩, h20⟩
    change (⊤ : SimpleGraph (Fin 2)).Adj _ _ at h01 h12 h20
    simp only [SimpleGraph.top_adj, ne_eq] at h01 h12 h20
    exact (by decide : ∀ a b c : Fin 2, ¬ ((a ≠ b ∧ b ≠ c) ∧ c ≠ a)) x₀ x₁ x₂
      ⟨⟨by simpa using h01, by simpa using h12⟩, by simpa using h20⟩
  · rw [(@FinVarSentence.realize_iff_formula Language.graph 3 triSentence (Fin 3)
        (⊤ : SimpleGraph (Fin 3)).structure (fun _ ↦ 0))]
    let _ := (⊤ : SimpleGraph (Fin 3)).structure
    simp only [triSentence, triBody, FinVarFormula.realize_not, FinVarFormula.realize_ex,
      FinVarFormula.realize_inf, FinVarFormula.realize_rel, not_not]
    refine ⟨0, 1, 2, ⟨?_, ?_⟩, ?_⟩ <;> change (⊤ : SimpleGraph (Fin 3)).Adj _ _ <;> decide

/-- Negative nontrivial witness: `K₂` and `K₃` fail `3`-pebble equivalence under `Language.graph`.
-/
theorem not_pebbleEquiv_three_top_fin_two_fin_three :
    ¬ @PebbleEquiv Language.graph 3 (Fin 2) (Fin 3)
      (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure := by
  intro hpeb
  have hfin := @PebbleEquiv.finVarEquiv Language.graph _ (Fin 2) (Fin 3)
    (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure 3 hpeb
  exact (@not_finVarDistinguishable_iff_finVarEquiv Language.graph 3 (Fin 2) (Fin 3)
    (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure).mpr hfin
    finVarDistinguishable_three_top_fin_two_fin_three

/-- Nontrivial `Fin 2` / `Fin 3` separation witness for pebble equivalence: `K₂` and `K₃` are
`2`-pebble equivalent (hence `FO^2`- and `L_{∞ω}^2`-equivalent), yet `FO^3`-distinguishable and not
`3`-pebble equivalent. -/
theorem exists_pebbleEquiv_separation_fin_two_fin_three :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧
      @PebbleEquiv Language.graph 2 (Fin 2) (Fin 3)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure ∧
      @FinVarEquiv Language.graph 2 (Fin 2) (Fin 3)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure ∧
      @FinVarInfEquiv Language.graph Empty 2 (Fin 2) (Fin 3)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure ∧
      @FinVarDistinguishable Language.graph 3 (Fin 2) (Fin 3)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure ∧
      ¬ @PebbleEquiv Language.graph 3 (Fin 2) (Fin 3)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure :=
  ⟨inferInstance, inferInstance, pebbleEquiv_two_top_fin_two_fin_three,
    (@PebbleEquiv.finVarEquiv Language.graph _ (Fin 2) (Fin 3)
      (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure 2
      pebbleEquiv_two_top_fin_two_fin_three),
    (@PebbleEquiv.finVarInfEquiv Language.graph _ (Fin 2) (Fin 3)
      (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 3)).structure 2
      pebbleEquiv_two_top_fin_two_fin_three Empty),
    finVarDistinguishable_three_top_fin_two_fin_three,
    not_pebbleEquiv_three_top_fin_two_fin_three⟩

end NontrivialWitnesses

end PaperLib.FirstOrder.Language
