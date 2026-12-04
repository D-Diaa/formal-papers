/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import PaperLib.ModelTheory.FiniteModelTheory.AbelianColors

/-!
# Canonical Ordered-Structure Encoding of Two-Sorted Finite Structures

This module defines the canonical embedding of finite two-sorted relational structures into
`Cslib.Logic.FO.Ordered.Structure`, enabling direct interaction between two-sorted finite model
theory (`PaperLib.FiniteModelTheory`) and descriptive complexity over ordered structures
(`Cslib.Logic.FO.Ordered` and `Cslib.Complexity.P`).

## Main definitions

* `PaperLib.FiniteModelTheory.typedFOLang`: flattens a `TypedSignature` into a relational
  `FirstOrder.Language` where each symbol `r` of arity `(e, k)` has total arity `e + k`.
* `PaperLib.FiniteModelTheory.finStructureToOrdered`: embeds any `FinStructure sig n` (`n ≥ 1`)
  into a canonically ordered `typedFOLang sig`-structure on `Fin (n + 1)`.
* `PaperLib.FiniteModelTheory.Query.toOrderedQuery`: maps a two-sorted `Query sig` to its
  corresponding ordered query in `Cslib.Logic.FO.Ordered.Query (typedFOLang sig)`.

## Main results

* `PaperLib.FiniteModelTheory.nonempty_vocabulary_typedFOLang`: every `TypedSignature` admits a
  finite `Cslib.Logic.Vocabulary` for `typedFOLang sig`.
* `PaperLib.FiniteModelTheory.finStructureToOrdered_injective`: `finStructureToOrdered` is
  injective on `FinStructure sig n` for every `n ≥ 1`.
* `PaperLib.FiniteModelTheory.emptyQuery_definable`: the empty query is definable in every logic
  extension.

## References

* N. Immerman, *Relational Queries Computable in Polynomial Time*, Information and Control
  **68**(1–3), pp. 86–104, 1986.
* M. Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure Theory*,
  Cambridge University Press, 2017.
-/

public section

namespace PaperLib.FiniteModelTheory

/-! ### Ordered-Structure Encoding of Two-Sorted Finite Structures -/

/-- Flattened first-order relational language of a `TypedSignature`: each relation symbol `r` of
arity `(e, k)` becomes a relation symbol of total arity `e + k`. -/
@[expose] def typedFOLang (sig : TypedSignature) : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations m := {r : sig.Rel // (sig.arity r).1 + (sig.arity r).2 = m}

/-- `typedFOLang sig` is purely relational. -/
instance typedFOLang_isRelational (sig : TypedSignature) : (typedFOLang sig).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- Every `TypedSignature` admits a finite `Cslib.Logic.Vocabulary` for `typedFOLang sig`. -/
theorem nonempty_vocabulary_typedFOLang (sig : TypedSignature) :
    Nonempty (Cslib.Logic.Vocabulary (typedFOLang sig)) := by
  let e : sig.Rel ≃ Σ m, (typedFOLang sig).Relations m :=
    { toFun := fun r => ⟨(sig.arity r).1 + (sig.arity r).2, ⟨r, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨r, hr⟩⟩ => by subst hr; rfl }
  exact ⟨⟨Fintype.card sig.Rel, (Fintype.equivFin sig.Rel).symm.trans e⟩⟩

/-- Canonical embedding of a finite `sig`-structure `M` on `Fin n` (`n ≥ 1`) into a canonically
ordered `(typedFOLang sig)`-structure on `Fin (n + 1)` (= `NumSort (Fin n)`). The first `e`
coordinates of each relation are restricted to `< n`, while the remaining `k` coordinates range
over `Fin (n + 1)`. -/
@[expose] def finStructureToOrdered {sig : TypedSignature} {n : ℕ} (hn : 1 ≤ n)
    (M : FinStructure sig n) : Cslib.Logic.FO.Ordered.Structure (typedFOLang sig) where
  size := n + 1
  size_ge_two := by omega
  input :=
    { funMap := fun f => PEmpty.elim f
      RelMap := fun {m} r x =>
        ∃ hlt : ∀ i : Fin (sig.arity r.1).1,
            (x (Fin.cast r.2 (Fin.castAdd (sig.arity r.1).2 i))).val < n,
          ((fun i => ⟨(x (Fin.cast r.2 (Fin.castAdd (sig.arity r.1).2 i))).val, hlt i⟩),
           (fun j => Fin.cast (congrArg (· + 1) (Fintype.card_fin n).symm)
             (x (Fin.cast r.2 (Fin.natAdd (sig.arity r.1).1 j))))) ∈ M r.1 }

/-- Size of `finStructureToOrdered hn M`. -/
@[simp] theorem finStructureToOrdered_size {sig : TypedSignature} {n : ℕ} (hn : 1 ≤ n)
    (M : FinStructure sig n) : (finStructureToOrdered hn M).size = n + 1 := rfl

/-- Relation interpretation of `finStructureToOrdered hn M`. -/
theorem finStructureToOrdered_relMap {sig : TypedSignature} {n : ℕ} (hn : 1 ≤ n)
    (M : FinStructure sig n) {m : ℕ} (r : (typedFOLang sig).Relations m)
    (x : Fin m → Fin (n + 1)) :
    (finStructureToOrdered hn M).input.RelMap r x ↔
      ∃ hlt : ∀ i : Fin (sig.arity r.1).1,
          (x (Fin.cast r.2 (Fin.castAdd (sig.arity r.1).2 i))).val < n,
        ((fun i => ⟨(x (Fin.cast r.2 (Fin.castAdd (sig.arity r.1).2 i))).val, hlt i⟩),
         (fun j => Fin.cast (congrArg (· + 1) (Fintype.card_fin n).symm)
           (x (Fin.cast r.2 (Fin.natAdd (sig.arity r.1).1 j))))) ∈ M r.1 := Iff.rfl

/-- The ordered-structure embedding `finStructureToOrdered` is injective for every `n ≥ 1`. -/
theorem finStructureToOrdered_injective {sig : TypedSignature} {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (finStructureToOrdered (sig := sig) hn) := by
  intro M₁ M₂ hEq
  funext r
  ext ⟨xs, ns⟩
  let x : Fin ((sig.arity r).1 + (sig.arity r).2) → Fin (n + 1) :=
    Fin.append (fun i => (xs i).castSucc)
      (fun j => Fin.cast (congrArg (· + 1) (Fintype.card_fin n)) (ns j))
  have hrel :
      (finStructureToOrdered hn M₁).input.RelMap (⟨r, rfl⟩ : (typedFOLang sig).Relations _) x ↔
      (finStructureToOrdered hn M₂).input.RelMap ⟨r, rfl⟩ x := by
    have haux : ∀ (S₁ S₂ : Cslib.Logic.FO.Ordered.Structure (typedFOLang sig))
        (h₁ : S₁.size = n + 1) (h₂ : S₂.size = n + 1), S₁ = S₂ →
        (S₁.input.RelMap (⟨r, rfl⟩ : (typedFOLang sig).Relations _) (fun k => (x k).cast h₁.symm) ↔
         S₂.input.RelMap ⟨r, rfl⟩ (fun k => (x k).cast h₂.symm)) := by
      rintro S _ h₁ h₂ rfl; rfl
    exact haux _ _ rfl rfl hEq
  have hlt : ∀ i : Fin (sig.arity r).1,
      (x (Fin.cast rfl (Fin.castAdd (sig.arity r).2 i))).val < n := by
    intro i
    simp [x, Fin.append_left]
  have htuple : ((fun i => ⟨(x (Fin.cast rfl (Fin.castAdd (sig.arity r).2 i))).val, hlt i⟩),
      (fun j => Fin.cast (congrArg (· + 1) (Fintype.card_fin n).symm)
        (x (Fin.cast rfl (Fin.natAdd (sig.arity r).1 j))))) = (xs, ns) := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [x, Fin.append_left]
    · simp [x, Fin.append_right]
  have h1 : (xs, ns) ∈ M₁ r ↔
      (finStructureToOrdered hn M₁).input.RelMap ⟨r, rfl⟩ x := by
    simp only [finStructureToOrdered]
    constructor
    · intro hm; exact ⟨hlt, by rwa [htuple]⟩
    · rintro ⟨_, hm⟩; rwa [htuple] at hm
  have h2 : (xs, ns) ∈ M₂ r ↔
      (finStructureToOrdered hn M₂).input.RelMap ⟨r, rfl⟩ x := by
    simp only [finStructureToOrdered]
    constructor
    · intro hm; exact ⟨hlt, by rwa [htuple]⟩
    · rintro ⟨_, hm⟩; rwa [htuple] at hm
  exact h1.trans (hrel.trans h2.symm)

/-- The ordered query associated to a two-sorted query `Q` on structures of size `n ≥ 1`. -/
@[expose] def Query.toOrderedQuery {sig : TypedSignature} (Q : Query sig) :
    Cslib.Logic.FO.Ordered.Query (typedFOLang sig) :=
  {S | ∃ (n : ℕ) (hn : 1 ≤ n) (M : FinStructure sig n),
    S = finStructureToOrdered hn M ∧ M ∈ Q.mem n}

/-- Membership in `Query.toOrderedQuery`. -/
theorem mem_toOrderedQuery {sig : TypedSignature} (Q : Query sig)
    (S : Cslib.Logic.FO.Ordered.Structure (typedFOLang sig)) :
    S ∈ Q.toOrderedQuery ↔ ∃ (n : ℕ) (hn : 1 ≤ n) (M : FinStructure sig n),
      S = finStructureToOrdered hn M ∧ M ∈ Q.mem n := Iff.rfl

/-- The empty query is definable in every logic extension (base non-vacuity check). -/
theorem emptyQuery_definable (sig : TypedSignature) (ext : LogicExt) :
    ext.DefinableQuery (sig := sig) ⟨fun _ => ∅, fun _ => Iff.rfl⟩ :=
  ⟨.falsity, fun _ _ => (Formula.realize_falsity _ _ _ _).symm⟩

end PaperLib.FiniteModelTheory
