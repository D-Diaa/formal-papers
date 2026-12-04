/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TermRewriting.AbstractRewriting
public import Mathlib.Logic.Relation

/-!
# Commutation, Hindley–Rosen Lattice Joins, and Postponement Extensions

This module extends `PaperLib.Computability.TermRewriting.AbstractRewriting` in
`namespace Relation`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with:

1. **Semi-commutation and strip equivalence**: single-step/multi-step semi-commutation
   (`Relation.IsSemiCommuting`), its equivalence with `Relation.Commutes`
   (`Relation.strip_commutation`, `Relation.commutes_iff_isSemiCommuting`), and symmetry
   (`Relation.commutes_symm`).
2. **Lattice-join Hindley–Rosen API**: `⊔`-join packaging (`Relation.Commutes.sup_right`,
   `Relation.Commutes.sup_left`, `Relation.Commutes.sup`,
   `Relation.isConfluent_sup_of_isConfluent_of_commutes`) over `Relation.commutes_union_left`,
   `Relation.commutes_union_right`, and `Relation.hindley_rosen`.
3. **Local postponement**: the bundled predicate `Relation.IsLocallyPostponing` and `⊔`/disjunction
   factorization (`Relation.relPostpone_of_isLocallyPostponing`,
   `Relation.relPostpone_or_of_isLocallyPostponing`) derived from
   `Relation.postponement_reflTransGen`.
4. **Invariant subtype restrictions**: transferring reflexive-transitive closure, commutation,
   strong commutation, and confluence between invariant subsets `S : Set α` and the ambient type.

## Main definitions

* `Relation.IsSemiCommuting`: single-step `r₁` vs. multi-step `r₂` semi-commutation predicate.
* `Relation.IsLocallyPostponing`: Hindley's local postponement predicate for a pair `(r₁, r₂)`.

## Main results

* `Relation.commutes_symm`, `Relation.strip_commutation`, `Relation.Commutes.isSemiCommuting`,
  `Relation.commutes_iff_isSemiCommuting`: symmetry and strip equivalence for `Relation.Commutes`.
* `Relation.Commutes.sup_right`, `Relation.Commutes.sup_left`, `Relation.Commutes.sup`,
  `Relation.isConfluent_sup_of_isConfluent_of_commutes`: lattice-join Hindley–Rosen theorems.
* `Relation.relPostpone_of_isLocallyPostponing`, `Relation.relPostpone_or_of_isLocallyPostponing`:
  strong postponement factorization for `r₁ ⊔ r₂` and disjunctions.
* `Relation.reflTransGen_subtype_iff`, `Relation.commutes_subtype_of`,
  `Relation.stronglyCommutes_subtype_of`, `Relation.isConfluent_of_confluent_subtype`:
  invariant subset restriction principles.
* `Relation.exists_stronglyCommutes_and_confluent_sup`,
  `Relation.exists_isLocallyPostponing_fin3`,
  `Relation.exists_weaklyCommuting_not_commutes_fin4`,
  `Relation.exists_commutes_not_sup_subset_comp_fin3`: finite examples and sharpness
  counterexamples.

## References

* B. K. Rosen, *Tree-manipulating systems and Church–Rosser theorems*, *J. ACM* 20 (1973),
  160–187, doi:10.1145/321738.321750, Zbl 0267.68013.
* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, Studies in Logic and the
  Foundations of Mathematics 103, revised ed., North-Holland, Amsterdam (1984),
  ISBN 0-444-87508-5, Zbl 0551.03007.
* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998),
  ISBN 978-0-521-45520-6, Zbl 0948.68098.
* Terese (M. Bezem, J. W. Klop, and R. de Vrijer, eds.), *Term Rewriting Systems*, Cambridge
  Tracts in Theoretical Computer Science 55, Cambridge University Press (2003),
  ISBN 0-521-39115-6, Zbl 1030.68053.
* J. R. Hindley and J. P. Seldin, *Lambda-Calculus and Combinators: An Introduction*, Cambridge
  University Press (2008), ISBN 978-0-521-89885-0, Zbl 1149.03016.

## Tags

abstract rewriting, commutation, semi-commutation, Hindley–Rosen lemma, postponement, confluence
-/

public section

namespace Relation

universe u

/-! ### Semi-commutation and strip equivalence -/

section

variable {α : Type u}

/-- Symmetry equivalence for `Relation.Commutes`. -/
theorem commutes_symm {r₁ r₂ : α → α → Prop} : Commutes r₁ r₂ ↔ Commutes r₂ r₁ :=
  ⟨Commutes.symm, Commutes.symm⟩

/-- Semi-commutation: every one-step `r₁`-reduct `b` and multi-step `r₂`-reduct `c` of a common
element `a` meet at some `d` with `ReflTransGen r₂ b d` and `ReflTransGen r₁ c d`. -/
def IsSemiCommuting (r₁ r₂ : α → α → Prop) : Prop :=
  ∀ a b c, r₁ a b → ReflTransGen r₂ a c → ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d

/-- Definitional expansion of `Relation.IsSemiCommuting`. -/
theorem isSemiCommuting_def (r₁ r₂ : α → α → Prop) :
    IsSemiCommuting r₁ r₂ =
      (∀ a b c, r₁ a b → ReflTransGen r₂ a c →
        ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d) := by rfl

/-- Characterization of `Relation.IsSemiCommuting`. -/
@[simp, grind =]
theorem isSemiCommuting_iff {r₁ r₂ : α → α → Prop} :
    IsSemiCommuting r₁ r₂ ↔
      ∀ a b c, r₁ a b → ReflTransGen r₂ a c →
        ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d := by rfl

/-- Strip lemma for commutation: every semi-commuting pair of relations commutes. -/
theorem strip_commutation {r₁ r₂ : α → α → Prop} (h : IsSemiCommuting r₁ r₂) :
    Commutes r₁ r₂ := by
  rw [commutes_iff]
  intro a b c hab
  induction hab generalizing c with
  | refl => exact fun hac ↦ ⟨c, hac, .refl⟩
  | tail _ hbb' ih =>
    intro hac
    rcases ih c hac with ⟨d, hbd, hcd⟩
    rcases h _ _ _ hbb' hbd with ⟨e, hb'e, hde⟩
    exact ⟨e, hb'e, hcd.trans hde⟩

/-- Every commuting pair of relations is semi-commuting. -/
theorem Commutes.isSemiCommuting {r₁ r₂ : α → α → Prop} (h : Commutes r₁ r₂) :
    IsSemiCommuting r₁ r₂ :=
  fun a b c hab hac ↦ (commutes_iff.mp h) a b c (.single hab) hac

/-- A pair of relations commutes if and only if it is semi-commuting. -/
theorem commutes_iff_isSemiCommuting {r₁ r₂ : α → α → Prop} :
    Commutes r₁ r₂ ↔ IsSemiCommuting r₁ r₂ :=
  ⟨Commutes.isSemiCommuting, strip_commutation⟩

end

/-! ### Lattice-join Hindley–Rosen lemmas -/

section

variable {α : Type u}

/-- If `r` commutes with both `s₁` and `s₂`, then `r` commutes with `s₁ ⊔ s₂`. -/
theorem Commutes.sup_right {r s₁ s₂ : α → α → Prop}
    (h₁ : Commutes r s₁) (h₂ : Commutes r s₂) : Commutes r (s₁ ⊔ s₂) :=
  commutes_union_right h₁ h₂

/-- If both `r₁` and `r₂` commute with `s`, then `r₁ ⊔ r₂` commutes with `s`. -/
theorem Commutes.sup_left {r₁ r₂ s : α → α → Prop}
    (h₁ : Commutes r₁ s) (h₂ : Commutes r₂ s) : Commutes (r₁ ⊔ r₂) s :=
  commutes_union_left h₁ h₂

/-- If `r₁` and `r₂` each commute with both `s₁` and `s₂`, then `r₁ ⊔ r₂` commutes with
`s₁ ⊔ s₂`. -/
theorem Commutes.sup {r₁ r₂ s₁ s₂ : α → α → Prop}
    (h₁₁ : Commutes r₁ s₁) (h₁₂ : Commutes r₁ s₂)
    (h₂₁ : Commutes r₂ s₁) (h₂₂ : Commutes r₂ s₂) :
    Commutes (r₁ ⊔ r₂) (s₁ ⊔ s₂) :=
  (h₁₁.sup_right h₁₂).sup_left (h₂₁.sup_right h₂₂)

/-- **Hindley–Rosen Lemma** (`⊔` form): the join `r₁ ⊔ r₂` of two commuting confluent relations is
confluent. -/
theorem isConfluent_sup_of_isConfluent_of_commutes {r₁ r₂ : α → α → Prop}
    (hc₁ : IsConfluent r₁) (hc₂ : IsConfluent r₂) (hcomm : Commutes r₁ r₂) :
    IsConfluent (r₁ ⊔ r₂) :=
  hindley_rosen hc₁ hc₂ hcomm

end

/-! ### Local postponement -/

section

variable {α : Type u}

/-- Hindley's local postponement condition: every `r₁`-step followed by an `r₂`-step can be
reordered into an `r₂`-step followed by zero or more `r₁`-steps. -/
def IsLocallyPostponing (r₁ r₂ : α → α → Prop) : Prop :=
  ∀ a b c, r₁ a b → r₂ b c → ∃ d, r₂ a d ∧ ReflTransGen r₁ d c

/-- Definitional expansion of `Relation.IsLocallyPostponing`. -/
theorem isLocallyPostponing_def (r₁ r₂ : α → α → Prop) :
    IsLocallyPostponing r₁ r₂ =
      (∀ a b c, r₁ a b → r₂ b c → ∃ d, r₂ a d ∧ ReflTransGen r₁ d c) := by rfl

/-- Characterization of `Relation.IsLocallyPostponing`. -/
@[simp, grind =]
theorem isLocallyPostponing_iff {r₁ r₂ : α → α → Prop} :
    IsLocallyPostponing r₁ r₂ ↔
      ∀ a b c, r₁ a b → r₂ b c → ∃ d, r₂ a d ∧ ReflTransGen r₁ d c := by rfl

/-- **Hindley's Strong Postponement Lemma** (`⊔` form): under `IsLocallyPostponing r₁ r₂`, every
multi-step `(r₁ ⊔ r₂)`-reduction factors as `ReflTransGen r₂` followed by `ReflTransGen r₁`. -/
theorem relPostpone_of_isLocallyPostponing {r₁ r₂ : α → α → Prop}
    (hpost : IsLocallyPostponing r₁ r₂) {a b : α} (hab : ReflTransGen (r₁ ⊔ r₂) a b) :
    ∃ u, ReflTransGen r₂ a u ∧ ReflTransGen r₁ u b :=
  postponement_reflTransGen (isLocallyPostponing_iff.mp hpost)
    (ReflTransGen.mono (fun _ _ h ↦ Or.symm h) _ _ hab)

/-- **Hindley's Strong Postponement Lemma** (disjunction form): under
`IsLocallyPostponing r₁ r₂`, every multi-step `(fun a b ↦ r₁ a b ∨ r₂ a b)`-reduction factors as
`ReflTransGen r₂` followed by `ReflTransGen r₁`. -/
theorem relPostpone_or_of_isLocallyPostponing {r₁ r₂ : α → α → Prop}
    (hpost : IsLocallyPostponing r₁ r₂) {a b : α}
    (hab : ReflTransGen (fun x y ↦ r₁ x y ∨ r₂ x y) a b) :
    ∃ u, ReflTransGen r₂ a u ∧ ReflTransGen r₁ u b :=
  relPostpone_of_isLocallyPostponing hpost hab

end

/-! ### Invariant subset restrictions -/

section

variable {α : Type u}

private theorem reflTransGen_subtype_of_mem {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) {a b : α}
    (ha : a ∈ S) (hab : ReflTransGen r a b) :
    ∃ hb : b ∈ S, ReflTransGen (fun x y : S ↦ r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | refl => exact ⟨ha, .refl⟩
  | tail _ hbc ih =>
    rcases ih with ⟨hb, hsub⟩
    exact ⟨hS hb hbc, hsub.tail hbc⟩

/-- Multi-step reduction on an `r`-invariant subset `S` agrees with multi-step reduction in the
ambient type. -/
theorem reflTransGen_subtype_iff {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S) {a b : S} :
    ReflTransGen (fun x y : S ↦ r x.1 y.1) a b ↔ ReflTransGen r a.1 b.1 := by
  constructor
  · intro hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail hbc
  · intro hab
    rcases reflTransGen_subtype_of_mem hS a.2 hab with ⟨_, hsub⟩
    exact hsub

/-- Two relations commute on an invariant subset `S` if their multi-step divergences from every
`a ∈ S` can be joined in the ambient type. -/
theorem commutes_subtype_of {r₁ r₂ : α → α → Prop} {S : Set α}
    (hS₁ : ∀ ⦃a b⦄, a ∈ S → r₁ a b → b ∈ S)
    (hS₂ : ∀ ⦃a b⦄, a ∈ S → r₂ a b → b ∈ S)
    (hcomm : ∀ a ∈ S, ∀ b c, ReflTransGen r₁ a b → ReflTransGen r₂ a c →
      ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d) :
    Commutes (fun x y : S ↦ r₁ x.1 y.1) (fun x y : S ↦ r₂ x.1 y.1) := by
  rw [commutes_iff]
  intro a b c hab hac
  rcases hcomm a.1 a.2 b.1 c.1
    ((reflTransGen_subtype_iff hS₁).mp hab)
    ((reflTransGen_subtype_iff hS₂).mp hac) with ⟨d, hbd, hcd⟩
  rcases reflTransGen_subtype_of_mem hS₂ b.2 hbd with ⟨hd, hbd'⟩
  exact ⟨⟨d, hd⟩, hbd', (reflTransGen_subtype_iff hS₁).mpr hcd⟩

/-- `r₂` strongly commutes over `r₁` on an `r₂`-invariant subset `S` if the strong commutation
diamond holds at every `a ∈ S`. -/
theorem stronglyCommutes_subtype_of {r₁ r₂ : α → α → Prop} {S : Set α}
    (hS₂ : ∀ ⦃a b⦄, a ∈ S → r₂ a b → b ∈ S)
    (hstr : ∀ a ∈ S, ∀ b c, r₁ a b → r₂ a c →
      ∃ d, ReflTransGen r₂ b d ∧ ReflGen r₁ c d) :
    StronglyCommutes (fun x y : S ↦ r₁ x.1 y.1) (fun x y : S ↦ r₂ x.1 y.1) := by
  rw [stronglyCommutes_iff]
  intro a b c hab hac
  rcases hstr a.1 a.2 b.1 c.1 hab hac with ⟨d, hbd, hcd⟩
  rcases reflTransGen_subtype_of_mem hS₂ b.2 hbd with ⟨hd, hbd'⟩
  cases hcd with
  | refl => exact ⟨c, hbd', .refl⟩
  | single hstep => exact ⟨⟨d, hd⟩, hbd', .single hstep⟩

/-- Any divergence starting from `a ∈ S` in the ambient relation is joinable whenever the
restriction to the `r`-invariant subset `S` is confluent. -/
theorem isConfluent_of_confluent_subtype {r : α → α → Prop} {S : Set α}
    (hS : ∀ ⦃a b⦄, a ∈ S → r a b → b ∈ S)
    (hc : IsConfluent (fun x y : S ↦ r x.1 y.1))
    {a : α} (ha : a ∈ S) {b c : α}
    (hab : ReflTransGen r a b) (hac : ReflTransGen r a c) : Joinable r b c := by
  rcases reflTransGen_subtype_of_mem hS ha hab with ⟨hb, hab'⟩
  rcases reflTransGen_subtype_of_mem hS ha hac with ⟨hc', hac'⟩
  rcases hc ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc'⟩ hab' hac' with ⟨d, hbd, hcd⟩
  exact ⟨d.1, (reflTransGen_subtype_iff hS).mp hbd, (reflTransGen_subtype_iff hS).mp hcd⟩

end

/-! ### Finite examples and sharpness counterexamples -/

section

private theorem reflTransGen_single_edge {α : Type u} {u v x y : α} (huv : u ≠ v)
    (hxy : ReflTransGen (fun a b ↦ a = u ∧ b = v) x y) :
    y = x ∨ (x = u ∧ y = v) := by
  induction hxy with
  | refl => exact Or.inl rfl
  | tail _ hyz ih =>
    rcases hyz with ⟨rfl, rfl⟩
    rcases ih with rfl | ⟨_, hvu⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hvu huv

/-- Two distinct nonempty strongly commuting relations on `Bool × Bool` commute and their join is
confluent by the Hindley–Rosen lemma. -/
theorem exists_stronglyCommutes_and_confluent_sup :
    ∃ (r₁ r₂ : (Bool × Bool) → (Bool × Bool) → Prop),
      (∃ a b, a ≠ b ∧ r₁ a b) ∧ (∃ a b, a ≠ b ∧ r₂ a b) ∧
        StronglyCommutes r₁ r₂ ∧ Commutes r₁ r₂ ∧ IsConfluent (r₁ ⊔ r₂) := by
  let r₁ : (Bool × Bool) → (Bool × Bool) → Prop :=
    fun p q ↦ p.1 = true ∧ q = (false, p.2)
  let r₂ : (Bool × Bool) → (Bool × Bool) → Prop :=
    fun p q ↦ p.2 = true ∧ q = (p.1, false)
  have hc₁ : IsConfluent r₁ :=
    (isDeterministic_iff.mpr fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.trans h2.symm).isDiamond.isConfluent
  have hc₂ : IsConfluent r₂ :=
    (isDeterministic_iff.mpr fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.trans h2.symm).isDiamond.isConfluent
  have hstr : StronglyCommutes r₁ r₂ := by
    rw [stronglyCommutes_iff]
    rintro a b c ⟨ha1, rfl⟩ ⟨ha2, rfl⟩
    exact ⟨(false, false), .single ⟨ha2, rfl⟩, .single ⟨ha1, rfl⟩⟩
  have hcomm := hstr.commutes
  refine ⟨r₁, r₂, ⟨(true, false), (false, false), by decide, rfl, rfl⟩,
    ⟨(false, true), (false, false), by decide, rfl, rfl⟩, hstr, hcomm,
    isConfluent_sup_of_isConfluent_of_commutes hc₁ hc₂ hcomm⟩

/-- A locally postponing pair of distinct nonempty relations on `Fin 3`. -/
theorem exists_isLocallyPostponing_fin3 :
    ∃ (r₁ r₂ : Fin 3 → Fin 3 → Prop),
      (∃ a b, a ≠ b ∧ r₁ a b) ∧ (∃ a b, a ≠ b ∧ r₂ a b) ∧
        IsLocallyPostponing r₁ r₂ := by
  let r₁ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ y = 1
  let r₂ : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 1 ∨ x = 0) ∧ y = 2
  refine ⟨r₁, r₂, ⟨0, 1, by decide, rfl, rfl⟩, ⟨1, 2, by decide, Or.inl rfl, rfl⟩, ?_⟩
  rintro a b c ⟨rfl, rfl⟩ ⟨_, rfl⟩
  exact ⟨2, ⟨Or.inr rfl, rfl⟩, .refl⟩

/-- On `Fin 4`, the two terminating relations `0 →₁ 3`, `1 →₁ 0` and `0 →₂ 1`, `1 →₂ 2` satisfy
weak one-step commutation (`∀ a b c, r₁ a b → r₂ a c → ∃ d, ReflTransGen r₂ b d ∧
ReflTransGen r₁ c d`), yet fail `Commutes r₁ r₂` and `StronglyCommutes r₁ r₂`, showing that
one-step weak commutation cannot replace strong commutation in Hindley's lemma. -/
theorem exists_weaklyCommuting_not_commutes_fin4 :
    ∃ (r₁ r₂ : Fin 4 → Fin 4 → Prop),
      (∀ a b c, r₁ a b → r₂ a c → ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d) ∧
        ¬ Commutes r₁ r₂ ∧ ¬ StronglyCommutes r₁ r₂ := by
  let r₁ : Fin 4 → Fin 4 → Prop := fun x y ↦ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 0)
  let r₂ : Fin 4 → Fin 4 → Prop := fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  have hweak : ∀ a b c, r₁ a b → r₂ a c → ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d := by
    intro a b c hab hac
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hac with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · subst h1; exact ⟨3, .refl, .head (Or.inr ⟨rfl, rfl⟩) (.single (Or.inl ⟨rfl, rfl⟩))⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · subst h1; exact ⟨2, .head (Or.inl ⟨rfl, rfl⟩) (.single (Or.inr ⟨rfl, rfl⟩)), .refl⟩
  have hnot : ¬ Commutes r₁ r₂ := by
    intro hcomm
    rcases (commutes_iff.mp hcomm) 0 3 2 (.single (Or.inl ⟨rfl, rfl⟩))
      (.head (Or.inl ⟨rfl, rfl⟩) (.single (Or.inr ⟨rfl, rfl⟩))) with ⟨d, h3d, h2d⟩
    have hn3 : IsNormalForm r₂ 3 := fun _ h ↦ by
      rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ <;> exact absurd h3 (by decide)
    have hn2 : IsNormalForm r₁ 2 := fun _ h ↦ by
      rcases h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
    have eq3 := eq_of_isNormalForm_of_reflTransGen hn3 h3d
    have eq2 := eq_of_isNormalForm_of_reflTransGen hn2 h2d
    rw [← eq3] at eq2; exact absurd eq2 (by decide)
  exact ⟨r₁, r₂, hweak, hnot, fun hstr ↦ hnot hstr.commutes⟩

/-- On `Fin 3`, `r₁ = {(1, 2)}` and `r₂ = {(0, 1)}` satisfy `Commutes r₁ r₂`, yet `0 →₂ 1 →₁ 2`
cannot factor as `ReflTransGen r₁` followed by `ReflTransGen r₂`, showing that multi-step
commutation alone does not yield `ReflTransGen (r₁ ⊔ r₂) ⊆ ReflTransGen r₁ ∘r ReflTransGen r₂`. -/
theorem exists_commutes_not_sup_subset_comp_fin3 :
    ∃ (r₁ r₂ : Fin 3 → Fin 3 → Prop),
      Commutes r₁ r₂ ∧
        ¬ (∀ a b, ReflTransGen (r₁ ⊔ r₂) a b →
          ∃ u, ReflTransGen r₁ a u ∧ ReflTransGen r₂ u b) := by
  let r₁ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 1 ∧ y = 2
  let r₂ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ y = 1
  have hr₁_eq : ∀ {x y : Fin 3}, ReflTransGen r₁ x y → y = x ∨ (x = 1 ∧ y = 2) :=
    reflTransGen_single_edge (by decide)
  have hr₂_eq : ∀ {x y : Fin 3}, ReflTransGen r₂ x y → y = x ∨ (x = 0 ∧ y = 1) :=
    reflTransGen_single_edge (by decide)
  have hcomm : Commutes r₁ r₂ := by
    rw [commutes_iff]
    intro a b c hab hac
    rcases hr₁_eq hab with hba | ⟨ha1, hb⟩ <;>
        rcases hr₂_eq hac with hca | ⟨ha0, hc⟩
    · rw [hba, hca]; exact ⟨a, .refl, .refl⟩
    · rw [hba, hc]; subst ha0; exact ⟨1, .single ⟨rfl, rfl⟩, .refl⟩
    · rw [hb, hca]; subst ha1; exact ⟨2, .refl, .single ⟨rfl, rfl⟩⟩
    · rw [ha1] at ha0; exact absurd ha0 (by decide)
  refine ⟨r₁, r₂, hcomm, fun hsub ↦ ?_⟩
  have h02 : ReflTransGen (r₁ ⊔ r₂) 0 2 :=
    .head (Or.inr ⟨rfl, rfl⟩) (.single (Or.inl ⟨rfl, rfl⟩))
  rcases hsub 0 2 h02 with ⟨u, h0u, hu2⟩
  rcases hr₁_eq h0u with rfl | ⟨h01, _⟩
  · rcases hr₂_eq hu2 with h20 | ⟨_, h21⟩
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
  · exact absurd h01 (by decide)

end

end Relation
