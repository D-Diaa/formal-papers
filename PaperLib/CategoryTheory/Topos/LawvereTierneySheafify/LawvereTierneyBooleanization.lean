/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import Mathlib.Order.Nucleus

import PaperLib.Order.Frame.Nucleus
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.Order.Hom.Order

/-!
# Lawvere–Tierney Nuclei on Heyting Algebras and Topos Double-Negation Booleanization

This module develops Lawvere–Tierney modal operators directly on Mathlib's `Nucleus`,
`Heyting.Regular`, `Sublocale`, and `CategoryTheory.Subobject.LawvereTierneyModality` carriers,
extending `PaperLib.Order.Frame.Nucleus` from frames to arbitrary Heyting algebras and bridging
internal topos modalities to `Nucleus (Subobject X)` and frame-level sheafification under standard
Lean axioms.

## Main definitions

- `PaperLib.Nucleus.giRange`, `PaperLib.Nucleus.rangeHeytingAlgebra`, and
  `PaperLib.Nucleus.toRangeBoundedLatticeHom`: Galois insertion and induced `HeytingAlgebra` on
  `Set.range j` for any `j : Nucleus Ω` on a `HeytingAlgebra Ω`, together with the surjective
  left-adjoint `BoundedLatticeHom` reflection.
- `PaperLib.Nucleus.doubleNeg`, `PaperLib.Nucleus.rangeDoubleNegBooleanAlgebra`, and
  `PaperLib.Nucleus.rangeDoubleNegOrderIsoRegular`: the double-negation nucleus `p ↦ pᶜᶜ` on any
  `HeytingAlgebra Ω`, Glivenko's `BooleanAlgebra` structure on `Set.range (doubleNeg Ω)`, and its
  order isomorphism with `Heyting.Regular Ω`.
- Internal modality bridge (`PaperLib.CategoryTheory.Subobject.LawvereTierneyModality`):
  `toNucleus`, `doubleNegSubobjectOrderIsoRegular`, `doubleNegCompleteBooleanSubobjectLattice`,
  `doubleNegSheafifyFrameHom`, `typesSubobjectFrame`, and
  `typesDoubleNegCompleteBooleanSubobjectLattice`: bridge from internal Lawvere–Tierney
  modalities to `Nucleus (Subobject X)`, complete Boolean algebra on `¬¬`-closed subobjects,
  surjective `FrameHom` sheafification whenever `Subobject X` carries a compatible `Order.Frame`,
  and the explicit compatible frame structure on `Subobject X` in `Type u`.
- `PaperLib.Nucleus.finThreeHeytingAlgebra`: computable Heyting algebra structure on `Fin 3`.

## Main results

- `PaperLib.Nucleus.le_apply_iff`, `PaperLib.Nucleus.le_iff_comp_eq`,
  `PaperLib.Nucleus.map_sup_apply_left`, `PaperLib.Nucleus.map_sup_apply_right`,
  `PaperLib.Nucleus.map_sup_apply`, `PaperLib.Nucleus.map_himp_le_heyting`,
  `PaperLib.Nucleus.map_himp_apply_heyting`, `PaperLib.Nucleus.map_himp_le_himp`,
  `PaperLib.Nucleus.himp_apply_eq`, `PaperLib.Nucleus.map_himp_apply_left`,
  `PaperLib.Nucleus.map_compl_le_himp_bot`, `PaperLib.Nucleus.map_compl_eq_of_map_bot`,
  `PaperLib.Nucleus.compl_apply_eq_of_map_bot`, and
  `PaperLib.Nucleus.map_compl_eq_compl_apply_of_map_bot`: Heyting-algebra calculus for `Nucleus Ω`
  without completeness.
- `PaperLib.Nucleus.doubleNeg_sup`, `PaperLib.Nucleus.doubleNeg_himp`,
  `PaperLib.Nucleus.doubleNeg_sup_compl`, `PaperLib.Nucleus.doubleNeg_dense_iff`, and
  `PaperLib.Nucleus.doubleNeg_eq_max_dense`: Glivenko identities and maximality of `doubleNeg Ω`
  among dense nuclei.
- Internal modality results (`PaperLib.CategoryTheory.Subobject.LawvereTierneyModality`):
  `pullback_toNucleus`, `toNucleus_doubleNeg`, `doubleNegCompleteBooleanSubobjectLattice_le_iff`,
  `doubleNegSheafifyFrameHom_surjective`, and `typesDoubleNegSheafifyFrameHom_surjective`:
  pullback naturality, double-negation coincidence, order compatibility, and surjective frame
  sheafification.
- `PaperLib.Nucleus.finThree_doubleNeg_ne_bot`,
  `PaperLib.Nucleus.finThree_rangeDoubleNeg_nontrivial`, and
  `PaperLib.Nucleus.finThree_rangeDoubleNeg_eq_bot_or_top`: non-triviality and Booleanization of
  the three-element Heyting chain `Fin 3`.

## References

- [Saunders Mac Lane and Ieke Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to
  Topos Theory*][MM92] (1992), Springer-Verlag, Chapter V, §§1--3.
- [Francis Borceux, *Handbook of Categorical Algebra: Volume 3, Sheaf Theory*][borceux-vol3] (1994),
  Encyclopedia of Mathematics 52, Cambridge University Press, Chapters 1 and 9.
- [Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*][Elephant] (2002),
  Oxford University Press, Section A4.4.
- [Jorge Picado and Aleš Pultr, *Frames and Locales: Topology without points*][picado2012] (2012),
  Frontiers in Mathematics, Birkhäuser Basel, Chapter III, doi:10.1007/978-3-0348-0154-6,
  ISBN 978-3-0348-0153-9.

## Tags

Lawvere–Tierney modality, nucleus, Heyting algebra, Glivenko Booleanization, subobject classifier,
topos sheafification
-/

public section

universe u v

open CategoryTheory Limits

namespace PaperLib

/-! ### 1. Lawvere–Tierney Nuclei on General Heyting Algebras -/

namespace Nucleus

section OrderProps

variable {Ω : Type u} [SemilatticeInf Ω]

/-- Adjunction inequality for a nucleus: `p ≤ j q ↔ j p ≤ j q`. -/
theorem le_apply_iff (j : _root_.Nucleus Ω) {p q : Ω} : p ≤ j q ↔ j p ≤ j q :=
  j.toClosureOperator.le_closure_iff

/-- Composition characterization of the nucleus order: `j₁ ≤ j₂ ↔ ∀ p, j₂ (j₁ p) = j₂ p`. -/
theorem le_iff_comp_eq {j₁ j₂ : _root_.Nucleus Ω} :
    j₁ ≤ j₂ ↔ ∀ p : Ω, j₂ (j₁ p) = j₂ p :=
  ⟨fun h p ↦ le_antisymm ((le_apply_iff j₂).mp (h p)) (j₂.monotone j₁.le_apply),
    fun h p ↦ (j₂.le_apply (x := j₁ p)).trans_eq (h p)⟩

/-- Galois insertion exhibiting `p ↦ ⟨j p, p, rfl⟩` as left adjoint to `Subtype.val` on
`Set.range j` for any `SemilatticeInf Ω`. -/
@[expose]
def giRange (j : _root_.Nucleus Ω) :
    GaloisInsertion (fun p : Ω ↦ (⟨j p, p, rfl⟩ : Set.range j)) Subtype.val where
  choice p hp := ⟨p, p, le_antisymm hp j.le_apply⟩
  gc p q := by
    obtain ⟨r, hr⟩ := q.2
    change j p ≤ q.1 ↔ p ≤ q.1
    rw [← hr, ← le_apply_iff j]
  le_l_u _ := j.le_apply
  choice_eq _ hp := Subtype.ext (le_antisymm j.le_apply hp)

end OrderProps

section LatticeProps

variable {Ω : Type u} [Lattice Ω]

/-- Absorption on the left of a binary join: `j (j p ⊔ q) = j (p ⊔ q)`. -/
theorem map_sup_apply_left (j : _root_.Nucleus Ω) (p q : Ω) :
    j (j p ⊔ q) = j (p ⊔ q) :=
  j.toClosureOperator.closure_sup_closure_left p q

/-- Absorption on the right of a binary join: `j (p ⊔ j q) = j (p ⊔ q)`. -/
theorem map_sup_apply_right (j : _root_.Nucleus Ω) (p q : Ω) :
    j (p ⊔ j q) = j (p ⊔ q) :=
  j.toClosureOperator.closure_sup_closure_right p q

/-- Absorption on both arguments of a binary join: `j (j p ⊔ j q) = j (p ⊔ q)`. -/
theorem map_sup_apply (j : _root_.Nucleus Ω) (p q : Ω) :
    j (j p ⊔ j q) = j (p ⊔ q) :=
  j.toClosureOperator.closure_sup_closure p q

end LatticeProps

section HeytingCalc

variable {Ω : Type u} [HeytingAlgebra Ω]

/-- Heyting implication inequality for a nucleus on any `HeytingAlgebra Ω`:
`j (p ⇨ q) ≤ p ⇨ j q`. -/
theorem map_himp_le_heyting (j : _root_.Nucleus Ω) (p q : Ω) : j (p ⇨ q) ≤ p ⇨ j q := by
  rw [le_himp_iff]
  calc
    j (p ⇨ q) ⊓ p ≤ j (p ⇨ q) ⊓ j p := inf_le_inf_left _ j.le_apply
    _ = j ((p ⇨ q) ⊓ p) := j.map_inf.symm
    _ ≤ j q := j.monotone himp_inf_le

/-- Stability of Heyting implication into a `j`-closed codomain on any `HeytingAlgebra Ω`:
`j (p ⇨ j q) = p ⇨ j q`. -/
theorem map_himp_apply_heyting (j : _root_.Nucleus Ω) (p q : Ω) : j (p ⇨ j q) = p ⇨ j q :=
  le_antisymm ((map_himp_le_heyting j p (j q)).trans_eq (by rw [j.idempotent])) j.le_apply

/-- Stronger implication bound: `j (p ⇨ q) ≤ j p ⇨ j q`. -/
theorem map_himp_le_himp (j : _root_.Nucleus Ω) (p q : Ω) : j (p ⇨ q) ≤ j p ⇨ j q := by
  rw [le_himp_iff, ← j.map_inf]
  exact j.monotone himp_inf_le

/-- Implication into a `j`-closed element ignores `j` on the premise: `j p ⇨ j q = p ⇨ j q`. -/
theorem himp_apply_eq (j : _root_.Nucleus Ω) (p q : Ω) : j p ⇨ j q = p ⇨ j q :=
  le_antisymm (himp_le_himp_right j.le_apply) <| by
    rw [le_himp_iff]
    calc
      (p ⇨ j q) ⊓ j p ≤ j (p ⇨ j q) ⊓ j p := inf_le_inf_right _ j.le_apply
      _ = j ((p ⇨ j q) ⊓ p) := j.map_inf.symm
      _ ≤ j (j q) := j.monotone himp_inf_le
      _ = j q := j.idempotent q

/-- Closedness of Heyting implication between `j`-closed elements: `j (j p ⇨ j q) = j p ⇨ j q`. -/
theorem map_himp_apply_left (j : _root_.Nucleus Ω) (p q : Ω) :
    j (j p ⇨ j q) = j p ⇨ j q := by
  rw [himp_apply_eq, map_himp_apply_heyting]

/-- Upper bound for `j pᶜ` in terms of `j ⊥`: `j pᶜ ≤ p ⇨ j ⊥`. -/
theorem map_compl_le_himp_bot (j : _root_.Nucleus Ω) (p : Ω) : j pᶜ ≤ p ⇨ j ⊥ := by
  rw [← himp_bot]
  exact map_himp_le_heyting j p ⊥

/-- Upper bound for `j pᶜ` in terms of `j p` and `j ⊥`: `j pᶜ ≤ j p ⇨ j ⊥`. -/
theorem map_compl_le_apply_himp_bot (j : _root_.Nucleus Ω) (p : Ω) : j pᶜ ≤ j p ⇨ j ⊥ := by
  rw [himp_apply_eq]
  exact map_compl_le_himp_bot j p

/-- Lower bound for `j pᶜ`: `(j p)ᶜ ≤ j pᶜ`. -/
theorem compl_apply_le_map_compl (j : _root_.Nucleus Ω) (p : Ω) : (j p)ᶜ ≤ j pᶜ :=
  (compl_le_compl j.le_apply).trans j.le_apply

/-- A dense nucleus (`j ⊥ = ⊥`) on any Heyting algebra fixes every pseudocomplement `pᶜ`. -/
theorem map_compl_eq_of_map_bot (j : _root_.Nucleus Ω) (hbot : j ⊥ = ⊥) (p : Ω) :
    j pᶜ = pᶜ :=
  le_antisymm ((map_compl_le_himp_bot j p).trans_eq (by rw [hbot, himp_bot])) j.le_apply

/-- For a dense nucleus (`j ⊥ = ⊥`) on any Heyting algebra, `(j p)ᶜ = pᶜ`. -/
theorem compl_apply_eq_of_map_bot (j : _root_.Nucleus Ω) (hbot : j ⊥ = ⊥) (p : Ω) :
    (j p)ᶜ = pᶜ :=
  le_antisymm (compl_le_compl j.le_apply) <| by
    rw [← map_compl_eq_of_map_bot j hbot p]
    exact (map_compl_le_apply_himp_bot j p).trans_eq (by rw [hbot, himp_bot])

/-- A dense nucleus (`j ⊥ = ⊥`) on any Heyting algebra commutes with pseudocomplement:
`j pᶜ = (j p)ᶜ`. -/
theorem map_compl_eq_compl_apply_of_map_bot (j : _root_.Nucleus Ω) (hbot : j ⊥ = ⊥) (p : Ω) :
    j pᶜ = (j p)ᶜ :=
  (map_compl_eq_of_map_bot j hbot p).trans (compl_apply_eq_of_map_bot j hbot p).symm

/-- Explicit `HeytingAlgebra` structure on `Set.range j` for any `j : Nucleus Ω` on a general
(not necessarily complete) `HeytingAlgebra Ω`, exposed as an `@[expose, instance_reducible] def`
to avoid orphan-instance diamonds with `Order.Frame (Set.range j)`. -/
@[expose, instance_reducible]
def rangeHeytingAlgebra (j : _root_.Nucleus Ω) : HeytingAlgebra (Set.range j) where
  sup p q := ⟨j (p.1 ⊔ q.1), _, rfl⟩
  le_sup_left _ _ := le_sup_left.trans j.le_apply
  le_sup_right _ _ := le_sup_right.trans j.le_apply
  sup_le _ _ r hpr hqr := by
    obtain ⟨w, hw⟩ := r.2
    exact (j.monotone (sup_le hpr hqr)).trans_eq (by rw [← hw, j.idempotent])
  inf p q := ⟨p.1 ⊓ q.1, p.1 ⊓ q.1, by
    obtain ⟨a, ha⟩ := p.2
    obtain ⟨b, hb⟩ := q.2
    rw [j.map_inf, ← ha, ← hb, j.idempotent, j.idempotent]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hp hq := le_inf hp hq
  top := ⟨⊤, ⊤, map_top j⟩
  le_top _ := le_top
  bot := ⟨j ⊥, ⊥, rfl⟩
  bot_le p := by
    obtain ⟨w, hw⟩ := p.2
    exact (j.monotone bot_le).trans_eq (by rw [← hw, j.idempotent])
  himp p q := ⟨p.1 ⇨ q.1, p.1 ⇨ q.1, by
    obtain ⟨b, hb⟩ := q.2
    rw [← hb, map_himp_apply_heyting]⟩
  le_himp_iff _ _ _ := le_himp_iff
  compl p := ⟨p.1 ⇨ j ⊥, p.1 ⇨ j ⊥, map_himp_apply_heyting j p.1 ⊥⟩
  himp_bot _ := rfl

/-- Underlying element of `⊤` in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_top (j : _root_.Nucleus Ω) :
    (@Top.top _ (rangeHeytingAlgebra j).toTop).1 = ⊤ := rfl

/-- Underlying element of `⊥` in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_bot (j : _root_.Nucleus Ω) :
    (@Bot.bot _ (rangeHeytingAlgebra j).toBot).1 = j ⊥ := rfl

/-- Underlying element of binary meet in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_inf (j : _root_.Nucleus Ω) (p q : Set.range j) :
    (@Min.min _ (rangeHeytingAlgebra j).toMin p q).1 = p.1 ⊓ q.1 := rfl

/-- Underlying element of binary join in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_sup (j : _root_.Nucleus Ω) (p q : Set.range j) :
    (@Max.max _ (rangeHeytingAlgebra j).toMax p q).1 = j (p.1 ⊔ q.1) := rfl

/-- Underlying element of Heyting implication in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_himp (j : _root_.Nucleus Ω) (p q : Set.range j) :
    (@HImp.himp _ (rangeHeytingAlgebra j).toHImp p q).1 = p.1 ⇨ q.1 := rfl

/-- Underlying element of pseudocomplement in `(Set.range j, rangeHeytingAlgebra j)`. -/
@[simp]
theorem rangeHeytingAlgebra_compl (j : _root_.Nucleus Ω) (p : Set.range j) :
    (@Compl.compl _ (rangeHeytingAlgebra j).toCompl p).1 = p.1 ⇨ j ⊥ := rfl

/-- Reflection `p ↦ ⟨j p, p, rfl⟩` as a surjective `BoundedLatticeHom` into
`(Set.range j, rangeHeytingAlgebra j)` for any `HeytingAlgebra Ω`. -/
@[expose]
def toRangeBoundedLatticeHom (j : _root_.Nucleus Ω) :
    @BoundedLatticeHom Ω (Set.range j) inferInstance (rangeHeytingAlgebra j).toLattice
      inferInstance (@HeytingAlgebra.toBoundedOrder _ (rangeHeytingAlgebra j)) :=
  let _ := rangeHeytingAlgebra j
  { toFun := fun p ↦ ⟨j p, p, rfl⟩
    map_sup' := fun p q ↦ Subtype.ext (map_sup_apply j p q).symm
    map_inf' := fun _ _ ↦ Subtype.ext j.map_inf
    map_top' := Subtype.ext (map_top j)
    map_bot' := Subtype.ext rfl }

/-- Evaluation of `toRangeBoundedLatticeHom j`. -/
@[simp]
theorem toRangeBoundedLatticeHom_apply (j : _root_.Nucleus Ω) (p : Ω) :
    (toRangeBoundedLatticeHom j p).1 = j p := rfl

/-- Surjectivity of `toRangeBoundedLatticeHom j`. -/
theorem toRangeBoundedLatticeHom_surjective (j : _root_.Nucleus Ω) :
    Function.Surjective (toRangeBoundedLatticeHom j) := fun p ↦ by
  obtain ⟨w, hw⟩ := p.2
  exact ⟨p.1, Subtype.ext (by change j p.1 = p.1; rw [← hw, j.idempotent])⟩

end HeytingCalc

/-! ### 2. Double-Negation Nucleus and Glivenko Booleanization on Any Heyting Algebra -/

section DoubleNegation

/-- The double-negation nucleus `p ↦ pᶜᶜ` on any `HeytingAlgebra Ω` (generalizing
`Nucleus.doubleNegation` beyond frames). -/
@[expose]
def doubleNeg (Ω : Type u) [HeytingAlgebra Ω] : _root_.Nucleus Ω where
  toFun p := pᶜᶜ
  map_inf' p q := compl_compl_inf_distrib p q
  idempotent' p := (compl_compl_compl pᶜ).le
  le_apply' _ := le_compl_compl

section DoubleNegLemmas

variable {Ω : Type u} [HeytingAlgebra Ω]

/-- Evaluation of `PaperLib.Nucleus.doubleNeg Ω`. -/
@[simp]
theorem doubleNeg_apply (p : Ω) : doubleNeg Ω p = pᶜᶜ := rfl

/-- `PaperLib.Nucleus.doubleNeg Ω` fixes `⊥`. -/
theorem doubleNeg_bot : doubleNeg Ω ⊥ = ⊥ := by
  simp only [doubleNeg_apply, compl_bot, compl_top]

/-- Glivenko's binary-join identity for `doubleNeg`: `(p ⊔ q)ᶜᶜ = (pᶜᶜ ⊔ qᶜᶜ)ᶜᶜ`. -/
theorem doubleNeg_sup (p q : Ω) : (p ⊔ q)ᶜᶜ = (pᶜᶜ ⊔ qᶜᶜ)ᶜᶜ :=
  (map_sup_apply (doubleNeg Ω) p q).symm

/-- Glivenko's implication identity for `doubleNeg`: `(p ⇨ q)ᶜᶜ = pᶜᶜ ⇨ qᶜᶜ`. -/
theorem doubleNeg_himp (p q : Ω) : (p ⇨ q)ᶜᶜ = pᶜᶜ ⇨ qᶜᶜ := by
  refine le_antisymm (map_himp_le_himp (doubleNeg Ω) p q) ?_
  rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  have hp : (p ⇨ q)ᶜ ≤ pᶜᶜ :=
    compl_le_compl (le_himp_iff.mpr (by rw [compl_inf_eq_bot]; exact bot_le))
  have hq : (p ⇨ q)ᶜ ≤ qᶜ := compl_le_compl (le_himp_iff.mpr inf_le_left)
  have h1 : (pᶜᶜ ⇨ qᶜᶜ) ⊓ (p ⇨ q)ᶜ ≤ qᶜᶜ := (inf_le_inf_left _ hp).trans himp_inf_le
  have h2 : (pᶜᶜ ⇨ qᶜᶜ) ⊓ (p ⇨ q)ᶜ ≤ qᶜ := inf_le_right.trans hq
  exact (le_inf h1 h2).trans_eq compl_inf_eq_bot

/-- Glivenko's excluded middle law: `(p ⊔ pᶜ)ᶜᶜ = ⊤`. -/
theorem doubleNeg_sup_compl (p : Ω) : (p ⊔ pᶜ)ᶜᶜ = ⊤ := by
  rw [← compl_bot]
  congr 1
  rw [compl_sup, inf_compl_eq_bot]

/-- Density criterion for double negation: `pᶜᶜ = ⊤ ↔ pᶜ = ⊥`. -/
theorem doubleNeg_dense_iff (p : Ω) : pᶜᶜ = ⊤ ↔ pᶜ = ⊥ :=
  ⟨fun h ↦ by rw [← compl_compl_compl p, h, compl_top], fun h ↦ by rw [h, compl_bot]⟩

/-- Maximality of `PaperLib.Nucleus.doubleNeg Ω` among dense nuclei on any Heyting algebra:
`j ⊥ = ⊥ ↔ j ≤ doubleNeg Ω`. -/
theorem doubleNeg_eq_max_dense (j : _root_.Nucleus Ω) :
    j ⊥ = ⊥ ↔ j ≤ doubleNeg Ω := by
  refine ⟨fun hbot p ↦ ?_, fun hle ↦ le_bot_iff.mp ((hle ⊥).trans_eq doubleNeg_bot)⟩
  rw [doubleNeg_apply, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  calc
    j p ⊓ pᶜ ≤ j p ⊓ j pᶜ := inf_le_inf_left _ j.le_apply
    _ = j (p ⊓ pᶜ) := j.map_inf.symm
    _ = j ⊥ := by rw [inf_compl_eq_bot]
    _ = ⊥ := hbot

end DoubleNegLemmas

/-- Explicit `BooleanAlgebra` structure on `Set.range (doubleNeg Ω)` for any
`HeytingAlgebra Ω`. -/
@[expose, instance_reducible]
def rangeDoubleNegBooleanAlgebra (Ω : Type u) [HeytingAlgebra Ω] :
    BooleanAlgebra (Set.range (doubleNeg Ω)) :=
  @BooleanAlgebra.ofRegular _ (rangeHeytingAlgebra (doubleNeg Ω)) fun p ↦ by
    let _ := rangeHeytingAlgebra (doubleNeg Ω)
    change (p ⊔ pᶜ)ᶜᶜ = p ⊔ pᶜ
    have htop : p ⊔ pᶜ = ⊤ := Subtype.ext <| by
      rw [rangeHeytingAlgebra_sup, rangeHeytingAlgebra_compl, rangeHeytingAlgebra_top,
        doubleNeg_bot, himp_bot, doubleNeg_apply, doubleNeg_sup_compl]
    rw [htop, compl_top, compl_bot]

/-- Pseudocomplement in `rangeDoubleNegBooleanAlgebra Ω` simplifies to `p.1ᶜ`. -/
theorem rangeDoubleNegBooleanAlgebra_compl {Ω : Type u} [HeytingAlgebra Ω]
    (p : Set.range (doubleNeg Ω)) :
    (@Compl.compl _ (rangeDoubleNegBooleanAlgebra Ω).toCompl p).1 = p.1ᶜ := by
  change (@Compl.compl _ (rangeHeytingAlgebra (doubleNeg Ω)).toCompl p).1 = p.1ᶜ
  rw [rangeHeytingAlgebra_compl, doubleNeg_bot, himp_bot]

/-- Exact order isomorphism between `Set.range (doubleNeg Ω)` and Mathlib's
`Heyting.Regular Ω`. -/
@[expose]
def rangeDoubleNegOrderIsoRegular (Ω : Type u) [HeytingAlgebra Ω] :
    Set.range (doubleNeg Ω) ≃o Heyting.Regular Ω where
  toFun p := ⟨p.1, by
    obtain ⟨w, hw⟩ := p.2
    change p.1ᶜᶜ = p.1
    rw [← hw]
    exact compl_compl_compl wᶜ⟩
  invFun r := ⟨r.1, r.1, r.2.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `rangeDoubleNegOrderIsoRegular`. -/
@[simp]
theorem rangeDoubleNegOrderIsoRegular_apply {Ω : Type u} [HeytingAlgebra Ω]
    (p : Set.range (doubleNeg Ω)) :
    ((rangeDoubleNegOrderIsoRegular Ω p : Heyting.Regular Ω) : Ω) = p.1 := rfl

/-- Inverse evaluation of `rangeDoubleNegOrderIsoRegular`. -/
@[simp]
theorem rangeDoubleNegOrderIsoRegular_symm_apply {Ω : Type u} [HeytingAlgebra Ω]
    (r : Heyting.Regular Ω) :
    ((rangeDoubleNegOrderIsoRegular Ω).symm r).1 = (r : Ω) := rfl

end DoubleNegation

end Nucleus

/-! ### 3. Categorical Bridge: Modalities as Subobject Nuclei and Frame Booleanization -/

namespace CategoryTheory.Subobject.LawvereTierneyModality

section SubobjectNucleus

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Every internal Lawvere–Tierney modality `j` on a subobject classifier `𝒞` induces a canonical
`Nucleus (Subobject X)` on each subobject lattice. -/
@[expose]
noncomputable def toNucleus
    {𝒞 : _root_.CategoryTheory.Subobject.Classifier C}
    (j : _root_.CategoryTheory.Subobject.LawvereTierneyModality 𝒞) (X : C) :
    _root_.Nucleus (_root_.CategoryTheory.Subobject X) where
  toFun := j.eval X
  map_inf' := j.eval_inf X
  idempotent' p := (j.eval_idem X p).le
  le_apply' := j.le_eval X

/-- Pointwise evaluation of `toNucleus j X`. -/
@[simp]
theorem toNucleus_apply
    {𝒞 : _root_.CategoryTheory.Subobject.Classifier C}
    (j : _root_.CategoryTheory.Subobject.LawvereTierneyModality 𝒞) (X : C)
    (P : _root_.CategoryTheory.Subobject X) :
    toNucleus j X P = j.eval X P := rfl

/-- Pullback naturality of `toNucleus j` along any morphism `f : X ⟶ Y`. -/
theorem pullback_toNucleus
    {𝒞 : _root_.CategoryTheory.Subobject.Classifier C}
    (j : _root_.CategoryTheory.Subobject.LawvereTierneyModality 𝒞) {X Y : C} (f : X ⟶ Y)
    (P : _root_.CategoryTheory.Subobject Y) :
    (_root_.CategoryTheory.Subobject.pullback f).obj (toNucleus j Y P) =
      toNucleus j X ((_root_.CategoryTheory.Subobject.pullback f).obj P) :=
  j.pullback_eval f P

section DoubleNegSubobjects

variable [HasInitial C] [HasStrictInitialObjects C]

/-- On the Heyting subobject lattice `𝒞.heytingAlgebraSubobject X`, the nucleus induced by
`doubleNeg 𝒞` coincides with `PaperLib.Nucleus.doubleNeg (Subobject X)`. -/
theorem toNucleus_doubleNeg [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C) :
    toNucleus (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞) X =
      @PaperLib.Nucleus.doubleNeg (_root_.CategoryTheory.Subobject X)
        (𝒞.heytingAlgebraSubobject X) := by
  apply _root_.Nucleus.ext
  intro P
  exact _root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg_eval 𝒞 X P

/-- Order isomorphism between double-negation-closed subobjects of `X` and
`@Heyting.Regular (Subobject X) (𝒞.heytingAlgebraSubobject X)`. -/
@[expose]
noncomputable def doubleNegSubobjectOrderIsoRegular
    [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C) :
    {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} ≃o
      @Heyting.Regular (_root_.CategoryTheory.Subobject X) (𝒞.heytingAlgebraSubobject X) where
  toFun P := ⟨P.1,
    (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg_eval 𝒞 X P.1).symm.trans P.2⟩
  invFun R := ⟨R.1,
    (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg_eval 𝒞 X R.1).trans R.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `doubleNegSubobjectOrderIsoRegular`. -/
@[simp]
theorem doubleNegSubobjectOrderIsoRegular_apply
    [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (P : {P : _root_.CategoryTheory.Subobject X //
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P}) :
    ((doubleNegSubobjectOrderIsoRegular 𝒞 X P :
        @Heyting.Regular (_root_.CategoryTheory.Subobject X) (𝒞.heytingAlgebraSubobject X)) :
      _root_.CategoryTheory.Subobject X) = P.1 := rfl

/-- Inverse evaluation of `doubleNegSubobjectOrderIsoRegular`. -/
@[simp]
theorem doubleNegSubobjectOrderIsoRegular_symm_apply
    [HasImages C] [HasBinaryCoproducts C]
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (R : @Heyting.Regular (_root_.CategoryTheory.Subobject X) (𝒞.heytingAlgebraSubobject X)) :
    ((doubleNegSubobjectOrderIsoRegular 𝒞 X).symm R).1 =
      (R : _root_.CategoryTheory.Subobject X) := rfl

omit [HasInitial C] [HasStrictInitialObjects C] in
private lemma frame_inf_eq_subobject_inf {X : C}
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q)
    (P Q : _root_.CategoryTheory.Subobject X) :
    @Min.min _ hFrame.toMin P Q = P ⊓ Q := by
  apply le_antisymm
  · exact _root_.le_inf ((hle _ _).mp (@_root_.inf_le_left _ hFrame.toSemilatticeInf P Q))
      ((hle _ _).mp (@_root_.inf_le_right _ hFrame.toSemilatticeInf P Q))
  · exact (hle _ _).mp (@_root_.le_inf _ hFrame.toSemilatticeInf _ _ _
      ((hle _ _).mpr _root_.inf_le_left) ((hle _ _).mpr _root_.inf_le_right))

omit [HasFiniteLimits C] in
private lemma frame_bot_eq_subobject_bot {X : C}
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    @Bot.bot _ hFrame.toBot = (⊥ : _root_.CategoryTheory.Subobject X) :=
  le_antisymm ((hle _ _).mp (@bot_le _ hFrame.toLE hFrame.toOrderBot ⊥)) bot_le

private lemma frame_compl_eq_subobjectCompl
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) {X : C}
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q)
    (P : _root_.CategoryTheory.Subobject X) :
    @Compl.compl _ hFrame.toCompl P = 𝒞.subobjectCompl P := by
  apply le_antisymm
  · rw [𝒞.le_subobjectCompl_iff, ← le_bot_iff,
      ← frame_bot_eq_subobject_bot hFrame hle, ← frame_inf_eq_subobject_inf hFrame hle, ← hle]
    exact @Eq.le _ hFrame.toPreorder _ _ (@compl_inf_eq_bot _ hFrame.toHeytingAlgebra P)
  · rw [← hle]
    refine (@le_compl_iff_disjoint_right _ hFrame.toHeytingAlgebra _ _).mpr ?_
    rw [@disjoint_iff_inf_le _ hFrame.toSemilatticeInf hFrame.toOrderBot,
      hle, frame_inf_eq_subobject_inf hFrame hle, frame_bot_eq_subobject_bot hFrame hle,
      _root_.CategoryTheory.Subobject.LawvereTierneyModality.subobjectCompl_inf_self]

private lemma frame_doubleNeg_eq_eval
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) {X : C}
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q)
    (P : _root_.CategoryTheory.Subobject X) :
    @_root_.Nucleus.doubleNegation (_root_.CategoryTheory.Subobject X) hFrame P =
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P := by
  change @Compl.compl _ hFrame.toCompl (@Compl.compl _ hFrame.toCompl P) =
    (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P
  rw [frame_compl_eq_subobjectCompl 𝒞 hFrame hle,
    frame_compl_eq_subobjectCompl 𝒞 hFrame hle,
    _root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg_eval]

private def doubleNegClosedEquivBooleanization
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} ≃
      @Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame where
  toFun P := ⟨P.1, (@Sublocale.mem_booleanization_iff (_root_.CategoryTheory.Subobject X)
    hFrame P.1).mpr ((frame_doubleNeg_eq_eval 𝒞 hFrame hle P.1).trans P.2)⟩
  invFun P := ⟨P.1, (frame_doubleNeg_eq_eval 𝒞 hFrame hle P.1).symm.trans
    ((@Sublocale.mem_booleanization_iff (_root_.CategoryTheory.Subobject X) hFrame P.1).mp P.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Complete Boolean algebra of `¬¬`-closed subobjects**: whenever `Subobject X` carries an
`Order.Frame` structure whose order agrees with the canonical subobject order, the `¬¬`-closed
subobjects of `X` form a `CompleteBooleanAlgebra`, obtained directly by transporting
`Sublocale.instCompleteBooleanAlgebraBooleanization` from `PaperLib.Order.Frame.Nucleus`. -/
@[instance_reducible]
noncomputable def doubleNegCompleteBooleanSubobjectLattice
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    CompleteBooleanAlgebra {P : _root_.CategoryTheory.Subobject X //
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} :=
  @Equiv.completeBooleanAlgebra _ _ (doubleNegClosedEquivBooleanization 𝒞 X hFrame hle)
    (@Sublocale.instCompleteBooleanAlgebraBooleanization (_root_.CategoryTheory.Subobject X) hFrame)

private noncomputable def booleanizationOrderIsoDoubleNegClosed
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    @OrderIso (@Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame)
      {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P}
      (@Sublocale.instCompleteBooleanAlgebraBooleanization
        (_root_.CategoryTheory.Subobject X) hFrame).toLE
      (doubleNegCompleteBooleanSubobjectLattice 𝒞 X hFrame hle).toLE where
  toEquiv := (doubleNegClosedEquivBooleanization 𝒞 X hFrame hle).symm
  map_rel_iff' := Iff.rfl

/-- Surjective `FrameHom` sheafification map from `(Subobject X, hFrame)` onto the complete Boolean
algebra of `¬¬`-closed subobjects of `X`, transported from `Sublocale.booleanization.restrict`. -/
noncomputable def doubleNegSheafifyFrameHom
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    @FrameHom (_root_.CategoryTheory.Subobject X)
      {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P}
      hFrame.toCompleteLattice
      (doubleNegCompleteBooleanSubobjectLattice 𝒞 X hFrame hle).toCompleteLattice :=
  -- Step 1: Promote `booleanizationOrderIsoDoubleNegClosed` to a `FrameHom`.
  let _ : Order.Frame (_root_.CategoryTheory.Subobject X) := hFrame
  let _ : CompleteBooleanAlgebra
      (@Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame) :=
    @Sublocale.instCompleteBooleanAlgebraBooleanization (_root_.CategoryTheory.Subobject X) hFrame
  let _ : CompleteBooleanAlgebra {P : _root_.CategoryTheory.Subobject X //
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} :=
    doubleNegCompleteBooleanSubobjectLattice 𝒞 X hFrame hle
  let iso := booleanizationOrderIsoDoubleNegClosed 𝒞 X hFrame hle
  let isoFrameHom : FrameHom
      (@Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame)
      {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} :=
    { toFun := iso
      map_inf' := map_inf iso
      map_top' := map_top iso
      map_sSup' := map_sSup iso }
  -- Step 2: Compose with `Sublocale.booleanization.restrict` and align the evaluation formula.
  let restrHom : FrameHom (_root_.CategoryTheory.Subobject X)
      (@Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame) :=
    (@Sublocale.booleanization (_root_.CategoryTheory.Subobject X) hFrame).restrict
  let compHom : FrameHom (_root_.CategoryTheory.Subobject X)
      {P : _root_.CategoryTheory.Subobject X //
        (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P = P} :=
    isoFrameHom.comp restrHom
  compHom.copy
    (fun P ↦ ⟨(_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P,
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval_idem X P⟩)
    (funext fun P ↦ Subtype.ext <| by
      change (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P =
        (restrHom P).1
      dsimp only [restrHom]
      rw [Sublocale.booleanization_def, _root_.Nucleus.restrict_toSublocale]
      exact (frame_doubleNeg_eq_eval 𝒞 hFrame hle P).symm)

/-- Pointwise evaluation of `doubleNegSheafifyFrameHom 𝒞 X hFrame hle`. -/
@[simp]
theorem doubleNegSheafifyFrameHom_apply
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q)
    (P : _root_.CategoryTheory.Subobject X) :
    (doubleNegSheafifyFrameHom 𝒞 X hFrame hle P).1 =
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg 𝒞).eval X P := by
  simp only [doubleNegSheafifyFrameHom]; rfl

/-- Surjectivity of `doubleNegSheafifyFrameHom 𝒞 X hFrame hle`. -/
theorem doubleNegSheafifyFrameHom_surjective
    (𝒞 : _root_.CategoryTheory.Subobject.Classifier C) (X : C)
    (hFrame : Order.Frame (_root_.CategoryTheory.Subobject X))
    (hle : ∀ P Q : _root_.CategoryTheory.Subobject X, @LE.le _ hFrame.toLE P Q ↔ P ≤ Q) :
    Function.Surjective (doubleNegSheafifyFrameHom 𝒞 X hFrame hle) :=
  fun P ↦ ⟨P.1, Subtype.ext (by rw [doubleNegSheafifyFrameHom_apply, P.2])⟩

/-- Explicit `Order.Frame` structure on `Subobject X` in `Type u`, transported from `Set X` along
`Types.subobjectEquivSet X`. -/
@[instance_reducible]
noncomputable def typesSubobjectFrame (X : Type u) :
    Order.Frame (_root_.CategoryTheory.Subobject X) :=
  (@Equiv.completeBooleanAlgebra (_root_.CategoryTheory.Subobject X) (Set X)
    (_root_.Types.subobjectEquivSet X).toEquiv
    inferInstance).toCompleteDistribLattice.toFrame

/-- Compatibility of `typesSubobjectFrame X` with the canonical partial order on `Subobject X`. -/
theorem typesSubobjectFrame_le_iff (X : Type u) (P Q : _root_.CategoryTheory.Subobject X) :
    @LE.le _ (typesSubobjectFrame X).toLE P Q ↔ P ≤ Q :=
  (_root_.Types.subobjectEquivSet X).map_rel_iff

/-- Concrete instantiation of `doubleNegCompleteBooleanSubobjectLattice` in `Type u`. -/
@[instance_reducible]
noncomputable def typesDoubleNegCompleteBooleanSubobjectLattice (X : Type u) :
    CompleteBooleanAlgebra {P : _root_.CategoryTheory.Subobject X //
      (_root_.CategoryTheory.Subobject.LawvereTierneyModality.doubleNeg
        _root_.CategoryTheory.Types.classifier.{u}).eval X P = P} :=
  doubleNegCompleteBooleanSubobjectLattice _root_.CategoryTheory.Types.classifier.{u} X
    (typesSubobjectFrame X) (typesSubobjectFrame_le_iff X)

/-- Concrete witness in `Type u`: the sheafification frame homomorphism onto double-negation-closed
subobjects is surjective. -/
theorem typesDoubleNegSheafifyFrameHom_surjective (X : Type u) :
    Function.Surjective
      (doubleNegSheafifyFrameHom _root_.CategoryTheory.Types.classifier.{u} X
        (typesSubobjectFrame X) (typesSubobjectFrame_le_iff X)) :=
  doubleNegSheafifyFrameHom_surjective _root_.CategoryTheory.Types.classifier.{u} X
    (typesSubobjectFrame X) (typesSubobjectFrame_le_iff X)

end DoubleNegSubobjects

end SubobjectNucleus

end CategoryTheory.Subobject.LawvereTierneyModality

/-! ### 4. Non-Vacuity and Sharpness Witnesses on Non-Boolean `Fin 3` -/

namespace Nucleus

section Witnesses

/-- Explicit `HeytingAlgebra` structure on the three-element chain `Fin 3`, exposed as a
definition (never a global instance) for non-vacuity and sharpness witnesses. -/
@[instance_reducible]
def finThreeHeytingAlgebra : HeytingAlgebra (Fin 3) :=
  (LinearOrder.toBiheytingAlgebra (Fin 3)).toHeytingAlgebra

private lemma finThree_compl_one :
    @Compl.compl _ finThreeHeytingAlgebra.toCompl (1 : Fin 3) = 0 := by
  let _ : HeytingAlgebra (Fin 3) := finThreeHeytingAlgebra
  rfl

private lemma finThree_double_compl_one :
    @Compl.compl _ finThreeHeytingAlgebra.toCompl
        (@Compl.compl _ finThreeHeytingAlgebra.toCompl (1 : Fin 3)) = 2 := by
  let _ : HeytingAlgebra (Fin 3) := finThreeHeytingAlgebra
  rfl

/-- Sharpness witness on the non-Boolean Heyting algebra `Fin 3`:
`PaperLib.Nucleus.doubleNeg (Fin 3) ≠ ⊥` because `(1 : Fin 3)ᶜᶜ = 2 ≠ 1`. -/
theorem finThree_doubleNeg_ne_bot :
    @doubleNeg (Fin 3) finThreeHeytingAlgebra ≠ ⊥ := by
  let _ : HeytingAlgebra (Fin 3) := finThreeHeytingAlgebra
  intro h
  have h1 : (doubleNeg (Fin 3)) (1 : Fin 3) = (⊥ : _root_.Nucleus (Fin 3)) 1 :=
    congrArg (fun j ↦ j (1 : Fin 3)) h
  simp only [doubleNeg_apply, _root_.Nucleus.bot_apply,
    show (1 : Fin 3)ᶜᶜ = 2 from finThree_double_compl_one] at h1
  exact absurd h1 (by decide)

/-- Non-vacuity witness: `Set.range (PaperLib.Nucleus.doubleNeg (Fin 3))` is nontrivial
(`⊥ ≠ ⊤`). -/
theorem finThree_rangeDoubleNeg_nontrivial :
    Nontrivial (Set.range (@doubleNeg (Fin 3) finThreeHeytingAlgebra)) := by
  let _ : HeytingAlgebra (Fin 3) := finThreeHeytingAlgebra
  let _ : BooleanAlgebra (Set.range (doubleNeg (Fin 3))) := rangeDoubleNegBooleanAlgebra (Fin 3)
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hval : (⊥ : Set.range (doubleNeg (Fin 3))).1 =
      (⊤ : Set.range (doubleNeg (Fin 3))).1 := congrArg Subtype.val h
  change (@Bot.bot _ (rangeDoubleNegBooleanAlgebra (Fin 3)).toBot).1 =
    (@Top.top _ (rangeDoubleNegBooleanAlgebra (Fin 3)).toTop).1 at hval
  change (@Bot.bot _ (rangeHeytingAlgebra (doubleNeg (Fin 3))).toBot).1 =
    (@Top.top _ (rangeHeytingAlgebra (doubleNeg (Fin 3))).toTop).1 at hval
  rw [rangeHeytingAlgebra_bot, rangeHeytingAlgebra_top, doubleNeg_bot] at hval
  exact absurd hval (by decide)

/-- Every element of `Set.range (PaperLib.Nucleus.doubleNeg (Fin 3))` is `⊥` or `⊤` under
`rangeDoubleNegBooleanAlgebra (Fin 3)`. -/
theorem finThree_rangeDoubleNeg_eq_bot_or_top
    (p : Set.range (@doubleNeg (Fin 3) finThreeHeytingAlgebra)) :
    p = @Bot.bot _ (@rangeDoubleNegBooleanAlgebra (Fin 3) finThreeHeytingAlgebra).toBot ∨
      p = @Top.top _ (@rangeDoubleNegBooleanAlgebra (Fin 3) finThreeHeytingAlgebra).toTop := by
  let _ : HeytingAlgebra (Fin 3) := finThreeHeytingAlgebra
  let _ : BooleanAlgebra (Set.range (doubleNeg (Fin 3))) := rangeDoubleNegBooleanAlgebra (Fin 3)
  match h : p.1 with
  | ⟨0, _⟩ =>
    left; apply Subtype.ext
    change p.1 = (@Bot.bot _ (rangeHeytingAlgebra (doubleNeg (Fin 3))).toBot).1
    rw [rangeHeytingAlgebra_bot, doubleNeg_bot, h]; rfl
  | ⟨1, _⟩ =>
    exfalso
    have hc : doubleNeg (Fin 3) p.1 = p.1 := by
      obtain ⟨w, hw⟩ := p.2
      rw [← hw]
      exact (doubleNeg (Fin 3)).idempotent w
    rw [doubleNeg_apply, h] at hc
    change (1 : Fin 3)ᶜᶜ = 1 at hc
    rw [show (1 : Fin 3)ᶜᶜ = 2 from finThree_double_compl_one] at hc
    exact absurd hc (by decide)
  | ⟨2, _⟩ =>
    right; apply Subtype.ext
    change p.1 = (@Top.top _ (rangeHeytingAlgebra (doubleNeg (Fin 3))).toTop).1
    rw [rangeHeytingAlgebra_top, h]; rfl

end Witnesses

end Nucleus

end PaperLib
