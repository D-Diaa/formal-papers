module

public import PaperLib.Order.CompleteLattice.RelationAlgebra.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Coreflexive Domains, Partial Equivalence Relations, and Difunctions

This module develops the point-free calculus of left and right coreflexive domain operators,
functional and injective relations, partial equivalence relations (PERs), Voermans's left and right
PER domain operators, and Riguet--Voermans difunctions in heterogeneous relation algebras.

Starting from a family of relation hom-lattices `Rel : Obj → Obj → Type v` equipped with
`CompleteDistribLattice` and `PaperLib.Order.RelationAlgebra.RelAlgebra`, we define the coreflexive
domain operators `ldom` ($R_<$) and `rdom` ($R_>$) and establish their absorption, leastness,
zero-domain, cylindrification (top-composition), converse duality, locality, and binary-join laws.
We then study `IsFunctional`, `IsInjective`, and `IsBijection`, introduce `IsPer` together with the
PER domain operators `perRdom` ($R_\succ$) and `perLdom` ($R_\prec$), prove kernel-domain
commutation, PER leastness, and the four-way `List.TFAE` characterization of PERs, and finally
prove the seven-way Riguet--Voermans `List.TFAE` characterization of difunctional relations
(`IsDifunctional`).

## Main declarations

- `PaperLib.Order.RelationAlgebra.ldom`, `PaperLib.Order.RelationAlgebra.rdom`,
  `PaperLib.Order.RelationAlgebra.ldom_relComp_self`,
  `PaperLib.Order.RelationAlgebra.relComp_rdom_self`,
  `PaperLib.Order.RelationAlgebra.rdom_le_iff_eq_relComp`,
  `PaperLib.Order.RelationAlgebra.ldom_le_iff_eq_relComp`,
  `PaperLib.Order.RelationAlgebra.top_relComp_rdom`,
  `PaperLib.Order.RelationAlgebra.ldom_relComp_top`,
  `PaperLib.Order.RelationAlgebra.rdom_relComp`,
  `PaperLib.Order.RelationAlgebra.ldom_relComp`: left and right coreflexive domain operators and
  their absorption, leastness, cylindrification, and locality calculus.
- `PaperLib.Order.RelationAlgebra.IsFunctional`, `PaperLib.Order.RelationAlgebra.IsInjective`,
  `PaperLib.Order.RelationAlgebra.IsBijection`: point-free functionality, injectivity, and
  bijectivity predicates and their closure under converse, coreflexives, and relational
  composition.
- `PaperLib.Order.RelationAlgebra.IsPer`, `PaperLib.Order.RelationAlgebra.perRdom`,
  `PaperLib.Order.RelationAlgebra.perLdom`,
  `PaperLib.Order.RelationAlgebra.perRdom_eq_symmUnder_relComp_rdom`,
  `PaperLib.Order.RelationAlgebra.perLdom_eq_ldom_relComp_symmOver`,
  `PaperLib.Order.RelationAlgebra.eq_relComp_iff_perRdom_eq`,
  `PaperLib.Order.RelationAlgebra.eq_relComp_iff_perLdom_eq`,
  `PaperLib.Order.RelationAlgebra.isPer_tfae`: partial equivalence relations, right and left PER
  domains, kernel-domain commutation, leastness among PERs, and the four-way characterization of
  PERs.
- `PaperLib.Order.RelationAlgebra.IsDifunctional`,
  `PaperLib.Order.RelationAlgebra.isDifunctional_tfae`: difunctional relations and the seven-way
  Riguet--Voermans equivalence theorem, together with difunctionality of PERs, functional relations,
  injective relations, and bijections.

## References

- Gunther Schmidt and Thomas Ströhlein, *Relations and Graphs: Discrete Mathematics for Computer
  Scientists*, Springer, 1993, `doi:10.1007/978-3-642-77968-8`, ISBN `3-540-56254-0`.
- Jacques Riguet, *Relations binaires, fermetures, correspondances de Galois*, Bulletin de la
  Société Mathématique de France 76 (1948), 114–155, `doi:10.24033/bsmf.1401`.
-/

public section

namespace PaperLib.Order.RelationAlgebra

universe u v

/-! ### Coreflexive Left and Right Domain Operators -/

section DomainOperators

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- Left coreflexive domain $R_< = \mathbb{I}_A \sqcap (R \circ R^\smile)$ of `R : Rel A B`. -/
@[expose]
def ldom {A B : Obj} (R : Rel A B) : Rel A A := relId A ⊓ relComp R (relConv R)

/-- Right coreflexive domain $R_> = \mathbb{I}_B \sqcap (R^\smile \circ R)$ of `R : Rel A B`. -/
@[expose]
def rdom {A B : Obj} (R : Rel A B) : Rel B B := relId B ⊓ relComp (relConv R) R

/-- Definitional unfolding of `ldom`. -/
theorem ldom_def {A B : Obj} (R : Rel A B) : ldom R = relId A ⊓ relComp R (relConv R) := rfl

/-- Definitional unfolding of `rdom`. -/
theorem rdom_def {A B : Obj} (R : Rel A B) : rdom R = relId B ⊓ relComp (relConv R) R := rfl

/-- The left domain of `R` is bounded above by the identity relation $\mathbb{I}_A$. -/
theorem ldom_le_relId {A B : Obj} (R : Rel A B) : ldom R ≤ relId A := inf_le_left

/-- The right domain of `R` is bounded above by the identity relation $\mathbb{I}_B$. -/
theorem rdom_le_relId {A B : Obj} (R : Rel A B) : rdom R ≤ relId B := inf_le_left

/-- The left domain of `R` is bounded above by $R \circ R^\smile$. -/
theorem ldom_le_relComp_relConv {A B : Obj} (R : Rel A B) : ldom R ≤ relComp R (relConv R) :=
  inf_le_right

/-- The right domain of `R` is bounded above by $R^\smile \circ R$. -/
theorem rdom_le_relConv_relComp {A B : Obj} (R : Rel A B) : rdom R ≤ relComp (relConv R) R :=
  inf_le_right

/-- The left domain `ldom R` of any relation `R` is coreflexive. -/
theorem isCoreflexive_ldom {A B : Obj} (R : Rel A B) : IsCoreflexive (ldom R) :=
  isCoreflexive_iff.mpr (ldom_le_relId R)

/-- The right domain `rdom R` of any relation `R` is coreflexive. -/
theorem isCoreflexive_rdom {A B : Obj} (R : Rel A B) : IsCoreflexive (rdom R) :=
  isCoreflexive_iff.mpr (rdom_le_relId R)

/-- Left coreflexive domain is monotone: $R \le S \implies R_< \le S_<$. -/
@[gcongr]
theorem ldom_mono {A B : Obj} {R S : Rel A B} (h : R ≤ S) : ldom R ≤ ldom S :=
  inf_le_inf_left (relId A) (relComp_mono h (relConv_mono h))

/-- Right coreflexive domain is monotone: $R \le S \implies R_> \le S_>$. -/
@[gcongr]
theorem rdom_mono {A B : Obj} {R S : Rel A B} (h : R ≤ S) : rdom R ≤ rdom S :=
  inf_le_inf_left (relId B) (relComp_mono (relConv_mono h) h)

/-- The right domain of the converse of `R` equals the left domain of `R`: $(R^\smile)_> = R_<$. -/
@[simp, grind =]
theorem rdom_relConv {A B : Obj} (R : Rel A B) : rdom (relConv R) = ldom R := by
  rw [rdom_def, ldom_def, relConv_relConv]

/-- The left domain of the converse of `R` equals the right domain of `R`: $(R^\smile)_< = R_>$. -/
@[simp, grind =]
theorem ldom_relConv {A B : Obj} (R : Rel A B) : ldom (relConv R) = rdom R := by
  rw [ldom_def, rdom_def, relConv_relConv]

/-- Right-domain absorption law: $R \circ R_> = R$. -/
@[simp, grind =]
theorem relComp_rdom_self {A B : Obj} (R : Rel A B) : relComp R (rdom R) = R := by
  refine le_antisymm
    (by simpa only [relComp_relId] using relComp_mono_right R (rdom_le_relId R)) ?_
  calc
    R = relComp R (relId B) ⊓ R := by rw [relComp_relId, inf_idem]
    _ ≤ relComp R (relId B ⊓ relComp (relConv R) R) := relComp_inf_le R (relId B) R
    _ = relComp R (rdom R) := rfl

/-- Left-domain absorption law: $R_< \circ R = R$. -/
@[simp, grind =]
theorem ldom_relComp_self {A B : Obj} (R : Rel A B) : relComp (ldom R) R = R := by
  apply relConv_inj.mp
  rw [relConv_relComp, (isCoreflexive_ldom R).relConv_eq, ← rdom_relConv, relComp_rdom_self]

/-- Every coreflexive relation equals its own left domain: $p_< = p$. -/
theorem IsCoreflexive.ldom_eq {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) : ldom p = p := by
  rw [ldom_def, hp.relConv_eq, hp.relComp_self, inf_eq_right.mpr (isCoreflexive_iff.mp hp)]

/-- Every coreflexive relation equals its own right domain: $p_> = p$. -/
theorem IsCoreflexive.rdom_eq {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) : rdom p = p := by
  rw [← ldom_relConv, hp.relConv_eq, hp.ldom_eq]

/-- Idempotence of the left domain operator: $(R_<)_< = R_<$. -/
@[simp, grind =]
theorem ldom_ldom {A B : Obj} (R : Rel A B) : ldom (ldom R) = ldom R :=
  (isCoreflexive_ldom R).ldom_eq

/-- Right domain of a left domain: $(R_<)_> = R_<$. -/
@[simp, grind =]
theorem rdom_ldom {A B : Obj} (R : Rel A B) : rdom (ldom R) = ldom R :=
  (isCoreflexive_ldom R).rdom_eq

/-- Left domain of a right domain: $(R_>)_< = R_>$. -/
@[simp, grind =]
theorem ldom_rdom {A B : Obj} (R : Rel A B) : ldom (rdom R) = rdom R :=
  (isCoreflexive_rdom R).ldom_eq

/-- Idempotence of the right domain operator: $(R_>)_> = R_>$. -/
@[simp, grind =]
theorem rdom_rdom {A B : Obj} (R : Rel A B) : rdom (rdom R) = rdom R :=
  (isCoreflexive_rdom R).rdom_eq

/-- The left domain of the bottom relation is $\bot$. -/
@[simp, grind =]
theorem ldom_bot {A B : Obj} : ldom (⊥ : Rel A B) = ⊥ := by
  rw [ldom_def, relConv_bot, bot_relComp, inf_bot_eq]

/-- The right domain of the bottom relation is $\bot$. -/
@[simp, grind =]
theorem rdom_bot {A B : Obj} : rdom (⊥ : Rel A B) = ⊥ := by
  rw [rdom_def, relConv_bot, bot_relComp, inf_bot_eq]

/-- The left domain of the identity relation on `A` is $\mathbb{I}_A$. -/
@[simp, grind =]
theorem ldom_relId (A : Obj) : ldom (relId (Rel := Rel) A) = relId A :=
  (isCoreflexive_relId A).ldom_eq

/-- The right domain of the identity relation on `A` is $\mathbb{I}_A$. -/
@[simp, grind =]
theorem rdom_relId (A : Obj) : rdom (relId (Rel := Rel) A) = relId A :=
  (isCoreflexive_relId A).rdom_eq

/-- Leastness of `rdom R` with respect to top-composition by a coreflexive `p`:
$R_> \le p \iff R \le \top \circ p$. -/
theorem rdom_le_iff_le_top_relComp {A B : Obj} {R : Rel A B} {p : Rel B B}
    (hp : IsCoreflexive p) : rdom R ≤ p ↔ R ≤ relComp (⊤ : Rel A B) p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      R = relComp R (rdom R) := (relComp_rdom_self R).symm
      _ ≤ relComp (⊤ : Rel A B) p := relComp_mono le_top h
  · have hcomp : relComp (relConv R) R ≤ relComp (⊤ : Rel B B) p := by
      calc
        relComp (relConv R) R ≤ relComp (relConv R) (relComp (⊤ : Rel A B) p) :=
          relComp_mono_right (relConv R) h
        _ = relComp (relComp (relConv R) ⊤) p := (relComp_assoc _ _ _).symm
        _ ≤ relComp (⊤ : Rel B B) p := relComp_mono_left le_top p
    calc
      rdom R = relComp (relConv R) R ⊓ relId B := by rw [rdom_def, inf_comm]
      _ ≤ relComp (⊤ : Rel B B) p ⊓ relId B := inf_le_inf_right (relId B) hcomp
      _ ≤ relComp (⊤ ⊓ relComp (relId B) (relConv p)) p :=
        relComp_inf_le_right (⊤ : Rel B B) p (relId B)
      _ = p := by rw [relId_relComp, hp.relConv_eq, top_inf_eq, hp.relComp_self]

/-- Leastness of `ldom R` with respect to top-composition by a coreflexive `p`:
$R_< \le p \iff R \le p \circ \top$. -/
theorem ldom_le_iff_le_relComp_top {A B : Obj} {R : Rel A B} {p : Rel A A}
    (hp : IsCoreflexive p) : ldom R ≤ p ↔ R ≤ relComp p (⊤ : Rel A B) := by
  rw [← rdom_relConv, rdom_le_iff_le_top_relComp hp, relConv_le_iff, relConv_relComp,
    hp.relConv_eq, relConv_top]

/-- Leastness of `rdom R` with respect to right sub-absorption by a coreflexive `p`:
$R_> \le p \iff R \le R \circ p$. -/
theorem rdom_le_iff_le_relComp {A B : Obj} {R : Rel A B} {p : Rel B B}
    (hp : IsCoreflexive p) : rdom R ≤ p ↔ R ≤ relComp R p := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (rdom_le_iff_le_top_relComp hp).mpr (h.trans (relComp_mono_left le_top p))⟩
  calc
    R = relComp R (rdom R) := (relComp_rdom_self R).symm
    _ ≤ relComp R p := relComp_mono_right R h

/-- Leastness of `rdom R` among coreflexives `p` absorbing `R` on the right:
$R_> \le p \iff R = R \circ p$. -/
theorem rdom_le_iff_eq_relComp {A B : Obj} {R : Rel A B} {p : Rel B B}
    (hp : IsCoreflexive p) : rdom R ≤ p ↔ R = relComp R p := by
  rw [rdom_le_iff_le_relComp hp, le_antisymm_iff]
  refine (and_iff_left ?_).symm
  simpa only [relComp_relId] using relComp_mono_right R (isCoreflexive_iff.mp hp)

/-- Leastness of `ldom R` with respect to left sub-absorption by a coreflexive `p`:
$R_< \le p \iff R \le p \circ R$. -/
theorem ldom_le_iff_le_relComp {A B : Obj} {R : Rel A B} {p : Rel A A}
    (hp : IsCoreflexive p) : ldom R ≤ p ↔ R ≤ relComp p R := by
  rw [← rdom_relConv, rdom_le_iff_le_relComp hp, relConv_le_iff, relConv_relComp,
    hp.relConv_eq, relConv_relConv]

/-- Leastness of `ldom R` among coreflexives `p` absorbing `R` on the left:
$R_< \le p \iff R = p \circ R$. -/
theorem ldom_le_iff_eq_relComp {A B : Obj} {R : Rel A B} {p : Rel A A}
    (hp : IsCoreflexive p) : ldom R ≤ p ↔ R = relComp p R := by
  rw [← rdom_relConv, rdom_le_iff_eq_relComp hp, relConv_eq_iff_eq_relConv, relConv_relComp,
    hp.relConv_eq, relConv_relConv]

/-- Right coreflexive absorption reduces to right absorption on `rdom R`:
$R = R \circ p \iff R_> = R_> \circ p$. -/
theorem eq_relComp_iff_rdom_eq {A B : Obj} {R : Rel A B} {p : Rel B B}
    (hp : IsCoreflexive p) : R = relComp R p ↔ rdom R = relComp (rdom R) p := by
  rw [← rdom_le_iff_eq_relComp hp, (isCoreflexive_rdom R).relComp_eq_inf hp, left_eq_inf]

/-- Left coreflexive absorption reduces to left absorption on `ldom R`:
$R = p \circ R \iff R_< = p \circ R_<$. -/
theorem eq_relComp_iff_ldom_eq {A B : Obj} {R : Rel A B} {p : Rel A A}
    (hp : IsCoreflexive p) : R = relComp p R ↔ ldom R = relComp p (ldom R) := by
  rw [← ldom_le_iff_eq_relComp hp, hp.relComp_eq_inf (isCoreflexive_ldom R), inf_comm,
    left_eq_inf]

/-- Zero-domain characterization for `rdom`: $R_> = \bot \iff R = \bot$. -/
@[simp, grind =]
theorem rdom_eq_bot_iff {A B : Obj} {R : Rel A B} : rdom R = ⊥ ↔ R = ⊥ := by
  rw [← le_bot_iff, rdom_le_iff_eq_relComp isCoreflexive_bot, relComp_bot]

/-- Zero-domain characterization for `ldom`: $R_< = \bot \iff R = \bot$. -/
@[simp, grind =]
theorem ldom_eq_bot_iff {A B : Obj} {R : Rel A B} : ldom R = ⊥ ↔ R = ⊥ := by
  rw [← rdom_relConv, rdom_eq_bot_iff, relConv_eq_bot_iff]

/-- Right cylindrification (top-absorption) law across any object `C`:
$\top_{C,B} \circ R_> = \top_{C,A} \circ R$. -/
theorem top_relComp_rdom {A B : Obj} (C : Obj) (R : Rel A B) :
    relComp (⊤ : Rel C B) (rdom R) = relComp (⊤ : Rel C A) R := by
  refine le_antisymm ?_ ?_
  · calc
      relComp (⊤ : Rel C B) (rdom R)
        ≤ relComp (⊤ : Rel C B) (relComp (relConv R) R) :=
          relComp_mono_right ⊤ (rdom_le_relConv_relComp R)
      _ = relComp (relComp (⊤ : Rel C B) (relConv R)) R := (relComp_assoc _ _ _).symm
      _ ≤ relComp (⊤ : Rel C A) R := relComp_mono_left le_top R
  · calc
      relComp (⊤ : Rel C A) R
        = relComp (⊤ : Rel C A) (relComp R (rdom R)) := by rw [relComp_rdom_self]
      _ = relComp (relComp (⊤ : Rel C A) R) (rdom R) := (relComp_assoc _ _ _).symm
      _ ≤ relComp (⊤ : Rel C B) (rdom R) := relComp_mono_left le_top (rdom R)

/-- Left cylindrification (top-absorption) law across any object `C`:
$R_< \circ \top_{A,C} = R \circ \top_{B,C}$. -/
theorem ldom_relComp_top {A B : Obj} (C : Obj) (R : Rel A B) :
    relComp (ldom R) (⊤ : Rel A C) = relComp R (⊤ : Rel B C) := by
  apply relConv_inj.mp
  rw [relConv_relComp, relConv_top, (isCoreflexive_ldom R).relConv_eq, ← rdom_relConv,
    top_relComp_rdom C (relConv R), ← relConv_top, ← relConv_relComp]

/-- Right locality of the coreflexive right domain: $(R \circ S)_> = (R_> \circ S)_>$. -/
theorem rdom_relComp {A B C : Obj} (R : Rel A B) (S : Rel B C) :
    rdom (relComp R S) = rdom (relComp (rdom R) S) := by
  refine le_antisymm ?_ ?_
  · refine (rdom_le_iff_eq_relComp (isCoreflexive_rdom (relComp (rdom R) S))).mpr ?_
    calc
      relComp R S = relComp (relComp R (rdom R)) S := by rw [relComp_rdom_self]
      _ = relComp R (relComp (rdom R) S) := relComp_assoc _ _ _
      _ = relComp R (relComp (relComp (rdom R) S) (rdom (relComp (rdom R) S))) :=
        congrArg (relComp R) (relComp_rdom_self (relComp (rdom R) S)).symm
      _ = relComp (relComp R S) (rdom (relComp (rdom R) S)) := by
        rw [← relComp_assoc, ← relComp_assoc, relComp_rdom_self]
  · refine (rdom_le_iff_le_top_relComp (isCoreflexive_rdom (relComp R S))).mpr ?_
    have hRS : relComp R S ≤ relComp (⊤ : Rel A C) (rdom (relComp R S)) :=
      (rdom_le_iff_le_top_relComp (isCoreflexive_rdom (relComp R S))).mp le_rfl
    calc
      relComp (rdom R) S ≤ relComp (relComp (relConv R) R) S :=
        relComp_mono_left (rdom_le_relConv_relComp R) S
      _ = relComp (relConv R) (relComp R S) := relComp_assoc _ _ _
      _ ≤ relComp (relConv R) (relComp (⊤ : Rel A C) (rdom (relComp R S))) :=
        relComp_mono_right (relConv R) hRS
      _ = relComp (relComp (relConv R) ⊤) (rdom (relComp R S)) := (relComp_assoc _ _ _).symm
      _ ≤ relComp (⊤ : Rel B C) (rdom (relComp R S)) := relComp_mono_left le_top _

/-- Left locality of the coreflexive left domain: $(R \circ S)_< = (R \circ S_<)_<$. -/
theorem ldom_relComp {A B C : Obj} (R : Rel A B) (S : Rel B C) :
    ldom (relComp R S) = ldom (relComp R (ldom S)) := by
  calc
    ldom (relComp R S) = rdom (relComp (relConv S) (relConv R)) := by
      rw [← rdom_relConv, relConv_relComp]
    _ = rdom (relComp (rdom (relConv S)) (relConv R)) := rdom_relComp _ _
    _ = rdom (relComp (relConv (ldom S)) (relConv R)) := by
      rw [rdom_relConv, (isCoreflexive_ldom S).relConv_eq]
    _ = ldom (relComp R (ldom S)) := by rw [← relConv_relComp, rdom_relConv]

/-- The right domain of a composition is bounded above by the right domain of the right factor:
$(R \circ S)_> \le S_>$. -/
theorem rdom_relComp_le {A B C : Obj} (R : Rel A B) (S : Rel B C) :
    rdom (relComp R S) ≤ rdom S := by
  refine (rdom_le_iff_le_top_relComp (isCoreflexive_rdom S)).mpr ?_
  calc
    relComp R S = relComp R (relComp S (rdom S)) := congrArg (relComp R) (relComp_rdom_self S).symm
    _ = relComp (relComp R S) (rdom S) := (relComp_assoc _ _ _).symm
    _ ≤ relComp (⊤ : Rel A C) (rdom S) := relComp_mono_left le_top (rdom S)

/-- The left domain of a composition is bounded above by the left domain of the left factor:
$(R \circ S)_< \le R_<$. -/
theorem ldom_relComp_le {A B C : Obj} (R : Rel A B) (S : Rel B C) :
    ldom (relComp R S) ≤ ldom R := by
  simpa only [← rdom_relConv, relConv_relComp] using rdom_relComp_le (relConv S) (relConv R)

/-- Right coreflexive domain distributes over binary joins: $(R \sqcup S)_> = R_> \sqcup S_>$. -/
theorem rdom_sup {A B : Obj} (R S : Rel A B) : rdom (R ⊔ S) = rdom R ⊔ rdom S := by
  refine le_antisymm ?_ (sup_le (rdom_mono le_sup_left) (rdom_mono le_sup_right))
  refine (rdom_le_iff_le_top_relComp ((isCoreflexive_rdom R).sup (isCoreflexive_rdom S))).mpr ?_
  rw [relComp_sup]
  exact sup_le
    (((rdom_le_iff_le_top_relComp (isCoreflexive_rdom R)).mp le_rfl).trans le_sup_left)
    (((rdom_le_iff_le_top_relComp (isCoreflexive_rdom S)).mp le_rfl).trans le_sup_right)

/-- Left coreflexive domain distributes over binary joins: $(R \sqcup S)_< = R_< \sqcup S_<$. -/
theorem ldom_sup {A B : Obj} (R S : Rel A B) : ldom (R ⊔ S) = ldom R ⊔ ldom S := by
  rw [← rdom_relConv, relConv_sup, rdom_sup, rdom_relConv, rdom_relConv]

end DomainOperators

/-! ### Functionality, Injectivity, and Bijections -/

section Functionality

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- A relation `R : Rel A B` is *functional* (left-functional) if $R \circ R^\smile = R_<$. -/
@[expose]
def IsFunctional {A B : Obj} (R : Rel A B) : Prop := relComp R (relConv R) = ldom R

/-- Definitional unfolding of `IsFunctional`. -/
theorem isFunctional_def {A B : Obj} (R : Rel A B) :
    IsFunctional R = (relComp R (relConv R) = ldom R) := rfl

/-- Characterization of `IsFunctional` in terms of `ldom`. -/
@[simp, grind =]
theorem isFunctional_iff {A B : Obj} {R : Rel A B} :
    IsFunctional R ↔ relComp R (relConv R) = ldom R := Iff.rfl

/-- Inequality characterization of functionality: $R \circ R^\smile \le \mathbb{I}_A$. -/
theorem isFunctional_iff_le_relId {A B : Obj} {R : Rel A B} :
    IsFunctional R ↔ relComp R (relConv R) ≤ relId A := by
  rw [isFunctional_iff, ldom_def, right_eq_inf]

/-- For a functional relation `R`, $R \circ R^\smile = R_<$. -/
theorem IsFunctional.relComp_relConv {A B : Obj} {R : Rel A B} (hR : IsFunctional R) :
    relComp R (relConv R) = ldom R := hR

/-- For a functional relation `R`, $R \circ R^\smile \le \mathbb{I}_A$. -/
theorem IsFunctional.relComp_relConv_le {A B : Obj} {R : Rel A B} (hR : IsFunctional R) :
    relComp R (relConv R) ≤ relId A := isFunctional_iff_le_relId.mp hR

/-- A relation `R : Rel A B` is *injective* (right-functional) if $R^\smile \circ R = R_>$. -/
@[expose]
def IsInjective {A B : Obj} (R : Rel A B) : Prop := relComp (relConv R) R = rdom R

/-- Definitional unfolding of `IsInjective`. -/
theorem isInjective_def {A B : Obj} (R : Rel A B) :
    IsInjective R = (relComp (relConv R) R = rdom R) := rfl

/-- Characterization of `IsInjective` in terms of `rdom`. -/
@[simp, grind =]
theorem isInjective_iff {A B : Obj} {R : Rel A B} :
    IsInjective R ↔ relComp (relConv R) R = rdom R := Iff.rfl

/-- Inequality characterization of injectivity: $R^\smile \circ R \le \mathbb{I}_B$. -/
theorem isInjective_iff_le_relId {A B : Obj} {R : Rel A B} :
    IsInjective R ↔ relComp (relConv R) R ≤ relId B := by
  rw [isInjective_iff, rdom_def, right_eq_inf]

/-- For an injective relation `R`, $R^\smile \circ R = R_>$. -/
theorem IsInjective.relConv_relComp {A B : Obj} {R : Rel A B} (hR : IsInjective R) :
    relComp (relConv R) R = rdom R := hR

/-- For an injective relation `R`, $R^\smile \circ R \le \mathbb{I}_B$. -/
theorem IsInjective.relConv_relComp_le {A B : Obj} {R : Rel A B} (hR : IsInjective R) :
    relComp (relConv R) R ≤ relId B := isInjective_iff_le_relId.mp hR

/-- A relation `R : Rel A B` is a *bijection* if it is both functional and injective. -/
@[expose]
def IsBijection {A B : Obj} (R : Rel A B) : Prop := IsFunctional R ∧ IsInjective R

/-- Definitional unfolding of `IsBijection`. -/
theorem isBijection_def {A B : Obj} (R : Rel A B) :
    IsBijection R = (IsFunctional R ∧ IsInjective R) := rfl

/-- Characterization of `IsBijection`: `IsBijection R ↔ IsFunctional R ∧ IsInjective R`. -/
@[grind =]
theorem isBijection_iff {A B : Obj} {R : Rel A B} :
    IsBijection R ↔ IsFunctional R ∧ IsInjective R := Iff.rfl

/-- Every bijection is functional. -/
theorem IsBijection.isFunctional {A B : Obj} {R : Rel A B} (hR : IsBijection R) :
    IsFunctional R := hR.1

/-- Every bijection is injective. -/
theorem IsBijection.isInjective {A B : Obj} {R : Rel A B} (hR : IsBijection R) :
    IsInjective R := hR.2

/-- The converse of `R` is functional if and only if `R` is injective. -/
@[simp high, grind =]
theorem isFunctional_relConv_iff {A B : Obj} {R : Rel A B} :
    IsFunctional (relConv R) ↔ IsInjective R := by
  rw [isFunctional_iff, relConv_relConv, ldom_relConv, isInjective_iff]

/-- The converse of `R` is injective if and only if `R` is functional. -/
@[simp high, grind =]
theorem isInjective_relConv_iff {A B : Obj} {R : Rel A B} :
    IsInjective (relConv R) ↔ IsFunctional R := by
  rw [isInjective_iff, relConv_relConv, rdom_relConv, isFunctional_iff]

/-- The converse of `R` is a bijection if and only if `R` is a bijection. -/
@[simp high, grind =]
theorem isBijection_relConv_iff {A B : Obj} {R : Rel A B} :
    IsBijection (relConv R) ↔ IsBijection R := by
  rw [isBijection_iff, isFunctional_relConv_iff, isInjective_relConv_iff, and_comm,
    isBijection_iff]

/-- Every coreflexive relation is functional. -/
theorem IsCoreflexive.isFunctional {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) :
    IsFunctional p := by
  rw [isFunctional_iff, hp.relConv_eq, hp.relComp_self, hp.ldom_eq]

/-- Every coreflexive relation is injective. -/
theorem IsCoreflexive.isInjective {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) :
    IsInjective p := by
  rw [isInjective_iff, hp.relConv_eq, hp.relComp_self, hp.rdom_eq]

/-- Every coreflexive relation is a bijection. -/
theorem IsCoreflexive.isBijection {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) :
    IsBijection p :=
  ⟨hp.isFunctional, hp.isInjective⟩

/-- Functional relations are closed under relational composition. -/
theorem IsFunctional.relComp {A B C : Obj} {R : Rel A B} {S : Rel B C}
    (hR : IsFunctional R) (hS : IsFunctional S) :
    IsFunctional (PaperLib.Order.RelationAlgebra.relComp R S) := by
  rw [isFunctional_iff_le_relId, PaperLib.Order.RelationAlgebra.relConv_relComp]
  calc
    PaperLib.Order.RelationAlgebra.relComp (PaperLib.Order.RelationAlgebra.relComp R S)
        (PaperLib.Order.RelationAlgebra.relComp (relConv S) (relConv R))
      = PaperLib.Order.RelationAlgebra.relComp R
          (PaperLib.Order.RelationAlgebra.relComp
            (PaperLib.Order.RelationAlgebra.relComp S (relConv S)) (relConv R)) := by
        rw [relComp_assoc, relComp_assoc]
    _ ≤ PaperLib.Order.RelationAlgebra.relComp R
          (PaperLib.Order.RelationAlgebra.relComp (relId B) (relConv R)) :=
        relComp_mono_right R (relComp_mono_left hS.relComp_relConv_le (relConv R))
    _ = PaperLib.Order.RelationAlgebra.relComp R (relConv R) := by rw [relId_relComp]
    _ ≤ relId A := hR.relComp_relConv_le

/-- Injective relations are closed under relational composition. -/
theorem IsInjective.relComp {A B C : Obj} {R : Rel A B} {S : Rel B C}
    (hR : IsInjective R) (hS : IsInjective S) :
    IsInjective (PaperLib.Order.RelationAlgebra.relComp R S) := by
  rw [← isFunctional_relConv_iff, PaperLib.Order.RelationAlgebra.relConv_relComp]
  exact (isFunctional_relConv_iff.mpr hS).relComp (isFunctional_relConv_iff.mpr hR)

/-- Bijections are closed under relational composition. -/
theorem IsBijection.relComp {A B C : Obj} {R : Rel A B} {S : Rel B C}
    (hR : IsBijection R) (hS : IsBijection S) :
    IsBijection (PaperLib.Order.RelationAlgebra.relComp R S) :=
  ⟨hR.isFunctional.relComp hS.isFunctional, hR.isInjective.relComp hS.isInjective⟩

end Functionality

/-! ### Partial Equivalence Relations and PER Domains -/

section PerDomains

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- A homogeneous relation `P : Rel A A` is a *partial equivalence relation* (*PER*) if it is
symmetric ($P = P^\smile$) and transitive ($P \circ P \le P$). -/
@[expose]
def IsPer {A : Obj} (P : Rel A A) : Prop := P = relConv P ∧ relComp P P ≤ P

/-- Definitional unfolding of `IsPer`. -/
theorem isPer_def {A : Obj} (P : Rel A A) : IsPer P = (P = relConv P ∧ relComp P P ≤ P) := rfl

/-- Characterization of `IsPer`: `IsPer P ↔ P = relConv P ∧ relComp P P ≤ P`. -/
@[grind =]
theorem isPer_iff {A : Obj} {P : Rel A A} : IsPer P ↔ P = relConv P ∧ relComp P P ≤ P := Iff.rfl

/-- Every partial equivalence relation is symmetric under converse: $P^\smile = P$. -/
theorem IsPer.relConv_eq {A : Obj} {P : Rel A A} (hP : IsPer P) : relConv P = P := hP.1.symm

/-- Every partial equivalence relation is transitive: $P \circ P \le P$. -/
theorem IsPer.relComp_le {A : Obj} {P : Rel A A} (hP : IsPer P) : relComp P P ≤ P := hP.2

/-- Every partial equivalence relation is idempotent under composition: $P \circ P = P$. -/
theorem IsPer.relComp_self {A : Obj} {P : Rel A A} (hP : IsPer P) : relComp P P = P := by
  refine le_antisymm hP.relComp_le ?_
  calc
    P = relComp P (rdom P) := (relComp_rdom_self P).symm
    _ ≤ relComp P (relComp (relConv P) P) := relComp_mono_right P (rdom_le_relConv_relComp P)
    _ = relComp P (relComp P P) := by rw [hP.relConv_eq]
    _ ≤ relComp P P := relComp_mono_right P hP.relComp_le

/-- For any partial equivalence relation `P`, $P_> \le P$. -/
theorem IsPer.rdom_le {A : Obj} {P : Rel A A} (hP : IsPer P) : rdom P ≤ P := by
  calc
    rdom P ≤ relComp (relConv P) P := rdom_le_relConv_relComp P
    _ = P := by rw [hP.relConv_eq, hP.relComp_self]

/-- For any partial equivalence relation `P`, $P_< = P_>$. -/
theorem IsPer.ldom_eq_rdom {A : Obj} {P : Rel A A} (hP : IsPer P) : ldom P = rdom P := by
  rw [← rdom_relConv, hP.relConv_eq]

/-- For any partial equivalence relation `P`, $P_< \le P$. -/
theorem IsPer.ldom_le {A : Obj} {P : Rel A A} (hP : IsPer P) : ldom P ≤ P := by
  rw [hP.ldom_eq_rdom]; exact hP.rdom_le

/-- Every coreflexive relation is a partial equivalence relation. -/
theorem IsCoreflexive.isPer {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) : IsPer p :=
  ⟨hp.relConv_eq.symm, hp.relComp_self.le⟩

/-- The bottom homogeneous relation $\bot$ is a partial equivalence relation. -/
theorem isPer_bot {A : Obj} : IsPer (⊥ : Rel A A) := isCoreflexive_bot.isPer

/-- The identity relation $\mathbb{I}_A$ is a partial equivalence relation. -/
theorem isPer_relId (A : Obj) : IsPer (relId (Rel := Rel) A) := (isCoreflexive_relId A).isPer

/-- The top homogeneous relation $\top$ is a partial equivalence relation. -/
theorem isPer_top {A : Obj} : IsPer (⊤ : Rel A A) := ⟨relConv_top.symm, le_top⟩

/-- Right PER domain $R_\succ = R_> \circ (R \backslash\!\!\backslash R)$ of `R : Rel A B`. -/
@[expose]
def perRdom {A B : Obj} (R : Rel A B) : Rel B B := relComp (rdom R) (symmUnder R R)

/-- Left PER domain $R_\prec = (R /\!\!/ R) \circ R_<$ of `R : Rel A B`. -/
@[expose]
def perLdom {A B : Obj} (R : Rel A B) : Rel A A := relComp (symmOver R R) (ldom R)

/-- Definitional unfolding of `perRdom`. -/
theorem perRdom_def {A B : Obj} (R : Rel A B) : perRdom R = relComp (rdom R) (symmUnder R R) := rfl

/-- Definitional unfolding of `perLdom`. -/
theorem perLdom_def {A B : Obj} (R : Rel A B) : perLdom R = relComp (symmOver R R) (ldom R) := rfl

private theorem symmUnder_relConv {A B C : Obj} (R : Rel B A) (S : Rel C A) :
    symmUnder (relConv R) (relConv S) = symmOver R S := by
  rw [symmUnder_def, symmOver_def, ← relConv_relOver, ← relConv_relOver, relConv_relConv, inf_comm]

/-- The coreflexive right domain of `perRdom R` equals `rdom R`: $(R_\succ)_> = R_>$. -/
@[simp, grind =]
theorem rdom_perRdom {A B : Obj} (R : Rel A B) : rdom (perRdom R) = rdom R := by
  calc
    rdom (perRdom R) = rdom (relComp (rdom R) (symmUnder R R)) := rfl
    _ = rdom (relComp R (symmUnder R R)) := (rdom_relComp R (symmUnder R R)).symm
    _ = rdom R := by rw [relComp_symmUnder_self]

/-- Kernel-domain commutation for the right PER domain:
$R_\succ = R_> \circ (R \backslash\!\!\backslash R) = (R \backslash\!\!\backslash R) \circ R_>$. -/
theorem perRdom_eq_symmUnder_relComp_rdom {A B : Obj} (R : Rel A B) :
    perRdom R = relComp (symmUnder R R) (rdom R) := by
  have habs : relComp (perRdom R) (rdom R) = perRdom R := by
    simpa only [rdom_perRdom] using relComp_rdom_self (perRdom R)
  have hconv : relConv (perRdom R) = relComp (symmUnder R R) (rdom R) := by
    rw [perRdom_def, relConv_relComp, relConv_symmUnder_self, (isCoreflexive_rdom R).relConv_eq]
  symm
  calc
    relComp (symmUnder R R) (rdom R) = relConv (perRdom R) := hconv.symm
    _ = relConv (relComp (perRdom R) (rdom R)) := by rw [habs]
    _ = relComp (relConv (rdom R)) (relConv (perRdom R)) := relConv_relComp _ _
    _ = relComp (rdom R) (relComp (symmUnder R R) (rdom R)) := by
      rw [(isCoreflexive_rdom R).relConv_eq, hconv]
    _ = relComp (perRdom R) (rdom R) := (relComp_assoc _ _ _).symm
    _ = perRdom R := habs

/-- The right PER domain of `relConv R` equals the left PER domain of `R`:
$(R^\smile)_\succ = R_\prec$. -/
@[simp, grind =]
theorem perRdom_relConv {A B : Obj} (R : Rel A B) : perRdom (relConv R) = perLdom R := by
  rw [perRdom_eq_symmUnder_relComp_rdom, rdom_relConv, symmUnder_relConv, perLdom_def]

/-- The left PER domain of `relConv R` equals the right PER domain of `R`:
$(R^\smile)_\prec = R_\succ$. -/
@[simp, grind =]
theorem perLdom_relConv {A B : Obj} (R : Rel A B) : perLdom (relConv R) = perRdom R := by
  rw [← perRdom_relConv, relConv_relConv]

/-- Kernel-domain commutation for the left PER domain:
$R_\prec = (R /\!\!/ R) \circ R_< = R_< \circ (R /\!\!/ R)$. -/
theorem perLdom_eq_ldom_relComp_symmOver {A B : Obj} (R : Rel A B) :
    perLdom R = relComp (ldom R) (symmOver R R) := by
  rw [← perRdom_relConv, perRdom_def, rdom_relConv, symmUnder_relConv]

/-- For every relation `R`, its right PER domain `perRdom R` is a partial equivalence relation. -/
theorem isPer_perRdom {A B : Obj} (R : Rel A B) : IsPer (perRdom R) := by
  refine ⟨?_, le_of_eq ?_⟩
  · rw [perRdom_def, relConv_relComp, relConv_symmUnder_self, (isCoreflexive_rdom R).relConv_eq,
      ← perRdom_eq_symmUnder_relComp_rdom, perRdom_def]
  · calc
      relComp (perRdom R) (perRdom R)
        = relComp (relComp (rdom R) (symmUnder R R)) (relComp (rdom R) (symmUnder R R)) := rfl
      _ = relComp (rdom R) (relComp (relComp (symmUnder R R) (rdom R)) (symmUnder R R)) := by
        rw [relComp_assoc, ← relComp_assoc (symmUnder R R)]
      _ = relComp (relComp (rdom R) (rdom R)) (relComp (symmUnder R R) (symmUnder R R)) := by
        rw [← perRdom_eq_symmUnder_relComp_rdom, perRdom_def, relComp_assoc, relComp_assoc]
      _ = perRdom R := by
        rw [(isCoreflexive_rdom R).relComp_self, symmUnder_self_relComp_self, perRdom_def]

/-- For every relation `R`, its left PER domain `perLdom R` is a partial equivalence relation. -/
theorem isPer_perLdom {A B : Obj} (R : Rel A B) : IsPer (perLdom R) := by
  rw [← perRdom_relConv]; exact isPer_perRdom (relConv R)

/-- The coreflexive left domain of `perRdom R` equals `rdom R`: $(R_\succ)_< = R_>$. -/
@[simp, grind =]
theorem ldom_perRdom {A B : Obj} (R : Rel A B) : ldom (perRdom R) = rdom R := by
  rw [(isPer_perRdom R).ldom_eq_rdom, rdom_perRdom]

/-- The coreflexive left domain of `perLdom R` equals `ldom R`: $(R_\prec)_< = R_<$. -/
@[simp, grind =]
theorem ldom_perLdom {A B : Obj} (R : Rel A B) : ldom (perLdom R) = ldom R := by
  rw [← perRdom_relConv, ldom_perRdom, rdom_relConv]

/-- The coreflexive right domain of `perLdom R` equals `ldom R`: $(R_\prec)_> = R_<$. -/
@[simp, grind =]
theorem rdom_perLdom {A B : Obj} (R : Rel A B) : rdom (perLdom R) = ldom R := by
  rw [← perRdom_relConv, rdom_perRdom, rdom_relConv]

/-- The coreflexive right domain is bounded above by the right PER domain: $R_> \le R_\succ$. -/
theorem rdom_le_perRdom {A B : Obj} (R : Rel A B) : rdom R ≤ perRdom R := by
  simpa only [rdom_perRdom] using (isPer_perRdom R).rdom_le

/-- The coreflexive left domain is bounded above by the left PER domain: $R_< \le R_\prec$. -/
theorem ldom_le_perLdom {A B : Obj} (R : Rel A B) : ldom R ≤ perLdom R := by
  simpa only [ldom_perLdom] using (isPer_perLdom R).ldom_le

/-- Right absorption of `R` by its right PER domain: $R \circ R_\succ = R$. -/
@[simp, grind =]
theorem relComp_perRdom {A B : Obj} (R : Rel A B) : relComp R (perRdom R) = R := by
  rw [perRdom_def, ← relComp_assoc, relComp_rdom_self, relComp_symmUnder_self]

/-- Left absorption of `R` by its left PER domain: $R_\prec \circ R = R$. -/
@[simp, grind =]
theorem perLdom_relComp {A B : Obj} (R : Rel A B) : relComp (perLdom R) R = R := by
  rw [perLdom_def, relComp_assoc, ldom_relComp_self, symmOver_self_relComp]

/-- Leastness of `perRdom R` among partial equivalence relations `P` absorbing `R` on the right:
$R = R \circ P \iff R_\succ = R_\succ \circ P$. -/
theorem eq_relComp_iff_perRdom_eq {A B : Obj} {R : Rel A B} {P : Rel B B} (hP : IsPer P) :
    R = relComp R P ↔ perRdom R = relComp (perRdom R) P := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ ?_⟩
  · have hrdom : rdom R ≤ P := by
      have hRP : R = relComp R (rdom P) := by
        calc
          R = relComp R P := h
          _ = relComp R (relComp P (rdom P)) := by rw [relComp_rdom_self]
          _ = relComp (relComp R P) (rdom P) := (relComp_assoc _ _ _).symm
          _ = relComp R (rdom P) := by rw [← h]
      exact ((rdom_le_iff_eq_relComp (isCoreflexive_rdom P)).mpr hRP).trans hP.rdom_le
    calc
      perRdom R = relComp (perRdom R) (rdom (perRdom R)) := (relComp_rdom_self _).symm
      _ = relComp (perRdom R) (rdom R) := by rw [rdom_perRdom]
      _ ≤ relComp (perRdom R) P := relComp_mono_right (perRdom R) hrdom
  · have hsub : P ≤ symmUnder R R := by
      rw [le_symmUnder_iff, hP.relConv_eq]
      exact ⟨h.symm.le, h.symm.le⟩
    calc
      relComp (perRdom R) P
        = relComp (rdom R) (relComp (symmUnder R R) P) := by rw [perRdom_def, relComp_assoc]
      _ ≤ relComp (rdom R) (relComp (symmUnder R R) (symmUnder R R)) :=
        relComp_mono_right (rdom R) (relComp_mono_right (symmUnder R R) hsub)
      _ = perRdom R := by rw [symmUnder_self_relComp_self, perRdom_def]
  · calc
      R = relComp R (perRdom R) := (relComp_perRdom R).symm
      _ = relComp R (relComp (perRdom R) P) := congrArg (relComp R) h
      _ = relComp (relComp R (perRdom R)) P := (relComp_assoc _ _ _).symm
      _ = relComp R P := by rw [relComp_perRdom]

/-- Leastness of `perLdom R` among partial equivalence relations `P` absorbing `R` on the left:
$R = P \circ R \iff R_\prec = P \circ R_\prec$. -/
theorem eq_relComp_iff_perLdom_eq {A B : Obj} {R : Rel A B} {P : Rel A A} (hP : IsPer P) :
    R = relComp P R ↔ perLdom R = relComp P (perLdom R) := by
  calc
    R = relComp P R ↔ relConv R = relComp (relConv R) P := by
      rw [← relConv_inj, relConv_relComp, hP.relConv_eq]
    _ ↔ perRdom (relConv R) = relComp (perRdom (relConv R)) P :=
      eq_relComp_iff_perRdom_eq hP
    _ ↔ perLdom R = relComp P (perLdom R) := by
      rw [perRdom_relConv, ← relConv_inj, relConv_relComp, hP.relConv_eq,
        (isPer_perLdom R).relConv_eq]

private theorem perRdom_eq_of_isPer {A : Obj} {P : Rel A A} (hP : IsPer P) : perRdom P = P := by
  refine le_antisymm ?_ ?_
  · calc
      perRdom P = relComp (rdom P) (symmUnder P P) := rfl
      _ ≤ relComp P (relUnder P P) := relComp_mono hP.rdom_le (symmUnder_le_relUnder P P)
      _ = P := relComp_relUnder_self P
  · have hsub : P ≤ symmUnder P P := by
      rw [le_symmUnder_iff, hP.relConv_eq]
      exact ⟨hP.relComp_le, hP.relComp_le⟩
    calc
      P = relComp (ldom P) P := (ldom_relComp_self P).symm
      _ = relComp (rdom P) P := by rw [hP.ldom_eq_rdom]
      _ ≤ relComp (rdom P) (symmUnder P P) := relComp_mono_right (rdom P) hsub
      _ = perRdom P := rfl

/-- Four-way characterization of partial equivalence relations: a homogeneous relation `R` is a
PER if and only if $R = R^\smile \circ R$, $R = R_\prec$, or $R = R_\succ$. -/
theorem isPer_tfae {A : Obj} (R : Rel A A) :
    List.TFAE
      [IsPer R,
       R = relComp (relConv R) R,
       R = perLdom R,
       R = perRdom R] := by
  tfae_have 1 → 2 := fun hR ↦ by rw [hR.relConv_eq, hR.relComp_self]
  tfae_have 2 → 1 := by
    intro h
    have hsymm : R = relConv R := by
      calc
        R = relComp (relConv R) R := h
        _ = relConv (relComp (relConv R) R) := by rw [relConv_relComp, relConv_relConv]
        _ = relConv R := congrArg relConv h.symm
    exact ⟨hsymm, (congrArg (fun X ↦ relComp X R) hsymm).trans_le h.symm.le⟩
  tfae_have 1 → 4 := fun hR ↦ (perRdom_eq_of_isPer hR).symm
  tfae_have 4 → 1 := fun h ↦ h ▸ isPer_perRdom R
  tfae_have 1 → 3 := fun hR ↦ by
    rw [← perRdom_relConv, hR.relConv_eq, perRdom_eq_of_isPer hR]
  tfae_have 3 → 1 := fun h ↦ h ▸ isPer_perLdom R
  tfae_finish

/-- Characterization of PERs via converse self-composition: $R = R^\smile \circ R$. -/
theorem isPer_iff_eq_relConv_relComp {A : Obj} {R : Rel A A} :
    IsPer R ↔ R = relComp (relConv R) R :=
  (isPer_tfae R).out 1 2

/-- Characterization of PERs as fixed points of `perLdom`: $R = R_\prec$. -/
theorem isPer_iff_eq_perLdom {A : Obj} {R : Rel A A} : IsPer R ↔ R = perLdom R :=
  (isPer_tfae R).out 1 3

/-- Characterization of PERs as fixed points of `perRdom`: $R = R_\succ$. -/
theorem isPer_iff_eq_perRdom {A : Obj} {R : Rel A A} : IsPer R ↔ R = perRdom R :=
  (isPer_tfae R).out 1 4

/-- Every partial equivalence relation equals its own left PER domain: $P_\prec = P$. -/
theorem IsPer.perLdom_eq {A : Obj} {P : Rel A A} (hP : IsPer P) : perLdom P = P :=
  (isPer_iff_eq_perLdom.mp hP).symm

/-- Every partial equivalence relation equals its own right PER domain: $P_\succ = P$. -/
theorem IsPer.perRdom_eq {A : Obj} {P : Rel A A} (hP : IsPer P) : perRdom P = P :=
  (isPer_iff_eq_perRdom.mp hP).symm

/-- Idempotence of the left PER domain operator: $(R_\prec)_\prec = R_\prec$. -/
@[simp, grind =]
theorem perLdom_perLdom {A B : Obj} (R : Rel A B) : perLdom (perLdom R) = perLdom R :=
  (isPer_perLdom R).perLdom_eq

/-- Right PER domain of a left PER domain: $(R_\prec)_\succ = R_\prec$. -/
@[simp, grind =]
theorem perRdom_perLdom {A B : Obj} (R : Rel A B) : perRdom (perLdom R) = perLdom R :=
  (isPer_perLdom R).perRdom_eq

/-- Left PER domain of a right PER domain: $(R_\succ)_\prec = R_\succ$. -/
@[simp, grind =]
theorem perLdom_perRdom {A B : Obj} (R : Rel A B) : perLdom (perRdom R) = perRdom R :=
  (isPer_perRdom R).perLdom_eq

/-- Idempotence of the right PER domain operator: $(R_\succ)_\succ = R_\succ$. -/
@[simp, grind =]
theorem perRdom_perRdom {A B : Obj} (R : Rel A B) : perRdom (perRdom R) = perRdom R :=
  (isPer_perRdom R).perRdom_eq

/-- Every coreflexive relation equals its own left PER domain: $p_\prec = p$. -/
theorem IsCoreflexive.perLdom_eq {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) : perLdom p = p :=
  hp.isPer.perLdom_eq

/-- Every coreflexive relation equals its own right PER domain: $p_\succ = p$. -/
theorem IsCoreflexive.perRdom_eq {A : Obj} {p : Rel A A} (hp : IsCoreflexive p) : perRdom p = p :=
  hp.isPer.perRdom_eq

end PerDomains

/-! ### Difunctions -/

section Difunctions

variable {Obj : Type u} {Rel : Obj → Obj → Type v}
  [∀ A B, CompleteDistribLattice (Rel A B)] [RelAlgebra Rel]

/-- A relation `R : Rel A B` is *difunctional* (or a *difunction*) if
$(R \circ R^\smile) \circ R \le R$. -/
@[expose]
def IsDifunctional {A B : Obj} (R : Rel A B) : Prop := relComp (relComp R (relConv R)) R ≤ R

/-- Definitional unfolding of `IsDifunctional`. -/
theorem isDifunctional_def {A B : Obj} (R : Rel A B) :
    IsDifunctional R = (relComp (relComp R (relConv R)) R ≤ R) := rfl

/-- Characterization of `IsDifunctional`: $(R \circ R^\smile) \circ R \le R$. -/
@[simp, grind =]
theorem isDifunctional_iff {A B : Obj} {R : Rel A B} :
    IsDifunctional R ↔ relComp (relComp R (relConv R)) R ≤ R := Iff.rfl

/-- Relational converse preserves and reflects difunctionality. -/
@[simp high, grind =]
theorem isDifunctional_relConv_iff {A B : Obj} {R : Rel A B} :
    IsDifunctional (relConv R) ↔ IsDifunctional R := by
  rw [isDifunctional_iff, isDifunctional_iff, ← relConv_le_relConv_iff, relConv_relComp,
    relConv_relComp, relConv_relConv, relComp_assoc]

private theorem le_relComp_relConv_relComp {A B : Obj} (R : Rel A B) :
    R ≤ relComp (relComp R (relConv R)) R := by
  calc
    R = relComp R (rdom R) := (relComp_rdom_self R).symm
    _ ≤ relComp R (relComp (relConv R) R) := relComp_mono_right R (rdom_le_relConv_relComp R)
    _ = relComp (relComp R (relConv R)) R := (relComp_assoc _ _ _).symm

private theorem rdom_relComp_relUnder_le {A B : Obj} (R : Rel A B) :
    relComp (rdom R) (relUnder R R) ≤ relComp (relConv R) R := by
  calc
    relComp (rdom R) (relUnder R R)
      ≤ relComp (relComp (relConv R) R) (relUnder R R) :=
        relComp_mono_left (rdom_le_relConv_relComp R) (relUnder R R)
    _ = relComp (relConv R) (relComp R (relUnder R R)) := relComp_assoc _ _ _
    _ = relComp (relConv R) R := by rw [relComp_relUnder_self]

private theorem relOver_relComp_ldom_le {A B : Obj} (R : Rel A B) :
    relComp (relOver R R) (ldom R) ≤ relComp R (relConv R) := by
  calc
    relComp (relOver R R) (ldom R)
      ≤ relComp (relOver R R) (relComp R (relConv R)) :=
        relComp_mono_right (relOver R R) (ldom_le_relComp_relConv R)
    _ = relComp (relComp (relOver R R) R) (relConv R) := (relComp_assoc _ _ _).symm
    _ = relComp R (relConv R) := by rw [relOver_self_relComp]

private theorem perRdom_eq_of_isDifunctional {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    perRdom R = relComp (relConv R) R := by
  refine le_antisymm
    ((relComp_mono_right (rdom R) (symmUnder_le_relUnder R R)).trans (rdom_relComp_relUnder_le R))
    ?_
  have hsub : relComp (relConv R) R ≤ symmUnder R R := by
    have hcomp : relComp R (relComp (relConv R) R) ≤ R := by rw [← relComp_assoc]; exact hR
    rw [le_symmUnder_iff, relConv_relComp, relConv_relConv]
    exact ⟨hcomp, hcomp⟩
  calc
    relComp (relConv R) R
      = relComp (relConv (relComp R (rdom R))) R :=
        congrArg (fun X ↦ relComp (relConv X) R) (relComp_rdom_self R).symm
    _ = relComp (relComp (rdom R) (relConv R)) R := by
        rw [relConv_relComp, (isCoreflexive_rdom R).relConv_eq]
    _ = relComp (rdom R) (relComp (relConv R) R) := relComp_assoc _ _ _
    _ ≤ relComp (rdom R) (symmUnder R R) := relComp_mono_right (rdom R) hsub
    _ = perRdom R := rfl

/-- Seven-way Riguet--Voermans characterization of difunctions: for every relation `R : Rel A B`,
difunctionality is equivalent to $R = (R \circ R^\smile) \circ R$,
$R_> \circ (R \backslash R) = R^\smile \circ R$, $R_\succ = R^\smile \circ R$,
$(R / R) \circ R_< = R \circ R^\smile$, $R_\prec = R \circ R^\smile$, and
$R = R \sqcap ((R \backslash R) / R)^\smile$. -/
theorem isDifunctional_tfae {A B : Obj} (R : Rel A B) :
    List.TFAE
      [IsDifunctional R,
       R = relComp (relComp R (relConv R)) R,
       relComp (rdom R) (relUnder R R) = relComp (relConv R) R,
       perRdom R = relComp (relConv R) R,
       relComp (relOver R R) (ldom R) = relComp R (relConv R),
       perLdom R = relComp R (relConv R),
       R = R ⊓ relConv (relOver (relUnder R R) R)] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ le_antisymm (le_relComp_relConv_relComp R) h, fun h ↦ h.symm.le⟩
  tfae_have 1 → 4 := perRdom_eq_of_isDifunctional
  tfae_have 4 → 3 := fun h4 ↦
    le_antisymm (rdom_relComp_relUnder_le R)
      (by rw [← h4]; exact relComp_mono_right (rdom R) (symmUnder_le_relUnder R R))
  tfae_have 3 → 1 := fun h3 ↦ by
    rw [isDifunctional_iff, relComp_assoc, ← h3, ← relComp_assoc, relComp_rdom_self,
      relComp_relUnder_self]
  tfae_have 1 → 6 := fun h ↦ by
    simpa only [perRdom_relConv, relConv_relConv] using
      perRdom_eq_of_isDifunctional (isDifunctional_relConv_iff.mpr h)
  tfae_have 6 → 5 := fun h6 ↦
    le_antisymm (relOver_relComp_ldom_le R)
      (by rw [← h6]; exact relComp_mono_left (symmOver_le_relOver R R) (ldom R))
  tfae_have 5 → 1 := fun h5 ↦ by
    rw [isDifunctional_iff, ← h5, relComp_assoc, ldom_relComp_self, relOver_self_relComp]
  tfae_have 1 ↔ 7 := by
    rw [left_eq_inf, le_relConv_iff, le_relOver_iff, le_relUnder_iff, ← relComp_assoc,
      ← isDifunctional_iff]
  tfae_finish

/-- Characterization of difunctions by the equation $R = (R \circ R^\smile) \circ R$. -/
theorem isDifunctional_iff_eq_relComp_relConv_relComp {A B : Obj} {R : Rel A B} :
    IsDifunctional R ↔ R = relComp (relComp R (relConv R)) R :=
  (isDifunctional_tfae R).out 1 2

/-- Self-triple-composition law for difunctions: $(R \circ R^\smile) \circ R = R$. -/
theorem IsDifunctional.relComp_relConv_relComp {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    relComp (relComp R (relConv R)) R = R :=
  (isDifunctional_iff_eq_relComp_relConv_relComp.mp hR).symm

/-- For a difunctional relation `R`, its right PER domain equals $R^\smile \circ R$. -/
theorem IsDifunctional.perRdom_eq {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    perRdom R = relComp (relConv R) R :=
  ((isDifunctional_tfae R).out 1 4).mp hR

/-- For a difunctional relation `R`, its left PER domain equals $R \circ R^\smile$. -/
theorem IsDifunctional.perLdom_eq {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    perLdom R = relComp R (relConv R) :=
  ((isDifunctional_tfae R).out 1 6).mp hR

/-- For a difunctional relation `R`, $R_> \circ (R \backslash R) = R^\smile \circ R$. -/
theorem IsDifunctional.rdom_relComp_relUnder {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    relComp (rdom R) (relUnder R R) = relComp (relConv R) R :=
  ((isDifunctional_tfae R).out 1 3).mp hR

/-- For a difunctional relation `R`, $(R / R) \circ R_< = R \circ R^\smile$. -/
theorem IsDifunctional.relOver_relComp_ldom {A B : Obj} {R : Rel A B} (hR : IsDifunctional R) :
    relComp (relOver R R) (ldom R) = relComp R (relConv R) :=
  ((isDifunctional_tfae R).out 1 5).mp hR

/-- Residual-diagonal characterization of difunctions:
$R$ is difunctional if and only if $R = R \sqcap ((R \backslash R) / R)^\smile$. -/
theorem isDifunctional_iff_eq_inf_relConv_diagonal {A B : Obj} {R : Rel A B} :
    IsDifunctional R ↔ R = R ⊓ relConv (relOver (relUnder R R) R) :=
  (isDifunctional_tfae R).out 1 7

/-- Every partial equivalence relation is difunctional. -/
theorem IsPer.isDifunctional {A : Obj} {P : Rel A A} (hP : IsPer P) : IsDifunctional P := by
  rw [isDifunctional_iff, hP.relConv_eq, hP.relComp_self, hP.relComp_self]

/-- Every functional relation is difunctional. -/
theorem IsFunctional.isDifunctional {A B : Obj} {R : Rel A B} (hR : IsFunctional R) :
    IsDifunctional R := by
  rw [isDifunctional_iff]
  simpa only [relId_relComp] using relComp_mono_left hR.relComp_relConv_le R

/-- Every injective relation is difunctional. -/
theorem IsInjective.isDifunctional {A B : Obj} {R : Rel A B} (hR : IsInjective R) :
    IsDifunctional R := by
  rw [isDifunctional_iff, relComp_assoc]
  simpa only [relComp_relId] using relComp_mono_right R hR.relConv_relComp_le

/-- Every bijection is difunctional. -/
theorem IsBijection.isDifunctional {A B : Obj} {R : Rel A B} (hR : IsBijection R) :
    IsDifunctional R :=
  hR.isFunctional.isDifunctional

end Difunctions

end PaperLib.Order.RelationAlgebra

end
