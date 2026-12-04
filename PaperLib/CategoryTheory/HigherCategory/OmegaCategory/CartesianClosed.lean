/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.OmegaCategory.InternalHom
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Cartesian Closure of Single-Sorted Higher Categories

This module establishes cartesian closure (`CategoryTheory.Closed` and
`CategoryTheory.MonoidalClosed`) for the bundled categories `CategoryTheory.OmegaPlusCat`,
`CategoryTheory.OmegaCat`, and `CategoryTheory.StrictNCat n` with respect to their chosen
finite-product cartesian monoidal structures. All constructions and proofs are carried out under
standard Lean axioms:

1. **Currying and Cartesian Closure of `OmegaPlusCat`**:
   Pointwise currying `PaperLib.CategoryTheory.OmegaPlusCat.curryAt` via universal evaluation out
   of $2_\omega$, its $\omega^+$-functoriality
   `PaperLib.CategoryTheory.OmegaPlusCat.isOmegaPlusFunctor_curryAt` into `internalHom A B`,
   bundled currying and uncurrying morphisms
   (`PaperLib.CategoryTheory.OmegaPlusCat.curryHom`,
   `PaperLib.CategoryTheory.OmegaPlusCat.uncurryHom`), their mutual inverses, the hom-set
   equivalence `PaperLib.CategoryTheory.OmegaPlusCat.curryEquiv`, and the `Closed` and
   `MonoidalClosed` instances on `OmegaPlusCat`.
2. **Inherited Cartesian Closure of `OmegaCat`**:
   The cellular internal hom `PaperLib.CategoryTheory.OmegaCat.internalHomObj` ($\mathrm{Cell}([A,
   B])$), exponential endofunctor `PaperLib.CategoryTheory.OmegaCat.expFunctor`, currying
   equivalence `PaperLib.CategoryTheory.OmegaCat.curryEquiv` via `forgetCellAdjunction`, `Closed`
   and `MonoidalClosed` instances on `OmegaCat`, and nontriviality of `internalHomObj A B`.
3. **Inherited Cartesian Closure of `StrictNCat n`**:
   The $n$-truncated internal hom `PaperLib.CategoryTheory.StrictNCat.internalHomObj`
   ($|\mathrm{Cell}([A, B])|_n$), exponential endofunctor
   `PaperLib.CategoryTheory.StrictNCat.expFunctor`, currying equivalence
   `PaperLib.CategoryTheory.StrictNCat.curryEquiv` via `forgetTruncAdjunction n`, `Closed` and
   `MonoidalClosed` instances on `StrictNCat n`, and nontriviality of `internalHomObj A B`.

## Main definitions

- `PaperLib.CategoryTheory.OmegaPlusCat.curryAt`,
  `PaperLib.CategoryTheory.OmegaPlusCat.uncurryHom`,
  `PaperLib.CategoryTheory.OmegaPlusCat.curryHom`,
  `PaperLib.CategoryTheory.OmegaPlusCat.curryEquiv`,
  `PaperLib.CategoryTheory.OmegaPlusCat.instClosed`,
  `PaperLib.CategoryTheory.OmegaPlusCat.instMonoidalClosed`: pointwise and bundled currying,
  hom-set adjunction equivalence, and cartesian closure for `OmegaPlusCat`.
- `PaperLib.CategoryTheory.OmegaCat.internalHomObj`,
  `PaperLib.CategoryTheory.OmegaCat.expFunctor`,
  `PaperLib.CategoryTheory.OmegaCat.curryEquiv`,
  `PaperLib.CategoryTheory.OmegaCat.instClosed`,
  `PaperLib.CategoryTheory.OmegaCat.instMonoidalClosed`: cellular internal hom, exponential
  endofunctor, currying equivalence, and cartesian closure for `OmegaCat`.
- `PaperLib.CategoryTheory.StrictNCat.internalHomObj`,
  `PaperLib.CategoryTheory.StrictNCat.expFunctor`,
  `PaperLib.CategoryTheory.StrictNCat.curryEquiv`,
  `PaperLib.CategoryTheory.StrictNCat.instClosed`,
  `PaperLib.CategoryTheory.StrictNCat.instMonoidalClosed`: $n$-truncated internal hom,
  exponential endofunctor, currying equivalence, and cartesian closure for `StrictNCat n`.

## Main results

- `PaperLib.CategoryTheory.OmegaPlusCat.curryAt_eval`,
  `PaperLib.CategoryTheory.OmegaPlusCat.curryAt_fn`,
  `PaperLib.CategoryTheory.OmegaPlusCat.isOmegaPlusFunctor_curryAt`,
  `PaperLib.CategoryTheory.OmegaPlusCat.isOmegaPlusFunctor_uncurry`,
  `PaperLib.CategoryTheory.OmegaPlusCat.uncurryHom_curryHom`,
  `PaperLib.CategoryTheory.OmegaPlusCat.curryHom_uncurryHom`,
  `PaperLib.CategoryTheory.OmegaPlusCat.ihom_eq`,
  `PaperLib.CategoryTheory.OmegaPlusCat.ihom_obj`: $\omega^+$-functoriality and inverse laws of
  currying/uncurrying in `OmegaPlusCat`.
- `PaperLib.CategoryTheory.OmegaCat.internalHomObj_carrier`,
  `PaperLib.CategoryTheory.OmegaCat.internalHomObj_str`,
  `PaperLib.CategoryTheory.OmegaCat.expFunctor_obj`,
  `PaperLib.CategoryTheory.OmegaCat.expFunctor_map_fn_val`,
  `PaperLib.CategoryTheory.OmegaCat.ihom_eq`,
  `PaperLib.CategoryTheory.OmegaCat.ihom_obj`,
  `PaperLib.CategoryTheory.OmegaCat.instNontrivialInternalHomObj`: carrier and functor calculus
  and nontriviality of `OmegaCat.internalHomObj`.
- `PaperLib.CategoryTheory.StrictNCat.internalHomObj_carrier`,
  `PaperLib.CategoryTheory.StrictNCat.internalHomObj_str`,
  `PaperLib.CategoryTheory.StrictNCat.expFunctor_obj`,
  `PaperLib.CategoryTheory.StrictNCat.expFunctor_map_fn_val`,
  `PaperLib.CategoryTheory.StrictNCat.ihom_eq`,
  `PaperLib.CategoryTheory.StrictNCat.ihom_obj`,
  `PaperLib.CategoryTheory.StrictNCat.instNontrivialInternalHomObj`: carrier and functor calculus
  and nontriviality of `StrictNCat.internalHomObj`.

## References

- R. Street, *The algebra of oriented simplexes*, J. Pure Appl. Algebra **49** (1987), no. 3,
  283–335.
- T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Series **298**,
  Cambridge University Press, 2004, Chapters 1–2, ISBN 978-0-521-53215-0.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1998, Chapter IV, ISBN 978-0-387-98403-2.
- [E. Riehl, *Category theory in context*][riehl2017], Dover Publications, 2017, Chapters 1 and 4,
  ISBN 048680903X.

## Tags

omega-category, strict n-category, cartesian closed category, internal hom, Street
-/

public section

open CategoryTheory MonoidalCategory

namespace PaperLib.CategoryTheory

universe u

namespace OmegaPlusCat

open _root_.CategoryTheory.OmegaPlusCat
  (Hom InternalHomCarrier internalHom internalHomComp internalHomComp_eval internalHomLevel
    internalHomLevel_src internalHomLevel_tgt internalHomObj internalHomSrc internalHomSrc_eval
    internalHomTgt internalHomTgt_eval internalHom_level internalHom_src internalHom_tgt
    isPastingComposable_of_src_eq_tgt prodObj prodSnd)

section CurryingAndClosure

/-- Curry an $\omega^+$-functor `Φ : prodObj A C ⟶ B` at a fixed element `c : C` into an element
of `InternalHomCarrier A B` sending `(a, z)` to `Φ.fn (a, twoOmegaEval C.str c z)`. -/
@[expose]
def curryAt {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Φ : prodObj A C ⟶ B) (c : C) :
    InternalHomCarrier A B :=
  InternalHomCarrier.ofEval
    (fun p ↦ Φ.fn (p.1, twoOmegaEval C.str c p.2))
    ((isOmegaPlusFunctor_prodMk (isOmegaPlusFunctor_fst A.str twoOmega)
      ((isOmegaPlusFunctor_snd A.str twoOmega).comp
        (isOmegaPlusFunctor_twoOmegaEval C.str c))).comp Φ.isFunctor)

/-- Pointwise evaluation of `OmegaPlusCat.curryAt Φ c` on `A × TwoOmega`. -/
@[simp, grind =]
lemma curryAt_eval {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Φ : prodObj A C ⟶ B)
    (c : C) (a : A) (z : TwoOmega) :
    InternalHomCarrier.eval (curryAt Φ c) (a, z) = Φ.fn (a, twoOmegaEval C.str c z) := rfl

/-- Underlying cell map evaluation of `OmegaPlusCat.curryAt Φ c` on `A × ULift TwoOmega`. -/
@[simp, grind =]
lemma curryAt_fn {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Φ : prodObj A C ⟶ B)
    (c : C) (p : A × ULift.{u} TwoOmega) :
    (curryAt Φ c).fn p = Φ.fn (p.1, twoOmegaEval C.str c p.2.down) := rfl

private lemma curryAt_map_comp {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    (Φ : prodObj A C ⟶ B) (n : ℕ) {c₁ c₂ : C} (hc : C.str.src n c₁ = C.str.tgt n c₂)
    (h' : internalHomSrc n (curryAt Φ c₁) = internalHomTgt n (curryAt Φ c₂)) :
    curryAt Φ (C.str.comp n c₁ c₂ hc) =
      internalHomComp n (curryAt Φ c₁) (curryAt Φ c₂) h' := by
  refine InternalHomCarrier.ext_eval fun a z ↦ ?_
  rw [curryAt_eval, internalHomComp_eval]
  cases hz : z.above n
  · -- Step 1: When `z` is at or below level `n`, `pastingMap` picks the matching face cell.
    rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
    · rw [pastingMap_cell_lt_eq_F n _ _ _ _ _ a ε hlt, curryAt_eval]
      cases ε
      · rw [twoOmegaEval_cell_false, twoOmegaEval_cell_false, C.str.src_low_comp_high hlt hc]
      · rw [twoOmegaEval_cell_true, twoOmegaEval_cell_true, C.str.tgt_low_comp_high hlt hc]
    · rw [pastingMap_cell_false_n n _ _ _ _ _ a, curryAt_eval, twoOmegaEval_cell_false,
        twoOmegaEval_cell_false, C.str.src_comp n hc]
    · rw [pastingMap_cell_true_n n _ _ _ _ _ a, curryAt_eval, twoOmegaEval_cell_true,
        twoOmegaEval_cell_true, C.str.tgt_comp_eq n hc]
  · -- Step 2: When `z` is strictly above `n`, lift composition into `A × C` via `a = a ∘ₙ sₙ a`.
    rw [pastingMap_of_above_true n _ _ _ _ _ a hz]
    have hz_comp : ∃ hz₁₂ : C.str.src n (twoOmegaEval C.str c₁ z) =
          C.str.tgt n (twoOmegaEval C.str c₂ z),
        twoOmegaEval C.str (C.str.comp n c₁ c₂ hc) z =
          C.str.comp n (twoOmegaEval C.str c₁ z) (twoOmegaEval C.str c₂ z) hz₁₂ := by
      cases z with
      | top => exact ⟨hc, rfl⟩
      | cell ε k =>
        have hnk : n < k := TwoOmega.lt_of_above_eq_true.mp hz
        cases ε
        · exact (C.str.twoCat hnk).exists_src_high_comp_low hc
        · exact (C.str.twoCat hnk).exists_tgt_high_comp_low hc
    rcases hz_comp with ⟨hz₁₂, hev_comp⟩
    have hpq : (A.str.prod C.str).src n (a, twoOmegaEval C.str c₁ z) =
        (A.str.prod C.str).tgt n (A.str.src n a, twoOmegaEval C.str c₂ z) := by
      rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, A.str.tgt_src]
      exact Prod.ext rfl hz₁₂
    have hcomp_prod : (⟨a, twoOmegaEval C.str (C.str.comp n c₁ c₂ hc) z⟩ : prodObj A C) =
        (prodObj A C).str.comp n (a, twoOmegaEval C.str c₁ z)
          (A.str.src n a, twoOmegaEval C.str c₂ z) hpq :=
      Prod.ext (A.str.comp_right_id n (A.str.tgt_src n a) _).symm hev_comp
    have hc_rhs : B.str.src n (Φ.fn (a, twoOmegaEval C.str c₁ z)) =
        B.str.tgt n (Φ.fn (A.str.src n a, twoOmegaEval C.str c₂ z)) :=
      pasting_comp_cond n _ _ (curryAt Φ c₁).isFunctor_eval
        (curryAt Φ c₂).isFunctor_eval (isPastingComposable_of_src_eq_tgt h') a hz
    exact (congrArg Φ.fn hcomp_prod).trans (Φ.isFunctor.map_comp n hpq hc_rhs)

/-- For every $\omega^+$-functor `Φ : prodObj A C ⟶ B`, the assignment `c ↦ curryAt Φ c` is an
$\omega^+$-functor from `C.str` to `internalHom A B`. -/
theorem isOmegaPlusFunctor_curryAt {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    (Φ : prodObj A C ⟶ B) :
    IsOmegaPlusFunctor C.str (internalHom A B) (curryAt Φ) := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [internalHom_level, isStreetOneFunctor_iff]
  refine ⟨fun c ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      rw [StreetOmegaPlusCat.level_src, internalHomLevel_src, internalHomSrc_eval,
        curryAt_eval, curryAt_eval, twoOmegaEval_twoOmegaCofaceSrcMap],
    fun c ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      rw [StreetOmegaPlusCat.level_tgt, internalHomLevel_tgt, internalHomTgt_eval,
        curryAt_eval, curryAt_eval, twoOmegaEval_twoOmegaCofaceTgtMap],
    fun c₁ c₂ hc₁₂ ↦ ?_⟩
  have hc : C.str.src n c₁ = C.str.tgt n c₂ := hc₁₂
  have h' : internalHomSrc n (curryAt Φ c₁) = internalHomTgt n (curryAt Φ c₂) :=
    InternalHomCarrier.ext_eval fun a z ↦ by
      rw [internalHomSrc_eval, internalHomTgt_eval, curryAt_eval, curryAt_eval,
        twoOmegaEval_twoOmegaCofaceSrcMap, twoOmegaEval_twoOmegaCofaceTgtMap, hc]
  exact ⟨h', curryAt_map_comp Φ n hc h'⟩

private lemma uncurry_map_src {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    {g : C → InternalHomCarrier A B} (hg : IsOmegaPlusFunctor C.str (internalHom A B) g)
    (k : ℕ) (p : A × C) :
    InternalHomCarrier.eval (g (C.str.src k p.2)) (A.str.src k p.1, .top) =
      B.str.src k (InternalHomCarrier.eval (g p.2) (p.1, .top)) := by
  have hsΨ := hg.map_src k p.2
  rw [internalHom_src] at hsΨ
  have hsΨ' := congrArg (fun H ↦ InternalHomCarrier.eval H (A.str.src k p.1, .top)) hsΨ
  rw [internalHomSrc_eval, twoOmegaCofaceSrcMap_top] at hsΨ'
  have hsF := (g p.2).isFunctor_eval.map_src k (p.1, .top)
  rw [StreetOmegaPlusCat.prod_src, twoOmega_src, twoOmegaSrc_top] at hsF
  exact hsΨ'.trans hsF

private lemma uncurry_map_tgt {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    {g : C → InternalHomCarrier A B} (hg : IsOmegaPlusFunctor C.str (internalHom A B) g)
    (k : ℕ) (p : A × C) :
    InternalHomCarrier.eval (g (C.str.tgt k p.2)) (A.str.tgt k p.1, .top) =
      B.str.tgt k (InternalHomCarrier.eval (g p.2) (p.1, .top)) := by
  have htΨ := hg.map_tgt k p.2
  rw [internalHom_tgt] at htΨ
  have htΨ' := congrArg (fun H ↦ InternalHomCarrier.eval H (A.str.tgt k p.1, .top)) htΨ
  rw [internalHomTgt_eval, twoOmegaCofaceTgtMap_top] at htΨ'
  have htF := (g p.2).isFunctor_eval.map_tgt k (p.1, .top)
  rw [StreetOmegaPlusCat.prod_tgt, twoOmega_tgt, twoOmegaTgt_top] at htF
  exact htΨ'.trans htF

private lemma uncurry_map_comp {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    {g : C → InternalHomCarrier A B} (hg : IsOmegaPlusFunctor C.str (internalHom A B) g)
    (k : ℕ) {p q : A × C}
    (hpq : ((A.str.prod C.str).level k).src p = ((A.str.prod C.str).level k).tgt q) :
    ∃ hB : B.str.src k (InternalHomCarrier.eval (g p.2) (p.1, .top)) =
        B.str.tgt k (InternalHomCarrier.eval (g q.2) (q.1, .top)),
      InternalHomCarrier.eval
          (g (((A.str.prod C.str).level k).comp p q hpq).2)
          ((((A.str.prod C.str).level k).comp p q hpq).1, .top) =
        B.str.comp k (InternalHomCarrier.eval (g p.2) (p.1, .top))
          (InternalHomCarrier.eval (g q.2) (q.1, .top)) hB := by
  -- Step 1: Project composability to `A` and `C`, and unfold `g (p₂ ∘ₖ q₂)` via `pastingMap`.
  have ha : A.str.src k p.1 = A.str.tgt k q.1 := by
    simpa only [StreetOmegaPlusCat.prod_level, StreetOneCat.prod_src, StreetOneCat.prod_tgt,
      StreetOmegaPlusCat.level_src, StreetOmegaPlusCat.level_tgt] using
      congrArg _root_.Prod.fst hpq
  have hc : C.str.src k p.2 = C.str.tgt k q.2 := by
    simpa only [StreetOmegaPlusCat.prod_level, StreetOneCat.prod_src, StreetOneCat.prod_tgt,
      StreetOmegaPlusCat.level_src, StreetOmegaPlusCat.level_tgt] using
      congrArg _root_.Prod.snd hpq
  obtain ⟨hcΨ, heΨ⟩ := hg.exists_map_comp k hc
  have hcΨ' : internalHomSrc k (g p.2) = internalHomTgt k (g q.2) := by
    rwa [internalHom_src, internalHom_tgt] at hcΨ
  have heΨ' : g (C.str.comp k p.2 q.2 hc) = internalHomComp k (g p.2) (g q.2) hcΨ' := heΨ
  have htop :=
    congrArg (fun H ↦ InternalHomCarrier.eval H (A.str.comp k p.1 q.1 ha, .top)) heΨ'
  rw [internalHomComp_eval, pastingMap_top] at htop
  -- Step 2: Factor `(p₁ ∘ₖ q₁, .top)` in `A × 2_ω` for `g p₂` and `(q₁, .top)` for `g q₂`.
  have hp1 : (A.str.prod twoOmega).src k (p.1, .top) =
      (A.str.prod twoOmega).tgt k (q.1, .cell false k) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, twoOmega_src, twoOmega_tgt,
      twoOmegaSrc_top, twoOmegaTgt_cell_le false le_rfl, ha]
  have hcomp1 : (A.str.prod twoOmega).comp k (p.1, .top) (q.1, .cell false k) hp1 =
      (A.str.comp k p.1 q.1 ha, .top) := by
    rw [StreetOmegaPlusCat.prod_comp]
    exact Prod.ext rfl
      (twoOmegaComp_of_ne (n := k) (a := .top) (.cell false k) fun h ↦ by cases h)
  obtain ⟨hcF, heF⟩ := (g p.2).isFunctor_eval.exists_map_comp k hp1
  rw [hcomp1] at heF
  have hp2 : (A.str.prod twoOmega).src k (q.1, .cell true k) =
      (A.str.prod twoOmega).tgt k (A.str.src k q.1, .top) := by
    rw [StreetOmegaPlusCat.prod_src, StreetOmegaPlusCat.prod_tgt, A.str.tgt_src, twoOmega_src,
      twoOmega_tgt, twoOmegaSrc_cell_le true le_rfl, twoOmegaTgt_top]
  have hcomp2 : (A.str.prod twoOmega).comp k (q.1, .cell true k) (A.str.src k q.1, .top) hp2 =
      (q.1, .top) := by
    rw [StreetOmegaPlusCat.prod_comp]
    exact Prod.ext (A.str.comp_right_id k (A.str.tgt_src k q.1) _) (twoOmegaComp_cell_true k .top)
  obtain ⟨hcG, heG⟩ := (g q.2).isFunctor_eval.exists_map_comp k hp2
  rw [hcomp2] at heG
  -- Step 3: Bridge `g p₂ (q₁, (0, k)) = g q₂ (q₁, (1, k))` and reassociate in `B`.
  have hm : InternalHomCarrier.eval (g p.2) (q.1, .cell false k) =
      InternalHomCarrier.eval (g q.2) (q.1, .cell true k) :=
    (isPastingComposable_of_src_eq_tgt hcΨ').at_n q.1
  have hsa : A.str.src k (A.str.comp k p.1 q.1 ha) = A.str.src k q.1 := A.str.src_comp k ha
  have hcF' : B.str.src k (InternalHomCarrier.eval (g p.2) (p.1, .top)) =
      B.str.tgt k (InternalHomCarrier.eval (g q.2) (q.1, .cell true k)) := by
    rwa [← hm]
  have hab_c : B.str.src k (B.str.comp k (InternalHomCarrier.eval (g p.2) (p.1, .top))
        (InternalHomCarrier.eval (g q.2) (q.1, .cell true k)) hcF') =
      B.str.tgt k (InternalHomCarrier.eval (g q.2) (A.str.src k q.1, .top)) := by
    rw [B.str.src_comp k hcF']
    exact hcG
  have ha_bc : B.str.src k (InternalHomCarrier.eval (g p.2) (p.1, .top)) =
      B.str.tgt k (B.str.comp k (InternalHomCarrier.eval (g q.2) (q.1, .cell true k))
        (InternalHomCarrier.eval (g q.2) (A.str.src k q.1, .top)) hcG) := by
    rw [B.str.tgt_comp_eq k hcG]
    exact hcF'
  have hB : B.str.src k (InternalHomCarrier.eval (g p.2) (p.1, .top)) =
      B.str.tgt k (InternalHomCarrier.eval (g q.2) (q.1, .top)) := by
    rwa [heG]
  have h1' : B.str.src k (B.str.comp k (InternalHomCarrier.eval (g p.2) (p.1, .top))
        (InternalHomCarrier.eval (g p.2) (q.1, .cell false k)) hcF) =
      B.str.tgt k (InternalHomCarrier.eval (g q.2) (A.str.src k q.1, .top)) := by
    rw [B.str.src_comp k hcF, hm]
    exact hcG
  refine ⟨hB, ?_⟩
  change InternalHomCarrier.eval (g (C.str.comp k p.2 q.2 hc)) (A.str.comp k p.1 q.1 ha, .top) =
    B.str.comp k (InternalHomCarrier.eval (g p.2) (p.1, .top))
      (InternalHomCarrier.eval (g q.2) (q.1, .top)) hB
  exact htop.trans ((StreetOmegaPlusCat.comp_congr_cells heF (by rw [hsa]) _ h1').trans
    ((StreetOmegaPlusCat.comp_congr_cells
        (StreetOmegaPlusCat.comp_congr_cells rfl hm hcF hcF') rfl h1' hab_c).trans
      ((B.str.comp_assoc' k hcF' hcG ha_bc hab_c).symm.trans
        (StreetOmegaPlusCat.comp_congr_cells rfl heG.symm ha_bc hB))))

/-- Uncurrying an $\omega^+$-functor `g : C → InternalHomCarrier A B` by evaluating at `(a, .top)`
defines an $\omega^+$-functor from `A.str.prod C.str` to `B.str`. -/
theorem isOmegaPlusFunctor_uncurry {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    {g : C → InternalHomCarrier A B} (hg : IsOmegaPlusFunctor C.str (internalHom A B) g) :
    IsOmegaPlusFunctor (A.str.prod C.str) B.str
      (fun p : A × C ↦ InternalHomCarrier.eval (g p.2) (p.1, .top)) := by
  rw [isOmegaPlusFunctor_iff]
  intro k
  rw [StreetOmegaPlusCat.prod_level, isStreetOneFunctor_iff]
  exact ⟨uncurry_map_src hg k, uncurry_map_tgt hg k, fun _ _ hpq ↦ uncurry_map_comp hg k hpq⟩

/-- Uncurry a morphism `Ψ : C ⟶ internalHomObj A B` into a morphism `prodObj A C ⟶ B` by
evaluating at `(a, .top)`. -/
@[expose]
def uncurryHom {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Ψ : C ⟶ internalHomObj A B) :
    prodObj A C ⟶ B :=
  Hom.mk' (X := prodObj A C) (Y := B)
    (fun p : A × C ↦ InternalHomCarrier.eval (Ψ.fn p.2) (p.1, .top))
    (isOmegaPlusFunctor_uncurry Ψ.isFunctor)

/-- Underlying cell map evaluation of `OmegaPlusCat.uncurryHom Ψ`. -/
@[simp, grind =]
lemma uncurryHom_fn {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Ψ : C ⟶ internalHomObj A B)
    (p : A × C) :
    (uncurryHom Ψ).fn p = InternalHomCarrier.eval (Ψ.fn p.2) (p.1, .top) := rfl

/-- Bundled curry morphism `C ⟶ internalHomObj A B` associated to `Φ : prodObj A C ⟶ B`. -/
@[expose]
def curryHom {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Φ : prodObj A C ⟶ B) :
    C ⟶ internalHomObj A B :=
  Hom.mk' (curryAt Φ) (isOmegaPlusFunctor_curryAt Φ)

/-- Underlying cell map evaluation of `OmegaPlusCat.curryHom Φ`. -/
@[simp, grind =]
lemma curryHom_fn {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}} (Φ : prodObj A C ⟶ B) (c : C) :
    (curryHom Φ).fn c = curryAt Φ c := rfl

/-- Uncurrying `curryHom Φ` recovers `Φ`. -/
@[simp, grind =]
theorem uncurryHom_curryHom {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    (Φ : prodObj A C ⟶ B) :
    uncurryHom (curryHom Φ) = Φ :=
  Hom.ext_fn (funext fun (p : A × C) ↦ by
    rw [uncurryHom_fn, curryHom_fn, curryAt_eval, twoOmegaEval_top])

/-- Currying `uncurryHom Ψ` recovers `Ψ`. -/
@[simp, grind =]
theorem curryHom_uncurryHom {A C B : _root_.CategoryTheory.OmegaPlusCat.{u}}
    (Ψ : C ⟶ internalHomObj A B) :
    curryHom (uncurryHom Ψ) = Ψ := by
  let g : C → InternalHomCarrier A B := Ψ.fn
  have hΨ : IsOmegaPlusFunctor C.str (internalHom A B) g := Ψ.isFunctor
  refine Hom.ext_fn (funext fun c ↦ InternalHomCarrier.ext_eval fun a z ↦ ?_)
  change InternalHomCarrier.eval (curryAt (uncurryHom Ψ) c) (a, z) =
    InternalHomCarrier.eval (g c) (a, z)
  rw [curryAt_eval, uncurryHom_fn]
  cases z with
  | top => rw [twoOmegaEval_top]
  | cell ε k =>
    cases ε
    · have hs := congrArg (fun H ↦ InternalHomCarrier.eval H (a, .top)) (hΨ.map_src k c)
      rw [internalHom_src, internalHomSrc_eval, twoOmegaCofaceSrcMap_top] at hs
      rw [twoOmegaEval_cell_false]
      exact hs
    · have ht := congrArg (fun H ↦ InternalHomCarrier.eval H (a, .top)) (hΨ.map_tgt k c)
      rw [internalHom_tgt, internalHomTgt_eval, twoOmegaCofaceTgtMap_top] at ht
      rw [twoOmegaEval_cell_true]
      exact ht

/-- Currying equivalence `((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B)` in `OmegaPlusCat.{u}`. -/
@[expose]
def curryEquiv (A C B : _root_.CategoryTheory.OmegaPlusCat.{u}) :
    ((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B) where
  toFun := curryHom
  invFun := uncurryHom
  left_inv := uncurryHom_curryHom
  right_inv := curryHom_uncurryHom

/-- Forward action of `OmegaPlusCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_apply (A C B : _root_.CategoryTheory.OmegaPlusCat.{u}) (Φ : (A ⊗ C) ⟶ B) :
    curryEquiv A C B Φ = curryHom Φ := rfl

/-- Inverse action of `OmegaPlusCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_symm_apply (A C B : _root_.CategoryTheory.OmegaPlusCat.{u})
    (Ψ : C ⟶ internalHomObj A B) :
    (curryEquiv A C B).symm Ψ = uncurryHom Ψ := rfl

/-- Every `A : OmegaPlusCat.{u}` is `Closed` in the cartesian monoidal category `OmegaPlusCat.{u}`
with right adjoint `OmegaPlusCat.expFunctor A`. -/
instance instClosed (A : _root_.CategoryTheory.OmegaPlusCat.{u}) : Closed A where
  rightAdj := _root_.CategoryTheory.OmegaPlusCat.expFunctor A
  adj := Adjunction.mkOfHomEquiv
    { homEquiv C B := curryEquiv A C B
      homEquiv_naturality_left_symm _ _ := Hom.ext_fn (funext fun _ ↦ rfl)
      homEquiv_naturality_right _ _ :=
        Hom.ext_fn (funext fun _ ↦ InternalHomCarrier.ext_eval fun _ _ ↦ rfl) }

/-- `OmegaPlusCat.{u}` is cartesian closed (`MonoidalClosed`). -/
instance instMonoidalClosed : MonoidalClosed _root_.CategoryTheory.OmegaPlusCat.{u} where

/-- The internal hom functor `ihom A` on `OmegaPlusCat.{u}` equals `expFunctor A`. -/
lemma ihom_eq (A : _root_.CategoryTheory.OmegaPlusCat.{u}) :
    ihom A = _root_.CategoryTheory.OmegaPlusCat.expFunctor A := rfl

/-- The internal hom object `A ⟶[OmegaPlusCat.{u}] B` equals `internalHomObj A B`. -/
lemma ihom_obj (A B : _root_.CategoryTheory.OmegaPlusCat.{u}) :
    (A ⟶[_root_.CategoryTheory.OmegaPlusCat.{u}] B) = internalHomObj A B := rfl

end CurryingAndClosure

end OmegaPlusCat

namespace OmegaCat

open _root_.CategoryTheory.OmegaCat
  (cellFunctor forgetCellAdjunction forgetToOmegaPlusCat)

/-- Bundled internal hom $\omega$-category $[A, B]_\omega = \mathrm{Cell}([A, B])$ in
`OmegaCat.{u}`. -/
@[expose]
def internalHomObj (A B : _root_.CategoryTheory.OmegaCat.{u}) :
    _root_.CategoryTheory.OmegaCat.{u} :=
  cellFunctor.obj
    (_root_.CategoryTheory.OmegaPlusCat.internalHomObj A.toOmegaPlusCat B.toOmegaPlusCat)

/-- Underlying carrier type of `OmegaCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_carrier (A B : _root_.CategoryTheory.OmegaCat.{u}) :
    (internalHomObj A B).Carrier =
      (_root_.CategoryTheory.OmegaPlusCat.internalHom A.toOmegaPlusCat B.toOmegaPlusCat).CellSub :=
  rfl

/-- Underlying $\omega^+$-category structure of `OmegaCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_str (A B : _root_.CategoryTheory.OmegaCat.{u}) :
    (internalHomObj A B).str =
      (_root_.CategoryTheory.OmegaPlusCat.internalHom
        A.toOmegaPlusCat B.toOmegaPlusCat).cellSubCat := rfl

/-- Covariant internal hom functor `[A, -]_ω : OmegaCat.{u} ⥤ OmegaCat.{u}` obtained by composing
`OmegaPlusCat.expFunctor` with the cellular coreflector `cellFunctor`. -/
@[expose]
def expFunctor (A : _root_.CategoryTheory.OmegaCat.{u}) :
    _root_.CategoryTheory.OmegaCat.{u} ⥤ _root_.CategoryTheory.OmegaCat.{u} :=
  forgetToOmegaPlusCat ⋙
    _root_.CategoryTheory.OmegaPlusCat.expFunctor A.toOmegaPlusCat ⋙ cellFunctor

/-- Object action of `OmegaCat.expFunctor A`. -/
@[simp, grind =]
lemma expFunctor_obj (A B : _root_.CategoryTheory.OmegaCat.{u}) :
    (expFunctor A).obj B = internalHomObj A B := rfl

/-- Underlying morphism evaluation of `(OmegaCat.expFunctor A).map Φ`. -/
@[grind =]
lemma expFunctor_map_fn_val (A : _root_.CategoryTheory.OmegaCat.{u})
    {B B' : _root_.CategoryTheory.OmegaCat.{u}} (Φ : B ⟶ B') (F : internalHomObj A B) :
    (((expFunctor A).map Φ).fn F).val = F.val ≫ Φ := rfl

/-- Currying equivalence `((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B)` in `OmegaCat.{u}`. -/
@[expose]
def curryEquiv (A C B : _root_.CategoryTheory.OmegaCat.{u}) :
    ((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B) :=
  (OmegaPlusCat.curryEquiv A.toOmegaPlusCat C.toOmegaPlusCat B.toOmegaPlusCat).trans
    (forgetCellAdjunction.homEquiv C
      (_root_.CategoryTheory.OmegaPlusCat.internalHomObj A.toOmegaPlusCat B.toOmegaPlusCat))

/-- Forward action of `OmegaCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_apply (A C B : _root_.CategoryTheory.OmegaCat.{u}) (Φ : (A ⊗ C) ⟶ B) :
    curryEquiv A C B Φ =
      forgetCellAdjunction.homEquiv C
        (_root_.CategoryTheory.OmegaPlusCat.internalHomObj A.toOmegaPlusCat B.toOmegaPlusCat)
        (OmegaPlusCat.curryHom Φ) := rfl

/-- Inverse action of `OmegaCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_symm_apply (A C B : _root_.CategoryTheory.OmegaCat.{u})
    (Ψ : C ⟶ internalHomObj A B) :
    (curryEquiv A C B).symm Ψ =
      OmegaPlusCat.uncurryHom
        ((forgetCellAdjunction.homEquiv C
          (_root_.CategoryTheory.OmegaPlusCat.internalHomObj
            A.toOmegaPlusCat B.toOmegaPlusCat)).symm Ψ) := rfl

/-- Every `A : OmegaCat.{u}` is `Closed` in the cartesian monoidal category `OmegaCat.{u}` with
right adjoint `expFunctor A`. -/
instance instClosed (A : _root_.CategoryTheory.OmegaCat.{u}) : Closed A where
  rightAdj := expFunctor A
  adj := Adjunction.mkOfHomEquiv
    { homEquiv C B := curryEquiv A C B
      homEquiv_naturality_left_symm _ _ :=
        _root_.CategoryTheory.OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)
      homEquiv_naturality_right _ _ :=
        _root_.CategoryTheory.OmegaPlusCat.Hom.ext_fn (funext fun _ ↦
          Subtype.ext
            (_root_.CategoryTheory.OmegaPlusCat.InternalHomCarrier.ext_eval fun _ _ ↦ rfl)) }

/-- `OmegaCat.{u}` is cartesian closed (`MonoidalClosed`). -/
instance instMonoidalClosed : MonoidalClosed _root_.CategoryTheory.OmegaCat.{u} where

/-- The internal hom functor `ihom A` on `OmegaCat.{u}` equals `expFunctor A`. -/
lemma ihom_eq (A : _root_.CategoryTheory.OmegaCat.{u}) : ihom A = expFunctor A := rfl

/-- The internal hom object `A ⟶[OmegaCat.{u}] B` equals `internalHomObj A B`. -/
lemma ihom_obj (A B : _root_.CategoryTheory.OmegaCat.{u}) :
    (A ⟶[_root_.CategoryTheory.OmegaCat.{u}] B) = internalHomObj A B := rfl

/-- Whenever `A` is nonempty and `B` has a nontrivial underlying cell type,
`OmegaCat.internalHomObj A B` is nontrivial. -/
instance instNontrivialInternalHomObj (A B : _root_.CategoryTheory.OmegaCat.{u})
    [Nonempty A] [Nontrivial B] : Nontrivial (internalHomObj A B) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  have hcell : ∀ b : B,
      (_root_.CategoryTheory.OmegaPlusCat.internalHom
        A.toOmegaPlusCat B.toOmegaPlusCat).IsCell
        (_root_.CategoryTheory.OmegaPlusCat.prodSnd A.toOmegaPlusCat twoOmegaObj.{u} ≫
          (twoOmegaHomEquiv B.toOmegaPlusCat).symm b) := fun b ↦ by
    obtain ⟨m, hm⟩ := B.isOmegaCat.isCell b
    refine ⟨m, _root_.CategoryTheory.OmegaPlusCat.InternalHomCarrier.ext_eval fun _ z ↦ ?_⟩
    rw [_root_.CategoryTheory.OmegaPlusCat.internalHom_src,
      _root_.CategoryTheory.OmegaPlusCat.internalHomSrc_eval]
    exact (twoOmegaEval_twoOmegaCofaceSrcMap B.str b m z).trans
      (congrArg (fun x ↦ twoOmegaEval B.str x z) hm)
  refine ⟨⟨⟨_, hcell b₁⟩, ⟨_, hcell b₂⟩, fun h ↦ hb ?_⟩⟩
  have htop := congrArg
    (fun F : internalHomObj A B ↦ F.val.fn (a, ULift.up .top)) h
  exact (twoOmegaEval_top B.str b₁).symm.trans (htop.trans (twoOmegaEval_top B.str b₂))

end OmegaCat

namespace StrictNCat

open _root_.CategoryTheory.StrictNCat
  (forgetToOmegaCat forgetTruncAdjunction prodCone truncFunctor)

/-- Bundled internal hom strict $n$-category $[A, B]_n = |\mathrm{Cell}([A, B])|_n$ in
`StrictNCat.{u} n`. -/
@[expose]
def internalHomObj {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n) :
    _root_.CategoryTheory.StrictNCat.{u} n :=
  (truncFunctor n).obj (OmegaCat.internalHomObj A.toOmegaCat B.toOmegaCat)

/-- Underlying carrier type of `StrictNCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_carrier {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n) :
    (internalHomObj A B).Carrier =
      (_root_.CategoryTheory.OmegaPlusCat.internalHom
        A.toOmegaPlusCat B.toOmegaPlusCat).cellSubCat.TruncSub n := rfl

/-- Underlying $\omega^+$-category structure of `StrictNCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_str {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n) :
    (internalHomObj A B).str =
      (_root_.CategoryTheory.OmegaPlusCat.internalHom
        A.toOmegaPlusCat B.toOmegaPlusCat).cellSubCat.truncSubCat n := rfl

/-- Covariant internal hom functor `[A, -]_n : StrictNCat.{u} n ⥤ StrictNCat.{u} n` obtained by
composing `OmegaCat.expFunctor` with the $n$-truncation coreflector `truncFunctor n`. -/
@[expose]
def expFunctor {n : ℕ} (A : _root_.CategoryTheory.StrictNCat.{u} n) :
    _root_.CategoryTheory.StrictNCat.{u} n ⥤ _root_.CategoryTheory.StrictNCat.{u} n :=
  forgetToOmegaCat n ⋙ OmegaCat.expFunctor A.toOmegaCat ⋙ truncFunctor n

/-- Object action of `StrictNCat.expFunctor A`. -/
@[simp, grind =]
lemma expFunctor_obj {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n) :
    (expFunctor A).obj B = internalHomObj A B := rfl

/-- Underlying morphism evaluation of `(StrictNCat.expFunctor A).map Φ`. -/
@[grind =]
lemma expFunctor_map_fn_val {n : ℕ} (A : _root_.CategoryTheory.StrictNCat.{u} n)
    {B B' : _root_.CategoryTheory.StrictNCat.{u} n} (Φ : B ⟶ B') (F : internalHomObj A B) :
    (((expFunctor A).map Φ).fn F).val.val = F.val.val ≫ Φ := rfl

/-- Currying equivalence `((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B)` in `StrictNCat.{u} n`. -/
@[expose]
def curryEquiv {n : ℕ} (A C B : _root_.CategoryTheory.StrictNCat.{u} n) :
    ((A ⊗ C) ⟶ B) ≃ (C ⟶ internalHomObj A B) :=
  (OmegaCat.curryEquiv A.toOmegaCat C.toOmegaCat B.toOmegaCat).trans
    ((forgetTruncAdjunction n).homEquiv C
      (OmegaCat.internalHomObj A.toOmegaCat B.toOmegaCat))

/-- Forward action of `StrictNCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_apply {n : ℕ} (A C B : _root_.CategoryTheory.StrictNCat.{u} n)
    (Φ : (A ⊗ C) ⟶ B) :
    curryEquiv A C B Φ =
      (forgetTruncAdjunction n).homEquiv C (OmegaCat.internalHomObj A.toOmegaCat B.toOmegaCat)
        (OmegaCat.curryEquiv A.toOmegaCat C.toOmegaCat B.toOmegaCat Φ) := rfl

/-- Inverse action of `StrictNCat.curryEquiv`. -/
@[grind =]
lemma curryEquiv_symm_apply {n : ℕ} (A C B : _root_.CategoryTheory.StrictNCat.{u} n)
    (Ψ : C ⟶ internalHomObj A B) :
    (curryEquiv A C B).symm Ψ =
      (OmegaCat.curryEquiv A.toOmegaCat C.toOmegaCat B.toOmegaCat).symm
        (((forgetTruncAdjunction n).homEquiv C
          (OmegaCat.internalHomObj A.toOmegaCat B.toOmegaCat)).symm Ψ) := rfl

/-- Every `A : StrictNCat.{u} n` is `Closed` in the cartesian monoidal category `StrictNCat.{u} n`
with right adjoint `expFunctor A`. -/
instance instClosed {n : ℕ} (A : _root_.CategoryTheory.StrictNCat.{u} n) : Closed A where
  rightAdj := expFunctor A
  adj := Adjunction.mkOfHomEquiv
    { homEquiv C B := curryEquiv A C B
      homEquiv_naturality_left_symm _ _ :=
        _root_.CategoryTheory.OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)
      homEquiv_naturality_right _ _ :=
        _root_.CategoryTheory.OmegaPlusCat.Hom.ext_fn (funext fun _ ↦
          Subtype.ext (Subtype.ext
            (_root_.CategoryTheory.OmegaPlusCat.InternalHomCarrier.ext_eval fun _ _ ↦ rfl))) }

/-- `StrictNCat.{u} n` is cartesian closed (`MonoidalClosed`) for every `n : ℕ`. -/
instance instMonoidalClosed (n : ℕ) :
    MonoidalClosed (_root_.CategoryTheory.StrictNCat.{u} n) where

/-- The internal hom functor `ihom A` on `StrictNCat.{u} n` equals `expFunctor A`. -/
lemma ihom_eq {n : ℕ} (A : _root_.CategoryTheory.StrictNCat.{u} n) :
    ihom A = expFunctor A := rfl

/-- The internal hom object `A ⟶[StrictNCat.{u} n] B` equals `internalHomObj A B`. -/
lemma ihom_obj {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n) :
    (A ⟶[_root_.CategoryTheory.StrictNCat.{u} n] B) = internalHomObj A B := rfl

/-- Whenever `A` is nonempty and `B` has a nontrivial underlying cell type,
`StrictNCat.internalHomObj A B` is nontrivial. -/
instance instNontrivialInternalHomObj {n : ℕ} (A B : _root_.CategoryTheory.StrictNCat.{u} n)
    [Nonempty A] [Nontrivial B] : Nontrivial (internalHomObj A B) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  have hncell : ∀ b : B,
      (_root_.CategoryTheory.OmegaPlusCat.internalHom
        A.toOmegaPlusCat B.toOmegaPlusCat).IsNCell n
        (_root_.CategoryTheory.OmegaPlusCat.prodSnd A.toOmegaPlusCat twoOmegaObj.{u} ≫
          (twoOmegaHomEquiv B.toOmegaPlusCat).symm b) := fun b ↦ by
    refine _root_.CategoryTheory.OmegaPlusCat.InternalHomCarrier.ext_eval fun _ z ↦ ?_
    rw [_root_.CategoryTheory.OmegaPlusCat.internalHom_src,
      _root_.CategoryTheory.OmegaPlusCat.internalHomSrc_eval]
    exact (twoOmegaEval_twoOmegaCofaceSrcMap B.str b n z).trans
      (congrArg (fun x ↦ twoOmegaEval B.str x z) (B.isStrictNCat.isNCell b))
  refine ⟨⟨⟨⟨_, ⟨n, hncell b₁⟩⟩, Subtype.ext (hncell b₁)⟩,
    ⟨⟨_, ⟨n, hncell b₂⟩⟩, Subtype.ext (hncell b₂)⟩, fun h ↦ hb ?_⟩⟩
  have htop := congrArg
    (fun F : internalHomObj A B ↦ F.val.val.fn (a, ULift.up .top)) h
  exact (twoOmegaEval_top B.str b₁).symm.trans (htop.trans (twoOmegaEval_top B.str b₂))

-- Non-vacuity witness for cartesian closure of `StrictNCat.{u} n`: for every dimension `n : ℕ`,
-- there exists a nontrivial strict $n$-category `A` such that `internalHomObj A A` is nontrivial
-- and the two product projections `(A ⊗ A) ⟶ A` curry to distinct morphisms.
private theorem exists_nontrivial_curryEquiv (n : ℕ) :
    ∃ (A : _root_.CategoryTheory.StrictNCat.{u} n) (_ : Nontrivial A)
      (_ : Nontrivial (internalHomObj A A)) (Φ₁ Φ₂ : (A ⊗ A) ⟶ A),
      Φ₁ ≠ Φ₂ ∧ curryEquiv A A A Φ₁ ≠ curryEquiv A A A Φ₂ := by
  let A : _root_.CategoryTheory.StrictNCat.{u} n :=
    @_root_.CategoryTheory.StrictNCat.of.{u} n (ULift.{u} ℕ)
      (StreetOmegaPlusCat.discrete (ULift.{u} ℕ))
      (IsStrictNCat.mono (Nat.zero_le n) inferInstance)
  have hA : Nontrivial A :=
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (congrArg ULift.down h)⟩⟩
  let Φ₁ : (A ⊗ A) ⟶ A := (prodCone A A).fst
  let Φ₂ : (A ⊗ A) ⟶ A := (prodCone A A).snd
  have hne : Φ₁ ≠ Φ₂ := fun h ↦ by
    have hp := congrArg
      (fun F : (A ⊗ A) ⟶ A ↦ (F.fn (ULift.up 0, ULift.up 1)).down) h
    exact Nat.zero_ne_one hp
  exact ⟨A, hA, inferInstance, Φ₁, Φ₂, hne, (curryEquiv A A A).injective.ne hne⟩

end StrictNCat

end PaperLib.CategoryTheory
