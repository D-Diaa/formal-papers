module

public import PaperLib.Computability.TermRewriting.ACSignature

import Mathlib.Data.Set.Finite.Basic

/-!
# Term Purification and Modular Combined Rewrite Systems for Mixed AC Signatures

Recursive flattening and purification of ground terms and equations over mixed
associative-commutative (AC) and uninterpreted first-order signatures, conservative extension
for purified equational presentations, modular component equivalence for combined rewrite systems,
and concrete finite separation witnesses.

## Main declarations

* **Purification auxiliary constants and monomial flattening**: `FirstOrder.Language.PurifyAux`,
  `FirstOrder.Language.purifyHead`, `FirstOrder.Language.acSummands`,
  `FirstOrder.Language.acMonomial`.
* **Recursive purification and finiteness**: `FirstOrder.Language.purifyTerm`,
  `FirstOrder.Language.purifyTerm_isFinite`, `FirstOrder.Language.purifyEquations`,
  `FirstOrder.Language.purifyEquations_isFinite`.
* **Purification conservative extension and zero-arity sharpness**:
  `FirstOrder.Language.purifyEquations_conservative_extension`,
  `FirstOrder.Language.exists_purifiedEquations_conservative_extension`,
  `FirstOrder.Language.not_exists_purifiedEquations_conservative_extension_of_zero_arity`.
* **Modular component equivalence for purified presentations**: `FirstOrder.Language.acConstPairs`,
  `FirstOrder.Language.flatConstPairs`,
  `FirstOrder.Language.PurifiedEquations.acCongruenceClosure_eq_of_components`,
  `FirstOrder.Language.PurifiedEquations.acCongruenceClosure_eq_of_acCon_components`.
* **Non-vacuity and separation witnesses**:
  `FirstOrder.Language.witnessPurifiedEquations`,
  `FirstOrder.Language.witnessCombinedPurified`,
  `FirstOrder.Language.witnessCombinedPurified_acCongruenceClosure_eq`,
  `FirstOrder.Language.witnessPurifiedEquations_acCongruenceClosure`,
  `FirstOrder.Language.witnessPurifiedEquations_not_groundCongruenceClosure`,
  `FirstOrder.Language.exists_finite_purified_component_ac_separation`.

## Formalization notes

None.
-/

public section

universe u v w w'

namespace FirstOrder.Language

section PurificationDefinitions

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Canonical auxiliary constant symbol naming a ground subterm during purification. -/
@[ext]
structure PurifyAux (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    Type (max u v w) where
  /-- Underlying ground term named by this auxiliary constant. -/
  term : ACUninterpTerm F_AC F_U ar C

/-- Map a ground term `t` to its constant representative in `C ⊕ PurifyAux F_AC F_U ar C`. -/
def purifyHead : ACUninterpTerm F_AC F_U ar C → C ⊕ PurifyAux F_AC F_U ar C :=
  ACUninterpTerm.rec
    (fun c ↦ Sum.inl c)
    (fun h args _ ↦ Sum.inr ⟨acUninterp h args⟩)
    (fun f s₁ s₂ _ _ ↦ Sum.inr ⟨acBin f s₁ s₂⟩)

/-- Definitional expansion of `purifyHead`. -/
theorem purifyHead_def :
    (purifyHead (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) =
      ACUninterpTerm.rec (fun c ↦ Sum.inl c) (fun h args _ ↦ Sum.inr ⟨acUninterp h args⟩)
        (fun f s₁ s₂ _ _ ↦ Sum.inr ⟨acBin f s₁ s₂⟩) := by rfl

/-- Evaluation of `purifyHead` on a constant term `acConst c`. -/
@[simp] theorem purifyHead_acConst (c : C) :
    purifyHead (F_AC := F_AC) (F_U := F_U) (ar := ar) (acConst c) = Sum.inl c := by
  rw [purifyHead_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]

/-- Evaluation of `purifyHead` on an uninterpreted application `acUninterp h args`. -/
@[simp] theorem purifyHead_acUninterp (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    purifyHead (acUninterp h args) = Sum.inr ⟨acUninterp h args⟩ := by
  rw [purifyHead_def]; dsimp only; rw [ACUninterpTerm.rec_acUninterp]

/-- Evaluation of `purifyHead` on an AC binary application `acBin f s₁ s₂`. -/
@[simp] theorem purifyHead_acBin (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    purifyHead (acBin f s₁ s₂) = Sum.inr ⟨acBin f s₁ s₂⟩ := by
  rw [purifyHead_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]

/-- Maximal list of non-`f`-headed summands obtained by flattening top-level `acBin f` nodes. -/
noncomputable def acSummands (f : F_AC) :
    ACUninterpTerm F_AC F_U ar C → List (ACUninterpTerm F_AC F_U ar C) :=
  ACUninterpTerm.rec (fun c ↦ [acConst c]) (fun h args _ ↦ [acUninterp h args])
    (fun f' s₁ s₂ ih₁ ih₂ ↦ @ite _ (f' = f) (Classical.propDecidable _)
      (ih₁ ++ ih₂) [acBin f' s₁ s₂])

/-- Definitional expansion of `acSummands`. -/
theorem acSummands_def (f : F_AC) :
    (acSummands (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f) =
      ACUninterpTerm.rec (fun c ↦ [acConst c]) (fun h args _ ↦ [acUninterp h args])
        (fun f' s₁ s₂ ih₁ ih₂ ↦ @ite _ (f' = f) (Classical.propDecidable _)
          (ih₁ ++ ih₂) [acBin f' s₁ s₂]) := by rfl

/-- Evaluation of `acSummands f` on a constant term `acConst c`. -/
@[simp] theorem acSummands_acConst (f : F_AC) (c : C) :
    acSummands (F_AC := F_AC) (F_U := F_U) (ar := ar) f (acConst c) = [acConst c] := by
  rw [acSummands_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]

/-- Evaluation of `acSummands f` on an uninterpreted application `acUninterp h args`. -/
@[simp] theorem acSummands_acUninterp (f : F_AC) (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    acSummands f (acUninterp h args) = [acUninterp h args] := by
  rw [acSummands_def]; dsimp only; rw [ACUninterpTerm.rec_acUninterp]

/-- Evaluation of `acSummands f` on `acBin f s₁ s₂` with matching AC symbol `f`. -/
@[simp] theorem acSummands_acBin_self (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acSummands f (acBin f s₁ s₂) = acSummands f s₁ ++ acSummands f s₂ := by
  classical
  rw [acSummands_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `acSummands f` on `acBin f' s₁ s₂` when `f' ≠ f`. -/
@[simp] theorem acSummands_acBin_ne {f f' : F_AC} (hne : f' ≠ f)
    (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acSummands f (acBin f' s₁ s₂) = [acBin f' s₁ s₂] := by
  classical
  rw [acSummands_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Every term has a nonempty list of `f`-summands `acSummands f t`. -/
theorem acSummands_ne_nil (f : F_AC) (t : ACUninterpTerm F_AC F_U ar C) :
    acSummands f t ≠ [] := by
  induction t using ACUninterpTerm.induction with
  | const _ => simp
  | uninterp _ _ => simp
  | bin f' _ _ ih₁ _ =>
    by_cases hf : f' = f
    · subst hf; rw [acSummands_acBin_self]; exact List.append_ne_nil_of_left_ne_nil ih₁ _
    · rw [acSummands_acBin_ne hf]; exact List.cons_ne_nil _ _

/-- Flattened `f`-monomial over `C ⊕ PurifyAux F_AC F_U ar C` associated with term `t`. -/
noncomputable def acMonomial (f : F_AC) (t : ACUninterpTerm F_AC F_U ar C) :
    Multiset (C ⊕ PurifyAux F_AC F_U ar C) :=
  ((acSummands f t).map purifyHead : List (C ⊕ PurifyAux F_AC F_U ar C))

/-- Definitional expansion of `acMonomial`. -/
theorem acMonomial_def (f : F_AC) (t : ACUninterpTerm F_AC F_U ar C) :
    acMonomial f t = ((acSummands f t).map purifyHead : List (C ⊕ PurifyAux F_AC F_U ar C)) := by
  rfl

/-- Every flattened `f`-monomial `acMonomial f t` is nonempty. -/
theorem acMonomial_ne_zero (f : F_AC) (t : ACUninterpTerm F_AC F_U ar C) :
    acMonomial f t ≠ 0 := by
  rw [acMonomial_def, ne_eq, Multiset.coe_eq_zero, List.map_eq_nil_iff]
  exact acSummands_ne_nil f t

/-- Evaluation of `acMonomial f` on a constant term `acConst c`. -/
@[simp] theorem acMonomial_acConst (f : F_AC) (c : C) :
    acMonomial (F_AC := F_AC) (F_U := F_U) (ar := ar) f (acConst c) = {Sum.inl c} := by
  simp only [acMonomial_def, acSummands_acConst, List.map_cons, List.map_nil, purifyHead_acConst]
  rfl

/-- Evaluation of `acMonomial f` on an uninterpreted application `acUninterp h args`. -/
@[simp] theorem acMonomial_acUninterp (f : F_AC) (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    acMonomial f (acUninterp h args) = {Sum.inr ⟨acUninterp h args⟩} := by
  simp only [acMonomial_def, acSummands_acUninterp, List.map_cons, List.map_nil,
    purifyHead_acUninterp]
  rfl

/-- Evaluation of `acMonomial f` on `acBin f s₁ s₂` with matching AC symbol `f`. -/
@[simp] theorem acMonomial_acBin_self (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acMonomial f (acBin f s₁ s₂) = acMonomial f s₁ + acMonomial f s₂ := by
  simp only [acMonomial_def, acSummands_acBin_self, List.map_append, Multiset.coe_add]

/-- Evaluation of `acMonomial f` on `acBin f' s₁ s₂` when `f' ≠ f`. -/
@[simp] theorem acMonomial_acBin_ne {f f' : F_AC} (hne : f' ≠ f)
    (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acMonomial f (acBin f' s₁ s₂) = {Sum.inr ⟨acBin f' s₁ s₂⟩} := by
  simp only [acMonomial_def, acSummands_acBin_ne hne, List.map_cons, List.map_nil,
    purifyHead_acBin]; rfl

/-- Recursive purification of a ground term `t : ACUninterpTerm F_AC F_U ar C` into a
`PurifiedEquations` system over `C ⊕ PurifyAux F_AC F_U ar C`. -/
noncomputable def purifyTerm :
    ACUninterpTerm F_AC F_U ar C →
      PurifiedEquations F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) :=
  ACUninterpTerm.rec
    (fun _ ↦ ⟨∅, ∅, fun _ ↦ ∅, fun _ _ h ↦ False.elim h⟩)
    (fun h args ih ↦
      ⟨∅,
        (⋃ i : Fin (ar h), (ih i).flatEqs) ∪
          if hpos : 0 < ar h then
            {(⟨h, hpos, fun i ↦ purifyHead (args i)⟩, Sum.inr ⟨acUninterp h args⟩)}
          else ∅,
        fun g ↦ ⋃ i : Fin (ar h), (ih i).acEqs g,
        fun g r hr ↦ (ih (Set.mem_iUnion.mp hr).choose).acNonempty g r
          (Set.mem_iUnion.mp hr).choose_spec⟩)
    (fun f s₁ s₂ ih₁ ih₂ ↦
      ⟨∅,
        ih₁.flatEqs ∪ ih₂.flatEqs,
        fun g ↦ (ih₁.acEqs g ∪ ih₂.acEqs g) ∪
          @ite _ (g = f) (Classical.propDecidable _)
            {⟨acMonomial f (acBin f s₁ s₂), {Sum.inr ⟨acBin f s₁ s₂⟩}⟩} ∅,
        fun g r hr ↦ by
          rcases hr with (hr | hr) | hr
          · exact ih₁.acNonempty g r hr
          · exact ih₂.acNonempty g r hr
          · split_ifs at hr with hg
            · subst hg; rw [Set.mem_singleton_iff.mp hr]
              exact (TermRewriting.ACRule.isNonempty_iff).mpr
                ⟨acMonomial_ne_zero g (acBin g s₁ s₂), Multiset.singleton_ne_zero _⟩
            · exact False.elim hr⟩)

/-- Definitional expansion of `purifyTerm`. -/
theorem purifyTerm_def :
    (purifyTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) =
      ACUninterpTerm.rec
        (fun _ ↦ ⟨∅, ∅, fun _ ↦ ∅, fun _ _ h ↦ False.elim h⟩)
        (fun h args ih ↦
          ⟨∅,
            (⋃ i : Fin (ar h), (ih i).flatEqs) ∪
              if hpos : 0 < ar h then
                {(⟨h, hpos, fun i ↦ purifyHead (args i)⟩, Sum.inr ⟨acUninterp h args⟩)}
              else ∅,
            fun g ↦ ⋃ i : Fin (ar h), (ih i).acEqs g,
            fun g r hr ↦ (ih (Set.mem_iUnion.mp hr).choose).acNonempty g r
              (Set.mem_iUnion.mp hr).choose_spec⟩)
        (fun f s₁ s₂ ih₁ ih₂ ↦
          ⟨∅,
            ih₁.flatEqs ∪ ih₂.flatEqs,
            fun g ↦ (ih₁.acEqs g ∪ ih₂.acEqs g) ∪
              @ite _ (g = f) (Classical.propDecidable _)
                {⟨acMonomial f (acBin f s₁ s₂), {Sum.inr ⟨acBin f s₁ s₂⟩}⟩} ∅,
            fun g r hr ↦ by
              rcases hr with (hr | hr) | hr
              · exact ih₁.acNonempty g r hr
              · exact ih₂.acNonempty g r hr
              · split_ifs at hr with hg
                · subst hg; rw [Set.mem_singleton_iff.mp hr]
                  exact (TermRewriting.ACRule.isNonempty_iff).mpr
                    ⟨acMonomial_ne_zero g (acBin g s₁ s₂), Multiset.singleton_ne_zero _⟩
                · exact False.elim hr⟩) := by rfl

/-- Constant equations of `purifyTerm t` are always empty. -/
@[simp] theorem purifyTerm_constEqs (t : ACUninterpTerm F_AC F_U ar C) :
    (purifyTerm t).constEqs = ∅ := by
  induction t using ACUninterpTerm.induction with
  | const _ => rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]
  | uninterp _ _ _ => rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acUninterp]
  | bin _ _ _ _ _ => rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]

/-- Evaluation of `purifyTerm` on a constant term `acConst c`. -/
@[simp] theorem purifyTerm_acConst (c : C) :
    purifyTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) (acConst c) =
      ⟨∅, ∅, fun _ ↦ ∅, fun _ _ h ↦ False.elim h⟩ := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]

/-- Flat equations of `purifyTerm (acConst c)` are empty. -/
theorem purifyTerm_acConst_flatEqs (c : C) :
    (purifyTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) (acConst c)).flatEqs = ∅ := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]

/-- AC equations of `purifyTerm (acConst c)` are empty. -/
theorem purifyTerm_acConst_acEqs (c : C) (g : F_AC) :
    (purifyTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) (acConst c)).acEqs g = ∅ := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acConst]

/-- Flat equations of `purifyTerm (acUninterp h args)`. -/
@[simp] theorem purifyTerm_acUninterp_flatEqs (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (purifyTerm (acUninterp h args)).flatEqs =
      (⋃ i : Fin (ar h), (purifyTerm (args i)).flatEqs) ∪
        if hpos : 0 < ar h then
          {(⟨h, hpos, fun i ↦ purifyHead (args i)⟩, Sum.inr ⟨acUninterp h args⟩)}
        else ∅ := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acUninterp]

/-- AC equations of `purifyTerm (acUninterp h args)`. -/
@[simp] theorem purifyTerm_acUninterp_acEqs (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) (g : F_AC) :
    (purifyTerm (acUninterp h args)).acEqs g =
      ⋃ i : Fin (ar h), (purifyTerm (args i)).acEqs g := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acUninterp]

/-- Flat equations of `purifyTerm (acBin f s₁ s₂)`. -/
@[simp] theorem purifyTerm_acBin_flatEqs (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    (purifyTerm (acBin f s₁ s₂)).flatEqs = (purifyTerm s₁).flatEqs ∪ (purifyTerm s₂).flatEqs := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]

/-- AC equations of `purifyTerm (acBin f s₁ s₂)`. -/
@[simp] theorem purifyTerm_acBin_acEqs (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C)
    (g : F_AC) :
    (purifyTerm (acBin f s₁ s₂)).acEqs g =
      ((purifyTerm s₁).acEqs g ∪ (purifyTerm s₂).acEqs g) ∪
        @ite (Set (TermRewriting.ACRule (C ⊕ PurifyAux F_AC F_U ar C))) (g = f)
          (Classical.propDecidable _)
          {⟨acMonomial f (acBin f s₁ s₂), {Sum.inr ⟨acBin f s₁ s₂⟩}⟩} ∅ := by
  rw [purifyTerm_def]; dsimp only; rw [ACUninterpTerm.rec_acBin]

/-- Recursive purification `purifyTerm t` always produces a finite `PurifiedEquations` system. -/
theorem purifyTerm_isFinite (t : ACUninterpTerm F_AC F_U ar C) :
    (purifyTerm t).IsFinite := by
  classical
  induction t using ACUninterpTerm.induction with
  | const _ => simp [PurifiedEquations.isFinite_iff]
  | uninterp h args ih =>
    have ih' := fun i ↦ (PurifiedEquations.isFinite_iff).mp (ih i)
    rw [PurifiedEquations.isFinite_iff]
    refine ⟨by simp, ?_, ?_, fun g ↦ ?_⟩
    · rw [purifyTerm_acUninterp_flatEqs]
      refine (Set.finite_iUnion fun i ↦ (ih' i).2.1).union ?_; split_ifs <;> simp
    · have hset :
          {g : F_AC | ((purifyTerm (acUninterp h args)).acEqs g).Nonempty} =
            {g : F_AC | (⋃ i : Fin (ar h), (purifyTerm (args i)).acEqs g).Nonempty} := by
        simp_rw [purifyTerm_acUninterp_acEqs]
      rw [hset]
      exact (Set.finite_iUnion fun i ↦ (ih' i).2.2.1).subset fun g ⟨r, hr⟩ ↦
        Set.mem_iUnion_of_mem (Set.mem_iUnion.mp hr).choose
          ⟨r, (Set.mem_iUnion.mp hr).choose_spec⟩
    · rw [purifyTerm_acUninterp_acEqs]
      exact Set.finite_iUnion fun i ↦ (ih' i).2.2.2 g
  | bin f s₁ s₂ ih₁ ih₂ =>
    have h₁ := (PurifiedEquations.isFinite_iff).mp ih₁
    have h₂ := (PurifiedEquations.isFinite_iff).mp ih₂
    rw [PurifiedEquations.isFinite_iff]
    refine ⟨by simp, ?_, ?_, fun g ↦ ?_⟩
    · rw [purifyTerm_acBin_flatEqs]; exact h₁.2.1.union h₂.2.1
    · refine (Set.finite_singleton f |>.union (h₁.2.2.1.union h₂.2.2.1)).subset
        fun g ⟨r, hr⟩ ↦ ?_
      rw [purifyTerm_acBin_acEqs] at hr
      rcases hr with (hr | hr) | hr
      · exact Or.inr (Or.inl ⟨r, hr⟩)
      · exact Or.inr (Or.inr ⟨r, hr⟩)
      · split_ifs at hr with hgf
        · exact Or.inl (Set.mem_singleton_iff.mpr hgf)
        · exact False.elim hr
    · rw [purifyTerm_acBin_acEqs]
      refine ((h₁.2.2.2 g).union (h₂.2.2.2 g)).union ?_; split_ifs <;> simp

/-- Recursive purification of a set `S` of ground equations into a `PurifiedEquations` system
over `C ⊕ PurifyAux F_AC F_U ar C`. -/
noncomputable def purifyEquations
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    PurifiedEquations F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) where
  constEqs := (fun p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C ↦
    (purifyHead p.1, purifyHead p.2)) '' S
  flatEqs := ⋃ p ∈ S, (purifyTerm p.1).flatEqs ∪ (purifyTerm p.2).flatEqs
  acEqs := fun f ↦ ⋃ p ∈ S, (purifyTerm p.1).acEqs f ∪ (purifyTerm p.2).acEqs f
  acNonempty := fun f r hr ↦ by
    simp only [Set.mem_iUnion, Set.mem_union] at hr
    rcases hr with ⟨p, _, hr | hr⟩
    · exact (purifyTerm p.1).acNonempty f r hr
    · exact (purifyTerm p.2).acNonempty f r hr

/-- Definitional expansion of `purifyEquations`. -/
theorem purifyEquations_def
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    purifyEquations S =
      ⟨(fun p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C ↦
          (purifyHead p.1, purifyHead p.2)) '' S,
        ⋃ p ∈ S, (purifyTerm p.1).flatEqs ∪ (purifyTerm p.2).flatEqs,
        fun f ↦ ⋃ p ∈ S, (purifyTerm p.1).acEqs f ∪ (purifyTerm p.2).acEqs f,
        fun f r hr ↦ by
          simp only [Set.mem_iUnion, Set.mem_union] at hr
          rcases hr with ⟨p, _, hr | hr⟩
          · exact (purifyTerm p.1).acNonempty f r hr
          · exact (purifyTerm p.2).acNonempty f r hr⟩ := by rfl

/-- Constant equations of `purifyEquations S`. -/
@[simp] theorem purifyEquations_constEqs
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    (purifyEquations S).constEqs =
      (fun p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C ↦
        (purifyHead p.1, purifyHead p.2)) '' S := by rfl

/-- Flat equations of `purifyEquations S`. -/
@[simp] theorem purifyEquations_flatEqs
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    (purifyEquations S).flatEqs =
      ⋃ p ∈ S, (purifyTerm p.1).flatEqs ∪ (purifyTerm p.2).flatEqs := by rfl

/-- AC equations of `purifyEquations S`. -/
@[simp] theorem purifyEquations_acEqs
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) (f : F_AC) :
    (purifyEquations S).acEqs f =
      ⋃ p ∈ S, (purifyTerm p.1).acEqs f ∪ (purifyTerm p.2).acEqs f := by rfl

/-- Purification of a finite set of ground equations yields a finite `PurifiedEquations` system. -/
theorem purifyEquations_isFinite
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    (hS : S.Finite) : (purifyEquations S).IsFinite := by
  rw [PurifiedEquations.isFinite_iff]
  refine ⟨hS.image _,
    hS.biUnion fun p _ ↦
      ((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.1)).2.1.union
        ((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.2)).2.1,
    ?_, fun f ↦ hS.biUnion fun p _ ↦
      ((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.1)).2.2.2 f |>.union
        (((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.2)).2.2.2 f)⟩
  refine (hS.biUnion fun p _ ↦
    ((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.1)).2.2.1.union
      ((PurifiedEquations.isFinite_iff).mp (purifyTerm_isFinite p.2)).2.2.1).subset
    fun f ⟨r, hr⟩ ↦ ?_
  rw [purifyEquations_acEqs] at hr
  simp only [Set.mem_iUnion, Set.mem_union] at hr
  rcases hr with ⟨p, hp, hr | hr⟩
  · exact Set.mem_biUnion hp (Or.inl ⟨r, hr⟩)
  · exact Set.mem_biUnion hp (Or.inr ⟨r, hr⟩)

end PurificationDefinitions


section PurificationConservativeExtension

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

private lemma acMultisetTerm_congr {C' : Type w'} (f : F_AC) {m₁ m₂ : Multiset C'}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h : m₁ = m₂) :
    acMultisetTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f m₁ hm₁ =
      acMultisetTerm f m₂ hm₂ := by
  subst h; rfl

private lemma acCongruenceClosure_acMultisetTerm_singleton {C' : Type w'}
    (T : Set (ACUninterpTerm F_AC F_U ar C' × ACUninterpTerm F_AC F_U ar C'))
    (g : F_AC) (u : C') :
    acCongruenceClosure F_AC F_U ar C' T
      (acMultisetTerm g ({u} : Multiset C') (Multiset.singleton_ne_zero u)) (acConst u) := by
  simpa only [acListTerm_nil] using
    acCongruenceClosure_acMultisetTerm_eq_acListTerm T g
      (Multiset.singleton_ne_zero u) (c := u) (l := []) rfl

private lemma acCongruenceClosure_acMultisetTerm_acMonomial_eq
    (T : Set (ACUninterpTerm F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) ×
      ACUninterpTerm F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C)))
    (f : F_AC) (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) T
      (acBin f
        (acMultisetTerm f (acMonomial f s₁) (acMonomial_ne_zero f s₁))
        (acMultisetTerm f (acMonomial f s₂) (acMonomial_ne_zero f s₂)))
      (acMultisetTerm f (acMonomial f (acBin f s₁ s₂))
        (acMonomial_ne_zero f (acBin f s₁ s₂))) := by
  have hm₁₂ : acMonomial f s₁ + acMonomial f s₂ ≠ 0 := by
    rw [← acMonomial_acBin_self]; exact acMonomial_ne_zero f (acBin f s₁ s₂)
  have hadd := acCongruenceClosure_acMultisetTerm_add T f
    (acMonomial_ne_zero f s₁) (acMonomial_ne_zero f s₂) hm₁₂
  rwa [acMultisetTerm_congr f hm₁₂ (acMonomial_ne_zero f (acBin f s₁ s₂))
    (acMonomial_acBin_self f s₁ s₂).symm] at hadd

private lemma purifyTerm_toPairs_mono_uninterp (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) (i : Fin (ar h)) :
    (purifyTerm (args i)).toPairs ⊆ (purifyTerm (acUninterp h args)).toPairs := by
  intro p hp
  simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs, purifyTerm_acUninterp_flatEqs,
    purifyTerm_acUninterp_acEqs, Set.mem_empty_iff_false, false_and, exists_false,
    mem_acRuleTermPairs_iff, false_or] at hp ⊢
  rcases hp with ⟨e, he, rfl⟩ | ⟨g, r, hr, rfl⟩
  · exact Or.inl ⟨e, Or.inl (Set.mem_iUnion_of_mem i he), rfl⟩
  · exact Or.inr ⟨g, r, Set.mem_iUnion_of_mem i hr, rfl⟩

private lemma purifyTerm_toPairs_mono_bin (f : F_AC)
    (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    (purifyTerm s₁).toPairs ⊆ (purifyTerm (acBin f s₁ s₂)).toPairs ∧
      (purifyTerm s₂).toPairs ⊆ (purifyTerm (acBin f s₁ s₂)).toPairs := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
  · simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs, purifyTerm_acBin_flatEqs,
      purifyTerm_acBin_acEqs, Set.mem_empty_iff_false, false_and, exists_false,
      mem_acRuleTermPairs_iff, false_or, Set.mem_union] at hp ⊢
    rcases hp with ⟨e, he, rfl⟩ | ⟨g, r, hr, rfl⟩
    · exact Or.inl ⟨e, by tauto, rfl⟩
    · exact Or.inr ⟨g, r, Or.inl (by tauto), rfl⟩

private lemma purifyTerm_sound (har : ∀ h : F_U, 0 < ar h)
    (t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyTerm t).toPairs
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm t)
      (acConst (purifyHead t)) ∧
    ∀ g : F_AC,
      acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyTerm t).toPairs
        (acMultisetTerm g (acMonomial g t) (acMonomial_ne_zero g t))
        (acConst (purifyHead t)) := by
  induction t using ACUninterpTerm.induction with
  | const _ =>
    refine ⟨?_, fun g ↦ ?_⟩
    · simp only [acExtendConstLHom_onTerm_acConst, purifyHead_acConst]
      exact acCongruenceClosure_refl _ _
    · simp only [acMonomial_acConst, purifyHead_acConst]
      exact acCongruenceClosure_acMultisetTerm_singleton _ g _
  | uninterp h args ih =>
    let T := (purifyTerm (acUninterp h args)).toPairs
    refine ⟨?_, fun g ↦ ?_⟩
    · have hcong := acCongruenceClosure_uninterp_congr h
        fun i ↦ acCongruenceClosure_mono (purifyTerm_toPairs_mono_uninterp h args i) (ih i).1
      rw [← acExtendConstLHom_onTerm_acUninterp] at hcong
      have hflat : (⟨h, har h, fun i ↦ purifyHead (args i)⟩, Sum.inr ⟨acUninterp h args⟩) ∈
          (purifyTerm (acUninterp h args)).flatEqs := by
        rw [purifyTerm_acUninterp_flatEqs]; simp [har h]
      rw [purifyHead_acUninterp]
      let e : FlatEq F_U ar (C ⊕ PurifyAux F_AC F_U ar C) :=
        (⟨h, har h, fun i ↦ purifyHead (args i)⟩, Sum.inr ⟨acUninterp h args⟩)
      exact acCongruenceClosure_trans hcong
        (acCongruenceClosure_of_mem ((PurifiedEquations.mem_toPairs_iff).mpr
          (Or.inr (Or.inl ⟨e, hflat, by rw [FlatEq.toACPair_def, FlatApp.toACTerm_def]⟩))))
    · rw [acMultisetTerm_congr g _ (Multiset.singleton_ne_zero _) (acMonomial_acUninterp g h args)]
      rw [purifyHead_acUninterp]
      exact acCongruenceClosure_acMultisetTerm_singleton T g _
  | bin f s₁ s₂ ih₁ ih₂ =>
    let T := (purifyTerm (acBin f s₁ s₂)).toPairs
    obtain ⟨hsub₁, hsub₂⟩ := purifyTerm_toPairs_mono_bin f s₁ s₂
    let r : TermRewriting.ACRule (C ⊕ PurifyAux F_AC F_U ar C) :=
      ⟨acMonomial f (acBin f s₁ s₂), {Sum.inr ⟨acBin f s₁ s₂⟩}⟩
    have hrac : r ∈ (purifyTerm (acBin f s₁ s₂)).acEqs f := by
      classical
      rw [purifyTerm_acBin_acEqs, ite_eq_left_iff.mpr fun hneg ↦ absurd rfl hneg]
      exact Or.inr (Set.mem_singleton _)
    have hr_ne := (TermRewriting.ACRule.isNonempty_iff).mp
      ((purifyTerm (acBin f s₁ s₂)).acNonempty f r hrac)
    have hpair :
        (acMultisetTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f r.lhs hr_ne.1,
          acMultisetTerm f r.rhs hr_ne.2) ∈ T :=
      (PurifiedEquations.mem_toPairs_iff).mpr
        (Or.inr (Or.inr ⟨f, (mem_acRuleTermPairs_iff).mpr ⟨r, hrac, rfl⟩⟩))
    have hrule :
        acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) T
          (acMultisetTerm f (acMonomial f (acBin f s₁ s₂)) (acMonomial_ne_zero f (acBin f s₁ s₂)))
          (acConst (purifyHead (acBin f s₁ s₂))) := by
      rw [purifyHead_acBin]
      exact acCongruenceClosure_trans (acCongruenceClosure_of_mem hpair)
        (acCongruenceClosure_acMultisetTerm_singleton T f _)
    refine ⟨?_, fun g ↦ ?_⟩
    · have hs₁ := acCongruenceClosure_trans (acCongruenceClosure_mono hsub₁ ih₁.1)
        (acCongruenceClosure_symm (acCongruenceClosure_mono hsub₁ (ih₁.2 f)))
      have hs₂ := acCongruenceClosure_trans (acCongruenceClosure_mono hsub₂ ih₂.1)
        (acCongruenceClosure_symm (acCongruenceClosure_mono hsub₂ (ih₂.2 f)))
      have hbin := acCongruenceClosure_bin_congr f hs₁ hs₂
      rw [← acExtendConstLHom_onTerm_acBin] at hbin
      exact acCongruenceClosure_trans hbin
        (acCongruenceClosure_trans
          (acCongruenceClosure_acMultisetTerm_acMonomial_eq T f s₁ s₂) hrule)
    · by_cases hgf : g = f
      · subst hgf; exact hrule
      · rw [purifyHead_acBin]
        rw [acMultisetTerm_congr g _ (Multiset.singleton_ne_zero _)
          (acMonomial_acBin_ne (Ne.symm hgf) s₁ s₂)]
        exact acCongruenceClosure_acMultisetTerm_singleton T g _

private lemma purifyTerm_toPairs_subset_purifyEquations
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C} (hp : p ∈ S) :
    (purifyTerm p.1).toPairs ⊆ (purifyEquations S).toPairs ∧
      (purifyTerm p.2).toPairs ⊆ (purifyEquations S).toPairs := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;>
  · simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs, purifyEquations_constEqs,
      purifyEquations_flatEqs, purifyEquations_acEqs, Set.mem_image,
      Set.mem_iUnion, Set.mem_union, mem_acRuleTermPairs_iff] at hq ⊢
    rcases hq with ⟨_, hc, rfl⟩ | ⟨e, he, rfl⟩ | ⟨f, r, hr, rfl⟩
    · exact False.elim hc
    · exact Or.inr (Or.inl ⟨e, ⟨p, hp, by tauto⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨f, r, ⟨p, hp, by tauto⟩, rfl⟩)

private lemma acExtendConstLHom_mapFinEquation (Aux : Type w') :
    (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation '' acFinEquations F_AC F_U ar C ⊆
      acFinEquations F_AC F_U ar (C ⊕ Aux) := by
  rintro _ ⟨e, he, rfl⟩
  rcases (mem_acFinEquations_iff).mp he with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · have heq : (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation (acCommEq f) =
        acCommEq f := by
      rw [LHom.mapFinEquation_def, acCommEq_def, acCommEq_def]
      refine congrArg (Sigma.mk 2) (Prod.ext ?_ ?_) <;>
        · change Term.func ((acExtendConstLHom F_AC F_U ar C Aux).onFunction _) _ = Term.func _ _
          rw [acExtendConstLHom_onFunction]
          exact congrArg (Term.func _) (funext fun i ↦ by fin_cases i <;> rfl)
    rw [heq]; exact acCommEq_mem_acFinEquations f
  · have heq : (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation (acAssocEq f) =
        acAssocEq f := by
      rw [LHom.mapFinEquation_def, acAssocEq_def, acAssocEq_def]
      refine congrArg (Sigma.mk 3) (Prod.ext ?_ ?_)
      · change Term.func ((acExtendConstLHom F_AC F_U ar C Aux).onFunction _) _ = Term.func _ _
        rw [acExtendConstLHom_onFunction]
        refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
        · change Term.func ((acExtendConstLHom F_AC F_U ar C Aux).onFunction _) _ = Term.func _ _
          rw [acExtendConstLHom_onFunction]
          exact congrArg (Term.func _) (funext fun j ↦ by fin_cases j <;> rfl)
        · rfl
      · change Term.func ((acExtendConstLHom F_AC F_U ar C Aux).onFunction _) _ = Term.func _ _
        rw [acExtendConstLHom_onFunction]
        refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
        · rfl
        · change Term.func ((acExtendConstLHom F_AC F_U ar C Aux).onFunction _) _ = Term.func _ _
          rw [acExtendConstLHom_onFunction]
          exact congrArg (Term.func _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; exact acAssocEq_mem_acFinEquations f

private lemma purifyEquations_sound (har : ∀ h : F_U, 0 < ar h)
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {s₁ s₂ : ACUninterpTerm F_AC F_U ar C}
    (h : acCongruenceClosure F_AC F_U ar C S s₁ s₂) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyEquations S).toPairs
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₁)
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₂) := by
  let φ := acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)
  have hmap := Congruence.semanticCongruenceClosure_map φ (acFinEquations F_AC F_U ar C) S ∅ h
  rw [Set.union_empty] at hmap
  have hmap' := Congruence.semanticCongruenceClosure_mono
    (acExtendConstLHom_mapFinEquation (PurifyAux F_AC F_U ar C)) Set.Subset.rfl hmap
  have hle :
      acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (φ.mapPair '' S) ≤
        acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C)
          (purifyEquations S).toPairs := by
    rw [acCongruenceClosure_le_iff]
    refine ⟨?_, fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hsub₁, hsub₂⟩ := purifyTerm_toPairs_subset_purifyEquations hp
    have hconst :
        (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) (purifyHead p.1),
          acConst (purifyHead p.2)) ∈ (purifyEquations S).toPairs :=
      (PurifiedEquations.mem_toPairs_iff).mpr
        (Or.inl ⟨(purifyHead p.1, purifyHead p.2),
          by rw [purifyEquations_constEqs]; exact ⟨p, hp, rfl⟩, rfl⟩)
    rw [LHom.mapPair_fst, LHom.mapPair_snd]
    exact acCongruenceClosure_trans (acCongruenceClosure_mono hsub₁ (purifyTerm_sound har p.1).1)
      (acCongruenceClosure_trans (acCongruenceClosure_of_mem hconst)
        (acCongruenceClosure_symm (acCongruenceClosure_mono hsub₂ (purifyTerm_sound har p.2).1)))
  exact hle hmap'

private lemma acCongruenceClosure_purifyHead
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C)
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
        acConstDefPairs (PurifyAux.term :
          PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C))
      (acConst (purifyHead t))
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm t) := by
  induction t using ACUninterpTerm.induction with
  | const _ =>
    rw [purifyHead_acConst, acExtendConstLHom_onTerm_acConst]; exact acCongruenceClosure_refl _ _
  | uninterp h args _ =>
    rw [purifyHead_acUninterp]
    exact acCongruenceClosure_of_mem (Or.inr ((mem_acConstDefPairs_iff _).mpr
      ⟨⟨acUninterp h args⟩, rfl⟩))
  | bin f s₁ s₂ _ _ =>
    rw [purifyHead_acBin]
    exact acCongruenceClosure_of_mem (Or.inr ((mem_acConstDefPairs_iff _).mpr
      ⟨⟨acBin f s₁ s₂⟩, rfl⟩))

private lemma acCongruenceClosure_acMultisetTerm_acMonomial
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) (t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C)
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
        acConstDefPairs (PurifyAux.term :
          PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C))
      (acMultisetTerm f (acMonomial f t) (acMonomial_ne_zero f t))
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm t) := by
  let T := (acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
    acConstDefPairs (PurifyAux.term : PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C)
  induction t using ACUninterpTerm.induction with
  | const c =>
    rw [acExtendConstLHom_onTerm_acConst]
    rw [acMultisetTerm_congr f _ (Multiset.singleton_ne_zero _) (acMonomial_acConst f c)]
    exact acCongruenceClosure_acMultisetTerm_singleton T f (Sum.inl c)
  | uninterp h args _ =>
    rw [acMultisetTerm_congr f _ (Multiset.singleton_ne_zero _) (acMonomial_acUninterp f h args)]
    rw [← purifyHead_acUninterp]
    exact acCongruenceClosure_trans (acCongruenceClosure_acMultisetTerm_singleton T f _)
      (acCongruenceClosure_purifyHead S (acUninterp h args))
  | bin f' s₁ s₂ ih₁ ih₂ =>
    by_cases hf : f' = f
    · subst hf; rw [acExtendConstLHom_onTerm_acBin]
      exact acCongruenceClosure_trans
        (acCongruenceClosure_symm
          (acCongruenceClosure_acMultisetTerm_acMonomial_eq T f' s₁ s₂))
        (acCongruenceClosure_bin_congr f' ih₁ ih₂)
    · rw [acMultisetTerm_congr f _ (Multiset.singleton_ne_zero _) (acMonomial_acBin_ne hf s₁ s₂)]
      rw [← purifyHead_acBin]
      exact acCongruenceClosure_trans (acCongruenceClosure_acMultisetTerm_singleton T f _)
        (acCongruenceClosure_purifyHead S (acBin f' s₁ s₂))

private lemma purifyTerm_le_closure
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyTerm t).toPairs ≤
      acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C)
        ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
          acConstDefPairs (PurifyAux.term :
            PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C)) := by
  let T := (acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
    acConstDefPairs (PurifyAux.term : PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C)
  induction t using ACUninterpTerm.induction with
  | const _ =>
    refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
      fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
    simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs, purifyTerm_acConst_flatEqs,
      purifyTerm_acConst_acEqs, Set.mem_empty_iff_false, false_and, exists_false,
      mem_acRuleTermPairs_iff] at hp
    rcases hp with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, hp, _⟩; exact False.elim hp
  | uninterp h args ih =>
    refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
      fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
    simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs,
      purifyTerm_acUninterp_flatEqs, purifyTerm_acUninterp_acEqs, Set.mem_empty_iff_false,
      false_and, exists_false, mem_acRuleTermPairs_iff, false_or] at hp
    rcases hp with ⟨e, he | he, rfl⟩ | ⟨g, r, hr, rfl⟩
    · exact ih (Set.mem_iUnion.mp he).choose (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr
          (Or.inr (Or.inl ⟨e, (Set.mem_iUnion.mp he).choose_spec, rfl⟩))))
    · split_ifs at he with hpos
      · rw [Set.mem_singleton_iff] at he; subst he
        rw [FlatEq.toACPair_fst, FlatEq.toACPair_snd, FlatApp.toACTerm_def]
        have hcong := acCongruenceClosure_uninterp_congr h
          fun i ↦ acCongruenceClosure_purifyHead S (args i)
        rw [← acExtendConstLHom_onTerm_acUninterp] at hcong
        have hhead := acCongruenceClosure_purifyHead S (acUninterp h args)
        rw [purifyHead_acUninterp] at hhead
        exact acCongruenceClosure_trans hcong (acCongruenceClosure_symm hhead)
      · exact False.elim he
    · exact ih (Set.mem_iUnion.mp hr).choose (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr
          (Or.inr (Or.inr ⟨g, (mem_acRuleTermPairs_iff).mpr
            ⟨r, (Set.mem_iUnion.mp hr).choose_spec, rfl⟩⟩))))
  | bin f s₁ s₂ ih₁ ih₂ =>
    refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
      fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
    simp only [PurifiedEquations.mem_toPairs_iff, purifyTerm_constEqs, purifyTerm_acBin_flatEqs,
      purifyTerm_acBin_acEqs, Set.mem_empty_iff_false, false_and, exists_false,
      mem_acRuleTermPairs_iff, false_or, Set.mem_union] at hp
    rcases hp with ⟨e, he | he, rfl⟩ | ⟨g, r, (hr | hr) | hr, rfl⟩
    · exact ih₁ (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr (Or.inr (Or.inl ⟨e, he, rfl⟩))))
    · exact ih₂ (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr (Or.inr (Or.inl ⟨e, he, rfl⟩))))
    · exact ih₁ (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr
          (Or.inr (Or.inr ⟨g, (mem_acRuleTermPairs_iff).mpr ⟨r, hr, rfl⟩⟩))))
    · exact ih₂ (acCongruenceClosure_of_mem
        ((PurifiedEquations.mem_toPairs_iff).mpr
          (Or.inr (Or.inr ⟨g, (mem_acRuleTermPairs_iff).mpr ⟨r, hr, rfl⟩⟩))))
    · split_ifs at hr with hgf
      · subst hgf; rw [Set.mem_singleton_iff] at hr; subst hr
        have h1 := acCongruenceClosure_acMultisetTerm_acMonomial S g (acBin g s₁ s₂)
        have h2 := acCongruenceClosure_purifyHead S (acBin g s₁ s₂)
        rw [purifyHead_acBin] at h2
        exact acCongruenceClosure_trans h1 (acCongruenceClosure_trans (acCongruenceClosure_symm h2)
          (acCongruenceClosure_symm (acCongruenceClosure_acMultisetTerm_singleton T g _)))
      · exact False.elim hr

private lemma purifyEquations_complete
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {s₁ s₂ : ACUninterpTerm F_AC F_U ar C}
    (h : acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyEquations S).toPairs
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₁)
      ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₂)) :
    acCongruenceClosure F_AC F_U ar C S s₁ s₂ := by
  let T := (acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).mapPair '' S ∪
    acConstDefPairs (PurifyAux.term : PurifyAux F_AC F_U ar C → ACUninterpTerm F_AC F_U ar C)
  have hle :
      acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyEquations S).toPairs ≤
        acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) T := by
    refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
      fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
    simp only [PurifiedEquations.mem_toPairs_iff, purifyEquations_constEqs,
      purifyEquations_flatEqs, purifyEquations_acEqs, Set.mem_image,
      Set.mem_iUnion, Set.mem_union, mem_acRuleTermPairs_iff] at hp
    rcases hp with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨e, ⟨q, hq, he⟩, rfl⟩ | ⟨f, r, ⟨q, hq, hr⟩, rfl⟩
    · exact acCongruenceClosure_trans (acCongruenceClosure_purifyHead S q.1)
        (acCongruenceClosure_trans
          (acCongruenceClosure_of_mem (Or.inl ⟨q, hq, by rw [LHom.mapPair_def]⟩))
          (acCongruenceClosure_symm (acCongruenceClosure_purifyHead S q.2)))
    · exact he.elim
        (fun h1 ↦ purifyTerm_le_closure S q.1 (acCongruenceClosure_of_mem
          ((PurifiedEquations.mem_toPairs_iff).mpr (Or.inr (Or.inl ⟨e, h1, rfl⟩)))))
        (fun h2 ↦ purifyTerm_le_closure S q.2 (acCongruenceClosure_of_mem
          ((PurifiedEquations.mem_toPairs_iff).mpr (Or.inr (Or.inl ⟨e, h2, rfl⟩)))))
    · exact hr.elim
        (fun h1 ↦ purifyTerm_le_closure S q.1 (acCongruenceClosure_of_mem
          ((PurifiedEquations.mem_toPairs_iff).mpr
            (Or.inr (Or.inr ⟨f, (mem_acRuleTermPairs_iff).mpr ⟨r, h1, rfl⟩⟩)))))
        (fun h2 ↦ purifyTerm_le_closure S q.2 (acCongruenceClosure_of_mem
          ((PurifiedEquations.mem_toPairs_iff).mpr
            (Or.inr (Or.inr ⟨f, (mem_acRuleTermPairs_iff).mpr ⟨r, h2, rfl⟩⟩)))))
  exact (acCongruenceClosure_conservative_extension S PurifyAux.term s₁ s₂).mp (hle h)

/-- **Purification Conservative Extension (Constructive Form)**: under positive arity
`∀ h : F_U, 0 < ar h`, `purifyEquations S` is a conservative extension of `acCongruenceClosure`
over `S`. -/
theorem purifyEquations_conservative_extension (har : ∀ h : F_U, 0 < ar h)
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar C S s₁ s₂ ↔
      acCongruenceClosure F_AC F_U ar (C ⊕ PurifyAux F_AC F_U ar C) (purifyEquations S).toPairs
        ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₁)
        ((acExtendConstLHom F_AC F_U ar C (PurifyAux F_AC F_U ar C)).onTerm s₂) :=
  ⟨purifyEquations_sound har, purifyEquations_complete⟩

/-- **Purification Conservative Extension Theorem**: under positive arity `∀ h : F_U, 0 < ar h`,
every ground equation set `S` admits an auxiliary constant type `Aux : Type (max u v w)` and a
purified system `P : PurifiedEquations F_AC F_U ar (C ⊕ Aux)` (finite whenever `S.Finite`)
conservatively extending `acCongruenceClosure F_AC F_U ar C S`. -/
theorem exists_purifiedEquations_conservative_extension
    {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} (har : ∀ h : F_U, 0 < ar h) {C : Type w}
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    ∃ (Aux : Type (max u v w)) (P : PurifiedEquations F_AC F_U ar (C ⊕ Aux)),
      (S.Finite → P.IsFinite) ∧
        ∀ s₁ s₂ : ACUninterpTerm F_AC F_U ar C,
          acCongruenceClosure F_AC F_U ar C S s₁ s₂ ↔
            acCongruenceClosure F_AC F_U ar (C ⊕ Aux) P.toPairs
              ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₁)
              ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₂) :=
  ⟨PurifyAux F_AC F_U ar C, purifyEquations S, purifyEquations_isFinite,
    purifyEquations_conservative_extension har S⟩

/-- **Sharpness of Positive Uninterpreted Arity**: if `F_U` contains a nullary symbol `ar h = 0`
and `C` is nonempty, then no `Aux` and `P : PurifiedEquations F_AC F_U ar (C ⊕ Aux)` can
conservatively extend `S = {(acUninterp h finZeroElim, acConst c)}`, because `FlatApp` requires
strictly positive arity `0 < ar sym`. -/
theorem not_exists_purifiedEquations_conservative_extension_of_zero_arity
    {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}
    (h₀ : F_U) (har₀ : ar h₀ = 0) (c₀ : C) :
    ¬ ∃ (Aux : Type w') (P : PurifiedEquations F_AC F_U ar (C ⊕ Aux)),
      ∀ s₁ s₂ : ACUninterpTerm F_AC F_U ar C,
        acCongruenceClosure F_AC F_U ar C
            {(acUninterp h₀ (finZeroElim ∘ Fin.cast har₀), acConst c₀)} s₁ s₂ ↔
          acCongruenceClosure F_AC F_U ar (C ⊕ Aux) P.toPairs
            ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₁)
            ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₂) := by
  rintro ⟨Aux, P, hiff⟩
  let s₁ : ACUninterpTerm F_AC F_U ar C := acUninterp h₀ (finZeroElim ∘ Fin.cast har₀)
  let s₂ : ACUninterpTerm F_AC F_U ar C := acConst c₀
  have hcc := (hiff s₁ s₂).mp (acCongruenceClosure_of_mem (Set.mem_singleton _))
  let _ : (acUninterpLang F_AC F_U ar (C ⊕ Aux)).Structure Bool :=
    mkACUninterpStructure (fun _ _ _ ↦ true) (fun h _ ↦ if ar h = 0 then false else true)
      (fun _ ↦ true)
  have hAC : ∀ f : F_AC,
      SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C ⊕ Aux) Bool f :=
    fun _ ↦ (satisfiesACAt_iff).mpr fun _ _ _ ↦
      ⟨by simp only [acBinMap_mkACUninterpStructure],
       by simp only [acBinMap_mkACUninterpStructure]⟩
  have hlist : ∀ (f : F_AC) (c : C ⊕ Aux) (l : List (C ⊕ Aux)),
      (acListTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f c l).realize
        (Empty.elim : Empty → Bool) = true := by
    intro f c l; induction l generalizing c with
    | nil => rw [acListTerm_nil, realize_acConst, acConstVal_mkACUninterpStructure]
    | cons _ _ _ => rw [acListTerm_cons, realize_acBin, acBinMap_mkACUninterpStructure]
  have hModels : GroundModels (L := acUninterpLang F_AC F_U ar (C ⊕ Aux)) Bool P.toPairs := by
    rw [groundModels_iff]; intro p hp
    rcases (PurifiedEquations.mem_toPairs_iff).mp hp with
      ⟨_, _, rfl⟩ | ⟨e, _, rfl⟩ | ⟨f, hp⟩
    · simp only [realize_acConst, acConstVal_mkACUninterpStructure]
    · simp only [FlatEq.toACPair_fst, FlatEq.toACPair_snd, FlatApp.toACTerm_def,
        realize_acUninterp, acUninterpMap_mkACUninterpStructure, realize_acConst,
        acConstVal_mkACUninterpStructure]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt e.1.hpos)]
    · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, _, rfl⟩
      dsimp only; rw [acMultisetTerm_def, acMultisetTerm_def, hlist, hlist]
  have heq := groundRealize_eq_of_acCongruenceClosure hAC hModels hcc
  rw [acExtendConstLHom_onTerm_acUninterp, realize_acUninterp, acUninterpMap_mkACUninterpStructure,
    ite_eq_left_iff.mpr (fun h ↦ absurd har₀ h), acExtendConstLHom_onTerm_acConst,
    realize_acConst, acConstVal_mkACUninterpStructure] at heq
  exact Bool.false_ne_true heq

end PurificationConservativeExtension

section CombinedRewriteSystems

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Ground constant term pairs `(acConst p.1, acConst p.2)` induced by `E : Set (C × C)`. -/
def acConstPairs (E : Set (C × C)) :
    Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C) :=
  (fun p : C × C ↦ (acConst p.1, acConst p.2)) '' E

/-- Definitional expansion of `acConstPairs`. -/
theorem acConstPairs_def (E : Set (C × C)) :
    acConstPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) E =
      (fun p : C × C ↦ (acConst p.1, acConst p.2)) '' E := by rfl

/-- Membership characterization for `acConstPairs`. -/
@[simp, grind =] theorem mem_acConstPairs_iff {E : Set (C × C)}
    {p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C} :
    p ∈ acConstPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) E ↔
      ∃ q ∈ E, (acConst q.1, acConst q.2) = p := by rfl

/-- Uninterpreted ground term pairs generated by constant equations `E_C` and flat equations
`E_F` over `ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0))`. -/
def flatConstPairs (E_C : Set (C × C)) (E_F : Set (FlatEq F_U ar C)) :
    Set (GroundTerm (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :=
  (fun p : C × C ↦ (constTerm p.1, constTerm p.2)) '' E_C ∪ FlatEq.toPair '' E_F

/-- Definitional expansion of `flatConstPairs`. -/
theorem flatConstPairs_def (E_C : Set (C × C)) (E_F : Set (FlatEq F_U ar C)) :
    flatConstPairs E_C E_F =
      (fun p : C × C ↦ (constTerm p.1, constTerm p.2)) '' E_C ∪ FlatEq.toPair '' E_F := by rfl

/-- Membership characterization for `flatConstPairs`. -/
@[simp, grind =] theorem mem_flatConstPairs_iff {E_C : Set (C × C)}
    {E_F : Set (FlatEq F_U ar C)}
    {p : GroundTerm (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0))} :
    p ∈ flatConstPairs E_C E_F ↔
      (∃ q ∈ E_C, (constTerm q.1, constTerm q.2) = p) ∨ ∃ e ∈ E_F, e.toPair = p := by
  simp only [flatConstPairs_def, Set.mem_union, Set.mem_image]

private def uninterpToACLHom (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)) →ᴸ acUninterpLang F_AC F_U ar C where
  onFunction {_} f :=
    ⟨Sum.elim (fun h ↦ Sum.inl (Sum.inr h)) Sum.inr f.1, by rcases f with ⟨h | c, hf⟩ <;> exact hf⟩
  onRelation {_} r := Empty.elim r

private lemma uninterpToACLHom_onTerm_constTerm (c : C) :
    (uninterpToACLHom F_AC F_U ar C).onTerm (constTerm c) = acConst c := by
  rw [constTerm_def, acConst_def, LHom.onTerm]; congr 1; exact Subsingleton.elim _ _

private lemma uninterpToACLHom_onTerm_flatApp (a : FlatApp F_U ar C) :
    (uninterpToACLHom F_AC F_U ar C).onTerm a.toTerm = a.toACTerm (F_AC := F_AC) := by
  rw [FlatApp.toTerm_def, FlatApp.toACTerm_def, acUninterp_def]
  change Term.func _ (fun i ↦ (uninterpToACLHom F_AC F_U ar C).onTerm (constTerm (a.args i))) = _
  congr 1; ext i; exact uninterpToACLHom_onTerm_constTerm (a.args i)

private lemma uninterpToACLHom_mapPair_flatConstPairs
    (E_C : Set (C × C)) (E_F : Set (FlatEq F_U ar C)) :
    (uninterpToACLHom F_AC F_U ar C).mapPair '' flatConstPairs E_C E_F =
      acConstPairs E_C ∪ FlatEq.toACPair '' E_F := by
  ext p; simp only [Set.mem_image, mem_flatConstPairs_iff, Set.mem_union, mem_acConstPairs_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, (⟨c, hc, rfl⟩ | ⟨e, he, rfl⟩), rfl⟩
    · exact Or.inl ⟨c, hc, by
        rw [LHom.mapPair_def]; dsimp only
        rw [uninterpToACLHom_onTerm_constTerm, uninterpToACLHom_onTerm_constTerm]⟩
    · exact Or.inr ⟨e, he, by
        rw [LHom.mapPair_def]; dsimp only
        rw [FlatEq.toPair_fst, FlatEq.toPair_snd, uninterpToACLHom_onTerm_flatApp,
          uninterpToACLHom_onTerm_constTerm, FlatEq.toACPair_def]⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨(constTerm c.1, constTerm c.2), Or.inl ⟨c, hc, rfl⟩, by
        rw [LHom.mapPair_def]; dsimp only
        rw [uninterpToACLHom_onTerm_constTerm, uninterpToACLHom_onTerm_constTerm]⟩
    · exact ⟨e.toPair, Or.inr ⟨e, he, rfl⟩, by
        rw [LHom.mapPair_def]; dsimp only
        rw [FlatEq.toPair_fst, FlatEq.toPair_snd, uninterpToACLHom_onTerm_flatApp,
          uninterpToACLHom_onTerm_constTerm, FlatEq.toACPair_def]⟩

private lemma acCongruenceClosure_of_eqvGen_const
    {E₁ E₂ : Set (C × C)}
    (hconst : ∀ a b : C,
      Relation.EqvGen (fun x y ↦ (x, y) ∈ E₁) a b →
      Relation.EqvGen (fun x y ↦ (x, y) ∈ E₂) a b)
    {a b : C} (hab : (a, b) ∈ E₁) :
    acCongruenceClosure F_AC F_U ar C (acConstPairs E₂) (acConst a) (acConst b) := by
  have h : Relation.EqvGen (fun x y ↦ (x, y) ∈ E₂) a b :=
    hconst a b (Relation.EqvGen.rel a b hab)
  clear hab
  induction h with
  | rel x y hxy => exact acCongruenceClosure_of_mem ⟨(x, y), hxy, rfl⟩
  | refl _ => exact acCongruenceClosure_refl _ _
  | symm _ _ _ ih => exact acCongruenceClosure_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact acCongruenceClosure_trans ih₁ ih₂

private lemma acCongruenceClosure_le_of_components
    {C₁ C₂ : Set (C × C)} {F₁ F₂ : Set (FlatEq F_U ar C)}
    {A₁ A₂ : F_AC → Set (TermRewriting.ACRule C)}
    {hA₁ : ∀ f, ∀ r ∈ A₁ f, r.IsNonempty} {hA₂ : ∀ f, ∀ r ∈ A₂ f, r.IsNonempty}
    (hconst : ∀ a b : C,
      Relation.EqvGen (fun x y ↦ (x, y) ∈ C₁) a b →
      Relation.EqvGen (fun x y ↦ (x, y) ∈ C₂) a b)
    (huninterp :
      Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs C₁ F₁) ≤
      Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs C₂ F₂))
    (hac : ∀ f : F_AC,
      acCongruenceClosure F_AC F_U ar C (acConstPairs C₁ ∪ acRuleTermPairs f (A₁ f) (hA₁ f)) ≤
      acCongruenceClosure F_AC F_U ar C (acConstPairs C₂ ∪ acRuleTermPairs f (A₂ f) (hA₂ f))) :
    acCongruenceClosure F_AC F_U ar C
        (acConstPairs C₁ ∪ (FlatEq.toACPair '' F₁ ∪ ⋃ f, acRuleTermPairs f (A₁ f) (hA₁ f))) ≤
      acCongruenceClosure F_AC F_U ar C
        (acConstPairs C₂ ∪ (FlatEq.toACPair '' F₂ ∪ ⋃ f, acRuleTermPairs f (A₂ f) (hA₂ f))) := by
  rw [acCongruenceClosure_le_iff]
  refine ⟨fun p hp ↦ ?_,
    fun e he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
  rcases hp with ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩ | hp
  · exact acCongruenceClosure_mono Set.subset_union_left
      (acCongruenceClosure_of_eqvGen_const hconst hq)
  · have hgcc₂ := huninterp (Congruence.groundCongruenceClosure_of_mem
      (L := ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
      (S := flatConstPairs C₁ F₁) (Or.inr ⟨e, he, rfl⟩))
    rw [← Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure] at hgcc₂
    have hmap := Congruence.semanticCongruenceClosure_map (uninterpToACLHom F_AC F_U ar C)
      ∅ (flatConstPairs C₂ F₂) ∅ hgcc₂
    rw [Set.image_empty, Set.union_empty, uninterpToACLHom_mapPair_flatConstPairs,
      Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure,
      FlatEq.toPair_fst, FlatEq.toPair_snd, uninterpToACLHom_onTerm_flatApp,
      uninterpToACLHom_onTerm_constTerm] at hmap
    rw [← FlatEq.toACPair_fst (F_AC := F_AC) e,
      ← FlatEq.toACPair_snd (F_AC := F_AC) e] at hmap
    exact acCongruenceClosure_mono
      (Set.union_subset Set.subset_union_left (Set.subset_union_left.trans Set.subset_union_right))
      ((groundCongruenceClosure_le_acCongruenceClosure F_AC F_U ar C _) hmap)
  · rcases Set.mem_iUnion.mp hp with ⟨f, hf⟩
    have hsub :
        (acConstPairs C₂ ∪ acRuleTermPairs f (A₂ f) (hA₂ f)) ⊆
          (acConstPairs C₂ ∪ (FlatEq.toACPair '' F₂ ∪ ⋃ g, acRuleTermPairs g (A₂ g) (hA₂ g))) :=
      Set.union_subset Set.subset_union_left
        ((Set.subset_iUnion (fun g ↦ acRuleTermPairs g (A₂ g) (hA₂ g)) f).trans
          (Set.subset_union_right.trans Set.subset_union_right))
    exact acCongruenceClosure_mono hsub (hac f (acCongruenceClosure_of_mem (Or.inr hf)))

/-- **Modular Component Equivalence Theorem**: if two `PurifiedEquations` presentations `R` and
`P` induce identical constant congruences, identical uninterpreted flat+constant congruences, and
identical AC congruences (coupled with constant equations) for every AC symbol `f : F_AC`, then
their combined ground AC congruence closures coincide. -/
theorem PurifiedEquations.acCongruenceClosure_eq_of_components
    (R P : PurifiedEquations F_AC F_U ar C)
    (hconst :
      Relation.EqvGen (fun a b : C ↦ (a, b) ∈ R.constEqs) =
        Relation.EqvGen (fun a b : C ↦ (a, b) ∈ P.constEqs))
    (huninterp :
      Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (flatConstPairs R.constEqs R.flatEqs) =
        Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (flatConstPairs P.constEqs P.flatEqs))
    (hac : ∀ f : F_AC,
      acCongruenceClosure F_AC F_U ar C
          (acConstPairs R.constEqs ∪ acRuleTermPairs f (R.acEqs f) (R.acNonempty f)) =
        acCongruenceClosure F_AC F_U ar C
          (acConstPairs P.constEqs ∪ acRuleTermPairs f (P.acEqs f) (P.acNonempty f))) :
    acCongruenceClosure F_AC F_U ar C R.toPairs =
      acCongruenceClosure F_AC F_U ar C P.toPairs := by
  rw [PurifiedEquations.toPairs_def, PurifiedEquations.toPairs_def]
  exact le_antisymm
    (acCongruenceClosure_le_of_components
      (fun a b h ↦ hconst ▸ h) (le_of_eq huninterp) (fun f ↦ le_of_eq (hac f)))
    (acCongruenceClosure_le_of_components
      (fun a b h ↦ hconst.symm ▸ h) (le_of_eq huninterp.symm) (fun f ↦ le_of_eq (hac f).symm))

/-- **Modular Component Equivalence (Pure AC Monomial Form)**: if `R` and `P` agree on
constant congruence, uninterpreted flat+constant congruence, and pure monomial congruence
`TermRewriting.acCon` for every `f : F_AC`, then their combined ground AC congruence closures
coincide. -/
theorem PurifiedEquations.acCongruenceClosure_eq_of_acCon_components
    (R P : PurifiedEquations F_AC F_U ar C)
    (hconst :
      Relation.EqvGen (fun a b : C ↦ (a, b) ∈ R.constEqs) =
        Relation.EqvGen (fun a b : C ↦ (a, b) ∈ P.constEqs))
    (huninterp :
      Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (flatConstPairs R.constEqs R.flatEqs) =
        Congruence.groundCongruenceClosure (ofArity (F_U ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          (flatConstPairs P.constEqs P.flatEqs))
    (hac : ∀ f : F_AC, TermRewriting.acCon (R.acEqs f) = TermRewriting.acCon (P.acEqs f)) :
    acCongruenceClosure F_AC F_U ar C R.toPairs =
      acCongruenceClosure F_AC F_U ar C P.toPairs := by
  refine R.acCongruenceClosure_eq_of_components P hconst huninterp fun f ↦ ?_
  rw [acCongruenceClosure_union, acCongruenceClosure_union]
  have hc : acCongruenceClosure F_AC F_U ar C (acConstPairs R.constEqs) =
      acCongruenceClosure F_AC F_U ar C (acConstPairs P.constEqs) := by
    refine le_antisymm ?_ ?_
    · refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
        fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
      rcases (mem_acConstPairs_iff (F_AC := F_AC) (F_U := F_U) (ar := ar)).mp hp with
        ⟨q, hq, rfl⟩
      exact acCongruenceClosure_of_eqvGen_const (fun a b h ↦ hconst ▸ h) hq
    · refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
        fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
      rcases (mem_acConstPairs_iff (F_AC := F_AC) (F_U := F_U) (ar := ar)).mp hp with
        ⟨q, hq, rfl⟩
      exact acCongruenceClosure_of_eqvGen_const (fun a b h ↦ hconst.symm ▸ h) hq
  have ha : acCongruenceClosure F_AC F_U ar C (acRuleTermPairs f (R.acEqs f) (R.acNonempty f)) =
      acCongruenceClosure F_AC F_U ar C (acRuleTermPairs f (P.acEqs f) (P.acNonempty f)) := by
    refine le_antisymm ?_ ?_
    · refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
        fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
      rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
      have hcon : TermRewriting.acCon _ r.lhs r.rhs :=
        (TermRewriting.acCon_apply _ _ _).mpr (.rel _ _ (TermRewriting.ACRewriteStep.of_rule hr))
      rw [hac f] at hcon; exact (acCon_iff_acCongruenceClosure f _ _ _).mp hcon
    · refine acCongruenceClosure_le_iff.mpr ⟨fun p hp ↦ ?_,
        fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
      rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
      have hcon : TermRewriting.acCon _ r.lhs r.rhs :=
        (TermRewriting.acCon_apply _ _ _).mpr (.rel _ _ (TermRewriting.ACRewriteStep.of_rule hr))
      rw [← hac f] at hcon; exact (acCon_iff_acCongruenceClosure f _ _ _).mp hcon
  rw [hc, ha]

end CombinedRewriteSystems

section Witnesses

/-- Concrete finite `PurifiedEquations` system with two AC operators (`Fin 2`), one unary
uninterpreted operator (`Unit`), and four constants (`Fin 4`). -/
def witnessPurifiedEquations : PurifiedEquations (Fin 2) Unit (fun _ ↦ 1) (Fin 4) where
  constEqs := {(2, 3)}
  flatEqs := {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 2)}
  acEqs := fun f ↦ if f = 0 then {⟨{(0 : Fin 4), 0}, {3}⟩} else {⟨{(0 : Fin 4), 2}, {1}⟩}
  acNonempty := fun f r hr ↦ by split_ifs at hr <;> rw [Set.mem_singleton_iff.mp hr] <;> simp

/-- Definitional expansion of `witnessPurifiedEquations`. -/
theorem witnessPurifiedEquations_def :
    witnessPurifiedEquations =
      ⟨{(2, 3)}, {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 2)},
        fun f ↦ if f = 0 then {⟨{(0 : Fin 4), 0}, {3}⟩} else {⟨{(0 : Fin 4), 2}, {1}⟩},
        fun f r hr ↦ by split_ifs at hr <;> rw [Set.mem_singleton_iff.mp hr] <;> simp⟩ := by rfl

/-- Constant equations of `witnessPurifiedEquations`. -/
@[simp] theorem witnessPurifiedEquations_constEqs :
    witnessPurifiedEquations.constEqs = {(2, 3)} := by rfl

/-- Flat equations of `witnessPurifiedEquations`. -/
@[simp] theorem witnessPurifiedEquations_flatEqs :
    witnessPurifiedEquations.flatEqs = {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 2)} := by rfl

/-- AC equations of `witnessPurifiedEquations`. -/
@[simp] theorem witnessPurifiedEquations_acEqs (f : Fin 2) :
    witnessPurifiedEquations.acEqs f =
      if f = 0 then {⟨{(0 : Fin 4), 0}, {3}⟩} else {⟨{(0 : Fin 4), 2}, {1}⟩} := by rfl

/-- `witnessPurifiedEquations` is finite. -/
theorem witnessPurifiedEquations_isFinite : witnessPurifiedEquations.IsFinite := by
  rw [PurifiedEquations.isFinite_iff]
  refine ⟨Set.finite_singleton _, Set.finite_singleton _, Set.toFinite _, fun f ↦ ?_⟩
  rw [witnessPurifiedEquations_acEqs]; split_ifs <;> exact Set.finite_singleton _

/-- Concrete finite `PurifiedEquations` system with two AC operators (`Fin 2`), one unary
uninterpreted operator (`Unit`), and four constants (`Fin 4`), oriented differently from
`witnessPurifiedEquations` yet componentwise equivalent to it. -/
def witnessCombinedPurified : PurifiedEquations (Fin 2) Unit (fun _ ↦ 1) (Fin 4) where
  constEqs := {(3, 2)}
  flatEqs := {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 3)}
  acEqs := fun f ↦ if f = 0 then {⟨{(0 : Fin 4), 0}, {2}⟩} else {⟨{(2 : Fin 4), 0}, {1}⟩}
  acNonempty := fun f r hr ↦ by split_ifs at hr <;> rw [Set.mem_singleton_iff.mp hr] <;> simp

/-- Definitional expansion of `witnessCombinedPurified`. -/
theorem witnessCombinedPurified_def :
    witnessCombinedPurified =
      ⟨{(3, 2)}, {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 3)},
        fun f ↦ if f = 0 then {⟨{(0 : Fin 4), 0}, {2}⟩} else {⟨{(2 : Fin 4), 0}, {1}⟩},
        fun f r hr ↦ by split_ifs at hr <;> rw [Set.mem_singleton_iff.mp hr] <;> simp⟩ := by rfl

/-- Constant equations of `witnessCombinedPurified`. -/
@[simp] theorem witnessCombinedPurified_constEqs :
    witnessCombinedPurified.constEqs = {(3, 2)} := by rfl

/-- Flat equations of `witnessCombinedPurified`. -/
@[simp] theorem witnessCombinedPurified_flatEqs :
    witnessCombinedPurified.flatEqs = {(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, 3)} := by rfl

/-- AC equations of `witnessCombinedPurified`. -/
@[simp] theorem witnessCombinedPurified_acEqs (f : Fin 2) :
    witnessCombinedPurified.acEqs f =
      if f = 0 then {⟨{(0 : Fin 4), 0}, {2}⟩} else {⟨{(2 : Fin 4), 0}, {1}⟩} := by rfl

/-- `witnessCombinedPurified` is finite. -/
theorem witnessCombinedPurified_isFinite : witnessCombinedPurified.IsFinite := by
  rw [PurifiedEquations.isFinite_iff]
  refine ⟨Set.finite_singleton _, Set.finite_singleton _, Set.toFinite _, fun f ↦ ?_⟩
  rw [witnessCombinedPurified_acEqs]; split_ifs <;> exact Set.finite_singleton _

private lemma eqvGen_singleton_swap {α : Type*} (a b : α) :
    Relation.EqvGen (fun x y : α ↦ (x, y) ∈ ({(a, b)} : Set (α × α))) =
      Relation.EqvGen (fun x y : α ↦ (x, y) ∈ ({(b, a)} : Set (α × α))) := by
  ext x y; constructor <;>
  · intro h; induction h with
    | rel _ _ hxy =>
      rcases Set.mem_singleton_iff.mp hxy with ⟨rfl, rfl⟩; exact .symm _ _ (.rel _ _ rfl)
    | refl z => exact .refl z
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma witness_acRuleTermPair_mem (f : Fin 2)
    (P : PurifiedEquations (Fin 2) Unit (fun _ ↦ 1) (Fin 4))
    {m₁ m₂ : Multiset (Fin 4)} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hr : ⟨m₁, m₂⟩ ∈ P.acEqs f) :
    (acMultisetTerm (F_AC := Fin 2) (F_U := Unit) (ar := fun _ ↦ 1) f m₁ hm₁,
      acMultisetTerm (F_AC := Fin 2) (F_U := Unit) (ar := fun _ ↦ 1) f m₂ hm₂) ∈
      acRuleTermPairs f (P.acEqs f) (P.acNonempty f) :=
  (mem_acRuleTermPairs_iff).mpr ⟨⟨m₁, m₂⟩, hr, rfl⟩

/-- `witnessCombinedPurified` and `witnessPurifiedEquations` induce identical AC ground congruence
closures via `PurifiedEquations.acCongruenceClosure_eq_of_components`. -/
theorem witnessCombinedPurified_acCongruenceClosure_eq :
    acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4) witnessCombinedPurified.toPairs =
      acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4) witnessPurifiedEquations.toPairs := by
  have hconst :
      Relation.EqvGen (fun a b : Fin 4 ↦ (a, b) ∈ witnessCombinedPurified.constEqs) =
        Relation.EqvGen (fun a b : Fin 4 ↦ (a, b) ∈ witnessPurifiedEquations.constEqs) := by
    rw [witnessCombinedPurified_constEqs, witnessPurifiedEquations_constEqs]
    exact eqvGen_singleton_swap 3 2
  have hc32 : acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
      (acConstPairs witnessCombinedPurified.constEqs) (acConst 3) (acConst 2) :=
    acCongruenceClosure_of_mem ⟨(3, 2), by rw [witnessCombinedPurified_constEqs]; rfl, rfl⟩
  have hc23 : acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
      (acConstPairs witnessPurifiedEquations.constEqs) (acConst 2) (acConst 3) :=
    acCongruenceClosure_of_mem ⟨(2, 3), by rw [witnessPurifiedEquations_constEqs]; rfl, rfl⟩
  refine witnessCombinedPurified.acCongruenceClosure_eq_of_components
    witnessPurifiedEquations hconst ?_ ?_
  · refine le_antisymm ?_ ?_
    · rw [Congruence.groundCongruenceClosure_le_iff]; intro p hp
      rcases (mem_flatConstPairs_iff (F_U := Unit) (ar := fun _ ↦ 1)).mp hp with
        ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩
      · rw [witnessCombinedPurified_constEqs, Set.mem_singleton_iff] at hq; subst hq
        exact Congruence.groundCongruenceClosure_symm (Congruence.groundCongruenceClosure_of_mem
          (Or.inl ⟨(2, 3), by rw [witnessPurifiedEquations_constEqs]; rfl, rfl⟩))
      · rw [witnessCombinedPurified_flatEqs, Set.mem_singleton_iff] at he; subst he
        rw [FlatEq.toPair_fst, FlatEq.toPair_snd]; dsimp only
        have hmid : Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs witnessPurifiedEquations.constEqs witnessPurifiedEquations.flatEqs)
            (⟨(), Nat.zero_lt_one, fun _ ↦ (0 : Fin 4)⟩ :
              FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm (constTerm (2 : Fin 4)) :=
          Congruence.groundCongruenceClosure_of_mem (Or.inr
            ⟨(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, (2 : Fin 4)),
              by rw [witnessPurifiedEquations_flatEqs]; exact Set.mem_singleton _,
              by rw [FlatEq.toPair_def]⟩)
        exact Congruence.groundCongruenceClosure_trans hmid
          (Congruence.groundCongruenceClosure_of_mem
            (Or.inl ⟨(2, 3), by rw [witnessPurifiedEquations_constEqs]; rfl, rfl⟩))
    · rw [Congruence.groundCongruenceClosure_le_iff]; intro p hp
      rcases (mem_flatConstPairs_iff (F_U := Unit) (ar := fun _ ↦ 1)).mp hp with
        ⟨q, hq, rfl⟩ | ⟨e, he, rfl⟩
      · rw [witnessPurifiedEquations_constEqs, Set.mem_singleton_iff] at hq; subst hq
        exact Congruence.groundCongruenceClosure_symm (Congruence.groundCongruenceClosure_of_mem
          (Or.inl ⟨(3, 2), by rw [witnessCombinedPurified_constEqs]; rfl, rfl⟩))
      · rw [witnessPurifiedEquations_flatEqs, Set.mem_singleton_iff] at he; subst he
        rw [FlatEq.toPair_fst, FlatEq.toPair_snd]; dsimp only
        have hmid : Congruence.groundCongruenceClosure
            (ofArity (Unit ⊕ Fin 4) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
            (flatConstPairs witnessCombinedPurified.constEqs witnessCombinedPurified.flatEqs)
            (⟨(), Nat.zero_lt_one, fun _ ↦ (0 : Fin 4)⟩ :
              FlatApp Unit (fun _ ↦ 1) (Fin 4)).toTerm (constTerm (3 : Fin 4)) :=
          Congruence.groundCongruenceClosure_of_mem (Or.inr
            ⟨(⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩, (3 : Fin 4)),
              by rw [witnessCombinedPurified_flatEqs]; exact Set.mem_singleton _,
              by rw [FlatEq.toPair_def]⟩)
        exact Congruence.groundCongruenceClosure_trans hmid
          (Congruence.groundCongruenceClosure_of_mem
            (Or.inl ⟨(3, 2), by rw [witnessCombinedPurified_constEqs]; rfl, rfl⟩))
  · intro f; fin_cases f
    · refine le_antisymm ?_ ?_
      · rw [acCongruenceClosure_le_iff]
        refine ⟨fun p hp ↦ ?_,
          fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
        rcases hp with ⟨q, hq, rfl⟩ | hp
        · rw [witnessCombinedPurified_constEqs, Set.mem_singleton_iff] at hq; subst hq
          exact acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc23)
        · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
          rw [witnessCombinedPurified_acEqs] at hr
          have hr' : r = ⟨{(0 : Fin 4), 0}, {2}⟩ := by simpa using hr
          subst hr'
          exact acCongruenceClosure_trans (acCongruenceClosure_of_mem (Or.inr
            (witness_acRuleTermPair_mem 0 witnessPurifiedEquations (by simp) (by simp)
              (by rw [witnessPurifiedEquations_acEqs]; simp))))
            (acCongruenceClosure_trans (acCongruenceClosure_acMultisetTerm_singleton _ 0 _)
              (acCongruenceClosure_trans
                (acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc23))
                (acCongruenceClosure_symm (acCongruenceClosure_acMultisetTerm_singleton _ 0 _))))
      · rw [acCongruenceClosure_le_iff]
        refine ⟨fun p hp ↦ ?_,
          fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
        rcases hp with ⟨q, hq, rfl⟩ | hp
        · rw [witnessPurifiedEquations_constEqs, Set.mem_singleton_iff] at hq; subst hq
          exact acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc32)
        · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
          rw [witnessPurifiedEquations_acEqs] at hr
          have hr' : r = ⟨{(0 : Fin 4), 0}, {3}⟩ := by simpa using hr
          subst hr'
          exact acCongruenceClosure_trans (acCongruenceClosure_of_mem (Or.inr
            (witness_acRuleTermPair_mem 0 witnessCombinedPurified (by simp) (by simp)
              (by rw [witnessCombinedPurified_acEqs]; simp))))
            (acCongruenceClosure_trans (acCongruenceClosure_acMultisetTerm_singleton _ 0 _)
              (acCongruenceClosure_trans
                (acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc32))
                (acCongruenceClosure_symm (acCongruenceClosure_acMultisetTerm_singleton _ 0 _))))
    · have hcomm : ({(2 : Fin 4), 0} : Multiset (Fin 4)) = {(0 : Fin 4), 2} :=
        Multiset.pair_comm 2 0
      refine le_antisymm ?_ ?_
      · rw [acCongruenceClosure_le_iff]
        refine ⟨fun p hp ↦ ?_,
          fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
        rcases hp with ⟨q, hq, rfl⟩ | hp
        · rw [witnessCombinedPurified_constEqs, Set.mem_singleton_iff] at hq; subst hq
          exact acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc23)
        · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
          rw [witnessCombinedPurified_acEqs] at hr
          have hr' : r = ⟨{(2 : Fin 4), 0}, {1}⟩ := by simpa using hr
          subst hr'
          have hrule : acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
              (acConstPairs witnessPurifiedEquations.constEqs ∪ acRuleTermPairs (1 : Fin 2)
                (witnessPurifiedEquations.acEqs 1) (witnessPurifiedEquations.acNonempty 1))
              (acMultisetTerm (1 : Fin 2) ({(0 : Fin 4), 2} : Multiset (Fin 4)) (by simp))
              (acMultisetTerm (1 : Fin 2) ({(1 : Fin 4)} : Multiset (Fin 4)) (by simp)) :=
            acCongruenceClosure_of_mem (Or.inr (witness_acRuleTermPair_mem 1
              witnessPurifiedEquations (by simp) (by simp)
              (by rw [witnessPurifiedEquations_acEqs]; simp)))
          rwa [acMultisetTerm_congr 1 _ _ hcomm.symm] at hrule
      · rw [acCongruenceClosure_le_iff]
        refine ⟨fun p hp ↦ ?_,
          fun _ he σ ↦ Congruence.semanticCongruenceClosure_of_finEquation_subst he σ⟩
        rcases hp with ⟨q, hq, rfl⟩ | hp
        · rw [witnessPurifiedEquations_constEqs, Set.mem_singleton_iff] at hq; subst hq
          exact acCongruenceClosure_mono Set.subset_union_left (acCongruenceClosure_symm hc32)
        · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
          rw [witnessPurifiedEquations_acEqs] at hr
          have hr' : r = ⟨{(0 : Fin 4), 2}, {1}⟩ := by simpa using hr
          subst hr'
          have hrule : acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
              (acConstPairs witnessCombinedPurified.constEqs ∪ acRuleTermPairs (1 : Fin 2)
                (witnessCombinedPurified.acEqs 1) (witnessCombinedPurified.acNonempty 1))
              (acMultisetTerm (1 : Fin 2) ({(2 : Fin 4), 0} : Multiset (Fin 4)) (by simp))
              (acMultisetTerm (1 : Fin 2) ({(1 : Fin 4)} : Multiset (Fin 4)) (by simp)) :=
            acCongruenceClosure_of_mem (Or.inr (witness_acRuleTermPair_mem 1
              witnessCombinedPurified (by simp) (by simp)
              (by rw [witnessCombinedPurified_acEqs]; simp)))
          rwa [acMultisetTerm_congr 1 _ _ hcomm] at hrule

/-- Left-hand witness term `f₀(g(c₀), c₁)` for AC vs. uninterpreted separation. -/
def witnessTerm₁ : ACUninterpTerm (Fin 2) Unit (fun _ ↦ 1) (Fin 4) :=
  acBin 0 (acUninterp () ![acConst 0]) (acConst 1)

/-- Definitional expansion of `witnessTerm₁`. -/
theorem witnessTerm₁_def :
    witnessTerm₁ = acBin (0 : Fin 2) (acUninterp () ![acConst (0 : Fin 4)]) (acConst 1) := by rfl

/-- Right-hand witness term `f₀(c₁, c₂)` for AC vs. uninterpreted separation. -/
def witnessTerm₂ : ACUninterpTerm (Fin 2) Unit (fun _ ↦ 1) (Fin 4) :=
  acBin 0 (acConst 1) (acConst 2)

/-- Definitional expansion of `witnessTerm₂`. -/
theorem witnessTerm₂_def :
    witnessTerm₂ = acBin (0 : Fin 2) (acConst (1 : Fin 4)) (acConst 2) := by rfl

/-- Positive AC congruence witness: `witnessTerm₁` and `witnessTerm₂` are equivalent in
`acCongruenceClosure` over `witnessPurifiedEquations.toPairs`. -/
theorem witnessPurifiedEquations_acCongruenceClosure :
    acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
      witnessPurifiedEquations.toPairs witnessTerm₁ witnessTerm₂ := by
  let a : FlatApp Unit (fun _ ↦ 1) (Fin 4) := ⟨(), Nat.zero_lt_one, fun _ ↦ 0⟩
  have ha : (a.toACTerm (F_AC := Fin 2), acConst (2 : Fin 4)) ∈
      witnessPurifiedEquations.toPairs :=
    (PurifiedEquations.mem_toPairs_iff).mpr
      (Or.inr (Or.inl ⟨(a, 2), by rw [witnessPurifiedEquations_flatEqs]; rfl,
        FlatEq.toACPair_def (a, 2)⟩))
  have harg :
      (fun _ : Fin 1 ↦ acConst (F_AC := Fin 2) (F_U := Unit) (ar := fun _ ↦ 1) (0 : Fin 4)) =
        ![acConst 0] := by
    ext i; fin_cases i; rfl
  have hg : acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4)
      witnessPurifiedEquations.toPairs (acUninterp () ![acConst 0]) (acConst 2) := by
    have hmem := acCongruenceClosure_of_mem ha
    rwa [FlatApp.toACTerm_def, harg] at hmem
  exact acCongruenceClosure_trans
    (acCongruenceClosure_bin_congr 0 hg (acCongruenceClosure_refl _ _))
    (acCongruenceClosure_comm _ 0 (acConst 2) (acConst 1))

private lemma realize_acMultisetTerm_eq_of_forall {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ}
    {C : Type w} {M : Type w'} [(acUninterpLang F_AC F_U ar C).Structure M]
    (f : F_AC) {m : Multiset C} (hm : m ≠ 0) (y : M)
    (h : ∀ (c : C) (l : List C), (c ::ₘ (l : Multiset C)) = m →
      (acListTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f c l).realize
        (Empty.elim : Empty → M) = y) :
    (acMultisetTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f m hm).realize
      (Empty.elim : Empty → M) = y := by
  rw [acMultisetTerm_def]
  exact h _ _ (exists_cons_coe_eq_of_ne_zero hm).choose_spec.choose_spec

/-- Negative separation witness: `witnessTerm₁` and `witnessTerm₂` are NOT equivalent in
uninterpreted `groundCongruenceClosure` over `witnessPurifiedEquations.toPairs`. -/
theorem witnessPurifiedEquations_not_groundCongruenceClosure :
    ¬ Congruence.groundCongruenceClosure (acUninterpLang (Fin 2) Unit (fun _ ↦ 1) (Fin 4))
        witnessPurifiedEquations.toPairs witnessTerm₁ witnessTerm₂ := by
  let _ : (acUninterpLang (Fin 2) Unit (fun _ ↦ 1) (Fin 4)).Structure (Fin 5) :=
    mkACUninterpStructure
      (fun f x y ↦ if f = 0 then (if x = 2 ∧ y = 1 then 4 else 2) else 1)
      (fun _ _ ↦ 2)
      (fun c ↦ if c = 3 then 2 else c.castSucc)
  have hModels :
      GroundModels (L := acUninterpLang (Fin 2) Unit (fun _ ↦ 1) (Fin 4))
        (Fin 5) witnessPurifiedEquations.toPairs := by
    rw [groundModels_iff]; intro p hp
    rcases (PurifiedEquations.mem_toPairs_iff).mp hp with
      ⟨_, hq, rfl⟩ | ⟨_, he, rfl⟩ | ⟨f, hp⟩
    · rw [witnessPurifiedEquations_constEqs, Set.mem_singleton_iff] at hq; subst hq
      rw [realize_acConst, realize_acConst, acConstVal_mkACUninterpStructure,
        acConstVal_mkACUninterpStructure]
      decide
    · rw [witnessPurifiedEquations_flatEqs, Set.mem_singleton_iff] at he; subst he
      rw [FlatEq.toACPair_fst, FlatEq.toACPair_snd, FlatApp.toACTerm_def,
        realize_acUninterp, acUninterpMap_mkACUninterpStructure, realize_acConst,
        acConstVal_mkACUninterpStructure]
      decide
    · rcases (mem_acRuleTermPairs_iff).mp hp with ⟨r, hr, rfl⟩
      rw [witnessPurifiedEquations_acEqs] at hr; fin_cases f
      · have hr' : r = ⟨{(0 : Fin 4), 0}, {3}⟩ := by simpa using hr
        subst hr'
        refine Eq.trans
          (realize_acMultisetTerm_eq_of_forall _ _ (2 : Fin 5) fun c l hcl ↦ ?_)
          (Eq.symm (realize_acMultisetTerm_eq_of_forall _ _ (2 : Fin 5) fun c l hcl ↦ ?_))
        · dsimp only at hcl
          have hc : c ∈ ({(0 : Fin 4), 0} : Multiset (Fin 4)) :=
            hcl ▸ Multiset.mem_cons_self _ _
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            or_self] at hc
          subst hc; have hlen := congrArg Multiset.card hcl
          cases l with
          | nil => simp at hlen
          | cons _ _ =>
            rw [acListTerm_cons, realize_acBin, realize_acConst,
              acBinMap_mkACUninterpStructure, acConstVal_mkACUninterpStructure]; simp
        · dsimp only at hcl
          have hc : c ∈ ({(3 : Fin 4)} : Multiset (Fin 4)) :=
            hcl ▸ Multiset.mem_cons_self _ _
          rw [Multiset.mem_singleton] at hc; subst hc; have hlen := congrArg Multiset.card hcl
          cases l with
          | cons _ _ => simp at hlen
          | nil => rw [acListTerm_nil, realize_acConst, acConstVal_mkACUninterpStructure]; decide
      · have hr' : r = ⟨{(0 : Fin 4), 2}, {1}⟩ := by simpa using hr
        subst hr'
        refine Eq.trans
          (realize_acMultisetTerm_eq_of_forall _ _ (1 : Fin 5) fun c l hcl ↦ ?_)
          (Eq.symm (realize_acMultisetTerm_eq_of_forall _ _ (1 : Fin 5) fun c l hcl ↦ ?_))
        · have hlen := congrArg Multiset.card hcl
          cases l with
          | nil => simp at hlen
          | cons _ _ => rw [acListTerm_cons, realize_acBin, acBinMap_mkACUninterpStructure]; simp
        · dsimp only at hcl
          have hc : c ∈ ({(1 : Fin 4)} : Multiset (Fin 4)) :=
            hcl ▸ Multiset.mem_cons_self _ _
          rw [Multiset.mem_singleton] at hc; subst hc; have hlen := congrArg Multiset.card hcl
          cases l with
          | cons _ _ => simp at hlen
          | nil => rw [acListTerm_nil, realize_acConst, acConstVal_mkACUninterpStructure]; decide
  intro hgcc
  have heq := groundRealize_eq_of_groundCongruenceClosure hModels hgcc
  have hv1 : witnessTerm₁.realize (Empty.elim : Empty → Fin 5) = 4 := by
    rw [witnessTerm₁_def, realize_acBin, realize_acUninterp, realize_acConst,
      acBinMap_mkACUninterpStructure, acUninterpMap_mkACUninterpStructure,
      acConstVal_mkACUninterpStructure]
    decide
  have hv2 : witnessTerm₂.realize (Empty.elim : Empty → Fin 5) = 2 := by
    rw [witnessTerm₂_def, realize_acBin, realize_acConst, realize_acConst,
      acBinMap_mkACUninterpStructure, acConstVal_mkACUninterpStructure,
      acConstVal_mkACUninterpStructure]
    decide
  rw [hv1, hv2] at heq; exact absurd heq (by decide)

/-- **Combined Non-Vacuity and Separation Witness**: there exist two distinct finite
`PurifiedEquations` presentations `P, R` over two AC operators (`Fin 2`) and one unary
uninterpreted operator (`Unit`) with identical AC ground congruence closures, together with ground
terms `t₁, t₂` equated by `acCongruenceClosure` (and `R.toPairs`) yet separated by uninterpreted
`groundCongruenceClosure`. -/
theorem exists_finite_purified_component_ac_separation :
    ∃ (P R : PurifiedEquations (Fin 2) Unit (fun _ ↦ 1) (Fin 4))
      (t₁ t₂ : ACUninterpTerm (Fin 2) Unit (fun _ ↦ 1) (Fin 4)),
      P.IsFinite ∧ R.IsFinite ∧ P ≠ R ∧
        acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4) R.toPairs =
          acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4) P.toPairs ∧
        acCongruenceClosure (Fin 2) Unit (fun _ ↦ 1) (Fin 4) R.toPairs t₁ t₂ ∧
        ¬ Congruence.groundCongruenceClosure (acUninterpLang (Fin 2) Unit (fun _ ↦ 1) (Fin 4))
            P.toPairs t₁ t₂ :=
  ⟨witnessPurifiedEquations, witnessCombinedPurified, witnessTerm₁, witnessTerm₂,
    witnessPurifiedEquations_isFinite, witnessCombinedPurified_isFinite,
    fun h ↦ by
      have h' := congrArg PurifiedEquations.constEqs h
      rw [witnessPurifiedEquations_constEqs, witnessCombinedPurified_constEqs] at h'
      have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ ({((3 : Fin 4), (2 : Fin 4))} : Set _) :=
        h' ▸ Set.mem_singleton _
      simp at h23,
    witnessCombinedPurified_acCongruenceClosure_eq,
    witnessCombinedPurified_acCongruenceClosure_eq ▸ witnessPurifiedEquations_acCongruenceClosure,
    witnessPurifiedEquations_not_groundCongruenceClosure⟩

end Witnesses

end FirstOrder.Language

end
