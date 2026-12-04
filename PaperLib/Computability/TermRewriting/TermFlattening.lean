module

public import PaperLib.Computability.TermRewriting.ACPurification
public import PaperLib.Computability.TermRewriting.UninterpretedCC

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# Signature Splitting and Recursive Term Flattening for Ground Equations

Signature decomposition into positive-arity function symbols and nullary constants, definitional
constant extensions for DAG-shared subterms, and recursive flattening of uninterpreted ground
equations and disequations inside `namespace FirstOrder.Language`.

## Main declarations

* **Positive-arity and nullary signature splitting**: `FirstOrder.Language.PosSym`,
  `FirstOrder.Language.NullSym`, `FirstOrder.Language.ofAritySplitLHom`,
  `FirstOrder.Language.ofArityUnsplitLHom`,
  `FirstOrder.Language.ofAritySplit_conservative_extension`.
* **Definitional constant extensions**: `FirstOrder.Language.FlattenAux`,
  `FirstOrder.Language.extendConstFlatLHom`, `FirstOrder.Language.flatConstDefPairs`,
  `FirstOrder.Language.groundCongruenceClosure_extendConst_conservative_extension`.
* **Recursive term and equation flattening**: `FirstOrder.Language.flattenHead`,
  `FirstOrder.Language.flattenTermFlatEqs`, `FirstOrder.Language.flattenEquationsConstEqs`,
  `FirstOrder.Language.flattenEquationsFlatEqs`, `FirstOrder.Language.flattenEquations_finite`,
  `FirstOrder.Language.flattenEquations_conservative_extension`,
  `FirstOrder.Language.groundSat_flattenEquations_conservative_extension`.
* **Non-vacuity witness**: `FirstOrder.Language.exists_flattenEquations_witness`.

## Formalization notes

None.
-/

public section

universe u v w w'

namespace FirstOrder.Language

section SignatureSplitting

/-- Positive-arity function symbols of an algebraic signature `(F, ar)`. -/
abbrev PosSym (F : Type u) (ar : F → ℕ) : Type u := {f : F // 0 < ar f}

/-- Nullary (constant) symbols of an algebraic signature `(F, ar)`. -/
abbrev NullSym (F : Type u) (ar : F → ℕ) : Type u := {f : F // ar f = 0}

/-- Language homomorphism splitting `ofArity F ar` into positive-arity and nullary symbols. -/
def ofAritySplitLHom (F : Type u) (ar : F → ℕ) :
    ofArity F ar →ᴸ
      ofArity (PosSym F ar ⊕ NullSym F ar)
        (Sum.elim (fun f ↦ ar f.1) (fun _ ↦ 0)) where
  onFunction {_} fn :=
    if hpos : 0 < ar fn.1 then ⟨Sum.inl ⟨fn.1, hpos⟩, fn.2⟩
    else
      have h0 : ar fn.1 = 0 := Nat.eq_zero_of_not_pos hpos
      ⟨Sum.inr ⟨fn.1, h0⟩, h0.symm.trans fn.2⟩
  onRelation {_} r := Empty.elim r

/-- Definitional expansion of `ofAritySplitLHom`. -/
theorem ofAritySplitLHom_def (F : Type u) (ar : F → ℕ) :
    ofAritySplitLHom F ar =
      { onFunction := fun {_} fn ↦
          if hpos : 0 < ar fn.1 then ⟨Sum.inl ⟨fn.1, hpos⟩, fn.2⟩
          else
            have h0 : ar fn.1 = 0 := Nat.eq_zero_of_not_pos hpos
            ⟨Sum.inr ⟨fn.1, h0⟩, h0.symm.trans fn.2⟩
        onRelation := fun {_} r ↦ Empty.elim r } := by rfl

/-- Action of `ofAritySplitLHom` on function symbols. -/
theorem ofAritySplitLHom_onFunction (F : Type u) (ar : F → ℕ) {n : ℕ}
    (fn : (ofArity F ar).Functions n) :
    (ofAritySplitLHom F ar).onFunction fn =
      if hpos : 0 < ar fn.1 then ⟨Sum.inl ⟨fn.1, hpos⟩, fn.2⟩
      else
        have h0 : ar fn.1 = 0 := Nat.eq_zero_of_not_pos hpos
        ⟨Sum.inr ⟨fn.1, h0⟩, h0.symm.trans fn.2⟩ := by rfl

/-- Language homomorphism merging split positive-arity and nullary symbols to `ofArity F ar`. -/
def ofArityUnsplitLHom (F : Type u) (ar : F → ℕ) :
    ofArity (PosSym F ar ⊕ NullSym F ar)
      (Sum.elim (fun f ↦ ar f.1) (fun _ ↦ 0)) →ᴸ ofArity F ar where
  onFunction {_} fn := match fn with
    | ⟨Sum.inl f, hf⟩ => ⟨f.1, hf⟩
    | ⟨Sum.inr c, hc⟩ => ⟨c.1, c.2.trans hc⟩
  onRelation {_} r := Empty.elim r

/-- Definitional expansion of `ofArityUnsplitLHom`. -/
theorem ofArityUnsplitLHom_def (F : Type u) (ar : F → ℕ) :
    ofArityUnsplitLHom F ar =
      { onFunction := fun {_} fn ↦ match fn with
          | ⟨Sum.inl f, hf⟩ => ⟨f.1, hf⟩
          | ⟨Sum.inr c, hc⟩ => ⟨c.1, c.2.trans hc⟩
        onRelation := fun {_} r ↦ Empty.elim r } := by rfl

/-- Action of `ofArityUnsplitLHom` on function symbols. -/
theorem ofArityUnsplitLHom_onFunction (F : Type u) (ar : F → ℕ) {n : ℕ}
    (fn : (ofArity (PosSym F ar ⊕ NullSym F ar)
      (Sum.elim (fun f ↦ ar f.1) (fun _ ↦ 0))).Functions n) :
    (ofArityUnsplitLHom F ar).onFunction fn = match fn with
      | ⟨Sum.inl f, hf⟩ => ⟨f.1, hf⟩
      | ⟨Sum.inr c, hc⟩ => ⟨c.1, c.2.trans hc⟩ := by rfl

/-- Round-trip identity on function symbols: unsplitting after splitting recovers `fn`. -/
@[simp] theorem ofArityUnsplit_onFunction_split (F : Type u) (ar : F → ℕ) {n : ℕ}
    (fn : (ofArity F ar).Functions n) :
    (ofArityUnsplitLHom F ar).onFunction ((ofAritySplitLHom F ar).onFunction fn) = fn := by
  rcases fn with ⟨f, hf⟩
  rw [ofAritySplitLHom_onFunction]
  split_ifs <;> rfl

/-- Round-trip identity: unsplitting after splitting recovers the original ground term. -/
@[simp] theorem ofArityUnsplit_onTerm_split (F : Type u) (ar : F → ℕ) (t : GroundTerm F ar) :
    (ofArityUnsplitLHom F ar).onTerm ((ofAritySplitLHom F ar).onTerm t) = t := by
  induction t with
  | var x => exact Empty.elim x
  | func fn ts ih =>
    change Term.func ((ofArityUnsplitLHom F ar).onFunction ((ofAritySplitLHom F ar).onFunction fn))
      (fun i ↦ (ofArityUnsplitLHom F ar).onTerm ((ofAritySplitLHom F ar).onTerm (ts i))) =
      Term.func fn ts
    rw [ofArityUnsplit_onFunction_split]
    exact congrArg (Term.func fn) (funext ih)

/-- `ofAritySplitLHom` is injective on function and relation symbols. -/
theorem ofAritySplitLHom_injective (F : Type u) (ar : F → ℕ) :
    (ofAritySplitLHom F ar).Injective := by
  refine ⟨fun {n} f₁ f₂ h ↦ ?_, fun {n} r₁ ↦ Empty.elim r₁⟩
  have h1 := congrArg ((ofArityUnsplitLHom F ar).onFunction (n := n)) h
  rwa [ofArityUnsplit_onFunction_split, ofArityUnsplit_onFunction_split] at h1

/-- `ofArityUnsplitLHom` is surjective on ground terms. -/
theorem ofArityUnsplitLHom_surjective (F : Type u) (ar : F → ℕ) :
    Function.Surjective ((ofArityUnsplitLHom F ar).onTerm (α := Empty)) :=
  fun t ↦ ⟨(ofAritySplitLHom F ar).onTerm t, ofArityUnsplit_onTerm_split F ar t⟩

/-- Splitting `ofArity F ar` into positive-arity symbols and constants conservatively preserves
ground congruence closure. -/
theorem ofAritySplit_conservative_extension (F : Type u) (ar : F → ℕ)
    (S : Set (GroundTerm F ar × GroundTerm F ar)) (s₁ s₂ : GroundTerm F ar) :
    Congruence.groundCongruenceClosure (ofArity F ar) S s₁ s₂ ↔
      Congruence.groundCongruenceClosure
        (ofArity (PosSym F ar ⊕ NullSym F ar) (Sum.elim (fun f ↦ ar f.1) (fun _ ↦ 0)))
        ((ofAritySplitLHom F ar).mapPair '' S)
        ((ofAritySplitLHom F ar).onTerm s₁)
        ((ofAritySplitLHom F ar).onTerm s₂) := by
  rw [← Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure,
    ← Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := Congruence.semanticCongruenceClosure_map (ofAritySplitLHom F ar) ∅ S ∅ h
    rwa [Set.image_empty, Set.union_empty] at hm
  · have hm := Congruence.semanticCongruenceClosure_map (ofArityUnsplitLHom F ar) ∅
      ((ofAritySplitLHom F ar).mapPair '' S) ∅ h
    rw [Set.image_empty, Set.union_empty,
      ofArityUnsplit_onTerm_split, ofArityUnsplit_onTerm_split] at hm
    have hsub :
        (ofArityUnsplitLHom F ar).mapPair '' ((ofAritySplitLHom F ar).mapPair '' S) ⊆ S := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [LHom.mapPair_def, LHom.mapPair_def]; dsimp only
      rwa [ofArityUnsplit_onTerm_split, ofArityUnsplit_onTerm_split]
    exact Congruence.semanticCongruenceClosure_mono Set.Subset.rfl hsub hm

end SignatureSplitting

section RecursiveFlattening

variable {F : Type u} {ar : F → ℕ} {C : Type v}

/-- Auxiliary constant symbol naming a nonconstant ground subterm over `F ⊕ C`. -/
@[ext]
structure FlattenAux (F : Type u) (ar : F → ℕ) (C : Type v) : Type (max u v) where
  /-- Underlying ground term named by this auxiliary constant. -/
  term : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))

/-- Language homomorphism extending constants `C` with auxiliary constants `Aux`. -/
def extendConstFlatLHom (F : Type u) (ar : F → ℕ) (C : Type v) (Aux : Type w) :
    ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) →ᴸ
      ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0)) where
  onFunction {_} f := ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨h | c, hf⟩ <;> exact hf⟩
  onRelation {_} r := Empty.elim r

/-- Definitional expansion of `extendConstFlatLHom`. -/
theorem extendConstFlatLHom_def (F : Type u) (ar : F → ℕ) (C : Type v) (Aux : Type w) :
    extendConstFlatLHom F ar C Aux =
      ⟨fun {_} f ↦ ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨h | c, hf⟩ <;> exact hf⟩,
        fun {_} r ↦ Empty.elim r⟩ := by rfl

/-- Action of `extendConstFlatLHom` on function symbols. -/
theorem extendConstFlatLHom_onFunction (F : Type u) (ar : F → ℕ) (C : Type v) (Aux : Type w)
    {n : ℕ} (f : (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Functions n) :
    (extendConstFlatLHom F ar C Aux).onFunction f =
      ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨h | c, hf⟩ <;> exact hf⟩ := by
  rw [extendConstFlatLHom_def]

/-- `extendConstFlatLHom` is injective on function and relation symbols. -/
theorem extendConstFlatLHom_injective (F : Type u) (ar : F → ℕ) (C : Type v) (Aux : Type w) :
    (extendConstFlatLHom F ar C Aux).Injective := by
  refine ⟨fun {n} f₁ f₂ h ↦ ?_, fun {n} r₁ ↦ Empty.elim r₁⟩
  rcases f₁ with ⟨x₁, hx₁⟩; rcases f₂ with ⟨x₂, hx₂⟩
  have h1 := congrArg Subtype.val h; simp only [extendConstFlatLHom_onFunction] at h1
  exact Subtype.ext (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩ h1)

/-- Evaluation of `extendConstFlatLHom` on `constTerm c`. -/
@[simp] theorem extendConstFlatLHom_onTerm_constTerm (Aux : Type w) (c : C) :
    (extendConstFlatLHom F ar C Aux).onTerm (constTerm c) =
      constTerm (F := F) (ar := ar) (Sum.inl c) := by
  rw [constTerm_def, constTerm_def, LHom.onTerm.eq_def]
  refine congrArg₂ Term.func ?_ (funext fun i ↦ Fin.elim0 i)
  exact Subtype.ext (by rw [extendConstFlatLHom_onFunction]; rfl)

/-- Evaluation of `extendConstFlatLHom` on an application of `Sum.inl h`. -/
theorem extendConstFlatLHom_onTerm_func_inl (Aux : Type w) {n : ℕ} (h : F)
    (hh : Sum.elim ar (fun _ ↦ 0) (Sum.inl h) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    (extendConstFlatLHom F ar C Aux).onTerm
        (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts) =
      Term.func (L := ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩
        fun i ↦ (extendConstFlatLHom F ar C Aux).onTerm (ts i) := by
  rw [LHom.onTerm.eq_def]
  exact congrArg₂ Term.func
    (Subtype.ext (by rw [extendConstFlatLHom_onFunction]; rfl)) rfl

/-- Constant pairs defining auxiliary constants `Aux → GroundTerm (F ⊕ C) ...` inside
`ofArity (F ⊕ (C ⊕ Aux))`. -/
def flatConstDefPairs {Aux : Type w}
    (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Set (GroundTerm (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))) :=
  Set.range fun u : Aux ↦
    (constTerm (Sum.inr u), (extendConstFlatLHom F ar C Aux).onTerm (defs u))

/-- Definitional expansion of `flatConstDefPairs`. -/
theorem flatConstDefPairs_def {Aux : Type w}
    (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    flatConstDefPairs defs = Set.range fun u : Aux ↦
      (constTerm (Sum.inr u), (extendConstFlatLHom F ar C Aux).onTerm (defs u)) := by rfl

/-- Membership characterization for `flatConstDefPairs`. -/
@[simp] theorem mem_flatConstDefPairs_iff {Aux : Type w}
    (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    {p : GroundTerm (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))} :
    p ∈ flatConstDefPairs defs ↔
      ∃ u : Aux, (constTerm (Sum.inr u), (extendConstFlatLHom F ar C Aux).onTerm (defs u)) = p :=
  Iff.rfl

@[instance_reducible] private noncomputable def flatDefsCollapseStruct (M : Type w')
    [(ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure M] {Aux : Type w}
    (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    (ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))).Structure M where
  funMap {_} fn args := match fn with
    | ⟨Sum.inl h, hh⟩ => Structure.funMap (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inl h, hh⟩ args
    | ⟨Sum.inr (Sum.inl c), hc⟩ => Structure.funMap
        (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inr c, hc⟩ args
    | ⟨Sum.inr (Sum.inr u), _⟩ => (defs u).realize (Empty.elim : Empty → M)
  RelMap {_} r := Empty.elim r

private lemma flatDefsCollapseStruct_realize_extend (M : Type w')
    [(ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))).Structure M] {Aux : Type w}
    (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    @Term.realize (ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))) M
        (flatDefsCollapseStruct M defs) Empty (Empty.elim : Empty → M)
        ((extendConstFlatLHom F ar C Aux).onTerm t) =
      t.realize (Empty.elim : Empty → M) := by
  let _ : (ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))).Structure M :=
    flatDefsCollapseStruct M defs
  induction t with
  | var x => exact Empty.elim x
  | func fn ts ih =>
    rw [LHom.onTerm.eq_def, Term.realize_func, Term.realize_func]
    rcases fn with ⟨h | c, hf⟩
    · change Structure.funMap (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hf⟩
          (fun i ↦ ((extendConstFlatLHom F ar C Aux).onTerm (ts i)).realize Empty.elim) = _
      congr 1; ext i; exact ih i
    · change Structure.funMap (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inr c, hf⟩
          (fun i ↦ ((extendConstFlatLHom F ar C Aux).onTerm (ts i)).realize Empty.elim) = _
      congr 1; ext i; exact ih i

/-- Adding definitional equations `u = defs u` for new constants `Aux` conservatively extends
uninterpreted ground congruence closure over `ofArity (F ⊕ C)`. -/
theorem groundCongruenceClosure_extendConst_conservative_extension
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    {Aux : Type w} (defs : Aux → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
    (s₁ s₂ : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0)))
        ((extendConstFlatLHom F ar C Aux).mapPair '' S ∪ flatConstDefPairs defs)
        ((extendConstFlatLHom F ar C Aux).onTerm s₁)
        ((extendConstFlatLHom F ar C Aux).onTerm s₂) ↔
      Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) S s₁ s₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [groundCongruenceClosure_iff_groundEntails, groundEntails_def]
    intro M _ _ hS
    let _ : (ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))).Structure M :=
      flatDefsCollapseStruct M defs
    have hMod : GroundModels (L := ofArity (F ⊕ (C ⊕ Aux)) (Sum.elim ar (fun _ ↦ 0))) M
        ((extendConstFlatLHom F ar C Aux).mapPair '' S ∪ flatConstDefPairs defs) := by
      rw [groundModels_iff]; rintro _ (⟨q, hq, rfl⟩ | ⟨u, rfl⟩)
      · rw [LHom.mapPair_fst, LHom.mapPair_snd,
          flatDefsCollapseStruct_realize_extend M defs q.1,
          flatDefsCollapseStruct_realize_extend M defs q.2]
        exact (groundModels_iff.mp hS) q hq
      · dsimp only; rw [constTerm_def, Term.realize_func]
        change (defs u).realize Empty.elim = _
        exact (flatDefsCollapseStruct_realize_extend M defs (defs u)).symm
    have heq := groundRealize_eq_of_groundCongruenceClosure hMod h
    rwa [flatDefsCollapseStruct_realize_extend M defs s₁,
      flatDefsCollapseStruct_realize_extend M defs s₂] at heq
  · rw [← Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure] at h ⊢
    have hmap := Congruence.semanticCongruenceClosure_map (extendConstFlatLHom F ar C Aux)
      ∅ S ∅ h
    rw [Set.image_empty, Set.union_empty] at hmap
    exact Congruence.semanticCongruenceClosure_mono Set.Subset.rfl Set.subset_union_left hmap

/-- Map a ground term over `F ⊕ C` to its constant representative in `C ⊕ FlattenAux F ar C`. -/
noncomputable def flattenHead :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) → C ⊕ FlattenAux F ar C
  | Term.var x => Empty.elim x
  | Term.func fn ts =>
    match fn.1 with
    | Sum.inr c => Sum.inl c
    | Sum.inl _ => Sum.inr ⟨Term.func fn ts⟩

/-- Definitional expansion of `flattenHead`. -/
theorem flattenHead_def :
    (flattenHead (F := F) (ar := ar) (C := C)) = fun t ↦ match t with
      | Term.var x => Empty.elim x
      | Term.func fn ts =>
        match fn.1 with
        | Sum.inr c => Sum.inl c
        | Sum.inl _ => Sum.inr ⟨Term.func fn ts⟩ := by
  ext t; cases t with
  | var x => exact Empty.elim x
  | func fn ts => rcases fn with ⟨_ | _, _⟩ <;> rfl

/-- Definitional expansion of `flattenHead` on `constTerm c`. -/
@[simp] theorem flattenHead_constTerm (c : C) :
    flattenHead (F := F) (ar := ar) (constTerm c) = Sum.inl c := by
  rw [constTerm_def]; rfl

/-- Definitional expansion of `flattenHead` on a function node `Sum.inl h`. -/
@[simp] theorem flattenHead_func_inl {n : ℕ} (h : F)
    (hh : Sum.elim ar (fun _ ↦ 0) (Sum.inl h) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    flattenHead (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inl h, hh⟩ ts) =
      Sum.inr ⟨Term.func ⟨Sum.inl h, hh⟩ ts⟩ := by rfl

/-- Definitional expansion of `flattenHead` on a constant node `Sum.inr c`. -/
@[simp] theorem flattenHead_func_inr {n : ℕ} (c : C)
    (hh : Sum.elim ar (fun _ ↦ 0) (Sum.inr c) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    flattenHead (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inr c, hh⟩ ts) = Sum.inl c := by rfl

/-- Flat equations generated by recursively flattening all nonconstant subterms of `t`. -/
noncomputable def flattenTermFlatEqs :
    GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) → Set (FlatEq F ar (C ⊕ FlattenAux F ar C))
  | Term.var x => Empty.elim x
  | Term.func fn ts =>
    match hf : fn.1 with
    | Sum.inr _ => ∅
    | Sum.inl h =>
      (⋃ i : Fin _, flattenTermFlatEqs (ts i)) ∪
        if hpos : 0 < ar h then
          {(⟨h, hpos, fun i ↦ flattenHead
              (ts (Fin.cast ((congrArg (Sum.elim ar (fun _ ↦ 0)) hf).symm.trans fn.2) i))⟩,
            Sum.inr ⟨Term.func fn ts⟩)}
        else ∅

/-- Definitional expansion of `flattenTermFlatEqs`. -/
theorem flattenTermFlatEqs_def :
    (flattenTermFlatEqs (F := F) (ar := ar) (C := C)) = fun t ↦ match t with
      | Term.var x => Empty.elim x
      | Term.func fn ts =>
        match hf : fn.1 with
        | Sum.inr _ => ∅
        | Sum.inl h =>
          (⋃ i : Fin _, flattenTermFlatEqs (ts i)) ∪
            if hpos : 0 < ar h then
              {(⟨h, hpos, fun i ↦ flattenHead
                  (ts (Fin.cast ((congrArg (Sum.elim ar (fun _ ↦ 0)) hf).symm.trans fn.2) i))⟩,
                Sum.inr ⟨Term.func fn ts⟩)}
            else ∅ := by
  ext t; cases t with
  | var x => exact Empty.elim x
  | func fn ts => rcases fn with ⟨_ | _, _⟩ <;> rfl

/-- Flat equations generated by `flattenTermFlatEqs` at `constTerm c` are empty. -/
@[simp] theorem flattenTermFlatEqs_constTerm (c : C) :
    flattenTermFlatEqs (F := F) (ar := ar) (constTerm c) = ∅ := by
  rw [constTerm_def]; rfl

/-- Flat equations generated by `flattenTermFlatEqs` at a constant node `Sum.inr c`. -/
@[simp] theorem flattenTermFlatEqs_func_inr {n : ℕ} (c : C)
    (hh : Sum.elim ar (fun _ ↦ 0) (Sum.inr c) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    flattenTermFlatEqs (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inr c, hh⟩ ts) = ∅ := by rfl

/-- Flat equations generated by `flattenTermFlatEqs` at a function node `Sum.inl h`. -/
@[simp] theorem flattenTermFlatEqs_func_inl {n : ℕ} (h : F)
    (hh : Sum.elim ar (fun _ ↦ 0) (Sum.inl h) = n)
    (ts : Fin n → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    flattenTermFlatEqs (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
        ⟨Sum.inl h, hh⟩ ts) =
      (⋃ i : Fin n, flattenTermFlatEqs (ts i)) ∪
        if hpos : 0 < ar h then
          {(⟨h, hpos, fun i ↦ flattenHead (ts (Fin.cast hh i))⟩,
            Sum.inr ⟨Term.func ⟨Sum.inl h, hh⟩ ts⟩)}
        else ∅ := by rfl

/-- Every ground term generates finitely many flat equations under `flattenTermFlatEqs`. -/
theorem flattenTermFlatEqs_finite (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    (flattenTermFlatEqs t).Finite := by
  induction t with
  | var x => exact Empty.elim x
  | func fn ts ih =>
    rcases fn with ⟨h | c, hh⟩
    · rw [flattenTermFlatEqs_func_inl]
      refine (Set.finite_iUnion ih).union ?_; split_ifs <;> simp
    · rw [flattenTermFlatEqs_func_inr]; exact Set.finite_empty

/-- Constant equations produced by flattening a set `S` of ground equations. -/
noncomputable def flattenEquationsConstEqs
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    Set ((C ⊕ FlattenAux F ar C) × (C ⊕ FlattenAux F ar C)) :=
  (fun p ↦ (flattenHead p.1, flattenHead p.2)) '' S

/-- Definitional expansion of `flattenEquationsConstEqs`. -/
theorem flattenEquationsConstEqs_def
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    flattenEquationsConstEqs S = (fun p ↦ (flattenHead p.1, flattenHead p.2)) '' S := by rfl

/-- Flat equations produced by flattening all terms in a set `S` of ground equations. -/
noncomputable def flattenEquationsFlatEqs
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    Set (FlatEq F ar (C ⊕ FlattenAux F ar C)) :=
  ⋃ p ∈ S, flattenTermFlatEqs p.1 ∪ flattenTermFlatEqs p.2

/-- Definitional expansion of `flattenEquationsFlatEqs`. -/
theorem flattenEquationsFlatEqs_def
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    flattenEquationsFlatEqs S = ⋃ p ∈ S, flattenTermFlatEqs p.1 ∪ flattenTermFlatEqs p.2 := by rfl

/-- Flattening a finite set of ground equations produces finitely many constant and flat
equations. -/
theorem flattenEquations_finite
    {S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))} (hS : S.Finite) :
    (flattenEquationsConstEqs S).Finite ∧ (flattenEquationsFlatEqs S).Finite :=
  ⟨hS.image _, hS.biUnion fun p _ ↦
    (flattenTermFlatEqs_finite p.1).union (flattenTermFlatEqs_finite p.2)⟩

private lemma flattenTerm_sound (har : ∀ h : F, 0 < ar h)
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure
        (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        (FlatEq.toPair '' flattenTermFlatEqs t)
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).onTerm t)
        (constTerm (flattenHead t)) := by
  induction t with
  | var x => exact Empty.elim x
  | func fn ts ih =>
    rcases fn with ⟨h | c, hh⟩
    · have hsub : ∀ i : Fin _,
          FlatEq.toPair '' flattenTermFlatEqs (ts i) ⊆
            FlatEq.toPair '' flattenTermFlatEqs
              (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
                ⟨Sum.inl h, hh⟩ ts) := by
        intro i; rw [flattenTermFlatEqs_func_inl]
        exact Set.image_mono
          ((Set.subset_iUnion (fun j ↦ flattenTermFlatEqs (ts j)) i).trans Set.subset_union_left)
      have hcong := Congruence.groundCongruenceClosure_fun_equiv
        (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        (S := FlatEq.toPair '' flattenTermFlatEqs
          (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts))
        ⟨Sum.inl h, hh⟩
        fun i ↦ Congruence.groundCongruenceClosure_mono (hsub i) (ih i)
      rw [← extendConstFlatLHom_onTerm_func_inl] at hcong
      let e : FlatEq F ar (C ⊕ FlattenAux F ar C) :=
        (⟨h, har h, fun i ↦ flattenHead (ts (Fin.cast hh i))⟩,
          Sum.inr ⟨Term.func ⟨Sum.inl h, hh⟩ ts⟩)
      have hflat : e ∈ flattenTermFlatEqs
          (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts) := by
        rw [flattenTermFlatEqs_func_inl]; refine Or.inr ?_
        rw [dite_eq_left (har h), Set.mem_singleton_iff]
      have he : Congruence.groundCongruenceClosure
          (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
          (FlatEq.toPair '' flattenTermFlatEqs
            (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts))
          e.1.toTerm (constTerm e.2) := by
        have hmem := Congruence.groundCongruenceClosure_of_mem
          (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
          (Set.mem_image_of_mem FlatEq.toPair hflat)
        rwa [FlatEq.toPair_fst, FlatEq.toPair_snd] at hmem
      rw [FlatApp.toTerm_def] at he
      have he' : Congruence.groundCongruenceClosure
          (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
          (FlatEq.toPair '' flattenTermFlatEqs
            (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts))
          (Term.func (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl h, hh⟩ fun i ↦ constTerm (flattenHead (ts i)))
          (constTerm (flattenHead
            (Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ⟨Sum.inl h, hh⟩ ts))) := by
        rw [flattenHead_func_inl]
        have heq_lhs : Term.func
            (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl h, hh⟩ (fun i ↦ constTerm (flattenHead (ts i))) =
            GroundTerm.func (Sum.inl h) fun i ↦ constTerm (flattenHead (ts (Fin.cast hh i))) := by
          change ar h = _ at hh; subst hh; rfl
        rw [heq_lhs]; exact he
      exact Congruence.groundCongruenceClosure_trans hcong he'
    · have h0 : Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          ⟨Sum.inr c, hh⟩ ts = constTerm c := by
        change (0 : ℕ) = _ at hh; cases hh
        rw [constTerm_def]
        exact congrArg₂ Term.func (Subtype.ext rfl) (funext fun i ↦ Fin.elim0 i)
      rw [h0, extendConstFlatLHom_onTerm_constTerm, flattenHead_constTerm]
      exact Congruence.groundCongruenceClosure_refl _ _

private lemma flattenHead_closure
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure
        (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).mapPair '' S ∪
          flatConstDefPairs (FlattenAux.term :
            FlattenAux F ar C → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
        (constTerm (flattenHead t))
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).onTerm t) := by
  induction t with
  | var x => exact Empty.elim x
  | func fn ts _ =>
    rcases fn with ⟨h | c, hh⟩
    · rw [flattenHead_func_inl h hh ts]
      exact Congruence.groundCongruenceClosure_of_mem
        (Or.inr ⟨⟨Term.func ⟨Sum.inl h, hh⟩ ts⟩, rfl⟩)
    · have h0 : Term.func (L := ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
          ⟨Sum.inr c, hh⟩ ts = constTerm c := by
        change (0 : ℕ) = _ at hh; cases hh
        rw [constTerm_def]
        exact congrArg₂ Term.func (Subtype.ext rfl) (funext fun i ↦ Fin.elim0 i)
      rw [h0, flattenHead_constTerm, extendConstFlatLHom_onTerm_constTerm]
      exact Congruence.groundCongruenceClosure_refl _ _

private lemma flattenTermFlatEqs_le_closure
    (S : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    (t : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure
        (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        (FlatEq.toPair '' flattenTermFlatEqs t) ≤
      Congruence.groundCongruenceClosure
        (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).mapPair '' S ∪
          flatConstDefPairs (FlattenAux.term :
            FlattenAux F ar C → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) := by
  induction t with
  | var x => exact Empty.elim x
  | func fn ts ih =>
    rcases fn with ⟨h | c, hh⟩
    · rw [Congruence.groundCongruenceClosure_le_iff]
      rintro _ ⟨e, he, rfl⟩
      rw [flattenTermFlatEqs_func_inl] at he
      rcases he with he | he
      · rcases Set.mem_iUnion.mp he with ⟨i, hi⟩
        exact ih i (Congruence.groundCongruenceClosure_of_mem ⟨e, hi, rfl⟩)
      · split_ifs at he with hpos
        · rw [Set.mem_singleton_iff] at he; subst he
          rw [FlatEq.toPair_fst, FlatEq.toPair_snd, FlatApp.toTerm_def]; dsimp only
          have hcong := Congruence.groundCongruenceClosure_fun_equiv
            (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
            ⟨Sum.inl h, hh⟩ fun i ↦ flattenHead_closure S (ts i)
          rw [← extendConstFlatLHom_onTerm_func_inl] at hcong
          have heq_lhs : GroundTerm.func (Sum.inl h)
                (fun i ↦ constTerm (flattenHead (ts (Fin.cast hh i)))) =
              Term.func (L := ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
                ⟨Sum.inl h, hh⟩ fun i ↦ constTerm (flattenHead (ts i)) := by
            change ar h = _ at hh; subst hh; rfl
          rw [heq_lhs]
          exact Congruence.groundCongruenceClosure_trans hcong
            (Congruence.groundCongruenceClosure_symm
              (flattenHead_closure S (Term.func ⟨Sum.inl h, hh⟩ ts)))
        · exact False.elim he
    · rw [flattenTermFlatEqs_func_inr, Set.image_empty,
        Congruence.groundCongruenceClosure_empty]
      exact bot_le

/-- **Flattening Conservative Extension Theorem**: under positive function arity
`∀ h : F, 0 < ar h`, flattening `S` into constant equations `flattenEquationsConstEqs S` and
flat equations `flattenEquationsFlatEqs (S ∪ D)` conservatively extends uninterpreted ground
congruence closure over `S`. -/
theorem flattenEquations_conservative_extension (har : ∀ h : F, 0 < ar h)
    (S D : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))))
    (s₁ s₂ : GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) :
    Congruence.groundCongruenceClosure (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) S s₁ s₂ ↔
      Congruence.groundCongruenceClosure
        (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs (flattenEquationsConstEqs S) (flattenEquationsFlatEqs (S ∪ D)))
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).onTerm s₁)
        ((extendConstFlatLHom F ar C (FlattenAux F ar C)).onTerm s₂) := by
  let φ := extendConstFlatLHom F ar C (FlattenAux F ar C)
  let Fset := flatConstPairs (flattenEquationsConstEqs S) (flattenEquationsFlatEqs (S ∪ D))
  let Tset := φ.mapPair '' S ∪
    flatConstDefPairs (FlattenAux.term :
      FlattenAux F ar C → GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure] at h
    have hmap := Congruence.semanticCongruenceClosure_map φ ∅ S ∅ h
    rw [Set.image_empty, Set.union_empty,
      Congruence.semanticCongruenceClosure_empty_eq_groundCongruenceClosure] at hmap
    have hle :
        Congruence.groundCongruenceClosure
            (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0)))
            (φ.mapPair '' S) ≤
          Congruence.groundCongruenceClosure
            (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0))) Fset := by
      rw [Congruence.groundCongruenceClosure_le_iff]
      rintro _ ⟨p, hp, rfl⟩
      rw [LHom.mapPair_fst, LHom.mapPair_snd]
      have hsub₁ : FlatEq.toPair '' flattenTermFlatEqs p.1 ⊆ Fset := by
        intro q hq; rcases hq with ⟨e, he, rfl⟩
        exact (mem_flatConstPairs_iff).mpr
          (Or.inr ⟨e, Set.mem_biUnion (Or.inl hp) (Or.inl he), rfl⟩)
      have hsub₂ : FlatEq.toPair '' flattenTermFlatEqs p.2 ⊆ Fset := by
        intro q hq; rcases hq with ⟨e, he, rfl⟩
        exact (mem_flatConstPairs_iff).mpr
          (Or.inr ⟨e, Set.mem_biUnion (Or.inl hp) (Or.inr he), rfl⟩)
      have hc : (constTerm (flattenHead p.1), constTerm (flattenHead p.2)) ∈ Fset :=
        (mem_flatConstPairs_iff).mpr
          (Or.inl ⟨(flattenHead p.1, flattenHead p.2), ⟨p, hp, rfl⟩, rfl⟩)
      exact Congruence.groundCongruenceClosure_trans
        (Congruence.groundCongruenceClosure_mono hsub₁ (flattenTerm_sound har p.1))
        (Congruence.groundCongruenceClosure_trans
          (Congruence.groundCongruenceClosure_of_mem hc)
          (Congruence.groundCongruenceClosure_symm
            (Congruence.groundCongruenceClosure_mono hsub₂ (flattenTerm_sound har p.2))))
    exact hle hmap
  · have hle :
        Congruence.groundCongruenceClosure
            (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0))) Fset ≤
          Congruence.groundCongruenceClosure
            (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0))) Tset := by
      rw [Congruence.groundCongruenceClosure_le_iff]
      intro q hq
      rcases (mem_flatConstPairs_iff).mp hq with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨e, he, rfl⟩
      · exact Congruence.groundCongruenceClosure_trans (flattenHead_closure S p.1)
          (Congruence.groundCongruenceClosure_trans
            (Congruence.groundCongruenceClosure_of_mem
              (Or.inl ⟨p, hp, by rw [LHom.mapPair_def]⟩))
            (Congruence.groundCongruenceClosure_symm (flattenHead_closure S p.2)))
      · rcases Set.mem_iUnion₂.mp he with ⟨p, _, hp1 | hp2⟩
        · exact flattenTermFlatEqs_le_closure S p.1
            (Congruence.groundCongruenceClosure_of_mem ⟨e, hp1, rfl⟩)
        · exact flattenTermFlatEqs_le_closure S p.2
            (Congruence.groundCongruenceClosure_of_mem ⟨e, hp2, rfl⟩)
    exact (groundCongruenceClosure_extendConst_conservative_extension S FlattenAux.term s₁ s₂).mp
      (hle h)

/-- **Disequation Flattening Theorem**: converting a set `D` of ground disequations to constant
disequations preserves satisfiability `GroundSat` over the flattened system. -/
theorem groundSat_flattenEquations_conservative_extension (har : ∀ h : F, 0 < ar h)
    (S D : Set (GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)) ×
      GroundTerm (F ⊕ C) (Sum.elim ar (fun _ ↦ 0)))) :
    GroundSat (ofArity (F ⊕ C) (Sum.elim ar (fun _ ↦ 0))) ∅ S D ↔
      GroundSat (ofArity (F ⊕ (C ⊕ FlattenAux F ar C)) (Sum.elim ar (fun _ ↦ 0))) ∅
        (flatConstPairs (flattenEquationsConstEqs S) (flattenEquationsFlatEqs (S ∪ D)))
        ((fun q ↦ (constTerm (flattenHead q.1), constTerm (flattenHead q.2))) '' D) := by
  let Fset := flatConstPairs (flattenEquationsConstEqs S) (flattenEquationsFlatEqs (S ∪ D))
  rw [groundSat_empty_iff_not_mem_groundCongruenceClosure,
    groundSat_empty_iff_not_mem_groundCongruenceClosure]
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨q, hq, rfl⟩ hcc
    refine h q hq ((flattenEquations_conservative_extension har S D q.1 q.2).mpr ?_)
    have hsub₁ : FlatEq.toPair '' flattenTermFlatEqs q.1 ⊆ Fset := by
      intro p hp; rcases hp with ⟨e, he, rfl⟩
      exact (mem_flatConstPairs_iff).mpr
        (Or.inr ⟨e, Set.mem_biUnion (Or.inr hq) (Or.inl he), rfl⟩)
    have hsub₂ : FlatEq.toPair '' flattenTermFlatEqs q.2 ⊆ Fset := by
      intro p hp; rcases hp with ⟨e, he, rfl⟩
      exact (mem_flatConstPairs_iff).mpr
        (Or.inr ⟨e, Set.mem_biUnion (Or.inr hq) (Or.inr he), rfl⟩)
    exact Congruence.groundCongruenceClosure_trans
      (Congruence.groundCongruenceClosure_mono hsub₁ (flattenTerm_sound har q.1))
      (Congruence.groundCongruenceClosure_trans hcc
        (Congruence.groundCongruenceClosure_symm
          (Congruence.groundCongruenceClosure_mono hsub₂ (flattenTerm_sound har q.2))))
  · intro h q hq hcc
    refine h (constTerm (flattenHead q.1), constTerm (flattenHead q.2)) ⟨q, hq, rfl⟩ ?_
    have hsub₁ : FlatEq.toPair '' flattenTermFlatEqs q.1 ⊆ Fset := by
      intro p hp; rcases hp with ⟨e, he, rfl⟩
      exact (mem_flatConstPairs_iff).mpr
        (Or.inr ⟨e, Set.mem_biUnion (Or.inr hq) (Or.inl he), rfl⟩)
    have hsub₂ : FlatEq.toPair '' flattenTermFlatEqs q.2 ⊆ Fset := by
      intro p hp; rcases hp with ⟨e, he, rfl⟩
      exact (mem_flatConstPairs_iff).mpr
        (Or.inr ⟨e, Set.mem_biUnion (Or.inr hq) (Or.inr he), rfl⟩)
    exact Congruence.groundCongruenceClosure_trans
      (Congruence.groundCongruenceClosure_symm
        (Congruence.groundCongruenceClosure_mono hsub₁ (flattenTerm_sound har q.1)))
      (Congruence.groundCongruenceClosure_trans
        ((flattenEquations_conservative_extension har S D q.1 q.2).mp hcc)
        (Congruence.groundCongruenceClosure_mono hsub₂ (flattenTerm_sound har q.2)))

end RecursiveFlattening

section Witness

/-- Non-vacuity witness for recursive flattening over a unary operator `Unit` and constants
`Fin 3`: flattening `{(g(g(0)), 1)}` yields finite constant and flat equations preserving
congruence of nested terms. -/
theorem exists_flattenEquations_witness :
    let ar : Unit → ℕ := fun _ ↦ 1
    let g0 : GroundTerm (Unit ⊕ Fin 3) (Sum.elim ar (fun _ ↦ 0)) :=
      GroundTerm.func (Sum.inl ()) ![constTerm 0]
    let gg0 : GroundTerm (Unit ⊕ Fin 3) (Sum.elim ar (fun _ ↦ 0)) :=
      GroundTerm.func (Sum.inl ()) ![g0]
    let S : Set (GroundTerm (Unit ⊕ Fin 3) (Sum.elim ar (fun _ ↦ 0)) ×
        GroundTerm (Unit ⊕ Fin 3) (Sum.elim ar (fun _ ↦ 0))) :=
      {(gg0, constTerm 1)}
    (flattenEquationsConstEqs S).Finite ∧ (flattenEquationsFlatEqs S).Finite ∧
      Congruence.groundCongruenceClosure
        (ofArity (Unit ⊕ (Fin 3 ⊕ FlattenAux Unit ar (Fin 3))) (Sum.elim ar (fun _ ↦ 0)))
        (flatConstPairs (flattenEquationsConstEqs S) (flattenEquationsFlatEqs S))
        ((extendConstFlatLHom Unit ar (Fin 3) (FlattenAux Unit ar (Fin 3))).onTerm gg0)
        ((extendConstFlatLHom Unit ar (Fin 3) (FlattenAux Unit ar (Fin 3))).onTerm
          (constTerm 1)) := by
  intro ar g0 gg0 S
  have hS : S.Finite := Set.finite_singleton _
  refine ⟨(flattenEquations_finite hS).1, (flattenEquations_finite hS).2, ?_⟩
  have h := (flattenEquations_conservative_extension (fun _ ↦ Nat.zero_lt_one) S ∅ gg0
    (constTerm 1)).mp (Congruence.groundCongruenceClosure_of_mem rfl)
  rw [Set.union_empty] at h
  exact h

end Witness

end FirstOrder.Language

end
