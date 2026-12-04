/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.DefinableFactor.Compact
public import PaperLib.ModelTheory.Saturation.SpecialMorphism

import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import TauCeti.ModelTheory.Complexity

/-!
# Primitive Positive Normal Form and Preservation-Definability in First-Order Reducts

This module establishes the primitive positive disjunctive normal form for positive existential
formulas and the preservation-definability theorem in first-order reducts via equinumerous
special back-and-forth morphisms (`PaperLib.ModelTheory.Saturation.SpecialMorphism`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Tuple-set preservation (`Set.PreservedBy`)**: predicate and basic closure API
   (`Set.preservedBy_def`, `Set.preservedBy_iff`, `Set.preservedBy_id`, `Set.PreservedBy.comp`).
2. **Primitive positive disjunctive normal form**: closure of `BoundedFormula.IsPrimitivePositive`
   under language homomorphisms, iterated existential closure, and finite/list conjunctions,
   together with semantic equivalence of every positive existential formula to a finite disjunction
   of primitive positive formulas (`IsPositiveExistential.exists_list_isPrimitivePositive`,
   `IsPositiveExistential.exists_finset_isPrimitivePositive`,
   `IsPositiveExistential.exists_finset_isPrimitivePositive_iff`).
3. **Parameterless finite-type realization and preservation-definability in first-order reducts**:
   realization of finitely satisfiable parameterless $k$-types in special structures
   (`IsSpecial.realize_fin_type`), direct preservation-definability on special structures
   (`IsSpecial.preservation_definability_reduct`), and the full preservation-definability theorem
   for arbitrary nonempty structures
   (`exists_elementaryEmbedding_isSpecial_preservation_definability`) covering positive
   existential / endomorphism, positive / surjective endomorphism, and first-order / automorphism
   definability across both finite and infinite carriers.

## Main definitions

* `Set.PreservedBy`: predicate asserting that a `k`-ary relation `K : Set (Fin k → M)` is
  closed under post-composition with `h : M → M`.

## Main results

* `Set.preservedBy_def`, `Set.preservedBy_iff`, `Set.preservedBy_id`, `Set.PreservedBy.comp`:
  basic characterization and composition closure of tuple-set preservation.
* `FirstOrder.Language.BoundedFormula.IsPrimitivePositive.onBoundedFormula`,
  `FirstOrder.Language.BoundedFormula.IsPrimitivePositive.exs`,
  `FirstOrder.Language.BoundedFormula.IsPrimitivePositive.iInf`,
  `FirstOrder.Language.BoundedFormula.IsPrimitivePositive.listInf`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.listSup`: syntactic closure
  properties of primitive positive and positive existential bounded formulas.
* `FirstOrder.Language.BoundedFormula.IsPositiveExistential.exists_list_isPrimitivePositive`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.exists_finset_isPrimitivePositive`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.exists_finset_isPrimitivePositive_iff`:
  primitive positive disjunctive normal form across all (possibly empty) `L`-structures.
* `FirstOrder.Language.IsSpecial.realize_fin_type`: realization of finitely satisfiable
  parameterless `k`-types in special structures.
* `FirstOrder.Language.IsSpecial.preservation_definability_reduct`,
  `FirstOrder.Language.exists_elementaryEmbedding_isSpecial_preservation_definability`:
  preservation-definability in functional first-order reducts for endomorphisms, surjective
  endomorphisms, and automorphisms.
* `FirstOrder.Language.preservedBy_not_diag_bool`,
  `FirstOrder.Language.not_preservedBy_not_singleton_true_bool`: positive and negative
  non-degeneracy witnesses on `Bool`.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations
  of Mathematics **73**, North-Holland, Amsterdam, 1990 (1st ed. 1966), Ch. 5.
* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and Its Applications **42**, Cambridge
  University Press, 1993, Ch. 10, doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* R. C. Lyndon, *Properties preserved under homomorphism*, Pacific J. Math. **9** (1959),
  143–154, doi:10.2140/pjm.1959.9.143.
* H. J. Keisler, *Theory of models with generalized atomic formulas*, J. Symbolic Logic **25**
  (1960), 1–26, doi:10.2307/2964333.

## Tags

model theory, special model, primitive positive formula, positive existential formula,
preservation theorem, first-order reduct
-/

public section

open Cardinal FirstOrder Order Set

/-- A `k`-ary relation `K : Set (Fin k → M)` on `M` is *preserved by* a map `h : M → M` if
`h ∘ a ∈ K` for every tuple `a ∈ K`. -/
@[expose] def Set.PreservedBy {M : Type*} {k : ℕ} (h : M → M) (K : Set (Fin k → M)) : Prop :=
  ∀ a ∈ K, (h ∘ a) ∈ K

/-- Definitional unfolding of `Set.PreservedBy`. -/
lemma Set.preservedBy_def {M : Type*} {k : ℕ} (h : M → M) (K : Set (Fin k → M)) :
    Set.PreservedBy h K = (∀ a ∈ K, (h ∘ a) ∈ K) := rfl

/-- Unfolding characterization of `Set.PreservedBy`. -/
@[simp, grind =]
theorem Set.preservedBy_iff {M : Type*} {k : ℕ} {h : M → M} {K : Set (Fin k → M)} :
    Set.PreservedBy h K ↔ ∀ a ∈ K, (h ∘ a) ∈ K := Iff.rfl

/-- Every set of tuples is preserved by `id`. -/
theorem Set.preservedBy_id {M : Type*} {k : ℕ} (K : Set (Fin k → M)) :
    Set.PreservedBy (id : M → M) K := fun _ ha ↦ ha

/-- Composition of maps preserving `K` preserves `K`. -/
theorem Set.PreservedBy.comp {M : Type*} {k : ℕ} {g h : M → M} {K : Set (Fin k → M)}
    (hg : Set.PreservedBy g K) (hh : Set.PreservedBy h K) :
    Set.PreservedBy (g ∘ h) K :=
  fun a ha ↦ hg (h ∘ a) (hh a ha)

namespace FirstOrder.Language

/-! ### 1. Primitive Positive Disjunctive Normal Form and Syntactic Transfers -/

namespace BoundedFormula

section PrimitivePositiveNormalForm

universe u v u' w
variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

/-- Primitive positive formulas are closed under translation along a language homomorphism. -/
theorem IsPrimitivePositive.onBoundedFormula {L' : Language} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPrimitivePositive) (ϕ : L →ᴸ L') :
    (ϕ.onBoundedFormula φ).IsPrimitivePositive :=
  IsPrimitivePositive.recOn hφ .top (fun ha ↦ .of_isAtomic (ha.onBoundedFormula ϕ))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) fun _ ih ↦ ih.ex

/-- Iterated existential closure of a primitive positive bounded formula is primitive positive. -/
theorem IsPrimitivePositive.exs {φ : L.BoundedFormula α n} (hφ : φ.IsPrimitivePositive) :
    φ.exs.IsPrimitivePositive := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- A finite indexed conjunction of primitive positive bounded formulas is primitive positive. -/
theorem IsPrimitivePositive.iInf {β : Type*} [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsPrimitivePositive) : (BoundedFormula.iInf f).IsPrimitivePositive := by
  let _ := Fintype.ofFinite β
  have hfold : ∀ as : List β, ((as.map f).foldr (· ⊓ ·) ⊤).IsPrimitivePositive := fun as ↦ by
    induction as with
    | nil => exact .top
    | cons b as ih => exact (hf b).inf ih
  exact hfold _

/-- A list conjunction of primitive positive bounded formulas is primitive positive. -/
theorem IsPrimitivePositive.listInf {fs : List (L.BoundedFormula α n)}
    (hfs : ∀ φ ∈ fs, φ.IsPrimitivePositive) : (BoundedFormula.listInf fs).IsPrimitivePositive := by
  induction fs with
  | nil => exact .top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ))

/-- A list disjunction of positive existential bounded formulas is positive existential. -/
theorem IsPositiveExistential.listSup {fs : List (L.BoundedFormula α n)}
    (hfs : ∀ φ ∈ fs, φ.IsPositiveExistential) :
    (BoundedFormula.listSup fs).IsPositiveExistential := by
  induction fs with
  | nil => exact .bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ))

private structure PPClause (L : Language.{u, v}) (α : Type u') (k : ℕ) where
  arity : ℕ
  matrix : L.BoundedFormula α (k + arity)

private def ppClauseToFormula {k : ℕ} (c : PPClause L α k) : L.BoundedFormula α k :=
  exsK c.arity c.matrix

private def ppClauseEx {k : ℕ} (c : PPClause L α (k + 1)) : PPClause L α k :=
  ⟨c.arity + 1, c.matrix.castLE (by omega : (k + 1) + c.arity ≤ k + (c.arity + 1))⟩

private def ppClauseConj {k : ℕ} (c₁ c₂ : PPClause L α k) : PPClause L α k :=
  ⟨c₁.arity + c₂.arity,
    (c₁.matrix.castLE (by omega : k + c₁.arity ≤ k + (c₁.arity + c₂.arity))) ⊓
      ((c₂.matrix.liftAt c₁.arity k).castLE
        (by omega : (k + c₂.arity) + c₁.arity ≤ k + (c₁.arity + c₂.arity)))⟩

private lemma isConjAtoms_castLE {l : ℕ} {φ : L.BoundedFormula α l} (hφ : φ.IsConjAtoms) :
    ∀ {m : ℕ} {h : l ≤ m}, (φ.castLE h).IsConjAtoms := by
  induction hφ with
  | top => exact .top
  | of_isAtomic ha => exact ha.castLE.isConjAtoms
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂

private lemma realize_castLE_of_isQF {M : Type w} [L.Structure M] :
    ∀ {l m : ℕ} (h : l ≤ m) {φ : L.BoundedFormula α l}, φ.IsQF →
      ∀ (v : α → M) (xs : Fin m → M),
        (φ.castLE h).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castLE h)
  | _, _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, h, .equal t₁ t₂, _, v, xs => by
    have hs : Sum.elim v xs ∘ Sum.map _root_.id (Fin.castLE h) =
        Sum.elim v (xs ∘ Fin.castLE h) := by ext (a | i) <;> rfl
    simp only [BoundedFormula.castLE, BoundedFormula.Realize, Term.realize_relabel, hs]
  | _, _, h, .rel R ts, _, v, xs => by
    have hs : Sum.elim v xs ∘ Sum.map _root_.id (Fin.castLE h) =
        Sum.elim v (xs ∘ Fin.castLE h) := by ext (a | i) <;> rfl
    simp only [BoundedFormula.castLE, BoundedFormula.Realize, Term.realize_relabel,
      Function.comp_apply, hs]
  | _, _, h, .imp φ ψ, hqf, v, xs => by
    cases hqf with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      simp only [BoundedFormula.castLE, BoundedFormula.Realize,
        realize_castLE_of_isQF h h₁ v xs, realize_castLE_of_isQF h h₂ v xs]

private lemma isQF_of_isConjAtoms {l : ℕ} {φ : L.BoundedFormula α l} (hφ : φ.IsConjAtoms) :
    φ.IsQF :=
  IsConjAtoms.recOn hφ isQF_bot.not (fun ha ↦ ha.isQF) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

private lemma isConjAtoms_liftAt {l m r : ℕ} {φ : L.BoundedFormula α l} (hφ : φ.IsConjAtoms) :
    (φ.liftAt m r).IsConjAtoms :=
  IsConjAtoms.recOn hφ .top (fun ha ↦ ha.liftAt.isConjAtoms) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

private lemma isPrimitivePositive_ppClauseToFormula {k : ℕ} {c : PPClause L α k}
    (hc : c.matrix.IsConjAtoms) : (ppClauseToFormula c).IsPrimitivePositive :=
  hc.isPrimitivePositive.exsK

private lemma isConjAtoms_ppClauseEx {k : ℕ} {c : PPClause L α (k + 1)}
    (hc : c.matrix.IsConjAtoms) : (ppClauseEx c).matrix.IsConjAtoms :=
  isConjAtoms_castLE hc

private lemma isConjAtoms_ppClauseConj {k : ℕ} {c₁ c₂ : PPClause L α k}
    (hc₁ : c₁.matrix.IsConjAtoms) (hc₂ : c₂.matrix.IsConjAtoms) :
    (ppClauseConj c₁ c₂).matrix.IsConjAtoms :=
  (isConjAtoms_castLE hc₁).inf (isConjAtoms_castLE (isConjAtoms_liftAt hc₂))

private lemma realize_ppClauseEx {M : Type w} [L.Structure M] {k : ℕ} (c : PPClause L α (k + 1))
    (v : α → M) (xs : Fin k → M) :
    (ppClauseToFormula (ppClauseEx c)).Realize v xs ↔
      (ppClauseToFormula c).ex.Realize v xs := by
  have har : (k + 1) + c.arity = k + (c.arity + 1) := by omega
  simp only [ppClauseToFormula, ppClauseEx, realize_exsK, realize_ex, realize_castLE_of_eq har]
  have hfn : ∀ (x : M) (zs : Fin c.arity → M) (ys : Fin (c.arity + 1) → M),
      ys ⟨0, Nat.succ_pos _⟩ = x → (∀ j : Fin c.arity, ys j.succ = zs j) →
      (Fin.append xs ys ∘ Fin.cast har) = Fin.append (Fin.snoc xs x) zs :=
    fun x zs ys hx hzs ↦ by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
        · have heq : Fin.cast har (Fin.castAdd c.arity (Fin.last k)) =
              Fin.natAdd k ⟨0, Nat.succ_pos _⟩ := by ext; simp
          simp only [Function.comp_apply, heq, Fin.append_right, hx, Fin.append_left, Fin.snoc_last]
        · have heq : Fin.cast har (Fin.castAdd c.arity a₀.castSucc) =
              Fin.castAdd (c.arity + 1) a₀ := by ext; simp
          simp only [Function.comp_apply, heq, Fin.append_left, Fin.snoc_castSucc]
      · have heq : Fin.cast har (Fin.natAdd (k + 1) b) = Fin.natAdd k b.succ := by
          ext; simp [Nat.add_assoc, Nat.add_comm 1]
        simp only [Function.comp_apply, heq, Fin.append_right, hzs b]
  refine ⟨fun ⟨ys, h⟩ ↦ ⟨ys ⟨0, Nat.succ_pos _⟩, fun j ↦ ys j.succ, ?_⟩,
    fun ⟨x, zs, h⟩ ↦ ⟨Fin.cons x zs, ?_⟩⟩
  · rwa [← hfn _ _ ys rfl (fun _ ↦ rfl)]
  · rwa [hfn x zs (Fin.cons x zs) rfl (fun _ ↦ rfl)]

private lemma realize_ppClauseConj {M : Type w} [L.Structure M] {k : ℕ}
    {c₁ c₂ : PPClause L α k} (hc₁ : c₁.matrix.IsConjAtoms)
    (v : α → M) (xs : Fin k → M) :
    (ppClauseToFormula (ppClauseConj c₁ c₂)).Realize v xs ↔
      (ppClauseToFormula c₁).Realize v xs ∧ (ppClauseToFormula c₂).Realize v xs := by
  have har₁ : k + c₁.arity ≤ k + (c₁.arity + c₂.arity) := by omega
  have har₂ : (k + c₂.arity) + c₁.arity = k + (c₁.arity + c₂.arity) := by omega
  simp only [ppClauseToFormula, ppClauseConj, realize_exsK, realize_inf,
    realize_castLE_of_isQF har₁ (isQF_of_isConjAtoms hc₁), realize_castLE_of_eq har₂,
    realize_liftAt (n := k + c₂.arity) (n' := c₁.arity) (m := k) (by omega : k ≤ k + c₂.arity)]
  have hfn₁ : ∀ ys : Fin (c₁.arity + c₂.arity) → M,
      (Fin.append xs ys ∘ Fin.castLE har₁) =
        Fin.append xs (fun j ↦ ys (Fin.castAdd c₂.arity j)) := fun ys ↦ by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · have heq : Fin.castLE har₁ (Fin.castAdd c₁.arity a) =
          Fin.castAdd (c₁.arity + c₂.arity) a := by ext; simp
      simp only [Function.comp_apply, heq, Fin.append_left]
    · have heq : Fin.castLE har₁ (Fin.natAdd k b) =
          Fin.natAdd k (Fin.castAdd c₂.arity b) := by ext; simp
      simp only [Function.comp_apply, heq, Fin.append_right]
  have hfn₂ : ∀ ys : Fin (c₁.arity + c₂.arity) → M,
      ((Fin.append xs ys ∘ Fin.cast har₂) ∘
        fun i : Fin (k + c₂.arity) ↦ if (i : ℕ) < k then Fin.castAdd c₁.arity i
          else Fin.addNat i c₁.arity) =
        Fin.append xs (fun j ↦ ys (Fin.natAdd c₁.arity j)) := fun ys ↦ by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · have ha : (Fin.castAdd c₂.arity a : ℕ) < k := a.2
      simp only [Function.comp_apply, ha, ↓reduceIte]
      have heq : Fin.cast har₂ (Fin.castAdd c₁.arity (Fin.castAdd c₂.arity a)) =
          Fin.castAdd (c₁.arity + c₂.arity) a := by ext; simp
      simp only [heq, Fin.append_left]
    · have hb : ¬ (Fin.natAdd k b : ℕ) < k := not_lt.mpr (Nat.le_add_right k b.1)
      simp only [Function.comp_apply, hb, ↓reduceIte]
      have heq : Fin.cast har₂ (Fin.addNat (Fin.natAdd k b) c₁.arity) =
          Fin.natAdd k (Fin.natAdd c₁.arity b) := by
        ext; simp only [Fin.val_cast, Fin.val_addNat, Fin.val_natAdd]; omega
      simp only [heq, Fin.append_right]
  refine ⟨fun ⟨ys, h₁, h₂⟩ ↦ ⟨⟨_, hfn₁ ys ▸ h₁⟩, ⟨_, hfn₂ ys ▸ h₂⟩⟩,
    fun ⟨⟨ys₁, h₁⟩, ⟨ys₂, h₂⟩⟩ ↦ ⟨Fin.append ys₁ ys₂, ?_, ?_⟩⟩
  · rw [hfn₁]; simpa [Fin.append_left] using h₁
  · rw [hfn₂]; simpa [Fin.append_right] using h₂

private lemma exists_ppClauses_of_isPositiveExistential {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) :
    ∃ cs : List (PPClause L α n), (∀ c ∈ cs, c.matrix.IsConjAtoms) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ∃ c ∈ cs, (ppClauseToFormula c).Realize v xs := by
  induction hφ with
  | bot => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
  | top => exact ⟨[⟨0, ⊤⟩], by simp, by simp [ppClauseToFormula]⟩
  | @of_isAtomic k ψ ha =>
    refine ⟨[⟨0, ψ⟩], fun c hc ↦ (List.mem_singleton.mp hc) ▸ ha.isConjAtoms, fun v xs ↦ ?_⟩
    simp only [List.mem_singleton, exists_eq_left, ppClauseToFormula, exsK_zero]
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨cs₁, h₁, hr₁⟩ := ih₁
    obtain ⟨cs₂, h₂, hr₂⟩ := ih₂
    refine ⟨cs₁ ++ cs₂, fun c hc ↦ (List.mem_append.mp hc).elim (h₁ c) (h₂ c), fun v xs ↦ ?_⟩
    simp only [realize_sup, hr₁ v xs, hr₂ v xs, List.mem_append]
    exact ⟨fun h ↦ h.elim (fun ⟨c, hm, hr⟩ ↦ ⟨c, Or.inl hm, hr⟩)
      (fun ⟨c, hm, hr⟩ ↦ ⟨c, Or.inr hm, hr⟩),
      fun ⟨c, hm, hr⟩ ↦ hm.elim (fun hm₁ ↦ Or.inl ⟨c, hm₁, hr⟩) (fun hm₂ ↦ Or.inr ⟨c, hm₂, hr⟩)⟩
  | ex _ ih =>
    obtain ⟨cs, hcs, hr⟩ := ih
    refine ⟨cs.map ppClauseEx, ?_, fun v xs ↦ ?_⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
      exact isConjAtoms_ppClauseEx (hcs d hd)
    · simp only [realize_ex, List.mem_map]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, ⟨d, hd, rfl⟩, hx⟩ ↦ ?_⟩
      · obtain ⟨d, hd, hdx⟩ := (hr v (Fin.snoc xs x)).mp hx
        exact ⟨ppClauseEx d, ⟨d, hd, rfl⟩,
          (realize_ppClauseEx d v xs).mpr (realize_ex.mpr ⟨x, hdx⟩)⟩
      · obtain ⟨x, hdx⟩ := realize_ex.mp ((realize_ppClauseEx d v xs).mp hx)
        exact ⟨x, (hr v (Fin.snoc xs x)).mpr ⟨d, hd, hdx⟩⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨cs₁, h₁, hr₁⟩ := ih₁
    obtain ⟨cs₂, h₂, hr₂⟩ := ih₂
    refine ⟨cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ ppClauseConj c₁ c₂, ?_, fun v xs ↦ ?_⟩
    · intro c hc
      rcases List.mem_flatMap.mp hc with ⟨c₁, hm₁, hc'⟩
      rcases List.mem_map.mp hc' with ⟨c₂, hm₂, rfl⟩
      exact isConjAtoms_ppClauseConj (h₁ c₁ hm₁) (h₂ c₂ hm₂)
    · simp only [realize_inf, hr₁ v xs, hr₂ v xs, List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨⟨c₁, hm₁, hc₁⟩, ⟨c₂, hm₂, hc₂⟩⟩ ↦
        ⟨ppClauseConj c₁ c₂, ⟨c₁, hm₁, c₂, hm₂, rfl⟩,
          (realize_ppClauseConj (h₁ c₁ hm₁) v xs).mpr ⟨hc₁, hc₂⟩⟩,
        fun ⟨_, ⟨c₁, hm₁, c₂, hm₂, rfl⟩, hc⟩ ↦ ?_⟩
      obtain ⟨hc₁, hc₂⟩ := (realize_ppClauseConj (h₁ c₁ hm₁) v xs).mp hc
      exact ⟨⟨c₁, hm₁, hc₁⟩, ⟨c₂, hm₂, hc₂⟩⟩

/-- **Primitive Positive Disjunctive Normal Form (Bounded Formulas)**: Every positive existential
bounded `L`-formula `φ` is logically equivalent across all (possibly empty) `L`-structures to a
finite list disjunction of primitive positive bounded `L`-formulas. -/
theorem IsPositiveExistential.exists_list_isPrimitivePositive {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) :
    ∃ fs : List (L.BoundedFormula α n), (∀ θ ∈ fs, θ.IsPrimitivePositive) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        φ.Realize v xs ↔ ∃ θ ∈ fs, θ.Realize v xs := by
  obtain ⟨cs, hcs, hr⟩ := exists_ppClauses_of_isPositiveExistential.{u, v, u', w} hφ
  refine ⟨cs.map ppClauseToFormula, ?_, fun v xs ↦ ?_⟩
  · intro θ hθ
    rcases List.mem_map.mp hθ with ⟨c, hc, rfl⟩
    exact isPrimitivePositive_ppClauseToFormula (hcs c hc)
  · simp only [hr v xs, List.mem_map]
    exact ⟨fun ⟨c, hc, hcr⟩ ↦ ⟨ppClauseToFormula c, ⟨c, hc, rfl⟩, hcr⟩,
      fun ⟨_, ⟨c, hc, rfl⟩, hcr⟩ ↦ ⟨c, hc, hcr⟩⟩

/-- **Primitive Positive Disjunctive Normal Form (`Formula` Finset Form)**: Every positive
existential `φ : L.Formula α` admits a `Finset` of primitive positive `L.Formula α`s whose
disjunction `Formula.iSup` is logically equivalent to `φ` across all `L`-structures. -/
theorem IsPositiveExistential.exists_finset_isPrimitivePositive {φ : L.Formula α}
    (hφ : φ.IsPositiveExistential) :
    ∃ s : Finset (L.Formula α), (∀ θ ∈ s, θ.IsPrimitivePositive) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M),
        φ.Realize v ↔ (Formula.iSup fun θ : s ↦ θ.1).Realize v := by
  classical
  obtain ⟨fs, hfs, hr⟩ := hφ.exists_list_isPrimitivePositive.{u, v, u', w}
  refine ⟨fs.toFinset, fun θ hθ ↦ hfs θ (List.mem_toFinset.mp hθ), fun v ↦ ?_⟩
  rw [Formula.Realize, hr v default, Formula.realize_iSup]
  refine ⟨fun ⟨θ, hm, hθ⟩ ↦ ⟨⟨θ, List.mem_toFinset.mpr hm⟩, hθ⟩,
    fun ⟨⟨θ, hm⟩, hθ⟩ ↦ ⟨θ, List.mem_toFinset.mp hm, hθ⟩⟩

/-- An `L`-formula `φ : L.Formula α` is logically equivalent across all `L`-structures in universe
`w` to a positive existential `L`-formula if and only if it is logically equivalent across all
`L`-structures in universe `w` to the disjunction `Formula.iSup` of a `Finset` of primitive
positive `L`-formulas. -/
theorem IsPositiveExistential.exists_finset_isPrimitivePositive_iff (φ : L.Formula α) :
    (∃ ψ : L.Formula α, ψ.IsPositiveExistential ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M), φ.Realize v ↔ ψ.Realize v) ↔
    (∃ s : Finset (L.Formula α), (∀ θ ∈ s, θ.IsPrimitivePositive) ∧
      ∀ {M : Type w} [L.Structure M] (v : α → M),
        φ.Realize v ↔ (Formula.iSup fun θ : s ↦ θ.1).Realize v) := by
  refine ⟨fun ⟨ψ, hψ, hr⟩ ↦ ?_, fun ⟨s, hs, hr⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hrs⟩ := hψ.exists_finset_isPrimitivePositive.{u, v, u', w}
    exact ⟨s, hs, fun v ↦ (hr v).trans (hrs v)⟩
  · exact ⟨Formula.iSup fun θ : s ↦ θ.1,
      IsPositiveExistential.iSup fun θ ↦ (hs θ.1 θ.2).isPositiveExistential, hr⟩

end PrimitivePositiveNormalForm

end BoundedFormula

/-! ### 2. Parameterless Finite-Type Realization and Preservation-Definability -/

section MorphModeAux

universe u v
variable {L : Language.{u, v}}

private inductive MorphMode : Type
  | equiv
  | surjHom
  | hom

private def MorphMode.allowsFormula : MorphMode → ∀ {I : Type*}, L.Formula I → Prop
  | .equiv, _, _ => True
  | .surjHom, _, φ => φ.IsPositive
  | .hom, _, φ => φ.IsPositiveExistential

private def MorphMode.needsBack : MorphMode → Bool
  | .equiv => true
  | .surjHom => true
  | .hom => false

private lemma allowsFormula_top (m : MorphMode) {I : Type*} :
    m.allowsFormula (⊤ : L.Formula I) := by
  cases m <;> simp [MorphMode.allowsFormula]

private lemma allowsFormula_bot (m : MorphMode) {I : Type*} :
    m.allowsFormula (⊥ : L.Formula I) := by
  cases m <;> simp [MorphMode.allowsFormula]

private lemma allowsFormula_of_isAtomic (m : MorphMode) {I : Type*} {φ : L.Formula I}
    (h : φ.IsAtomic) : m.allowsFormula φ := by
  cases m with
  | equiv => trivial
  | surjHom => exact h.isPositive
  | hom => exact h.isPositiveExistential

private lemma allowsFormula_inf (m : MorphMode) {I : Type*} {φ ψ : L.Formula I}
    (hφ : m.allowsFormula φ) (hψ : m.allowsFormula ψ) : m.allowsFormula (φ ⊓ ψ) := by
  cases m with
  | equiv => trivial
  | surjHom => exact hφ.inf hψ
  | hom => exact hφ.inf hψ

private lemma allowsFormula_sup (m : MorphMode) {I : Type*} {φ ψ : L.Formula I}
    (hφ : m.allowsFormula φ) (hψ : m.allowsFormula ψ) : m.allowsFormula (φ ⊔ ψ) := by
  cases m with
  | equiv => trivial
  | surjHom => exact hφ.sup hψ
  | hom => exact hφ.sup hψ

private lemma allowsFormula_relabel (m : MorphMode) {I J : Type*} {φ : L.Formula I}
    (hφ : m.allowsFormula φ) (g : I → J) : m.allowsFormula (Formula.relabel g φ) := by
  cases m with
  | equiv => trivial
  | surjHom => exact hφ.relabel (Sum.inl ∘ g)
  | hom => exact hφ.relabel (Sum.inl ∘ g)

private lemma allowsFormula_formulaListInf (m : MorphMode) {I : Type*} {l : List (L.Formula I)}
    (hl : ∀ χ ∈ l, m.allowsFormula χ) : m.allowsFormula (formulaListInf l) := by
  induction l with
  | nil => exact allowsFormula_top m
  | cons χ tl ih =>
    exact allowsFormula_inf m (hl χ List.mem_cons_self)
      (ih fun η hη ↦ hl η (List.mem_cons_of_mem _ hη))

private lemma allowsFormula_listSup (m : MorphMode) {I : Type*} {l : List (L.Formula I)}
    (hl : ∀ χ ∈ l, m.allowsFormula χ) : m.allowsFormula (BoundedFormula.listSup l) := by
  induction l with
  | nil => exact allowsFormula_bot m
  | cons χ tl ih =>
    exact allowsFormula_sup m (hl χ List.mem_cons_self)
      (ih fun η hη ↦ hl η (List.mem_cons_of_mem _ hη))

private lemma isPositive_constantsVarsEquiv {α β : Type*} {n : ℕ}
    {η : L[[α]].BoundedFormula β n} (hη : η.IsPositive) :
    (BoundedFormula.constantsVarsEquiv η).IsPositive := by
  induction hη with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact .of_isAtomic (.equal _ _)
    | rel _ _ => exact .of_isAtomic (.rel _ _)
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | ex _ ih => exact ih.ex
  | all _ ih => exact ih.all

private lemma isPositiveExistential_constantsVarsEquiv {α β : Type*} {n : ℕ}
    {η : L[[α]].BoundedFormula β n} (hη : η.IsPositiveExistential) :
    (BoundedFormula.constantsVarsEquiv η).IsPositiveExistential := by
  induction hη with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact .of_isAtomic (.equal _ _)
    | rel _ _ => exact .of_isAtomic (.rel _ _)
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | ex _ ih => exact ih.ex

private lemma allowsFormula_constantsVarsEquiv (m : MorphMode) {α : Type*}
    {σ : L[[α]].Sentence} (hσ : m.allowsFormula σ) :
    m.allowsFormula (Formula.relabel (Sum.elim id Empty.elim)
      (BoundedFormula.constantsVarsEquiv σ)) := by
  cases m with
  | equiv => trivial
  | surjHom => exact (isPositive_constantsVarsEquiv hσ).relabel (Sum.inl ∘ Sum.elim id Empty.elim)
  | hom =>
    exact (isPositiveExistential_constantsVarsEquiv hσ).relabel (Sum.inl ∘ Sum.elim id Empty.elim)

end MorphModeAux

section PreservationDefinability

universe u v u' v' w
variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- **Parameterless Finite-Variable Type Realization in Special Structures**: Every finitely
satisfiable set of `L`-formulas in `k` free variables over a special `L`-structure `M` is realized
by some tuple `b : Fin k → M`. -/
theorem IsSpecial.realize_fin_type {M : Type w} [L.Structure M] (hM : L.IsSpecial M)
    {k : ℕ} (p : Set (L.Formula (Fin k)))
    (hp : ∀ s : Finset (L.Formula (Fin k)), ↑s ⊆ p →
      ∃ b : Fin k → M, ∀ φ ∈ s, φ.Realize b) :
    ∃ b : Fin k → M, ∀ φ ∈ p, φ.Realize b := by
  classical
  obtain ⟨_, B, _, _, hB_sat⟩ := hM
  have hk : (k : Cardinal.{w}) < #M :=
    Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk M)
  let Bk := B ⟨(k : Cardinal.{w}), hk⟩
  have hBk_sat : L.IsLambdaSaturated Bk (Order.succ (k : Cardinal.{w})) := hB_sat ⟨k, hk⟩
  have hp_Bk : ∀ (m : ℕ) (hm : m ≤ k) (q : Set (L.Formula (Fin m))),
      (∀ s : Finset (L.Formula (Fin m)), ↑s ⊆ q → ∃ b : Fin m → Bk, ∀ φ ∈ s, φ.Realize b) →
      ∃ b : Fin m → Bk, ∀ φ ∈ q, φ.Realize b := by
    intro m hm q hq
    induction m with
    | zero =>
      refine ⟨Fin.elim0, fun φ hφ ↦ ?_⟩
      obtain ⟨b₀, hb₀⟩ := hq {φ} (by simp [hφ])
      exact Subsingleton.elim b₀ Fin.elim0 ▸ hb₀ φ (Finset.mem_singleton_self φ)
    | succ m ih =>
      let proj : L.Formula (Fin (m + 1)) → L.Formula (Fin m) := fun φ ↦
        (BoundedFormula.relabel
          (fun i : Fin (m + 1) ↦ Fin.lastCases (Sum.inr 0) (fun j ↦ Sum.inl j) i :
            Fin (m + 1) → Fin m ⊕ Fin 1) φ).ex
      have hproj : ∀ (φ : L.Formula (Fin (m + 1))) (a : Fin m → Bk),
          (proj φ).Realize a ↔ ∃ c : Bk, φ.Realize (Fin.snoc a c) := fun φ a ↦ by
        simp only [proj, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_relabel]
        refine exists_congr fun c ↦ iff_of_eq (congr (congrArg (BoundedFormula.Realize φ) ?_)
          (Subsingleton.elim _ _))
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
      let q_m : Set (L.Formula (Fin m)) := { ψ | ∃ s : Finset (L.Formula (Fin (m + 1))),
        ↑s ⊆ q ∧ ψ = proj (formulaListInf s.toList) }
      have hq_m : ∀ s₀ : Finset (L.Formula (Fin m)), ↑s₀ ⊆ q_m →
          ∃ a : Fin m → Bk, ∀ ψ ∈ s₀, ψ.Realize a := fun s₀ hs₀ ↦ by
        let sAll : Finset (L.Formula (Fin (m + 1))) :=
          s₀.biUnion fun ψ ↦ if h : ψ ∈ q_m then Classical.choose h else ∅
        have hsAll : ↑sAll ⊆ q := fun φ hφ ↦ by
          rcases Finset.mem_biUnion.mp hφ with ⟨ψ, _, hmem⟩
          split_ifs at hmem with hqψ
          · exact (Classical.choose_spec hqψ).1 hmem
          · simp at hmem
        obtain ⟨b, hb⟩ := hq sAll hsAll
        refine ⟨Fin.init b, fun ψ hψ ↦ ?_⟩
        have hspec := Classical.choose_spec (hs₀ hψ)
        rw [hspec.2, hproj]
        refine ⟨b (Fin.last m), (realize_formulaListInf _ _).mpr fun φ hφ ↦ ?_⟩
        have hsnoc : Fin.snoc (Fin.init b) (b (Fin.last m)) = b := Fin.snoc_init_self b
        rw [hsnoc]
        exact hb φ (Finset.mem_biUnion.mpr ⟨ψ, hψ, by simp [hs₀ hψ, Finset.mem_toList.mp hφ]⟩)
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hm) q_m hq_m
      let toU : Fin (m + 1) → Fin m ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
      let q₁ : Set (L.Formula (Fin m ⊕ Unit)) := Formula.relabel toU '' q
      have hq₁ : L.IsFinitelySatisfiableOver a q₁ := by
        rw [isFinitelySatisfiableOver_iff]
        intro s hs
        let sPre : Finset (L.Formula (Fin (m + 1))) :=
          s.attach.image fun ψ ↦ Classical.choose (hs ψ.2)
        have hsPre : ↑sPre ⊆ q := fun φ hφ ↦ by
          rcases Finset.mem_image.mp hφ with ⟨ψ, -, rfl⟩
          exact (Classical.choose_spec (hs ψ.2)).1
        have hmem_qm : proj (formulaListInf sPre.toList) ∈ q_m := ⟨sPre, hsPre, rfl⟩
        obtain ⟨c, hc⟩ := (hproj _ a).mp (ha _ hmem_qm)
        refine ⟨fun _ : Unit ↦ c, fun ψ hψ ↦ ?_⟩
        have hspec := Classical.choose_spec (hs hψ)
        rw [← hspec.2, Formula.realize_relabel]
        have hcomp : Sum.elim a (fun _ : Unit ↦ c) ∘ toU = Fin.snoc a c := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [toU]
        rw [hcomp]
        have hmemPre : Classical.choose (hs hψ) ∈ sPre :=
          Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩
        exact (realize_formulaListInf sPre.toList _).mp hc _ (Finset.mem_toList.mpr hmemPre)
      let eFin : ULift.{w} (Fin m) ≃ Fin m := _root_.Equiv.ulift
      let a' : ULift.{w} (Fin m) → Bk := a ∘ eFin
      let q₁' : Set (L.Formula (ULift.{w} (Fin m) ⊕ Unit)) :=
        Formula.relabel (Sum.map eFin.symm id) '' q₁
      have hq₁' : L.IsFinitelySatisfiableOver a' q₁' :=
        hq₁.image_relabel eFin.symm (_root_.Equiv.refl Unit)
      have hm_lt : #(ULift.{w} (Fin m)) < Order.succ (k : Cardinal.{w}) := by
        rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, Order.lt_succ_iff]
        exact Nat.cast_le.mpr (Nat.le_of_succ_le hm)
      obtain ⟨c, hc⟩ :=
        (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hBk_sat) hm_lt a' q₁' hq₁'
      refine ⟨Fin.snoc a c, fun φ hφ ↦ ?_⟩
      have hreal := hc (Formula.relabel (Sum.map eFin.symm id) (Formula.relabel toU φ))
        ⟨Formula.relabel toU φ, ⟨φ, hφ, rfl⟩, rfl⟩
      rw [Formula.realize_relabel, Formula.realize_relabel] at hreal
      have hcomp : (Sum.elim a' (fun _ : Unit ↦ c) ∘ Sum.map eFin.symm id) ∘ toU =
          Fin.snoc a c := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [toU, a', eFin]
      rwa [hcomp] at hreal
  have hp_fin_Bk : ∀ s : Finset (L.Formula (Fin k)), ↑s ⊆ p →
      ∃ b : Fin k → Bk, ∀ φ ∈ s, φ.Realize b := fun s hs ↦ by
    classical
    obtain ⟨b, hb⟩ := hp s hs
    let χ : L.Formula (Fin k) := formulaListInf s.toList
    have hχ : χ.Realize b := (realize_formulaListInf s.toList _).mpr fun φ hφ ↦
      hb φ (Finset.mem_toList.mp hφ)
    let σ : L.Sentence := (Formula.relabel Sum.inr χ).iExs (Fin k)
    have hM_σ : M ⊨ σ := by
      rw [Sentence.Realize, Formula.realize_iExs]
      refine ⟨b, ?_⟩
      rw [Formula.realize_relabel]
      simpa [Sum.elim_comp_inr] using hχ
    have hBk_σ : Bk ⊨ σ := (Bk.subtype.elementarilyEquivalent.realize_sentence σ).mpr hM_σ
    rw [Sentence.Realize, Formula.realize_iExs] at hBk_σ
    obtain ⟨b', hb'⟩ := hBk_σ
    rw [Formula.realize_relabel] at hb'
    have hχ' : χ.Realize b' := by simpa [Sum.elim_comp_inr] using hb'
    exact ⟨b', fun φ hφ ↦ (realize_formulaListInf s.toList _).mp hχ' φ (Finset.mem_toList.mpr hφ)⟩
  obtain ⟨b, hb⟩ := hp_Bk k (le_refl k) p hp_fin_Bk
  exact ⟨Bk.subtype ∘ b, fun φ hφ ↦ (Bk.subtype.map_formula φ b).mpr (hb φ hφ)⟩

private lemma preservation_definability_reduct_finite
    {A : Type w} [L.Structure A] [Finite A]
    (R : FirstOrderReduct L L') (hR : R.IsFunctional A)
    {k : ℕ} (φ : L.Formula (Fin k)) :
    let _ : L'.Structure A := R.toStructure A hR
    let K : Set (Fin k → A) := { a | φ.Realize a }
    ((∃ ψ : L'.Formula (Fin k), ψ.IsPositiveExistential ∧
        ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A →[L'] A, Set.PreservedBy f K) ∧
    ((∃ ψ : L'.Formula (Fin k), ψ.IsPositive ∧
        ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A →[L'] A, Function.Surjective f → Set.PreservedBy f K) ∧
    ((∃ ψ : L'.Formula (Fin k), ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A ≃[L'] A, Set.PreservedBy f K) := by
  classical
  let _ : L'.Structure A := R.toStructure A hR
  let K : Set (Fin k → A) := { a | φ.Realize a }
  let _ : Fintype A := Fintype.ofFinite A
  let m : ℕ := Fintype.card A
  let c : Fin m ≃ A := (Fintype.equivFin A).symm
  let cInv : A → Fin m := fun x ↦ c.symm x
  let modePred (mode : MorphMode) (g : Fin m → A) : Prop :=
    (mode.needsBack = true → Function.Surjective g) ∧
      (mode = .equiv → Function.Injective g)
  -- Step 1: Assemble a separating formula family into a defining formula for `K`.
  have hmode : ∀ (mode : MorphMode),
      (∀ (a : Fin k → A), a ∈ K → ∀ b : Fin k → A, b ∉ K →
        ∃ θ : L'.Formula (Fin k),
          mode.allowsFormula θ ∧ θ.Realize a ∧ ¬ θ.Realize b) →
      ∃ ψ : L'.Formula (Fin k), mode.allowsFormula ψ ∧
        ∀ x : Fin k → A, ψ.Realize x ↔ x ∈ K := fun mode hsep ↦ by
    let allA := (Finset.univ.filter fun a : Fin k → A ↦ a ∈ K).toList
    let allB := (Finset.univ.filter fun b : Fin k → A ↦ b ∉ K).toList
    let conjB (a : Fin k → A) (ha : a ∈ K) : L'.Formula (Fin k) := formulaListInf
      (allB.map fun b ↦ if hb : b ∉ K then Classical.choose (hsep a ha b hb) else ⊤)
    let ψ : L'.Formula (Fin k) := BoundedFormula.listSup
      (allA.map fun a ↦ if ha : a ∈ K then conjB a ha else ⊥)
    have hψ_allow : mode.allowsFormula ψ := by
      refine allowsFormula_listSup mode fun χ hχ ↦ ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hχ
      split_ifs with ha
      · refine allowsFormula_formulaListInf mode fun η hη ↦ ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hη
        by_cases hb : b ∉ K
        · rw [dite_eq_left hb]; exact (Classical.choose_spec (hsep a ha b hb)).1
        · rw [dite_eq_right hb]; exact allowsFormula_top mode
      · exact allowsFormula_bot mode
    refine ⟨ψ, hψ_allow, fun x ↦ ?_⟩
    simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup]
    constructor
    · rintro ⟨χ, hχ, hχx⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hχ
      split_ifs at hχx with ha
      · by_contra hxK
        have hb_mem : x ∈ allB :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩)
        have hη := (realize_formulaListInf _ _).mp hχx _ (List.mem_map.mpr ⟨x, hb_mem, rfl⟩)
        rw [dite_eq_left hxK] at hη
        exact (Classical.choose_spec (hsep a ha x hxK)).2.2 hη
      · exact False.elim hχx
    · intro hxK
      have ha_mem : x ∈ allA :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩)
      refine ⟨_, List.mem_map.mpr ⟨x, ha_mem, rfl⟩, ?_⟩
      rw [dite_eq_left hxK]
      refine (realize_formulaListInf _ _).mpr fun η hη ↦ ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hη
      by_cases hb : b ∉ K
      · rw [dite_eq_left hb]; exact (Classical.choose_spec (hsep x hxK b hb)).2.1
      · rw [dite_eq_right hb]; simp [Formula.Realize]
  -- Step 2: Witness a diagram violation for any non-morphism sending `a` to `b`.
  have hviol_of_not_pres : ∀ (mode : MorphMode) (a : Fin k → A) (b : Fin k → A),
      (∀ (f : A →[L'] A),
        (mode.needsBack = true → Function.Surjective f) →
        (mode = .equiv → Function.Injective f ∧ ∀ {n} (r : L'.Relations n) (xs : Fin n → A),
          Structure.RelMap r (f ∘ xs) → Structure.RelMap r xs) →
        f ∘ a ≠ b) →
      ∀ g : Fin m → A, (fun j ↦ g (cInv (a j))) = b → modePred mode g →
        ∃ α : L'.Formula (Fin m), mode.allowsFormula α ∧ α.Realize c ∧ ¬ α.Realize g := by
    intro mode a b hno g hgab hgpred
    by_contra! hhom
    let fFun : A → A := fun x ↦ g (cInv x)
    let fHom : A →[L'] A :=
      { toFun := fFun
        map_fun' := fun {n} fn xs ↦ by
          let ixs : Fin n → Fin m := fun i ↦ cInv (xs i)
          let iy : Fin m := cInv (Structure.funMap fn xs)
          let α : L'.Formula (Fin m) :=
            Term.func fn (fun i ↦ Term.var (Sum.inl (ixs i))) =' Term.var (Sum.inl iy)
          have hα_c : α.Realize c := by
            simp only [α, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
              Term.realize_var, Sum.elim_inl, ixs, iy, cInv, c.apply_symm_apply]
          have hα_g := hhom α (allowsFormula_of_isAtomic mode (BoundedFormula.IsAtomic.equal _ _))
            hα_c
          simp only [α, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
            Term.realize_var, Sum.elim_inl, ixs, iy] at hα_g
          exact hα_g.symm
        map_rel' := fun {n} rel xs hxs ↦ by
          let ixs : Fin n → Fin m := fun i ↦ cInv (xs i)
          let α : L'.Formula (Fin m) :=
            Relations.boundedFormula rel (fun i ↦ Term.var (Sum.inl (ixs i)))
          have hα_c : α.Realize c := by
            simp only [α, Formula.Realize, BoundedFormula.realize_rel, Term.realize_var,
              Sum.elim_inl, ixs, cInv]
            simpa [c.apply_symm_apply] using hxs
          have hα_g := hhom α (allowsFormula_of_isAtomic mode (BoundedFormula.IsAtomic.rel _ _))
            hα_c
          simp only [α, Formula.Realize, BoundedFormula.realize_rel, Term.realize_var,
            Sum.elim_inl, ixs] at hα_g
          exact hα_g }
    have hsurj : mode.needsBack = true → Function.Surjective fHom := fun hm y ↦ by
      obtain ⟨i, rfl⟩ := hgpred.1 hm y
      exact ⟨c i, show g (cInv (c i)) = g i by simp [cInv]⟩
    have heqv : mode = .equiv → Function.Injective fHom ∧
        ∀ {n} (r : L'.Relations n) (xs : Fin n → A),
          Structure.RelMap r (fHom ∘ xs) → Structure.RelMap r xs := fun hm ↦ by
      refine ⟨fun x₁ x₂ hx ↦ c.symm.injective ((hgpred.2 hm) hx), fun {n} rel xs hxs ↦ ?_⟩
      subst hm
      let ixs : Fin n → Fin m := fun i ↦ cInv (xs i)
      let α : L'.Formula (Fin m) :=
        (Relations.boundedFormula rel (fun i ↦ Term.var (Sum.inl (ixs i)))).not
      by_contra hnx
      have hα_c : α.Realize c := by
        dsimp only [α]
        rw [Formula.realize_not, Formula.Realize, BoundedFormula.realize_rel]
        simpa [ixs, cInv, c.apply_symm_apply] using hnx
      have hα_g := hhom α trivial hα_c
      dsimp only [α] at hα_g
      rw [Formula.realize_not, Formula.Realize, BoundedFormula.realize_rel] at hα_g
      have hterm : (fun i ↦ Term.realize (L := L') (Sum.elim g (default : Fin 0 → A))
          (Term.var (Sum.inl (ixs i)))) = fHom ∘ xs := rfl
      rw [hterm] at hα_g
      exact hα_g hxs
    exact hno fHom hsurj heqv hgab
  -- Step 3: Build a single separating formula `θ` for `(a, b)` quantifying over `Fin m`.
  let mkSep : ∀ (mode : MorphMode) (a b : Fin k → A),
      (∀ g : Fin m → A, (fun j ↦ g (cInv (a j))) = b → modePred mode g →
        ∃ α : L'.Formula (Fin m), mode.allowsFormula α ∧ α.Realize c ∧ ¬ α.Realize g) →
      ∃ θ : L'.Formula (Fin k), mode.allowsFormula θ ∧ θ.Realize a ∧ ¬ θ.Realize b :=
    fun mode a b hviol ↦ by
      let G : Finset (Fin m → A) := Finset.univ.filter fun g ↦
        (fun j ↦ g (cInv (a j))) = b ∧ modePred mode g
      let αs : List (L'.Formula (Fin m)) := G.toList.map fun g ↦
        if hg : (fun j ↦ g (cInv (a j))) = b ∧ modePred mode g then
          Classical.choose (hviol g hg.1 hg.2)
        else ⊤
      let eqs : List (L'.Formula (Fin k ⊕ Fin m)) := List.ofFn fun j : Fin k ↦
        Term.var (Sum.inl (Sum.inr (cInv (a j)))) =' Term.var (Sum.inl (Sum.inl j))
      let surjF : L'.Formula (Fin k ⊕ Fin m) :=
        (BoundedFormula.iSup fun i : Fin m ↦
          Term.var (Sum.inl (Sum.inr i)) =' Term.var (Sum.inr 0)).all
      let surjCond : List (L'.Formula (Fin k ⊕ Fin m)) :=
        if mode.needsBack = true then [surjF] else []
      let injCond : List (L'.Formula (Fin k ⊕ Fin m)) :=
        if mode = .equiv then
          (List.finRange m).flatMap fun i ↦ (List.finRange m).map fun j ↦
            if i = j then ⊤
            else (Term.var (Sum.inl (Sum.inr i)) =' Term.var (Sum.inl (Sum.inr j))).not
        else []
      let allList : List (L'.Formula (Fin k ⊕ Fin m)) :=
        eqs ++ surjCond ++ injCond ++ αs.map (Formula.relabel Sum.inr)
      let body : L'.Formula (Fin k ⊕ Fin m) := formulaListInf allList
      have hsurjF_allow : mode.needsBack = true → mode.allowsFormula surjF := fun hm ↦ by
        cases mode with
        | hom => simp [MorphMode.needsBack] at hm
        | equiv => trivial
        | surjHom =>
          exact (BoundedFormula.IsPositive.iSup fun _ ↦
            (BoundedFormula.IsAtomic.equal _ _).isPositive).all
      have hbody_allow : mode.allowsFormula body := by
        refine allowsFormula_formulaListInf mode fun χ hχ ↦ ?_
        simp only [allList, List.mem_append] at hχ
        rcases hχ with ((h | h) | h) | h
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
          exact allowsFormula_of_isAtomic mode (BoundedFormula.IsAtomic.equal _ _)
        · by_cases hm : mode.needsBack = true
          · simp only [surjCond, hm, ite_true, List.mem_singleton] at h
            subst h; exact hsurjF_allow hm
          · simp [surjCond, hm] at h
        · by_cases hm : mode = .equiv
          · subst hm; trivial
          · simp [injCond, hm] at h
        · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp h
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hα
          have hgf := (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2
          rw [dite_eq_left hgf]
          exact allowsFormula_relabel mode (Classical.choose_spec (hviol g hgf.1 hgf.2)).1 Sum.inr
      have hθ_allow : mode.allowsFormula (body.iExs (Fin m)) := by
        cases mode with
        | equiv => trivial
        | surjHom => dsimp [Formula.iExs]; exact (hbody_allow.relabel _).exs
        | hom => dsimp [Formula.iExs]; exact (hbody_allow.relabel _).exs
      refine ⟨body.iExs (Fin m), hθ_allow, ?_, ?_⟩
      · rw [Formula.realize_iExs]
        refine ⟨c, (realize_formulaListInf allList _).mpr fun χ hχ ↦ ?_⟩
        simp only [allList, List.mem_append] at hχ
        rcases hχ with ((h | h) | h) | h
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h; simp [Formula.Realize, cInv]
        · by_cases hm : mode.needsBack = true
          · simp only [surjCond, hm, ite_true, List.mem_singleton] at h
            subst h
            simp only [surjF, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr]
            intro z; exact ⟨cInv z, by simp [cInv, Fin.snoc]⟩
          · simp [surjCond, hm] at h
        · by_cases hm : mode = .equiv
          · simp only [injCond, hm, ite_true, List.mem_flatMap, List.mem_map] at h
            rcases h with ⟨i, _, j, _, rfl⟩
            split_ifs with hij
            · simp [Formula.Realize]
            · simp [Formula.Realize, hij]
          · simp [injCond, hm] at h
        · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp h
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hα
          have hgf := (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2
          rw [dite_eq_left hgf, Formula.realize_relabel]
          simpa [Sum.elim_comp_inr] using (Classical.choose_spec (hviol g hgf.1 hgf.2)).2.1
      · rw [Formula.realize_iExs]
        rintro ⟨g, hg_real⟩
        have hg_all := (realize_formulaListInf allList _).mp hg_real
        have hgab : (fun j ↦ g (cInv (a j))) = b := funext fun j ↦ by
          have hmem : Term.var (Sum.inl (Sum.inr (cInv (a j)))) ='
              Term.var (Sum.inl (Sum.inl j)) ∈ allList := by
            simp only [allList, eqs, List.mem_append, List.mem_ofFn]
            exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
          simpa [Formula.Realize] using hg_all _ hmem
        have hpred : modePred mode g := by
          refine ⟨fun hm z ↦ ?_, fun hm i j hij ↦ ?_⟩
          · have hmem : surjF ∈ allList := by
              simp [allList, surjCond, hm]
            have hsr := hg_all _ hmem
            simp only [surjF, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr] at hsr
            obtain ⟨i, hi⟩ := hsr z
            exact ⟨i, by simpa [Fin.snoc] using hi⟩
          · by_contra hne
            have hmem : (Term.var (Sum.inl (Sum.inr i)) ='
                Term.var (Sum.inl (Sum.inr j))).not ∈ allList := by
              simp only [allList, List.mem_append, injCond, hm, ite_true, List.mem_flatMap,
                List.mem_map, List.mem_finRange, true_and]
              exact Or.inl (Or.inr ⟨i, j, by simp [hne]⟩)
            have hinj := hg_all _ hmem
            rw [Formula.realize_not, Formula.Realize, BoundedFormula.realize_bdEqual] at hinj
            exact hinj (by simpa using hij)
        have hg_mem : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgab, hpred⟩
        let α := Classical.choose (hviol g hgab hpred)
        have hα_mem : Formula.relabel Sum.inr α ∈ allList := by
          simp only [allList, αs, List.mem_append, List.mem_map]
          exact Or.inr ⟨α, ⟨g, Finset.mem_toList.mpr hg_mem, by simp [α, hgab, hpred]⟩, rfl⟩
        have hα_real := hg_all _ hα_mem
        rw [Formula.realize_relabel] at hα_real
        have hα_real' : α.Realize g := by simpa [Sum.elim_comp_inr] using hα_real
        exact (Classical.choose_spec (hviol g hgab hpred)).2.2 hα_real'
  -- Step 4: Conclude all three fragments (endomorphisms, surjective endomorphisms, automorphisms).
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun ⟨ψ, hψ, hdef⟩ f a ha ↦
      (hdef _).mp (Formula.realize_hom_of_isPositiveExistential hψ f ((hdef _).mpr ha)),
      fun hpres ↦ hmode .hom fun a ha b hb ↦ mkSep .hom a b
        (hviol_of_not_pres .hom a b fun f _ _ hfb ↦ hb (hfb ▸ hpres f a ha))⟩
  · refine ⟨fun ⟨ψ, hψ, hdef⟩ f hf a ha ↦
      (hdef _).mp (Formula.realize_hom_of_isPositive_of_surjective hψ hf ((hdef _).mpr ha)),
      fun hpres ↦ hmode .surjHom fun a ha b hb ↦ mkSep .surjHom a b
        (hviol_of_not_pres .surjHom a b fun f hf _ hfb ↦ hb (hfb ▸ hpres f (hf rfl) a ha))⟩
  · refine ⟨fun ⟨ψ, hdef⟩ f a ha ↦
      (hdef _).mp ((f.toElementaryEmbedding.map_formula ψ a).mpr ((hdef _).mpr ha)),
      fun hpres ↦ ?_⟩
    obtain ⟨ψ, -, hdef⟩ := hmode .equiv fun a ha b hb ↦ mkSep .equiv a b
      (hviol_of_not_pres .equiv a b fun f hf heqv hfb ↦ by
        obtain ⟨hinj, hrel⟩ := heqv rfl
        let eEqv : A ≃[L'] A :=
          { toEquiv := _root_.Equiv.ofBijective f ⟨hinj, hf rfl⟩
            map_fun' := f.map_fun'
            map_rel' := fun {n} r xs ↦ ⟨fun hx ↦ hrel r xs hx, fun hx ↦ f.map_rel' r xs hx⟩ }
        exact hb (hfb ▸ hpres eEqv a ha))
    exact ⟨ψ, hdef⟩

/-- **Preservation-Definability in First-Order Reducts of Special Structures**: On any special
`L`-structure `A` and functional first-order reduct `R : FirstOrderReduct L L'` (inducing
`B = R.toStructure A hR`), for every arity `k : ℕ` and `L`-formula `φ : L.Formula (Fin k)` defining
`K = { a | φ.Realize a }`:
1. `K` is definable in `B` by a positive existential `L'`-formula iff `K` is preserved by all
   `L'`-endomorphisms of `B`;
2. `K` is definable in `B` by a positive `L'`-formula iff `K` is preserved by all surjective
   `L'`-endomorphisms of `B`;
3. `K` is definable in `B` by a first-order `L'`-formula iff `K` is preserved by all
   `L'`-automorphisms of `B`. -/
theorem IsSpecial.preservation_definability_reduct
    {A : Type w} [L.Structure A] (hspec : L.IsSpecial A)
    {L' : Language.{u', v'}} (R : FirstOrderReduct L L') (hR : R.IsFunctional A)
    {k : ℕ} (φ : L.Formula (Fin k)) :
    let _ : L'.Structure A := R.toStructure A hR
    let K : Set (Fin k → A) := { a | φ.Realize a }
    ((∃ ψ : L'.Formula (Fin k), ψ.IsPositiveExistential ∧
        ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A →[L'] A, Set.PreservedBy f K) ∧
    ((∃ ψ : L'.Formula (Fin k), ψ.IsPositive ∧
        ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A →[L'] A, Function.Surjective f → Set.PreservedBy f K) ∧
    ((∃ ψ : L'.Formula (Fin k), ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
      ∀ f : A ≃[L'] A, Set.PreservedBy f K) := by
  classical
  have _ : Infinite A := hspec.infinite
  let _ : L'.Structure A := R.toStructure A hR
  have hspec' : L'.IsSpecial A := hspec.reduct R hR
  let K : Set (Fin k → A) := { a | φ.Realize a }
  -- Step 1: Compactness reduction from type-implication characterization to one defining formula.
  have hback : ∀ (mode : MorphMode),
      (∀ (a : Fin k → A), (∀ θ : L'.Formula (Fin k), mode.allowsFormula θ →
          (∀ b ∈ K, θ.Realize b) → θ.Realize a) → a ∈ K) →
      ∃ ψ : L'.Formula (Fin k), mode.allowsFormula ψ ∧
        ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K := fun mode hchar ↦ by
    let Ψ : Set (L'.Formula (Fin k)) :=
      { ψ | mode.allowsFormula ψ ∧ ∀ b ∈ K, ψ.Realize b }
    have hΨ_top : (⊤ : L'.Formula (Fin k)) ∈ Ψ := ⟨allowsFormula_top mode, fun _ _ ↦ by simp⟩
    have hΨ_inf : ∀ {ψ₁ ψ₂ : L'.Formula (Fin k)}, ψ₁ ∈ Ψ → ψ₂ ∈ Ψ → (ψ₁ ⊓ ψ₂) ∈ Ψ :=
      fun h₁ h₂ ↦ ⟨allowsFormula_inf mode h₁.1 h₂.1, fun b hb ↦
        Formula.realize_inf.mpr ⟨h₁.2 b hb, h₂.2 b hb⟩⟩
    let SigmaSet : Set (L.Formula (Fin k)) := (R.translateFormula '' Ψ) ∪ {φ.not}
    have hunsat : ¬ ∃ a : Fin k → A, ∀ χ ∈ SigmaSet, χ.Realize a := by
      rintro ⟨a, ha⟩
      have ha_K : a ∈ K := hchar a fun θ hθ allowK ↦
        (R.realize_translateFormula hR θ a).mp
          (ha (R.translateFormula θ) (Or.inl ⟨θ, ⟨hθ, allowK⟩, rfl⟩))
      exact (Formula.realize_not.mp (ha φ.not (Or.inr rfl))) ha_K
    have hnot_fin : ¬ ∀ s : Finset (L.Formula (Fin k)), ↑s ⊆ SigmaSet →
        ∃ a : Fin k → A, ∀ χ ∈ s, χ.Realize a := fun hfin ↦
      hunsat (hspec.realize_fin_type SigmaSet hfin)
    push Not at hnot_fin
    obtain ⟨s, hs, hno⟩ := hnot_fin
    let sΨ : Finset (L'.Formula (Fin k)) :=
      s.biUnion fun χ ↦ if h : ∃ ψ ∈ Ψ, R.translateFormula ψ = χ then {Classical.choose h} else ∅
    have hsΨ : ∀ ψ ∈ sΨ, ψ ∈ Ψ := fun ψ hψ ↦ by
      rcases Finset.mem_biUnion.mp hψ with ⟨χ, _, hmem⟩
      split_ifs at hmem with hex
      · rw [Finset.mem_singleton.mp hmem]; exact (Classical.choose_spec hex).1
      · simp at hmem
    have hfold : ∀ l : List (L'.Formula (Fin k)),
        (∀ ψ ∈ l, ψ ∈ Ψ) → formulaListInf l ∈ Ψ := fun l hl ↦ by
      induction l with
      | nil => exact hΨ_top
      | cons ψ tl ih =>
        exact hΨ_inf (hl ψ List.mem_cons_self) (ih fun η hη ↦ hl η (List.mem_cons_of_mem _ hη))
    let ψ₀ : L'.Formula (Fin k) := formulaListInf sΨ.toList
    have hψ₀ : ψ₀ ∈ Ψ := hfold sΨ.toList fun ψ hψ ↦ hsΨ ψ (Finset.mem_toList.mp hψ)
    refine ⟨ψ₀, hψ₀.1, fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ hψ₀.2 a ha⟩⟩
    by_contra haK
    obtain ⟨χ, hχ, hnχ⟩ := hno a
    apply hnχ
    rcases hs hχ with ⟨ψ, hψ, rfl⟩ | hnot
    · have hex : ∃ η ∈ Ψ, R.translateFormula η = R.translateFormula ψ := ⟨ψ, hψ, rfl⟩
      have hψ_mem : Classical.choose hex ∈ sΨ :=
        Finset.mem_biUnion.mpr ⟨_, hχ, by simp [hex]⟩
      have hreal_ψ : (Classical.choose hex).Realize a :=
        (realize_formulaListInf sΨ.toList _).mp ha _ (Finset.mem_toList.mpr hψ_mem)
      rw [← (Classical.choose_spec hex).2]
      exact (R.realize_translateFormula hR _ a).mpr hreal_ψ
    · rw [Set.mem_singleton_iff.mp hnot]
      exact Formula.realize_not.mpr haK
  -- Step 2: Realize a witness tuple `b ∈ K` whose fragment-type is contained in that of `a`.
  have hchar_core : ∀ (mode : MorphMode)
      (hpres : ∀ (b a : Fin k → A), b ∈ K →
        (∀ θ : L'.Formula (Fin k), mode.allowsFormula θ → θ.Realize b → θ.Realize a) →
        a ∈ K)
      (a : Fin k → A),
      (∀ θ : L'.Formula (Fin k), mode.allowsFormula θ → (∀ b ∈ K, θ.Realize b) → θ.Realize a) →
      a ∈ K := by
    intro mode hpres a ha
    let U : Set (L'.Formula (Fin k)) := { θ | mode.allowsFormula θ ∧ ¬ θ.Realize a }
    let SigmaSet : Set (L.Formula (Fin k)) :=
      { χ | ∃ θ ∈ U, χ = (R.translateFormula θ).not } ∪ {φ}
    have hfin : ∀ s : Finset (L.Formula (Fin k)), ↑s ⊆ SigmaSet →
        ∃ b : Fin k → A, ∀ χ ∈ s, χ.Realize b := fun s hs ↦ by
      let sU : Finset (L'.Formula (Fin k)) :=
        s.biUnion fun χ ↦
          if h : ∃ θ ∈ U, χ = (R.translateFormula θ).not then {Classical.choose h} else ∅
      have hsU : ∀ θ ∈ sU, θ ∈ U := fun θ hθ ↦ by
        rcases Finset.mem_biUnion.mp hθ with ⟨χ, _, hmem⟩
        split_ifs at hmem with hex
        · rw [Finset.mem_singleton.mp hmem]; exact (Classical.choose_spec hex).1
        · simp at hmem
      let ψ : L'.Formula (Fin k) := BoundedFormula.listSup sU.toList
      have hψ_allow : mode.allowsFormula ψ :=
        allowsFormula_listSup mode fun θ hθ ↦ (hsU θ (Finset.mem_toList.mp hθ)).1
      have hψ_na : ¬ ψ.Realize a := by
        simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, not_exists, not_and]
        intro θ hθ; exact (hsU θ (Finset.mem_toList.mp hθ)).2
      have hnot_all : ¬ ∀ b ∈ K, ψ.Realize b := fun hall ↦ hψ_na (ha ψ hψ_allow hall)
      push Not at hnot_all
      obtain ⟨b, hbK, hb_nψ⟩ := hnot_all
      refine ⟨b, fun χ hχ ↦ ?_⟩
      rcases hs hχ with ⟨θ, hθU, rfl⟩ | hphi
      · rw [Formula.realize_not, R.realize_translateFormula hR]
        intro hθb
        apply hb_nψ
        simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup]
        have hex : ∃ η ∈ U, (R.translateFormula θ).not = (R.translateFormula η).not :=
          ⟨θ, hθU, rfl⟩
        have hθ_mem : Classical.choose hex ∈ sU :=
          Finset.mem_biUnion.mpr ⟨_, hχ, by simp [hex]⟩
        have hθb' : (Classical.choose hex).Realize b := by
          rw [← R.realize_translateFormula hR]
          have hnot_eq : ((R.translateFormula θ).not).Realize b ↔
              ((R.translateFormula (Classical.choose hex)).not).Realize b :=
            iff_of_eq (congrArg (fun f : L.Formula (Fin k) ↦ f.Realize b)
              (Classical.choose_spec hex).2)
          rw [Formula.realize_not, Formula.realize_not, not_iff_not] at hnot_eq
          exact hnot_eq.mp ((R.realize_translateFormula hR _ b).mpr hθb)
        exact ⟨_, Finset.mem_toList.mpr hθ_mem, hθb'⟩
      · rw [Set.mem_singleton_iff.mp hphi]; exact hbK
    obtain ⟨b, hb⟩ := hspec.realize_fin_type SigmaSet hfin
    have hbK : b ∈ K := hb φ (Or.inr rfl)
    refine hpres b a hbK fun θ hθ hθb ↦ ?_
    by_contra hθna
    have hnot := hb (R.translateFormula θ).not (Or.inl ⟨θ, ⟨hθ, hθna⟩, rfl⟩)
    rw [Formula.realize_not, R.realize_translateFormula hR] at hnot
    exact hnot hθb
  -- Step 3: Lift fragment-type implication `b ⇒ a` via constant expansion and back-and-forth.
  have hsentence_imp : ∀ (mode : MorphMode) (b a : Fin k → A),
      (∀ θ : L'.Formula (Fin k), mode.allowsFormula θ → θ.Realize b → θ.Realize a) →
      ∃ f : A →[L'] A,
        (mode.needsBack = true → Function.Surjective f) ∧
        (mode = .equiv → ∃ e : A ≃[L'] A, e.toHom = f) ∧
        f ∘ b = a := by
    intro mode b a hθ_imp
    let sConB : (constantsOn (Fin k)).Structure A := constantsOn.structure b
    let sC : L'[[Fin k]].Structure A := @withConstantsStructure L' A _ (Fin k) sConB
    let sConA : (constantsOn (Fin k)).Structure A := constantsOn.structure a
    let sD : L'[[Fin k]].Structure A := @withConstantsStructure L' A _ (Fin k) sConA
    have hC : @IsSpecial L'[[Fin k]] A sC := @IsSpecial.withConstants L' A _ k b hspec'
    have hD : @IsSpecial L'[[Fin k]] A sD := @IsSpecial.withConstants L' A _ k a hspec'
    have himp_sent : ∀ σ : L'[[Fin k]].Sentence, mode.allowsFormula σ →
        @Sentence.Realize L'[[Fin k]] A sC σ → @Sentence.Realize L'[[Fin k]] A sD σ := by
      intro σ hσ hσC
      let toFin : Fin k ⊕ Empty → Fin k := Sum.elim id Empty.elim
      let θ : L'.Formula (Fin k) := Formula.relabel toFin (BoundedFormula.constantsVarsEquiv σ)
      have hθ_allow : mode.allowsFormula θ := allowsFormula_constantsVarsEquiv mode hσ
      have hθb : θ.Realize b := by
        let _ := sC
        have hr := BoundedFormula.realize_constantsVarsEquiv (L := L') (α := Fin k) (M := A)
          (φ := σ) (v := (default : Empty → A)) (xs := default)
        have hcomp : b ∘ toFin = Sum.elim (fun j : Fin k ↦ (L'.con j : A))
            (default : Empty → A) := by
          ext (j | e); exacts [rfl, Empty.elim e]
        dsimp only [θ]
        rw [Formula.realize_relabel, hcomp]
        exact hr.mpr hσC
      have hθa := hθ_imp θ hθ_allow hθb
      let _ := sD
      have hr := BoundedFormula.realize_constantsVarsEquiv (L := L') (α := Fin k) (M := A)
        (φ := σ) (v := (default : Empty → A)) (xs := default)
      have hcomp : a ∘ toFin = Sum.elim (fun j : Fin k ↦ (L'.con j : A))
          (default : Empty → A) := by
        ext (j | e); exacts [rfl, Empty.elim e]
      dsimp only [θ] at hθa
      rw [Formula.realize_relabel, hcomp] at hθa
      exact hr.mp hθa
    let toReduct : ∀ (f : @Language.Hom L'[[Fin k]] A A sC sD), A →[L'] A := fun f ↦
      { toFun := f
        map_fun' := fun {n} fn xs ↦ @Hom.map_fun L'[[Fin k]] A A sC sD f n (Sum.inl fn) xs
        map_rel' := fun {n} rel xs hxs ↦
          @Hom.map_rel L'[[Fin k]] A A sC sD f n (Sum.inl rel) xs hxs }
    cases mode with
    | hom =>
      obtain ⟨f⟩ := @IsSpecial.nonempty_hom_of_isPositiveExistential_sentence_imp
        L'[[Fin k]] A A sC sD hC hD rfl himp_sent
      refine ⟨toReduct f, fun h ↦ by simp [MorphMode.needsBack] at h,
        fun h ↦ by contradiction, funext fun j ↦ ?_⟩
      exact @Hom.map_constants L'[[Fin k]] A A sC sD f (Sum.inr j)
    | surjHom =>
      obtain ⟨f, hf⟩ := @IsSpecial.exists_surjective_hom_of_isPositive_sentence_imp
        L'[[Fin k]] A A sC sD hC hD rfl himp_sent
      refine ⟨toReduct f, fun _ ↦ hf, fun h ↦ by contradiction, funext fun j ↦ ?_⟩
      exact @Hom.map_constants L'[[Fin k]] A A sC sD f (Sum.inr j)
    | equiv =>
      obtain ⟨e⟩ := @IsSpecial.nonempty_equiv_of_sentence_imp
        L'[[Fin k]] A A sC sD hC hD rfl (fun σ h ↦ himp_sent σ trivial h)
      let eRed : A ≃[L'] A :=
        { toEquiv := @Equiv.toEquiv L'[[Fin k]] A A sC sD e
          map_fun' := fun {n} fn xs ↦
            @Equiv.map_fun L'[[Fin k]] A A sC sD e n (Sum.inl fn) xs
          map_rel' := fun {n} rel xs ↦
            @Equiv.map_rel L'[[Fin k]] A A sC sD e n (Sum.inl rel) xs }
      refine ⟨eRed.toHom, fun _ ↦ (@Equiv.toEquiv L'[[Fin k]] A A sC sD e).surjective,
        fun _ ↦ ⟨eRed, rfl⟩, funext fun j ↦ ?_⟩
      exact @Hom.map_constants L'[[Fin k]] A A sC sD
        (@Equiv.toHom L'[[Fin k]] A A sC sD e) (Sum.inr j)
  -- Step 4: Conclude all three preservation-definability equivalences on `A`.
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun ⟨ψ, hψ, hdef⟩ f a ha ↦
      (hdef _).mp (Formula.realize_hom_of_isPositiveExistential hψ f ((hdef _).mpr ha)),
      fun hpres ↦ hback .hom (hchar_core .hom fun b a hb hθ ↦ ?_)⟩
    obtain ⟨f, _, _, hfb⟩ := hsentence_imp .hom b a hθ
    exact hfb ▸ hpres f b hb
  · refine ⟨fun ⟨ψ, hψ, hdef⟩ f hf a ha ↦
      (hdef _).mp (Formula.realize_hom_of_isPositive_of_surjective hψ hf ((hdef _).mpr ha)),
      fun hpres ↦ hback .surjHom (hchar_core .surjHom fun b a hb hθ ↦ ?_)⟩
    obtain ⟨f, hf, _, hfb⟩ := hsentence_imp .surjHom b a hθ
    exact hfb ▸ hpres f (hf rfl) b hb
  · refine ⟨fun ⟨ψ, hdef⟩ f a ha ↦
      (hdef _).mp ((f.toElementaryEmbedding.map_formula ψ a).mpr ((hdef _).mpr ha)),
      fun hpres ↦ ?_⟩
    obtain ⟨ψ, -, hdef⟩ := hback .equiv (hchar_core .equiv fun b a hb hθ ↦ by
      obtain ⟨f, _, he, hfb⟩ := hsentence_imp .equiv b a hθ
      obtain ⟨e, rfl⟩ := he rfl
      exact hfb ▸ hpres e b hb)
    exact ⟨ψ, hdef⟩

/-- **Preservation-Definability Theorem in First-Order Reducts**: Every nonempty `L`-structure
`A` (in universe `w`) admits an elementary extension `e : A ↪ₑ[L] A*` (in universe `max u v w`)
such that for every language `L'`, every functional first-order reduct `R : FirstOrderReduct L L'`
on `A` (inducing `B = R.toStructure A hR` and `B* = R.toStructure A* hR*`), every arity `k : ℕ`,
and every `L`-formula `φ : L.Formula (Fin k)` defining `K` in `A` and `K*` in `A*`:
1. `K` is definable in `B` by a positive existential `L'`-formula iff `K*` is preserved by all
   `L'`-endomorphisms of `B*`;
2. `K` is definable in `B` by a positive `L'`-formula iff `K*` is preserved by all surjective
   `L'`-endomorphisms of `B*`;
3. `K` is definable in `B` by a first-order `L'`-formula iff `K*` is preserved by all
   `L'`-automorphisms of `B*`. -/
theorem exists_elementaryEmbedding_isSpecial_preservation_definability
    (L : Language.{u, v}) (A : Type w) [L.Structure A] [Nonempty A] :
    ∃ (AStar : Type (max u v w)) (_ : L.Structure AStar) (_ : A ↪ₑ[L] AStar),
      ∀ {L' : Language.{u', v'}} (R : FirstOrderReduct L L') (hR : R.IsFunctional A)
        {k : ℕ} (φ : L.Formula (Fin k)),
        let _ : L'.Structure A := R.toStructure A hR
        let _ : L'.Structure AStar := R.toStructure AStar
          (hR.of_elementaryEmbedding ‹A ↪ₑ[L] AStar›)
        let K : Set (Fin k → A) := { a | φ.Realize a }
        let KStar : Set (Fin k → AStar) := { a | φ.Realize a }
        ((∃ ψ : L'.Formula (Fin k), ψ.IsPositiveExistential ∧
            ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar →[L'] AStar, Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ψ.IsPositive ∧
            ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar →[L'] AStar, Function.Surjective f → Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar ≃[L'] AStar, Set.PreservedBy f KStar) := by
  classical
  have hdefTransfer : ∀ {AStar : Type (max u v w)} [L.Structure AStar] (e : A ↪ₑ[L] AStar)
      {L' : Language.{u', v'}} (R : FirstOrderReduct L L') (hR : R.IsFunctional A)
      {k : ℕ} (φ : L.Formula (Fin k)) (ψ : L'.Formula (Fin k)),
      let _ : L'.Structure A := R.toStructure A hR
      let _ : L'.Structure AStar := R.toStructure AStar (hR.of_elementaryEmbedding e)
      (∀ a : Fin k → A, ψ.Realize a ↔ φ.Realize a) ↔
        (∀ a : Fin k → AStar, ψ.Realize a ↔ φ.Realize a) := by
    intro AStar _ e L' R hR k φ ψ
    let σ : L.Sentence := (Formula.relabel Sum.inr ((R.translateFormula ψ).iff φ)).iAlls (Fin k)
    have hA_iff : (∀ a : Fin k → A, @Formula.Realize L' A (R.toStructure A hR) _ ψ a ↔
        φ.Realize a) ↔ A ⊨ σ := by
      simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
        Sum.elim_comp_inr, Formula.realize_iff, R.realize_translateFormula hR]
    have hStar_iff : (∀ a : Fin k → AStar,
        @Formula.Realize L' AStar (R.toStructure AStar (hR.of_elementaryEmbedding e)) _ ψ a ↔
          φ.Realize a) ↔ AStar ⊨ σ := by
      simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
        Sum.elim_comp_inr, Formula.realize_iff,
        R.realize_translateFormula (hR.of_elementaryEmbedding e)]
    exact (hA_iff.trans (e.elementarilyEquivalent.realize_sentence σ)).trans hStar_iff.symm
  have hLift : ∀ {AStar : Type (max u v w)} [L.Structure AStar] (e : A ↪ₑ[L] AStar)
      {L' : Language.{u', v'}} (R : FirstOrderReduct L L') (hR : R.IsFunctional A)
      {k : ℕ} (φ : L.Formula (Fin k)),
      let _ : L'.Structure A := R.toStructure A hR
      let _ : L'.Structure AStar := R.toStructure AStar (hR.of_elementaryEmbedding e)
      let K : Set (Fin k → A) := { a | φ.Realize a }
      let KStar : Set (Fin k → AStar) := { a | φ.Realize a }
      (((∃ ψ : L'.Formula (Fin k), ψ.IsPositiveExistential ∧
            ∀ a : Fin k → AStar, ψ.Realize a ↔ a ∈ KStar) ↔
          ∀ f : AStar →[L'] AStar, Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ψ.IsPositive ∧
            ∀ a : Fin k → AStar, ψ.Realize a ↔ a ∈ KStar) ↔
          ∀ f : AStar →[L'] AStar, Function.Surjective f → Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ∀ a : Fin k → AStar, ψ.Realize a ↔ a ∈ KStar) ↔
          ∀ f : AStar ≃[L'] AStar, Set.PreservedBy f KStar)) →
      (((∃ ψ : L'.Formula (Fin k), ψ.IsPositiveExistential ∧
            ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar →[L'] AStar, Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ψ.IsPositive ∧
            ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar →[L'] AStar, Function.Surjective f → Set.PreservedBy f KStar) ∧
        ((∃ ψ : L'.Formula (Fin k), ∀ a : Fin k → A, ψ.Realize a ↔ a ∈ K) ↔
          ∀ f : AStar ≃[L'] AStar, Set.PreservedBy f KStar)) := by
    intro AStar _ e L' R hR k φ
    dsimp only
    intro hStar
    refine ⟨?_, ?_, ?_⟩
    · refine Iff.trans ⟨fun ⟨ψ, hψ, hdef⟩ ↦ ⟨ψ, hψ, (hdefTransfer e R hR φ ψ).mp hdef⟩,
        fun ⟨ψ, hψ, hdef⟩ ↦ ⟨ψ, hψ, (hdefTransfer e R hR φ ψ).mpr hdef⟩⟩ hStar.1
    · refine Iff.trans ⟨fun ⟨ψ, hψ, hdef⟩ ↦ ⟨ψ, hψ, (hdefTransfer e R hR φ ψ).mp hdef⟩,
        fun ⟨ψ, hψ, hdef⟩ ↦ ⟨ψ, hψ, (hdefTransfer e R hR φ ψ).mpr hdef⟩⟩ hStar.2.1
    · refine Iff.trans ⟨fun ⟨ψ, hdef⟩ ↦ ⟨ψ, (hdefTransfer e R hR φ ψ).mp hdef⟩,
        fun ⟨ψ, hdef⟩ ↦ ⟨ψ, (hdefTransfer e R hR φ ψ).mpr hdef⟩⟩ hStar.2.2
  rcases finite_or_infinite A with _ | _
  · let AStar : Type (max u v w) := ULift.{max u v} A
    let sStar : L.Structure AStar := L.uliftStructure A
    let e : A ↪ₑ[L] AStar := (uliftStructureEquiv.{u, v, w, max u v} L A).toElementaryEmbedding
    have _ : Finite AStar := Finite.of_equiv A (Equiv.ulift.symm)
    have _ : Nonempty AStar := e.nonempty_iff.mpr inferInstance
    exact ⟨AStar, sStar, e, fun R hR k φ ↦
      hLift e R hR φ (preservation_definability_reduct_finite R (hR.of_elementaryEmbedding e) φ)⟩
  · obtain ⟨AStar, sStar, e, hspec⟩ := L.exists_elementaryEmbedding_isSpecial A
    have _ : Infinite AStar := hspec.infinite
    exact ⟨AStar, sStar, e, fun R hR k φ ↦
      hLift e R hR φ (hspec.preservation_definability_reduct R (hR.of_elementaryEmbedding e) φ)⟩

/-- Positive nontrivial witness for `Set.PreservedBy`: the equality diagonal on `Bool` is preserved
by `Bool.not`. -/
theorem preservedBy_not_diag_bool :
    Set.PreservedBy Bool.not ({ a : Fin 2 → Bool | a 0 = a 1 }) :=
  fun _ ha ↦ congrArg Bool.not ha

/-- Negative nontrivial witness for `Set.PreservedBy`: the singleton `{fun _ ↦ true}` on `Bool` is
not preserved by `Bool.not`. -/
theorem not_preservedBy_not_singleton_true_bool :
    ¬ Set.PreservedBy Bool.not ({ a : Fin 1 → Bool | a 0 = true }) := fun h ↦ by
  have hmem := h (fun _ ↦ true) rfl
  exact Bool.false_ne_true hmem

end PreservationDefinability

end FirstOrder.Language
