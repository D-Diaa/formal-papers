/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BousfieldClass

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ChromaticPeriodicity.Completion

/-!
# Shifted Self-Map Calculus and Unconditional Cofiber Chromatic-Type Shift

This module develops shifted self-map iteration, asymptotic equality, Bousfield equivalences,
chromatic acyclicity filtrations, and the unconditional cofiber chromatic-type shift theorem in
`CategoryTheory`, all proved unconditionally under standard Lean axioms, together with positive and
negative `[Nontrivial]` witnesses on `PeriodicVectorCat ℚ` and its binary product:

- `PaperLib.CategoryTheory.shiftedSelfMapIter` (additive and multiplicative laws),
  `PaperLib.CategoryTheory.IsNilpotentSelfMap`, and the equivalence relation
  `PaperLib.CategoryTheory.AreAsymptoticallyEqualSelfMaps` (refl, symm, trans, nilpotence
  invariance).
- `PaperLib.CategoryTheory.bousfieldEquivalence`,
  `PaperLib.CategoryTheory.chromaticAcyclicFiltration`, and the unconditional cofiber
  chromatic-type shift theorem `PaperLib.CategoryTheory.isChromaticType_cofiber_of_selfMap`.
- Positive and negative `[Nontrivial]` witnesses on `PeriodicVectorCat ℚ` and
  `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.

## Main definitions

* `PaperLib.CategoryTheory.shiftedSelfMapIter`: `r`-fold shifted iterate `X⟦r * d⟧ ⟶ X` of a
  degree-`d` self-map `f : X⟦d⟧ ⟶ X`.
* `PaperLib.CategoryTheory.IsNilpotentSelfMap`: predicate asserting that some positive shifted
  iterate `shiftedSelfMapIter f r` vanishes.
* `PaperLib.CategoryTheory.AreAsymptoticallyEqualSelfMaps`: equivalence relation identifying
  shifted self-maps whose positive iterates agree along `i * d₁ = j * d₂`.
* `PaperLib.CategoryTheory.bousfieldEquivalence`: morphism property of `E`-equivalences
  (`IsIso (E ◁ f)`).
* `PaperLib.CategoryTheory.chromaticAcyclicFiltration`: descending filtration
  `ℱ_K(n) = {X | ∀ m < n, tensorAcyclic (K m) X}`.

## Main results

* `PaperLib.CategoryTheory.shiftedSelfMapIter_one`,
  `PaperLib.CategoryTheory.shiftedSelfMapIter_add`,
  `PaperLib.CategoryTheory.shiftedSelfMapIter_eqToHom`,
  `PaperLib.CategoryTheory.shiftedSelfMapIter_mul`: unit, additive, reindexing, and multiplicative
  composition laws for shifted iterates.
* `PaperLib.CategoryTheory.isNilpotentSelfMap_zero`,
  `PaperLib.CategoryTheory.AreAsymptoticallyEqualSelfMaps.refl`,
  `PaperLib.CategoryTheory.AreAsymptoticallyEqualSelfMaps.symm`,
  `PaperLib.CategoryTheory.AreAsymptoticallyEqualSelfMaps.trans`,
  `PaperLib.CategoryTheory.IsNilpotentSelfMap.iff_of_areAsymptoticallyEqual`: equivalence
  relation laws and nilpotence invariance under asymptotic equality.
* `PaperLib.CategoryTheory.isIso_whiskerLeft_shiftedSelfMapIter`,
  `PaperLib.CategoryTheory.not_bousfieldEquivalence_of_whiskerLeft_iter_eq_zero`,
  `PaperLib.CategoryTheory.bousfieldEquivalence_iff_tensorAcyclic_cone`,
  `PaperLib.CategoryTheory.instIsTriangulatedChromaticAcyclicFiltration`,
  `PaperLib.CategoryTheory.chromaticAcyclicFiltration_cofiber_succ`,
  `PaperLib.CategoryTheory.isChromaticType_cofiber_of_selfMap`: Bousfield-equivalence permanence,
  triangulated filtration stages, and unconditional cofiber chromatic-type shift.
* `PaperLib.CategoryTheory.areAsymptoticallyEqualSelfMaps_neg_id_id_periodicVectorCat`,
  `PaperLib.CategoryTheory.not_areAsymptoticallyEqualSelfMaps_proj_periodicVectorCat`,
  `PaperLib.CategoryTheory.isChromaticType_cofiber_prod_periodicVectorCat`,
  `PaperLib.CategoryTheory.not_isNilpotentSelfMap_id_periodicVectorCat`: concrete positive and
  negative witnesses on `PeriodicVectorCat ℚ` and `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.

## References

* E. S. Devinatz, M. J. Hopkins, and J. H. Smith, *Nilpotence and stable homotopy theory I* (1988),
  Annals of Mathematics 128(2), 207-241, Section 1, doi:10.2307/1971440.
* M. J. Hopkins and J. H. Smith, *Nilpotence and stable homotopy theory II* (1998), Annals of
  Mathematics 148(1), 1-49, Sections 1 and 3, doi:10.2307/120991.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapter 10, doi:10.1007/3-540-27950-4.

## Tags

chromatic homotopy, shifted self-map, Bousfield equivalence, chromatic filtration, triangulated
category
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits MonoidalCategory Pretriangulated ZeroObject

section ShiftedSelfMapCalculus
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The `r`-fold shifted iterate `f^{(r)} : X⟦r * d⟧ ⟶ X` of a degree-`d` self-map
`f : X⟦d⟧ ⟶ X` in a `ℤ`-shifted category. -/
noncomputable def shiftedSelfMapIter {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) :
    ∀ r : ℕ, X⟦(r : ℤ) * d⟧ ⟶ X
  | 0 => eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (zero_mul d)) ≫ (shiftFunctorZero C ℤ).hom.app X
  | r + 1 =>
      (shiftFunctorAdd' C ((r : ℤ) * d) d (((r + 1 : ℕ) : ℤ) * d)
        (by push_cast; ring)).hom.app X ≫ (shiftedSelfMapIter f r)⟦d⟧' ≫ f

/-- The zeroth shifted iterate of `f : X⟦d⟧ ⟶ X` is the shift-by-zero structural isomorphism. -/
@[simp, grind =] lemma shiftedSelfMapIter_zero {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) :
    shiftedSelfMapIter f 0 =
      eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (zero_mul d)) ≫ (shiftFunctorZero C ℤ).hom.app X := by
  unfold shiftedSelfMapIter; rfl

/-- Successor recurrence for the shifted self-map iterate `shiftedSelfMapIter f (r + 1)`. -/
@[simp, grind =] lemma shiftedSelfMapIter_succ {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) (r : ℕ) :
    shiftedSelfMapIter f (r + 1) =
      (shiftFunctorAdd' C ((r : ℤ) * d) d (((r + 1 : ℕ) : ℤ) * d)
        (by push_cast; ring)).hom.app X ≫ (shiftedSelfMapIter f r)⟦d⟧' ≫ f := by
  conv_lhs => unfold shiftedSelfMapIter

private lemma shiftFunctorAdd'_hom_app_congr {a₁ a₂ b₁ b₂ c₁ c₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (h₁ : a₁ + b₁ = c₁) (h₂ : a₂ + b₂ = c₂) (X : C) :
    (shiftFunctorAdd' C a₁ b₁ c₁ h₁).hom.app X =
      eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) hc) ≫
        (shiftFunctorAdd' C a₂ b₂ c₂ h₂).hom.app X ≫ eqToHom (by rw [ha, hb]) := by
  subst ha; subst hb; subst hc; simp

private lemma eqToHom_shift_map {X Y : C} {a b : ℤ} (h : a = b) (g : X ⟶ Y) :
    eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) h) ≫ g⟦b⟧' =
      g⟦a⟧' ≫ eqToHom (congrArg (fun k : ℤ ↦ Y⟦k⟧) h) := by subst h; simp

private lemma shift_map_eqToHom {X : C} {a b c : ℤ} (h : a = b) :
    (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) h))⟦c⟧' = eqToHom (by rw [h]) := by subst h; simp

private lemma shiftedSelfMapIter_congr_nat {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) {r₁ r₂ : ℕ}
    (h : r₁ = r₂) :
    eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (congrArg (fun t : ℕ ↦ (t : ℤ) * d) h.symm)) ≫
      shiftedSelfMapIter f r₁ = shiftedSelfMapIter f r₂ := by subst h; simp

/-- The first shifted iterate of `f : X⟦d⟧ ⟶ X` agrees with `f` up to `1 * d = d`. -/
theorem shiftedSelfMapIter_one {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) :
    shiftedSelfMapIter f 1 = eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (one_mul d)) ≫ f := by
  rw [shiftedSelfMapIter_succ, shiftedSelfMapIter_zero,
    shiftFunctorAdd'_hom_app_congr (a₂ := 0) (b₂ := d) (c₂ := d)
      (by simp) rfl (by simp) (by push_cast; ring) (zero_add d) X,
    shiftFunctorAdd'_zero_add_hom_app d X, Functor.map_comp, assoc, assoc, assoc]
  have hcancel : eqToHom (congrArg (fun k : ℤ ↦ (X⟦k⟧)⟦d⟧)
        (by simp : (0 : ℤ) = ((0 : ℕ) : ℤ) * d)) ≫
      (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (zero_mul d)))⟦d⟧' = 𝟙 _ := by
    rw [shift_map_eqToHom (by simp : ((0 : ℕ) : ℤ) * d = 0), eqToHom_trans, eqToHom_refl]
  rw [reassoc_of% hcancel, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    _root_.CategoryTheory.Functor.map_id, id_comp]

/-- Additive composition law for shifted self-map iterates `f^{(r + s)}`. -/
theorem shiftedSelfMapIter_add {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) (r s : ℕ) :
    shiftedSelfMapIter f (r + s) =
      (shiftFunctorAdd' C ((r : ℤ) * d) ((s : ℤ) * d) (((r + s : ℕ) : ℤ) * d)
        (by push_cast; ring)).hom.app X ≫
        (shiftedSelfMapIter f r)⟦(s : ℤ) * d⟧' ≫ shiftedSelfMapIter f s := by
  induction s with
  | zero =>
    rw [shiftedSelfMapIter_zero, shiftFunctorAdd'_hom_app_congr
      (a₂ := (r : ℤ) * d) (b₂ := 0) (c₂ := (r : ℤ) * d)
      rfl (by simp) (by simp) (by push_cast; ring) (add_zero _) X,
      shiftFunctorAdd'_add_zero_hom_app ((r : ℤ) * d) X]
    simp only [assoc]
    have hnat : eqToHom (congrArg (fun k : ℤ ↦ (X⟦(r : ℤ) * d⟧)⟦k⟧) (zero_mul d).symm) ≫
        (shiftedSelfMapIter f r)⟦((0 : ℕ) : ℤ) * d⟧' ≫
        eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (zero_mul d)) =
          (shiftedSelfMapIter f r)⟦(0 : ℤ)⟧' := by
      rw [← assoc, eqToHom_shift_map (a := 0) (b := ((0 : ℕ) : ℤ) * d) (zero_mul d).symm,
        assoc, eqToHom_trans, eqToHom_refl, comp_id]
    rw [reassoc_of% hnat]
    have h0 := (shiftFunctorZero C ℤ).hom.naturality (shiftedSelfMapIter f r)
    dsimp only [Functor.id_obj, Functor.id_map] at h0
    rw [h0, Iso.inv_hom_id_app_assoc]; simp
  | succ s ih =>
    rw [show shiftedSelfMapIter f (r + (s + 1)) = shiftedSelfMapIter f ((r + s) + 1) from rfl,
      shiftedSelfMapIter_succ, ih, Functor.map_comp, Functor.map_comp, shiftedSelfMapIter_succ]
    simp only [← assoc]
    rw [shiftFunctorAdd'_assoc_hom_app ((r : ℤ) * d) ((s : ℤ) * d) d
      (((r + s : ℕ) : ℤ) * d) (((s + 1 : ℕ) : ℤ) * d) (((r + s + 1 : ℕ) : ℤ) * d)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) X]
    simp only [assoc]; congr 1
    have hnat := (shiftFunctorAdd' C ((s : ℤ) * d) d (((s + 1 : ℕ) : ℤ) * d)
      (by push_cast; ring)).hom.naturality (shiftedSelfMapIter f r)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← assoc _ ((shiftedSelfMapIter f r)⟦(s : ℤ) * d⟧'⟦d⟧'), ← hnat, assoc]

/-- Compatibility of `shiftedSelfMapIter` with `eqToHom` reindexing of the shift degree. -/
theorem shiftedSelfMapIter_eqToHom {X : C} {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    {f₁ : X⟦d₁⟧ ⟶ X} {f₂ : X⟦d₂⟧ ⟶ X}
    (hf : eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) hd.symm) ≫ f₁ = f₂) (r : ℕ) :
    eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (congrArg ((r : ℤ) * ·) hd.symm)) ≫
      shiftedSelfMapIter f₁ r = shiftedSelfMapIter f₂ r := by
  subst hd; have h12 : f₁ = f₂ := by simpa using hf
  subst h12; simp

/-- Multiplicative nesting law `(f^{(m)})^{(n)} = f^{(n * m)}` up to shift reindexing. -/
theorem shiftedSelfMapIter_mul {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) (m n : ℕ) :
    eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
      (by push_cast; ring : ((n * m : ℕ) : ℤ) * d = (n : ℤ) * ((m : ℤ) * d))) ≫
      shiftedSelfMapIter (shiftedSelfMapIter f m) n = shiftedSelfMapIter f (n * m) := by
  induction n with
  | zero =>
    rw [← shiftedSelfMapIter_congr_nat f (Nat.zero_mul m).symm, shiftedSelfMapIter_zero,
      shiftedSelfMapIter_zero, ← assoc, ← assoc, eqToHom_trans, eqToHom_trans]
  | succ n ih =>
    rw [shiftedSelfMapIter_succ, ← shiftedSelfMapIter_congr_nat f (Nat.succ_mul n m).symm,
      shiftedSelfMapIter_add f (n * m) m, shiftFunctorAdd'_hom_app_congr
      (a₁ := (n : ℤ) * ((m : ℤ) * d)) (b₁ := (m : ℤ) * d)
      (c₁ := ((n + 1 : ℕ) : ℤ) * ((m : ℤ) * d))
      (a₂ := ((n * m : ℕ) : ℤ) * d) (b₂ := (m : ℤ) * d) (c₂ := (((n * m + m : ℕ) : ℤ) * d))
      (by push_cast; ring) rfl (by push_cast; ring)
      (by push_cast; ring) (by push_cast; ring) X]
    simp only [← assoc, eqToHom_trans]
    simp only [assoc]
    congr 1; congr 1
    rw [← assoc (eqToHom _)]
    congr 1
    rw [← ih, Functor.map_comp, shift_map_eqToHom (by push_cast; ring)]

/-- Nilpotence of a degree-`d` self-map `f : X⟦d⟧ ⟶ X`: some positive iterate `f^{(r)}`
vanishes. -/
def IsNilpotentSelfMap [HasZeroMorphisms C] {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) : Prop :=
  ∃ r : ℕ, 0 < r ∧ shiftedSelfMapIter f r = 0

/-- Characterization of `IsNilpotentSelfMap`: some positive shifted iterate vanishes. -/
@[grind =] lemma isNilpotentSelfMap_iff [HasZeroMorphisms C] {X : C} {d : ℤ}
    (f : X⟦d⟧ ⟶ X) : IsNilpotentSelfMap f ↔ ∃ r : ℕ, 0 < r ∧ shiftedSelfMapIter f r = 0 := Iff.rfl

/-- Every zero self-map is nilpotent. -/
theorem isNilpotentSelfMap_zero [HasZeroMorphisms C] (X : C) (d : ℤ) :
    IsNilpotentSelfMap (0 : X⟦d⟧ ⟶ X) :=
  ⟨1, Nat.zero_lt_one, by rw [shiftedSelfMapIter_one, comp_zero]⟩

/-- Asymptotic equality of shifted self-maps `v₁ : X⟦d₁⟧ ⟶ X` and `v₂ : X⟦d₂⟧ ⟶ X`:
some positive iterates `v₁^{(i)}` and `v₂^{(j)}` agree along `i * d₁ = j * d₂`. -/
def AreAsymptoticallyEqualSelfMaps {X : C} {d₁ d₂ : ℤ} (v₁ : X⟦d₁⟧ ⟶ X) (v₂ : X⟦d₂⟧ ⟶ X) : Prop :=
  ∃ (i j : ℕ) (hij : (i : ℤ) * d₁ = (j : ℤ) * d₂), 0 < i ∧ 0 < j ∧
    eqToHom (congrArg (fun q : ℤ ↦ X⟦q⟧) hij.symm) ≫ shiftedSelfMapIter v₁ i =
      shiftedSelfMapIter v₂ j

/-- Characterization of `AreAsymptoticallyEqualSelfMaps` in terms of equal positive shifted
iterates. -/
@[grind =] lemma areAsymptoticallyEqualSelfMaps_iff {X : C} {d₁ d₂ : ℤ} (v₁ : X⟦d₁⟧ ⟶ X)
    (v₂ : X⟦d₂⟧ ⟶ X) :
    AreAsymptoticallyEqualSelfMaps v₁ v₂ ↔
      ∃ (i j : ℕ) (hij : (i : ℤ) * d₁ = (j : ℤ) * d₂), 0 < i ∧ 0 < j ∧
        eqToHom (congrArg (fun q : ℤ ↦ X⟦q⟧) hij.symm) ≫ shiftedSelfMapIter v₁ i =
          shiftedSelfMapIter v₂ j := Iff.rfl

/-- Reflexivity of `AreAsymptoticallyEqualSelfMaps`. -/
theorem AreAsymptoticallyEqualSelfMaps.refl {X : C} {d : ℤ} (v : X⟦d⟧ ⟶ X) :
    AreAsymptoticallyEqualSelfMaps v v :=
  ⟨1, 1, rfl, Nat.zero_lt_one, Nat.zero_lt_one, by simp⟩

/-- Symmetry of `AreAsymptoticallyEqualSelfMaps`. -/
theorem AreAsymptoticallyEqualSelfMaps.symm {X : C} {d₁ d₂ : ℤ} {v₁ : X⟦d₁⟧ ⟶ X} {v₂ : X⟦d₂⟧ ⟶ X}
    (h : AreAsymptoticallyEqualSelfMaps v₁ v₂) : AreAsymptoticallyEqualSelfMaps v₂ v₁ := by
  obtain ⟨i, j, hij, hi, hj, heq⟩ := h
  exact ⟨j, i, hij.symm, hj, hi, by rw [← heq, ← assoc, eqToHom_trans, eqToHom_refl, id_comp]⟩

/-- Transitivity of `AreAsymptoticallyEqualSelfMaps`. -/
theorem AreAsymptoticallyEqualSelfMaps.trans {X : C} {d₁ d₂ d₃ : ℤ} {v₁ : X⟦d₁⟧ ⟶ X}
    {v₂ : X⟦d₂⟧ ⟶ X} {v₃ : X⟦d₃⟧ ⟶ X} (h₁₂ : AreAsymptoticallyEqualSelfMaps v₁ v₂)
    (h₂₃ : AreAsymptoticallyEqualSelfMaps v₂ v₃) : AreAsymptoticallyEqualSelfMaps v₁ v₃ := by
  obtain ⟨i₁, j₁, hij₁, hi₁, hj₁, heq₁⟩ := h₁₂
  obtain ⟨i₂, j₂, hij₂, hi₂, hj₂, heq₂⟩ := h₂₃
  -- Step 1: Align common shift degree `(i₂ * i₁) * d₁ = (j₁ * j₂) * d₃`.
  have hdeg : ((i₂ * i₁ : ℕ) : ℤ) * d₁ = ((j₁ * j₂ : ℕ) : ℤ) * d₃ := by
    push_cast
    calc (i₂ : ℤ) * (i₁ : ℤ) * d₁ = (i₂ : ℤ) * ((i₁ : ℤ) * d₁) := by ring
      _ = (i₂ : ℤ) * ((j₁ : ℤ) * d₂) := by rw [hij₁]
      _ = (j₁ : ℤ) * ((i₂ : ℤ) * d₂) := by ring
      _ = (j₁ : ℤ) * ((j₂ : ℤ) * d₃) := by rw [hij₂]
      _ = (j₁ : ℤ) * (j₂ : ℤ) * d₃ := by ring
  refine ⟨i₂ * i₁, j₁ * j₂, hdeg, Nat.mul_pos hi₂ hi₁, Nat.mul_pos hj₁ hj₂, ?_⟩
  -- Step 2: Chain nested iterates via `shiftedSelfMapIter_eqToHom` and `shiftedSelfMapIter_mul`.
  have hA := shiftedSelfMapIter_eqToHom hij₁ heq₁ i₂
  have hB := shiftedSelfMapIter_eqToHom hij₂ heq₂ j₁
  rw [← shiftedSelfMapIter_mul v₁ i₁ i₂, ← shiftedSelfMapIter_mul v₃ j₂ j₁]
  have hmid := shiftedSelfMapIter_congr_nat v₂ (Nat.mul_comm i₂ j₁)
  calc eqToHom (congrArg (fun q : ℤ ↦ X⟦q⟧) hdeg.symm) ≫
        eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (by push_cast; ring)) ≫
        shiftedSelfMapIter (shiftedSelfMapIter v₁ i₁) i₂
      = eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
          (by push_cast; rw [mul_assoc, ← hij₂]; ring)) ≫
        (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (congrArg ((i₂ : ℤ) * ·) hij₁.symm)) ≫
          shiftedSelfMapIter (shiftedSelfMapIter v₁ i₁) i₂) := by
        simp only [← assoc, eqToHom_trans]
    _ = eqToHom _ ≫ shiftedSelfMapIter (shiftedSelfMapIter v₂ j₁) i₂ := by rw [hA]
    _ = eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
          (by push_cast; rw [mul_assoc, ← hij₂]; ring)) ≫
        (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
          (congrArg (fun t : ℕ ↦ (t : ℤ) * d₂) (Nat.mul_comm i₂ j₁).symm)) ≫
          (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
            (by push_cast; ring : ((i₂ * j₁ : ℕ) : ℤ) * d₂ = (i₂ : ℤ) * ((j₁ : ℤ) * d₂))) ≫
            shiftedSelfMapIter (shiftedSelfMapIter v₂ j₁) i₂)) := by
        simp only [← assoc, eqToHom_trans]
    _ = eqToHom _ ≫ shiftedSelfMapIter v₂ (j₁ * i₂) := by
        rw [shiftedSelfMapIter_mul v₂ j₁ i₂, hmid]
    _ = eqToHom _ ≫ (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
          (by push_cast; ring : ((j₁ * i₂ : ℕ) : ℤ) * d₂ = (j₁ : ℤ) * ((i₂ : ℤ) * d₂))) ≫
          shiftedSelfMapIter (shiftedSelfMapIter v₂ i₂) j₁) := by
        rw [shiftedSelfMapIter_mul v₂ i₂ j₁]
    _ = eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧)
          (by push_cast; ring : ((j₁ * j₂ : ℕ) : ℤ) * d₃ = (j₁ : ℤ) * ((j₂ : ℤ) * d₃))) ≫
        (eqToHom (congrArg (fun k : ℤ ↦ X⟦k⟧) (congrArg ((j₁ : ℤ) * ·) hij₂.symm)) ≫
          shiftedSelfMapIter (shiftedSelfMapIter v₂ i₂) j₁) := by
        simp only [← assoc, eqToHom_trans]
    _ = eqToHom _ ≫ shiftedSelfMapIter (shiftedSelfMapIter v₃ j₂) j₁ := by rw [hB]

private lemma shiftedSelfMapIter_eq_zero_of_eq_zero [Preadditive C]
    {X : C} {d : ℤ} {f : X⟦d⟧ ⟶ X} (hf : f = 0) :
    ∀ {k : ℕ}, 0 < k → shiftedSelfMapIter f k = 0
  | 0, hk => absurd hk (lt_irrefl 0)
  | _ + 1, _ => by rw [shiftedSelfMapIter_succ, hf, comp_zero, comp_zero]

private lemma isNilpotentSelfMap_of_areAsymptoticallyEqual [Preadditive C]
    {X : C} {a b : ℤ} {u : X⟦a⟧ ⟶ X} {w : X⟦b⟧ ⟶ X}
    (huw : AreAsymptoticallyEqualSelfMaps u w) (hu : IsNilpotentSelfMap u) :
    IsNilpotentSelfMap w := by
  obtain ⟨i, j, hij, hi, hj, heq⟩ := huw
  obtain ⟨r, hr, hru⟩ := hu
  refine ⟨r * j, Nat.mul_pos hr hj, ?_⟩
  rw [← shiftedSelfMapIter_mul w j r, ← shiftedSelfMapIter_eqToHom hij heq r,
    ← assoc, eqToHom_trans]
  have hri0 : shiftedSelfMapIter u (r * i) = 0 := by
    rw [← shiftedSelfMapIter_congr_nat u (Nat.mul_comm r i).symm,
      ← shiftedSelfMapIter_mul u r i, shiftedSelfMapIter_eq_zero_of_eq_zero hru hi,
      comp_zero, comp_zero]
  have hp : X⟦(r : ℤ) * ((i : ℤ) * a)⟧ = X⟦((r * i : ℕ) : ℤ) * a⟧ :=
    congrArg (fun k : ℤ ↦ X⟦k⟧) (by push_cast; ring)
  have h0 : shiftedSelfMapIter (shiftedSelfMapIter u i) r = 0 := by
    calc shiftedSelfMapIter (shiftedSelfMapIter u i) r
        = eqToHom hp ≫ eqToHom hp.symm ≫ shiftedSelfMapIter (shiftedSelfMapIter u i) r := by
          rw [← assoc, eqToHom_trans, eqToHom_refl, id_comp]
      _ = eqToHom hp ≫ shiftedSelfMapIter u (r * i) := by rw [shiftedSelfMapIter_mul u i r]
      _ = 0 := by rw [hri0, comp_zero]
  rw [h0, comp_zero]

/-- Asymptotically equal self-maps are simultaneously nilpotent or non-nilpotent. -/
theorem IsNilpotentSelfMap.iff_of_areAsymptoticallyEqual [Preadditive C]
    {X : C} {d₁ d₂ : ℤ} {v₁ : X⟦d₁⟧ ⟶ X} {v₂ : X⟦d₂⟧ ⟶ X}
    (h : AreAsymptoticallyEqualSelfMaps v₁ v₂) :
    IsNilpotentSelfMap v₁ ↔ IsNilpotentSelfMap v₂ :=
  ⟨isNilpotentSelfMap_of_areAsymptoticallyEqual h,
    isNilpotentSelfMap_of_areAsymptoticallyEqual h.symm⟩
end ShiftedSelfMapCalculus

section BousfieldEquivalenceAndCofiberShift
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphism property of `E`-equivalences `f : X ⟶ Y`: `E ◁ f` is an isomorphism. -/
def bousfieldEquivalence (E : C) : MorphismProperty C :=
  (MorphismProperty.isomorphisms C).inverseImage (tensorLeft E)

/-- Definitional unfolding of `bousfieldEquivalence E` as the inverse image of isomorphisms under
`tensorLeft E`. -/
theorem bousfieldEquivalence_def (E : C) :
    bousfieldEquivalence E = (MorphismProperty.isomorphisms C).inverseImage (tensorLeft E) := by
  unfold bousfieldEquivalence; rfl

/-- A morphism `f` is an `E`-equivalence iff `E ◁ f` is an isomorphism. -/
@[simp, grind =] lemma bousfieldEquivalence_iff (E : C) {X Y : C} (f : X ⟶ Y) :
    bousfieldEquivalence E f ↔ IsIso (E ◁ f) := Iff.rfl

/-- Every shifted iterate of an `E`-equivalence remains an `E`-equivalence when `tensorLeft E`
commutes with `ℤ`-shifts. -/
theorem isIso_whiskerLeft_shiftedSelfMapIter [HasShift C ℤ] (E : C) [(tensorLeft E).CommShift ℤ]
    {X : C} {d : ℤ} (f : X⟦d⟧ ⟶ X) (hf : bousfieldEquivalence E f) :
    ∀ r : ℕ, IsIso (E ◁ shiftedSelfMapIter f r)
  | 0 => by rw [shiftedSelfMapIter_zero]; exact inferInstanceAs (IsIso ((tensorLeft E).map _))
  | r + 1 => by
    rw [shiftedSelfMapIter_succ, whiskerLeft_comp, whiskerLeft_comp]
    have : IsIso (E ◁ (shiftFunctorAdd' C ((r : ℤ) * d) d (((r + 1 : ℕ) : ℤ) * d)
        (by push_cast; ring)).hom.app X) := inferInstanceAs (IsIso ((tensorLeft E).map _))
    have : IsIso (E ◁ shiftedSelfMapIter f r) := isIso_whiskerLeft_shiftedSelfMapIter E f hf r
    have hcomm : E ◁ (shiftedSelfMapIter f r)⟦d⟧' =
        ((tensorLeft E).commShiftIso d).hom.app _ ≫ (E ◁ shiftedSelfMapIter f r)⟦d⟧' ≫
          ((tensorLeft E).commShiftIso d).inv.app _ := by
      simpa using ((tensorLeft E).commShiftIso_hom_naturality (shiftedSelfMapIter f r) d =≫
        ((tensorLeft E).commShiftIso d).inv.app _)
    have : IsIso (E ◁ (shiftedSelfMapIter f r)⟦d⟧') := by
      rw [hcomm]
      have : IsIso ((E ◁ shiftedSelfMapIter f r)⟦d⟧') :=
        inferInstanceAs (IsIso ((shiftFunctor C d).map (E ◁ shiftedSelfMapIter f r)))
      exact IsIso.comp_isIso
    have : IsIso (E ◁ f) := hf
    exact IsIso.comp_isIso

/-- If `E ◁ shiftedSelfMapIter v r = 0` on a non-`E`-acyclic object `X`, then `v` is not an
`E`-equivalence. -/
theorem not_bousfieldEquivalence_of_whiskerLeft_iter_eq_zero [HasZeroMorphisms C] [HasShift C ℤ]
    (E : C) [(tensorLeft E).CommShift ℤ] {X : C} {d : ℤ} {v : X⟦d⟧ ⟶ X} {r : ℕ}
    (hX : ¬ tensorAcyclic E X) (hr : E ◁ shiftedSelfMapIter v r = 0) :
    ¬ bousfieldEquivalence E v := by
  intro hvIso
  have : IsIso (E ◁ shiftedSelfMapIter v r) := isIso_whiskerLeft_shiftedSelfMapIter E v hvIso r
  apply hX; rw [tensorAcyclic_iff, IsZero.iff_id_eq_zero]
  exact (IsIso.inv_hom_id (E ◁ shiftedSelfMapIter v r)).symm.trans
    ((congrArg (inv (E ◁ shiftedSelfMapIter v r) ≫ ·) hr).trans comp_zero)

/-- Descending chromatic acyclicity filtration `ℱ_K(n) = {X | ∀ m < n, tensorAcyclic (K m) X}`. -/
def chromaticAcyclicFiltration (K : ℕ → C) : ℕ → ObjectProperty C :=
  fun n X ↦ ∀ m : ℕ, m < n → tensorAcyclic (K m) X

/-- Definitional unfolding of `chromaticAcyclicFiltration K n`. -/
theorem chromaticAcyclicFiltration_def (K : ℕ → C) (n : ℕ) :
    chromaticAcyclicFiltration K n = fun X ↦ ∀ m : ℕ, m < n → tensorAcyclic (K m) X := by
  unfold chromaticAcyclicFiltration; rfl

/-- Membership in `chromaticAcyclicFiltration K n`: `X` is `K m`-acyclic for all `m < n`. -/
@[grind =] lemma chromaticAcyclicFiltration_iff (K : ℕ → C) (n : ℕ) (X : C) :
    chromaticAcyclicFiltration K n X ↔ ∀ m : ℕ, m < n → tensorAcyclic (K m) X := Iff.rfl

/-- The zeroth stage of `chromaticAcyclicFiltration K` contains every object. -/
@[simp, grind =] lemma chromaticAcyclicFiltration_zero (K : ℕ → C) :
    chromaticAcyclicFiltration K 0 = ⊤ := by ext X; simp [chromaticAcyclicFiltration_iff]

/-- `chromaticAcyclicFiltration K` is antitone in `n : ℕ`. -/
theorem chromaticAcyclicFiltration_antitone (K : ℕ → C) :
    Antitone (chromaticAcyclicFiltration K) :=
  fun _ _ hle _ hX m hm ↦ hX m (lt_of_lt_of_le hm hle)

variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a distinguished triangle `X ⟶[f] Y ⟶[g] Z ⟶[w] X⟦1⟧`, `f` is an `E`-equivalence iff
its cofiber `Z` is `E`-acyclic. -/
theorem bousfieldEquivalence_iff_tensorAcyclic_cone (E : C) [(tensorLeft E).CommShift ℤ]
    [(tensorLeft E).IsTriangulated] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g w ∈ distTriang C) :
    bousfieldEquivalence E f ↔ tensorAcyclic E Z :=
  (Triangle.isZero₃_iff_isIso₁ _ ((tensorLeft E).map_distinguished _ hT)).symm

/-- Each stage `chromaticAcyclicFiltration K n` is a triangulated subcategory. -/
instance instIsTriangulatedChromaticAcyclicFiltration (K : ℕ → C)
    [∀ m : ℕ, (tensorLeft (K m)).CommShift ℤ] [∀ m : ℕ, (tensorLeft (K m)).IsTriangulated]
    (n : ℕ) : (chromaticAcyclicFiltration K n).IsTriangulated := by
  have heq : chromaticAcyclicFiltration K n = ⨅ m : Fin n, tensorAcyclic (K m.1) := by
    ext X; simp only [chromaticAcyclicFiltration_iff, iInf_apply, iInf_Prop_eq]
    exact ⟨fun h m ↦ h m.1 m.2, fun h m hm ↦ h ⟨m, hm⟩⟩
  rw [heq]
  have (m : Fin n) : (tensorAcyclic (K m.1)).IsTriangulated := inferInstance
  exact
    { exists_zero := ⟨0, isZero_zero C, by
        simp only [iInf_apply, iInf_Prop_eq]; exact fun m ↦ (tensorAcyclic (K m.1)).prop_zero⟩
      isStableUnderShiftBy := fun d ↦
        { le_shift := fun X hX ↦ by
            rw [ObjectProperty.prop_shift_iff]; simp only [iInf_apply, iInf_Prop_eq] at hX ⊢
            exact fun m ↦ (tensorAcyclic (K m.1)).le_shift d X (hX m) }
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
        simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
        exact fun m ↦ (tensorAcyclic (K m.1)).ext_of_isTriangulatedClosed₂ T hT (h₁ m) (h₃ m) }

/-- **Unconditional chromatic filtration shift on cofibers**: if `X` lies in stage `n` and
`v : X⟦d⟧ ⟶ X` is a `K n`-equivalence, then its cofiber `Z` lies in stage `n + 1`. -/
theorem chromaticAcyclicFiltration_cofiber_succ (K : ℕ → C)
    [∀ m : ℕ, (tensorLeft (K m)).CommShift ℤ] [∀ m : ℕ, (tensorLeft (K m)).IsTriangulated]
    {n : ℕ} {X Z : C} {d : ℤ} {v : X⟦d⟧ ⟶ X} {g : X ⟶ Z} {w : Z ⟶ (X⟦d⟧)⟦(1 : ℤ)⟧}
    (hX : chromaticAcyclicFiltration K n X) (hv : bousfieldEquivalence (K n) v)
    (hT : Triangle.mk v g w ∈ distTriang C) :
    chromaticAcyclicFiltration K (n + 1) Z := fun m hm ↦ by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
  · exact (tensorAcyclic (K m)).ext_of_isTriangulatedClosed₃ (Triangle.mk v g w) hT
      ((tensorAcyclic (K m)).le_shift d X (hX m hlt)) (hX m hlt)
  · exact (bousfieldEquivalence_iff_tensorAcyclic_cone (K m) hT).1 hv

/-- **Unconditional cofiber chromatic-type shift theorem**: along `ℱ k = P ⊓
chromaticAcyclicFiltration K k` (with `P` triangulated and isomorphism-closed), if `X ∈ ℱ n`,
`v : X⟦d⟧ ⟶ X` is a `K n`-equivalence that is `K (n + 1)`-nilpotent, and `X` is not
`K (n + 1)`-acyclic, then the cofiber `Z` of `v` has exact chromatic type `n + 1`. -/
theorem isChromaticType_cofiber_of_selfMap (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (K : ℕ → C) [∀ m : ℕ, (tensorLeft (K m)).CommShift ℤ]
    [∀ m : ℕ, (tensorLeft (K m)).IsTriangulated]
    {n : ℕ} {X Z : C} {d : ℤ} {v : X⟦d⟧ ⟶ X} {g : X ⟶ Z} {w : Z ⟶ (X⟦d⟧)⟦(1 : ℤ)⟧}
    (hPX : P X) (hXn : chromaticAcyclicFiltration K n X) (hv : bousfieldEquivalence (K n) v)
    (hXn1 : ¬ tensorAcyclic (K (n + 1)) X)
    (hnil : ∃ r : ℕ, K (n + 1) ◁ shiftedSelfMapIter v r = 0)
    (hT : Triangle.mk v g w ∈ distTriang C) :
    IsChromaticType (fun k ↦ P ⊓ chromaticAcyclicFiltration K k) (n + 1) Z := by
  have hPZ : P Z := P.ext_of_isTriangulatedClosed₃ (Triangle.mk v g w) hT (P.le_shift d X hPX) hPX
  refine ⟨⟨hPZ, chromaticAcyclicFiltration_cofiber_succ K hXn hv hT⟩, fun ⟨_, hZn2⟩ ↦ ?_⟩
  have hvEq : bousfieldEquivalence (K (n + 1)) v :=
    (bousfieldEquivalence_iff_tensorAcyclic_cone (K (n + 1)) hT).2
      (hZn2 (n + 1) (Nat.lt_succ_self (n + 1)))
  obtain ⟨r, hr⟩ := hnil
  exact not_bousfieldEquivalence_of_whiskerLeft_iter_eq_zero (K (n + 1)) hXn1 hr hvEq
end BousfieldEquivalenceAndCofiberShift

section SelfMapAndCofiberWitnesses
private def endoIter {C : Type*} [Category* C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | r + 1 => endoIter f r ≫ f

private lemma endoIter_id {C : Type*} [Category* C] (X : C) :
    ∀ k : ℕ, endoIter (𝟙 X) k = 𝟙 X
  | 0 => rfl
  | k + 1 => by simp [endoIter, endoIter_id X k]

private lemma shiftedSelfMapIter_periodicVectorCat {K : Type} [Field K]
    {X : PeriodicVectorCat K} (d : ℤ) (f : X ⟶ X) :
    ∀ r : ℕ, shiftedSelfMapIter (d := d) (f : X⟦d⟧ ⟶ X) r = endoIter f r
  | 0 => by simp [shiftedSelfMapIter_zero, endoIter]
  | r + 1 => by
    rw [shiftedSelfMapIter_succ, shiftedSelfMapIter_periodicVectorCat d f r]
    change (𝟙 X) ≫ endoIter f r ≫ f = endoIter f r ≫ f
    rw [id_comp]

private lemma endoIter_idem {C : Type*} [Category* C] {X : C} {p : X ⟶ X} (hp : p ≫ p = p) :
    ∀ {k : ℕ}, 0 < k → endoIter p k = p
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => id_comp p
  | k + 2, _ => by
    change endoIter p (k + 1) ≫ p = p
    rw [endoIter_idem hp (Nat.succ_pos k), hp]

/-- Positive `[Nontrivial]` witness for `AreAsymptoticallyEqualSelfMaps`: on
`PeriodicVectorCat ℚ`, `-𝟙` and `𝟙` are distinct yet agree on their second iterates. -/
theorem areAsymptoticallyEqualSelfMaps_neg_id_id_periodicVectorCat :
    let X := 𝟙_ (PeriodicVectorCat ℚ)
    let v₁ : X⟦(2 : ℤ)⟧ ⟶ X := -𝟙 X
    let v₂ : X⟦(2 : ℤ)⟧ ⟶ X := 𝟙 X
    v₁ ≠ v₂ ∧ AreAsymptoticallyEqualSelfMaps v₁ v₂ := by
  dsimp only
  refine ⟨fun h ↦ ?_, 2, 2, rfl, by omega, by omega, ?_⟩
  · have h2 : (2 : ℕ) • 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) = 0 := by
      rw [two_nsmul]
      calc 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) + 𝟙 (𝟙_ (PeriodicVectorCat ℚ))
          = 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) + -𝟙 (𝟙_ (PeriodicVectorCat ℚ)) := by rw [h]
        _ = 0 := add_neg_cancel _
    exact PeriodicVectorCat.not_isZero_unit ℚ <|
      isZero_of_isIso_nsmul_of_pow_nsmul_id_eq_zero (ℓ := 2) (r := 1)
        (isIso_nsmul_id_periodicVectorCat_of_ne_zero ℚ (by norm_num) _) (by simpa using h2)
  · rw [eqToHom_refl, id_comp, shiftedSelfMapIter_periodicVectorCat,
      shiftedSelfMapIter_periodicVectorCat]
    simp [endoIter]

/-- Negative `[Nontrivial]` witness for `AreAsymptoticallyEqualSelfMaps`: on
`𝟙_ ⊞ 𝟙_` in `PeriodicVectorCat ℚ`, complementary idempotent projections are not asymptotically
equal. -/
theorem not_areAsymptoticallyEqualSelfMaps_proj_periodicVectorCat :
    let U := 𝟙_ (PeriodicVectorCat ℚ)
    let X := U ⊞ U
    let v₁ : X⟦(2 : ℤ)⟧ ⟶ X := biprod.fst ≫ biprod.inl
    let v₂ : X⟦(2 : ℤ)⟧ ⟶ X := biprod.snd ≫ biprod.inr
    ¬ AreAsymptoticallyEqualSelfMaps v₁ v₂ := by
  dsimp only
  rintro ⟨i, j, hij, hi, hj, heq⟩
  have hji : i = j := by omega
  subst hji
  rw [eqToHom_refl, id_comp, shiftedSelfMapIter_periodicVectorCat,
    shiftedSelfMapIter_periodicVectorCat, endoIter_idem (by simp) hi,
    endoIter_idem (by simp) hi] at heq
  have h0 : 𝟙 (𝟙_ (PeriodicVectorCat ℚ)) = 0 := by simpa using (biprod.inl ≫= heq =≫ biprod.fst)
  exact PeriodicVectorCat.not_isZero_unit ℚ ((IsZero.iff_id_eq_zero _).2 h0)

/-- Active `[Nontrivial]` witness of `isChromaticType_cofiber_of_selfMap` on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`, shifting chromatic type from `0` to `1`. -/
theorem isChromaticType_cofiber_prod_periodicVectorCat :
    let U := 𝟙_ (PeriodicVectorCat ℚ)
    let K : ℕ → PeriodicVectorCat ℚ × PeriodicVectorCat ℚ :=
      fun n ↦ if n = 0 then (U, (0 : PeriodicVectorCat ℚ)) else ((0 : PeriodicVectorCat ℚ), U)
    IsChromaticType (fun k ↦ (⊤ : ObjectProperty _) ⊓ chromaticAcyclicFiltration K k) 1
      ((0 : PeriodicVectorCat ℚ), U ⊞ U) := by
  let U := 𝟙_ (PeriodicVectorCat ℚ)
  let K : ℕ → PeriodicVectorCat ℚ × PeriodicVectorCat ℚ :=
    fun n ↦ if n = 0 then (U, (0 : PeriodicVectorCat ℚ)) else ((0 : PeriodicVectorCat ℚ), U)
  let X : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ := (U, U)
  let Z : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ := (0, U ⊞ U)
  let v : X⟦(1 : ℤ)⟧ ⟶ X := (𝟙 U, (0 : U ⟶ U))
  let g : X ⟶ Z := ((0 : U ⟶ 0), biprod.inl)
  let w : Z ⟶ (X⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ := ((0 : (0 : PeriodicVectorCat ℚ) ⟶ U), biprod.snd)
  -- Step 1: Exhibit the cofiber distinguished triangle `(v, g, w)` product-wise.
  have hT : Triangle.mk v g w ∈ distTriang (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) :=
    ⟨contractible_distinguished U, zero_inl_snd_distinguished U⟩
  -- Step 2: Verify `v` is a Bousfield `K 0`-equivalence.
  have hv0 : bousfieldEquivalence (K 0) v := by
    rw [bousfieldEquivalence_iff]
    have h0U : IsZero ((0 : PeriodicVectorCat ℚ) ⊗ U) :=
      isZero_tensorRight (isZero_zero (PeriodicVectorCat ℚ)) U
    refine ⟨⟨(𝟙 (U ⊗ U), 0), ?_, ?_⟩⟩
    · apply Prod.hom_ext
      · change (U ◁ 𝟙 U) ≫ 𝟙 (U ⊗ U) = 𝟙 (U ⊗ U); simp
      · exact h0U.eq_of_src _ _
    · apply Prod.hom_ext
      · change 𝟙 (U ⊗ U) ≫ (U ◁ 𝟙 U) = 𝟙 (U ⊗ U); simp
      · exact h0U.eq_of_src _ _
  -- Step 3: Verify `X` is not `K 1`-acyclic and `v` is `K 1`-nilpotent.
  have hX1 : ¬ tensorAcyclic (K 1) X := fun h0 ↦
    PeriodicVectorCat.not_isZero_unit ℚ
      (((_root_.CategoryTheory.Prod.snd _ _).map_isZero h0).of_iso (λ_ U).symm)
  have hnil : K 1 ◁ shiftedSelfMapIter v 1 = 0 := by
    rw [shiftedSelfMapIter_one, whiskerLeft_comp]
    have hKv : K 1 ◁ v = 0 := by
      apply Prod.hom_ext
      · exact (isZero_tensorRight (isZero_zero (PeriodicVectorCat ℚ)) U).eq_of_src _ _
      · change U ◁ (0 : U ⟶ U) = 0; simp
    rw [hKv, comp_zero]
  -- Step 4: Conclude exact chromatic type `1` for `Z` via `isChromaticType_cofiber_of_selfMap`.
  exact isChromaticType_cofiber_of_selfMap (⊤ : ObjectProperty _) K trivial (by simp)
    hv0 hX1 ⟨1, hnil⟩ hT

/-- Negative `[Nontrivial]` witness for `IsNilpotentSelfMap`: on `U = 𝟙_ (PeriodicVectorCat ℚ)`
(which satisfies `U⟦d⟧ = U`), the identity self-map `𝟙 U : U⟦d⟧ ⟶ U` is not nilpotent. -/
theorem not_isNilpotentSelfMap_id_periodicVectorCat (d : ℤ) :
    ¬ IsNilpotentSelfMap (d := d) (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) :
        (𝟙_ (PeriodicVectorCat ℚ))⟦d⟧ ⟶ 𝟙_ (PeriodicVectorCat ℚ)) := by
  rintro ⟨r, _, hr⟩
  have h1 : (𝟙 (𝟙_ (PeriodicVectorCat ℚ)) :
      𝟙_ (PeriodicVectorCat ℚ) ⟶ 𝟙_ (PeriodicVectorCat ℚ)) = 0 := by
    change shiftedSelfMapIter (C := PeriodicVectorCat ℚ) (X := 𝟙_ (PeriodicVectorCat ℚ)) (d := d)
      (𝟙 (𝟙_ (PeriodicVectorCat ℚ))) r = 0 at hr
    rwa [shiftedSelfMapIter_periodicVectorCat d (𝟙 (𝟙_ (PeriodicVectorCat ℚ))) r,
      endoIter_id] at hr
  exact PeriodicVectorCat.not_isZero_unit ℚ ((Limits.IsZero.iff_id_eq_zero _).mpr h1)

end SelfMapAndCofiberWitnesses

end PaperLib.CategoryTheory
