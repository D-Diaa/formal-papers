/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.ModelTheory.UniversalAlgebra.Product

import Mathlib.Data.Fintype.Fin

/-!
# Cartesian Tambara Modules, Profunctor Lenses, and Lovász Product Cancellation

This module develops two foundational results about cartesian products in type theory and
finite combinatorics, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cartesian Tambara modules (strong profunctors) and lens equivalences.**
   We define universe-polymorphic profunctors
   `PaperLib.Data.Prod.TambaraLovaszCancel.TypeProfunctor`, left cartesian Tambara modules
   `PaperLib.Data.Prod.TambaraLovaszCancel.CartesianTambara`, derived right strength
   `PaperLib.Data.Prod.TambaraLovaszCancel.CartesianTambara.strengthRight`, and prove the
   pentagon, left/middle/right unit triangle, and left-right interchange coherence identities
   (`cartesianStrength_pentagonTriangle_coherence`). We establish the Pastro--Street / Milewski
   Yoneda equivalences linking `ConcreteLens`, `ProfunctorLens`, and `VanLaarhovenLens`,
   yielding `profunctorLensEquivVanLaarhoven`.

2. **Lovász's finite relational structure product cancellation theorem (1967).**
   Working over Mathlib's canonical `FirstOrder.Language` structures with the direct product
   (`FirstOrder.Language.prodStructure`) and power (`FirstOrder.Language.piStructure`) structures
   from `PaperLib.ModelTheory.UniversalAlgebra.Product`, we prove homomorphism-count
   multiplicativity (`natCard_hom_prod`, `natCard_hom_pow`), kernel-quotient factorization, and
   Lovász's homomorphism-counting isomorphism theorem (`lovasz_homCount_iso`) for finite
   relational structures, deducing uniqueness of `k`-th cartesian roots
   (`lovasz_finiteCartesianProduct_kthRootUnique`) and left cancellation
   (`lovasz_finiteCartesianProduct_leftCancel`, `lovasz_finiteCartesianProduct_leftCancel_of_homs`,
   `lovasz_finiteCartesianProduct_leftCancel_of_loop`).

## Main definitions

* `PaperLib.Data.Prod.TambaraLovaszCancel.TypeProfunctor`: universe-polymorphic profunctors
  on `Type u` valued in `Type v`, with `lmap` and `rmap`.
* `PaperLib.Data.Prod.TambaraLovaszCancel.CartesianTambara`: cartesian Tambara modules
  (strong profunctors) with left strength `strength` and derived right strength `strengthRight`.
* `PaperLib.Data.Prod.TambaraLovaszCancel.TambaraHom`: morphisms of cartesian Tambara modules.
* `PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.LawfulLens`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.ProfunctorLens`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor`: concrete, profunctor, and van
  Laarhoven lens encodings together with the Store functor.
* `PaperLib.Data.Prod.TambaraLovaszCancel.relHomCongrRight`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.relHomCongrLeft`: hom-set equivalences induced by
  first-order structure isomorphisms.

## Main results

* `PaperLib.Data.Prod.TambaraLovaszCancel.cartesianStrength_pentagonTriangle_coherence`:
  Mac Lane pentagon, left/middle/right unit triangles, and left-right interchange coherence.
* `PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivProfunctorLens`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.profunctorLensEquivVanLaarhoven`:
  Yoneda equivalences between concrete, profunctor, and van Laarhoven lenses.
* `PaperLib.Data.Prod.TambaraLovaszCancel.natCard_hom_prod`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.natCard_hom_pow`: homomorphism-count
  multiplicativity into products and direct powers of finite first-order structures.
* `PaperLib.Data.Prod.TambaraLovaszCancel.lovasz_homCount_iso`: Lovász's homomorphism-counting
  isomorphism theorem for finite relational `FirstOrder.Language` structures.
* `PaperLib.Data.Prod.TambaraLovaszCancel.lovasz_finiteCartesianProduct_kthRootUnique`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.lovasz_finiteCartesianProduct_leftCancel`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.lovasz_finiteCartesianProduct_leftCancel_of_homs`,
  `PaperLib.Data.Prod.TambaraLovaszCancel.lovasz_finiteCartesianProduct_leftCancel_of_loop`:
  `k`-th root uniqueness and left product cancellation for finite relational structures.

## References

* D. Tambara, *Distributors on a tensor category*, Hokkaido Math. J. 35 (2006), 379--425,
  doi:10.14492/hokmj/1285766362.
* C. Pastro and R. Street, *Doubles for monoidal categories*, Theory Appl. Categ. 21 (2008),
  61--75, doi:10.70930/tac/87sl7nfs.
* M. Jaskelioff and R. O'Connor, *A representation theorem for second-order functionals*,
  J. Funct. Program. 25 (2015), e13, doi:10.1017/S0956796815000088.
* M. Pickering, J. Gibbons, and N. Wu, *Profunctor Optics: Modular Data Accessors*,
  Art Sci. Eng. Program. 1 (2017), no. 2, art. 7, doi:10.22152/programming-journal.org/2017/1/7.
* B. Clarke et al., *Profunctor Optics, a Categorical Update*, Compositionality 6 (2024),
  no. 1, doi:10.32408/compositionality-6-1.
* L. Lovász, *Operations with structures*, Acta Math. Acad. Sci. Hungar. 18 (1967), 321--328,
  doi:10.1007/BF02280291.
-/

public section

namespace PaperLib.Data.Prod.TambaraLovaszCancel

universe u v w v₁ v₂ v₃

/-!
## Part I: Cartesian Tambara Modules and Lens Equivalences
-/

/-- A universe-polymorphic profunctor on `Type u` valued in `Type v`. -/
structure TypeProfunctor (P : Type u → Type u → Type v) : Type (max (u + 1) v) where
  /-- Simultaneous contravariant-covariant action on morphisms. -/
  dimap : ∀ {A B C D : Type u}, (C → A) → (B → D) → P A B → P C D
  /-- Identity preservation for `dimap`. -/
  dimap_id : ∀ {A B : Type u} (p : P A B), dimap id id p = p
  /-- Composition law for `dimap`. -/
  dimap_comp : ∀ {A B C D E F : Type u} (f : C → A) (g : E → C) (h : B → D) (k : D → F)
    (p : P A B), dimap (f ∘ g) (k ∘ h) p = dimap g k (dimap f h p)

attribute [simp] TypeProfunctor.dimap_id

/-- Contravariant action `lmap` induced by a `TypeProfunctor`. -/
def TypeProfunctor.lmap {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B C : Type u} (f : C → A) (p : P A B) : P C B :=
  T.dimap f id p

/-- Covariant action `rmap` induced by a `TypeProfunctor`. -/
def TypeProfunctor.rmap {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B D : Type u} (g : B → D) (p : P A B) : P A D :=
  T.dimap id g p

theorem TypeProfunctor.lmap_def {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B C : Type u} :
    T.lmap (A := A) (B := B) (C := C) = fun f p ↦ T.dimap f id p := by rfl

theorem TypeProfunctor.rmap_def {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B D : Type u} :
    T.rmap (A := A) (B := B) (D := D) = fun g p ↦ T.dimap id g p := by rfl

@[simp]
theorem TypeProfunctor.lmap_apply {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B C : Type u} (f : C → A) (p : P A B) : T.lmap f p = T.dimap f id p := by rfl

@[simp]
theorem TypeProfunctor.rmap_apply {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B D : Type u} (g : B → D) (p : P A B) : T.rmap g p = T.dimap id g p := by rfl

theorem TypeProfunctor.lmap_id {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B : Type u} (p : P A B) : T.lmap id p = p := T.dimap_id p

theorem TypeProfunctor.rmap_id {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B : Type u} (p : P A B) : T.rmap id p = p := T.dimap_id p

theorem TypeProfunctor.lmap_comp {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B C E : Type u} (f : C → A) (g : E → C) (p : P A B) :
    T.lmap (f ∘ g) p = T.lmap g (T.lmap f p) := by
  simpa [TypeProfunctor.lmap] using T.dimap_comp f g id id p

theorem TypeProfunctor.rmap_comp {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B D F : Type u} (h : B → D) (k : D → F) (p : P A B) :
    T.rmap (k ∘ h) p = T.rmap k (T.rmap h p) := by
  simpa [TypeProfunctor.rmap] using T.dimap_comp id id h k p

theorem TypeProfunctor.lmap_rmap_comm {P : Type u → Type u → Type v} (T : TypeProfunctor P)
    {A B C D : Type u} (f : C → A) (g : B → D) (p : P A B) :
    T.lmap f (T.rmap g p) = T.rmap g (T.lmap f p) := by
  simp only [TypeProfunctor.lmap, TypeProfunctor.rmap]
  rw [← T.dimap_comp id f g id p, ← T.dimap_comp f id id g p]
  rfl

/-- A cartesian Tambara module (strong profunctor) equipped with a left cartesian strength
satisfying naturality, dinaturality, unit coherence, and associativity coherence. -/
structure CartesianTambara (P : Type u → Type u → Type v) : Type (max (u + 1) v) extends
    TypeProfunctor P where
  /-- Left cartesian strength action. -/
  strength : ∀ (C : Type u) {A B : Type u}, P A B → P (C × A) (C × B)
  /-- Naturality of `strength` in the profunctor arguments. -/
  strength_natural : ∀ (C : Type u) {A B A' B' : Type u} (f : A' → A) (g : B → B')
    (p : P A B), dimap (Prod.map id f) (Prod.map id g) (strength C p) = strength C (dimap f g p)
  /-- Dinaturality of `strength` in the context parameter `C`. -/
  strength_dinatural : ∀ {C D A B : Type u} (h : C → D) (p : P A B),
    dimap (Prod.map h id) id (strength D p) = dimap id (Prod.map h id) (strength C p)
  /-- Unit (triangle) coherence for `PUnit`. -/
  strength_unit : ∀ {A B : Type u} (p : P A B),
    dimap (fun a ↦ (PUnit.unit, a)) Prod.snd (strength PUnit p) = p
  /-- Associativity coherence for iterated left strengths. -/
  strength_assoc : ∀ (C D : Type u) {A B : Type u} (p : P A B),
    dimap (Equiv.prodAssoc C D A) (Equiv.prodAssoc C D B).symm (strength C (strength D p)) =
      strength (C × D) p

attribute [simp] CartesianTambara.strength_unit

/-- Inverted associativity coherence expressing `strength C (strength D p)` via
`strength (C × D) p`. -/
theorem CartesianTambara.strength_assoc_symm {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C D : Type u) {A B : Type u} (p : P A B) :
    T.dimap (Equiv.prodAssoc C D A).symm (Equiv.prodAssoc C D B) (T.strength (C × D) p) =
      T.strength C (T.strength D p) := by
  rw [← T.strength_assoc C D p, ← T.dimap_comp]
  have hl : (Equiv.prodAssoc C D A : (C × D) × A → C × (D × A)) ∘
      (Equiv.prodAssoc C D A).symm = id := by funext ⟨c, d, a⟩; rfl
  have hr : (Equiv.prodAssoc C D B : (C × D) × B → C × (D × B)) ∘
      (Equiv.prodAssoc C D B).symm = id := by funext ⟨c, d, b⟩; rfl
  rw [hl, hr, T.dimap_id]

/-- Transporting left strength along an equivalence of context types via dinaturality. -/
theorem CartesianTambara.strength_equiv {P : Type u → Type u → Type v}
    (T : CartesianTambara P) {C D A B : Type u} (e : C ≃ D) (p : P A B) :
    T.dimap (Prod.map e id) (Prod.map e.symm id) (T.strength D p) = T.strength C p := by
  have h1 : T.dimap (Prod.map e id) (Prod.map e.symm id) (T.strength D p) =
      T.dimap id (Prod.map e.symm id) (T.dimap (Prod.map e id) id (T.strength D p)) := by
    rw [← T.dimap_comp]; rfl
  rw [h1, T.strength_dinatural e p, ← T.dimap_comp]
  have hr : Prod.map e.symm (id : B → B) ∘ Prod.map e id = id := by
    funext ⟨c, b⟩; exact Prod.ext (e.symm_apply_apply c) rfl
  rw [hr]
  exact T.dimap_id (T.strength C p)

/-- Right cartesian strength derived from left strength by conjugating with `Prod.swap`. -/
def CartesianTambara.strengthRight {P : Type u → Type u → Type v} (T : CartesianTambara P)
    (C : Type u) {A B : Type u} (p : P A B) : P (A × C) (B × C) :=
  T.dimap Prod.swap Prod.swap (T.strength C p)

theorem CartesianTambara.strengthRight_def {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C : Type u) {A B : Type u} :
    T.strengthRight C (A := A) (B := B) =
      fun p ↦ T.dimap Prod.swap Prod.swap (T.strength C p) := by rfl

@[simp]
theorem CartesianTambara.strengthRight_apply {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C : Type u) {A B : Type u} (p : P A B) :
    T.strengthRight C p = T.dimap Prod.swap Prod.swap (T.strength C p) := by rfl

/-- Naturality of derived right strength in the profunctor arguments. -/
theorem CartesianTambara.strengthRight_natural {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C : Type u) {A B A' B' : Type u}
    (f : A' → A) (g : B → B') (p : P A B) :
    T.dimap (Prod.map f id) (Prod.map g id) (T.strengthRight C p) =
      T.strengthRight C (T.dimap f g p) := by
  simp only [CartesianTambara.strengthRight]
  rw [← T.dimap_comp, ← T.strength_natural C f g p, ← T.dimap_comp]
  rfl

/-- Dinaturality of derived right strength in the context type. -/
theorem CartesianTambara.strengthRight_dinatural {P : Type u → Type u → Type v}
    (T : CartesianTambara P) {C D A B : Type u} (h : C → D) (p : P A B) :
    T.dimap (Prod.map id h) id (T.strengthRight D p) =
      T.dimap id (Prod.map id h) (T.strengthRight C p) := by
  simp only [CartesianTambara.strengthRight]
  have hl : T.dimap (Prod.map id h) id (T.dimap Prod.swap Prod.swap (T.strength D p)) =
      T.dimap Prod.swap Prod.swap (T.dimap (Prod.map h id) id (T.strength D p)) := by
    rw [← T.dimap_comp, ← T.dimap_comp]; rfl
  have hr : T.dimap id (Prod.map id h) (T.dimap Prod.swap Prod.swap (T.strength C p)) =
      T.dimap Prod.swap Prod.swap (T.dimap id (Prod.map h id) (T.strength C p)) := by
    rw [← T.dimap_comp, ← T.dimap_comp]; rfl
  rw [hl, hr, T.strength_dinatural h p]

/-- Right unit triangle coherence for `strengthRight`. -/
theorem CartesianTambara.strengthRight_unit {P : Type u → Type u → Type v}
    (T : CartesianTambara P) {A B : Type u} (p : P A B) :
    T.dimap (fun a ↦ (a, PUnit.unit)) Prod.fst (T.strengthRight PUnit p) = p := by
  simp only [CartesianTambara.strengthRight]
  rw [← T.dimap_comp]
  exact T.strength_unit p

/-- Associativity coherence for iterated right strengths. -/
theorem CartesianTambara.strengthRight_assoc {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C D : Type u) {A B : Type u} (p : P A B) :
    T.dimap (Equiv.prodAssoc A C D).symm (Equiv.prodAssoc B C D)
      (T.strengthRight D (T.strengthRight C p)) = T.strengthRight (C × D) p := by
  simp only [CartesianTambara.strengthRight]
  rw [← T.strength_natural D Prod.swap Prod.swap (T.strength C p),
    ← T.strength_assoc_symm D C p, ← T.strength_equiv (Equiv.prodComm C D).symm p]
  simp only [← T.dimap_comp]
  rfl

/-- Left-right interchange (bimodule compatibility) between `strength` and `strengthRight`. -/
theorem CartesianTambara.strength_strengthRight_interchange {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C D : Type u) {A B : Type u} (p : P A B) :
    T.dimap (Equiv.prodAssoc C A D) (Equiv.prodAssoc C B D).symm
      (T.strength C (T.strengthRight D p)) = T.strengthRight D (T.strength C p) := by
  simp only [CartesianTambara.strengthRight]
  rw [← T.strength_natural C Prod.swap Prod.swap (T.strength D p),
    ← T.strength_assoc_symm C D p, ← T.strength_assoc_symm D C p,
    ← T.strength_equiv (Equiv.prodComm C D) p]
  simp only [← T.dimap_comp]
  rfl

/-- Middle unit triangle coherence for `strength (C × PUnit)`. -/
theorem CartesianTambara.strength_unit_middle {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C : Type u) {A B : Type u} (p : P A B) :
    T.dimap (Prod.map (fun c ↦ (c, PUnit.unit)) id) (Prod.map Prod.fst id)
      (T.strength (C × PUnit) p) = T.strength C p := by
  rw [← T.strength_assoc C PUnit p, ← T.dimap_comp]
  have hnat := T.strength_natural C (fun a : A ↦ (PUnit.unit, a)) (Prod.snd : PUnit × B → B)
    (T.strength PUnit p)
  rw [T.strength_unit p] at hnat
  rw [← hnat]
  rfl

/-- Mac Lane pentagon coherence for triple left cartesian strengths. -/
theorem CartesianTambara.strength_pentagon {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C D E : Type u) {A B : Type u} (p : P A B) :
    T.dimap (Prod.map (Equiv.prodAssoc C D E) id) (Prod.map (Equiv.prodAssoc C D E).symm id)
      (T.dimap (Equiv.prodAssoc C (D × E) A) (Equiv.prodAssoc C (D × E) B).symm
        (T.strength C (T.dimap (Equiv.prodAssoc D E A) (Equiv.prodAssoc D E B).symm
          (T.strength D (T.strength E p))))) =
    T.dimap (Equiv.prodAssoc (C × D) E A) (Equiv.prodAssoc (C × D) E B).symm
      (T.dimap (Equiv.prodAssoc C D (E × A)) (Equiv.prodAssoc C D (E × B)).symm
        (T.strength C (T.strength D (T.strength E p)))) ∧
    T.dimap (Equiv.prodAssoc (C × D) E A) (Equiv.prodAssoc (C × D) E B).symm
      (T.dimap (Equiv.prodAssoc C D (E × A)) (Equiv.prodAssoc C D (E × B)).symm
        (T.strength C (T.strength D (T.strength E p)))) =
    T.strength ((C × D) × E) p := by
  have hr :
      T.dimap (Equiv.prodAssoc (C × D) E A) (Equiv.prodAssoc (C × D) E B).symm
        (T.dimap (Equiv.prodAssoc C D (E × A)) (Equiv.prodAssoc C D (E × B)).symm
          (T.strength C (T.strength D (T.strength E p)))) =
      T.strength ((C × D) × E) p := by
    rw [T.strength_assoc C D (T.strength E p), T.strength_assoc (C × D) E p]
  have hl :
      T.dimap (Prod.map (Equiv.prodAssoc C D E) id) (Prod.map (Equiv.prodAssoc C D E).symm id)
        (T.dimap (Equiv.prodAssoc C (D × E) A) (Equiv.prodAssoc C (D × E) B).symm
          (T.strength C (T.dimap (Equiv.prodAssoc D E A) (Equiv.prodAssoc D E B).symm
            (T.strength D (T.strength E p))))) =
      T.strength ((C × D) × E) p := by
    rw [T.strength_assoc D E p, T.strength_assoc C (D × E) p,
      T.strength_equiv (Equiv.prodAssoc C D E) p]
  exact ⟨hl.trans hr.symm, hr⟩

/-- Combined pentagon, left/middle/right unit triangle, and left-right interchange coherence
theorem for cartesian Tambara modules. -/
theorem cartesianStrength_pentagonTriangle_coherence {P : Type u → Type u → Type v}
    (T : CartesianTambara P) (C D E : Type u) {A B : Type u} (p : P A B) :
    (T.dimap (Prod.map (Equiv.prodAssoc C D E) id) (Prod.map (Equiv.prodAssoc C D E).symm id)
      (T.dimap (Equiv.prodAssoc C (D × E) A) (Equiv.prodAssoc C (D × E) B).symm
        (T.strength C (T.dimap (Equiv.prodAssoc D E A) (Equiv.prodAssoc D E B).symm
          (T.strength D (T.strength E p))))) =
      T.dimap (Equiv.prodAssoc (C × D) E A) (Equiv.prodAssoc (C × D) E B).symm
        (T.dimap (Equiv.prodAssoc C D (E × A)) (Equiv.prodAssoc C D (E × B)).symm
          (T.strength C (T.strength D (T.strength E p))))) ∧
    (T.dimap (fun a ↦ (PUnit.unit, a)) Prod.snd (T.strength PUnit p) = p) ∧
    (T.dimap (Prod.map (fun c ↦ (c, PUnit.unit)) id) (Prod.map Prod.fst id)
      (T.strength (C × PUnit) p) = T.strength C p) ∧
    (T.dimap (fun a ↦ (a, PUnit.unit)) Prod.fst (T.strengthRight PUnit p) = p) ∧
    (T.dimap (Equiv.prodAssoc C A D) (Equiv.prodAssoc C B D).symm
      (T.strength C (T.strengthRight D p)) = T.strengthRight D (T.strength C p)) :=
  ⟨(T.strength_pentagon C D E p).1, T.strength_unit p, T.strength_unit_middle C p,
   T.strengthRight_unit p, T.strength_strengthRight_interchange C D p⟩

/-- Morphisms of cartesian Tambara modules preserving `dimap` and `strength`. -/
@[ext]
structure TambaraHom {P Q : Type u → Type u → Type v}
    (TP : CartesianTambara P) (TQ : CartesianTambara Q) : Type (max (u + 1) v) where
  /-- Underlying family of component maps. -/
  toFun : ∀ {A B : Type u}, P A B → Q A B
  /-- Preservation of `dimap`. -/
  map_dimap : ∀ {A B C D : Type u} (f : C → A) (g : B → D) (p : P A B),
    toFun (TP.dimap f g p) = TQ.dimap f g (toFun p)
  /-- Preservation of `strength`. -/
  map_strength : ∀ (C : Type u) {A B : Type u} (p : P A B),
    toFun (TP.strength C p) = TQ.strength C (toFun p)

/-- A concrete polymorphic lens with getter `get : S → A` and setter `put : S → B → T`. -/
@[ext]
structure ConcreteLens (S T A B : Type u) : Type u where
  /-- Extract the focused component of type `A` from a state of type `S`. -/
  get : S → A
  /-- Update a state of type `S` with a new value of type `B` to yield `T`. -/
  put : S → B → T

/-- The identity concrete lens `ConcreteLens A B A B`. -/
def ConcreteLens.idLens (A B : Type u) : ConcreteLens A B A B where
  get := id
  put := fun _ b ↦ b

@[simp]
theorem ConcreteLens.idLens_get (A B : Type u) (a : A) :
    (ConcreteLens.idLens A B).get a = a := by rfl

@[simp]
theorem ConcreteLens.idLens_put (A B : Type u) (a : A) (b : B) :
    (ConcreteLens.idLens A B).put a b = b := by rfl

/-- Composition of concrete lenses. -/
def ConcreteLens.comp {S T A B X Y : Type u}
    (outer : ConcreteLens S T A B) (inner : ConcreteLens A B X Y) : ConcreteLens S T X Y where
  get s := inner.get (outer.get s)
  put s y := outer.put s (inner.put (outer.get s) y)

@[simp]
theorem ConcreteLens.comp_get {S T A B X Y : Type u}
    (outer : ConcreteLens S T A B) (inner : ConcreteLens A B X Y) (s : S) :
    (outer.comp inner).get s = inner.get (outer.get s) := by rfl

@[simp]
theorem ConcreteLens.comp_put {S T A B X Y : Type u}
    (outer : ConcreteLens S T A B) (inner : ConcreteLens A B X Y) (s : S) (y : Y) :
    (outer.comp inner).put s y = outer.put s (inner.put (outer.get s) y) := by rfl

/-- The three standard lens laws (get-put, put-get, put-put) for a monomorphic concrete lens. -/
structure LawfulLens {S A : Type u} (l : ConcreteLens S S A A) : Prop where
  /-- Putting back what was just read leaves the state unchanged. -/
  get_put : ∀ s : S, l.put s (l.get s) = s
  /-- Reading after putting returns the value that was put. -/
  put_get : ∀ (s : S) (a : A), l.get (l.put s a) = a
  /-- Putting twice overwrites the first update with the second. -/
  put_put : ∀ (s : S) (a a' : A), l.put (l.put s a) a' = l.put s a'

/-- Composition of lawful monomorphic lenses is lawful. -/
theorem LawfulLens.comp {S A X : Type u} {l₁ : ConcreteLens S S A A} {l₂ : ConcreteLens A A X X}
    (h₁ : LawfulLens l₁) (h₂ : LawfulLens l₂) : LawfulLens (l₁.comp l₂) where
  get_put s := by simp [h₂.get_put, h₁.get_put]
  put_get s x := by simp [h₁.put_get, h₂.put_get]
  put_put s x x' := by simp [h₁.put_get, h₂.put_put, h₁.put_put]

/-- The free/universal cartesian Tambara module on `fun X Y ↦ ConcreteLens X Y A B`. -/
def concreteLensTambara (A B : Type u) :
    CartesianTambara (fun X Y : Type u ↦ ConcreteLens X Y A B) where
  dimap f g l := ⟨l.get ∘ f, fun x b ↦ g (l.put (f x) b)⟩
  dimap_id _ := rfl
  dimap_comp _ _ _ _ _ := rfl
  strength _ {_ _} l := ⟨fun p ↦ l.get p.2, fun p b ↦ (p.1, l.put p.2 b)⟩
  strength_natural _ {_ _ _ _} _ _ _ := rfl
  strength_dinatural _ _ := rfl
  strength_unit _ := rfl
  strength_assoc _ _ {_ _} _ := rfl

@[simp]
theorem concreteLensTambara_dimap_get {A B X Y C D : Type u} (f : C → X) (g : Y → D)
    (l : ConcreteLens X Y A B) (c : C) :
    ((concreteLensTambara A B).dimap f g l).get c = l.get (f c) := by rfl

@[simp]
theorem concreteLensTambara_dimap_put {A B X Y C D : Type u} (f : C → X) (g : Y → D)
    (l : ConcreteLens X Y A B) (c : C) (b : B) :
    ((concreteLensTambara A B).dimap f g l).put c b = g (l.put (f c) b) := by rfl

@[simp]
theorem concreteLensTambara_strength_get {A B C X Y : Type u}
    (l : ConcreteLens X Y A B) (p : C × X) :
    ((concreteLensTambara A B).strength C l).get p = l.get p.2 := by rfl

@[simp]
theorem concreteLensTambara_strength_put {A B C X Y : Type u}
    (l : ConcreteLens X Y A B) (p : C × X) (b : B) :
    ((concreteLensTambara A B).strength C l).put p b = (p.1, l.put p.2 b) := by rfl

/-- A profunctor-encoded lens universally quantified over all cartesian Tambara modules
and natural with respect to `TambaraHom`. -/
@[ext]
structure ProfunctorLens (S T A B : Type u) : Type (u + 1) where
  /-- Action on every cartesian Tambara module. -/
  run : ∀ (P : Type u → Type u → Type u), CartesianTambara P → P A B → P S T
  /-- Naturality across all morphisms of cartesian Tambara modules. -/
  natural : ∀ {P Q : Type u → Type u → Type u} {TP : CartesianTambara P}
    {TQ : CartesianTambara Q} (η : TambaraHom TP TQ) (p : P A B),
    η.toFun (run P TP p) = run Q TQ (η.toFun p)

/-- Convert a concrete lens to a profunctor lens via left cartesian strength. -/
def ConcreteLens.toProfunctorLens {S T A B : Type u} (l : ConcreteLens S T A B) :
    ProfunctorLens S T A B where
  run _ TP p := TP.dimap (fun s ↦ (s, l.get s)) (fun q ↦ l.put q.1 q.2) (TP.strength S p)
  natural η p := by rw [η.map_dimap, η.map_strength]

@[simp]
theorem ConcreteLens.toProfunctorLens_run {S T A B : Type u} (l : ConcreteLens S T A B)
    (P : Type u → Type u → Type u) (TP : CartesianTambara P) (p : P A B) :
    l.toProfunctorLens.run P TP p =
      TP.dimap (fun s ↦ (s, l.get s)) (fun q ↦ l.put q.1 q.2) (TP.strength S p) := by rfl

/-- Extract a concrete lens from a profunctor lens by evaluating on `concreteLensTambara`. -/
def ProfunctorLens.toConcreteLens {S T A B : Type u} (φ : ProfunctorLens S T A B) :
    ConcreteLens S T A B :=
  φ.run (fun X Y ↦ ConcreteLens X Y A B) (concreteLensTambara A B) (ConcreteLens.idLens A B)

@[simp]
theorem ProfunctorLens.toConcreteLens_get {S T A B : Type u}
    (φ : ProfunctorLens S T A B) (s : S) :
    φ.toConcreteLens.get s =
      (φ.run (fun X Y ↦ ConcreteLens X Y A B) (concreteLensTambara A B)
        (ConcreteLens.idLens A B)).get s := by rfl

@[simp]
theorem ProfunctorLens.toConcreteLens_put {S T A B : Type u}
    (φ : ProfunctorLens S T A B) (s : S) (b : B) :
    φ.toConcreteLens.put s b =
      (φ.run (fun X Y ↦ ConcreteLens X Y A B) (concreteLensTambara A B)
        (ConcreteLens.idLens A B)).put s b := by rfl

private def concreteLensEvalHom {P : Type u → Type u → Type u} (TP : CartesianTambara P)
    {A B : Type u} (p : P A B) : TambaraHom (concreteLensTambara A B) TP where
  toFun k := TP.dimap (fun x ↦ (x, k.get x)) (fun q ↦ k.put q.1 q.2) (TP.strength _ p)
  map_dimap {X Y C D} f g k := by
    change TP.dimap (fun c ↦ (c, k.get (f c))) (fun q ↦ g (k.put (f q.1) q.2))
        (TP.strength C p) =
      TP.dimap f g (TP.dimap (fun x ↦ (x, k.get x)) (fun q ↦ k.put q.1 q.2)
        (TP.strength X p))
    have hstep :
        TP.dimap f g (TP.dimap (fun x ↦ (x, k.get x)) (fun q ↦ k.put q.1 q.2)
          (TP.strength X p)) =
        TP.dimap (fun c ↦ (c, k.get (f c))) (fun q ↦ g (k.put q.1 q.2))
          (TP.dimap (Prod.map f id) id (TP.strength X p)) := by
      rw [← TP.dimap_comp, ← TP.dimap_comp]; rfl
    rw [hstep, TP.strength_dinatural f p, ← TP.dimap_comp]; rfl
  map_strength C {X Y} k := by
    change TP.dimap (fun q : C × X ↦ (q, k.get q.2)) (fun r ↦ (r.1.1, k.put r.1.2 r.2))
        (TP.strength (C × X) p) =
      TP.strength C (TP.dimap (fun x ↦ (x, k.get x)) (fun r ↦ k.put r.1 r.2)
        (TP.strength X p))
    rw [← TP.strength_natural C (fun x ↦ (x, k.get x)) (fun r ↦ k.put r.1 r.2)
        (TP.strength X p),
      ← TP.strength_assoc_symm C X p, ← TP.dimap_comp]
    rfl

private theorem concreteLensEvalHom_idLens {P : Type u → Type u → Type u}
    (TP : CartesianTambara P) {A B : Type u} (p : P A B) :
    (concreteLensEvalHom TP p).toFun (ConcreteLens.idLens A B) = p := by
  change TP.dimap (fun a ↦ (a, a)) Prod.snd (TP.strength A p) = p
  have h1 := congrArg (TP.dimap (fun a ↦ (a, a)) Prod.snd)
    (TP.strength_dinatural (fun _ : A ↦ PUnit.unit) p)
  rw [← TP.dimap_comp, ← TP.dimap_comp] at h1
  have hl :
      TP.dimap ((Prod.map (fun _ : A ↦ PUnit.unit) id) ∘ (fun a ↦ (a, a))) (Prod.snd ∘ id)
        (TP.strength PUnit p) = p := TP.strength_unit p
  rw [hl] at h1
  exact h1.symm

/-- Bidirectional Pastro--Street / Milewski equivalence between concrete lenses and
profunctor lenses. -/
def concreteLensEquivProfunctorLens {S T A B : Type u} :
    ConcreteLens S T A B ≃ ProfunctorLens S T A B where
  toFun := ConcreteLens.toProfunctorLens
  invFun := ProfunctorLens.toConcreteLens
  left_inv _ := rfl
  right_inv φ := by
    ext P TP p
    have hnat := φ.natural (concreteLensEvalHom TP p) (ConcreteLens.idLens A B)
    rw [concreteLensEvalHom_idLens TP p] at hnat
    exact hnat

@[simp]
theorem concreteLensEquivProfunctorLens_apply {S T A B : Type u} (l : ConcreteLens S T A B) :
    concreteLensEquivProfunctorLens l = l.toProfunctorLens := by rfl

@[simp]
theorem concreteLensEquivProfunctorLens_symm_apply {S T A B : Type u}
    (φ : ProfunctorLens S T A B) :
    concreteLensEquivProfunctorLens.symm φ = φ.toConcreteLens := by rfl

/-- A natural transformation between two Lean `Functor`s on `Type u`. -/
@[ext]
structure NatTransType (F G : Type u → Type u) [Functor F] [Functor G] : Type (u + 1) where
  /-- Component map at each type `X`. -/
  app : ∀ {X : Type u}, F X → G X
  /-- Naturality square for `Functor.map`. -/
  natural : ∀ {X Y : Type u} (f : X → Y) (x : F X), app (f <$> x) = f <$> app x

/-- A van Laarhoven lens universally quantified over all lawful functors on `Type u`
and natural with respect to `NatTransType`. -/
@[ext]
structure VanLaarhovenLens (S T A B : Type u) : Type (u + 1) where
  /-- Action lifting `A → F B` to `S → F T` for every lawful functor `F`. -/
  run : ∀ (F : Type u → Type u) [Functor F] [LawfulFunctor F], (A → F B) → S → F T
  /-- Naturality across natural transformations of lawful functors. -/
  natural : ∀ {F G : Type u → Type u} [Functor F] [LawfulFunctor F]
    [Functor G] [LawfulFunctor G] (η : NatTransType F G) (k : A → F B) (s : S),
    η.app (run F k s) = run G (fun a ↦ η.app (k a)) s

/-- The Store (Costate) functor `X ↦ A × (B → X)` representing concrete lenses. -/
@[ext]
structure StoreFunctor (A B X : Type u) : Type u where
  /-- Current focused position of type `A`. -/
  pos : A
  /-- Continuation producing an `X` from a replacement value of type `B`. -/
  peek : B → X

instance instFunctorStoreFunctor (A B : Type u) : Functor (StoreFunctor A B) where
  map f st := ⟨st.pos, f ∘ st.peek⟩

instance instLawfulFunctorStoreFunctor (A B : Type u) : LawfulFunctor (StoreFunctor A B) where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

@[simp]
theorem StoreFunctor.map_pos {A B X Y : Type u} (f : X → Y) (st : StoreFunctor A B X) :
    (f <$> st).pos = st.pos := by rfl

@[simp]
theorem StoreFunctor.map_peek {A B X Y : Type u} (f : X → Y) (st : StoreFunctor A B X) (b : B) :
    (f <$> st).peek b = f (st.peek b) := by rfl

/-- Convert a concrete lens to a van Laarhoven lens. -/
def ConcreteLens.toVanLaarhoven {S T A B : Type u} (l : ConcreteLens S T A B) :
    VanLaarhovenLens S T A B where
  run _ _ _ k s := (l.put s) <$> k (l.get s)
  natural η k s := η.natural (l.put s) (k (l.get s))

@[simp]
theorem ConcreteLens.toVanLaarhoven_run {S T A B : Type u} (l : ConcreteLens S T A B)
    (F : Type u → Type u) [Functor F] [LawfulFunctor F] (k : A → F B) (s : S) :
    l.toVanLaarhoven.run F k s = (l.put s) <$> k (l.get s) := by rfl

/-- Extract a concrete lens from a van Laarhoven lens using `StoreFunctor A B`. -/
def VanLaarhovenLens.toConcreteLens {S T A B : Type u} (v : VanLaarhovenLens S T A B) :
    ConcreteLens S T A B where
  get s := (v.run (StoreFunctor A B) (fun a ↦ ⟨a, id⟩) s).pos
  put s b := (v.run (StoreFunctor A B) (fun a ↦ ⟨a, id⟩) s).peek b

@[simp]
theorem VanLaarhovenLens.toConcreteLens_get {S T A B : Type u}
    (v : VanLaarhovenLens S T A B) (s : S) :
    v.toConcreteLens.get s =
      (v.run (StoreFunctor A B) (fun a ↦ ⟨a, id⟩) s).pos := by rfl

@[simp]
theorem VanLaarhovenLens.toConcreteLens_put {S T A B : Type u}
    (v : VanLaarhovenLens S T A B) (s : S) (b : B) :
    v.toConcreteLens.put s b =
      (v.run (StoreFunctor A B) (fun a ↦ ⟨a, id⟩) s).peek b := by rfl

private def storeEvalNatTrans {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    {A B : Type u} (k : A → F B) : NatTransType (StoreFunctor A B) F where
  app st := st.peek <$> k st.pos
  natural f st := by
    change (f ∘ st.peek) <$> k st.pos = f <$> (st.peek <$> k st.pos)
    exact comp_map st.peek f (k st.pos)

/-- Bidirectional Yoneda equivalence between concrete lenses and van Laarhoven lenses. -/
def concreteLensEquivVanLaarhoven {S T A B : Type u} :
    ConcreteLens S T A B ≃ VanLaarhovenLens S T A B where
  toFun := ConcreteLens.toVanLaarhoven
  invFun := VanLaarhovenLens.toConcreteLens
  left_inv _ := rfl
  right_inv v := by
    ext F _ _ k s
    have hnat := v.natural (storeEvalNatTrans k) (fun a ↦ ⟨a, id⟩) s
    have hk : (fun a ↦ (storeEvalNatTrans k).app ⟨a, id⟩) = k := by
      funext a; exact id_map (k a)
    rw [hk] at hnat
    exact hnat

@[simp]
theorem concreteLensEquivVanLaarhoven_apply {S T A B : Type u} (l : ConcreteLens S T A B) :
    concreteLensEquivVanLaarhoven l = l.toVanLaarhoven := by rfl

@[simp]
theorem concreteLensEquivVanLaarhoven_symm_apply {S T A B : Type u}
    (v : VanLaarhovenLens S T A B) :
    concreteLensEquivVanLaarhoven.symm v = v.toConcreteLens := by rfl

/-- Bidirectional equivalence between profunctor lenses (over cartesian Tambara modules)
and van Laarhoven lenses (over lawful functors). -/
def profunctorLensEquivVanLaarhoven {S T A B : Type u} :
    ProfunctorLens S T A B ≃ VanLaarhovenLens S T A B :=
  concreteLensEquivProfunctorLens.symm.trans concreteLensEquivVanLaarhoven

@[simp]
theorem profunctorLensEquivVanLaarhoven_apply {S T A B : Type u}
    (φ : ProfunctorLens S T A B) :
    profunctorLensEquivVanLaarhoven φ = φ.toConcreteLens.toVanLaarhoven := by rfl

@[simp]
theorem profunctorLensEquivVanLaarhoven_symm_apply {S T A B : Type u}
    (v : VanLaarhovenLens S T A B) :
    profunctorLensEquivVanLaarhoven.symm v = v.toConcreteLens.toProfunctorLens := by rfl

/-! ### Non-vacuity witnesses for Part I -/

/-- The canonical cartesian Tambara module structure on the function profunctor `A → B`. -/
def functionTambara : CartesianTambara (fun A B : Type u ↦ A → B) where
  dimap f g q := g ∘ q ∘ f
  dimap_id _ := rfl
  dimap_comp _ _ _ _ _ := rfl
  strength _ {_ _} q := Prod.map id q
  strength_natural _ {_ _ _ _} _ _ _ := rfl
  strength_dinatural _ _ := rfl
  strength_unit _ := rfl
  strength_assoc _ _ {_ _} _ := rfl

@[simp]
theorem functionTambara_dimap {A B C D : Type u} (f : C → A) (g : B → D) (q : A → B) (c : C) :
    functionTambara.dimap f g q c = g (q (f c)) := by rfl

@[simp]
theorem functionTambara_strength {C A B : Type u} (q : A → B) (p : C × A) :
    functionTambara.strength C q p = (p.1, q p.2) := by rfl

/-- The first-projection concrete lens on a cartesian product `A × C`. -/
def fstLens (A B C : Type u) : ConcreteLens (A × C) (B × C) A B where
  get := Prod.fst
  put p b := (b, p.2)

@[simp]
theorem fstLens_get (A B C : Type u) (p : A × C) : (fstLens A B C).get p = p.1 := by rfl

@[simp]
theorem fstLens_put (A B C : Type u) (p : A × C) (b : B) :
    (fstLens A B C).put p b = (b, p.2) := by rfl

/-- The monomorphic first-projection lens is lawful. -/
theorem fstLens_lawful (A C : Type u) : LawfulLens (fstLens A A C) where
  get_put _ := by rfl
  put_get _ _ := by rfl
  put_put _ _ _ := rfl

private theorem natBoolFstLens_witness :
    LawfulLens (fstLens ℕ ℕ Bool) ∧
      ((profunctorLensEquivVanLaarhoven.symm
        (profunctorLensEquivVanLaarhoven (fstLens ℕ ℕ Bool).toProfunctorLens)).run
          (fun A B ↦ A → B) functionTambara (fun n ↦ n + 1) (3, true) = (4, true)) := by
  refine ⟨fstLens_lawful ℕ Bool, ?_⟩
  rw [Equiv.symm_apply_apply]
  rfl

/-!
## Part II: Lovász's Finite Relational Structure Product Cancellation Theorem
-/

section Lovasz

open FirstOrder

/-- Post-composition by a first-order structure isomorphism induces an equivalence on hom-sets. -/
def relHomCongrRight {L : FirstOrder.Language.{u, v}}
    {T : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure T] [L.Structure G] [L.Structure H]
    (e : G ≃[L] H) : (T →[L] G) ≃ (T →[L] H) where
  toFun f := e.toHom.comp f
  invFun g := e.symm.toHom.comp g
  left_inv f := by ext t; exact e.symm_apply_apply (f t)
  right_inv g := by ext t; exact e.apply_symm_apply (g t)

/-- Definitional unfolding of `relHomCongrRight` on a homomorphism. -/
@[simp]
theorem relHomCongrRight_apply {L : FirstOrder.Language.{u, v}}
    {T : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure T] [L.Structure G] [L.Structure H]
    (e : G ≃[L] H) (f : T →[L] G) :
    relHomCongrRight e f = e.toHom.comp f := by rfl

/-- Definitional unfolding of `(relHomCongrRight e).symm` on a homomorphism. -/
@[simp]
theorem relHomCongrRight_symm_apply {L : FirstOrder.Language.{u, v}}
    {T : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure T] [L.Structure G] [L.Structure H]
    (e : G ≃[L] H) (g : T →[L] H) :
    (relHomCongrRight e).symm g = e.symm.toHom.comp g := by rfl

/-- Pre-composition by a first-order structure isomorphism induces an equivalence on hom-sets. -/
def relHomCongrLeft {L : FirstOrder.Language.{u, v}}
    {T₁ : Type v₁} {T₂ : Type v₂} {G : Type v₃}
    [L.Structure T₁] [L.Structure T₂] [L.Structure G]
    (e : T₁ ≃[L] T₂) : (T₁ →[L] G) ≃ (T₂ →[L] G) where
  toFun f := f.comp e.symm.toHom
  invFun g := g.comp e.toHom
  left_inv f := by ext t; exact congrArg f (e.symm_apply_apply t)
  right_inv g := by ext t; exact congrArg g (e.apply_symm_apply t)

/-- Definitional unfolding of `relHomCongrLeft` on a homomorphism. -/
@[simp]
theorem relHomCongrLeft_apply {L : FirstOrder.Language.{u, v}}
    {T₁ : Type v₁} {T₂ : Type v₂} {G : Type v₃}
    [L.Structure T₁] [L.Structure T₂] [L.Structure G]
    (e : T₁ ≃[L] T₂) (f : T₁ →[L] G) :
    relHomCongrLeft e f = f.comp e.symm.toHom := by rfl

/-- Definitional unfolding of `(relHomCongrLeft e).symm` on a homomorphism. -/
@[simp]
theorem relHomCongrLeft_symm_apply {L : FirstOrder.Language.{u, v}}
    {T₁ : Type v₁} {T₂ : Type v₂} {G : Type v₃}
    [L.Structure T₁] [L.Structure T₂] [L.Structure G]
    (e : T₁ ≃[L] T₂) (g : T₂ →[L] G) :
    (relHomCongrLeft e).symm g = g.comp e.toHom := by rfl

private theorem finite_langHom {L : FirstOrder.Language.{u, v}}
    (T : Type v₁) (G : Type v₂) [L.Structure T] [L.Structure G]
    [Finite T] [Finite G] : Finite (T →[L] G) :=
  Finite.of_injective (fun f : T →[L] G ↦ (f : T → G))
    (fun _ _ h ↦ FirstOrder.Language.Hom.ext (congrFun h))

/-- Multiplicativity of homomorphism counts into a direct product of finite first-order
structures. -/
theorem natCard_hom_prod {L : FirstOrder.Language.{u, v}}
    (T : Type v₁) (G : Type v₂) (H : Type v₃)
    [L.Structure T] [L.Structure G] [L.Structure H]
    [Finite T] [Finite G] [Finite H] :
    Nat.card (T →[L] G × H) = Nat.card (T →[L] G) * Nat.card (T →[L] H) := by
  have : Finite (T →[L] G) := finite_langHom T G
  have : Finite (T →[L] H) := finite_langHom T H
  rw [Nat.card_congr (FirstOrder.Language.Hom.prodEquiv (L := L) (P := T) (M := G) (N := H)),
    Nat.card_prod]

/-- Power law for homomorphism counts into a `k`-th direct power `Fin k → G` of a finite
first-order structure. -/
theorem natCard_hom_pow {L : FirstOrder.Language.{u, v}}
    (T : Type v₁) (G : Type v₂) (k : ℕ)
    [L.Structure T] [L.Structure G] [Finite T] [Finite G] :
    Nat.card (T →[L] (Fin k → G)) = Nat.card (T →[L] G) ^ k := by
  classical
  have : Finite (T →[L] G) := finite_langHom T G
  have : Fintype (T →[L] G) := Fintype.ofFinite _
  rw [Nat.card_congr
      (FirstOrder.Language.Hom.piEquiv (L := L) (P := T) (M := fun _ : Fin k ↦ G)),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi_const]

/-! ### Kernel-Quotient Factorization and Strong Induction for Lovász's Theorem -/

@[instance_reducible]
private def relQuotStructure {L : FirstOrder.Language.{u, v}} [hrel : L.IsRelational]
    (T : Type w) [L.Structure T] (θ : Setoid T) : L.Structure (Quotient θ) where
  funMap f := (hrel _).elim f
  RelMap r y := ∃ x : Fin _ → T,
    FirstOrder.Language.Structure.RelMap r x ∧ (fun i ↦ Quotient.mk θ (x i)) = y

private abbrev RelQuotHom (L : FirstOrder.Language.{u, v}) [L.IsRelational]
    (T : Type v₁) [L.Structure T] (θ : Setoid T) (G : Type v₂) [L.Structure G] :
    Type (max v₁ v₂) :=
  @FirstOrder.Language.Hom L (Quotient θ) G (relQuotStructure T θ) _

private abbrev InjLangHom (L : FirstOrder.Language.{u, v})
    (T : Type v₁) (G : Type v₂) [L.Structure T] [L.Structure G] : Type (max v₁ v₂) :=
  { f : T →[L] G // Function.Injective f }

private abbrev InjRelQuotHom (L : FirstOrder.Language.{u, v}) [L.IsRelational]
    (T : Type v₁) [L.Structure T] (θ : Setoid T) (G : Type v₂) [L.Structure G] :
    Type (max v₁ v₂) :=
  { f : RelQuotHom L T θ G // Function.Injective f }

private def relQuotHomMk {L : FirstOrder.Language.{u, v}} [hrel : L.IsRelational]
    (T : Type w) [L.Structure T] (θ : Setoid T) :
    @FirstOrder.Language.Hom L T (Quotient θ) _ (relQuotStructure T θ) :=
  let _ : L.Structure (Quotient θ) := relQuotStructure T θ
  { toFun := Quotient.mk θ
    map_fun' := fun f ↦ (hrel _).elim f
    map_rel' := fun _ x hx ↦ ⟨x, hx, rfl⟩ }

private def injHomCongrLeft {L : FirstOrder.Language.{u, v}}
    {T₁ : Type v₁} {T₂ : Type v₂} {G : Type v₃}
    [L.Structure T₁] [L.Structure T₂] [L.Structure G]
    (e : T₁ ≃[L] T₂) :
    InjLangHom L T₁ G ≃ InjLangHom L T₂ G where
  toFun f := ⟨relHomCongrLeft e f.1, f.2.comp e.symm.injective⟩
  invFun g := ⟨(relHomCongrLeft e).symm g.1, g.2.comp e.injective⟩
  left_inv f := Subtype.ext ((relHomCongrLeft e).left_inv f.1)
  right_inv g := Subtype.ext ((relHomCongrLeft e).right_inv g.1)

private def relQuotBotIso {L : FirstOrder.Language.{u, v}} [hrel : L.IsRelational]
    (T : Type w) [L.Structure T] :
    @FirstOrder.Language.Equiv L T (Quotient (⊥ : Setoid T)) _ (relQuotStructure T ⊥) :=
  let _ : L.Structure (Quotient (⊥ : Setoid T)) := relQuotStructure T ⊥
  { toEquiv :=
      { toFun := Quotient.mk ⊥
        invFun := Quotient.lift id (fun _ _ h ↦ h)
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl) }
    map_fun' := fun f ↦ (hrel _).elim f
    map_rel' := fun r x ↦ by
      constructor
      · rintro ⟨x', hx', hxeq⟩
        have hxx' : x' = x := by
          funext i
          exact Quotient.exact (congrFun hxeq i)
        rwa [← hxx']
      · intro hx; exact ⟨x, hx, rfl⟩ }

private def kerFactorTo {L : FirstOrder.Language.{u, v}} [hrel : L.IsRelational]
    {T : Type v₁} {G : Type v₂} [L.Structure T] [L.Structure G]
    (f : T →[L] G) :
    Σ (θ : Setoid T), InjRelQuotHom L T θ G :=
  let _ : L.Structure (Quotient (Setoid.ker f)) := relQuotStructure T (Setoid.ker f)
  ⟨Setoid.ker f,
    ⟨⟨Setoid.kerLift f, fun fn ↦ (hrel _).elim fn, by
        intro n r y hy
        rcases hy with ⟨x, hx, rfl⟩
        have hcomp : Setoid.kerLift f ∘ (fun i ↦ Quotient.mk (Setoid.ker f) (x i)) =
            f ∘ x := by funext i; exact Setoid.kerLift_mk f (x i)
        rw [hcomp]
        exact f.map_rel r x hx⟩,
      Setoid.kerLift_injective f⟩⟩

private def kerFactorFrom {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    {T : Type v₁} {G : Type v₂} [L.Structure T] [L.Structure G]
    (p : Σ (θ : Setoid T), InjRelQuotHom L T θ G) : T →[L] G :=
  let _ : L.Structure (Quotient p.1) := relQuotStructure T p.1
  p.2.1.comp (relQuotHomMk T p.1)

private theorem injRelQuotHom_heq {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    {T : Type v₁} {G : Type v₂} [L.Structure T] [L.Structure G]
    {θ₁ θ₂ : Setoid T} (hθ : θ₁ = θ₂)
    {g₁ : InjRelQuotHom L T θ₁ G} {g₂ : InjRelQuotHom L T θ₂ G}
    (hfun : ∀ a : T, g₁.1 (Quotient.mk θ₁ a) = g₂.1 (Quotient.mk θ₂ a)) :
    HEq g₁ g₂ := by
  subst hθ
  refine heq_of_eq (Subtype.ext ?_)
  let _ : L.Structure (Quotient θ₁) := relQuotStructure T θ₁
  exact FirstOrder.Language.Hom.ext (fun q ↦ Quotient.inductionOn q hfun)

private def kerFactorEquiv {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (T : Type v₁) (G : Type v₂) [L.Structure T] [L.Structure G] :
    (T →[L] G) ≃ Σ (θ : Setoid T), InjRelQuotHom L T θ G where
  toFun := kerFactorTo
  invFun := kerFactorFrom
  left_inv f := FirstOrder.Language.Hom.ext (fun t ↦ Setoid.kerLift_mk f t)
  right_inv := by
    rintro ⟨θ, ⟨g, hg⟩⟩
    let _ : L.Structure (Quotient θ) := relQuotStructure T θ
    have hθ : Setoid.ker (g ∘ Quotient.mk θ) = θ := by
      ext a b
      change g (Quotient.mk θ a) = g (Quotient.mk θ b) ↔ θ.r a b
      rw [hg.eq_iff]
      exact Quotient.eq
    refine Sigma.ext hθ (injRelQuotHom_heq hθ fun a ↦ ?_)
    exact Setoid.kerLift_mk (g ∘ Quotient.mk θ) a

private theorem card_quotient_lt_of_ne_bot {α : Type w} [Fintype α]
    (θ : Setoid α) [DecidableRel θ.r] (hθ : θ ≠ ⊥) :
    Fintype.card (Quotient θ) < Fintype.card α := by
  have hnotinj : ¬ Function.Injective (Quotient.mk θ) := by
    intro hinj
    apply hθ
    ext a b
    exact ⟨fun hab ↦ hinj (Quotient.sound hab), fun hab ↦ hab ▸ θ.refl a⟩
  have hle := Fintype.card_le_of_surjective (Quotient.mk θ) Quotient.exists_rep
  refine lt_of_le_of_ne hle fun heq ↦ hnotinj ?_
  exact ((Fintype.bijective_iff_surjective_and_card (Quotient.mk θ)).mpr
    ⟨Quotient.exists_rep, heq.symm⟩).1

private theorem natCard_hom_eq_sum_injRelQuotHom {L : FirstOrder.Language.{u, v}}
    [L.IsRelational] (T : Type v₁) (G : Type v₂) [L.Structure T] [L.Structure G]
    [Fintype (Setoid T)] (hfinInj : ∀ θ : Setoid T, Fintype (InjRelQuotHom L T θ G)) :
    Nat.card (T →[L] G) = ∑ θ : Setoid T, Nat.card (InjRelQuotHom L T θ G) := by
  rw [Nat.card_congr (kerFactorEquiv T G), Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun θ _ ↦ Nat.card_eq_fintype_card.symm

private theorem natCard_injHom_eq {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    {G : Type v₁} {H : Type v₂} [L.Structure G] [L.Structure H]
    [Finite G] [Finite H]
    (hcount : ∀ (T : Type) [L.Structure T] [Finite T],
      Nat.card (T →[L] G) = Nat.card (T →[L] H)) :
    ∀ (n : ℕ) (T : Type) [L.Structure T] [Fintype T],
      Fintype.card T = n →
      Nat.card (InjLangHom L T G) = Nat.card (InjLangHom L T H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ hn
    classical
    -- Step 1: Establish finiteness of `Setoid T` and injective quotient-hom sets.
    have hfinSetoid : Finite (Setoid T) :=
      Finite.of_injective (fun θ : Setoid T ↦ θ.r)
        (fun _ _ h ↦ Setoid.ext (fun a b ↦ iff_of_eq (congrFun₂ h a b)))
    have : Fintype (Setoid T) := Fintype.ofFinite _
    have hfinInjG : ∀ θ : Setoid T, Finite (InjRelQuotHom L T θ G) := fun θ ↦ by
      let _ : L.Structure (Quotient θ) := relQuotStructure T θ
      have : Finite (Quotient θ →[L] G) := finite_langHom (Quotient θ) G
      exact inferInstance
    have hfinInjH : ∀ θ : Setoid T, Finite (InjRelQuotHom L T θ H) := fun θ ↦ by
      let _ : L.Structure (Quotient θ) := relQuotStructure T θ
      have : Finite (Quotient θ →[L] H) := finite_langHom (Quotient θ) H
      exact inferInstance
    have hFintypeG : ∀ θ : Setoid T, Fintype (InjRelQuotHom L T θ G) :=
      fun θ ↦ @Fintype.ofFinite _ (hfinInjG θ)
    have hFintypeH : ∀ θ : Setoid T, Fintype (InjRelQuotHom L T θ H) :=
      fun θ ↦ @Fintype.ofFinite _ (hfinInjH θ)
    -- Step 2: Decompose `Nat.card (T →[L] G)` and `Nat.card (T →[L] H)` by kernel quotients.
    have htot :
        ∑ θ : Setoid T, Nat.card (InjRelQuotHom L T θ G) =
        ∑ θ : Setoid T, Nat.card (InjRelQuotHom L T θ H) := by
      rw [← natCard_hom_eq_sum_injRelQuotHom T G hFintypeG,
        ← natCard_hom_eq_sum_injRelQuotHom T H hFintypeH]
      exact hcount T
    -- Step 3: Cancel strictly smaller quotients `θ ≠ ⊥` by strong induction and transport `⊥`.
    have hbotMem : (⊥ : Setoid T) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hbotMem, ← Finset.add_sum_erase _ _ hbotMem] at htot
    have hrest :
        ∑ θ ∈ Finset.univ.erase (⊥ : Setoid T), Nat.card (InjRelQuotHom L T θ G) =
        ∑ θ ∈ Finset.univ.erase (⊥ : Setoid T), Nat.card (InjRelQuotHom L T θ H) := by
      refine Finset.sum_congr rfl fun θ hθmem ↦ ?_
      have hlt : Fintype.card (Quotient θ) < n :=
        hn ▸ card_quotient_lt_of_ne_bot θ (Finset.ne_of_mem_erase hθmem)
      let _ : L.Structure (Quotient θ) := relQuotStructure T θ
      exact ih (Fintype.card (Quotient θ)) hlt (Quotient θ) rfl
    rw [hrest] at htot
    let _ : L.Structure (Quotient (⊥ : Setoid T)) := relQuotStructure T ⊥
    have heBot : T ≃[L] Quotient (⊥ : Setoid T) := relQuotBotIso T
    rw [Nat.card_congr (injHomCongrLeft heBot (G := G)),
      Nat.card_congr (injHomCongrLeft heBot (G := H))]
    exact Nat.add_right_cancel htot

private noncomputable def relStructIsoOfTwoInjHoms {L : FirstOrder.Language.{u, v}}
    [hrel : L.IsRelational] {G : Type v₁} {H : Type v₂}
    [L.Structure G] [L.Structure H] [Finite G] [Finite H]
    (f : InjLangHom L G H) (g : InjLangHom L H G) :
    G ≃[L] H := by
  classical
  -- Step 1: Promote `f` to a bijection using mutual injectivity between finite carriers.
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Fintype H := Fintype.ofFinite _
  have hcard : Fintype.card G = Fintype.card H :=
    le_antisymm (Fintype.card_le_of_injective f.1 f.2)
      (Fintype.card_le_of_injective g.1 g.2)
  have hfbij : Function.Bijective f.1 :=
    (Fintype.bijective_iff_injective_and_card f.1).mpr ⟨f.2, hcard⟩
  refine ⟨Equiv.ofBijective f.1 hfbij, fun fn ↦ (hrel _).elim fn,
    fun {n} r x ↦ ⟨fun hfx ↦ ?_, f.1.map_rel r x⟩⟩
  -- Step 2: Show `f` reflects `r` by cardinality equality on relation tuples.
  let RG : Finset (Fin n → G) :=
    Finset.univ.filter (fun u ↦ FirstOrder.Language.Structure.RelMap r u)
  let RH : Finset (Fin n → H) :=
    Finset.univ.filter (fun u ↦ FirstOrder.Language.Structure.RelMap r u)
  let φG : (Fin n → G) → (Fin n → H) := fun u ↦ f.1 ∘ u
  let φH : (Fin n → H) → (Fin n → G) := fun u ↦ g.1 ∘ u
  have hφG_inj : Function.Injective φG := fun _ _ hu ↦ funext fun i ↦ f.2 (congrFun hu i)
  have hφH_inj : Function.Injective φH := fun _ _ hu ↦ funext fun i ↦ g.2 (congrFun hu i)
  have hsubG : RG.image φG ⊆ RH := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.1.map_rel r u (Finset.mem_filter.mp hu).2⟩
  have hsubH : RH.image φH ⊆ RG := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.1.map_rel r u (Finset.mem_filter.mp hu).2⟩
  have hcardH : RH.card ≤ RG.card := by
    calc RH.card = (RH.image φH).card := (Finset.card_image_of_injective RH hφH_inj).symm
      _ ≤ RG.card := Finset.card_le_card hsubH
  have himgEq : RG.image φG = RH :=
    Finset.eq_of_subset_of_card_le hsubG (by
      rw [Finset.card_image_of_injective RG hφG_inj]; exact hcardH)
  have hmem : φG x ∈ RG.image φG :=
    himgEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
  rcases Finset.mem_image.mp hmem with ⟨u, hu, hux⟩
  rw [← hφG_inj hux]
  exact (Finset.mem_filter.mp hu).2

private theorem exists_injHom_of_homCount {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    {G : Type v₁} {H : Type v₂} [L.Structure G] [L.Structure H]
    [Finite G] [Finite H]
    (hcount : ∀ (T : Type) [L.Structure T] [Finite T],
      Nat.card (T →[L] G) = Nat.card (T →[L] H)) :
    Nonempty (InjLangHom L G H) := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let _ : L.Structure (Fin (Fintype.card G)) := e.inducedStructure
  let eG : G ≃[L] Fin (Fintype.card G) := e.inducedStructureEquiv
  have hposG : 0 < Nat.card (InjLangHom L (Fin (Fintype.card G)) G) := by
    have : Finite (Fin (Fintype.card G) →[L] G) := finite_langHom _ G
    have : Finite (InjLangHom L (Fin (Fintype.card G)) G) := inferInstance
    have : Nonempty (InjLangHom L (Fin (Fintype.card G)) G) :=
      ⟨⟨eG.symm.toHom, eG.symm.injective⟩⟩
    exact Nat.card_pos
  have hGHcard :
      Nat.card (InjLangHom L (Fin (Fintype.card G)) H) =
        Nat.card (InjLangHom L (Fin (Fintype.card G)) G) :=
    (natCard_injHom_eq hcount (Fintype.card (Fin (Fintype.card G)))
      (Fin (Fintype.card G)) rfl).symm
  rcases (Nat.card_pos_iff.mp (hGHcard.symm ▸ hposG)).1 with ⟨f₀⟩
  exact ⟨injHomCongrLeft eG.symm f₀⟩

/-- **Lovász's homomorphism-counting isomorphism theorem (1967).**
Two finite relational `FirstOrder.Language` structures with the same number of homomorphisms from
every finite structure in `Type 0` over the same relational language are isomorphic. -/
theorem lovasz_homCount_iso {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    {G : Type v₁} {H : Type v₂} [L.Structure G] [L.Structure H]
    [Finite G] [Finite H]
    (hcount : ∀ (T : Type) [L.Structure T] [Finite T],
      Nat.card (T →[L] G) = Nat.card (T →[L] H)) :
    Nonempty (G ≃[L] H) := by
  rcases exists_injHom_of_homCount hcount with ⟨f⟩
  rcases exists_injHom_of_homCount (fun T _ _ ↦ (hcount T).symm) with ⟨g⟩
  exact ⟨relStructIsoOfTwoInjHoms f g⟩

/-- **Lovász's `k`-th root uniqueness theorem for finite relational structures (1967).**
If `1 ≤ k` and `(Fin k → G) ≃[L] (Fin k → H)` for finite relational structures `G, H`, then
`G ≃[L] H`. -/
theorem lovasz_finiteCartesianProduct_kthRootUnique {L : FirstOrder.Language.{u, v}}
    [L.IsRelational] {G : Type v₁} {H : Type v₂}
    [L.Structure G] [L.Structure H] [Finite G] [Finite H]
    {k : ℕ} (hk : 1 ≤ k)
    (hiso : Nonempty ((Fin k → G) ≃[L] (Fin k → H))) :
    Nonempty (G ≃[L] H) := by
  rcases hiso with ⟨e⟩
  refine lovasz_homCount_iso fun T _ _ ↦ ?_
  have hpow : Nat.card (T →[L] G) ^ k = Nat.card (T →[L] H) ^ k := by
    rw [← natCard_hom_pow T G k, ← natCard_hom_pow T H k]
    exact Nat.card_congr (relHomCongrRight (T := T) e)
  exact Nat.pow_left_injective (by omega : k ≠ 0) hpow

/-- **Lovász's left cancellation theorem for direct products of finite relational structures.**
If `A × G ≃[L] A × H` and every finite structure admitting a homomorphism into `G` or `H` also
admits a homomorphism into `A`, then `G ≃[L] H`. -/
theorem lovasz_finiteCartesianProduct_leftCancel {L : FirstOrder.Language.{u, v}}
    [L.IsRelational] {A : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure A] [L.Structure G] [L.Structure H]
    [Finite A] [Finite G] [Finite H]
    (hA : ∀ (T : Type) [L.Structure T] [Finite T],
      (Nonempty (T →[L] G) ∨ Nonempty (T →[L] H)) → Nonempty (T →[L] A))
    (hiso : Nonempty (A × G ≃[L] A × H)) :
    Nonempty (G ≃[L] H) := by
  rcases hiso with ⟨e⟩
  refine lovasz_homCount_iso fun T _ _ ↦ ?_
  have : Finite (T →[L] A) := finite_langHom T A
  have : Finite (T →[L] G) := finite_langHom T G
  have : Finite (T →[L] H) := finite_langHom T H
  by_cases hne : Nonempty (T →[L] G) ∨ Nonempty (T →[L] H)
  · have : Nonempty (T →[L] A) := hA T hne
    have hpos : 0 < Nat.card (T →[L] A) := Nat.card_pos
    have hprod :
        Nat.card (T →[L] A) * Nat.card (T →[L] G) =
          Nat.card (T →[L] A) * Nat.card (T →[L] H) := by
      rw [← natCard_hom_prod T A G, ← natCard_hom_prod T A H]
      exact Nat.card_congr (relHomCongrRight (T := T) e)
    exact Nat.mul_left_cancel hpos hprod
  · push Not at hne
    have : IsEmpty (T →[L] G) := hne.1
    have : IsEmpty (T →[L] H) := hne.2
    have : Fintype (T →[L] G) := Fintype.ofFinite _
    have : Fintype (T →[L] H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_eq_zero, Fintype.card_eq_zero]

/-- Corollary: left cancellation holds whenever there exist homomorphisms `G →[L] A` and
`H →[L] A`. -/
theorem lovasz_finiteCartesianProduct_leftCancel_of_homs {L : FirstOrder.Language.{u, v}}
    [L.IsRelational] {A : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure A] [L.Structure G] [L.Structure H]
    [Finite A] [Finite G] [Finite H]
    (hGA : Nonempty (G →[L] A)) (hHA : Nonempty (H →[L] A))
    (hiso : Nonempty (A × G ≃[L] A × H)) :
    Nonempty (G ≃[L] H) := by
  rcases hGA with ⟨fGA⟩
  rcases hHA with ⟨fHA⟩
  refine lovasz_finiteCartesianProduct_leftCancel (fun T _ _ h ↦ ?_) hiso
  rcases h with hG | hH
  · rcases hG with ⟨fTG⟩; exact ⟨fGA.comp fTG⟩
  · rcases hH with ⟨fTH⟩; exact ⟨fHA.comp fTH⟩

/-- Corollary: left cancellation holds whenever `A` has a universal reflexive loop element
`a : A` satisfying `RelMap r (fun _ ↦ a)` for every relation symbol `r`. -/
theorem lovasz_finiteCartesianProduct_leftCancel_of_loop {L : FirstOrder.Language.{u, v}}
    [hrel : L.IsRelational] {A : Type v₁} {G : Type v₂} {H : Type v₃}
    [L.Structure A] [L.Structure G] [L.Structure H]
    [Finite A] [Finite G] [Finite H]
    (hloop : ∃ a : A, ∀ {n : ℕ} (r : L.Relations n),
      FirstOrder.Language.Structure.RelMap r (fun _ : Fin n ↦ a))
    (hiso : Nonempty (A × G ≃[L] A × H)) :
    Nonempty (G ≃[L] H) := by
  rcases hloop with ⟨a, ha⟩
  refine lovasz_finiteCartesianProduct_leftCancel (fun T _ _ _ ↦ ?_) hiso
  exact ⟨⟨fun _ ↦ a, fun f ↦ (hrel _).elim f, fun r _ _ ↦ ha r⟩⟩

/-! ### Non-vacuity witnesses for Part II -/

/-- Relation symbol family for directed graphs with a single binary edge relation. -/
inductive DigraphRel : ℕ → Type
  | edge : DigraphRel 2

/-- The first-order relational language of directed graphs with a single binary edge relation. -/
@[expose]
def digraphLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := DigraphRel

/-- `digraphLang` is a relational first-order language. -/
theorem digraphLang_isRelational : digraphLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Two-vertex carrier type for the loopless complete symmetric digraph `K₂`. -/
inductive CompleteTwoVertex : Type
  | v0 : CompleteTwoVertex
  | v1 : CompleteTwoVertex

/-- Equivalence between `CompleteTwoVertex` and `Bool`. -/
def CompleteTwoVertex.equivBool : CompleteTwoVertex ≃ Bool where
  toFun
    | .v0 => false
    | .v1 => true
  invFun
    | false => .v0
    | true => .v1
  left_inv
    | .v0 => rfl
    | .v1 => rfl
  right_inv
    | false => rfl
    | true => rfl

@[simp]
theorem CompleteTwoVertex.equivBool_v0 : CompleteTwoVertex.equivBool .v0 = false := by rfl

@[simp]
theorem CompleteTwoVertex.equivBool_v1 : CompleteTwoVertex.equivBool .v1 = true := by rfl

@[simp]
theorem CompleteTwoVertex.equivBool_symm_false :
    CompleteTwoVertex.equivBool.symm false = .v0 := by rfl

@[simp]
theorem CompleteTwoVertex.equivBool_symm_true :
    CompleteTwoVertex.equivBool.symm true = .v1 := by rfl

/-- `CompleteTwoVertex` is finite. -/
instance CompleteTwoVertex.instFinite : Finite CompleteTwoVertex :=
  Finite.of_equiv Bool CompleteTwoVertex.equivBool.symm

/-- The loopless complete symmetric digraph `K₂` as a `digraphLang`-structure on
`CompleteTwoVertex`. -/
instance CompleteTwoVertex.instDigraphStructure : digraphLang.Structure CompleteTwoVertex where
  funMap f := PEmpty.elim f
  RelMap
    | .edge, x => x 0 ≠ x 1

private theorem lovasz_digraph_nonvacuity_witness :
    Nonempty (CompleteTwoVertex ≃[digraphLang] CompleteTwoVertex) ∧
      Nonempty (PUnit.{1} × CompleteTwoVertex ≃[digraphLang] PUnit.{1} × CompleteTwoVertex) := by
  let _ : digraphLang.IsRelational := digraphLang_isRelational
  have h1 : Nonempty ((Fin 2 → CompleteTwoVertex) ≃[digraphLang] (Fin 2 → CompleteTwoVertex)) :=
    ⟨FirstOrder.Language.Equiv.refl digraphLang _⟩
  have h2 : Nonempty (PUnit.{1} × CompleteTwoVertex ≃[digraphLang]
      PUnit.{1} × CompleteTwoVertex) :=
    ⟨FirstOrder.Language.Equiv.refl digraphLang _⟩
  have hloop : ∃ a : PUnit.{1}, ∀ {n : ℕ} (r : digraphLang.Relations n),
      FirstOrder.Language.Structure.RelMap r (fun _ : Fin n ↦ a) :=
    ⟨PUnit.unit, fun _ ↦ trivial⟩
  have hroot := lovasz_finiteCartesianProduct_kthRootUnique (hk := by decide) h1
  have hcancel := lovasz_finiteCartesianProduct_leftCancel_of_loop hloop h2
  exact ⟨hroot.elim (fun _ ↦ hcancel), h2⟩

end Lovasz

end PaperLib.Data.Prod.TambaraLovaszCancel
end
