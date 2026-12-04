/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.Idempotents.Hom
public import TauCeti.RingTheory.Idempotents.Matrix

import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Peirce Decompositions and Linear Categories of Projective Ideals

For a semiring or ring `A`, a compatible commutative base ring `k`, and an idempotent element or
complete orthogonal family of idempotents in `A`, this module builds on the canonical idempotent
ideal, corner, and Peirce APIs of `TauCeti` (`Ideal.span {e}`, `TauCeti.cornerSubmodule`,
`TauCeti.spanSingletonHomEquivCorner`, `CompleteOrthogonalIdempotents.isInternal_span_singleton`,
`Matrix.isIdempotentElem_single_one`, `Matrix.cornerSingleOneEquiv`) to develop the Peirce
linear category $\mathcal{L}(A, e)$ and its one-sided direct-sum and matrix corner
identifications under standard Lean axioms:

1. **Composition and one-sided Peirce ideal equivalences (`RingTheory`)**:
   the three-idempotent composition identity `RingTheory.spanSingletonHomEquivCorner_comp`
   intertwining `LinearMap.comp` with reversed corner multiplication, the bundled one-sided left
   `A`-module Peirce isomorphism `RingTheory.peirceLeftModuleEquiv`
   ($A \simeq_A \bigoplus_i A e_i$) without requiring `[DecidableEq I]`, and the general
   (diagonal and off-diagonal) matrix corner identification `RingTheory.matrixSingleCornerEquiv`
   ($E_{ii} M_n(k) E_{jj} \simeq_k k$) compatible with `Matrix.cornerSingleOneEquiv`.
2. **Peirce `k`-linear category (`CategoryTheory.PeirceModuleCat`)**:
   the full linear category on principal left ideals `(Ideal.span {e i} : Ideal A)`, equipped with
   `Category`, `Preadditive`, `Linear k`, `homLinearEquiv`, `homEquivCorner`, identity and
   composition corner formulas (`val_homEquivCorner_id`, `val_homEquivCorner_comp`), and concrete
   non-commutative $2 \times 2$ matrix results (`matrixFinTwoHomEquiv`,
   `finrank_hom_matrix_fin_two`, `matrix_fin_two_mul_comm_ne`).

## Main definitions

* `RingTheory.peirceLeftModuleEquiv`: bundled left `A`-module Peirce equivalence
  `A ≃ₗ[A] ⨁ i : I, ↥(Ideal.span {e i} : Ideal A)`.
* `RingTheory.matrixSingleCornerEquiv`: entrywise identification
  `TauCeti.cornerSubmodule k (Matrix.single i i 1) (Matrix.single j j 1) ≃ₗ[k] k`.
* `CategoryTheory.PeirceModuleCat`, `CategoryTheory.PeirceModuleCat.Hom`: objects and morphisms
  of the Peirce `k`-linear category $\mathcal{L}(A, e)$.
* `CategoryTheory.PeirceModuleCat.homEquiv`, `CategoryTheory.PeirceModuleCat.homAddEquiv`,
  `CategoryTheory.PeirceModuleCat.homLinearEquiv`,
  `CategoryTheory.PeirceModuleCat.homEquivCorner`: canonical equivalences on morphism spaces of
  `PeirceModuleCat`.
* `CategoryTheory.PeirceModuleCat.matrixFinTwoHomEquiv`: entrywise identification of morphism
  spaces in `PeirceModuleCat` on $M_2(k)$ with `k`.

## Main results

* `RingTheory.spanSingletonHomEquivCorner_comp`: reversed multiplicative composition for
  `TauCeti.spanSingletonHomEquivCorner` across three principal left ideals.
* `RingTheory.peirceLeftModuleEquiv_apply`, `RingTheory.peirceLeftModuleEquiv_symm_apply`:
  component and summation formulas for the one-sided left `A`-module Peirce decomposition.
* `RingTheory.matrixSingleCornerEquiv_diag`: diagonal agreement of `matrixSingleCornerEquiv`
  with `Matrix.cornerSingleOneEquiv`.
* `CategoryTheory.PeirceModuleCat.val_homEquivCorner_apply`,
  `CategoryTheory.PeirceModuleCat.val_homEquivCorner_id`,
  `CategoryTheory.PeirceModuleCat.val_homEquivCorner_comp`: evaluation, identity, and composition
  formulas for `homEquivCorner`.
* `CategoryTheory.PeirceModuleCat.finrank_hom_matrix_fin_two`,
  `CategoryTheory.PeirceModuleCat.matrix_fin_two_mul_comm_ne`: concrete rank-`1` hom spaces and
  non-commutativity on $M_2(k)$.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer-Verlag, New York, 2001, Section 21, doi:10.1007/978-1-4419-8616-0.
* B. Mitchell, *Rings with Several Objects*, Adv. Math. 8 (1972), 1–161, Section 7,
  doi:10.1016/0001-8708(72)90002-3.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511623608.
-/

public noncomputable section

namespace RingTheory

universe w u

/-! ### Reversed composition and one-sided Peirce ideal equivalence -/

section CompositionAndDirectSum

/-- Composition of `A`-linear maps `A e₁ → A e₂ → A e₃` corresponds under
`TauCeti.spanSingletonHomEquivCorner` to reversed multiplication `(φ e₁) * (ψ e₂)`. -/
theorem spanSingletonHomEquivCorner_comp {k : Type w} [CommSemiring k] {A : Type u} [Semiring A]
    [Algebra k A] {e₁ e₂ e₃ : A} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (φ : (Ideal.span {e₁} : Ideal A) →ₗ[A] (Ideal.span {e₂} : Ideal A))
    (ψ : (Ideal.span {e₂} : Ideal A) →ₗ[A] (Ideal.span {e₃} : Ideal A)) :
    (TauCeti.spanSingletonHomEquivCorner (k := k) he₁ (ψ.comp φ) : A) =
      (TauCeti.spanSingletonHomEquivCorner (k := k) he₁ φ : A) *
        (TauCeti.spanSingletonHomEquivCorner (k := k) he₂ ψ : A) := by
  simp only [TauCeti.coe_spanSingletonHomEquivCorner_apply, LinearMap.comp_apply]
  exact TauCeti.coe_apply_eq_mul_apply_generator he₂ ψ (φ (TauCeti.spanSingletonGenerator e₁))

open scoped DirectSum

variable {I : Type*} [Fintype I] {A : Type u} [Semiring A] {e : I → A}

/-- One-sided Peirce decomposition `A ≃ₗ[A] ⨁ i : I, ↥(Ideal.span {e i} : Ideal A)` as left
`A`-modules for a complete orthogonal family of idempotents `e : I → A`, built from
`CompleteOrthogonalIdempotents.isInternal_span_singleton`. -/
def peirceLeftModuleEquiv (he : CompleteOrthogonalIdempotents e) :
    A ≃ₗ[A] ⨁ i : I, ↥(Ideal.span {e i} : Ideal A) :=
  let _ : DecidableEq I := Classical.decEq I
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun i : I ↦ (Ideal.span {e i} : Ideal A))
    he.isInternal_span_singleton).symm

/-- The inverse of `peirceLeftModuleEquiv he` sums all summand elements in `A`. -/
@[simp, grind =]
theorem peirceLeftModuleEquiv_symm_apply (he : CompleteOrthogonalIdempotents e)
    (f : ⨁ i : I, ↥(Ideal.span {e i} : Ideal A)) :
    (peirceLeftModuleEquiv he).symm f = ∑ i : I, (f i : A) := by
  classical
  change DirectSum.coeLinearMap (fun i : I ↦ (Ideal.span {e i} : Ideal A)) f = ∑ i : I, (f i : A)
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hnot ↦ by
    rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero]

/-- The `i`-th summand of `peirceLeftModuleEquiv he a` equals `a * e i`. -/
@[simp, grind =]
theorem peirceLeftModuleEquiv_apply (he : CompleteOrthogonalIdempotents e) (a : A) (i : I) :
    ((peirceLeftModuleEquiv he a i : (Ideal.span {e i} : Ideal A)) : A) = a * e i := by
  let f := peirceLeftModuleEquiv he a
  have hsum : ∑ j : I, (f j : A) = a :=
    (peirceLeftModuleEquiv_symm_apply he f).symm.trans
      ((peirceLeftModuleEquiv he).symm_apply_apply a)
  calc
    (f i : A) = (f i : A) * e i :=
      ((TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp (f i).2).symm
    _ = ∑ j : I, (f j : A) * e i := by
      symm
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (f j).2
      rw [← hr, mul_assoc, he.ortho hji, mul_zero]
    _ = (∑ j : I, (f j : A)) * e i := (Finset.sum_mul _ _ _).symm
    _ = a * e i := by rw [hsum]

end CompositionAndDirectSum

/-! ### Corner identification of diagonal matrix unit pairs -/

section MatrixCorners

/-- Extracting the `(i, j)` matrix entry identifies the corner `k`-submodule
`TauCeti.cornerSubmodule k (Matrix.single i i 1) (Matrix.single j j 1)` (diagonal or
off-diagonal) with `k`. -/
@[expose]
def matrixSingleCornerEquiv (k : Type w) [CommSemiring k] {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) :
    TauCeti.cornerSubmodule k (Matrix.single i i (1 : k)) (Matrix.single j j (1 : k)) ≃ₗ[k] k where
  toFun M := (M : Matrix n n k) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨Matrix.single i j c, by
    rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range]
    exact ⟨Matrix.single i j c, by simp [LinearMap.mulLeftRight_apply]⟩⟩
  left_inv M := by
    rcases M with ⟨M, hM⟩
    rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hM
    rcases hM with ⟨Y, rfl⟩
    apply Subtype.ext
    simp [LinearMap.mulLeftRight_apply]
  right_inv c := by simp

/-- Forward evaluation of `RingTheory.matrixSingleCornerEquiv` extracts entry `(i, j)`. -/
@[simp, grind =]
theorem matrixSingleCornerEquiv_apply (k : Type w) [CommSemiring k]
    {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (M : TauCeti.cornerSubmodule k (Matrix.single i i (1 : k)) (Matrix.single j j (1 : k))) :
    matrixSingleCornerEquiv k i j M = (M : Matrix n n k) i j := by rfl

/-- Inverse of `RingTheory.matrixSingleCornerEquiv` embeds `c : k` as `Matrix.single i j c`. -/
@[simp, grind =]
theorem val_matrixSingleCornerEquiv_symm_apply (k : Type w) [CommSemiring k]
    {n : Type*} [Fintype n] [DecidableEq n] (i j : n) (c : k) :
    ((matrixSingleCornerEquiv k i j).symm c : Matrix n n k) = Matrix.single i j c := by rfl

/-- On diagonal pairs `i = j`, `RingTheory.matrixSingleCornerEquiv` agrees with `TauCeti`'s
`Matrix.cornerSingleOneEquiv i` under `IsIdempotentElem.cornerLinearEquivCornerSubmodule`. -/
theorem matrixSingleCornerEquiv_diag (k : Type w) [CommSemiring k]
    {n : Type*} [Fintype n] [DecidableEq n] (i : n)
    (x : (Matrix.isIdempotentElem_single_one (α := k) i).Corner) :
    matrixSingleCornerEquiv k i i
        ((Matrix.isIdempotentElem_single_one i).cornerLinearEquivCornerSubmodule x) =
      Matrix.cornerSingleOneEquiv i x := by
  rw [matrixSingleCornerEquiv_apply, IsIdempotentElem.coe_cornerLinearEquivCornerSubmodule_apply,
    Matrix.cornerSingleOneEquiv_apply]

end MatrixCorners

end RingTheory

/-! ### The Peirce `k`-linear category $\mathcal{L}(A, e)$ -/

namespace CategoryTheory

universe w' u'

/-- Objects of the Peirce linear category `PeirceModuleCat e` attached to a ring `A` and an
indexed family `e : I → A`, representing the principal left ideals `(Ideal.span {e i} : Ideal A)`.
-/
@[ext]
structure PeirceModuleCat {A : Type u'} [Ring A] {I : Type*} (e : I → A) where
  /-- Index of the summand `(Ideal.span {e idx} : Ideal A)`. -/
  idx : I

namespace PeirceModuleCat

section Ring

variable {A : Type u'} [Ring A] {I : Type*} {e : I → A}

/-- Inhabited object of `PeirceModuleCat e` whenever `I` is inhabited. -/
instance instInhabited [Inhabited I] : Inhabited (PeirceModuleCat e) := ⟨⟨default⟩⟩

/-- Nonemptiness of `PeirceModuleCat e` whenever `I` is nonempty. -/
instance instNonempty [Nonempty I] : Nonempty (PeirceModuleCat e) :=
  ⟨⟨Classical.arbitrary I⟩⟩

/-- Morphisms in `PeirceModuleCat e` are left `A`-linear maps
`(Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)`. -/
@[ext]
structure Hom (X Y : PeirceModuleCat e) where
  /-- Wrap a left `A`-linear map as a morphism in `PeirceModuleCat e`. -/
  ofHom ::
  /-- Underlying left `A`-linear map between principal left ideals. -/
  hom : (Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)

/-- Category structure on `PeirceModuleCat e` with composition matching left `A`-linear map
composition (`(f ≫ g).hom = g.hom.comp f.hom`). -/
instance instCategory : Category.{u'} (PeirceModuleCat e) where
  Hom := Hom
  id _ := ⟨LinearMap.id⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Underlying linear map of the identity morphism in `PeirceModuleCat e` is `LinearMap.id`. -/
@[simp, grind =]
theorem id_hom (X : PeirceModuleCat e) : (𝟙 X : X ⟶ X).hom = LinearMap.id := by rfl

/-- Underlying linear map of `f ≫ g` in `PeirceModuleCat e` is `g.hom.comp f.hom`. -/
@[simp, grind =]
theorem comp_hom {X Y Z : PeirceModuleCat e} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl

/-- Canonical bijection between `(X ⟶ Y)` in `PeirceModuleCat e` and
`(Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)`. -/
@[expose]
def homEquiv (X Y : PeirceModuleCat e) :
    (X ⟶ Y) ≃ ((Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) where
  toFun := Hom.hom
  invFun := Hom.ofHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- `PeirceModuleCat.homEquiv` extracts `Hom.hom`. -/
@[simp, grind =]
theorem homEquiv_apply {X Y : PeirceModuleCat e} (f : X ⟶ Y) :
    homEquiv X Y f = f.hom := by rfl

/-- The inverse of `PeirceModuleCat.homEquiv` wraps a linear map via `Hom.ofHom`. -/
@[simp, grind =]
theorem homEquiv_symm_apply {X Y : PeirceModuleCat e}
    (φ : (Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) :
    (homEquiv X Y).symm φ = Hom.ofHom φ := by rfl

/-- Preadditive category structure on `PeirceModuleCat e` induced by pointwise addition of
`A`-linear maps. -/
instance instPreadditive : Preadditive (PeirceModuleCat e) where
  homGroup X Y := fast_instance% (homEquiv X Y).addCommGroup
  add_comp X Y Z f₁ f₂ g := by
    apply Hom.ext
    change g.hom.comp (f₁.hom + f₂.hom) = g.hom.comp f₁.hom + g.hom.comp f₂.hom
    exact LinearMap.comp_add _ _ _
  comp_add X Y Z f g₁ g₂ := by
    apply Hom.ext
    change (g₁.hom + g₂.hom).comp f.hom = g₁.hom.comp f.hom + g₂.hom.comp f.hom
    exact LinearMap.add_comp _ _ _

/-- Underlying linear map of the zero morphism is `0`. -/
@[simp, grind =]
theorem zero_hom (X Y : PeirceModuleCat e) : (0 : X ⟶ Y).hom = 0 := by rfl

/-- Underlying linear map of `f + g` is `f.hom + g.hom`. -/
@[simp, grind =]
theorem add_hom {X Y : PeirceModuleCat e} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := by rfl

/-- Underlying linear map of `-f` is `-f.hom`. -/
@[simp, grind =]
theorem neg_hom {X Y : PeirceModuleCat e} (f : X ⟶ Y) : (-f).hom = -f.hom := by rfl

/-- Underlying linear map of `f - g` is `f.hom - g.hom`. -/
@[simp, grind =]
theorem sub_hom {X Y : PeirceModuleCat e} (f g : X ⟶ Y) :
    (f - g).hom = f.hom - g.hom := by rfl

/-- Additive equivalence
`(X ⟶ Y) ≃+ ((Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A))`. -/
@[expose]
def homAddEquiv (X Y : PeirceModuleCat e) :
    (X ⟶ Y) ≃+ ((Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) where
  toEquiv := homEquiv X Y
  map_add' _ _ := rfl

/-- `PeirceModuleCat.homAddEquiv` acts by `Hom.hom`. -/
@[simp, grind =]
theorem homAddEquiv_apply {X Y : PeirceModuleCat e} (f : X ⟶ Y) :
    homAddEquiv X Y f = f.hom := by rfl

/-- The inverse of `PeirceModuleCat.homAddEquiv` acts by `Hom.ofHom`. -/
@[simp, grind =]
theorem homAddEquiv_symm_apply {X Y : PeirceModuleCat e}
    (φ : (Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) :
    (homAddEquiv X Y).symm φ = Hom.ofHom φ := by rfl

end Ring

section Algebra

variable {k : Type w'} [CommRing k] {A : Type u'} [Ring A] [Algebra k A]
  {I : Type*} {e : I → A}

/-- `k`-linear category structure on `PeirceModuleCat e` for a `k`-algebra `A` over a commutative
ring `k`. -/
instance instLinear : CategoryTheory.Linear k (PeirceModuleCat e) where
  homModule X Y := fast_instance% (homAddEquiv X Y).module k
  smul_comp X Y Z r f g := by
    apply Hom.ext
    change g.hom.comp (r • f.hom) = r • (g.hom.comp f.hom)
    apply LinearMap.ext
    intro x
    exact g.hom.map_smul_of_tower r (f.hom x)
  comp_smul X Y Z f r g := by
    apply Hom.ext
    change (r • g.hom).comp f.hom = r • (g.hom.comp f.hom)
    rfl

/-- Underlying linear map of `r • f` is `r • f.hom`. -/
@[simp, grind =]
theorem smul_hom {X Y : PeirceModuleCat e} (r : k) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom := by
  change (homAddEquiv X Y) ((homAddEquiv X Y).symm (r • homAddEquiv X Y f)) =
    r • homAddEquiv X Y f
  rw [AddEquiv.apply_symm_apply]

variable (k) in
/-- `k`-linear equivalence
`(X ⟶ Y) ≃ₗ[k] ((Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A))`. -/
@[expose]
def homLinearEquiv (X Y : PeirceModuleCat e) :
    (X ⟶ Y) ≃ₗ[k] ((Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) where
  __ := homAddEquiv X Y
  map_smul' r f := smul_hom r f

/-- `PeirceModuleCat.homLinearEquiv` acts by `Hom.hom`. -/
@[simp, grind =]
theorem homLinearEquiv_apply {X Y : PeirceModuleCat e} (f : X ⟶ Y) :
    homLinearEquiv k X Y f = f.hom := by rfl

/-- The inverse of `PeirceModuleCat.homLinearEquiv` acts by `Hom.ofHom`. -/
@[simp, grind =]
theorem homLinearEquiv_symm_apply {X Y : PeirceModuleCat e}
    (φ : (Ideal.span {e X.idx} : Ideal A) →ₗ[A] (Ideal.span {e Y.idx} : Ideal A)) :
    (homLinearEquiv k X Y).symm φ = Hom.ofHom φ := by rfl

/-- When `e` consists of idempotents, `(X ⟶ Y)` in `PeirceModuleCat e` is `k`-linearly
isomorphic to `TauCeti.cornerSubmodule k (e X.idx) (e Y.idx)` via
`TauCeti.spanSingletonHomEquivCorner`. -/
@[expose]
def homEquivCorner (he : ∀ i : I, IsIdempotentElem (e i)) (X Y : PeirceModuleCat e) :
    (X ⟶ Y) ≃ₗ[k] TauCeti.cornerSubmodule k (e X.idx) (e Y.idx) :=
  (homLinearEquiv k X Y).trans (TauCeti.spanSingletonHomEquivCorner (k := k) (he X.idx))

/-- Definitional unfolding of `PeirceModuleCat.homEquivCorner`. -/
theorem homEquivCorner_def (he : ∀ i : I, IsIdempotentElem (e i)) (X Y : PeirceModuleCat e) :
    homEquivCorner (k := k) he X Y =
      (homLinearEquiv k X Y).trans
        (TauCeti.spanSingletonHomEquivCorner (k := k) (he X.idx)) := by rfl

/-- Evaluating `homEquivCorner` at `f : X ⟶ Y` returns `f.hom (spanSingletonGenerator (e X.idx))`
in `A`. -/
@[simp, grind =]
theorem val_homEquivCorner_apply (he : ∀ i : I, IsIdempotentElem (e i))
    {X Y : PeirceModuleCat e} (f : X ⟶ Y) :
    (homEquivCorner (k := k) he X Y f : A) =
      (f.hom (TauCeti.spanSingletonGenerator (e X.idx)) : A) := by
  rw [homEquivCorner_def, LinearEquiv.trans_apply, TauCeti.coe_spanSingletonHomEquivCorner_apply,
    homLinearEquiv_apply]

/-- Evaluating `homEquivCorner` at the identity morphism `𝟙 X` gives the idempotent `e X.idx`. -/
@[grind =]
theorem val_homEquivCorner_id (he : ∀ i : I, IsIdempotentElem (e i))
    (X : PeirceModuleCat e) :
    (homEquivCorner (k := k) he X X (𝟙 X) : A) = e X.idx := by
  rw [val_homEquivCorner_apply, id_hom, LinearMap.id_apply]
  exact TauCeti.coe_spanSingletonGenerator (e X.idx)

/-- Composition `f ≫ g` in `PeirceModuleCat e` corresponds under `homEquivCorner` to
multiplication in `A` (`(homEquivCorner he X Y f : A) * (homEquivCorner he Y Z g : A)`). -/
@[grind =]
theorem val_homEquivCorner_comp (he : ∀ i : I, IsIdempotentElem (e i))
    {X Y Z : PeirceModuleCat e} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homEquivCorner (k := k) he X Z (f ≫ g) : A) =
      (homEquivCorner (k := k) he X Y f : A) * (homEquivCorner (k := k) he Y Z g : A) := by
  simp_rw [homEquivCorner_def, LinearEquiv.trans_apply, homLinearEquiv_apply]
  rw [comp_hom]
  exact RingTheory.spanSingletonHomEquivCorner_comp (k := k) (he X.idx) (he Y.idx) f.hom g.hom

end Algebra

/-! ### Concrete non-commutative witness on $2 \times 2$ matrices `Matrix (Fin 2) (Fin 2) k` -/

section MatrixFinTwoWitness

/-- The $2 \times 2$ matrix ring `Matrix (Fin 2) (Fin 2) k` over any nontrivial ring `k` is
genuinely non-commutative: `E_{01} * E_{10} ≠ E_{10} * E_{01}`. -/
theorem matrix_fin_two_mul_comm_ne (k : Type w') [Ring k] [Nontrivial k] :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : k) ≠
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : k) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) h
  simp at h00

/-- Every morphism space `(X ⟶ Y)` in `PeirceModuleCat` attached to the diagonal idempotents
`E_{00}, E_{11}` of `Matrix (Fin 2) (Fin 2) k` is `k`-linearly isomorphic to `k`. -/
@[expose]
def matrixFinTwoHomEquiv (k : Type w') [CommRing k]
    (X Y : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : k))) :
    (X ⟶ Y) ≃ₗ[k] k :=
  (homEquivCorner (k := k) (fun i ↦ Matrix.isIdempotentElem_single_one (α := k) i) X Y).trans
    (RingTheory.matrixSingleCornerEquiv k X.idx Y.idx)

/-- Applying `matrixFinTwoHomEquiv k X Y` to a morphism `f` extracts entry `(X.idx, Y.idx)` of
`f.hom` evaluated at the generator `E_{X.idx, X.idx}`. -/
@[simp, grind =]
theorem matrixFinTwoHomEquiv_apply (k : Type w') [CommRing k]
    (X Y : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : k))) (f : X ⟶ Y) :
    matrixFinTwoHomEquiv k X Y f =
      (f.hom (TauCeti.spanSingletonGenerator (Matrix.single X.idx X.idx (1 : k))) :
        Matrix (Fin 2) (Fin 2) k) X.idx Y.idx := by
  rw [matrixFinTwoHomEquiv, LinearEquiv.trans_apply, RingTheory.matrixSingleCornerEquiv_apply,
    val_homEquivCorner_apply]

/-- The inverse of `matrixFinTwoHomEquiv k X Y` sends `c : k` to right multiplication by
`Matrix.single X.idx Y.idx c`. -/
@[simp, grind =]
theorem coe_matrixFinTwoHomEquiv_symm_apply_apply (k : Type w') [CommRing k]
    (X Y : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : k))) (c : k)
    (x : (Ideal.span {Matrix.single X.idx X.idx (1 : k)} : Ideal (Matrix (Fin 2) (Fin 2) k))) :
    (((matrixFinTwoHomEquiv k X Y).symm c).hom x : Matrix (Fin 2) (Fin 2) k) =
      (x : Matrix (Fin 2) (Fin 2) k) * Matrix.single X.idx Y.idx c := by
  rw [matrixFinTwoHomEquiv, LinearEquiv.symm_trans_apply, homEquivCorner_def,
    LinearEquiv.symm_trans_apply, homLinearEquiv_symm_apply]
  exact TauCeti.coe_spanSingletonHomEquivCorner_symm_apply
    (Matrix.isIdempotentElem_single_one (α := k) X.idx)
    ((RingTheory.matrixSingleCornerEquiv k X.idx Y.idx).symm c) x

/-- Over any nontrivial commutative ring `k`, every morphism space `(X ⟶ Y)` (both diagonal and
off-diagonal) in `PeirceModuleCat` on `Matrix (Fin 2) (Fin 2) k` has `k`-rank `1`. -/
theorem finrank_hom_matrix_fin_two (k : Type w') [CommRing k] [Nontrivial k]
    (X Y : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : k))) :
    Module.finrank k (X ⟶ Y) = 1 := by
  rw [(matrixFinTwoHomEquiv k X Y).finrank_eq, Module.finrank_self]

example : Module.finrank ℤ
    ((⟨0⟩ : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : ℤ))) ⟶
      (⟨1⟩ : PeirceModuleCat (fun i : Fin 2 ↦ Matrix.single i i (1 : ℤ)))) = 1 :=
  finrank_hom_matrix_fin_two ℤ ⟨0⟩ ⟨1⟩

end MatrixFinTwoWitness

end PeirceModuleCat

end CategoryTheory
