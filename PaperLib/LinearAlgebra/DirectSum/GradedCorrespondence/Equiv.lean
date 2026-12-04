/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.GradedCorrespondence.Hom

/-!
# Equivalences of Graded Correspondences and Bijective-Leg Graph Classification

This module develops bundled equivalences of graded correspondences over bijections of degree types,
proves automatic reflection of homogeneous membership on internally decomposed modules and automatic
inverse lift compatibility, establishes groupoid and leg-reversal operations together with
intertwining of total lifts, total transfers, and homogeneous piece transfers, and classifies graph
correspondences up to chamber-identity equivalence by bijectivity of both span legs. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GradedCorrespondence.Equiv`, `PaperLib.GradedCorrespondence.Equiv.ofDecomposition`:
  equivalences of graded correspondences over degree bijections `(σ, τ)` and their constructor on
  internally decomposed modules from one-way homogeneous piece preservation.
* `PaperLib.GradedCorrespondence.Equiv.toHom`, `PaperLib.GradedCorrespondence.Equiv.refl`,
  `PaperLib.GradedCorrespondence.Equiv.symm`, `PaperLib.GradedCorrespondence.Equiv.trans`,
  `PaperLib.GradedCorrespondence.Equiv.symmCorresp`: underlying morphism, groupoid operations with
  automatic inverse lift compatibility, and leg reversal.
* `PaperLib.GradedCorrespondence.Equiv.leftPieceEquiv`,
  `PaperLib.GradedCorrespondence.Equiv.rightPieceEquiv`: induced linear equivalences on individual
  left and right homogeneous pieces.
* `PaperLib.GradedCorrespondence.graphSymmEquiv`,
  `PaperLib.GradedCorrespondence.equivGraphOfBijective`: canonical equivalence between
  `(graph 𝒰 𝒱 ψ).symm` and `graph 𝒱 𝒰 ψ.symm`, and canonical graph equivalence for any
  full-admissibility correspondence with bijective legs.

## Main results

* `PaperLib.DirectSum.mem_map_equiv_iff_of_decomposition`: automatic reflection of homogeneous
  membership under a linear equivalence mapping summands along a bijection of degree types.
* `PaperLib.GradedCorrespondence.Equiv.symm_toHom_comp_toHom`,
  `PaperLib.GradedCorrespondence.Equiv.toHom_comp_symm_toHom`,
  `PaperLib.GradedCorrespondence.Equiv.injective_prod_iff`: groupoid cancellation of underlying
  morphisms and invariance of joint injectivity.
* `PaperLib.GradedCorrespondence.Equiv.middle_comp_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.Equiv.right_comp_totalTransfer`,
  `PaperLib.GradedCorrespondence.Equiv.rightPieceEquiv_comp_transfer`: intertwining of total lifts,
  total transfers, and homogeneous piece transfers.
* `PaperLib.GradedCorrespondence.graph_symm_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.graph_symm_totalTransfer`,
  `PaperLib.GradedCorrespondence.exists_equiv_graph_iff_bijective`: total lift/transfer formulas for
  reversed graph correspondences and exact bijective-leg characterization of graph correspondences.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Softcover edition of the 2nd
  printing 1989, Springer-Verlag, Berlin, Ch. II, Sections 1–2, 7, ISBN 3-540-64243-9,
  Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III, Sections 1–4, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.

## Tags

graded correspondence, direct sum, equivalence, span, graph correspondence
-/

public section

namespace PaperLib

namespace DirectSum

section MemMapEquiv

variable {R U U' ι ι' : Type*} [Semiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U']
  [DecidableEq ι] [DecidableEq ι']
  {𝒰 : ι → Submodule R U} [_root_.DirectSum.Decomposition 𝒰]
  {𝒰' : ι' → Submodule R U'} [_root_.DirectSum.Decomposition 𝒰']

/-- Let `𝒰` and `𝒰'` be internal direct-sum decompositions of `R`-modules `U` and `U'`. If an
`R`-linear equivalence `φ : U ≃ₗ[R] U'` carries each summand `𝒰 i` into `𝒰' (σ i)` along a
bijection `σ : ι ≃ ι'`, then `φ` automatically reflects membership in every homogeneous piece:
`φ x ∈ 𝒰' (σ i) ↔ x ∈ 𝒰 i`. -/
theorem mem_map_equiv_iff_of_decomposition {σ : ι ≃ ι'} {φ : U ≃ₗ[R] U'}
    (hφ : ∀ i x, x ∈ 𝒰 i → φ x ∈ 𝒰' (σ i)) (i : ι) (x : U) :
    φ x ∈ 𝒰' (σ i) ↔ x ∈ 𝒰 i := by
  refine ⟨fun hx ↦ ?_, hφ i x⟩
  have hshift := _root_.DirectSum.map_decompose_shift 𝒰 𝒰' φ.toLinearMap.toAddMonoidHom σ
    σ.injective hφ i x
  have hproj : φ (_root_.DirectSum.decompose 𝒰 x i : U) = φ x := by
    simpa only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      _root_.DirectSum.decompose_of_mem_same 𝒰' hx] using hshift
  rw [← φ.injective hproj]
  exact (_root_.DirectSum.decompose 𝒰 x i).property

end MemMapEquiv

end DirectSum

section GradedCorrespondence

open TauCeti
open TauCeti.GradedCorrespondence

namespace GradedCorrespondence

section EquivAPI

variable {R B U V B' U' V' B'' U'' V'' ι κ ι' κ' ι'' κ'' : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B] [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid B'] [Module R B'] [AddCommMonoid U'] [Module R U']
  [AddCommMonoid V'] [Module R V']
  [AddCommMonoid B''] [Module R B''] [AddCommMonoid U''] [Module R U'']
  [AddCommMonoid V''] [Module R V'']
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V} {I : Set ι} {J : Set κ}
  {𝒰' : ι' → Submodule R U'} {𝒱' : κ' → Submodule R V'} {I' : Set ι'} {J' : Set κ'}
  {𝒰'' : ι'' → Submodule R U''} {𝒱'' : κ'' → Submodule R V''}
  {I'' : Set ι''} {J'' : Set κ''}

/-- An equivalence of graded correspondences over bijections of left and right degree types. It
consists of three `R`-linear equivalences intertwining the span legs, preserving and reflecting
homogeneous pieces and admissible degree sets, and preserving chosen admissible lifts on both
sides. -/
@[ext]
structure Equiv (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J') (σ : ι ≃ ι') (τ : κ ≃ κ') where
  /-- The linear equivalence between the middle modules of the spans. -/
  middle : B ≃ₗ[R] B'
  /-- The linear equivalence between the left modules. -/
  left : U ≃ₗ[R] U'
  /-- The linear equivalence between the right modules. -/
  right : V ≃ₗ[R] V'
  /-- The left span square commutes. -/
  left_comm : left.toLinearMap.comp C.left = D.left.comp middle.toLinearMap
  /-- The right span square commutes. -/
  right_comm : right.toLinearMap.comp C.right = D.right.comp middle.toLinearMap
  /-- The left equivalence preserves and reflects homogeneous pieces along `σ`. -/
  left_mem_iff : ∀ i x, left x ∈ 𝒰' (σ i) ↔ x ∈ 𝒰 i
  /-- The right equivalence preserves and reflects homogeneous pieces along `τ`. -/
  right_mem_iff : ∀ j y, right y ∈ 𝒱' (τ j) ↔ y ∈ 𝒱 j
  /-- Left admissibility is preserved and reflected along `σ`. -/
  admissible_left_iff : ∀ i, σ i ∈ I' ↔ i ∈ I
  /-- Right admissibility is preserved and reflected along `τ`. -/
  admissible_right_iff : ∀ j, τ j ∈ J' ↔ j ∈ J
  /-- The middle equivalence preserves each admissible left lift. -/
  middle_liftLeft : ∀ (i : I) (a : 𝒰 i),
    middle (C.liftLeft i a) =
      D.liftLeft ⟨σ i, (admissible_left_iff i).mpr i.property⟩
        ⟨left a, (left_mem_iff i a).mpr a.property⟩
  /-- The middle equivalence preserves each admissible right lift. -/
  middle_liftRight : ∀ (j : J) (a : 𝒱 j),
    middle (C.liftRight j a) =
      D.liftRight ⟨τ j, (admissible_right_iff j).mpr j.property⟩
        ⟨right a, (right_mem_iff j a).mpr a.property⟩

namespace Equiv

variable {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
  {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
  {E : GradedCorrespondence (B := B'') 𝒰'' 𝒱'' I'' J''}
  {σ : ι ≃ ι'} {τ : κ ≃ κ'} {σ' : ι' ≃ ι''} {τ' : κ' ≃ κ''}

attribute [simp] middle_liftLeft middle_liftRight

/-- Pointwise intertwining of the left span legs along an equivalence of graded correspondences. -/
@[simp] theorem left_comm_apply (e : Equiv C D σ τ) (b : B) :
    e.left (C.left b) = D.left (e.middle b) := DFunLike.congr_fun e.left_comm b

/-- Pointwise intertwining of the right span legs along an equivalence of graded correspondences. -/
@[simp] theorem right_comm_apply (e : Equiv C D σ τ) (b : B) :
    e.right (C.right b) = D.right (e.middle b) := DFunLike.congr_fun e.right_comm b

/-- Forward homogeneous membership preservation on the left leg of an equivalence. -/
theorem left_mem (e : Equiv C D σ τ) (i : ι) (x : U) (hx : x ∈ 𝒰 i) : e.left x ∈ 𝒰' (σ i) :=
  (e.left_mem_iff i x).mpr hx

/-- Forward homogeneous membership preservation on the right leg of an equivalence. -/
theorem right_mem (e : Equiv C D σ τ) (j : κ) (y : V) (hy : y ∈ 𝒱 j) : e.right y ∈ 𝒱' (τ j) :=
  (e.right_mem_iff j y).mpr hy

/-- Forward preservation of admissible left degrees along `σ`. -/
theorem admissible_left (e : Equiv C D σ τ) : Set.MapsTo σ I I' :=
  fun i hi ↦ (e.admissible_left_iff i).mpr hi

/-- Forward preservation of admissible right degrees along `τ`. -/
theorem admissible_right (e : Equiv C D σ τ) : Set.MapsTo τ J J' :=
  fun j hj ↦ (e.admissible_right_iff j).mpr hj

section OfDecomposition

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
  [DirectSum.Decomposition 𝒰] [DirectSum.Decomposition 𝒰']
  [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒱']
  (middle : B ≃ₗ[R] B') (left : U ≃ₗ[R] U') (right : V ≃ₗ[R] V')
  (left_comm : left.toLinearMap.comp C.left = D.left.comp middle.toLinearMap)
  (right_comm : right.toLinearMap.comp C.right = D.right.comp middle.toLinearMap)
  (left_mem : ∀ i x, x ∈ 𝒰 i → left x ∈ 𝒰' (σ i))
  (right_mem : ∀ j y, y ∈ 𝒱 j → right y ∈ 𝒱' (τ j))
  (admissible_left_iff : ∀ i, σ i ∈ I' ↔ i ∈ I)
  (admissible_right_iff : ∀ j, τ j ∈ J' ↔ j ∈ J)
  (middle_liftLeft : ∀ (i : I) (a : 𝒰 i),
    middle (C.liftLeft i a) =
      D.liftLeft ⟨σ i, (admissible_left_iff i).mpr i.property⟩
        ⟨left a, left_mem i a a.property⟩)
  (middle_liftRight : ∀ (j : J) (a : 𝒱 j),
    middle (C.liftRight j a) =
      D.liftRight ⟨τ j, (admissible_right_iff j).mpr j.property⟩
        ⟨right a, right_mem j a a.property⟩)

/-- Construct an equivalence of graded correspondences between internally decomposed modules from
one-way preservation of homogeneous pieces on both sides; reflection of homogeneous membership is
derived automatically via `PaperLib.DirectSum.mem_map_equiv_iff_of_decomposition`. -/
def ofDecomposition : Equiv C D σ τ where
  middle := middle
  left := left
  right := right
  left_comm := left_comm
  right_comm := right_comm
  left_mem_iff := PaperLib.DirectSum.mem_map_equiv_iff_of_decomposition left_mem
  right_mem_iff := PaperLib.DirectSum.mem_map_equiv_iff_of_decomposition right_mem
  admissible_left_iff := admissible_left_iff
  admissible_right_iff := admissible_right_iff
  middle_liftLeft := middle_liftLeft
  middle_liftRight := middle_liftRight

/-- The middle equivalence of `ofDecomposition` is the given `middle` equivalence. -/
@[simp] theorem ofDecomposition_middle :
    (ofDecomposition middle left right left_comm right_comm left_mem right_mem
      admissible_left_iff admissible_right_iff middle_liftLeft middle_liftRight).middle = middle :=
  (rfl)

/-- The left equivalence of `ofDecomposition` is the given `left` equivalence. -/
@[simp] theorem ofDecomposition_left :
    (ofDecomposition middle left right left_comm right_comm left_mem right_mem
      admissible_left_iff admissible_right_iff middle_liftLeft middle_liftRight).left = left :=
  (rfl)

/-- The right equivalence of `ofDecomposition` is the given `right` equivalence. -/
@[simp] theorem ofDecomposition_right :
    (ofDecomposition middle left right left_comm right_comm left_mem right_mem
      admissible_left_iff admissible_right_iff middle_liftLeft middle_liftRight).right = right :=
  (rfl)

end OfDecomposition

/-- Forget invertibility to obtain the underlying correspondence morphism `Hom C D σ τ`. -/
def toHom (e : Equiv C D σ τ) : Hom C D σ τ where
  middle := e.middle.toLinearMap
  left := e.left.toLinearMap
  right := e.right.toLinearMap
  left_comm := e.left_comm
  right_comm := e.right_comm
  left_mem := e.left_mem
  right_mem := e.right_mem
  admissible_left := e.admissible_left
  admissible_right := e.admissible_right
  middle_liftLeft := e.middle_liftLeft
  middle_liftRight := e.middle_liftRight

/-- The middle map of `e.toHom` is `e.middle.toLinearMap`. -/
@[simp] theorem toHom_middle (e : Equiv C D σ τ) : e.toHom.middle = e.middle.toLinearMap := (rfl)

/-- The left map of `e.toHom` is `e.left.toLinearMap`. -/
@[simp] theorem toHom_left (e : Equiv C D σ τ) : e.toHom.left = e.left.toLinearMap := (rfl)

/-- The right map of `e.toHom` is `e.right.toLinearMap`. -/
@[simp] theorem toHom_right (e : Equiv C D σ τ) : e.toHom.right = e.right.toLinearMap := (rfl)

/-- An equivalence of graded correspondences is uniquely determined by its underlying morphism. -/
theorem toHom_injective : Function.Injective (toHom : Equiv C D σ τ → Hom C D σ τ) := by
  intro e₁ e₂ h
  ext x
  · exact LinearMap.congr_fun (congrArg Hom.middle h) x
  · exact LinearMap.congr_fun (congrArg Hom.left h) x
  · exact LinearMap.congr_fun (congrArg Hom.right h) x

/-- Identity equivalence of a graded correspondence with itself. -/
def refl (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    Equiv C C (_root_.Equiv.refl ι) (_root_.Equiv.refl κ) where
  middle := LinearEquiv.refl R B
  left := LinearEquiv.refl R U
  right := LinearEquiv.refl R V
  left_comm := by ext b; rfl
  right_comm := by ext b; rfl
  left_mem_iff _ _ := Iff.rfl
  right_mem_iff _ _ := Iff.rfl
  admissible_left_iff _ := Iff.rfl
  admissible_right_iff _ := Iff.rfl
  middle_liftLeft _ _ := rfl
  middle_liftRight _ _ := rfl

/-- The middle equivalence of `refl C` is `LinearEquiv.refl R B`. -/
@[simp] theorem refl_middle : (refl C).middle = LinearEquiv.refl R B := (rfl)

/-- The left equivalence of `refl C` is `LinearEquiv.refl R U`. -/
@[simp] theorem refl_left : (refl C).left = LinearEquiv.refl R U := (rfl)

/-- The right equivalence of `refl C` is `LinearEquiv.refl R V`. -/
@[simp] theorem refl_right : (refl C).right = LinearEquiv.refl R V := (rfl)

/-- The underlying morphism of `refl C` is `Hom.id C`. -/
@[simp] theorem refl_toHom : (refl C).toHom = Hom.id C := by ext <;> simp

/-- Canonical inhabited instance on identity-degree self-equivalences via `Equiv.refl`. -/
instance instInhabited (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    Inhabited (Equiv C C (_root_.Equiv.refl ι) (_root_.Equiv.refl κ)) :=
  ⟨refl C⟩

private theorem lift_eq_of_coe_eq {α : Type*} {S : Set α} {M : Type*} [AddCommMonoid M]
    [Module R M] {ℱ : α → Submodule R M} (f : ∀ k : S, ℱ k →ₗ[R] B')
    {k₁ k₂ : S} (hk : k₁ = k₂) (x₁ : ℱ k₁) (x₂ : ℱ k₂) (hx : (x₁ : M) = (x₂ : M)) :
    f k₁ x₁ = f k₂ x₂ := by
  subst hk
  exact congrArg (f k₁) (Subtype.ext hx)

/-- Inverse equivalence of graded correspondences, deriving inverse admissible lift compatibility
automatically from forward lift compatibility and reflection of admissibility and homogeneity. -/
def symm (e : Equiv C D σ τ) : Equiv D C σ.symm τ.symm where
  middle := e.middle.symm
  left := e.left.symm
  right := e.right.symm
  left_comm := by
    ext b'
    apply e.left.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      left_comm_apply]
  right_comm := by
    ext b'
    apply e.right.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      right_comm_apply]
  left_mem_iff i' x' := by
    rw [← e.left_mem_iff (σ.symm i') (e.left.symm x'), σ.apply_symm_apply, e.left.apply_symm_apply]
  right_mem_iff j' y' := by
    rw [← e.right_mem_iff (τ.symm j') (e.right.symm y'), τ.apply_symm_apply,
      e.right.apply_symm_apply]
  admissible_left_iff i' := by rw [← e.admissible_left_iff (σ.symm i'), σ.apply_symm_apply]
  admissible_right_iff j' := by rw [← e.admissible_right_iff (τ.symm j'), τ.apply_symm_apply]
  middle_liftLeft i' a' := by
    have hi : σ.symm i' ∈ I := (e.admissible_left_iff (σ.symm i')).mp
      (by simpa only [σ.apply_symm_apply] using i'.property)
    have ha : e.left.symm a' ∈ 𝒰 (σ.symm i') :=
      (e.left_mem_iff (σ.symm i') (e.left.symm a')).mp
        (by simpa only [σ.apply_symm_apply, e.left.apply_symm_apply] using a'.property)
    rw [LinearEquiv.symm_apply_eq, e.middle_liftLeft ⟨σ.symm i', hi⟩ ⟨e.left.symm a', ha⟩]
    exact lift_eq_of_coe_eq D.liftLeft (Subtype.ext (σ.apply_symm_apply i').symm) a' _
      (e.left.apply_symm_apply a').symm
  middle_liftRight j' a' := by
    have hj : τ.symm j' ∈ J := (e.admissible_right_iff (τ.symm j')).mp
      (by simpa only [τ.apply_symm_apply] using j'.property)
    have ha : e.right.symm a' ∈ 𝒱 (τ.symm j') :=
      (e.right_mem_iff (τ.symm j') (e.right.symm a')).mp
        (by simpa only [τ.apply_symm_apply, e.right.apply_symm_apply] using a'.property)
    rw [LinearEquiv.symm_apply_eq, e.middle_liftRight ⟨τ.symm j', hj⟩ ⟨e.right.symm a', ha⟩]
    exact lift_eq_of_coe_eq D.liftRight (Subtype.ext (τ.apply_symm_apply j').symm) a' _
      (e.right.apply_symm_apply a').symm

/-- The middle equivalence of `e.symm` is `e.middle.symm`. -/
@[simp] theorem symm_middle (e : Equiv C D σ τ) : e.symm.middle = e.middle.symm := (rfl)

/-- The left equivalence of `e.symm` is `e.left.symm`. -/
@[simp] theorem symm_left (e : Equiv C D σ τ) : e.symm.left = e.left.symm := (rfl)

/-- The right equivalence of `e.symm` is `e.right.symm`. -/
@[simp] theorem symm_right (e : Equiv C D σ τ) : e.symm.right = e.right.symm := (rfl)

/-- Inverting an equivalence of graded correspondences twice recovers the original equivalence. -/
@[simp] theorem symm_symm (e : Equiv C D σ τ) : e.symm.symm = e := by ext <;> rfl

/-- Inverting the identity equivalence `refl C` recovers `refl C`. -/
@[simp] theorem symm_refl : (refl C).symm = refl C := by ext <;> rfl

/-- Inversion of correspondence equivalences is a bijection between `Equiv C D σ τ` and
`Equiv D C σ.symm τ.symm`. -/
theorem symm_bijective :
    Function.Bijective (symm : Equiv C D σ τ → Equiv D C σ.symm τ.symm) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- Composing the underlying morphisms of `e` and `e.symm` yields `Hom.id C` after transporting
along `σ.symm_comp_self` and `τ.symm_comp_self`. -/
theorem symm_toHom_comp_toHom (e : Equiv C D σ τ) :
    (cast (by rw [σ.symm_comp_self, τ.symm_comp_self])
      (e.symm.toHom.comp e.toHom) : Hom C C _root_.id _root_.id) = Hom.id C := by
  have aux {σ₀ : ι → ι} {τ₀ : κ → κ} (hσ : σ₀ = _root_.id) (hτ : τ₀ = _root_.id)
      (f : Hom C C σ₀ τ₀) (hm : f.middle = LinearMap.id) (hl : f.left = LinearMap.id)
      (hr : f.right = LinearMap.id) :
      (cast (by rw [hσ, hτ]) f : Hom C C _root_.id _root_.id) = Hom.id C := by
    subst hσ hτ
    exact Hom.ext (hm.trans (Hom.id_middle (C := C)).symm)
      (hl.trans (Hom.id_left (C := C)).symm) (hr.trans (Hom.id_right (C := C)).symm)
  exact aux σ.symm_comp_self τ.symm_comp_self (e.symm.toHom.comp e.toHom)
    (by ext; simp) (by ext; simp) (by ext; simp)

/-- Composing the underlying morphisms of `e.symm` and `e` yields `Hom.id D` after transporting
along `σ.self_comp_symm` and `τ.self_comp_symm`. -/
theorem toHom_comp_symm_toHom (e : Equiv C D σ τ) :
    (cast (by rw [σ.self_comp_symm, τ.self_comp_symm])
      (e.toHom.comp e.symm.toHom) : Hom D D _root_.id _root_.id) = Hom.id D :=
  e.symm.symm_toHom_comp_toHom

/-- Compose two equivalences of graded correspondences along their degree bijections. -/
def trans (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    Equiv C E (σ.trans σ') (τ.trans τ') where
  middle := e.middle.trans e'.middle
  left := e.left.trans e'.left
  right := e.right.trans e'.right
  left_comm := by ext b; simp
  right_comm := by ext b; simp
  left_mem_iff i x := (e'.left_mem_iff (σ i) (e.left x)).trans (e.left_mem_iff i x)
  right_mem_iff j y := (e'.right_mem_iff (τ j) (e.right y)).trans (e.right_mem_iff j y)
  admissible_left_iff i := (e'.admissible_left_iff (σ i)).trans (e.admissible_left_iff i)
  admissible_right_iff j := (e'.admissible_right_iff (τ j)).trans (e.admissible_right_iff j)
  middle_liftLeft i a := by
    rw [LinearEquiv.trans_apply, e.middle_liftLeft, e'.middle_liftLeft]
    rfl
  middle_liftRight j a := by
    rw [LinearEquiv.trans_apply, e.middle_liftRight, e'.middle_liftRight]
    rfl

/-- The middle equivalence of `e.trans e'` is `e.middle.trans e'.middle`. -/
@[simp] theorem trans_middle (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').middle = e.middle.trans e'.middle := (rfl)

/-- The left equivalence of `e.trans e'` is `e.left.trans e'.left`. -/
@[simp] theorem trans_left (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').left = e.left.trans e'.left := (rfl)

/-- The right equivalence of `e.trans e'` is `e.right.trans e'.right`. -/
@[simp] theorem trans_right (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').right = e.right.trans e'.right := (rfl)

/-- The underlying morphism of `e.trans e'` is the composition `e'.toHom.comp e.toHom`. -/
@[simp] theorem trans_toHom (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').toHom = e'.toHom.comp e.toHom := by ext <;> simp

/-- Left identity law for equivalence composition with `refl C`. -/
@[simp] theorem refl_trans (e : Equiv C D σ τ) : (refl C).trans e = e := by ext <;> rfl

/-- Right identity law for equivalence composition with `refl D`. -/
@[simp] theorem trans_refl (e : Equiv C D σ τ) : e.trans (refl D) = e := by ext <;> rfl

/-- Transitivity of correspondence equivalences is associative. -/
theorem trans_assoc
    {B''' U''' V''' ι''' κ''' : Type*}
    [AddCommMonoid B'''] [Module R B'''] [AddCommMonoid U'''] [Module R U''']
    [AddCommMonoid V'''] [Module R V''']
    {𝒰''' : ι''' → Submodule R U'''} {𝒱''' : κ''' → Submodule R V'''}
    {I''' : Set ι'''} {J''' : Set κ'''}
    {F : GradedCorrespondence (B := B''') 𝒰''' 𝒱''' I''' J'''}
    {σ'' : ι'' ≃ ι'''} {τ'' : κ'' ≃ κ'''}
    (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') (e'' : Equiv E F σ'' τ'') :
    (e.trans e').trans e'' = e.trans (e'.trans e'') := by ext <;> rfl

/-- Inverting a composite equivalence reverses the order of composition. -/
@[simp] theorem symm_trans (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').symm = e'.symm.trans e.symm := by ext <;> rfl

/-- Composing an identity-degree equivalence with its inverse yields the identity equivalence. -/
@[simp] theorem self_trans_symm
    {𝒰' : ι → Submodule R U'} {𝒱' : κ → Submodule R V'} {I' : Set ι} {J' : Set κ}
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    (e : Equiv C D (_root_.Equiv.refl ι) (_root_.Equiv.refl κ)) :
    e.trans e.symm = refl C :=
  Equiv.ext e.middle.self_trans_symm e.left.self_trans_symm e.right.self_trans_symm

/-- Composing the inverse of an identity-degree equivalence with itself yields the identity
equivalence on the target. -/
@[simp] theorem symm_trans_self
    {𝒰' : ι → Submodule R U'} {𝒱' : κ → Submodule R V'} {I' : Set ι} {J' : Set κ}
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    (e : Equiv C D (_root_.Equiv.refl ι) (_root_.Equiv.refl κ)) :
    e.symm.trans e = refl D :=
  Equiv.ext e.middle.symm_trans_self e.left.symm_trans_self e.right.symm_trans_self

/-- Reverse the source and target correspondences of an equivalence, exchanging left and right
data. -/
def symmCorresp (e : Equiv C D σ τ) : Equiv C.symm D.symm τ σ where
  middle := e.middle
  left := e.right
  right := e.left
  left_comm := by simpa only [TauCeti.GradedCorrespondence.symm_left] using e.right_comm
  right_comm := by simpa only [TauCeti.GradedCorrespondence.symm_right] using e.left_comm
  left_mem_iff := e.right_mem_iff
  right_mem_iff := e.left_mem_iff
  admissible_left_iff := e.admissible_right_iff
  admissible_right_iff := e.admissible_left_iff
  middle_liftLeft j a := by
    simpa only [TauCeti.GradedCorrespondence.symm_liftLeft] using e.middle_liftRight j a
  middle_liftRight i a := by
    simpa only [TauCeti.GradedCorrespondence.symm_liftRight] using e.middle_liftLeft i a

/-- The middle equivalence of `e.symmCorresp` is `e.middle`. -/
@[simp] theorem symmCorresp_middle (e : Equiv C D σ τ) : e.symmCorresp.middle = e.middle := (rfl)

/-- The left equivalence of `e.symmCorresp` is `e.right`. -/
@[simp] theorem symmCorresp_left (e : Equiv C D σ τ) : e.symmCorresp.left = e.right := (rfl)

/-- The right equivalence of `e.symmCorresp` is `e.left`. -/
@[simp] theorem symmCorresp_right (e : Equiv C D σ τ) : e.symmCorresp.right = e.left := (rfl)

/-- The underlying morphism of `e.symmCorresp` is `e.toHom.symm`. -/
@[simp] theorem symmCorresp_toHom (e : Equiv C D σ τ) : e.symmCorresp.toHom = e.toHom.symm := by
  ext <;> simp

/-- Leg reversal of `refl C` equals `refl C.symm`. -/
@[simp] theorem symmCorresp_refl : (refl C).symmCorresp = refl C.symm := by ext <;> rfl

/-- Reversing a correspondence equivalence twice recovers the original equivalence after
transporting along the double-reversal equalities for its source and target. -/
@[simp] theorem symmCorresp_symmCorresp (e : Equiv C D σ τ) :
    (cast (by rw [TauCeti.GradedCorrespondence.symm_symm,
      TauCeti.GradedCorrespondence.symm_symm]) e.symmCorresp.symmCorresp : Equiv C D σ τ) = e := by
  have aux {C' : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
      {D' : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
      (hC : C' = C) (hD : D' = D) (g : Equiv C' D' σ τ)
      (hm : g.middle = e.middle) (hl : g.left = e.left) (hr : g.right = e.right) :
      cast (by rw [hC, hD]) g = e := by
    subst C' D'
    exact Equiv.ext hm hl hr
  exact aux (TauCeti.GradedCorrespondence.symm_symm C)
    (TauCeti.GradedCorrespondence.symm_symm D) e.symmCorresp.symmCorresp rfl rfl rfl

/-- Leg reversal commutes with inversion of correspondence equivalences. -/
theorem symmCorresp_symm (e : Equiv C D σ τ) : e.symmCorresp.symm = e.symm.symmCorresp := by
  ext <;> rfl

/-- Leg reversal commutes with composition of correspondence equivalences. -/
theorem symmCorresp_trans (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') :
    (e.trans e').symmCorresp = e.symmCorresp.trans e'.symmCorresp := by ext <;> rfl

/-- Restricted `R`-linear equivalence `𝒰 i ≃ₗ[R] 𝒰' (σ i)` on the `i`-th left homogeneous piece. -/
def leftPieceEquiv (e : Equiv C D σ τ) (i : ι) : 𝒰 i ≃ₗ[R] 𝒰' (σ i) where
  toFun a := ⟨e.left a, (e.left_mem_iff i a).mpr a.property⟩
  invFun a' :=
    ⟨e.left.symm a',
      (e.left_mem_iff i (e.left.symm a')).mp
        (by simpa only [e.left.apply_symm_apply] using a'.property)⟩
  left_inv a := Subtype.ext (e.left.symm_apply_apply a)
  right_inv a' := Subtype.ext (e.left.apply_symm_apply a')
  map_add' a b := Subtype.ext (e.left.map_add a b)
  map_smul' r a := Subtype.ext (e.left.map_smul r a)

/-- Coercing `e.leftPieceEquiv i a` to `U'` agrees with `e.left a`. -/
@[simp] theorem coe_leftPieceEquiv_apply (e : Equiv C D σ τ) (i : ι) (a : 𝒰 i) :
    (e.leftPieceEquiv i a : U') = e.left a := (rfl)

/-- Coercing `(e.leftPieceEquiv i).symm a'` to `U` agrees with `e.left.symm a'`. -/
@[simp] theorem coe_leftPieceEquiv_symm_apply (e : Equiv C D σ τ) (i : ι) (a' : 𝒰' (σ i)) :
    ((e.leftPieceEquiv i).symm a' : U) = e.left.symm a' := (rfl)

/-- The left piece equivalence of `refl C` at degree `i` is `LinearEquiv.refl R (𝒰 i)`. -/
@[simp] theorem leftPieceEquiv_refl (i : ι) :
    (refl C).leftPieceEquiv i = LinearEquiv.refl R (𝒰 i) := by ext; rfl

/-- The left piece equivalence of a composite `e.trans e'` is the composite of the piece
equivalences. -/
@[simp] theorem leftPieceEquiv_trans (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') (i : ι) :
    (e.trans e').leftPieceEquiv i = (e.leftPieceEquiv i).trans (e'.leftPieceEquiv (σ i)) := by
  ext; rfl

/-- Restricted `R`-linear equivalence `𝒱 j ≃ₗ[R] 𝒱' (τ j)` on the `j`-th right homogeneous piece. -/
def rightPieceEquiv (e : Equiv C D σ τ) (j : κ) : 𝒱 j ≃ₗ[R] 𝒱' (τ j) :=
  e.symmCorresp.leftPieceEquiv j

/-- Definitional specification of `Equiv.rightPieceEquiv` via `symmCorresp`. -/
theorem rightPieceEquiv_def (e : Equiv C D σ τ) (j : κ) :
    e.rightPieceEquiv j = e.symmCorresp.leftPieceEquiv j := (rfl)

/-- Coercing `e.rightPieceEquiv j a` to `V'` agrees with `e.right a`. -/
@[simp] theorem coe_rightPieceEquiv_apply (e : Equiv C D σ τ) (j : κ) (a : 𝒱 j) :
    (e.rightPieceEquiv j a : V') = e.right a := (rfl)

/-- Coercing `(e.rightPieceEquiv j).symm a'` to `V` agrees with `e.right.symm a'`. -/
@[simp] theorem coe_rightPieceEquiv_symm_apply (e : Equiv C D σ τ) (j : κ) (a' : 𝒱' (τ j)) :
    ((e.rightPieceEquiv j).symm a' : V) = e.right.symm a' := (rfl)

/-- The right piece equivalence of `refl C` at degree `j` is `LinearEquiv.refl R (𝒱 j)`. -/
@[simp] theorem rightPieceEquiv_refl (j : κ) :
    (refl C).rightPieceEquiv j = LinearEquiv.refl R (𝒱 j) := by ext; rfl

/-- The right piece equivalence of a composite `e.trans e'` is the composite of the piece
equivalences. -/
@[simp] theorem rightPieceEquiv_trans (e : Equiv C D σ τ) (e' : Equiv D E σ' τ') (j : κ) :
    (e.trans e').rightPieceEquiv j = (e.rightPieceEquiv j).trans (e'.rightPieceEquiv (τ j)) := by
  ext; rfl

private theorem injective_prod_imp (e : Equiv C D σ τ)
    (hinj : Function.Injective (C.left.prod C.right)) :
    Function.Injective (D.left.prod D.right) := by
  intro b₁ b₂ hb
  have hfst : D.left b₁ = D.left b₂ := congrArg Prod.fst hb
  have hsnd : D.right b₁ = D.right b₂ := congrArg Prod.snd hb
  apply e.middle.symm.injective
  apply hinj
  refine Prod.ext (e.left.injective ?_) (e.right.injective ?_)
  · change e.left (C.left (e.middle.symm b₁)) = e.left (C.left (e.middle.symm b₂))
    rw [left_comm_apply, left_comm_apply, e.middle.apply_symm_apply, e.middle.apply_symm_apply,
      hfst]
  · change e.right (C.right (e.middle.symm b₁)) = e.right (C.right (e.middle.symm b₂))
    rw [right_comm_apply, right_comm_apply, e.middle.apply_symm_apply, e.middle.apply_symm_apply,
      hsnd]

/-- An equivalence of graded correspondences preserves and reflects joint injectivity of the paired
span map `(C.left, C.right)`. -/
theorem injective_prod_iff (e : Equiv C D σ τ) :
    Function.Injective (C.left.prod C.right) ↔ Function.Injective (D.left.prod D.right) :=
  ⟨e.injective_prod_imp, e.symm.injective_prod_imp⟩

section IntertwineTotalLift

variable [DecidableEq ι] [DecidableEq ι']
  [DirectSum.Decomposition 𝒰] [DirectSum.Decomposition 𝒰']

/-- An equivalence of graded correspondences intertwines the left total lifts on all mixed
inputs. -/
theorem middle_comp_liftLeftTotal (e : Equiv C D σ τ) :
    e.middle.toLinearMap.comp C.liftLeftTotal = D.liftLeftTotal.comp e.left.toLinearMap :=
  e.toHom.middle_comp_liftLeftTotal_of_reflects_admissible fun i hi ↦
    (e.admissible_left_iff i).mp hi

/-- Pointwise intertwining formula for left total lifts across an equivalence. -/
@[simp] theorem middle_liftLeftTotal_apply (e : Equiv C D σ τ) (x : U) :
    e.middle (C.liftLeftTotal x) = D.liftLeftTotal (e.left x) :=
  DFunLike.congr_fun e.middle_comp_liftLeftTotal x

/-- An equivalence of graded correspondences intertwines the total transfers on all mixed inputs. -/
theorem right_comp_totalTransfer (e : Equiv C D σ τ) :
    e.right.toLinearMap.comp C.totalTransfer = D.totalTransfer.comp e.left.toLinearMap :=
  e.toHom.right_comp_totalTransfer_of_reflects_admissible fun i hi ↦
    (e.admissible_left_iff i).mp hi

/-- Pointwise intertwining formula for total transfers across an equivalence. -/
@[simp] theorem right_totalTransfer_apply (e : Equiv C D σ τ) (x : U) :
    e.right (C.totalTransfer x) = D.totalTransfer (e.left x) :=
  DFunLike.congr_fun e.right_comp_totalTransfer x

end IntertwineTotalLift

section IntertwineTransfer

variable [DecidableEq κ] [DecidableEq κ']
  [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒱']

/-- An equivalence of graded correspondences intertwines the individual homogeneous piece transfers
via its restricted left and right piece equivalences. -/
theorem rightPieceEquiv_comp_transfer (e : Equiv C D σ τ) (i : I) (j : κ) :
    (e.rightPieceEquiv j).toLinearMap.comp (C.transfer i j) =
      (D.transfer ⟨σ i, (e.admissible_left_iff i).mpr i.property⟩ (τ j)).comp
        (e.leftPieceEquiv i).toLinearMap := by
  ext a
  have h := (e.toHom.transfer_map_of_injective τ.injective i a j).symm
  have ha : (⟨e.toHom.left a, e.toHom.left_mem i a a.property⟩ : 𝒰' (σ i)) =
      e.leftPieceEquiv i a := Subtype.ext rfl
  rw [ha] at h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_rightPieceEquiv_apply,
    toHom_right] using h

/-- Pointwise intertwining formula for homogeneous piece transfers across an equivalence. -/
theorem rightPieceEquiv_transfer_apply (e : Equiv C D σ τ) (i : I) (j : κ) (a : 𝒰 i) :
    e.rightPieceEquiv j (C.transfer i j a) =
      D.transfer ⟨σ i, (e.admissible_left_iff i).mpr i.property⟩ (τ j)
        (e.leftPieceEquiv i a) :=
  DFunLike.congr_fun (e.rightPieceEquiv_comp_transfer i j) a

end IntertwineTransfer

end Equiv

end EquivAPI

section GraphClassification

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B] [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}

/-- Canonical equivalence `(graph 𝒰 𝒱 ψ).symm ≃ graph 𝒱 𝒰 ψ.symm` with middle isomorphism `ψ` and
identity chamber maps on `V` and `U`. -/
def graphSymmEquiv (𝒰 : ι → Submodule R U) (𝒱 : κ → Submodule R V) (ψ : U ≃ₗ[R] V) :
    Equiv (graph 𝒰 𝒱 ψ).symm (graph 𝒱 𝒰 ψ.symm)
      (_root_.Equiv.refl κ) (_root_.Equiv.refl ι) where
  middle := ψ
  left := LinearEquiv.refl R V
  right := LinearEquiv.refl R U
  left_comm := by ext u; simp
  right_comm := by ext u; simp
  left_mem_iff _ _ := Iff.rfl
  right_mem_iff _ _ := Iff.rfl
  admissible_left_iff _ := Iff.rfl
  admissible_right_iff _ := Iff.rfl
  middle_liftLeft j a := by
    rw [symm_liftLeft, graph_liftRight, graph_liftLeft]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply]
  middle_liftRight i a := by
    rw [symm_liftRight, graph_liftLeft, graph_liftRight]
    simp only [Submodule.coe_subtype, LinearMap.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.coe_coe, LinearEquiv.refl_apply]

/-- The middle equivalence of `graphSymmEquiv 𝒰 𝒱 ψ` is `ψ`. -/
@[simp] theorem graphSymmEquiv_middle (ψ : U ≃ₗ[R] V) : (graphSymmEquiv 𝒰 𝒱 ψ).middle = ψ := (rfl)

/-- The left equivalence of `graphSymmEquiv 𝒰 𝒱 ψ` is `LinearEquiv.refl R V`. -/
@[simp] theorem graphSymmEquiv_left (ψ : U ≃ₗ[R] V) :
    (graphSymmEquiv 𝒰 𝒱 ψ).left = LinearEquiv.refl R V := (rfl)

/-- The right equivalence of `graphSymmEquiv 𝒰 𝒱 ψ` is `LinearEquiv.refl R U`. -/
@[simp] theorem graphSymmEquiv_right (ψ : U ≃ₗ[R] V) :
    (graphSymmEquiv 𝒰 𝒱 ψ).right = LinearEquiv.refl R U := (rfl)

/-- The left total lift of the reversed graph correspondence `(graph 𝒰 𝒱 ψ).symm` is `ψ.symm`. -/
theorem graph_symm_liftLeftTotal [DecidableEq κ] [DirectSum.Decomposition 𝒱] (ψ : U ≃ₗ[R] V) :
    (graph 𝒰 𝒱 ψ).symm.liftLeftTotal = ψ.symm.toLinearMap := by
  symm
  apply (graph 𝒰 𝒱 ψ).symm.eq_liftLeftTotal
  · intro j; rw [symm_liftLeft, graph_liftRight]
  · intro j hj; exact (hj (Set.mem_univ j)).elim

/-- The total transfer of the reversed graph correspondence `(graph 𝒰 𝒱 ψ).symm` is `ψ.symm`. -/
theorem graph_symm_totalTransfer [DecidableEq κ] [DirectSum.Decomposition 𝒱] (ψ : U ≃ₗ[R] V) :
    (graph 𝒰 𝒱 ψ).symm.totalTransfer = ψ.symm.toLinearMap := by
  ext y
  rw [totalTransfer_apply, graph_symm_liftLeftTotal, symm_right, graph_left, LinearMap.id_apply]

/-- When a graded correspondence `C` with full admissible degree sets has bijective left and right
legs, `C.left` gives a canonical equivalence from `C` to the graph correspondence of
`C.right ∘ C.left⁻¹` with identity chamber maps. -/
noncomputable def equivGraphOfBijective
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ)
    (hL : Function.Bijective C.left) (hR : Function.Bijective C.right) :
    Equiv C
      (graph 𝒰 𝒱 ((LinearEquiv.ofBijective C.left hL).symm.trans
        (LinearEquiv.ofBijective C.right hR)))
      (_root_.Equiv.refl ι) (_root_.Equiv.refl κ) where
  middle := LinearEquiv.ofBijective C.left hL
  left := LinearEquiv.refl R U
  right := LinearEquiv.refl R V
  left_comm := by ext b; simp
  right_comm := by
    ext b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply, graph_right,
      LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_apply]
    rfl
  left_mem_iff _ _ := Iff.rfl
  right_mem_iff _ _ := Iff.rfl
  admissible_left_iff _ := Iff.rfl
  admissible_right_iff _ := Iff.rfl
  middle_liftLeft i a := by
    simp only [LinearEquiv.ofBijective_apply, left_liftLeft_apply, LinearEquiv.refl_apply,
      graph_liftLeft, Submodule.coe_subtype]
  middle_liftRight j a := by
    simp only [LinearEquiv.ofBijective_apply, LinearEquiv.refl_apply, graph_liftRight,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    congr 1
    apply (LinearEquiv.ofBijective C.right hR).injective
    rw [LinearEquiv.apply_symm_apply]
    exact C.right_liftRight_apply j a

/-- The middle equivalence of `equivGraphOfBijective C hL hR` is
`LinearEquiv.ofBijective C.left hL`. -/
@[simp] theorem equivGraphOfBijective_middle
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ)
    (hL : Function.Bijective C.left) (hR : Function.Bijective C.right) :
    (equivGraphOfBijective C hL hR).middle = LinearEquiv.ofBijective C.left hL := (rfl)

/-- The left equivalence of `equivGraphOfBijective C hL hR` is `LinearEquiv.refl R U`. -/
@[simp] theorem equivGraphOfBijective_left
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ)
    (hL : Function.Bijective C.left) (hR : Function.Bijective C.right) :
    (equivGraphOfBijective C hL hR).left = LinearEquiv.refl R U := (rfl)

/-- The right equivalence of `equivGraphOfBijective C hL hR` is `LinearEquiv.refl R V`. -/
@[simp] theorem equivGraphOfBijective_right
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ)
    (hL : Function.Bijective C.left) (hR : Function.Bijective C.right) :
    (equivGraphOfBijective C hL hR).right = LinearEquiv.refl R V := (rfl)

/-- Any equivalence `e : C ≃ graph 𝒰 𝒱 ψ` with left chamber map `refl` forces the middle isomorphism
to equal `C.left`. -/
theorem middle_toLinearMap_eq_left_of_equiv_graph
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ} {ψ : U ≃ₗ[R] V}
    (e : Equiv C (graph 𝒰 𝒱 ψ) (_root_.Equiv.refl ι) (_root_.Equiv.refl κ))
    (hL : e.left = LinearEquiv.refl R U) :
    e.middle.toLinearMap = C.left := by
  ext b
  simpa only [hL, LinearEquiv.refl_apply, graph_left, LinearMap.id_apply, LinearEquiv.coe_coe] using
    (e.left_comm_apply b).symm

/-- Any equivalence `e : C ≃ graph 𝒰 𝒱 ψ` with identity chamber maps uniquely determines
`ψ = C.right ∘ C.left⁻¹`. -/
theorem eq_symm_trans_of_equiv_graph
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ} {ψ : U ≃ₗ[R] V}
    (e : Equiv C (graph 𝒰 𝒱 ψ) (_root_.Equiv.refl ι) (_root_.Equiv.refl κ))
    (hL : e.left = LinearEquiv.refl R U) (hR : e.right = LinearEquiv.refl R V)
    (hbijL : Function.Bijective C.left) (hbijR : Function.Bijective C.right) :
    ψ = (LinearEquiv.ofBijective C.left hbijL).symm.trans
      (LinearEquiv.ofBijective C.right hbijR) := by
  ext u
  let αL := LinearEquiv.ofBijective C.left hbijL
  have hmid : ∀ b : B, e.middle b = αL b := fun b ↦
    DFunLike.congr_fun (middle_toLinearMap_eq_left_of_equiv_graph e hL) b
  have hcomm := e.right_comm_apply (αL.symm u)
  rw [hR, LinearEquiv.refl_apply, graph_right, LinearEquiv.coe_coe, hmid,
    αL.apply_symm_apply] at hcomm
  simpa only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply] using hcomm.symm

/-- A graded correspondence with full admissible sets is equivalent to a graph correspondence via
identity chamber maps if and only if both of its span legs are bijective. -/
theorem exists_equiv_graph_iff_bijective
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ) :
    (∃ (ψ : U ≃ₗ[R] V)
      (e : Equiv C (graph 𝒰 𝒱 ψ) (_root_.Equiv.refl ι) (_root_.Equiv.refl κ)),
      e.left = LinearEquiv.refl R U ∧ e.right = LinearEquiv.refl R V) ↔
      Function.Bijective C.left ∧ Function.Bijective C.right := by
  refine ⟨?_, fun ⟨hL, hR⟩ ↦ ⟨_, equivGraphOfBijective C hL hR, rfl, rfl⟩⟩
  rintro ⟨ψ, e, hL, hR⟩
  have hCL : C.left = e.middle.toLinearMap :=
    (middle_toLinearMap_eq_left_of_equiv_graph e hL).symm
  have hCR : C.right = (e.middle.trans ψ).toLinearMap := by
    ext b
    simpa only [hR, LinearEquiv.refl_apply, graph_right, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply] using e.right_comm_apply b
  rw [hCL, hCR]
  exact ⟨e.middle.bijective, (e.middle.trans ψ).bijective⟩

end GraphClassification

section IntWitnesses

private def boolProdSubmodule : Bool → Submodule ℤ (ℤ × ℤ)
  | true => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  | false => LinearMap.range (LinearMap.inr ℤ ℤ ℤ)

private theorem boolProdSubmodule_true_ne_bot : boolProdSubmodule true ≠ ⊥ := by
  intro h
  have hmem1 : ((1 : ℤ), (0 : ℤ)) ∈ boolProdSubmodule true := ⟨1, rfl⟩
  rw [h, Submodule.mem_bot] at hmem1
  exact one_ne_zero (congrArg Prod.fst hmem1)

private theorem boolProdSubmodule_false_ne_bot : boolProdSubmodule false ≠ ⊥ := by
  intro h
  have hmem1 : ((0 : ℤ), (1 : ℤ)) ∈ boolProdSubmodule false := ⟨1, rfl⟩
  rw [h, Submodule.mem_bot] at hmem1
  exact one_ne_zero (congrArg Prod.snd hmem1)

/-- Coordinate-swapping `ℤ`-linear automorphism on `ℤ × ℤ` realizes a non-identity self-equivalence
of the identity graph correspondence on `ℤ × ℤ` over boolean negation. -/
private theorem exists_nontrivial_equiv_ne_refl_int :
    ∃ (𝒰 : Bool → Submodule ℤ (ℤ × ℤ))
      (C : GradedCorrespondence (B := ℤ × ℤ) 𝒰 𝒰 Set.univ Set.univ)
      (σ : Bool ≃ Bool),
      𝒰 true ≠ ⊥ ∧ 𝒰 false ≠ ⊥ ∧ 𝒰 true ≠ 𝒰 false ∧
        σ ≠ _root_.Equiv.refl Bool ∧ Nonempty (Equiv C C σ σ) := by
  let C : GradedCorrespondence (B := ℤ × ℤ) boolProdSubmodule boolProdSubmodule Set.univ Set.univ :=
    graph boolProdSubmodule boolProdSubmodule (LinearEquiv.refl ℤ (ℤ × ℤ))
  let φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ := LinearEquiv.prodComm ℤ ℤ ℤ
  let σ : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hmem : ∀ (b : Bool) (x : ℤ × ℤ),
      φ x ∈ boolProdSubmodule (σ b) ↔ x ∈ boolProdSubmodule b := by
    intro b x
    cases b <;> refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩ <;>
      exact Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy)
  let e : Equiv C C σ σ :=
    { middle := φ
      left := φ
      right := φ
      left_comm := LinearMap.ext fun x ↦ by simp [C, φ]
      right_comm := LinearMap.ext fun x ↦ by simp [C, φ]
      left_mem_iff := hmem
      right_mem_iff := hmem
      admissible_left_iff := fun _ ↦ Iff.rfl
      admissible_right_iff := fun _ ↦ Iff.rfl
      middle_liftLeft := fun _ _ ↦ by simp [C, φ, Submodule.subtype_apply]
      middle_liftRight := fun _ _ ↦ by simp [C, φ, Submodule.subtype_apply] }
  have hne : boolProdSubmodule true ≠ boolProdSubmodule false := by
    intro h
    have hmem1 : ((1 : ℤ), (0 : ℤ)) ∈ boolProdSubmodule false := h ▸ ⟨1, rfl⟩
    rcases hmem1 with ⟨y, hy⟩
    exact one_ne_zero (congrArg Prod.fst hy).symm
  refine ⟨boolProdSubmodule, C, σ, boolProdSubmodule_true_ne_bot, boolProdSubmodule_false_ne_bot,
    hne, fun h ↦ ?_, ⟨e⟩⟩
  have ht : σ true = _root_.Equiv.refl Bool true := congrArg (fun f ↦ f true) h
  exact Bool.false_ne_true ht

/-- Over `ℤ`, a correspondence with a redundant middle factor `(ℤ × ℤ) × ℤ` is not equivalent along
any degree bijections `(σ, τ)` to the jointly injective graph correspondence on `ℤ × ℤ`. -/
private theorem exists_nontrivial_isEmpty_equiv_int :
    ∃ (𝒰 : Bool → Submodule ℤ (ℤ × ℤ))
      (C : GradedCorrespondence (B := ℤ × ℤ) 𝒰 𝒰 Set.univ Set.univ)
      (D : GradedCorrespondence (B := (ℤ × ℤ) × ℤ) 𝒰 𝒰 Set.univ Set.univ),
      𝒰 true ≠ ⊥ ∧ 𝒰 false ≠ ⊥ ∧ ∀ (σ τ : Bool ≃ Bool), IsEmpty (Equiv C D σ τ) := by
  let C : GradedCorrespondence (B := ℤ × ℤ) boolProdSubmodule boolProdSubmodule Set.univ Set.univ :=
    graph boolProdSubmodule boolProdSubmodule (LinearEquiv.refl ℤ (ℤ × ℤ))
  let D : GradedCorrespondence (B := (ℤ × ℤ) × ℤ)
      boolProdSubmodule boolProdSubmodule Set.univ Set.univ :=
    { left := LinearMap.fst ℤ (ℤ × ℤ) ℤ
      right := LinearMap.fst ℤ (ℤ × ℤ) ℤ
      liftLeft := fun i ↦ (LinearMap.inl ℤ (ℤ × ℤ) ℤ).comp (boolProdSubmodule i).subtype
      liftRight := fun j ↦ (LinearMap.inl ℤ (ℤ × ℤ) ℤ).comp (boolProdSubmodule j).subtype
      left_liftLeft := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      right_liftRight := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  refine ⟨boolProdSubmodule, C, D, boolProdSubmodule_true_ne_bot,
    boolProdSubmodule_false_ne_bot, fun σ τ ↦ ⟨fun e ↦ ?_⟩⟩
  have hC : Function.Injective (C.left.prod C.right) :=
    graph_injective (LinearEquiv.refl ℤ (ℤ × ℤ))
  have hD : Function.Injective (D.left.prod D.right) := (e.injective_prod_iff).mp hC
  have hzero : (D.left.prod D.right) ((0, 0), 1) = (D.left.prod D.right) ((0, 0), 0) := rfl
  have heq : (1 : ℤ) = 0 := congrArg Prod.snd (hD hzero)
  exact one_ne_zero heq

end IntWitnesses

end GradedCorrespondence

end GradedCorrespondence

end PaperLib

end
