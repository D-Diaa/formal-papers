/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.TensorProduct.GradedTensorMonoidal
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Basic
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength

import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Cocommutative Graded Hopf Superalgebra Structure on `SignedSym`

This module develops the cocommutative graded Hopf superalgebra structure on `TauCeti.SignedSym G`
over an arbitrary commutative ring `R`, proved unconditionally under standard Lean axioms, together
with Koszul-sign cross-term expansions and odd-degree realizations on rank-`2` free modules.

## Main definitions

* `PaperLib.SignedSym.gradedComul`: the graded comultiplication `Δ_G` extending
  `x ↦ ι_G(x) ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ ι_G(x)`.
* `PaperLib.SignedSym.gradedCounit`: the graded counit `ε_G` upgrading
  `TauCeti.SignedSym.augmentation G` to a graded `R`-algebra homomorphism into `trivialGrading R R`.
* `PaperLib.SignedSym.gradedMulHom`: the Koszul-signed graded multiplication homomorphism `μ_G`.
* `PaperLib.SignedSym.gradedAntipode`, `PaperLib.SignedSym.antipodeAlgEquiv`: the involutive
  graded antipode `S_G` induced by `-id_V` and its self-inverse `R`-algebra equivalence.

## Main results

* `PaperLib.SignedSym.gradedComul_generator`, `PaperLib.SignedSym.gradedComul_gradedMap`,
  `PaperLib.SignedSym.gradedComul_map`: generator primitivity and degree-`0` naturality of `Δ_G`.
* `PaperLib.SignedSym.gradedCounit_apply`, `PaperLib.SignedSym.gradedCounit_generator`,
  `PaperLib.SignedSym.gradedMulHom_tmul`, `PaperLib.SignedSym.gradedAntipode_generator`: generator
  and pure-tensor evaluation formulas for the counit, multiplication, and antipode.
* `PaperLib.SignedSym.gradedTensorLid_gradedCounit_comp_gradedComul`,
  `PaperLib.SignedSym.gradedTensorRid_gradedCounit_comp_gradedComul`,
  `PaperLib.SignedSym.gradedTensorBraiding_comp_gradedComul`,
  `PaperLib.SignedSym.gradedComul_coassoc`: left and right counitality, Koszul-braided
  cocommutativity, and coassociativity of `Δ_G`.
* `PaperLib.SignedSym.gradedAntipode_comp_self`,
  `PaperLib.SignedSym.gradedAntipode_of_mem_lengthPiece`,
  `PaperLib.SignedSym.gradedCounit_comp_gradedAntipode`,
  `PaperLib.SignedSym.gradedComul_comp_gradedAntipode`,
  `PaperLib.SignedSym.gradedMulHom_comp_gradedAntipode_left_comp_gradedComul`,
  `PaperLib.SignedSym.gradedMulHom_comp_gradedAntipode_right_comp_gradedComul`,
  `PaperLib.SignedSym.gradedMulHom_gradedAntipode_left_gradedComul`,
  `PaperLib.SignedSym.gradedMulHom_gradedAntipode_right_gradedComul`: antipode involution,
  word-length parity scaling `S_G(a) = (-1)^n a`, counit/comultiplication compatibility, and left
  and right Hopf antipode cancellation.
* `PaperLib.SignedSym.gradedComul_generator_mul_generator`,
  `PaperLib.SignedSym.exists_odd_hopf_koszul_sign`: Koszul-sign cross-term expansion on products
  of homogeneous generators and rank-`2` odd-degree non-symmetry over nontrivial commutative rings.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §§4–7, 11, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015), American
  Mathematical Society, Providence, RI, Ch. 5 & Ch. 9, ISBN 978-1-4704-3441-0.

## Tags

signed symmetric algebra, graded Hopf superalgebra, Koszul sign rule, antipode, comultiplication
-/

public section

open TauCeti
open TauCeti.SignedSym
open scoped DirectSum TensorProduct

/-! ### Cocommutative graded Hopf superalgebra structure on `SignedSym G` -/

namespace PaperLib.SignedSym

section HopfSuperalgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The graded comultiplication `Δ_G : SignedSym G → SignedSym G ᵍ⊗[R] SignedSym G` induced by the
degree-`0` diagonal `x ↦ (x, x)` followed by the product equivalence `ofProd G G`, sending every
generator `generator G x` to the primitive element `generator G x ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ generator G x`. -/
noncomputable def gradedComul (G : InternalGrading R V ℤ) :
    signedSymPiece G →ₐᵍ[R] gradedTensorGrading (signedSymPiece G) (signedSymPiece G) :=
  (ofProd G G).comp
    (gradedMap G (G.prod G) (LinearMap.inl R V V + LinearMap.inr R V V)
      ((G.isHomogeneous_inl G).add (G.isHomogeneous_inr G)))

/-- Explicit definition of `PaperLib.SignedSym.gradedComul` via `ofProd` and the diagonal map. -/
theorem gradedComul_def (G : InternalGrading R V ℤ) :
    gradedComul G =
      (ofProd G G).comp
        (gradedMap G (G.prod G) (LinearMap.inl R V V + LinearMap.inr R V V)
          ((G.isHomogeneous_inl G).add (G.isHomogeneous_inr G))) := (rfl)

/-- Every generator `generator G x` is primitive for `gradedComul G`:
`gradedComul G (generator G x) = generator G x ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ generator G x`. -/
@[simp, grind =]
theorem gradedComul_generator (G : InternalGrading R V ℤ) (x : V) :
    gradedComul G (generator G x) =
      generator G x ᵍ⊗ₜ[R] (1 : SignedSym G) + (1 : SignedSym G) ᵍ⊗ₜ[R] generator G x := by
  simp [gradedComul_def]

/-- `gradedComul` is natural with respect to `gradedMap` along degree-`0` homogeneous linear
maps. -/
theorem gradedComul_gradedMap {W : Type*} [AddCommGroup W] [Module R W]
    (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) :
    (gradedComul H).comp (gradedMap G H f hf) =
      (gradedTensorMap (gradedMap G H f hf) (gradedMap G H f hf)).comp (gradedComul G) := by
  ext x
  simp

/-- Pointwise naturality of `gradedComul` along `SignedSym.map`. -/
theorem gradedComul_map {W : Type*} [AddCommGroup W] [Module R W]
    (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (a : SignedSym G) :
    gradedComul H (map G H f hf a) =
      gradedTensorMap (gradedMap G H f hf) (gradedMap G H f hf) (gradedComul G a) := by
  simpa only [GradedAlgHom.comp_apply, gradedMap_apply] using
    GradedAlgHom.congr_fun (gradedComul_gradedMap G H f hf) a

/-- The graded counit `ε_G : SignedSym G → R` upgrading `SignedSym.augmentation G` to a graded
`R`-algebra homomorphism into `trivialGrading R R`. -/
noncomputable def gradedCounit (G : InternalGrading R V ℤ) :
    signedSymPiece G →ₐᵍ[R] trivialGrading R R :=
  gradedLift G (trivialGrading R R) 0 (by simp) (LinearMap.isHomogeneous_zero _ _ 0)

/-- Explicit characterization of `PaperLib.SignedSym.gradedCounit` via `augmentation`. -/
theorem gradedCounit_def (G : InternalGrading R V ℤ) :
    (gradedCounit G).toAlgHom = augmentation G := by
  apply hom_ext G
  intro x
  change gradedLift G (trivialGrading R R) 0 _ _ (generator G x) = augmentation G (generator G x)
  simp

/-- Evaluating `gradedCounit G` on `a : SignedSym G` agrees with `augmentation G a`. -/
@[simp, grind =]
theorem gradedCounit_apply (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedCounit G a = augmentation G a :=
  AlgHom.congr_fun (gradedCounit_def G) a

/-- `gradedCounit G` vanishes on every generator `generator G x`. -/
theorem gradedCounit_generator (G : InternalGrading R V ℤ) (x : V) :
    gradedCounit G (generator G x) = 0 := by
  simp

/-- The graded multiplication homomorphism
`μ_G : SignedSym G ᵍ⊗[R] SignedSym G →ₐᵍ[R] SignedSym G` multiplying homogeneous factors
(`a ᵍ⊗ₜ b ↦ a * b`), well-defined as a graded `R`-algebra homomorphism by Koszul
supercommutativity (`SignedSym.mul_eq_uzpow_smul_mul`). -/
noncomputable def gradedMulHom (G : InternalGrading R V ℤ) :
    gradedTensorGrading (signedSymPiece G) (signedSymPiece G) →ₐᵍ[R] signedSymPiece G :=
  gradedTensorLift (signedSymPiece G) (signedSymPiece G) (signedSymPiece G)
    (GradedAlgHom.id R (signedSymPiece G)) (GradedAlgHom.id R (signedSymPiece G))
    fun i j a b ↦ by
      simpa only [GradedAlgHom.id_apply, mul_comm j i] using
        mul_eq_uzpow_smul_mul G a.2 b.2

/-- Explicit definition of `PaperLib.SignedSym.gradedMulHom` via `gradedTensorLift`. -/
theorem gradedMulHom_def (G : InternalGrading R V ℤ) :
    gradedMulHom G =
      gradedTensorLift (signedSymPiece G) (signedSymPiece G) (signedSymPiece G)
        (GradedAlgHom.id R (signedSymPiece G)) (GradedAlgHom.id R (signedSymPiece G))
        (fun i j a b ↦ by
          simpa only [GradedAlgHom.id_apply, mul_comm j i] using
            mul_eq_uzpow_smul_mul G a.2 b.2) := (rfl)

/-- `gradedMulHom G` multiplies pure graded tensors: `a ᵍ⊗ₜ[R] b ↦ a * b`. -/
@[simp, grind =]
theorem gradedMulHom_tmul (G : InternalGrading R V ℤ) (a b : SignedSym G) :
    gradedMulHom G (a ᵍ⊗ₜ[R] b) = a * b := by
  rw [gradedMulHom_def, gradedTensorLift_tmul]
  rfl

/-- The involutive graded antipode `S_G : SignedSym G →ₐᵍ[R] SignedSym G` induced by negation
`-LinearMap.id : V →ₗ[R] V`, negating every generator. -/
noncomputable def gradedAntipode (G : InternalGrading R V ℤ) :
    signedSymPiece G →ₐᵍ[R] signedSymPiece G :=
  gradedMap G G (-LinearMap.id) (LinearMap.isHomogeneous_id G.piece).neg

/-- Explicit definition of `PaperLib.SignedSym.gradedAntipode` via `gradedMap`. -/
theorem gradedAntipode_def (G : InternalGrading R V ℤ) :
    gradedAntipode G =
      gradedMap G G (-LinearMap.id) (LinearMap.isHomogeneous_id G.piece).neg := (rfl)

/-- `gradedAntipode G` negates every generator `generator G x`. -/
@[simp, grind =]
theorem gradedAntipode_generator (G : InternalGrading R V ℤ) (x : V) :
    gradedAntipode G (generator G x) = -generator G x := by
  simp [gradedAntipode_def]

/-- Left counitality of the graded coalgebra structure on `SignedSym G`:
`gradedTensorLid ∘ (gradedCounit ᵍ⊗ id) ∘ gradedComul = id`. -/
@[simp]
theorem gradedTensorLid_gradedCounit_comp_gradedComul (G : InternalGrading R V ℤ) :
    (gradedTensorLid (signedSymPiece G)).comp
        ((gradedTensorMap (gradedCounit G) (GradedAlgHom.id R (signedSymPiece G))).comp
          (gradedComul G)) =
      GradedAlgHom.id R (signedSymPiece G) := by
  ext x
  simp

/-- Pointwise left counitality on `SignedSym G`. -/
@[simp]
theorem gradedTensorLid_gradedCounit_gradedComul (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedTensorLid (signedSymPiece G)
        (gradedTensorMap (gradedCounit G) (GradedAlgHom.id R (signedSymPiece G))
          (gradedComul G a)) = a :=
  GradedAlgHom.congr_fun (gradedTensorLid_gradedCounit_comp_gradedComul G) a

/-- Right counitality of the graded coalgebra structure on `SignedSym G`:
`gradedTensorRid ∘ (id ᵍ⊗ gradedCounit) ∘ gradedComul = id`. -/
@[simp]
theorem gradedTensorRid_gradedCounit_comp_gradedComul (G : InternalGrading R V ℤ) :
    (gradedTensorRid (signedSymPiece G)).comp
        ((gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedCounit G)).comp
          (gradedComul G)) =
      GradedAlgHom.id R (signedSymPiece G) := by
  ext x
  simp

/-- Pointwise right counitality on `SignedSym G`. -/
@[simp]
theorem gradedTensorRid_gradedCounit_gradedComul (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedTensorRid (signedSymPiece G)
        (gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedCounit G)
          (gradedComul G a)) = a :=
  GradedAlgHom.congr_fun (gradedTensorRid_gradedCounit_comp_gradedComul G) a

/-- Koszul-braided cocommutativity of `gradedComul G`:
`gradedTensorBraiding ∘ gradedComul = gradedComul`. -/
@[simp]
theorem gradedTensorBraiding_comp_gradedComul (G : InternalGrading R V ℤ) :
    (gradedTensorBraiding (signedSymPiece G) (signedSymPiece G)).comp (gradedComul G) =
      gradedComul G := by
  ext x
  simp [add_comm]

/-- Pointwise Koszul-braided cocommutativity of `gradedComul G`. -/
@[simp]
theorem gradedTensorBraiding_gradedComul (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedTensorBraiding (signedSymPiece G) (signedSymPiece G) (gradedComul G a) =
      gradedComul G a :=
  GradedAlgHom.congr_fun (gradedTensorBraiding_comp_gradedComul G) a

/-- Coassociativity of `gradedComul G` in the Koszul-signed triple graded tensor product:
`gradedTensorAssoc ∘ (gradedComul ᵍ⊗ id) ∘ gradedComul = (id ᵍ⊗ gradedComul) ∘ gradedComul`. -/
theorem gradedComul_coassoc (G : InternalGrading R V ℤ) :
    (gradedTensorAssoc (signedSymPiece G) (signedSymPiece G) (signedSymPiece G)).comp
        ((gradedTensorMap (gradedComul G) (GradedAlgHom.id R (signedSymPiece G))).comp
          (gradedComul G)) =
      (gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedComul G)).comp
        (gradedComul G) := by
  apply gradedHom_ext
  intro x
  simp only [GradedAlgHom.comp_apply, gradedComul_generator, map_add, gradedTensorMap_tmul,
    GradedAlgHom.id_apply, map_one, gradedTensor_add_tmul, gradedTensor_tmul_add]
  have h1 : (1 : signedSymPiece G ᵍ⊗[R] signedSymPiece G) =
      (1 : SignedSym G) ᵍ⊗ₜ[R] (1 : SignedSym G) := (rfl)
  rw [h1, gradedTensorAssoc_tmul, gradedTensorAssoc_tmul, gradedTensorAssoc_tmul, add_assoc]

/-- Pointwise coassociativity of `gradedComul G`. -/
theorem gradedTensorAssoc_gradedComul (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedTensorAssoc (signedSymPiece G) (signedSymPiece G) (signedSymPiece G)
        (gradedTensorMap (gradedComul G) (GradedAlgHom.id R (signedSymPiece G))
          (gradedComul G a)) =
      gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedComul G)
        (gradedComul G a) :=
  GradedAlgHom.congr_fun (gradedComul_coassoc G) a

/-- The graded antipode `gradedAntipode G` is an involution: `S_G ∘ S_G = id`. -/
@[simp]
theorem gradedAntipode_comp_self (G : InternalGrading R V ℤ) :
    (gradedAntipode G).comp (gradedAntipode G) = GradedAlgHom.id R (signedSymPiece G) := by
  ext x
  simp

/-- Pointwise involution of `gradedAntipode G`. -/
@[simp]
theorem gradedAntipode_gradedAntipode (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedAntipode G (gradedAntipode G a) = a :=
  GradedAlgHom.congr_fun (gradedAntipode_comp_self G) a

/-- The involutive graded antipode bundled as a self-inverse `R`-algebra equivalence
`SignedSym G ≃ₐ[R] SignedSym G`. -/
noncomputable def antipodeAlgEquiv (G : InternalGrading R V ℤ) :
    SignedSym G ≃ₐ[R] SignedSym G :=
  AlgEquiv.ofAlgHom (gradedAntipode G).toAlgHom (gradedAntipode G).toAlgHom
    (congrArg GradedAlgHom.toAlgHom (gradedAntipode_comp_self G))
    (congrArg GradedAlgHom.toAlgHom (gradedAntipode_comp_self G))

/-- Explicit characterization of `PaperLib.SignedSym.antipodeAlgEquiv` via `gradedAntipode`. -/
theorem antipodeAlgEquiv_def (G : InternalGrading R V ℤ) :
    (antipodeAlgEquiv G).toAlgHom = (gradedAntipode G).toAlgHom := (rfl)

/-- Evaluating `antipodeAlgEquiv G` agrees with `gradedAntipode G`. -/
@[simp]
theorem antipodeAlgEquiv_apply (G : InternalGrading R V ℤ) (a : SignedSym G) :
    antipodeAlgEquiv G a = gradedAntipode G a := (rfl)

/-- `antipodeAlgEquiv G` is self-inverse. -/
@[simp]
theorem antipodeAlgEquiv_symm (G : InternalGrading R V ℤ) :
    (antipodeAlgEquiv G).symm = antipodeAlgEquiv G := by
  ext a
  rfl

/-- On every element `a` of word length `n`, the graded antipode acts as multiplication by
`(-1 : R) ^ n`. -/
theorem gradedAntipode_of_mem_lengthPiece (G : InternalGrading R V ℤ) {n : ℕ} {a : SignedSym G}
    (ha : a ∈ lengthPiece G n) :
    gradedAntipode G a = (-1 : R) ^ n • a := by
  refine length_induction G (P := fun n a ↦ gradedAntipode G a = (-1 : R) ^ n • a)
    (fun r ↦ by simp)
    (fun n a b ha hb ↦ by rw [map_add, ha, hb, smul_add])
    (fun n x a ha ↦ ?_) ha
  rw [map_mul, gradedAntipode_generator, ha, pow_succ', mul_smul_comm,
    neg_mul (generator G x), smul_neg, neg_one_mul, ← neg_smul]

/-- Compatibility of `gradedAntipode G` with `gradedCounit G`: `ε_G ∘ S_G = ε_G`. -/
@[simp]
theorem gradedCounit_comp_gradedAntipode (G : InternalGrading R V ℤ) :
    (gradedCounit G).comp (gradedAntipode G) = gradedCounit G := by
  ext x
  simp

/-- Pointwise compatibility of `gradedAntipode G` with `augmentation G`. -/
@[simp]
theorem augmentation_gradedAntipode (G : InternalGrading R V ℤ) (a : SignedSym G) :
    augmentation G (gradedAntipode G a) = augmentation G a := by
  have h := GradedAlgHom.congr_fun (gradedCounit_comp_gradedAntipode G) a
  simpa only [GradedAlgHom.comp_apply, gradedCounit_apply] using h

/-- Compatibility of `gradedAntipode G` with `gradedComul G`:
`Δ_G ∘ S_G = (S_G ᵍ⊗ S_G) ∘ Δ_G`. -/
theorem gradedComul_comp_gradedAntipode (G : InternalGrading R V ℤ) :
    (gradedComul G).comp (gradedAntipode G) =
      (gradedTensorMap (gradedAntipode G) (gradedAntipode G)).comp (gradedComul G) :=
  gradedComul_gradedMap G G (-LinearMap.id) (LinearMap.isHomogeneous_id G.piece).neg

/-- Pointwise compatibility of `gradedAntipode G` with `gradedComul G`. -/
@[simp]
theorem gradedComul_gradedAntipode (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedComul G (gradedAntipode G a) =
      gradedTensorMap (gradedAntipode G) (gradedAntipode G) (gradedComul G a) :=
  GradedAlgHom.congr_fun (gradedComul_comp_gradedAntipode G) a

/-- Left graded Hopf antipode cancellation as an equality of graded `R`-algebra homomorphisms:
`μ_G ∘ (S_G ᵍ⊗ id) ∘ Δ_G = η_G ∘ ε_G`. -/
@[simp]
theorem gradedMulHom_comp_gradedAntipode_left_comp_gradedComul (G : InternalGrading R V ℤ) :
    (gradedMulHom G).comp
        ((gradedTensorMap (gradedAntipode G) (GradedAlgHom.id R (signedSymPiece G))).comp
          (gradedComul G)) =
      (gradedOfId (signedSymPiece G)).comp (gradedCounit G) := by
  ext x
  simp

/-- Left graded Hopf antipode cancellation as an equality of `R`-algebra homomorphisms:
`(μ_G ∘ (S_G ᵍ⊗ id) ∘ Δ_G).toAlgHom = (Algebra.ofId R (SignedSym G)).comp (augmentation G)`. -/
theorem gradedMulHom_comp_gradedAntipode_left_comp_gradedComul_toAlgHom
    (G : InternalGrading R V ℤ) :
    ((gradedMulHom G).comp
        ((gradedTensorMap (gradedAntipode G) (GradedAlgHom.id R (signedSymPiece G))).comp
          (gradedComul G))).toAlgHom =
      (Algebra.ofId R (SignedSym G)).comp (augmentation G) := by
  rw [gradedMulHom_comp_gradedAntipode_left_comp_gradedComul]
  ext a
  simp

/-- Pointwise left graded Hopf antipode cancellation on `SignedSym G`. -/
@[simp, grind =]
theorem gradedMulHom_gradedAntipode_left_gradedComul (G : InternalGrading R V ℤ) (a : SignedSym G) :
    gradedMulHom G
        (gradedTensorMap (gradedAntipode G) (GradedAlgHom.id R (signedSymPiece G))
          (gradedComul G a)) =
      algebraMap R (SignedSym G) (augmentation G a) := by
  have h :=
    GradedAlgHom.congr_fun (gradedMulHom_comp_gradedAntipode_left_comp_gradedComul G) a
  simpa only [GradedAlgHom.comp_apply, gradedOfId_apply, gradedCounit_apply] using h

/-- Right graded Hopf antipode cancellation as an equality of graded `R`-algebra homomorphisms:
`μ_G ∘ (id ᵍ⊗ S_G) ∘ Δ_G = η_G ∘ ε_G`. -/
@[simp]
theorem gradedMulHom_comp_gradedAntipode_right_comp_gradedComul (G : InternalGrading R V ℤ) :
    (gradedMulHom G).comp
        ((gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedAntipode G)).comp
          (gradedComul G)) =
      (gradedOfId (signedSymPiece G)).comp (gradedCounit G) := by
  ext x
  simp

/-- Right graded Hopf antipode cancellation as an equality of `R`-algebra homomorphisms:
`(μ_G ∘ (id ᵍ⊗ S_G) ∘ Δ_G).toAlgHom = (Algebra.ofId R (SignedSym G)).comp (augmentation G)`. -/
theorem gradedMulHom_comp_gradedAntipode_right_comp_gradedComul_toAlgHom
    (G : InternalGrading R V ℤ) :
    ((gradedMulHom G).comp
        ((gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedAntipode G)).comp
          (gradedComul G))).toAlgHom =
      (Algebra.ofId R (SignedSym G)).comp (augmentation G) := by
  rw [gradedMulHom_comp_gradedAntipode_right_comp_gradedComul]
  ext a
  simp

/-- Pointwise right graded Hopf antipode cancellation on `SignedSym G`. -/
@[simp, grind =]
theorem gradedMulHom_gradedAntipode_right_gradedComul (G : InternalGrading R V ℤ)
    (a : SignedSym G) :
    gradedMulHom G
        (gradedTensorMap (GradedAlgHom.id R (signedSymPiece G)) (gradedAntipode G)
          (gradedComul G a)) =
      algebraMap R (SignedSym G) (augmentation G a) := by
  have h :=
    GradedAlgHom.congr_fun (gradedMulHom_comp_gradedAntipode_right_comp_gradedComul G) a
  simpa only [GradedAlgHom.comp_apply, gradedOfId_apply, gradedCounit_apply] using h

end HopfSuperalgebra

/-! ### Koszul sign cross-terms and odd-degree realizations -/

section KoszulSigns

private noncomputable def linearRetract {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (G : InternalGrading R V ℤ) : SignedSym G →ₗ[R] V :=
  let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R V := ⟨fun _ _ ↦ rfl⟩
  (TrivSqZeroExt.sndHom R V).comp
    (lift G (TrivSqZeroExt.inrHom R V) fun _ _ _ _ _ _ ↦ by simp).toLinearMap

private theorem linearRetract_generator {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (G : InternalGrading R V ℤ) (v : V) :
    linearRetract G (generator G v) = v := by
  simp [linearRetract]

private noncomputable def gradedTensorEval {R : Type*} [CommRing R]
    (G : InternalGrading R (Fin 2 →₀ R) ℤ) (π₁ π₂ : SignedSym G →ₗ[R] R) :
    (signedSymPiece G ᵍ⊗[R] signedSymPiece G) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map π₁ π₂ ∘ₗ
    (GradedTensorProduct.of R (signedSymPiece G) (signedSymPiece G)).symm.toLinearMap

private theorem gradedTensorEval_tmul {R : Type*} [CommRing R]
    (G : InternalGrading R (Fin 2 →₀ R) ℤ) (π₁ π₂ : SignedSym G →ₗ[R] R)
    (a b : SignedSym G) :
    gradedTensorEval G π₁ π₂ (a ᵍ⊗ₜ[R] b) = π₁ a * π₂ b := by
  simp [gradedTensorEval]

private theorem two_ne_zero_of_neg_one_eq_one {R : Type*} [Ring R]
    (h2 : (2 : R) ≠ 0) (h : (-1 : R) = 1) : False := by
  apply h2
  have h0 : (-1 : R) + 1 = 0 := neg_add_cancel 1
  rw [h, one_add_one_eq_two] at h0
  exact h0

/-- On homogeneous generators `u ∈ G.piece p` and `v ∈ G.piece q`, the comultiplication of
`generator G u * generator G v` expands with the Koszul sign `(-1)^(p * q)` on the swapped middle
cross-term `generator G v ᵍ⊗ₜ generator G u`. -/
theorem gradedComul_generator_mul_generator {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (G : InternalGrading R V ℤ) {p q : ℤ} {u v : V}
    (hu : u ∈ G.piece p) (hv : v ∈ G.piece q) :
    gradedComul G (generator G u * generator G v) =
      (generator G u * generator G v) ᵍ⊗ₜ[R] (1 : SignedSym G) +
        (generator G u ᵍ⊗ₜ[R] generator G v +
          ((q * p).negOnePow : ℤ) • (generator G v ᵍ⊗ₜ[R] generator G u)) +
        (1 : SignedSym G) ᵍ⊗ₜ[R] (generator G u * generator G v) := by
  have hu' : generator G u ∈ signedSymPiece G p := generator_mem_signedSymPiece G hu
  have hv' : generator G v ∈ signedSymPiece G q := generator_mem_signedSymPiece G hv
  rw [map_mul, gradedComul_generator, gradedComul_generator, add_mul, mul_add, mul_add]
  have hll :
      (generator G u ᵍ⊗ₜ[R] (1 : SignedSym G) * generator G v ᵍ⊗ₜ[R] 1 :
          signedSymPiece G ᵍ⊗[R] signedSymPiece G) =
        (generator G u * generator G v) ᵍ⊗ₜ[R] 1 := by
    rw [← GradedTensorProduct.includeLeft_apply, ← GradedTensorProduct.includeLeft_apply,
      ← map_mul, GradedTensorProduct.includeLeft_apply]
  have hrr :
      ((1 : SignedSym G) ᵍ⊗ₜ[R] generator G u * 1 ᵍ⊗ₜ[R] generator G v :
          signedSymPiece G ᵍ⊗[R] signedSymPiece G) =
        1 ᵍ⊗ₜ[R] (generator G u * generator G v) := by
    rw [← GradedTensorProduct.includeRight_apply, ← GradedTensorProduct.includeRight_apply,
      ← map_mul, GradedTensorProduct.includeRight_apply]
  have hrl :
      ((1 : SignedSym G) ᵍ⊗ₜ[R] generator G u * generator G v ᵍ⊗ₜ[R] 1 :
          signedSymPiece G ᵍ⊗[R] signedSymPiece G) =
        ((q * p).negOnePow : ℤ) • (generator G v ᵍ⊗ₜ[R] generator G u) := by
    rw [GradedTensorProduct.tmul_coe_mul_coe_tmul (signedSymPiece G) (signedSymPiece G)
      (1 : SignedSym G) ⟨generator G u, hu'⟩ ⟨generator G v, hv'⟩ (1 : SignedSym G),
      one_mul, mul_one, mul_comm p q, ← Int.negOnePow_def, Units.smul_def]
  rw [hll, GradedTensorProduct.tmul_one_mul_one_tmul, hrl, hrr]
  abel

/-- On the rank-`2` odd free module `Fin 2 →₀ R` over any nontrivial commutative ring `R`,
odd-degree generators `u, v ∈ G.piece 1` satisfy:
(1) `generator G u ᵍ⊗ₜ generator G v ≠ 0` and the signed middle cross-term expansion
`gradedComul G (generator G u * generator G v) = (generator G u * generator G v) ᵍ⊗ₜ 1 +
(generator G u ᵍ⊗ₜ generator G v - generator G v ᵍ⊗ₜ generator G u) +
1 ᵍ⊗ₜ (generator G u * generator G v)`;
(2) whenever `(2 : R) ≠ 0`, the middle cross-term is strictly non-symmetric and
`gradedAntipode G ≠ GradedAlgHom.id R (signedSymPiece G)`. -/
theorem exists_odd_hopf_koszul_sign (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (G : InternalGrading R (Fin 2 →₀ R) ℤ) (u v : Fin 2 →₀ R),
      u ∈ G.piece 1 ∧ v ∈ G.piece 1 ∧
      (generator G u ᵍ⊗ₜ[R] generator G v : signedSymPiece G ᵍ⊗[R] signedSymPiece G) ≠ 0 ∧
      gradedComul G (generator G u * generator G v) =
        (generator G u * generator G v) ᵍ⊗ₜ[R] (1 : SignedSym G) +
          (generator G u ᵍ⊗ₜ[R] generator G v - generator G v ᵍ⊗ₜ[R] generator G u) +
          (1 : SignedSym G) ᵍ⊗ₜ[R] (generator G u * generator G v) ∧
      ((2 : R) ≠ 0 →
        (generator G u ᵍ⊗ₜ[R] generator G v - generator G v ᵍ⊗ₜ[R] generator G u :
            signedSymPiece G ᵍ⊗[R] signedSymPiece G) ≠
          generator G u ᵍ⊗ₜ[R] generator G v + generator G v ᵍ⊗ₜ[R] generator G u ∧
        gradedAntipode G ≠ GradedAlgHom.id R (signedSymPiece G)) := by
  let G : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (1 : ℤ))
  let u : Fin 2 →₀ R := Finsupp.single 0 1
  let v : Fin 2 →₀ R := Finsupp.single 1 1
  have hu : u ∈ G.piece 1 := InternalGrading.single_mem_finsupp_piece 0 1
  have hv : v ∈ G.piece 1 := InternalGrading.single_mem_finsupp_piece 1 1
  let ret := linearRetract G
  let π₀ : SignedSym G →ₗ[R] R := (Finsupp.lapply (0 : Fin 2)).comp ret
  let π₁ : SignedSym G →ₗ[R] R := (Finsupp.lapply (1 : Fin 2)).comp ret
  let eval01 := gradedTensorEval G π₀ π₁
  let eval10 := gradedTensorEval G π₁ π₀
  have heval01_uv : eval01 (generator G u ᵍ⊗ₜ[R] generator G v) = 1 := by
    simp [eval01, gradedTensorEval_tmul, π₀, π₁, ret, linearRetract_generator, u, v]
  have heval10_vu : eval10 (generator G v ᵍ⊗ₜ[R] generator G u) = 1 := by
    simp [eval10, gradedTensorEval_tmul, π₀, π₁, ret, linearRetract_generator, u, v]
  have heval10_uv : eval10 (generator G u ᵍ⊗ₜ[R] generator G v) = 0 := by
    simp [eval10, gradedTensorEval_tmul, π₀, π₁, ret, linearRetract_generator, u, v]
  refine ⟨G, u, v, hu, hv, ?_, ?_, ?_⟩
  · intro hzero
    exact one_ne_zero (by rw [← heval01_uv, hzero, map_zero])
  · rw [gradedComul_generator_mul_generator G hu hv]
    have hsign : ((1 : ℤ) * 1).negOnePow = -1 := Int.negOnePow_odd _ ⟨0, by ring⟩
    rw [hsign, Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg]
  · intro h2
    refine ⟨?_, ?_⟩
    · intro hsym
      have happ := congrArg eval10 hsym
      rw [map_sub, map_add, heval10_uv, heval10_vu, zero_sub, zero_add] at happ
      exact two_ne_zero_of_neg_one_eq_one h2 happ
    · intro hid
      have happ := congrArg ret (GradedAlgHom.congr_fun hid (generator G u))
      rw [gradedAntipode_generator, map_neg, GradedAlgHom.id_apply,
        linearRetract_generator] at happ
      have happ0 := congrArg (fun f : Fin 2 →₀ R ↦ f 0) happ
      simp only [Finsupp.coe_neg, Pi.neg_apply, u, Finsupp.single_eq_same] at happ0
      exact two_ne_zero_of_neg_one_eq_one h2 happ0

end KoszulSigns

section Examples

example :
    ∃ (G : InternalGrading ℤ (Fin 2 →₀ ℤ) ℤ) (u v : Fin 2 →₀ ℤ),
      u ∈ G.piece 1 ∧ v ∈ G.piece 1 ∧
      (generator G u ᵍ⊗ₜ[ℤ] generator G v : signedSymPiece G ᵍ⊗[ℤ] signedSymPiece G) ≠ 0 ∧
      gradedComul G (generator G u * generator G v) =
        (generator G u * generator G v) ᵍ⊗ₜ[ℤ] (1 : SignedSym G) +
          (generator G u ᵍ⊗ₜ[ℤ] generator G v - generator G v ᵍ⊗ₜ[ℤ] generator G u) +
          (1 : SignedSym G) ᵍ⊗ₜ[ℤ] (generator G u * generator G v) ∧
      (generator G u ᵍ⊗ₜ[ℤ] generator G v - generator G v ᵍ⊗ₜ[ℤ] generator G u :
          signedSymPiece G ᵍ⊗[ℤ] signedSymPiece G) ≠
        generator G u ᵍ⊗ₜ[ℤ] generator G v + generator G v ᵍ⊗ₜ[ℤ] generator G u ∧
      gradedAntipode G ≠ GradedAlgHom.id ℤ (signedSymPiece G) := by
  obtain ⟨G, u, v, hu, hv, hne, hcomul, hskew⟩ := exists_odd_hopf_koszul_sign ℤ
  exact ⟨G, u, v, hu, hv, hne, hcomul, hskew (by decide)⟩

end Examples

end PaperLib.SignedSym
