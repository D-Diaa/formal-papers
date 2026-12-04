/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Cartan
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtEuler

import PaperLib.RepresentationTheory.GrothendieckGroup.BlockEquivalence
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Central-Idempotent Corners and Block Hom-Euler Orthogonality

Building on `PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Cartan`,
this module establishes two block-decomposition results under standard Lean axioms:

1. **Central-idempotent Peirce corner decompositions**: for any central idempotent
   `e ∈ centralIdempotents R` with complementary central idempotent `1 - e`, the canonical ring
   isomorphism `R ≃+* eR × (1 - e)R` induces product decompositions of `K₀(proj R)` and
   `G₀(mod R)` intertwining `TauCeti.cartanMap` and transferring injectivity, surjectivity, and
   bijectivity.
2. **Block orthogonality of the projective Hom-Euler pairing**: over a product `k`-algebra
   `A₁ × A₂` of finite-dimensional algebras over a field `k`, `TauCeti.projectiveExtEuler` splits
   additively across the two blocks and vanishes identically on cross-block pairs.

## Main definitions

* `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv`: canonical Peirce corner ring
  isomorphism `R ≃+* eR × (1 - e)R` attached to a central idempotent `e ∈ centralIdempotents R`.
* `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv`: central-idempotent block
  decomposition `K₀(proj R) ≃+ K₀(proj eR) × K₀(proj (1 - e)R)`.
* `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv`: central-idempotent block
  decomposition `G₀(mod R) ≃+ G₀(mod eR) × G₀(mod (1 - e)R)`.

## Main results

* `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv_apply`,
  `PaperLib.BlockOrthogonality.val_fst_centralIdempotentCornerRingEquiv`,
  `PaperLib.BlockOrthogonality.val_snd_centralIdempotentCornerRingEquiv`,
  `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv_symm_apply`: evaluation and
  inverse formulas for the Peirce corner ring isomorphism.
* `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv_def`,
  `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv_of`,
  `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv_symm_of_of`,
  `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv_def`,
  `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv_of`,
  `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv_symm_of_of`: generator evaluation
  and inverse formulas for the central-idempotent `K₀` and `G₀` decompositions.
* `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv_cartanMap`,
  `PaperLib.BlockOrthogonality.cartanMap_injective_iff_centralIdempotent`,
  `PaperLib.BlockOrthogonality.cartanMap_surjective_iff_centralIdempotent`,
  `PaperLib.BlockOrthogonality.cartanMap_bijective_iff_centralIdempotent`: central-idempotent
  intertwining of `TauCeti.cartanMap` and blockwise transfer of injectivity, surjectivity, and
  bijectivity.
* `PaperLib.BlockOrthogonality.projectiveExtEuler_prod_eq_add`,
  `PaperLib.BlockOrthogonality.projectiveExtEuler_inl_inr_eq_zero`,
  `PaperLib.BlockOrthogonality.projectiveExtEuler_inr_inl_eq_zero`: block additivity and
  cross-block vanishing of `TauCeti.projectiveExtEuler`.

## References

* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  Vol. 189, Springer New York, NY, Section 18, doi:10.1007/978-1-4612-0525-8.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics, Vol. 145, American Mathematical Society, Chapter II, Sections 2, 6, and
  7, ISBN 978-0-8218-9132-2.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I* (2006), London Mathematical Society Student Texts, Vol. 65, Cambridge University
  Press, Chapter I, Section 4; Chapter III, Section 3.

## Tags

central idempotent, Peirce decomposition, corner ring, Grothendieck group, Cartan map, Euler form
-/

public section

namespace PaperLib.BlockOrthogonality

open TauCeti CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra ZeroObject

universe u

/-! ### Section 1: Central Idempotent Corner Decompositions -/

section CentralIdempotentCorners

variable {R : Type u} [Ring R] {e : R}

private lemma val_compress_of_mem_central {c : R} (hc : c ∈ centralIdempotents R) (r : R) :
    ((isIdempotentElem_of_mem_centralIdempotents hc).compress r).1 = c * r := by
  rw [IsIdempotentElem.val_compress, mul_assoc, ← mul_comm_of_mem_centralIdempotents hc r,
    ← mul_assoc, (isIdempotentElem_of_mem_centralIdempotents hc).eq]

private lemma compress_mul_of_mem_central {c : R} (hc : c ∈ centralIdempotents R) (r s : R) :
    (isIdempotentElem_of_mem_centralIdempotents hc).compress (r * s) =
      (isIdempotentElem_of_mem_centralIdempotents hc).compress r *
        (isIdempotentElem_of_mem_centralIdempotents hc).compress s := by
  apply Subtype.ext
  rw [IsIdempotentElem.Corner.val_mul, val_compress_of_mem_central hc,
    val_compress_of_mem_central hc, val_compress_of_mem_central hc]
  calc
    c * (r * s) = (c * c) * (r * s) := by rw [(isIdempotentElem_of_mem_centralIdempotents hc).eq]
    _ = c * (c * r) * s := by simp only [mul_assoc]
    _ = c * (r * c) * s := by rw [← mul_comm_of_mem_centralIdempotents hc r]
    _ = c * r * (c * s) := by simp only [mul_assoc]

/-- **Canonical Peirce corner ring isomorphism `R ≃+* eR × (1 - e)R`** attached to a central
idempotent `e ∈ centralIdempotents R`, sending `r` to `(e * r * e, (1 - e) * r * (1 - e))` (equal
on values to `(e * r, (1 - e) * r)`) with inverse `(a, b) ↦ a + b`. -/
def centralIdempotentCornerRingEquiv (he : e ∈ centralIdempotents R) :
    R ≃+* (isIdempotentElem_of_mem_centralIdempotents he).Corner ×
      (isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)).Corner where
  toFun r :=
    ((isIdempotentElem_of_mem_centralIdempotents he).compress r,
      (isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)).compress r)
  invFun p := p.1.1 + p.2.1
  left_inv r := by
    dsimp only
    rw [val_compress_of_mem_central he r,
      val_compress_of_mem_central (one_sub_mem_centralIdempotents he) r,
      sub_mul, one_mul, add_sub_cancel]
  right_inv p := by
    dsimp only
    have hid := isIdempotentElem_of_mem_centralIdempotents he
    have hid' := isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)
    have h1 := hid.mul_corner_val p.1
    have h2 := hid'.mul_corner_val p.2
    have ho1 : e * p.2.1 = 0 := by
      rw [← h2, ← mul_assoc, mul_sub, mul_one, hid.eq, sub_self, zero_mul]
    have ho2 : (1 - e) * p.1.1 = 0 := by
      rw [← h1, ← mul_assoc, sub_mul, one_mul, hid.eq, sub_self, zero_mul]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [IsIdempotentElem.val_compress, mul_add, h1, ho1, add_zero, hid.corner_val_mul]
    · rw [IsIdempotentElem.val_compress, mul_add, ho2, h2, zero_add, hid'.corner_val_mul]
  map_mul' r s := Prod.ext
    (compress_mul_of_mem_central he r s)
    (compress_mul_of_mem_central (one_sub_mem_centralIdempotents he) r s)
  map_add' r s := Prod.ext
    ((isIdempotentElem_of_mem_centralIdempotents he).compress_add r s)
    ((isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)).compress_add
      r s)

/-- Forward evaluation of `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv`. -/
theorem centralIdempotentCornerRingEquiv_apply (he : e ∈ centralIdempotents R) (r : R) :
    centralIdempotentCornerRingEquiv he r =
      ((isIdempotentElem_of_mem_centralIdempotents he).compress r,
        (isIdempotentElem_of_mem_centralIdempotents
          (one_sub_mem_centralIdempotents he)).compress r) :=
  (rfl)

/-- First corner projection of `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv`
sends `r` to `e * r`. -/
@[simp, grind =]
theorem val_fst_centralIdempotentCornerRingEquiv (he : e ∈ centralIdempotents R) (r : R) :
    ((centralIdempotentCornerRingEquiv he r).1).1 = e * r :=
  val_compress_of_mem_central he r

/-- Second corner projection of `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv`
sends `r` to `(1 - e) * r`. -/
@[simp, grind =]
theorem val_snd_centralIdempotentCornerRingEquiv (he : e ∈ centralIdempotents R) (r : R) :
    ((centralIdempotentCornerRingEquiv he r).2).1 = (1 - e) * r :=
  val_compress_of_mem_central (one_sub_mem_centralIdempotents he) r

/-- Inverse of `PaperLib.BlockOrthogonality.centralIdempotentCornerRingEquiv` adds the two
corner components in `R`. -/
@[simp, grind =]
theorem centralIdempotentCornerRingEquiv_symm_apply (he : e ∈ centralIdempotents R)
    (p : (isIdempotentElem_of_mem_centralIdempotents he).Corner ×
      (isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)).Corner) :
    (centralIdempotentCornerRingEquiv he).symm p = p.1.1 + p.2.1 :=
  (rfl)

/-- **Central-idempotent block decomposition of `K₀(proj R)`**:
`K₀(proj R) ≃+ K₀(proj eR) × K₀(proj (1 - e)R)`. -/
noncomputable def centralIdempotentProjectiveK0Equiv (he : e ∈ centralIdempotents R) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) ≃+
      ExactK0.{u}
        (finiteProjectiveModulesExactStructure
          (isIdempotentElem_of_mem_centralIdempotents he).Corner) ×
        ExactK0.{u}
          (finiteProjectiveModulesExactStructure
            (isIdempotentElem_of_mem_centralIdempotents
              (one_sub_mem_centralIdempotents he)).Corner) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (centralIdempotentCornerRingEquiv he).symm).finiteProjectiveModulesK0Equiv.trans
    (finiteProjectiveModulesK0ProdEquiv _ _)

/-- **Central-idempotent block decomposition of `G₀(mod R)`**:
`G₀(mod R) ≃+ G₀(mod eR) × G₀(mod (1 - e)R)`. -/
noncomputable def centralIdempotentModulesK0Equiv (he : e ∈ centralIdempotents R) :
    ExactK0.{u} (finiteModulesExactStructure R) ≃+
      ExactK0.{u}
        (finiteModulesExactStructure
          (isIdempotentElem_of_mem_centralIdempotents he).Corner) ×
        ExactK0.{u}
          (finiteModulesExactStructure
            (isIdempotentElem_of_mem_centralIdempotents
              (one_sub_mem_centralIdempotents he)).Corner) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (centralIdempotentCornerRingEquiv he).symm).finiteModulesK0Equiv.trans
    (finiteModulesK0ProdEquiv _ _)

/-- Composition formula for `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv`. -/
theorem centralIdempotentProjectiveK0Equiv_def (he : e ∈ centralIdempotents R) :
    centralIdempotentProjectiveK0Equiv he =
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          (centralIdempotentCornerRingEquiv he).symm).finiteProjectiveModulesK0Equiv.trans
        (finiteProjectiveModulesK0ProdEquiv _ _) :=
  (rfl)

/-- Action of `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv` on the class of a
projective `R`-module. -/
@[simp, grind =]
theorem centralIdempotentProjectiveK0Equiv_of (he : e ∈ centralIdempotents R)
    (P : (finiteProjectiveModules R).FullSubcategory) :
    centralIdempotentProjectiveK0Equiv he (ExactK0.of.{u, u, u + 1} P) =
      ((RingHom.fst _ _).finiteProjectiveModulesK0Extend
          ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
              (centralIdempotentCornerRingEquiv he).symm).finiteProjectiveModulesK0Equiv
            (ExactK0.of.{u, u, u + 1} P)),
        (RingHom.snd _ _).finiteProjectiveModulesK0Extend
          ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
              (centralIdempotentCornerRingEquiv he).symm).finiteProjectiveModulesK0Equiv
            (ExactK0.of.{u, u, u + 1} P))) :=
  finiteProjectiveModulesK0ProdEquiv_apply _ _ _

/-- Inverse action of `PaperLib.BlockOrthogonality.centralIdempotentProjectiveK0Equiv` on a pair
of corner projective classes. -/
@[simp, grind =]
theorem centralIdempotentProjectiveK0Equiv_symm_of_of (he : e ∈ centralIdempotents R)
    (P₁ : (finiteProjectiveModules
      (isIdempotentElem_of_mem_centralIdempotents he).Corner).FullSubcategory)
    (P₂ : (finiteProjectiveModules
      (isIdempotentElem_of_mem_centralIdempotents
        (one_sub_mem_centralIdempotents he)).Corner).FullSubcategory) :
    (centralIdempotentProjectiveK0Equiv he).symm
        (ExactK0.of.{u, u, u + 1} P₁, ExactK0.of.{u, u, u + 1} P₂) =
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          (centralIdempotentCornerRingEquiv he)).finiteProjectiveModulesK0Equiv
        (ExactK0.of.{u, u, u + 1} (finiteProjectiveModulesProdObj P₁ P₂)) := by
  simp [centralIdempotentProjectiveK0Equiv]

/-- Composition formula for `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv`. -/
theorem centralIdempotentModulesK0Equiv_def (he : e ∈ centralIdempotents R) :
    centralIdempotentModulesK0Equiv he =
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          (centralIdempotentCornerRingEquiv he).symm).finiteModulesK0Equiv.trans
        (finiteModulesK0ProdEquiv _ _) :=
  (rfl)

/-- Action of `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv` on the class of a
finitely generated `R`-module. -/
@[grind =]
theorem centralIdempotentModulesK0Equiv_of (he : e ∈ centralIdempotents R)
    (M : FGModuleCat.{u} R) :
    centralIdempotentModulesK0Equiv he (ExactK0.of M) =
      finiteModulesK0ProdEquiv _ _
        ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
            (centralIdempotentCornerRingEquiv he).symm).finiteModulesK0Equiv
          (ExactK0.of M)) :=
  (rfl)

/-- Inverse action of `PaperLib.BlockOrthogonality.centralIdempotentModulesK0Equiv` on a pair of
corner module classes. -/
@[simp, grind =]
theorem centralIdempotentModulesK0Equiv_symm_of_of (he : e ∈ centralIdempotents R)
    (M₁ : FGModuleCat.{u} (isIdempotentElem_of_mem_centralIdempotents he).Corner)
    (M₂ : FGModuleCat.{u}
      (isIdempotentElem_of_mem_centralIdempotents
        (one_sub_mem_centralIdempotents he)).Corner) :
    (centralIdempotentModulesK0Equiv he).symm (ExactK0.of M₁, ExactK0.of M₂) =
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          (centralIdempotentCornerRingEquiv he)).finiteModulesK0Equiv
        (ExactK0.of (fgModuleCatProdObj M₁ M₂)) := by
  simp [centralIdempotentModulesK0Equiv]

/-- **Central-idempotent corner intertwining of Cartan maps.** -/
@[simp, grind =]
theorem centralIdempotentModulesK0Equiv_cartanMap (he : e ∈ centralIdempotents R)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    centralIdempotentModulesK0Equiv he (cartanMap R u) =
      (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner
          ((centralIdempotentProjectiveK0Equiv he u).1),
        cartanMap
          (isIdempotentElem_of_mem_centralIdempotents (one_sub_mem_centralIdempotents he)).Corner
          ((centralIdempotentProjectiveK0Equiv he u).2)) := by
  simp only [centralIdempotentModulesK0Equiv, centralIdempotentProjectiveK0Equiv,
    AddEquiv.trans_apply]
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (centralIdempotentCornerRingEquiv he).symm
  have hmor : E.finiteModulesK0Equiv (cartanMap R u) =
      cartanMap _ (E.finiteProjectiveModulesK0Equiv u) :=
    (DFunLike.congr_fun E.cartanMap_comp_finiteProjectiveModulesK0Equiv u).symm
  rw [hmor, finiteModulesK0ProdEquiv_cartanMap]

/-- `cartanMap R` is injective iff both corner Cartan maps `cartanMap eR` and
`cartanMap (1 - e)R` are injective. -/
theorem cartanMap_injective_iff_centralIdempotent (he : e ∈ centralIdempotents R) :
    Function.Injective (cartanMap R) ↔
      Function.Injective
        (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner) ∧
        Function.Injective
          (cartanMap
            (isIdempotentElem_of_mem_centralIdempotents
              (one_sub_mem_centralIdempotents he)).Corner) := by
  have h : (centralIdempotentModulesK0Equiv he).toEquiv ∘ cartanMap R =
      Prod.map
        (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner)
        (cartanMap
          (isIdempotentElem_of_mem_centralIdempotents
            (one_sub_mem_centralIdempotents he)).Corner) ∘
        (centralIdempotentProjectiveK0Equiv he).toEquiv :=
    funext (centralIdempotentModulesK0Equiv_cartanMap he)
  rw [← Equiv.comp_injective _ (centralIdempotentModulesK0Equiv he).toEquiv, h,
    Equiv.injective_comp, Prod.map_injective]

/-- `cartanMap R` is surjective iff both corner Cartan maps `cartanMap eR` and
`cartanMap (1 - e)R` are surjective. -/
theorem cartanMap_surjective_iff_centralIdempotent (he : e ∈ centralIdempotents R) :
    Function.Surjective (cartanMap R) ↔
      Function.Surjective
        (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner) ∧
        Function.Surjective
          (cartanMap
            (isIdempotentElem_of_mem_centralIdempotents
              (one_sub_mem_centralIdempotents he)).Corner) := by
  have h : (centralIdempotentModulesK0Equiv he).toEquiv ∘ cartanMap R =
      Prod.map
        (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner)
        (cartanMap
          (isIdempotentElem_of_mem_centralIdempotents
            (one_sub_mem_centralIdempotents he)).Corner) ∘
        (centralIdempotentProjectiveK0Equiv he).toEquiv :=
    funext (centralIdempotentModulesK0Equiv_cartanMap he)
  rw [← Equiv.comp_surjective _ (centralIdempotentModulesK0Equiv he).toEquiv, h,
    Equiv.surjective_comp, Prod.map_surjective]

/-- `cartanMap R` is bijective iff both corner Cartan maps `cartanMap eR` and
`cartanMap (1 - e)R` are bijective. -/
theorem cartanMap_bijective_iff_centralIdempotent (he : e ∈ centralIdempotents R) :
    Function.Bijective (cartanMap R) ↔
      Function.Bijective
        (cartanMap (isIdempotentElem_of_mem_centralIdempotents he).Corner) ∧
        Function.Bijective
          (cartanMap
            (isIdempotentElem_of_mem_centralIdempotents
              (one_sub_mem_centralIdempotents he)).Corner) := by
  rw [Function.Bijective, cartanMap_injective_iff_centralIdempotent he,
    cartanMap_surjective_iff_centralIdempotent he]
  exact and_and_and_comm

end CentralIdempotentCorners

/-! ### Section 2: Block Orthogonality of Projective Hom-Euler Pairings -/

section HomEulerOrthogonality

variable (k : Type*) [Field k] (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] [Algebra k A₁] [Algebra k A₂]

private noncomputable def prodModuleCatHomEquiv
    (X₁ Y₁ : ModuleCat.{u} A₁) (X₂ Y₂ : ModuleCat.{u} A₂) :
    ((moduleCatProdInverse A₁ A₂).obj (X₁, X₂) →ₗ[A₁ × A₂]
        (moduleCatProdInverse A₁ A₂).obj (Y₁, Y₂)) ≃ₗ[k]
      (X₁ →ₗ[A₁] Y₁) × (X₂ →ₗ[A₂] Y₂) :=
  let hF : (moduleCatProdInverse A₁ A₂).FullyFaithful :=
    moduleCatProdEquivalence_inverse A₁ A₂ ▸
      (moduleCatProdEquivalence A₁ A₂).symm.fullyFaithfulFunctor
  LinearEquiv.symm
    { toEquiv :=
        (Equiv.prodCongr (ModuleCat.homLinearEquiv (S := k)).symm.toEquiv
            (ModuleCat.homLinearEquiv (S := k)).symm.toEquiv).trans
          ((hF.homEquiv (X := (X₁, X₂)) (Y := (Y₁, Y₂))).trans
            (ModuleCat.homLinearEquiv (S := k)).toEquiv)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ Prod.ext
        (ModuleCat.restrictScalars.smul_def (RingHom.fst A₁ A₂)
          (algebraMap k (A₁ × A₂) c) (f.1 x.1)).symm
        (ModuleCat.restrictScalars.smul_def (RingHom.snd A₁ A₂)
          (algebraMap k (A₁ × A₂) c) (f.2 x.2)).symm }

private lemma isNoetherian_hom_of_finite {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    (P : (finiteProjectiveModules A).FullSubcategory) (M : FGModuleCat.{u} A) :
    IsNoetherian k (P.obj →ₗ[A] M.obj) := by
  have : Module.Finite A M.obj := M.2
  have : Module.Finite k M.obj := .trans A M.obj
  have : Module.Finite A P.obj := (finiteProjectiveModules_iff.mp P.2).1
  have : Module.Finite k P.obj := .trans A P.obj
  exact isNoetherian_linearMap_of_finite

private theorem projectiveExtEuler_symm_of_of_eq_add [Module.Finite k A₁] [Module.Finite k A₂]
    (P₁ : (finiteProjectiveModules A₁).FullSubcategory)
    (P₂ : (finiteProjectiveModules A₂).FullSubcategory)
    (M₁ : FGModuleCat.{u} A₁) (M₂ : FGModuleCat.{u} A₂) :
    projectiveExtEuler k (A₁ × A₂)
        ((finiteProjectiveModulesK0ProdEquiv A₁ A₂).symm
          (ExactK0.of.{u, u, u + 1} P₁, ExactK0.of.{u, u, u + 1} P₂))
        ((finiteModulesK0ProdEquiv A₁ A₂).symm (ExactK0.of M₁, ExactK0.of M₂)) =
      projectiveExtEuler k A₁ (ExactK0.of.{u, u, u + 1} P₁) (ExactK0.of M₁) +
        projectiveExtEuler k A₂ (ExactK0.of.{u, u, u + 1} P₂) (ExactK0.of M₂) := by
  rw [finiteProjectiveModulesK0ProdEquiv_symm_of_of, finiteModulesK0ProdEquiv_symm_of_of,
    projectiveExtEuler_of_of, projectiveExtEuler_of_of, projectiveExtEuler_of_of,
    finiteProjectiveModulesProdObj_obj, fgModuleCatProdObj_obj]
  have hfin := (prodModuleCatHomEquiv k A₁ A₂ P₁.obj M₁.obj P₂.obj M₂.obj).finrank_eq
  have : IsNoetherian k (P₁.obj →ₗ[A₁] M₁.obj) := isNoetherian_hom_of_finite k P₁ M₁
  have : IsNoetherian k (P₂.obj →ₗ[A₂] M₂.obj) := isNoetherian_hom_of_finite k P₂ M₂
  rw [Module.finrank_prod] at hfin
  exact mod_cast hfin

private lemma exactK0_bilinear_ext {P' M' : Type (u + 1)} [Category.{u} P'] [Preadditive P']
    [HasZeroObject P'] [HasBinaryBiproducts P'] [EssentiallySmall.{u} P']
    [Category.{u} M'] [Preadditive M'] [HasZeroObject M']
    [HasBinaryBiproducts M'] [EssentiallySmall.{u} M']
    {EP : ExactStructure P'} {EM : ExactStructure M'}
    {f g : ExactK0.{u} EP →ₗ[ℤ] ExactK0.{u} EM →ₗ[ℤ] ℤ}
    (h : ∀ (X : P') (Y : M'),
      f (ExactK0.of.{u, u, u + 1} X) (ExactK0.of.{u, u, u + 1} Y) =
        g (ExactK0.of.{u, u, u + 1} X) (ExactK0.of.{u, u, u + 1} Y)) : f = g :=
  LinearMap.toAddMonoidHom_injective <| ExactK0.hom_ext fun X ↦
    LinearMap.toAddMonoidHom_injective <| ExactK0.hom_ext fun Y ↦ h X Y

/-- **Block additivity of the projective Hom-Euler pairing** across `A₁ × A₂`. -/
@[simp, grind =]
theorem projectiveExtEuler_prod_eq_add [Module.Finite k A₁] [Module.Finite k A₂]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure (A₁ × A₂)))
    (y : ExactK0.{u} (finiteModulesExactStructure (A₁ × A₂))) :
    projectiveExtEuler k (A₁ × A₂) u y =
      projectiveExtEuler k A₁ ((finiteProjectiveModulesK0ProdEquiv A₁ A₂ u).1)
          ((finiteModulesK0ProdEquiv A₁ A₂ y).1) +
        projectiveExtEuler k A₂ ((finiteProjectiveModulesK0ProdEquiv A₁ A₂ u).2)
          ((finiteModulesK0ProdEquiv A₁ A₂ y).2) := by
  -- Step 1: Pull `projectiveExtEuler k (A₁ × A₂)` back along the block decompositions.
  let eP := finiteProjectiveModulesK0ProdEquiv A₁ A₂
  let eM := finiteModulesK0ProdEquiv A₁ A₂
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := eP.symm.surjective u
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := eM.symm.surjective y
  rw [eP.apply_symm_apply, eM.apply_symm_apply]
  let bil := (projectiveExtEuler k (A₁ × A₂)).compl₁₂
    eP.symm.toIntLinearEquiv.toLinearMap eM.symm.toIntLinearEquiv.toLinearMap
  let inlP := LinearMap.inl ℤ (ExactK0.{u} (finiteProjectiveModulesExactStructure A₁))
    (ExactK0.{u} (finiteProjectiveModulesExactStructure A₂))
  let inrP := LinearMap.inr ℤ (ExactK0.{u} (finiteProjectiveModulesExactStructure A₁))
    (ExactK0.{u} (finiteProjectiveModulesExactStructure A₂))
  let inlM := LinearMap.inl ℤ (ExactK0.{u} (finiteModulesExactStructure A₁))
    (ExactK0.{u} (finiteModulesExactStructure A₂))
  let inrM := LinearMap.inr ℤ (ExactK0.{u} (finiteModulesExactStructure A₁))
    (ExactK0.{u} (finiteModulesExactStructure A₂))
  -- Step 2: Identify the four corner restrictions on `ExactK0.of` generators.
  have h11 : bil.compl₁₂ inlP inlM = projectiveExtEuler k A₁ :=
    exactK0_bilinear_ext fun P₁ M₁ ↦ by
      simpa [bil, eP, eM, inlP, inlM] using
        projectiveExtEuler_symm_of_of_eq_add k A₁ A₂ P₁ 0 M₁ 0
  have h22 : bil.compl₁₂ inrP inrM = projectiveExtEuler k A₂ :=
    exactK0_bilinear_ext fun P₂ M₂ ↦ by
      simpa [bil, eP, eM, inrP, inrM] using
        projectiveExtEuler_symm_of_of_eq_add k A₁ A₂ 0 P₂ 0 M₂
  have h12 : bil.compl₁₂ inlP inrM = 0 :=
    exactK0_bilinear_ext fun P₁ M₂ ↦ by
      simpa [bil, eP, eM, inlP, inrM] using
        projectiveExtEuler_symm_of_of_eq_add k A₁ A₂ P₁ 0 0 M₂
  have h21 : bil.compl₁₂ inrP inlM = 0 :=
    exactK0_bilinear_ext fun P₂ M₁ ↦ by
      simpa [bil, eP, eM, inrP, inlM] using
        projectiveExtEuler_symm_of_of_eq_add k A₁ A₂ 0 P₂ M₁ 0
  -- Step 3: Expand `(u₁, u₂)` and `(y₁, y₂)` via coordinate inclusions and sum.
  have hu : (u₁, u₂) = inlP u₁ + inrP u₂ := Prod.ext (add_zero u₁).symm (zero_add u₂).symm
  have hy : (y₁, y₂) = inlM y₁ + inrM y₂ := Prod.ext (add_zero y₁).symm (zero_add y₂).symm
  change bil (u₁, u₂) (y₁, y₂) =
    projectiveExtEuler k A₁ u₁ y₁ + projectiveExtEuler k A₂ u₂ y₂
  rw [hu, hy, map_add bil, LinearMap.add_apply, map_add, map_add]
  change bil.compl₁₂ inlP inlM u₁ y₁ + bil.compl₁₂ inlP inrM u₁ y₂ +
    (bil.compl₁₂ inrP inlM u₂ y₁ + bil.compl₁₂ inrP inrM u₂ y₂) = _
  rw [h11, h12, h21, h22, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, zero_add]

/-- Cross-block vanishing of `TauCeti.projectiveExtEuler`: block `1` projectives are orthogonal to
block `2` modules. -/
@[grind =]
theorem projectiveExtEuler_inl_inr_eq_zero [Module.Finite k A₁] [Module.Finite k A₂]
    (u₁ : ExactK0.{u} (finiteProjectiveModulesExactStructure A₁))
    (y₂ : ExactK0.{u} (finiteModulesExactStructure A₂)) :
    projectiveExtEuler k (A₁ × A₂)
        ((finiteProjectiveModulesK0ProdEquiv A₁ A₂).symm (u₁, 0))
        ((finiteModulesK0ProdEquiv A₁ A₂).symm (0, y₂)) = 0 := by
  rw [projectiveExtEuler_prod_eq_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- Cross-block vanishing of `TauCeti.projectiveExtEuler`: block `2` projectives are orthogonal to
block `1` modules. -/
@[grind =]
theorem projectiveExtEuler_inr_inl_eq_zero [Module.Finite k A₁] [Module.Finite k A₂]
    (u₂ : ExactK0.{u} (finiteProjectiveModulesExactStructure A₂))
    (y₁ : ExactK0.{u} (finiteModulesExactStructure A₁)) :
    projectiveExtEuler k (A₁ × A₂)
        ((finiteProjectiveModulesK0ProdEquiv A₁ A₂).symm (0, u₂))
        ((finiteModulesK0ProdEquiv A₁ A₂).symm (y₁, 0)) = 0 := by
  rw [projectiveExtEuler_prod_eq_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    map_zero, LinearMap.zero_apply, map_zero, add_zero]

end HomEulerOrthogonality

-- Sanity check: nontrivial central idempotent `(1, 0) ∈ k × k`, diagonal pairing `1`, and
-- cross-block vanishing of `projectiveExtEuler` over `k × k`.
example (k : Type u) [Field k] :
    let e : k × k := (1, 0)
    let P : (finiteProjectiveModules k).FullSubcategory :=
      ⟨ModuleCat.of k k, finiteProjectiveModules_iff.mpr ⟨Module.Finite.self k, .of_free⟩⟩
    let M : FGModuleCat.{u} k := FGModuleCat.of k k
    e ∈ centralIdempotents (k × k) ∧ e ≠ 0 ∧ e ≠ 1 ∧
      projectiveExtEuler k (k × k)
        ((finiteProjectiveModulesK0ProdEquiv k k).symm (ExactK0.of.{u, u, u + 1} P, 0))
        ((finiteModulesK0ProdEquiv k k).symm (ExactK0.of M, 0)) = 1 ∧
      projectiveExtEuler k (k × k)
        ((finiteProjectiveModulesK0ProdEquiv k k).symm (ExactK0.of.{u, u, u + 1} P, 0))
        ((finiteModulesK0ProdEquiv k k).symm (0, ExactK0.of M)) = 0 := by
  intro e P M
  have he : e ∈ centralIdempotents (k × k) :=
    mem_centralIdempotents.mpr
      ⟨by change e * e = e; ext <;> simp [e],
        Subring.mem_center_iff.mpr fun r ↦ by ext <;> simp [e]⟩
  have hdiag :
      projectiveExtEuler k (k × k)
        ((finiteProjectiveModulesK0ProdEquiv k k).symm (ExactK0.of.{u, u, u + 1} P, 0))
        ((finiteModulesK0ProdEquiv k k).symm (ExactK0.of M, 0)) = 1 := by
    rw [projectiveExtEuler_prod_eq_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      map_zero, add_zero, projectiveExtEuler_of_of]
    have hfin : Module.finrank k (P.obj →ₗ[k] M.obj) = 1 := by simp [P, M]
    exact mod_cast hfin
  exact ⟨he, fun h ↦ one_ne_zero (congrArg Prod.fst h), fun h ↦ zero_ne_one (congrArg Prod.snd h),
    hdiag, projectiveExtEuler_inl_inr_eq_zero k k k _ _⟩

-- Sanity check: central-idempotent Peirce corner projections on `ℤ × ℤ` at `e = (1, 0)`.
example (a b : ℤ) :
    let e : ℤ × ℤ := (1, 0)
    have he : e ∈ centralIdempotents (ℤ × ℤ) :=
      mem_centralIdempotents.mpr
        ⟨Prod.ext (mul_one 1) (mul_zero 0),
          Subring.mem_center_iff.mpr fun r ↦ Prod.ext (by simp [e]) (by simp [e])⟩
    ((centralIdempotentCornerRingEquiv he (a, b)).1).1 = (a, 0) ∧
      ((centralIdempotentCornerRingEquiv he (a, b)).2).1 = (0, b) := by
  intro e he
  simp only [val_fst_centralIdempotentCornerRingEquiv, val_snd_centralIdempotentCornerRingEquiv]
  exact ⟨Prod.ext (by simp [e]) (by simp [e]), Prod.ext (by simp [e]) (by simp [e])⟩

end PaperLib.BlockOrthogonality
