/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.HopfGalois

import PaperLib.RepresentationTheory.Semilinear.Descent
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Galois Descent of Regular-Subgroup Hopf–Galois Structures

This module implements the forward Greither–Pareigis construction attaching a Hopf–Galois
structure `Bialgebra.mkLeftHopfGaloisStructure K L N` on a finite Galois field extension `L / K`
to any regular permutation subgroup `N ≤ Equiv.Perm (L ≃ₐ[K] L)` normalized by left translations,
under standard Lean axioms.

## Main definitions

* `Bialgebra.leftNormAct`: conjugation action of `Γ` on a regular subgroup `N ≤ Equiv.Perm Γ`
  normalized by `Holomorph.leftRegSubgroup Γ`.
* `Bialgebra.mkLeftHopfGaloisStructure`: forward Greither–Pareigis Hopf–Galois structure
  `L[N]^Γ` attached to `N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)`.
* `Bialgebra.mkLeftHopfGaloisBaseChangeEquiv`: canonical `L`-bialgebra equivalence
  `L ⊗[K] (mkLeftHopfGaloisStructure K L N).hopfAlg ≃ₐc[L] MonoidAlgebra L N.1`.

## Main results

* `Bialgebra.coe_leftNormAct_apply`: coercion of `Bialgebra.leftNormAct N τ n` to
  `Equiv.Perm Γ` as conjugation by `Equiv.mulLeft τ`.
* `Bialgebra.mkLeftHopfGaloisBaseChangeEquiv_symm_single_galoisEndMap`: evaluation of
  `galoisEndMap` on the inverse image of `MonoidAlgebra.single n c`.
* `Bialgebra.mkLeftHopfGaloisBaseChangeEquiv_tensorMap_symm_single`: Galois equivariance of
  `Bialgebra.mkLeftHopfGaloisBaseChangeEquiv`.

## References

* C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*, J. Algebra
  **106** (1987), 239–258, `doi:10.1016/0021-8693(87)90029-9`.
* L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Mathematical Surveys and Monographs, vol. 80, American Mathematical Society, 2000,
  `ISBN 0-8218-2131-8`, `MR1767499`, `Zbl 0944.11038`.
-/

public section

open scoped Coalgebra TensorProduct

universe u

namespace Bialgebra

section ForwardGreitherPareigis

/-- Conjugation action of `Γ` on a regular subgroup `N ≤ Equiv.Perm Γ` normalized by
`Holomorph.leftRegSubgroup Γ`. -/
def leftNormAct {Γ : Type*} [Group Γ] (N : Holomorph.HopfGaloisLeftRegSubgroup Γ) :
    Γ →* MulAut N.1 where
  toFun τ :=
    { toFun := fun n ↦ ⟨Equiv.mulLeft τ * n.1 * (Equiv.mulLeft τ)⁻¹,
        (Subgroup.mem_normalizer_iff.mp
          (N.2.2 ((Holomorph.mem_leftRegSubgroup_iff _).mpr ⟨τ, rfl⟩)) n.1).mp n.2⟩
      invFun := fun n ↦ ⟨(Equiv.mulLeft τ)⁻¹ * n.1 * Equiv.mulLeft τ, by
        have hmem := N.2.2 ((Holomorph.mem_leftRegSubgroup_iff _).mpr ⟨τ⁻¹, rfl⟩)
        have hinv : Equiv.mulLeft τ⁻¹ = (Equiv.mulLeft τ)⁻¹ := by ext x; simp [Equiv.Perm.inv_def]
        rw [hinv] at hmem
        simpa using (Subgroup.mem_normalizer_iff.mp hmem n.1).mp n.2⟩
      left_inv := fun _ ↦
        Subtype.ext (by ext x; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def])
      right_inv := fun _ ↦
        Subtype.ext (by ext x; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def])
      map_mul' := fun _ _ ↦
        Subtype.ext (by ext x; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext <| by
    ext x
    simp [MulAut.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, mul_assoc]

/-- Coercion of `Bialgebra.leftNormAct N τ n` to `Equiv.Perm Γ` is conjugation by
`Equiv.mulLeft τ`. -/
@[simp, grind =]
theorem coe_leftNormAct_apply {Γ : Type*} [Group Γ]
    (N : Holomorph.HopfGaloisLeftRegSubgroup Γ) (τ : Γ) (n : N.1) :
    (leftNormAct N τ n : Equiv.Perm Γ) = Equiv.mulLeft τ * n.1 * (Equiv.mulLeft τ)⁻¹ := by rfl

private noncomputable def semilinearGroupAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L) :
    MonoidAlgebra L G →ₐ[K] MonoidAlgebra L G :=
  MonoidAlgebra.liftNCAlgHom (MonoidAlgebra.singleOneAlgHom.comp τ.toAlgHom)
    ((MonoidAlgebra.of L G).comp (act τ).toMonoidHom) fun c g ↦ by
      change Commute (MonoidAlgebra.single 1 (τ c)) (MonoidAlgebra.single (act τ g) 1)
      rw [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, mul_one, one_mul]

private lemma semilinearGroupAlgHom_single {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L) (g : G) (c : L) :
    semilinearGroupAlgHom act τ (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (act τ g) (τ c) := by
  simp [semilinearGroupAlgHom, MonoidAlgebra.liftNCAlgHom, MonoidAlgebra.singleOneAlgHom,
    MonoidAlgebra.of_apply]

private lemma semilinearGroupAlgHom_smul {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L) (a : L)
    (w : MonoidAlgebra L G) :
    semilinearGroupAlgHom act τ (a • w) = (τ a) • semilinearGroupAlgHom act τ w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | single g c =>
    rw [MonoidAlgebra.smul_single', semilinearGroupAlgHom_single, map_mul,
      semilinearGroupAlgHom_single, MonoidAlgebra.smul_single']

private noncomputable def semilinearGroupRep {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) :
    Representation K (L ≃ₐ[K] L) (MonoidAlgebra L G) where
  toFun τ := (semilinearGroupAlgHom act τ).toLinearMap
  map_one' := LinearMap.ext fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      change semilinearGroupAlgHom act 1 (u + v) = u + v
      rw [map_add]; exact congrArg₂ (· + ·) hu hv
    | single g c =>
      change semilinearGroupAlgHom act 1 (MonoidAlgebra.single g c) = MonoidAlgebra.single g c
      rw [semilinearGroupAlgHom_single, map_one]; rfl
  map_mul' τ₁ τ₂ := LinearMap.ext fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      change semilinearGroupAlgHom act (τ₁ * τ₂) (u + v) =
        semilinearGroupAlgHom act τ₁ (semilinearGroupAlgHom act τ₂ (u + v))
      rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
    | single g c =>
      change semilinearGroupAlgHom act (τ₁ * τ₂) (MonoidAlgebra.single g c) =
        semilinearGroupAlgHom act τ₁ (semilinearGroupAlgHom act τ₂ (MonoidAlgebra.single g c))
      rw [semilinearGroupAlgHom_single, semilinearGroupAlgHom_single,
        semilinearGroupAlgHom_single, map_mul, MulAut.mul_apply, AlgEquiv.mul_apply]

private noncomputable def invariantGroupSubalgebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) :
    Subalgebra K (MonoidAlgebra L G) where
  carrier := {w : MonoidAlgebra L G | ∀ τ : L ≃ₐ[K] L, semilinearGroupAlgHom act τ w = w}
  mul_mem' {x y} hx hy τ := by rw [map_mul, hx τ, hy τ]
  one_mem' τ := map_one _
  add_mem' {x y} hx hy τ := by rw [map_add, hx τ, hy τ]
  zero_mem' τ := map_zero _
  algebraMap_mem' c τ := AlgHom.commutes (semilinearGroupAlgHom act τ) c

private noncomputable def invariantGroupDescentAlgHom {K L : Type u} [Field K] [Field L]
    [Algebra K L] {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) :
    L ⊗[K] invariantGroupSubalgebra act →ₐ[L] MonoidAlgebra L G :=
  Algebra.TensorProduct.lift (Algebra.ofId L (MonoidAlgebra L G))
    (invariantGroupSubalgebra act).val fun a h ↦ by
      rw [Commute, SemiconjBy, Algebra.ofId_apply]
      exact Algebra.commutes a (h : MonoidAlgebra L G)

private lemma invariantGroupDescentAlgHom_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G)
    (a : L) (h : invariantGroupSubalgebra act) :
    invariantGroupDescentAlgHom act (a ⊗ₜ[K] h) = a • (h : MonoidAlgebra L G) := by
  dsimp only [invariantGroupDescentAlgHom]
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]; rfl

private noncomputable def invariantGroupDescentAlgEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    L ⊗[K] invariantGroupSubalgebra act ≃ₐ[L] MonoidAlgebra L G := by
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  have : (semilinearGroupRep act).IsSemilinear L :=
    ⟨fun τ a w ↦ semilinearGroupAlgHom_smul act τ a w⟩
  let subEq : invariantGroupSubalgebra act ≃ₗ[K] (semilinearGroupRep act).invariants :=
    { toFun := fun h ↦ ⟨h.1, (Representation.mem_invariants _ _).mpr h.2⟩
      invFun := fun h ↦ ⟨h.1, (Representation.mem_invariants _ _).mp h.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eL := LinearEquiv.baseChange K L _ _ subEq
  have hf_eq : (invariantGroupDescentAlgHom act).toLinearMap =
      ((semilinearGroupRep act).galoisDescentMap L) ∘ₗ eL.toLinearMap := by
    apply LinearMap.ext; intro z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a h =>
      change invariantGroupDescentAlgHom act (a ⊗ₜ[K] h) =
        (semilinearGroupRep act).galoisDescentMap L (a ⊗ₜ[K] subEq h)
      rw [invariantGroupDescentAlgHom_tmul, Representation.galoisDescentMap_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine AlgEquiv.ofBijective (invariantGroupDescentAlgHom act) ?_
  change Function.Bijective (invariantGroupDescentAlgHom act).toLinearMap; rw [hf_eq]
  exact ((semilinearGroupRep act).galoisDescentMap_bijective L).comp eL.bijective

private lemma invariantGroupDescentAlgEquiv_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (a : L) (h : invariantGroupSubalgebra act) :
    invariantGroupDescentAlgEquiv act (a ⊗ₜ[K] h) = a • (h : MonoidAlgebra L G) :=
  invariantGroupDescentAlgHom_tmul act a h

private noncomputable def tensorBaseChangeEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    {W₁ W₂ V₁ V₂ : Type u} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V₁] [Module L V₁] [AddCommGroup V₂] [Module L V₂]
    (e₁ : L ⊗[K] W₁ ≃ₗ[L] V₁) (e₂ : L ⊗[K] W₂ ≃ₗ[L] V₂) :
    L ⊗[K] (W₁ ⊗[K] W₂) ≃ₗ[L] V₁ ⊗[L] V₂ :=
  ((_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L L (L ⊗[K] W₁) W₂).trans
    (_root_.TensorProduct.AlgebraTensorModule.assoc K K L L W₁ W₂)).symm.trans
      (_root_.TensorProduct.congr e₁ e₂)

private lemma tensorBaseChangeEquiv_tmul {K L : Type u} [Field K] [Field L] [Algebra K L]
    {W₁ W₂ V₁ V₂ : Type u} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V₁] [Module L V₁] [AddCommGroup V₂] [Module L V₂]
    (e₁ : L ⊗[K] W₁ ≃ₗ[L] V₁) (e₂ : L ⊗[K] W₂ ≃ₗ[L] V₂) (a : L) (w₁ : W₁) (w₂ : W₂) :
    tensorBaseChangeEquiv e₁ e₂ (a ⊗ₜ[K] (w₁ ⊗ₜ[K] w₂)) =
      (e₁ (a ⊗ₜ[K] w₁)) ⊗ₜ[L] (e₂ (1 ⊗ₜ[K] w₂)) := by simp [tensorBaseChangeEquiv]

private noncomputable def semilinearTensorSquare {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L) :
    MonoidAlgebra L G ⊗[L] MonoidAlgebra L G →ₛₗ[τ.toRingHom]
      MonoidAlgebra L G ⊗[L] MonoidAlgebra L G :=
  _root_.TensorProduct.lift <| LinearMap.mk₂'ₛₗ τ.toRingHom τ.toRingHom
    (fun u v ↦ semilinearGroupAlgHom act τ u ⊗ₜ[L] semilinearGroupAlgHom act τ v)
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [semilinearGroupAlgHom_smul, _root_.TensorProduct.smul_tmul']; rfl)
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [semilinearGroupAlgHom_smul, _root_.TensorProduct.tmul_smul]; rfl)

private lemma semilinearTensorSquare_eq_conjugate {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] (invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act)) :
    semilinearTensorSquare act τ
        (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
          (invariantGroupDescentAlgEquiv act).toLinearEquiv z) =
      tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
        (invariantGroupDescentAlgEquiv act).toLinearEquiv
        (Representation.scalarExtension K (L ≃ₐ[K] L) L
          (invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act) τ z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a uv =>
    induction uv using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      rw [Representation.scalarExtension_tmul, tensorBaseChangeEquiv_tmul,
        tensorBaseChangeEquiv_tmul]
      change semilinearTensorSquare act τ
          ((invariantGroupDescentAlgEquiv act (a ⊗ₜ[K] u)) ⊗ₜ[L]
            (invariantGroupDescentAlgEquiv act (1 ⊗ₜ[K] v))) =
        (invariantGroupDescentAlgEquiv act ((τ • a) ⊗ₜ[K] u)) ⊗ₜ[L]
          (invariantGroupDescentAlgEquiv act (1 ⊗ₜ[K] v))
      rw [invariantGroupDescentAlgEquiv_tmul, invariantGroupDescentAlgEquiv_tmul,
        invariantGroupDescentAlgEquiv_tmul, one_smul]
      simp only [semilinearTensorSquare, _root_.TensorProduct.lift.tmul, LinearMap.mk₂'ₛₗ_apply,
        semilinearGroupAlgHom_smul, u.2 τ, v.2 τ]; rfl
    | add x y hx hy =>
      rw [_root_.TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma comul_single_eq {L G : Type*} [Field L] [Group G] (g : G) (c : L) :
    Coalgebra.comul (R := L) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ[L] MonoidAlgebra.single g 1 := by
  have hc : (Coalgebra.comul (R := L) c : L ⊗[L] L) = 1 ⊗ₜ[L] c := by simp
  rw [MonoidAlgebra.comul_single, hc]
  change MonoidAlgebra.single g 1 ⊗ₜ[L] MonoidAlgebra.single g c = _
  have h1 : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : L) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [h1, _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']

private lemma comul_semilinearTensorSquare {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L)
    (w : MonoidAlgebra L G) : Coalgebra.comul (R := L) (semilinearGroupAlgHom act τ w) =
      semilinearTensorSquare act τ (Coalgebra.comul (R := L) w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g c =>
    rw [semilinearGroupAlgHom_single, comul_single_eq, comul_single_eq]
    simp only [semilinearTensorSquare, _root_.TensorProduct.lift.tmul, LinearMap.mk₂'ₛₗ_apply,
      semilinearGroupAlgHom_single, map_one]

private lemma counit_semilinearGroupAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L)
    (w : MonoidAlgebra L G) : Coalgebra.counit (R := L) (semilinearGroupAlgHom act τ w) =
      τ (Coalgebra.counit (R := L) w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add (semilinearGroupAlgHom act τ), map_add (Coalgebra.counit (R := L)), hu, hv,
      ← map_add τ, ← map_add (Coalgebra.counit (R := L))]
  | single g c =>
    rw [semilinearGroupAlgHom_single, MonoidAlgebra.counit_single,
      MonoidAlgebra.counit_single]; rfl

private lemma antipode_semilinearGroupAlgHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L)
    (w : MonoidAlgebra L G) :
    HopfAlgebra.antipode L (semilinearGroupAlgHom act τ w) =
      semilinearGroupAlgHom act τ (HopfAlgebra.antipode L w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | single g c =>
    rw [semilinearGroupAlgHom_single, MonoidAlgebra.antipode_single,
      MonoidAlgebra.antipode_single, semilinearGroupAlgHom_single, map_inv]; rfl

private noncomputable def invariantGroupComul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    invariantGroupSubalgebra act →ₗ[K]
      invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act :=
  let H := invariantGroupSubalgebra act
  let Φ₂ := tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (invariantGroupDescentAlgEquiv act).toLinearEquiv
  (Representation.scalarExtensionInvariantsEquiv K (L ≃ₐ[K] L) L (H ⊗[K] H)).symm.toLinearMap ∘ₗ
    ((Φ₂.symm.toLinearMap.restrictScalars K ∘ₗ
      (Coalgebra.comul (R := L) (A := MonoidAlgebra L G)).restrictScalars K ∘ₗ
        H.val.toLinearMap).codRestrict
      (Representation.scalarExtension K (L ≃ₐ[K] L) L (H ⊗[K] H)).invariants fun h ↦
        (Representation.mem_invariants _ _).mpr fun τ ↦ Φ₂.injective <| by
          change Φ₂ (Representation.scalarExtension K (L ≃ₐ[K] L) L (H ⊗[K] H) τ
              (Φ₂.symm (Coalgebra.comul (R := L) h.1))) =
            Φ₂ (Φ₂.symm (Coalgebra.comul (R := L) h.1))
          rw [← semilinearTensorSquare_eq_conjugate, Φ₂.apply_symm_apply,
            ← comul_semilinearTensorSquare, h.2 τ])

private noncomputable def invariantGroupEmbedTwo {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act →ₗ[K]
      MonoidAlgebra L G ⊗[L] MonoidAlgebra L G :=
  (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (invariantGroupDescentAlgEquiv act).toLinearEquiv).toLinearMap.restrictScalars K ∘ₗ
      (Algebra.TensorProduct.includeRight (R := K) (A := L)).toLinearMap

private lemma invariantGroupEmbedTwo_tmul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (u v : invariantGroupSubalgebra act) :
    invariantGroupEmbedTwo act (u ⊗ₜ[K] v) =
      (u : MonoidAlgebra L G) ⊗ₜ[L] (v : MonoidAlgebra L G) := by
  simp [invariantGroupEmbedTwo, tensorBaseChangeEquiv_tmul, invariantGroupDescentAlgEquiv_tmul]

private lemma invariantGroupEmbedTwo_injective {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) : Function.Injective (invariantGroupEmbedTwo act) :=
  (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (invariantGroupDescentAlgEquiv act).toLinearEquiv).injective.comp
    (Algebra.TensorProduct.includeRight_injective
      (B := invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act)
      (algebraMap K L).injective)

private lemma invariantGroupEmbedTwo_mul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G)
    (z₁ z₂ : invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act) :
    invariantGroupEmbedTwo act (z₁ * z₂) =
      invariantGroupEmbedTwo act z₁ * invariantGroupEmbedTwo act z₂ := by
  induction z₁ using _root_.TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction z₂ using _root_.TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, invariantGroupEmbedTwo_tmul,
        invariantGroupEmbedTwo_tmul, invariantGroupEmbedTwo_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, MulMemClass.coe_mul, MulMemClass.coe_mul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

private lemma invariantGroupComul_spec {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (h : invariantGroupSubalgebra act) :
    invariantGroupEmbedTwo act (invariantGroupComul act h) =
      Coalgebra.comul (R := L) (h : MonoidAlgebra L G) := by
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let H := invariantGroupSubalgebra act
  let Φ₂ := tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (invariantGroupDescentAlgEquiv act).toLinearEquiv
  let invEquiv := Representation.scalarExtensionInvariantsEquiv K (L ≃ₐ[K] L) L (H ⊗[K] H)
  have hcoe : (1 : L) ⊗ₜ[K] invariantGroupComul act h =
      Φ₂.symm (Coalgebra.comul (R := L) (h : MonoidAlgebra L G)) := by
    rw [← Representation.coe_scalarExtensionInvariantsEquiv_apply
      (k := K) (G := L ≃ₐ[K] L) (L := L) (invariantGroupComul act h)]
    exact congrArg Subtype.val (invEquiv.apply_symm_apply _)
  change Φ₂ ((1 : L) ⊗ₜ[K] invariantGroupComul act h) = _
  rw [hcoe, Φ₂.apply_symm_apply]

private noncomputable def invariantGroupCounit {K L : Type u} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) :
    invariantGroupSubalgebra act →ₗ[K] K :=
  let eK : K ≃ₗ[K] ↥(LinearMap.range (Algebra.linearMap K L)) :=
    LinearEquiv.ofInjective (Algebra.linearMap K L) (RingHom.injective (algebraMap K L))
  eK.symm.toLinearMap ∘ₗ
    (((Coalgebra.counit (R := L) (A := MonoidAlgebra L G)).restrictScalars K ∘ₗ
      (invariantGroupSubalgebra act).val.toLinearMap).codRestrict
      (LinearMap.range (Algebra.linearMap K L)) fun h ↦ by
        have hbot : (FixedPoints.intermediateField (⊤ : Subgroup (L ≃ₐ[K] L)) :
            IntermediateField K L) = ⊥ := IsGaloisGroup.fixedPoints_top (L ≃ₐ[K] L) K L
        have hfix : Coalgebra.counit (R := L) (h : MonoidAlgebra L G) ∈
            (FixedPoints.intermediateField (⊤ : Subgroup (L ≃ₐ[K] L)) :
              IntermediateField K L) := fun ⟨τ, _⟩ ↦ by
          change τ (Coalgebra.counit (R := L) (h : MonoidAlgebra L G)) = _
          rw [← counit_semilinearGroupAlgHom act τ, h.2 τ]
        rw [hbot, IntermediateField.mem_bot] at hfix
        exact hfix)

private lemma invariantGroupCounit_spec {K L : Type u} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G)
    (h : invariantGroupSubalgebra act) :
    algebraMap K L (invariantGroupCounit act h) =
      Coalgebra.counit (R := L) (h : MonoidAlgebra L G) := by
  let eK : K ≃ₗ[K] ↥(LinearMap.range (Algebra.linearMap K L)) :=
    LinearEquiv.ofInjective (Algebra.linearMap K L) (RingHom.injective (algebraMap K L))
  change (eK (invariantGroupCounit act h)).1 = _
  exact congrArg Subtype.val (eK.apply_symm_apply _)

private noncomputable def invariantGroupAntipode {K L : Type u} [Field K] [Field L]
    [Algebra K L] {G : Type u} [Group G] (act : (L ≃ₐ[K] L) →* MulAut G) :
    invariantGroupSubalgebra act →ₗ[K] invariantGroupSubalgebra act :=
  ((HopfAlgebra.antipode L (A := MonoidAlgebra L G)).restrictScalars K ∘ₗ
    (invariantGroupSubalgebra act).val.toLinearMap).codRestrict
    (invariantGroupSubalgebra act).toSubmodule fun h τ ↦ by
      change semilinearGroupAlgHom act τ (HopfAlgebra.antipode L h.1) =
        HopfAlgebra.antipode L h.1
      rw [← antipode_semilinearGroupAlgHom, h.2 τ]

private noncomputable def invariantGroupEmbedThree {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    invariantGroupSubalgebra act ⊗[K]
        (invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act) →ₗ[K]
      MonoidAlgebra L G ⊗[L] (MonoidAlgebra L G ⊗[L] MonoidAlgebra L G) :=
  (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
      (invariantGroupDescentAlgEquiv act).toLinearEquiv)).toLinearMap.restrictScalars K ∘ₗ
    (Algebra.TensorProduct.includeRight (R := K) (A := L)
      (B := invariantGroupSubalgebra act ⊗[K]
        (invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act))).toLinearMap

private lemma invariantGroupEmbedThree_tmul {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (u : invariantGroupSubalgebra act)
    (yz : invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act) :
    invariantGroupEmbedThree act (u ⊗ₜ[K] yz) =
      (u : MonoidAlgebra L G) ⊗ₜ[L] invariantGroupEmbedTwo act yz := by
  simp [invariantGroupEmbedThree, invariantGroupEmbedTwo, tensorBaseChangeEquiv_tmul,
    invariantGroupDescentAlgEquiv_tmul]

private lemma invariantGroupEmbedThree_injective {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    Function.Injective (invariantGroupEmbedThree act) :=
  (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
    (tensorBaseChangeEquiv (invariantGroupDescentAlgEquiv act).toLinearEquiv
      (invariantGroupDescentAlgEquiv act).toLinearEquiv)).injective.comp
    (Algebra.TensorProduct.includeRight_injective
      (B := invariantGroupSubalgebra act ⊗[K]
        (invariantGroupSubalgebra act ⊗[K] invariantGroupSubalgebra act))
      (algebraMap K L).injective)

private lemma invariantGroupCoalgebra_coassoc {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    (_root_.TensorProduct.assoc K (invariantGroupSubalgebra act) _ _).toLinearMap ∘ₗ
        (invariantGroupComul act).rTensor _ ∘ₗ invariantGroupComul act =
      (invariantGroupComul act).lTensor _ ∘ₗ invariantGroupComul act := by
  let H := invariantGroupSubalgebra act
  let Δ := invariantGroupComul act
  apply LinearMap.ext
  intro h
  apply invariantGroupEmbedThree_injective act
  have hL : ∀ w : H ⊗[K] H,
      invariantGroupEmbedThree act ((_root_.TensorProduct.assoc K H H H) (Δ.rTensor H w)) =
        (_root_.TensorProduct.assoc L (MonoidAlgebra L G) _ _)
          ((Coalgebra.comul (R := L)).rTensor _ (invariantGroupEmbedTwo act w)) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      rw [invariantGroupEmbedTwo_tmul]
      change invariantGroupEmbedThree act ((_root_.TensorProduct.assoc K H H H) (Δ u ⊗ₜ[K] v)) =
        (_root_.TensorProduct.assoc L (MonoidAlgebra L G) _ _)
          ((Coalgebra.comul (R := L) u.1) ⊗ₜ[L] v.1)
      rw [← invariantGroupComul_spec act u]
      generalize Δ u = du
      induction du using _root_.TensorProduct.inductionOn with
      | tmul a b =>
        simp only [_root_.TensorProduct.assoc_tmul]
        rw [invariantGroupEmbedThree_tmul, invariantGroupEmbedTwo_tmul,
          invariantGroupEmbedTwo_tmul]
        rfl
      | add x y hx hy =>
        rw [_root_.TensorProduct.add_tmul, map_add, map_add, hx, hy, map_add,
          _root_.TensorProduct.add_tmul, map_add]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  have hR : ∀ w : H ⊗[K] H, invariantGroupEmbedThree act (Δ.lTensor H w) =
      (Coalgebra.comul (R := L)).lTensor _ (invariantGroupEmbedTwo act w) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      change invariantGroupEmbedThree act (u ⊗ₜ[K] Δ v) = _
      rw [invariantGroupEmbedThree_tmul, invariantGroupEmbedTwo_tmul,
        LinearMap.lTensor_tmul, invariantGroupComul_spec]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  change invariantGroupEmbedThree act
      ((_root_.TensorProduct.assoc K H H H) (Δ.rTensor H (Δ h))) =
    invariantGroupEmbedThree act (Δ.lTensor H (Δ h))
  rw [hL (Δ h), hR (Δ h), invariantGroupComul_spec, Coalgebra.coassoc_apply]

private lemma invariantGroupCoalgebra_rTensor_counit {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    (invariantGroupCounit act).rTensor _ ∘ₗ invariantGroupComul act =
      _root_.TensorProduct.mk K K (invariantGroupSubalgebra act) 1 := by
  let H := invariantGroupSubalgebra act
  let Δ := invariantGroupComul act
  let ε := invariantGroupCounit act
  apply LinearMap.ext
  intro h
  apply (_root_.TensorProduct.lid K H).injective
  apply Subtype.ext
  have hstep : ∀ w : H ⊗[K] H, (((_root_.TensorProduct.lid K H) (ε.rTensor H w) : H) :
      MonoidAlgebra L G) = (_root_.TensorProduct.lid L (MonoidAlgebra L G))
        ((Coalgebra.counit (R := L)).rTensor _ (invariantGroupEmbedTwo act w)) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      rw [invariantGroupEmbedTwo_tmul]
      change ((ε u • v : H) : MonoidAlgebra L G) = Coalgebra.counit (R := L) u.1 • v.1
      rw [SetLike.val_smul, ← IsScalarTower.algebraMap_smul L (ε u), invariantGroupCounit_spec]
    | add x y hx hy =>
      rw [map_add, map_add, AddMemClass.coe_add, hx, hy, map_add, map_add, map_add]
  change (((_root_.TensorProduct.lid K H) (ε.rTensor H (Δ h)) : H) : MonoidAlgebra L G) =
    (((_root_.TensorProduct.lid K H) (1 ⊗ₜ[K] h) : H) : MonoidAlgebra L G)
  rw [hstep (Δ h), invariantGroupComul_spec, Coalgebra.rTensor_counit_comul]
  simp

private lemma invariantGroupCoalgebra_lTensor_counit {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    (invariantGroupCounit act).lTensor _ ∘ₗ invariantGroupComul act =
      (_root_.TensorProduct.mk K (invariantGroupSubalgebra act) K).flip 1 := by
  let H := invariantGroupSubalgebra act
  let Δ := invariantGroupComul act
  let ε := invariantGroupCounit act
  apply LinearMap.ext
  intro h
  apply (_root_.TensorProduct.rid K H).injective
  apply Subtype.ext
  have hstep : ∀ w : H ⊗[K] H, (((_root_.TensorProduct.rid K H) (ε.lTensor H w) : H) :
      MonoidAlgebra L G) = (_root_.TensorProduct.rid L (MonoidAlgebra L G))
        ((Coalgebra.counit (R := L)).lTensor _ (invariantGroupEmbedTwo act w)) := fun w ↦ by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      rw [invariantGroupEmbedTwo_tmul]
      change ((ε v • u : H) : MonoidAlgebra L G) = Coalgebra.counit (R := L) v.1 • u.1
      rw [SetLike.val_smul, ← IsScalarTower.algebraMap_smul L (ε v), invariantGroupCounit_spec]
    | add x y hx hy =>
      rw [map_add, map_add, AddMemClass.coe_add, hx, hy, map_add, map_add, map_add]
  change (((_root_.TensorProduct.rid K H) (ε.lTensor H (Δ h)) : H) : MonoidAlgebra L G) =
    (((_root_.TensorProduct.rid K H) (h ⊗ₜ[K] 1) : H) : MonoidAlgebra L G)
  rw [hstep (Δ h), invariantGroupComul_spec, Coalgebra.lTensor_counit_comul]
  simp

@[instance_reducible]
private noncomputable def invariantGroupCoalgebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    Coalgebra K (invariantGroupSubalgebra act) where
  comul := invariantGroupComul act
  counit := invariantGroupCounit act
  coassoc := invariantGroupCoalgebra_coassoc act
  rTensor_counit_comp_comul := invariantGroupCoalgebra_rTensor_counit act
  lTensor_counit_comp_comul := invariantGroupCoalgebra_lTensor_counit act

@[instance_reducible]
private noncomputable def invariantGroupBialgebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) : Bialgebra K (invariantGroupSubalgebra act) :=
  @Bialgebra.mk' K (invariantGroupSubalgebra act) _ _ _ (invariantGroupCoalgebra act)
    (RingHom.injective (algebraMap K L) (by
      change algebraMap K L (invariantGroupCounit act 1) = algebraMap K L 1
      rw [invariantGroupCounit_spec, map_one, OneMemClass.coe_one, Bialgebra.counit_one]))
    (fun {a b} ↦ RingHom.injective (algebraMap K L) (by
      change algebraMap K L (invariantGroupCounit act (a * b)) =
        algebraMap K L (invariantGroupCounit act a * invariantGroupCounit act b)
      rw [invariantGroupCounit_spec, map_mul, invariantGroupCounit_spec,
        invariantGroupCounit_spec, MulMemClass.coe_mul, Bialgebra.counit_mul]))
    (invariantGroupEmbedTwo_injective act (by
      change invariantGroupEmbedTwo act (invariantGroupComul act 1) =
        invariantGroupEmbedTwo act (1 ⊗ₜ[K] 1)
      rw [invariantGroupComul_spec, invariantGroupEmbedTwo_tmul, OneMemClass.coe_one,
        Bialgebra.comul_one]
      rfl))
    (fun {a b} ↦ invariantGroupEmbedTwo_injective act (by
      change invariantGroupEmbedTwo act (invariantGroupComul act (a * b)) =
        invariantGroupEmbedTwo act (invariantGroupComul act a * invariantGroupComul act b)
      rw [invariantGroupComul_spec, invariantGroupEmbedTwo_mul, invariantGroupComul_spec,
        invariantGroupComul_spec, MulMemClass.coe_mul, Bialgebra.comul_mul]))

@[instance_reducible]
private noncomputable def invariantGroupHopfAlgebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) : HopfAlgebra K (invariantGroupSubalgebra act) :=
  { invariantGroupBialgebra act with
    antipode := invariantGroupAntipode act
    mul_antipode_rTensor_comul := by
      let H := invariantGroupSubalgebra act
      let Δ := invariantGroupComul act
      let ε := invariantGroupCounit act
      let S := invariantGroupAntipode act
      apply LinearMap.ext
      intro h
      apply Subtype.ext
      have hstep : ∀ w : H ⊗[K] H, ((LinearMap.mul' K H (S.rTensor H w) : H) :
          MonoidAlgebra L G) = LinearMap.mul' L (MonoidAlgebra L G)
            ((HopfAlgebra.antipode L).rTensor _ (invariantGroupEmbedTwo act w)) := fun w ↦ by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul u v => rw [invariantGroupEmbedTwo_tmul]; rfl
        | add x y hx hy =>
          rw [map_add, map_add, AddMemClass.coe_add, hx, hy, map_add, map_add, map_add]
      change ((LinearMap.mul' K H (S.rTensor H (Δ h)) : H) : MonoidAlgebra L G) =
        ((Algebra.linearMap K H (ε h) : H) : MonoidAlgebra L G)
      rw [hstep (Δ h), invariantGroupComul_spec, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        ← invariantGroupCounit_spec]
      simp [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply K L (MonoidAlgebra L G)]
      rfl
    mul_antipode_lTensor_comul := by
      let H := invariantGroupSubalgebra act
      let Δ := invariantGroupComul act
      let ε := invariantGroupCounit act
      let S := invariantGroupAntipode act
      apply LinearMap.ext
      intro h
      apply Subtype.ext
      have hstep : ∀ w : H ⊗[K] H, ((LinearMap.mul' K H (S.lTensor H w) : H) :
          MonoidAlgebra L G) = LinearMap.mul' L (MonoidAlgebra L G)
            ((HopfAlgebra.antipode L).lTensor _ (invariantGroupEmbedTwo act w)) := fun w ↦ by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul u v => rw [invariantGroupEmbedTwo_tmul]; rfl
        | add x y hx hy =>
          rw [map_add, map_add, AddMemClass.coe_add, hx, hy, map_add, map_add, map_add]
      change ((LinearMap.mul' K H (S.lTensor H (Δ h)) : H) : MonoidAlgebra L G) =
        ((Algebra.linearMap K H (ε h) : H) : MonoidAlgebra L G)
      rw [hstep (Δ h), invariantGroupComul_spec, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        ← invariantGroupCounit_spec]
      simp [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply K L (MonoidAlgebra L G)]
      rfl }

private noncomputable def invariantGroupDescentBialgEquiv {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) :
    let _ : HopfAlgebra K (invariantGroupSubalgebra act) := invariantGroupHopfAlgebra act
    L ⊗[K] invariantGroupSubalgebra act ≃ₐc[L] MonoidAlgebra L G :=
  let _ : HopfAlgebra K (invariantGroupSubalgebra act) := invariantGroupHopfAlgebra act
  let H := invariantGroupSubalgebra act; let f := invariantGroupDescentAlgEquiv act
  BialgEquiv.ofAlgEquiv f
    (by
      apply Algebra.TensorProduct.ext; · ext
      ext h
      change Coalgebra.counit (R := L) (f (1 ⊗ₜ[K] h)) =
        Coalgebra.counit (R := L) ((1 : L) ⊗ₜ[K] h)
      rw [invariantGroupDescentAlgEquiv_tmul, one_smul, _root_.TensorProduct.counit_tmul,
        ← invariantGroupCounit_spec]
      change _ = invariantGroupCounit act h • (1 : L); rw [Algebra.smul_def, mul_one])
    (by
      apply Algebra.TensorProduct.ext; · ext
      ext h
      change Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
          (Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[K] h)) = Coalgebra.comul (R := L) (f (1 ⊗ₜ[K] h))
      rw [invariantGroupDescentAlgEquiv_tmul, one_smul, ← invariantGroupComul_spec,
        _root_.TensorProduct.comul_tmul, Bialgebra.comul_one]
      change Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
          (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm K L K L L L H H
            ((1 ⊗ₜ[L] 1) ⊗ₜ[K] invariantGroupComul act h)) =
        invariantGroupEmbedTwo act (invariantGroupComul act h)
      generalize invariantGroupComul act h = dh
      induction dh using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        rw [invariantGroupEmbedTwo_tmul]
        change f (1 ⊗ₜ[K] u) ⊗ₜ[L] f (1 ⊗ₜ[K] v) = (u : MonoidAlgebra L G) ⊗ₜ[L] v.1
        rw [invariantGroupDescentAlgEquiv_tmul, invariantGroupDescentAlgEquiv_tmul, one_smul,
          one_smul]
      | add x y hx hy => rw [_root_.TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy])

private lemma invariantGroupDescentBialgEquiv_tensorMap {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {G : Type u} [Group G]
    (act : (L ≃ₐ[K] L) →* MulAut G) (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] invariantGroupSubalgebra act) :
    invariantGroupDescentBialgEquiv act
        (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id K _) z) =
      semilinearGroupAlgHom act τ (invariantGroupDescentBialgEquiv act z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    change invariantGroupDescentAlgEquiv act ((τ a) ⊗ₜ[K] h) =
      semilinearGroupAlgHom act τ (invariantGroupDescentAlgEquiv act (a ⊗ₜ[K] h))
    rw [invariantGroupDescentAlgEquiv_tmul, invariantGroupDescentAlgEquiv_tmul,
      semilinearGroupAlgHom_smul, h.2 τ]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private noncomputable def regPermToGal {K L : Type u} [Field K] [Field L] [Algebra K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) : N.1 ≃ (L ≃ₐ[K] L) :=
  (Equiv.inv N.1).trans <| Equiv.ofBijective (fun n : N.1 ↦ n.1 1)
    ((Equiv.Perm.isRegular_iff_bijective_eval N.1 1).mp N.2.1)

private noncomputable def regPermEndEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    MonoidAlgebra L N.1 ≃ₗ[L] (L →ₗ[K] L) :=
  ((MonoidAlgebra.basis N.1 L).equiv (MonoidAlgebra.basis (L ≃ₐ[K] L) L)
    (regPermToGal N)).trans (dedekindEquiv K L)

private lemma regPermEndEquiv_single_apply {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) (n : N.1) (c x : L) :
    regPermEndEquiv N (MonoidAlgebra.single n c) x = c * (n.1⁻¹ 1) x := by
  have h1 : MonoidAlgebra.single n c = c • MonoidAlgebra.basis N.1 L n := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
  change c * dedekindEquiv K L
    (((MonoidAlgebra.basis N.1 L).equiv (MonoidAlgebra.basis (L ≃ₐ[K] L) L) (regPermToGal N))
      (MonoidAlgebra.basis N.1 L n)) x = _
  rw [Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, dedekindEquiv_single_apply, one_mul]
  rfl

private lemma regPermToGal_mul_leftNormAct {K L : Type u} [Field K] [Field L] [Algebra K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) (m n : N.1) :
    ((m * leftNormAct N (m.1⁻¹ 1) n).1)⁻¹ 1 = (m.1⁻¹ 1) * (n.1⁻¹ 1) := by
  have hinv : ((m * leftNormAct N (m.1⁻¹ 1) n).1)⁻¹ =
      Equiv.mulLeft (m.1⁻¹ 1) * n.1⁻¹ * (Equiv.mulLeft (m.1⁻¹ 1))⁻¹ * m.1⁻¹ := by
    ext σ
    simp [Subgroup.coe_mul, coe_leftNormAct_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [hinv]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

private lemma regPermEndEquiv_mul_invariant {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L))
    (w : MonoidAlgebra L N.1) (h : invariantGroupSubalgebra (leftNormAct N)) (x : L) :
    regPermEndEquiv N (w * h.1) x = regPermEndEquiv N w (regPermEndEquiv N h.1 x) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [add_mul, map_add, LinearMap.add_apply, hu, hv, map_add, LinearMap.add_apply]
  | single m a =>
    rw [regPermEndEquiv_single_apply]; conv_lhs => rw [← h.2 (m.1⁻¹ 1)]
    generalize h.1 = u
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, mul_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.add_apply,
        map_add, mul_add]
    | single n b =>
      rw [semilinearGroupAlgHom_single, MonoidAlgebra.single_mul_single,
        regPermEndEquiv_single_apply, regPermEndEquiv_single_apply,
        regPermToGal_mul_leftNormAct, map_mul, AlgEquiv.mul_apply, mul_assoc]

private lemma regPermEndEquiv_apply_one {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) (w : MonoidAlgebra L N.1) :
    regPermEndEquiv N w 1 = Coalgebra.counit (R := L) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv]
  | single n c =>
    rw [regPermEndEquiv_single_apply, map_one, mul_one, MonoidAlgebra.counit_single]; rfl

private noncomputable def invariantGroupActionRingHom {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    invariantGroupSubalgebra (leftNormAct N) →+* Module.End K L where
  toFun h := regPermEndEquiv N h.1
  map_one' := LinearMap.ext fun x ↦ by
    change regPermEndEquiv N (MonoidAlgebra.single 1 1) x = x
    rw [regPermEndEquiv_single_apply, one_mul]; rfl
  map_mul' h₁ h₂ := LinearMap.ext fun x ↦ regPermEndEquiv_mul_invariant N h₁.1 h₂ x
  map_zero' := by rw [ZeroMemClass.coe_zero, map_zero]
  map_add' _ _ := by rw [AddMemClass.coe_add, map_add]

@[instance_reducible]
private noncomputable def instModuleLeftHopf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    Module (invariantGroupSubalgebra (leftNormAct N)) L :=
  Module.compHom L (invariantGroupActionRingHom N)

private theorem instIsScalarTowerLeftHopf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    let _ := instModuleLeftHopf N
    IsScalarTower K (invariantGroupSubalgebra (leftNormAct N)) L := by
  let _ := instModuleLeftHopf N; refine ⟨fun c h x ↦ ?_⟩
  change regPermEndEquiv N ((c • h : invariantGroupSubalgebra (leftNormAct N)).1) x =
    c • regPermEndEquiv N h.1 x
  rw [SetLike.val_smul, ← IsScalarTower.algebraMap_smul L c h.1, map_smul, LinearMap.smul_apply,
    IsScalarTower.algebraMap_smul]

private theorem instLeftModuleAlgebraLeftHopf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    let _ := invariantGroupHopfAlgebra (leftNormAct N)
    let _ := instModuleLeftHopf N; let _ := instIsScalarTowerLeftHopf N
    LeftModuleAlgebra K (invariantGroupSubalgebra (leftNormAct N)) L := by
  let act := leftNormAct N; let H := invariantGroupSubalgebra act
  let _ := invariantGroupHopfAlgebra act; let _ := instModuleLeftHopf N
  let _ := instIsScalarTowerLeftHopf N
  let actMulLN : (MonoidAlgebra L N.1 ⊗[L] MonoidAlgebra L N.1) →ₗ[L] (L →ₗ[K] L →ₗ[K] L) :=
    _root_.TensorProduct.lift <| LinearMap.mk₂ L
      (fun w₁ w₂ ↦ LinearMap.mk₂ K (fun x y ↦ regPermEndEquiv N w₁ x * regPermEndEquiv N w₂ y)
        (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [mul_assoc])
      (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp [mul_left_comm])
  have hmul_w : ∀ (w : MonoidAlgebra L N.1) (x y : L),
      regPermEndEquiv N w (x * y) = actMulLN (Coalgebra.comul (R := L) w) x y := fun w x y ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, hu, hv]
    | single n c =>
      rw [regPermEndEquiv_single_apply, map_mul, comul_single_eq]
      change c * ((n.1⁻¹ 1) x * (n.1⁻¹ 1) y) =
        regPermEndEquiv N (MonoidAlgebra.single n c) x *
          regPermEndEquiv N (MonoidAlgebra.single n 1) y
      rw [regPermEndEquiv_single_apply, regPermEndEquiv_single_apply, one_mul, mul_assoc]
  have hact : actMulLN.restrictScalars K ∘ₗ invariantGroupEmbedTwo act = actMulLinearMap K H L :=
    _root_.TensorProduct.ext' fun u v ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearMap.coe_restrictScalars, invariantGroupEmbedTwo_tmul,
        actMulLinearMap_tmul]; rfl
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · change regPermEndEquiv N h.1 (x * y) = actMulLinearMap K H L (invariantGroupComul act h) x y
    rw [hmul_w h.1 x y, ← invariantGroupComul_spec act h]
    exact LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.congr_fun hact (invariantGroupComul act h)) x) y
  · change regPermEndEquiv N h.1 1 = invariantGroupCounit act h • (1 : L)
    rw [regPermEndEquiv_apply_one, ← invariantGroupCounit_spec, ← Algebra.algebraMap_eq_smul_one]

private lemma galoisEndMap_leftHopf_eq {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    let _ := invariantGroupHopfAlgebra (leftNormAct N)
    let _ := instModuleLeftHopf N
    let _ := instIsScalarTowerLeftHopf N
    galoisEndMap K (invariantGroupSubalgebra (leftNormAct N)) L =
      (regPermEndEquiv N).toLinearMap ∘ₗ
        (invariantGroupDescentAlgEquiv (leftNormAct N)).toLinearMap := by
  let act := leftNormAct N
  let _ := invariantGroupHopfAlgebra act
  let _ := instModuleLeftHopf N
  let _ := instIsScalarTowerLeftHopf N
  apply LinearMap.ext
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    ext x
    rw [galoisEndMap_tmul_apply]
    change a * regPermEndEquiv N h.1 x =
      regPermEndEquiv N (invariantGroupDescentAlgEquiv act (a ⊗ₜ[K] h)) x
    rw [invariantGroupDescentAlgEquiv_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

private theorem instIsHopfGaloisActionLeftHopf {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    let _ := invariantGroupHopfAlgebra (leftNormAct N)
    let _ := instModuleLeftHopf N
    let _ := instIsScalarTowerLeftHopf N
    let _ := instLeftModuleAlgebraLeftHopf N
    IsHopfGaloisAction K (invariantGroupSubalgebra (leftNormAct N)) L := by
  let _ := invariantGroupHopfAlgebra (leftNormAct N)
  let _ := instModuleLeftHopf N
  let _ := instIsScalarTowerLeftHopf N
  let _ := instLeftModuleAlgebraLeftHopf N
  exact ⟨(galoisEndMap_leftHopf_eq N) ▸
    (regPermEndEquiv N).bijective.comp (invariantGroupDescentAlgEquiv (leftNormAct N)).bijective⟩

/-- Forward Greither–Pareigis Hopf–Galois structure `L[N]^Γ` attached to a regular subgroup
`N ≤ Equiv.Perm (L ≃ₐ[K] L)` normalized by `Holomorph.leftRegSubgroup (L ≃ₐ[K] L)`. -/
noncomputable def mkLeftHopfGaloisStructure (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) : HopfGaloisStructure K L where
  hopfAlg := invariantGroupSubalgebra (leftNormAct N)
  hopfAlgebra := invariantGroupHopfAlgebra (leftNormAct N)
  module := instModuleLeftHopf N
  isScalarTower := instIsScalarTowerLeftHopf N
  leftModuleAlgebra := instLeftModuleAlgebraLeftHopf N
  isHopfGaloisAction := instIsHopfGaloisActionLeftHopf N

/-- Canonical `L`-bialgebra equivalence `L ⊗[K] L[N]^Γ ≃ₐc[L] L[N]` for the forward
Greither–Pareigis structure `mkLeftHopfGaloisStructure K L N`. -/
noncomputable def mkLeftHopfGaloisBaseChangeEquiv (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) :
    L ⊗[K] (mkLeftHopfGaloisStructure K L N).hopfAlg ≃ₐc[L] MonoidAlgebra L N.1 :=
  invariantGroupDescentBialgEquiv (leftNormAct N)

/-- Evaluation of `galoisEndMap` on the inverse image of `MonoidAlgebra.single n c` under
`Bialgebra.mkLeftHopfGaloisBaseChangeEquiv`. -/
@[simp, grind =]
theorem mkLeftHopfGaloisBaseChangeEquiv_symm_single_galoisEndMap (K L : Type u) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) (n : N.1) (c x : L) :
    galoisEndMap K (mkLeftHopfGaloisStructure K L N).hopfAlg L
        ((mkLeftHopfGaloisBaseChangeEquiv K L N).symm (MonoidAlgebra.single n c)) x =
      c * (n.1⁻¹ 1) x := by
  let act := leftNormAct N; let H := invariantGroupSubalgebra act
  let _ := invariantGroupHopfAlgebra act; let _ := instModuleLeftHopf N
  let _ := instIsScalarTowerLeftHopf N
  change galoisEndMap K H L
    ((invariantGroupDescentBialgEquiv act).symm (MonoidAlgebra.single n c)) x = _
  rw [galoisEndMap_leftHopf_eq N]
  change regPermEndEquiv N (invariantGroupDescentAlgEquiv act
    ((invariantGroupDescentBialgEquiv act).symm (MonoidAlgebra.single n c))) x = _
  have hcoe : invariantGroupDescentAlgEquiv act
      ((invariantGroupDescentBialgEquiv act).symm (MonoidAlgebra.single n c)) =
      MonoidAlgebra.single n c :=
    (invariantGroupDescentBialgEquiv act).apply_symm_apply (MonoidAlgebra.single n c)
  rw [hcoe, regPermEndEquiv_single_apply]

/-- Compatibility of `Bialgebra.mkLeftHopfGaloisBaseChangeEquiv` with the semilinear Galois
action on the left tensor factor `L`. -/
@[simp, grind =]
theorem mkLeftHopfGaloisBaseChangeEquiv_tensorMap_symm_single (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Holomorph.HopfGaloisLeftRegSubgroup (L ≃ₐ[K] L)) (τ : L ≃ₐ[K] L) (n : N.1) (c : L) :
    Algebra.TensorProduct.map τ.toAlgHom
        (AlgHom.id K (mkLeftHopfGaloisStructure K L N).hopfAlg)
        ((mkLeftHopfGaloisBaseChangeEquiv K L N).symm (MonoidAlgebra.single n c)) =
      (mkLeftHopfGaloisBaseChangeEquiv K L N).symm
        (MonoidAlgebra.single (leftNormAct N τ n) (τ c)) := by
  let _ := invariantGroupHopfAlgebra (leftNormAct N)
  change Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id K _)
      ((invariantGroupDescentBialgEquiv (leftNormAct N)).symm (MonoidAlgebra.single n c)) =
    (invariantGroupDescentBialgEquiv (leftNormAct N)).symm
      (MonoidAlgebra.single (leftNormAct N τ n) (τ c))
  apply EquivLike.injective (invariantGroupDescentBialgEquiv (leftNormAct N))
  rw [BialgEquiv.apply_symm_apply, invariantGroupDescentBialgEquiv_tensorMap,
    BialgEquiv.apply_symm_apply, semilinearGroupAlgHom_single]

end ForwardGreitherPareigis

end Bialgebra
