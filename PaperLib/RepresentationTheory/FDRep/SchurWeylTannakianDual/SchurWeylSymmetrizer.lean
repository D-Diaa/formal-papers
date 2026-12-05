/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import PaperLib.RepresentationTheory.FDRep.Closed
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.FDRep

import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Idempotent
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.QuasiIdempotent
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.Bialgebra.Module.TensorProduct
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.Logic.Small.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RepresentationTheory.Maschke

/-!
# Coordinate-Free Schur–Weyl Duality, Young Symmetrizers, and Tannakian Recovery

This module establishes three foundational theorems of finite-dimensional representation theory
in coordinate-free, universe-polymorphic form using only standard Lean axioms:

1. **Coordinate-free Schur–Weyl double centralizer and decomposition**: For any characteristic-zero
   field `k`, finite-dimensional `k`-vector space `V`, and degree `d`, the diagonal `GL(V)` action
   and factor-permutation `S_d` action on `⨂[k] _ : Fin d, V` are mutual centralizers, and `V^{⊗d}`
   decomposes multiplicity-freely over partitions of `d` with at most `dim_k V` parts into Specht
   ideals tensored with nontrivial Weyl modules, yielding `schurWeyl_dim_eq` and the complex
   specialization `schurWeylDecompComplex`.
2. **Young symmetrizer hook-length quasi-idempotence and Specht realization**: Over any commutative
   `ℚ`-algebra `k`, `c_t^2 = (∏_{c ∈ D} h_D(c)) • c_t`, so `youngSymmetrizerNormalized k t` is a
   nonzero idempotent when `k` is nontrivial. Over any characteristic-zero field `k`, `k[S_d] c_t`
   is a simple `k[S_d]`-module equivalent to `k ⊗_ℚ S^D`, and partitions classify simple rational
   and complex representations of `S_d`.
3. **Universe-polymorphic Tannakian reconstruction**: For independent universes `k : Type u` and
   `G : Type v`, with `k` an integral domain and `G` finite, `tannakianEvalHom k G` is a group
   isomorphism onto monoidal automorphisms of `forget₂ (FDRep k G) (FGModuleCat k)`. Over a field
   `k`, `FDRep k G ≌ FiniteHopfModuleCat k k[G]` yields `tannakianHopfModuleAut_recovery`.
-/

public section

namespace RepresentationTheory.JacquetGreenSchurWeyl

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonoidAlgebra DirectSum Matrix

universe u v w

/-! ## Section 1: Coordinate-Free Schur–Weyl Double Centralizer and Decomposition -/

section SchurWeylDefs

variable (k : Type u) (V : Type w) [CommRing k] [AddCommGroup V] [Module k V]

/-- The coordinate-free diagonal representation of `V ≃ₗ[k] V` on `⨂[k] _ : Fin d, V`. -/
noncomputable def glTensorPowerRep (d : ℕ) :
    Representation k (V ≃ₗ[k] V) (⨂[k] _ : Fin d, V) where
  toFun g := PiTensorProduct.map fun _ : Fin d => g.toLinearMap
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp [mul_apply_eq_comp]

/-- Evaluation of `glTensorPowerRep` on a linear automorphism `g`. -/
@[simp, grind =]
theorem glTensorPowerRep_apply (d : ℕ) (g : V ≃ₗ[k] V) :
    glTensorPowerRep k V d g = PiTensorProduct.map fun _ : Fin d => g.toLinearMap := by rfl

/-- Evaluation of `glTensorPowerRep` on a pure tensor. -/
@[grind =]
theorem glTensorPowerRep_tprod (d : ℕ) (g : V ≃ₗ[k] V) (v : Fin d → V) :
    glTensorPowerRep k V d g (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k fun i => g (v i) := by
  simp [glTensorPowerRep_apply]

/-- The coordinate-free factor-permutation representation of `Equiv.Perm (Fin d)` on
`⨂[k] _ : Fin d, V`. -/
noncomputable def permPiTensorAction (d : ℕ) :
    Representation k (Equiv.Perm (Fin d)) (⨂[k] _ : Fin d, V) :=
  PiTensorProduct.reindexRepresentation k V (Fin d)

/-- Unapplied definitional identity for `permPiTensorAction`. -/
theorem permPiTensorAction_def (d : ℕ) :
    permPiTensorAction k V d = PiTensorProduct.reindexRepresentation k V (Fin d) := by rfl

/-- Evaluation of `permPiTensorAction` on a permutation `σ`. -/
@[simp, grind =]
theorem permPiTensorAction_apply (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    permPiTensorAction k V d σ =
      (PiTensorProduct.reindex k (fun _ : Fin d => V) σ).toLinearMap := by
  rw [permPiTensorAction_def, PiTensorProduct.reindexRepresentation_apply]

/-- Evaluation of `permPiTensorAction` on a pure tensor. -/
@[grind =]
theorem permPiTensorAction_tprod (d : ℕ) (σ : Equiv.Perm (Fin d)) (v : Fin d → V) :
    permPiTensorAction k V d σ (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k fun i => v (σ.symm i) := by
  simp [permPiTensorAction_apply]

/-- The permutation action of `S_d` and the diagonal action of `GL(V)` commute on `V^{⊗d}`. -/
theorem commute_permPiTensorAction_glTensorPowerRep (d : ℕ)
    (σ : Equiv.Perm (Fin d)) (g : V ≃ₗ[k] V) :
    Commute (permPiTensorAction k V d σ) (glTensorPowerRep k V d g) := by
  rw [permPiTensorAction_def, glTensorPowerRep_apply]
  exact PiTensorProduct.commute_reindexRepresentation_map k V (Fin d) σ g.toLinearMap

/-- The joint representation of `S_d × GL(V)` on `⨂[k] _ : Fin d, V`. -/
noncomputable def glPermTensorPowerRep (d : ℕ) :
    Representation k (Equiv.Perm (Fin d) × (V ≃ₗ[k] V)) (⨂[k] _ : Fin d, V) :=
  MonoidHom.noncommCoprod (permPiTensorAction k V d) (glTensorPowerRep k V d)
    (commute_permPiTensorAction_glTensorPowerRep k V d)

/-- Evaluation of `glPermTensorPowerRep` on a pair `(σ, g)`. -/
@[simp, grind =]
theorem glPermTensorPowerRep_apply (d : ℕ) (σ : Equiv.Perm (Fin d)) (g : V ≃ₗ[k] V) :
    glPermTensorPowerRep k V d (σ, g) =
      permPiTensorAction k V d σ * glTensorPowerRep k V d g := by rfl
end SchurWeylDefs
section SchurWeylTransport
private theorem monoidAlgebra_algHom_ext {k : Type u} {G : Type v} {A : Type w}
    [CommSemiring k] [Monoid G] [Semiring A] [Algebra k A] {f g : MonoidAlgebra k G →ₐ[k] A}
    (h : ∀ x : G, f (MonoidAlgebra.single x 1) = g (MonoidAlgebra.single x 1)) : f = g := by
  apply AlgHom.ext; intro a
  induction a using MonoidAlgebra.induction_on with
  | of x => simpa [MonoidAlgebra.of_apply] using h x
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

private noncomputable def piTensorPowerCongr {k : Type u} {V : Type w} {W : Type v}
    [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (d : ℕ) : (⨂[k] _ : Fin d, V) ≃ₗ[k] (⨂[k] _ : Fin d, W) :=
  LinearEquiv.ofLinearMap (PiTensorProduct.map fun _ : Fin d => e.toLinearMap)
    (PiTensorProduct.map fun _ : Fin d => e.symm.toLinearMap) (by ext w; simp) (by ext v; simp)

private noncomputable def endConjAlgEquiv {k : Type u} {M : Type w} {N : Type v}
    [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (E : M ≃ₗ[k] N) : Module.End k M ≃ₐ[k] Module.End k N where
  toFun f := E.toLinearMap ∘ₗ f ∘ₗ E.symm.toLinearMap
  invFun g := E.symm.toLinearMap ∘ₗ g ∘ₗ E.toLinearMap
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f₁ f₂ := by ext y; simp [mul_apply_eq_comp]
  map_add' f₁ f₂ := by ext y; simp
  commutes' r := by ext y; simp [Algebra.algebraMap_eq_smul_one]

private theorem map_centralizer_algEquiv {k : Type u} {A : Type w} {B : Type v}
    [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] (Φ : A ≃ₐ[k] B) (S : Set A) :
    (Subalgebra.centralizer k S).map Φ.toAlgHom = Subalgebra.centralizer k (Φ '' S) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨s, hs, rfl⟩
    change Φ s * Φ x = Φ x * Φ s; rw [← map_mul, ← map_mul]; exact congrArg Φ (hx s hs)
  · intro hy; refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [Subalgebra.mem_centralizer_iff] at hy; change Φ.symm y ∈ Subalgebra.centralizer k S
    rw [Subalgebra.mem_centralizer_iff]; intro s hs
    apply Φ.injective; rw [map_mul, map_mul, Φ.apply_symm_apply]; exact hy (Φ s) ⟨s, hs, rfl⟩

/-- The group isomorphism `(V ≃ₗ[k] V) ≃* GL (Fin n) k` induced by a linear equivalence
`e : V ≃ₗ[k] (Fin n → k)`. -/
noncomputable def glMulEquivOfLinearEquiv {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) :
    (V ≃ₗ[k] V) ≃* GL (Fin n) k :=
  let Ψ : Module.End k V ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
    (endConjAlgEquiv e).trans LinearMap.toMatrixAlgEquiv'
  { toFun := fun g =>
      { val := Ψ g.toLinearMap, inv := Ψ g.symm.toLinearMap
        val_inv := by
          rw [← map_mul]; have h : g.toLinearMap * g.symm.toLinearMap = 1 := by
            ext v; simp [mul_apply_eq_comp]
          rw [h, map_one]
        inv_val := by
          rw [← map_mul]; have h : g.symm.toLinearMap * g.toLinearMap = 1 := by
            ext v; simp [mul_apply_eq_comp]
          rw [h, map_one] }
    invFun := fun A =>
      LinearEquiv.ofLinearMap (Ψ.symm (A : Matrix (Fin n) (Fin n) k))
        (Ψ.symm ((A⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
        (by
          change Ψ.symm (A : Matrix (Fin n) (Fin n) k) *
              Ψ.symm ((A⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1
          rw [← map_mul, Units.mul_inv, map_one])
        (by
          change Ψ.symm ((A⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *
              Ψ.symm (A : Matrix (Fin n) (Fin n) k) = 1
          rw [← map_mul, Units.inv_mul, map_one])
    left_inv := fun g => by
      ext v; change (Ψ.symm (Ψ g.toLinearMap)) v = g v; rw [AlgEquiv.symm_apply_apply]; rfl
    right_inv := fun A => Units.ext (AlgEquiv.apply_symm_apply Ψ (A : Matrix (Fin n) (Fin n) k))
    map_mul' := fun g₁ g₂ => Units.ext (by
      change Ψ (g₁ * g₂).toLinearMap = Ψ g₁.toLinearMap * Ψ g₂.toLinearMap
      rw [← map_mul]; congr 1) }

private theorem glMulEquivOfLinearEquiv_mulVec {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (g : V ≃ₗ[k] V)
    (x : Fin n → k) :
    ((glMulEquivOfLinearEquiv e g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ x =
      e (g (e.symm x)) := by
  change (LinearMap.toMatrixAlgEquiv' (endConjAlgEquiv e g.toLinearMap)) *ᵥ x = _
  rw [← Matrix.toLin'_apply]
  change (LinearMap.toMatrixAlgEquiv'.symm
    (LinearMap.toMatrixAlgEquiv' (endConjAlgEquiv e g.toLinearMap))) x = _
  rw [AlgEquiv.symm_apply_apply]; rfl

private theorem endConjAlgEquiv_permPiTensorAction {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    endConjAlgEquiv (piTensorPowerCongr e d) (permPiTensorAction k V d σ) =
      TauCeti.permTensorAction k n d σ := by
  apply PiTensorProduct.ext; ext w
  change piTensorPowerCongr e d (permPiTensorAction k V d σ
      ((piTensorPowerCongr e d).symm (PiTensorProduct.tprod k w))) =
    TauCeti.permTensorAction k n d σ (PiTensorProduct.tprod k w)
  simp [piTensorPowerCongr, TauCeti.permTensorAction_apply]

private theorem endConjAlgEquiv_glTensorPowerRep {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ) (g : V ≃ₗ[k] V) :
    endConjAlgEquiv (piTensorPowerCongr e d) (glTensorPowerRep k V d g) =
      TauCeti.tensorPowerRep k n d (glMulEquivOfLinearEquiv e g) := by
  apply PiTensorProduct.ext; ext w
  change piTensorPowerCongr e d (glTensorPowerRep k V d g
      ((piTensorPowerCongr e d).symm (PiTensorProduct.tprod k w))) =
    TauCeti.tensorPowerRep k n d (glMulEquivOfLinearEquiv e g) (PiTensorProduct.tprod k w)
  simp [piTensorPowerCongr, Representation.tensorPower_apply, glMulEquivOfLinearEquiv_mulVec]

private theorem endConjAlgEquiv_comp_permAsAlgebraHom {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ) :
    (endConjAlgEquiv (piTensorPowerCongr e d)).toAlgHom.comp
        (permPiTensorAction k V d).asAlgebraHom = TauCeti.permTensorActionAlgHom k n d := by
  apply monoidAlgebra_algHom_ext; intro σ
  rw [AlgHom.comp_apply, ← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of,
    TauCeti.permTensorActionAlgHom_of]
  exact endConjAlgEquiv_permPiTensorAction e d σ

private theorem endConjAlgEquiv_comp_glAsAlgebraHom {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ) :
    (endConjAlgEquiv (piTensorPowerCongr e d)).toAlgHom.comp
        (glTensorPowerRep k V d).asAlgebraHom =
      (TauCeti.tensorPowerRep k n d).asAlgebraHom.comp
        (MonoidAlgebra.mapDomainAlgHom k k (glMulEquivOfLinearEquiv e).toMonoidHom) := by
  apply monoidAlgebra_algHom_ext; intro g
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single_one,
    Representation.asAlgebraHom_single_one]
  exact endConjAlgEquiv_glTensorPowerRep e d g

private theorem image_range_glAsAlgebraHom {k : Type u} {V : Type w} [CommRing k]
    [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ) :
    (endConjAlgEquiv (piTensorPowerCongr e d)) '' Set.range (glTensorPowerRep k V d).asAlgebraHom =
      Set.range (TauCeti.tensorPowerRep k n d).asAlgebraHom := by
  have hcomp := endConjAlgEquiv_comp_glAsAlgebraHom e d
  have hsurj : Function.Surjective
      (MonoidAlgebra.mapDomainAlgHom k k (glMulEquivOfLinearEquiv e).toMonoidHom) := by
    intro a
    refine ⟨MonoidAlgebra.mapDomainAlgHom k k (glMulEquivOfLinearEquiv e).symm.toMonoidHom a, ?_⟩
    have h1 : (MonoidAlgebra.mapDomainAlgHom k k (glMulEquivOfLinearEquiv e).toMonoidHom).comp
        (MonoidAlgebra.mapDomainAlgHom k k (glMulEquivOfLinearEquiv e).symm.toMonoidHom) =
        AlgHom.id k _ := by
      apply monoidAlgebra_algHom_ext; intro g
      simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    exact AlgHom.congr_fun h1 a
  ext y; constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (AlgHom.congr_fun hcomp a).symm⟩
  · rintro ⟨b, rfl⟩; obtain ⟨a, rfl⟩ := hsurj b; exact ⟨_, ⟨a, rfl⟩, AlgHom.congr_fun hcomp a⟩

/-- **Coordinate-free Schur–Weyl double centralizer theorem.**
Over any field `k` of characteristic zero and any finite-dimensional `k`-vector space `V`,
the image algebras of `GL(V)` and `S_d` in `Module.End k (⨂[k] _ : Fin d, V)` are mutual
centralizers. -/
theorem schurWeyl_symmetricGL_doubleCentralizer (k : Type u) (V : Type w)
    [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (d : ℕ) :
    Subalgebra.centralizer k (Set.range (glTensorPowerRep k V d).asAlgebraHom) =
        (permPiTensorAction k V d).asAlgebraHom.range ∧
      Subalgebra.centralizer k (Set.range (permPiTensorAction k V d).asAlgebraHom) =
        (glTensorPowerRep k V d).asAlgebraHom.range := by
  let n := Module.finrank k V
  let e : V ≃ₗ[k] (Fin n → k) := (Module.finBasis k V).equivFun
  let Φ := endConjAlgEquiv (piTensorPowerCongr e d)
  have : NeZero (d.factorial : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  have hperm_comp := endConjAlgEquiv_comp_permAsAlgebraHom e d
  have hgl_img := image_range_glAsAlgebraHom e d
  have hperm_img : Φ '' Set.range (permPiTensorAction k V d).asAlgebraHom =
      Set.range (TauCeti.permTensorActionAlgHom k n d) := by
    rw [← Set.range_comp]; exact congrArg Set.range (congrArg DFunLike.coe hperm_comp)
  have hperm_range : (permPiTensorAction k V d).asAlgebraHom.range.map Φ.toAlgHom =
      (TauCeti.permTensorActionAlgHom k n d).range := by rw [← AlgHom.range_comp, hperm_comp]
  have hgl_range : (glTensorPowerRep k V d).asAlgebraHom.range.map Φ.toAlgHom =
      (TauCeti.tensorPowerRep k n d).asAlgebraHom.range := by
    ext y
    change y ∈ Φ '' Set.range (glTensorPowerRep k V d).asAlgebraHom ↔
      y ∈ Set.range (TauCeti.tensorPowerRep k n d).asAlgebraHom
    rw [hgl_img]
  refine ⟨Subalgebra.map_injective (f := Φ.toAlgHom) Φ.injective ?_,
    Subalgebra.map_injective (f := Φ.toAlgHom) Φ.injective ?_⟩
  · rw [map_centralizer_algEquiv, hgl_img, hperm_range]
    exact TauCeti.centralizer_range_tensorPowerRep_asAlgebraHom_eq_range_permTensorActionAlgHom
  · rw [map_centralizer_algEquiv, hperm_img, hgl_range]
    exact TauCeti.centralizer_range_permTensorActionAlgHom_eq_range_tensorPowerRep_asAlgebraHom

private noncomputable def coordPermTensorPowerEquiv {k : Type u} {V : Type w}
    [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} (e : V ≃ₗ[k] (Fin n → k)) (d : ℕ) :
    (glPermTensorPowerRep k V d).Equiv
      ((TauCeti.permTensorPowerRep k n d).comp
        (MonoidHom.prodMap (MonoidHom.id _) (glMulEquivOfLinearEquiv e).toMonoidHom)) :=
  Representation.Equiv.mk (piTensorPowerCongr e d) fun ⟨σ, g⟩ => by
    apply PiTensorProduct.ext; ext v
    change piTensorPowerCongr e d
        ((glPermTensorPowerRep k V d (σ, g)) (PiTensorProduct.tprod k v)) =
      TauCeti.permTensorPowerRep k n d (σ, glMulEquivOfLinearEquiv e g)
        (piTensorPowerCongr e d (PiTensorProduct.tprod k v))
    simp only [piTensorPowerCongr, glPermTensorPowerRep_apply, mul_apply_eq_comp,
      glTensorPowerRep_tprod, permPiTensorAction_tprod, LinearEquiv.coe_ofLinearMap,
      PiTensorProduct.map_tprod, TauCeti.permTensorPowerRep_apply,
      Representation.tensorPower_apply, TauCeti.stdRep_apply_apply,
      TauCeti.permTensorAction_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    congr 1; funext i
    rw [glMulEquivOfLinearEquiv_mulVec, LinearEquiv.symm_apply_apply]

private theorem subsingleton_span_youngSymmetrizer_tprod_weyl {k : Type u} [Field k] [CharZero k]
    (n d : ℕ) {μ : d.Partition} (hμ : n < μ.parts.card) :
    Subsingleton
      ((Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule) := by
  have : Subsingleton (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule := by
    rw [Submodule.subsingleton_iff_eq_bot,
      (TauCeti.weylModuleOfShape_eq_bot_iff k n _).mpr
        (by rwa [YoungDiagram.colLen_zero_ofPartition]), Subrepresentation.toSubmodule_bot]
  infer_instance

/-- **Coordinate-free Schur–Weyl decomposition over an arbitrary characteristic-zero field.**
For any finite-dimensional `k`-vector space `V` of dimension `n = Module.finrank k V`, the
joint `S_d × GL(V)` representation `⨂[k] _ : Fin d, V` decomposes multiplicity-freely over
partitions `μ` of `d` with at most `n` parts. -/
noncomputable def schurWeylDecompEquiv (k : Type u) (V : Type w) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (d : ℕ) :
    (glPermTensorPowerRep k V d).Equiv
      (Representation.directSum fun μ : {μ : d.Partition // μ.parts.card ≤ Module.finrank k V} =>
        Representation.tprod
          ((Representation.ofModule' (k := k) (G := Equiv.Perm (Fin d))
            (Ideal.span {μ.1.youngSymmetrizer k} :
              Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).comp
            (MonoidHom.fst _ (V ≃ₗ[k] V)))
          (((TauCeti.weylRepOfShape k (Module.finrank k V)
              (YoungDiagram.ofPartition μ.1)).comp
              (glMulEquivOfLinearEquiv (Module.finBasis k V).equivFun).toMonoidHom).comp
            (MonoidHom.snd (Equiv.Perm (Fin d)) _))) := by
  let n := Module.finrank k V
  let e : V ≃ₗ[k] (Fin n → k) := (Module.finBasis k V).equivFun
  let φ : (V ≃ₗ[k] V) ≃* GL (Fin n) k := glMulEquivOfLinearEquiv e
  let M : d.Partition → Type u := fun μ =>
    (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
      (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule
  let restr := TauCeti.DirectSum.restrictSubtypeLinearEquiv (R := k) M
    (fun μ => μ.parts.card ≤ n)
    (fun _ hμ => subsingleton_span_youngSymmetrizer_tprod_weyl n d (lt_of_not_ge hμ))
  refine Representation.Equiv.mk
    ((piTensorPowerCongr e d).trans ((TauCeti.schurWeylEquiv k n d).symm.toLinearEquiv.trans restr))
    fun ⟨σ, g⟩ => ?_
  have h1 := Representation.IntertwiningMap.isIntertwining _ _
    (coordPermTensorPowerEquiv e d).toIntertwiningMap (σ, g)
  have h2 := Representation.IntertwiningMap.isIntertwining _ _
    (TauCeti.schurWeylEquiv k n d).symm.toIntertwiningMap (σ, φ g)
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  have hx1 : piTensorPowerCongr e d (glPermTensorPowerRep k V d (σ, g) x) =
      TauCeti.permTensorPowerRep k n d (σ, φ g) (piTensorPowerCongr e d x) := h1 x
  rw [hx1]
  have hx2 : (TauCeti.schurWeylEquiv k n d).symm.toLinearEquiv
      (TauCeti.permTensorPowerRep k n d (σ, φ g) (piTensorPowerCongr e d x)) =
      (Representation.directSum fun μ : d.Partition => Representation.tprod
        ((Representation.ofModule' (k := k) (G := Equiv.Perm (Fin d))
          (Ideal.span {μ.youngSymmetrizer k} :
            Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).comp
          (MonoidHom.fst _ (GL (Fin n) k)))
        ((TauCeti.weylRepOfShape k n (YoungDiagram.ofPartition μ)).comp
          (MonoidHom.snd (Equiv.Perm (Fin d)) _))) (σ, φ g)
        ((TauCeti.schurWeylEquiv k n d).symm.toLinearEquiv (piTensorPowerCongr e d x)) :=
    h2 (piTensorPowerCongr e d x)
  rw [hx2]; ext μ
  simp only [restr, Representation.directSum_apply, DirectSum.lmap_apply,
    TauCeti.DirectSum.restrictSubtypeLinearEquiv_apply, Representation.tprod_apply,
    MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MulEquiv.coe_toMonoidHom]; rfl

/-- Every summand of `schurWeylDecompEquiv` is non-vanishing: its Weyl module is nontrivial. -/
theorem nontrivial_weylModule_of_parts_card_le (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] (n d : ℕ) {μ : d.Partition} (hμ : μ.parts.card ≤ n) :
    Nontrivial (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule := by
  apply TauCeti.nontrivial_weylModuleOfShape k n (YoungDiagram.ofPartition μ)
  rwa [YoungDiagram.colLen_zero_ofPartition]

/-- **Schur–Weyl dimension identity.**
For any finite-dimensional vector space `V` over a characteristic-zero field `k`,
`(dim_k V)^d = ∑_{μ ⊢ d, ℓ(μ) ≤ dim_k V} dim_ℚ(S^μ) · dim_k(𝕊^μ(k^{dim_k V}))`. -/
theorem schurWeyl_dim_eq (k : Type u) (V : Type w) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (d : ℕ) :
    Module.finrank k V ^ d =
      ∑ μ : {μ : d.Partition // μ.parts.card ≤ Module.finrank k V},
        Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ.1) *
          Module.finrank k
            (TauCeti.weylModuleOfShape k (Module.finrank k V)
              (YoungDiagram.ofPartition μ.1)).toSubmodule := by
  let n := Module.finrank k V
  let e : V ≃ₗ[k] (Fin n → k) := (Module.finBasis k V).equivFun
  have h1 : Module.finrank k (⨂[k] _ : Fin d, V) = n ^ d := by
    rw [(piTensorPowerCongr e d).finrank_eq, TauCeti.finrank_tensorPower]
  let M : {μ : d.Partition // μ.parts.card ≤ n} → Type u := fun μ =>
    (Ideal.span {μ.1.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
      (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ.1)).toSubmodule
  rw [← h1, (schurWeylDecompEquiv k V d).toLinearEquiv.finrank_eq]
  have : ∀ μ : {μ : d.Partition // μ.parts.card ≤ n}, Module.Finite k (M μ) := by
    intro μ
    have : Module.Finite k (Ideal.span {μ.1.youngSymmetrizer k} :
      Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) := inferInstance
    have : Module.Finite k
      (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ.1)).toSubmodule := inferInstance
    infer_instance
  rw [TauCeti.finrank_directSum_eq_sum M Finset.univ (fun _ hi => (hi (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Module.finrank_tensorProduct, Nat.Partition.finrank_span_youngSymmetrizer]

/-- **Coordinate-free complex Schur–Weyl decomposition.**
For any finite-dimensional complex vector space `V` of dimension `n`, `V^{⊗d}` decomposes as
`⨁_{μ ⊢ d, ℓ(μ) ≤ n} S^μ_ℂ ⊗ 𝕊^μ(ℂⁿ)` under `S_d × GL(V)`. -/
noncomputable def schurWeylDecompComplex (V : Type w) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : ℕ) :
    (glPermTensorPowerRep ℂ V d).Equiv
      (Representation.directSum fun μ : {μ : d.Partition // μ.parts.card ≤ Module.finrank ℂ V} =>
        Representation.tprod
          ((TauCeti.spechtModuleℂ μ.1).ρ.comp (MonoidHom.fst _ (V ≃ₗ[ℂ] V)))
          (((TauCeti.schurFunctor (Module.finrank ℂ V)
              (YoungDiagram.ofPartition μ.1)).ρ.comp
              (glMulEquivOfLinearEquiv (Module.finBasis ℂ V).equivFun).toMonoidHom).comp
            (MonoidHom.snd (Equiv.Perm (Fin d)) _))) := by
  let n := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun
  let φ : (V ≃ₗ[ℂ] V) ≃* GL (Fin n) ℂ := glMulEquivOfLinearEquiv e
  refine Representation.Equiv.mk
    ((piTensorPowerCongr e d).trans (TauCeti.schurWeylDecomposition n d).toLinearEquiv)
    fun ⟨σ, g⟩ => ?_
  have h1 := Representation.IntertwiningMap.isIntertwining _ _
    (coordPermTensorPowerEquiv e d).toIntertwiningMap (σ, g)
  have h2 := Representation.IntertwiningMap.isIntertwining _ _
    (TauCeti.schurWeylDecomposition n d).toIntertwiningMap (σ, φ g)
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Representation.Equiv.toLinearEquiv_apply]
  have hx1 : piTensorPowerCongr e d (glPermTensorPowerRep ℂ V d (σ, g) x) =
      TauCeti.permTensorPowerRep ℂ n d (σ, φ g) (piTensorPowerCongr e d x) := h1 x
  rw [hx1]; exact h2 (piTensorPowerCongr e d x)
end SchurWeylTransport

/-! ## Section 2: Young Symmetrizer Idempotents, Hook Lengths, and Specht Modules -/

section YoungSymmetrizerSection

/-- The hook-length normalized Young symmetrizer `e_t = (∏_{c ∈ D} h_D(c))⁻¹ • c_t` in
`k[S_{|D|}]` for a commutative `ℚ`-algebra `k` and a tableau `t : TauCeti.YoungTableau D`. -/
noncomputable def youngSymmetrizerNormalized (k : Type u) [CommRing k] [Algebra ℚ k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    MonoidAlgebra k (Equiv.Perm (Fin D.card)) :=
  algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ •
    TauCeti.YoungTableau.youngSymmetrizerOver k t

/-- Unapplied definitional identity for `youngSymmetrizerNormalized`. -/
theorem youngSymmetrizerNormalized_def (k : Type u) [CommRing k] [Algebra ℚ k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    youngSymmetrizerNormalized k t =
      algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ •
        TauCeti.YoungTableau.youngSymmetrizerOver k t := by rfl

/-- The coefficient of `1` in `youngSymmetrizerNormalized k t` is `(∏_{c ∈ D} h_D(c))⁻¹`. -/
@[simp, grind =]
theorem youngSymmetrizerNormalized_coeff_one (k : Type u) [CommRing k] [Algebra ℚ k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    (youngSymmetrizerNormalized k t).coeff 1 =
      algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ := by
  rw [youngSymmetrizerNormalized_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    TauCeti.YoungTableau.youngSymmetrizerOver_coeff,
    TauCeti.YoungTableau.youngSymmetrizer_coeff_one, map_one, smul_eq_mul, mul_one]

private theorem prod_hookLength_ne_zero (D : YoungDiagram) :
    (∏ c ∈ D.cells, (D.hookLength c : ℚ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ => Nat.cast_ne_zero.mpr (D.hookLength_pos c).ne'

private theorem factorial_div_finrank_spechtIdeal_eq_prod_hookLength
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    (D.card.factorial : ℚ) / (Module.finrank ℚ (TauCeti.YoungTableau.spechtIdeal t) : ℚ) =
      ∏ c ∈ D.cells, (D.hookLength c : ℚ) := by
  have hD := TauCeti.ofPartition_shapePartition D
  have hfin : Module.finrank ℚ (TauCeti.YoungTableau.spechtIdeal t) =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition D)) := by
    rw [TauCeti.YoungTableau.finrank_spechtIdeal_eq_spechtSubrepresentation t]
    exact (TauCeti.spechtSubrepresentationCongr (R := ℚ) hD.symm rfl
      (YoungDiagram.card_ofPartition (TauCeti.shapePartition D)).symm).toLinearEquiv.finrank_eq
  have hprod_eq :
      (∏ c ∈ (YoungDiagram.ofPartition (TauCeti.shapePartition D)).cells,
          ((YoungDiagram.ofPartition (TauCeti.shapePartition D)).hookLength c : ℚ)) =
        ∏ c ∈ D.cells, (D.hookLength c : ℚ) := by rw [hD]
  have hhook := TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength
    (TauCeti.shapePartition D)
  rw [hprod_eq] at hhook
  have hprod := prod_hookLength_ne_zero D
  have hfact : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfin, hhook]; field_simp [hprod, hfact]

/-- **Hook-length quasi-idempotence of the Young symmetrizer.**
Over any commutative `ℚ`-algebra `k`, `c_t * c_t = (∏_{c ∈ D} h_D(c)) • c_t`. -/
theorem youngSymmetrizerOver_mul_self_hookLength (k : Type u) [CommRing k] [Algebra ℚ k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    TauCeti.YoungTableau.youngSymmetrizerOver k t *
        TauCeti.YoungTableau.youngSymmetrizerOver k t =
      algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ)) •
        TauCeti.YoungTableau.youngSymmetrizerOver k t := by
  rw [TauCeti.YoungTableau.youngSymmetrizerOver_sq k t,
    factorial_div_finrank_spechtIdeal_eq_prod_hookLength t]

/-- The normalized Young symmetrizer is idempotent over any commutative `ℚ`-algebra. -/
theorem isIdempotentElem_youngSymmetrizerNormalized (k : Type u) [CommRing k] [Algebra ℚ k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    IsIdempotentElem (youngSymmetrizerNormalized k t) := by
  rw [IsIdempotentElem, youngSymmetrizerNormalized_def, smul_mul_smul_comm,
    youngSymmetrizerOver_mul_self_hookLength, smul_smul, ← map_mul, ← map_mul]
  have hprod := prod_hookLength_ne_zero D
  have hq : (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ *
      (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ * (∏ c ∈ D.cells, (D.hookLength c : ℚ)) =
      (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹ := by field_simp [hprod]
  rw [hq]

/-- The normalized Young symmetrizer is nonzero over any nontrivial commutative `ℚ`-algebra. -/
theorem youngSymmetrizerNormalized_ne_zero (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    youngSymmetrizerNormalized k t ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun x => MonoidAlgebra.coeff x (1 : Equiv.Perm (Fin D.card))) h0
  rw [youngSymmetrizerNormalized_coeff_one, MonoidAlgebra.coeff_zero] at hcoeff
  have hunitk : IsUnit (algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ))⁻¹) :=
    (Ne.isUnit (prod_hookLength_ne_zero D)).inv.map (algebraMap ℚ k)
  rw [hcoeff] at hunitk
  exact not_isUnit_zero hunitk

private theorem isSimpleModule_of_finrank_end_eq_one {k : Type u} {G : Type v} {V : Type w}
    [Field k] [CharZero k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)
    (hend : Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1) :
    IsSimpleModule (MonoidAlgebra k G) ρ.asModule := by
  have hEnd : Module.finrank k (Module.End (MonoidAlgebra k G) ρ.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).finrank_eq]; exact hend
  have : FiniteDimensional k (Module.End (MonoidAlgebra k G) ρ.asModule) :=
    .of_finrank_pos (by omega)
  have hntEnd : Nontrivial (Module.End (MonoidAlgebra k G) ρ.asModule) :=
    Module.nontrivial_of_finrank_eq_succ hEnd
  have h1ne0 : (1 : Module.End (MonoidAlgebra k G) ρ.asModule) ≠ 0 := fun h10 =>
    not_subsingleton _ (subsingleton_of_zero_eq_one h10.symm)
  have hntM : Nontrivial ρ.asModule := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact h1ne0 (Subsingleton.elim _ _)
  have : Nontrivial (Submodule (MonoidAlgebra k G) ρ.asModule) := ⟨⊥, ⊤, bot_ne_top⟩
  rw [isSimpleModule_iff]; refine ⟨fun N => ?_⟩
  obtain ⟨N', hcompl⟩ := MonoidAlgebra.Submodule.exists_isCompl N
  let p : Module.End (MonoidAlgebra k G) ρ.asModule := N.subtype.comp (N.projectionOnto N' hcompl)
  have hp_memN : ∀ x, p x ∈ N := fun x => (N.projectionOnto N' hcompl x).2
  have hp_left : ∀ x ∈ N, p x = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)
  have hp_idem : p * p = p := by ext x; exact hp_left (p x) (hp_memN x)
  have hspan : Submodule.span k {(1 : Module.End (MonoidAlgebra k G) ρ.asModule)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton h1ne0, hEnd])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show p ∈ Submodule.span k {(1 : Module.End (MonoidAlgebra k G) ρ.asModule)} by
      rw [hspan]; trivial)
  have hc2 : (c * c) • (1 : Module.End (MonoidAlgebra k G) ρ.asModule) = c • 1 := by
    calc (c * c) • (1 : Module.End (MonoidAlgebra k G) ρ.asModule)
        = (c • (1 : Module.End (MonoidAlgebra k G) ρ.asModule)) * (c • 1) := by
            rw [smul_mul_smul_comm, mul_one]
      _ = p * p := by rw [hc]
      _ = c • 1 := hp_idem.trans hc.symm
  have hc01 : c = 0 ∨ c = 1 := by
    have hmul : c * c - c = 0 :=
      (smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hc2)).resolve_right h1ne0
    have hfac : c * (c - 1) = 0 := by ring_nf at hmul ⊢; exact hmul
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with rfl | rfl
  · left; rw [eq_bot_iff]; intro x hx
    have hpx := hp_left x hx; rw [← hc, zero_smul, LinearMap.zero_apply] at hpx; exact hpx.symm
  · right; rw [eq_top_iff]; intro x _; have hx := hp_memN x; rwa [← hc, one_smul] at hx

private noncomputable def baseChangeSpechtIdealEquivSpan (k : Type u) [Field k] [CharZero k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    (Representation.baseChange k (TauCeti.YoungTableau.spechtIdealRep t).ρ).Equiv
      (Representation.ofModule' (k := k) (G := Equiv.Perm (Fin D.card))
        (Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t} :
          Ideal (MonoidAlgebra k (Equiv.Perm (Fin D.card))))) := by
  let G := Equiv.Perm (Fin D.card)
  let I : Ideal (MonoidAlgebra k G) := Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t}
  let ι : TauCeti.YoungTableau.spechtIdeal t →ₗ[ℚ] MonoidAlgebra ℚ G :=
    (TauCeti.YoungTableau.spechtIdeal t).subtype.restrictScalars ℚ
  let φ := TauCeti.baseChangeOfMulActionEquiv ℚ k G G
  let ψ : (k ⊗[ℚ] TauCeti.YoungTableau.spechtIdeal t) →ₗ[k] MonoidAlgebra k G :=
    φ.toLinearMap ∘ₗ ι.baseChange k
  have hψ_tmul : ∀ (a : k) (y : TauCeti.YoungTableau.spechtIdeal t),
      ψ (a ⊗ₜ[ℚ] y) = a • MonoidAlgebra.mapAlgHom G (Algebra.ofId ℚ k) (y : MonoidAlgebra ℚ G) := by
    intro a y; change φ (a ⊗ₜ[ℚ] (y : MonoidAlgebra ℚ G)) = _
    rw [show a ⊗ₜ[ℚ] (y : MonoidAlgebra ℚ G) = a • ((1 : k) ⊗ₜ[ℚ] (y : MonoidAlgebra ℚ G)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, TauCeti.baseChangeOfMulActionEquiv_one_tmul]
  have hψ_mem : ∀ x, ψ x ∈ I.restrictScalars k := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨r, hr⟩ := (TauCeti.YoungTableau.mem_spechtIdeal_iff t y.1).mp y.2
      rw [hψ_tmul, ← hr, map_mul, ← smul_mul_assoc, ← TauCeti.YoungTableau.youngSymmetrizerOver_def]
      exact Ideal.mul_mem_left I _ (Ideal.subset_span (Set.mem_singleton _))
    | add x₁ x₂ h₁ h₂ => rw [map_add]; exact I.add_mem h₁ h₂
  let ψ' : (k ⊗[ℚ] TauCeti.YoungTableau.spechtIdeal t) →ₗ[k] I :=
    ψ.codRestrict (I.restrictScalars k) hψ_mem
  have hψ'_inj : Function.Injective ψ' := fun _ _ h =>
    Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
      (φ.injective (congrArg Subtype.val h))
  have hrep : ∀ s : MonoidAlgebra k G, ∃ x, ψ x =
      s * TauCeti.YoungTableau.youngSymmetrizerOver k t := fun s => by
    induction s using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨1 ⊗ₜ[ℚ] ⟨MonoidAlgebra.single g (1 : ℚ) *
          TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t,
        (TauCeti.YoungTableau.mem_spechtIdeal_iff t _).mpr ⟨_, rfl⟩⟩, ?_⟩
      rw [hψ_tmul, one_smul, map_mul, TauCeti.YoungTableau.youngSymmetrizerOver_def]
      simp [MonoidAlgebra.of_apply]; rfl
    | add s₁ s₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, add_mul]⟩
    | smul r s ih =>
      obtain ⟨x, hx⟩ := ih; exact ⟨r • x, by rw [map_smul, hx, smul_mul_assoc]⟩
  have hψ'_surj : Function.Surjective ψ' := by
    rintro ⟨y, hy⟩; obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨x, hx⟩ := hrep s; exact ⟨x, Subtype.ext hx⟩
  have hval : ∀ z : k ⊗[ℚ] TauCeti.YoungTableau.spechtIdeal t,
      ((LinearEquiv.ofBijective ψ' ⟨hψ'_inj, hψ'_surj⟩ z : I) : MonoidAlgebra k G) = ψ z :=
    fun _ => rfl
  refine Representation.Equiv.mk (LinearEquiv.ofBijective ψ' ⟨hψ'_inj, hψ'_surj⟩) fun g => ?_
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
      LinearMap.baseChange_tmul, TauCeti.Representation.ofModule'_apply, Submodule.coe_smul,
      smul_eq_mul, hval]
    rw [hψ_tmul, hψ_tmul, Submodule.coe_smul, smul_eq_mul, map_mul, mul_smul_comm]; simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Young symmetrizer quasi-idempotence, normalized idempotence, and Specht realization.**
Over any field `k` of characteristic zero and any Young tableau `t : TauCeti.YoungTableau D`:
1. `c_t * c_t = (∏_{c ∈ D} h_D(c)) • c_t`,
2. `youngSymmetrizerNormalized k t` is a nonzero idempotent in `k[S_{|D|}]`,
3. Over `ℚ`, `spechtIdealRep t` is irreducible and equivalent to `spechtSubrepresentation D`,
4. Over `k`, the left ideal `k[S_{|D|}] c_t` is equivalent to `k ⊗_ℚ S^D` and is a simple
   `k[S_{|D|}]`-module. -/
theorem youngSymmetrizer_quasiIdempotent_specht (k : Type u) [Field k] [CharZero k]
    {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    (TauCeti.YoungTableau.youngSymmetrizerOver k t *
        TauCeti.YoungTableau.youngSymmetrizerOver k t =
      algebraMap ℚ k (∏ c ∈ D.cells, (D.hookLength c : ℚ)) •
        TauCeti.YoungTableau.youngSymmetrizerOver k t) ∧
    (IsIdempotentElem (youngSymmetrizerNormalized k t) ∧
      youngSymmetrizerNormalized k t ≠ 0) ∧
    (Nonempty ((TauCeti.YoungTableau.spechtIdealRep t).ρ.Equiv
        (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation) ∧
      (TauCeti.YoungTableau.spechtIdealRep t).ρ.IsIrreducible) ∧
    (Nonempty ((Representation.ofModule' (k := k) (G := Equiv.Perm (Fin D.card))
        (Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t} :
          Ideal (MonoidAlgebra k (Equiv.Perm (Fin D.card))))).Equiv
        (Representation.baseChange k
          (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation)) ∧
      IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin D.card)))
        (Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t} :
          Ideal (MonoidAlgebra k (Equiv.Perm (Fin D.card))))) := by
  have heq_rat := TauCeti.YoungTableau.spechtIdealEquivSpechtSubrepresentation t
  have heq_k := (baseChangeSpechtIdealEquivSpan k t).symm.trans (heq_rat.baseChange k)
  have hEnd_rat : Module.finrank ℚ
      (Representation.IntertwiningMap
        (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation
        (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation) = 1 := by
    let eQ := LinearEquiv.ofBijective (Algebra.linearMap ℚ _)
      (TauCeti.algebraMap_intertwiningMap_spechtSubrepresentation_bijective D)
    rw [← eQ.finrank_eq, Module.finrank_self]
  have hEnd_k : Module.finrank k
      (Representation.IntertwiningMap
        (Representation.baseChange k (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation)
        (Representation.baseChange k
          (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation)) = 1 := by
    rw [Representation.finrank_intertwiningMap_baseChange, hEnd_rat]
  have hsimple_bc := isSimpleModule_of_finrank_end_eq_one _ hEnd_k
  have hlin_as :=
    (TauCeti.Representation.ofModule'AsModuleEquiv
      (k := k) (G := Equiv.Perm (Fin D.card))
      (M := (Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t} :
        Ideal (MonoidAlgebra k (Equiv.Perm (Fin D.card)))))).symm.trans
      (TauCeti.Representation.asModuleLinearEquivOfEquiv heq_k)
  have hsimple_span : IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin D.card)))
      (Ideal.span {TauCeti.YoungTableau.youngSymmetrizerOver k t} :
        Ideal (MonoidAlgebra k (Equiv.Perm (Fin D.card)))) := by
    rw [isSimpleModule_iff] at hsimple_bc ⊢
    exact OrderIso.isSimpleOrder (Submodule.orderIsoMapComap hlin_as)
  exact ⟨youngSymmetrizerOver_mul_self_hookLength k t,
    ⟨isIdempotentElem_youngSymmetrizerNormalized k t, youngSymmetrizerNormalized_ne_zero k t⟩,
    ⟨⟨heq_rat⟩, inferInstance⟩, ⟨⟨heq_k⟩, hsimple_span⟩⟩

/-- Partitions of `d` classify simple rational representations of `S_d`. -/
noncomputable def symmetricGroupSimpleFDRepClassesEquivPartition (d : ℕ) :
    d.Partition ≃ TauCeti.SimpleFDRepClasses ℚ (Equiv.Perm (Fin d)) :=
  TauCeti.partitionEquivSimpleFDRepClasses d

/-- Partitions of `d` classify simple complex representations of `S_d`. -/
noncomputable def symmetricGroupSimpleFDRepClassesℂEquivPartition (d : ℕ) :
    d.Partition ≃ TauCeti.SimpleFDRepClasses ℂ (Equiv.Perm (Fin d)) :=
  TauCeti.partitionEquivSimpleFDRepClassesℂ d
end YoungSymmetrizerSection

/-! ## Section 3: Universe-Polymorphic Tannakian Recovery for Finite Groups and Hopf Modules -/

section TannakianRecovery
private noncomputable def tannakianEvalApp {k : Type u} {G : Type v} [CommRing k] [Group G]
    (g : G) (X : FDRep k G) : X.V ≅ X.V where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (X.ρ g))
  inv := ObjectProperty.homMk (ModuleCat.ofHom (X.ρ g⁻¹))
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-- The canonical group homomorphism from `G` to monoidal natural automorphisms of the fiber
functor `forget₂ (FDRep k G) (FGModuleCat k)`, for independent universes `k : Type u` and
`G : Type v`. -/
noncomputable def tannakianEvalHom (k : Type u) (G : Type v) [CommRing k] [Group G] :
    G →* CategoryTheory.Aut
      (CategoryTheory.LaxMonoidalFunctor.of (forget₂ (FDRep k G) (FGModuleCat k))) where
  toFun g :=
    Aut.of (LaxMonoidalFunctor.isoOfComponents (tannakianEvalApp g) (fun f => (f.comm g).symm)
      (by
        change Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k)) ≫
            (tannakianEvalApp g (𝟙_ (FDRep k G))).hom =
          Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k))
        rw [FDRep.forget₂_fgModuleCat_ε, Category.id_comp]
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext
        change ((𝟙_ (FDRep k G)).ρ g) (1 : k) = 1; rw [FDRep.tensorUnit_ρ]; rfl)
      (fun X Y => by
        change Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k)) X Y ≫
            (tannakianEvalApp g (X ⊗ Y)).hom =
          ((tannakianEvalApp g X).hom ⊗ₘ (tannakianEvalApp g Y).hom) ≫
            Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k)) X Y
        rw [FDRep.forget₂_fgModuleCat_μ]
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro v w
        change ((X ⊗ Y).ρ g) (v ⊗ₜ[k] w) = (X.ρ g v) ⊗ₜ[k] (Y.ρ g w); rw [FDRep.tensor_ρ]; rfl))
  map_one' := by apply Aut.ext; ext X x; change X.ρ 1 x = x; simp; rfl
  map_mul' g₁ g₂ := by apply Aut.ext; ext X x; change X.ρ (g₁ * g₂) x = X.ρ g₁ (X.ρ g₂ x); simp; rfl

/-- Evaluation of `tannakianEvalHom k G g` on an object `X : FDRep k G`. -/
@[simp, grind =]
theorem tannakianEvalHom_apply_app_hom {k : Type u} {G : Type v} [CommRing k] [Group G]
    (g : G) (X : FDRep k G) :
    ((tannakianEvalHom k G g).asIso.hom.hom.app X).hom.hom = X.ρ g := by rfl

/-- Evaluation of the inverse of `tannakianEvalHom k G g` on an object `X : FDRep k G`. -/
@[simp, grind =]
theorem tannakianEvalHom_apply_inv_app_hom {k : Type u} {G : Type v} [CommRing k] [Group G]
    (g : G) (X : FDRep k G) :
    ((tannakianEvalHom k G g).asIso.inv.hom.app X).hom.hom = X.ρ g⁻¹ := by rfl

private noncomputable def resUnitIso {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (f : G →* H) :
    𝟙_ (FDRep k G) ≅ (Action.res (FGModuleCat k) f).obj (𝟙_ (FDRep k H)) :=
  { hom := ⟨𝟙 _, fun _ => by simp [Action.res]; rfl⟩
    inv := ⟨𝟙 _, fun _ => by simp [Action.res]; rfl⟩ }

private noncomputable def resTensorIso {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (f : G →* H) (Y₁ Y₂ : FDRep k H) :
    (Action.res (FGModuleCat k) f).obj Y₁ ⊗ (Action.res (FGModuleCat k) f).obj Y₂ ≅
      (Action.res (FGModuleCat k) f).obj (Y₁ ⊗ Y₂) :=
  { hom := ⟨𝟙 _, fun _ => by simp [Action.res]; rfl⟩
    inv := ⟨𝟙 _, fun _ => by simp [Action.res]; rfl⟩ }

private noncomputable def autResHom {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (f : G →* H) :
    CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k G) (FGModuleCat k))) →*
      CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k H) (FGModuleCat k))) where
  toFun η :=
    Aut.of (LaxMonoidalFunctor.isoOfComponents
      (fun Y =>
        { hom := η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y)
          inv := η.asIso.inv.hom.app ((Action.res (FGModuleCat k) f).obj Y)
          hom_inv_id := congrArg
            (fun τ => τ.hom.app ((Action.res (FGModuleCat k) f).obj Y)) η.asIso.hom_inv_id
          inv_hom_id := congrArg
            (fun τ => τ.hom.app ((Action.res (FGModuleCat k) f).obj Y)) η.asIso.inv_hom_id })
      (fun g => η.asIso.hom.hom.naturality ((Action.res (FGModuleCat k) f).map g))
      (by
        have hnat := η.asIso.hom.hom.naturality (resUnitIso (k := k) f).hom
        have hε : Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k)) ≫
            η.asIso.hom.hom.app (𝟙_ (FDRep k G)) =
            Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k)) :=
          η.asIso.hom.isMonoidal.unit
        change Functor.LaxMonoidal.ε (forget₂ (FDRep k H) (FGModuleCat k)) ≫
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj (𝟙_ (FDRep k H))) =
          Functor.LaxMonoidal.ε (forget₂ (FDRep k H) (FGModuleCat k))
        rw [FDRep.forget₂_fgModuleCat_ε] at hε ⊢
        have h1 : 𝟙 (𝟙_ (FGModuleCat k)) ≫
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj (𝟙_ (FDRep k H))) =
          η.asIso.hom.hom.app (𝟙_ (FDRep k G)) ≫ 𝟙 (𝟙_ (FGModuleCat k)) := hnat
        exact h1.trans (by erw [Category.comp_id,
          ← Category.id_comp (η.asIso.hom.hom.app _)]; exact hε))
      (fun Y₁ Y₂ => by
        have hnat := η.asIso.hom.hom.naturality (resTensorIso (k := k) f Y₁ Y₂).hom
        have hμ : Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k))
            ((Action.res (FGModuleCat k) f).obj Y₁) ((Action.res (FGModuleCat k) f).obj Y₂) ≫
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₁ ⊗
              (Action.res (FGModuleCat k) f).obj Y₂) =
          (η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₁) ⊗ₘ
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₂)) ≫
          Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k))
            ((Action.res (FGModuleCat k) f).obj Y₁) ((Action.res (FGModuleCat k) f).obj Y₂) :=
          η.asIso.hom.isMonoidal.tensor _ _
        change Functor.LaxMonoidal.μ (forget₂ (FDRep k H) (FGModuleCat k)) Y₁ Y₂ ≫
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj (Y₁ ⊗ Y₂)) =
          (η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₁) ⊗ₘ
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₂)) ≫
          Functor.LaxMonoidal.μ (forget₂ (FDRep k H) (FGModuleCat k)) Y₁ Y₂
        rw [FDRep.forget₂_fgModuleCat_μ] at hμ ⊢
        have h1 : 𝟙 (Y₁.V ⊗ Y₂.V : FGModuleCat k) ≫
            η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj (Y₁ ⊗ Y₂)) =
          η.asIso.hom.hom.app ((Action.res (FGModuleCat k) f).obj Y₁ ⊗
            (Action.res (FGModuleCat k) f).obj Y₂) ≫ 𝟙 (Y₁.V ⊗ Y₂.V : FGModuleCat k) := hnat
        exact h1.trans (by erw [Category.comp_id,
          ← Category.id_comp (η.asIso.hom.hom.app _)]; exact hμ)))
  map_one' := by apply Aut.ext; ext Y; rfl
  map_mul' _ _ := by apply Aut.ext; ext Y; rfl

private noncomputable def autForgetCast {k H : Type u} [CommRing k] [Group H] :
    CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k H) (FGModuleCat k))) ≃*
      CategoryTheory.Aut (TannakaDuality.FiniteGroup.forget k H) where
  toFun η := Aut.of (LaxMonoidalFunctor.isoOfComponents
    (fun Y => ⟨η.asIso.hom.hom.app Y, η.asIso.inv.hom.app Y,
      congrArg (fun τ => τ.hom.app Y) η.asIso.hom_inv_id,
      congrArg (fun τ => τ.hom.app Y) η.asIso.inv_hom_id⟩)
    (fun f => η.asIso.hom.hom.naturality f) η.asIso.hom.isMonoidal.unit
    (fun X Y => η.asIso.hom.isMonoidal.tensor X Y))
  invFun θ := Aut.of (LaxMonoidalFunctor.isoOfComponents
    (fun Y => ⟨θ.asIso.hom.hom.app Y, θ.asIso.inv.hom.app Y,
      congrArg (fun τ => τ.hom.app Y) θ.asIso.hom_inv_id,
      congrArg (fun τ => τ.hom.app Y) θ.asIso.inv_hom_id⟩)
    (fun f => θ.asIso.hom.hom.naturality f) θ.asIso.hom.isMonoidal.unit
    (fun X Y => θ.asIso.hom.isMonoidal.tensor X Y))
  left_inv _ := by apply Aut.ext; ext Y; rfl
  right_inv _ := by apply Aut.ext; ext Y; rfl
  map_mul' _ _ := by apply Aut.ext; ext Y; rfl

private noncomputable def autForgetTransport {k : Type u} {G : Type v} {H : Type u}
    [CommRing k] [Group G] [Group H] (φ : G ≃* H) :
    CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k G) (FGModuleCat k))) ≃*
      CategoryTheory.Aut (TannakaDuality.FiniteGroup.forget k H) :=
  let eRes : CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k G) (FGModuleCat k))) ≃*
      CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k H) (FGModuleCat k))) :=
    { toFun := autResHom φ.toMonoidHom, invFun := autResHom φ.symm.toMonoidHom
      left_inv := fun η => by
        apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext X
        cases X with | mk V ρ =>
          have hρ : (ρ.comp φ.symm.toMonoidHom).comp φ.toMonoidHom = ρ := by ext g; simp
          change η.asIso.hom.hom.app ⟨V, (ρ.comp φ.symm.toMonoidHom).comp φ.toMonoidHom⟩ =
            η.asIso.hom.hom.app ⟨V, ρ⟩
          rw [hρ]
      right_inv := fun θ => by
        apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext Y
        cases Y with | mk V ρ =>
          have hρ : (ρ.comp φ.toMonoidHom).comp φ.symm.toMonoidHom = ρ := by ext h; simp
          change θ.asIso.hom.hom.app ⟨V, (ρ.comp φ.toMonoidHom).comp φ.symm.toMonoidHom⟩ =
            θ.asIso.hom.hom.app ⟨V, ρ⟩
          rw [hρ]
      map_mul' := map_mul (autResHom φ.toMonoidHom) }
  eRes.trans autForgetCast

/-- **Universe-polymorphic Tannakian reconstruction for finite groups.**
For independent universes `k : Type u` and `G : Type v`, where `k` is an integral domain and
`G` is a finite group, `tannakianEvalHom k G` is bijective. -/
theorem tannakianAutTensor_finiteGroup_recovery (k : Type u) (G : Type v)
    [CommRing k] [IsDomain k] [Group G] [Finite G] :
    Function.Bijective (tannakianEvalHom k G) := by
  obtain ⟨m, ⟨eFin⟩⟩ := Finite.exists_equiv_fin G
  have hsmall : Small.{u} G := ⟨ULift.{u} (Fin m), ⟨eFin.trans Equiv.ulift.symm⟩⟩
  let e : G ≃ Shrink.{u} G := @equivShrink G hsmall
  let : Group (Shrink.{u} G) := e.symm.group
  have : Finite (Shrink.{u} G) := Finite.of_equiv G e
  let φ : G ≃* Shrink.{u} G :=
    { toEquiv := e
      map_mul' := fun x y => by change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp }
  let T := autForgetTransport (k := k) φ
  have hcomp : (T : _ → _) ∘ tannakianEvalHom k G =
      TannakaDuality.FiniteGroup.equivHom k (Shrink.{u} G) ∘ φ := by
    funext g; apply Aut.ext; ext Y x; rfl
  have hbij : Function.Bijective ((T : _ → _) ∘ tannakianEvalHom k G) := by
    rw [hcomp]
    exact (TannakaDuality.FiniteGroup.equiv (k := k) (G := Shrink.{u} G)).bijective.comp φ.bijective
  exact (Function.Bijective.of_comp_iff' T.bijective _).mp hbij

/-- The canonical Tannakian group isomorphism `G ≃* Aut^⊗(forget₂ (FDRep k G) (FGModuleCat k))`
for independent universes `k : Type u` and `G : Type v`. -/
noncomputable def tannakianAutTensorEquiv (k : Type u) (G : Type v)
    [CommRing k] [IsDomain k] [Group G] [Finite G] :
    G ≃* CategoryTheory.Aut
      (CategoryTheory.LaxMonoidalFunctor.of (forget₂ (FDRep k G) (FGModuleCat k))) :=
  MulEquiv.ofBijective (tannakianEvalHom k G) (tannakianAutTensor_finiteGroup_recovery k G)

/-- Evaluation of `tannakianAutTensorEquiv` agrees with `tannakianEvalHom`. -/
@[simp, grind =]
theorem tannakianAutTensorEquiv_apply {k : Type u} {G : Type v}
    [CommRing k] [IsDomain k] [Group G] [Finite G] (g : G) :
    tannakianAutTensorEquiv k G g = tannakianEvalHom k G g := by rfl

/-- Evaluation of `tannakianAutTensorEquiv` on an object `X : FDRep k G`. -/
@[grind =]
theorem tannakianAutTensorEquiv_apply_app_hom {k : Type u} {G : Type v}
    [CommRing k] [IsDomain k] [Group G] [Finite G] (g : G) (X : FDRep k G) :
    ((tannakianAutTensorEquiv k G g).asIso.hom.hom.app X).hom.hom = X.ρ g := by rfl

private theorem finiteHopfForget_ε (k : Type u) (G : Type v) [Field k] [Group G] :
    Functor.LaxMonoidal.ε
        (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).toFunctor =
      ModuleCat.ofHom (TauCeti.BialgebraModule.trivialEquiv k k[G]).symm.toLinearMap := by
  change Functor.LaxMonoidal.ε (TauCeti.HopfModuleCat.forgetToModule k k[G]) ≫ _ = _
  rw [TauCeti.HopfModuleCat.forgetToModule_ε, TauCeti.FiniteHopfModuleCat.toHopfModuleCat_ε]
  erw [Category.comp_id]

private theorem finiteHopfForget_μ (k : Type u) (G : Type v) [Field k] [Group G]
    (M N : TauCeti.FiniteHopfModuleCat k k[G]) :
    Functor.LaxMonoidal.μ
        (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).toFunctor M N =
      ModuleCat.ofHom (TauCeti.BialgebraModule.tensorEquiv k k[G] M N).symm.toLinearMap := by
  change Functor.LaxMonoidal.μ (TauCeti.HopfModuleCat.forgetToModule k k[G]) _ _ ≫ _ = _
  rw [TauCeti.HopfModuleCat.forgetToModule_μ, TauCeti.FiniteHopfModuleCat.toHopfModuleCat_μ]
  erw [Category.comp_id]

private noncomputable def hopfEvalLinearEquiv {k : Type u} {G : Type v}
    [Field k] [Group G] (g : G) (M : TauCeti.FiniteHopfModuleCat k k[G]) : M ≃ₗ[k] M where
  toFun x := MonoidAlgebra.single g (1 : k) • x
  invFun x := MonoidAlgebra.single g⁻¹ (1 : k) • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by rw [RingHom.id_apply, smul_comm]
  left_inv x := by
    dsimp only; rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
      ← MonoidAlgebra.one_def, one_smul]
  right_inv x := by
    dsimp only; rw [smul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
      ← MonoidAlgebra.one_def, one_smul]

/-- The canonical group homomorphism from `G` to monoidal natural automorphisms of
`TauCeti.FiniteHopfModuleCat.forgetToModule k k[G]`. -/
noncomputable def tannakianHopfEvalHom (k : Type u) (G : Type v) [Field k] [Group G] :
    G →* CategoryTheory.Aut
      (CategoryTheory.LaxMonoidalFunctor.of
        (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])) where
  toFun g :=
    Aut.of (LaxMonoidalFunctor.isoOfComponents
      (fun M => (hopfEvalLinearEquiv g M).toModuleIso)
      (fun f => by ext x; exact (f.hom.hom.map_smul (MonoidAlgebra.single g (1 : k)) x).symm)
      (by
        rw [finiteHopfForget_ε]; apply ModuleCat.hom_ext; ext
        change MonoidAlgebra.single g (1 : k) •
            ((TauCeti.BialgebraModule.trivialEquiv k k[G]).symm (1 : k) :
              (𝟙_ (TauCeti.FiniteHopfModuleCat k k[G]) : TauCeti.FiniteHopfModuleCat k k[G])) =
          (TauCeti.BialgebraModule.trivialEquiv k k[G]).symm (1 : k)
        apply (TauCeti.BialgebraModule.trivialEquiv k k[G]).injective
        rw [TauCeti.BialgebraModule.trivialEquiv_smul,
          (MonoidAlgebra.isGroupLikeElem_single_one g).counit_eq_one, one_mul])
      (fun M N => by
        rw [finiteHopfForget_μ]; apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro m n
        let m' : M := m; let n' : N := n
        change MonoidAlgebra.single g (1 : k) •
            (TauCeti.BialgebraModule.tensorEquiv k k[G] M N).symm (m' ⊗ₜ[k] n') =
          (TauCeti.BialgebraModule.tensorEquiv k k[G] M N).symm
            ((MonoidAlgebra.single g (1 : k) • m') ⊗ₜ[k] (MonoidAlgebra.single g (1 : k) • n'))
        rw [TauCeti.BialgebraModule.tensorEquiv_symm_tmul,
          TauCeti.BialgebraModule.tensorEquiv_symm_tmul]
        apply (TauCeti.BialgebraModule.tensorEquiv k k[G] M N).injective
        rw [TauCeti.BialgebraModule.tensorEquiv_smul_of_comul_eq_tmul
          (MonoidAlgebra.isGroupLikeElem_single_one g).comul_eq_tmul_self,
          TauCeti.BialgebraModule.tensorEquiv_tmul, TauCeti.BialgebraModule.tensorEquiv_tmul]; rfl))
  map_one' := by
    apply Aut.ext; ext M x; let x' : M := x
    change MonoidAlgebra.single (1 : G) (1 : k) • x' = x'; rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' g₁ g₂ := by
    apply Aut.ext; ext M x; let x' : M := x
    change MonoidAlgebra.single (g₁ * g₂) (1 : k) • x' =
      MonoidAlgebra.single g₁ (1 : k) • (MonoidAlgebra.single g₂ (1 : k) • x')
    rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one]

/-- Evaluation of `tannakianHopfEvalHom k G g` on a finite-dimensional `k[G]`-Hopf module `M`. -/
@[simp, grind =]
theorem tannakianHopfEvalHom_apply_app_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (g : G) (M : TauCeti.FiniteHopfModuleCat k k[G]) (x : M) :
    ((tannakianHopfEvalHom k G g).asIso.hom.hom.app M).hom x =
      MonoidAlgebra.single g (1 : k) • x := by rfl

private noncomputable def ofFDRepModIso {k : Type u} {G : Type v} [Field k] [Group G]
    (V : FDRep k G) :
    (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).obj
        ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≅ V.V.obj :=
  (TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso k G).app V

private theorem ofFDRepModIso_conj_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (V : FDRep k G)
    (f : (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).obj
        ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ⟶
      (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).obj
        ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V)) (v : V) :
    ((ofFDRepModIso V).inv ≫ f ≫ (ofFDRepModIso V).hom).hom v =
      FDRep.ofFDRepLinearEquiv V (f.hom ((FDRep.ofFDRepLinearEquiv V).symm v)) := by
  change ((TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso k G).hom.app V).hom
      (f.hom (((TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso k G).inv.app V).hom v)) = _
  rw [TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso_inv_app,
    TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso_hom_app]; rfl

private theorem hopfAutToFDRepAut_unit {k : Type u} {G : Type v} [Field k] [Group G]
    (θ : CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
      (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G]))) :
    ((ofFDRepModIso (𝟙_ (FDRep k G))).inv ≫
        θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj (𝟙_ (FDRep k G))) ≫
        (ofFDRepModIso (𝟙_ (FDRep k G))).hom).hom (1 : k) = 1 := by
  have hunit := congrArg (fun φ => φ.hom (1 : k)) θ.asIso.hom.isMonoidal.unit
  rw [finiteHopfForget_ε] at hunit
  let t1 : (𝟙_ (TauCeti.FiniteHopfModuleCat k k[G]) : TauCeti.FiniteHopfModuleCat k k[G]) :=
    (TauCeti.BialgebraModule.trivialEquiv k k[G]).symm (1 : k)
  have h2 : (θ.asIso.hom.hom.app (𝟙_ (TauCeti.FiniteHopfModuleCat k k[G]))).hom t1 = t1 := hunit
  have hnat : (θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj
        (𝟙_ (FDRep k G)))).hom
      ((Functor.LaxMonoidal.ε (TauCeti.FiniteHopfModuleCat.ofFDRep k G)).hom.hom t1) =
    (Functor.LaxMonoidal.ε (TauCeti.FiniteHopfModuleCat.ofFDRep k G)).hom.hom
      ((θ.asIso.hom.hom.app (𝟙_ (TauCeti.FiniteHopfModuleCat k k[G]))).hom t1) :=
    congrArg (fun φ => φ.hom t1) (θ.asIso.hom.hom.naturality
      (Functor.LaxMonoidal.ε (TauCeti.FiniteHopfModuleCat.ofFDRep k G)))
  rw [h2, TauCeti.FiniteHopfModuleCat.ofFDRep_ε_hom_hom] at hnat
  have ht1 : (TauCeti.FiniteHopfModuleCat.ofFDRepUnitEquiv (k := k) (G := G)).toLinearMap t1 =
      (FDRep.ofFDRepLinearEquiv (𝟙_ (FDRep k G))).symm (1 : k) := by
    simp [t1, TauCeti.FiniteHopfModuleCat.ofFDRepUnitEquiv_apply]
  rw [ofFDRepModIso_conj_apply (𝟙_ (FDRep k G)), ← ht1, hnat, ht1, LinearEquiv.apply_symm_apply]

private theorem hopfAutToFDRepAut_tensor {k : Type u} {G : Type v} [Field k] [Group G]
    (θ : CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
      (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])))
    (V W : FDRep k G) (v : V) (w : W) :
    ((ofFDRepModIso (V ⊗ W)).inv ≫
        θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj (V ⊗ W)) ≫
        (ofFDRepModIso (V ⊗ W)).hom).hom (v ⊗ₜ[k] w) =
      (((ofFDRepModIso V).inv ≫
          θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
          (ofFDRepModIso V).hom).hom v) ⊗ₜ[k]
      (((ofFDRepModIso W).inv ≫
          θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj W) ≫
          (ofFDRepModIso W).hom).hom w) := by
  let FV := (TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V
  let FW := (TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj W
  let FVW := (TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj (V ⊗ W)
  let θV : FV →ₗ[k] FV := (θ.asIso.hom.hom.app FV).hom
  let θW : FW →ₗ[k] FW := (θ.asIso.hom.hom.app FW).hom
  let θVW : FVW →ₗ[k] FVW := (θ.asIso.hom.hom.app FVW).hom
  let θVtW : (FV ⊗ FW : TauCeti.FiniteHopfModuleCat k k[G]) →ₗ[k]
      (FV ⊗ FW : TauCeti.FiniteHopfModuleCat k k[G]) := (θ.asIso.hom.hom.app (FV ⊗ FW)).hom
  let v' : FV := (FDRep.ofFDRepLinearEquiv V).symm v
  let w' : FW := (FDRep.ofFDRepLinearEquiv W).symm w
  have hten := congrArg (fun φ => φ.hom (v' ⊗ₜ[k] w')) (θ.asIso.hom.isMonoidal.tensor FV FW)
  rw [finiteHopfForget_μ] at hten
  have hten' : θVtW (TauCeti.BialgebraModule.tmul k k[G] v' w') =
      TauCeti.BialgebraModule.tmul k k[G] (θV v') (θW w') := by
    have h1 : θVtW ((TauCeti.BialgebraModule.tensorEquiv k k[G] FV FW).symm (v' ⊗ₜ[k] w')) =
        (TauCeti.BialgebraModule.tensorEquiv k k[G] FV FW).symm
          ((TensorProduct.map θV θW) (v' ⊗ₜ[k] w')) := hten
    rw [TensorProduct.map_tmul, TauCeti.BialgebraModule.tensorEquiv_symm_tmul,
      TauCeti.BialgebraModule.tensorEquiv_symm_tmul] at h1
    exact h1
  have hnat : θVW (FDRep.ofFDRepTensorEquiv V W (TauCeti.BialgebraModule.tmul k k[G] v' w')) =
      FDRep.ofFDRepTensorEquiv V W (θVtW (TauCeti.BialgebraModule.tmul k k[G] v' w')) := by
    have h : θVW ((Functor.LaxMonoidal.μ (TauCeti.FiniteHopfModuleCat.ofFDRep k G) V W).hom.hom
          (TauCeti.BialgebraModule.tmul k k[G] v' w')) =
        (Functor.LaxMonoidal.μ (TauCeti.FiniteHopfModuleCat.ofFDRep k G) V W).hom.hom
          (θVtW (TauCeti.BialgebraModule.tmul k k[G] v' w')) :=
      congrArg (fun φ => φ.hom (TauCeti.BialgebraModule.tmul k k[G] v' w'))
        (θ.asIso.hom.hom.naturality
          (Functor.LaxMonoidal.μ (TauCeti.FiniteHopfModuleCat.ofFDRep k G) V W))
    rw [FDRep.ofFDRep_μ_hom_hom] at h
    exact h
  have harg : (FDRep.ofFDRepLinearEquiv (V ⊗ W)).symm (v ⊗ₜ[k] w) =
      FDRep.ofFDRepTensorEquiv V W (TauCeti.BialgebraModule.tmul k k[G] v' w') := by
    apply (FDRep.ofFDRepLinearEquiv (V ⊗ W)).injective
    rw [LinearEquiv.apply_symm_apply, FDRep.ofFDRepLinearEquiv_ofFDRepTensorEquiv_tmul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hL : ((ofFDRepModIso (V ⊗ W)).inv ≫ θ.asIso.hom.hom.app FVW ≫
      (ofFDRepModIso (V ⊗ W)).hom).hom (v ⊗ₜ[k] w) =
      FDRep.ofFDRepLinearEquiv (V ⊗ W) (θVW ((FDRep.ofFDRepLinearEquiv (V ⊗ W)).symm (v ⊗ₜ[k] w)))
        :=
    ofFDRepModIso_conj_apply (V ⊗ W) (θ.asIso.hom.hom.app FVW) (v ⊗ₜ[k] w)
  have hV : ((ofFDRepModIso V).inv ≫ θ.asIso.hom.hom.app FV ≫ (ofFDRepModIso V).hom).hom v =
      FDRep.ofFDRepLinearEquiv V (θV v') :=
    ofFDRepModIso_conj_apply V (θ.asIso.hom.hom.app FV) v
  have hW : ((ofFDRepModIso W).inv ≫ θ.asIso.hom.hom.app FW ≫ (ofFDRepModIso W).hom).hom w =
      FDRep.ofFDRepLinearEquiv W (θW w') :=
    ofFDRepModIso_conj_apply W (θ.asIso.hom.hom.app FW) w
  rw [hL, hV, hW, harg, hnat, hten', FDRep.ofFDRepLinearEquiv_ofFDRepTensorEquiv_tmul]

private noncomputable def hopfAutToFDRepAut {k : Type u} {G : Type v} [Field k] [Group G] :
    CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])) →*
      CategoryTheory.Aut (CategoryTheory.LaxMonoidalFunctor.of
        (forget₂ (FDRep k G) (FGModuleCat k))) where
  toFun θ :=
    Aut.of (LaxMonoidalFunctor.isoOfComponents
      (fun V =>
        { hom := ObjectProperty.homMk ((ofFDRepModIso V).inv ≫
            θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
            (ofFDRepModIso V).hom)
          inv := ObjectProperty.homMk ((ofFDRepModIso V).inv ≫
            θ.asIso.inv.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
            (ofFDRepModIso V).hom)
          hom_inv_id := by
            apply ObjectProperty.hom_ext
            have h : θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
                θ.asIso.inv.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) = 𝟙 _ :=
              congrArg (fun τ => τ.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V))
                θ.asIso.hom_inv_id
            change ((ofFDRepModIso V).inv ≫ θ.asIso.hom.hom.app _ ≫ (ofFDRepModIso V).hom) ≫
                ((ofFDRepModIso V).inv ≫ θ.asIso.inv.hom.app _ ≫ (ofFDRepModIso V).hom) = 𝟙 _
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc (θ.asIso.hom.hom.app _), h, Category.id_comp, Iso.inv_hom_id]
          inv_hom_id := by
            apply ObjectProperty.hom_ext
            have h : θ.asIso.inv.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
                θ.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) = 𝟙 _ :=
              congrArg (fun τ => τ.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V))
                θ.asIso.inv_hom_id
            change ((ofFDRepModIso V).inv ≫ θ.asIso.inv.hom.app _ ≫ (ofFDRepModIso V).hom) ≫
                ((ofFDRepModIso V).inv ≫ θ.asIso.hom.hom.app _ ≫ (ofFDRepModIso V).hom) = 𝟙 _
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc (θ.asIso.inv.hom.app _), h, Category.id_comp, Iso.inv_hom_id] })
      (fun {V W} f => by
        apply ObjectProperty.hom_ext
        have hnat := θ.asIso.hom.hom.naturality ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).map f)
        have hiso : (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).map
              ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).map f) ≫ (ofFDRepModIso W).hom =
            (ofFDRepModIso V).hom ≫ f.hom.hom :=
          (TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso k G).hom.naturality f
        have hinv : f.hom.hom ≫ (ofFDRepModIso W).inv = (ofFDRepModIso V).inv ≫
            (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).map
              ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).map f) :=
          (TauCeti.FiniteHopfModuleCat.ofFDRepCompForgetIso k G).inv.naturality f
        change f.hom.hom ≫ (ofFDRepModIso W).inv ≫ θ.asIso.hom.hom.app _ ≫ (ofFDRepModIso W).hom =
          ((ofFDRepModIso V).inv ≫ θ.asIso.hom.hom.app _ ≫ (ofFDRepModIso V).hom) ≫ f.hom.hom
        rw [← Category.assoc f.hom.hom, hinv, Category.assoc (ofFDRepModIso V).inv,
          ← Category.assoc ((LaxMonoidalFunctor.of _).map _), hnat, Category.assoc, hiso]
        simp only [Category.assoc])
      (by
        change Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k)) ≫ _ =
          Functor.LaxMonoidal.ε (forget₂ (FDRep k G) (FGModuleCat k))
        rw [FDRep.forget₂_fgModuleCat_ε]
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext
        exact hopfAutToFDRepAut_unit θ)
      (fun V W => by
        change Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k)) V W ≫ _ =
          _ ≫ Functor.LaxMonoidal.μ (forget₂ (FDRep k G) (FGModuleCat k)) V W
        rw [FDRep.forget₂_fgModuleCat_μ]
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply TensorProduct.ext'
        exact hopfAutToFDRepAut_tensor θ V W))
  map_one' := by
    apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext
    funext V; apply ObjectProperty.hom_ext
    change (ofFDRepModIso V).inv ≫ 𝟙 _ ≫ (ofFDRepModIso V).hom = 𝟙 _
    rw [Category.id_comp, Iso.inv_hom_id]
  map_mul' θ₁ θ₂ := by
    apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext
    funext V; apply ObjectProperty.hom_ext
    change (ofFDRepModIso V).inv ≫
        (θ₂.asIso.hom.hom.app _ ≫ θ₁.asIso.hom.hom.app _) ≫ (ofFDRepModIso V).hom =
      ((ofFDRepModIso V).inv ≫ θ₂.asIso.hom.hom.app _ ≫ (ofFDRepModIso V).hom) ≫
        ((ofFDRepModIso V).inv ≫ θ₁.asIso.hom.hom.app _ ≫ (ofFDRepModIso V).hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem hopfAutToFDRepAut_injective {k : Type u} {G : Type v} [Field k] [Group G] :
    Function.Injective (hopfAutToFDRepAut (k := k) (G := G)) := by
  intro θ₁ θ₂ h
  apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext; apply NatTrans.ext; funext M
  let V := (TauCeti.FiniteHopfModuleCat.toFDRep k G).obj M
  let eIso := (LaxMonoidalFunctor.of (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])).mapIso
    (TauCeti.FiniteHopfModuleCat.fdRepCounitIso M)
  have hnat₁ : eIso.hom ≫ θ₁.asIso.hom.hom.app M =
      θ₁.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫ eIso.hom :=
    θ₁.asIso.hom.hom.naturality (TauCeti.FiniteHopfModuleCat.fdRepCounitIso M).hom
  have hnat₂ : eIso.hom ≫ θ₂.asIso.hom.hom.app M =
      θ₂.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫ eIso.hom :=
    θ₂.asIso.hom.hom.naturality (TauCeti.FiniteHopfModuleCat.fdRepCounitIso M).hom
  have hV : (ofFDRepModIso V).inv ≫
      θ₁.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
      (ofFDRepModIso V).hom =
      (ofFDRepModIso V).inv ≫
      θ₂.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) ≫
      (ofFDRepModIso V).hom :=
    congrArg (fun τ => (τ.asIso.hom.hom.app V).hom) h
  have hV' : θ₁.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) =
      θ₂.asIso.hom.hom.app ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V) :=
    (cancel_mono (ofFDRepModIso V).hom).mp ((cancel_epi (ofFDRepModIso V).inv).mp hV)
  calc θ₁.asIso.hom.hom.app M = eIso.inv ≫ eIso.hom ≫ θ₁.asIso.hom.hom.app M := by
        rw [Iso.inv_hom_id_assoc]
    _ = eIso.inv ≫ θ₁.asIso.hom.hom.app _ ≫ eIso.hom := by rw [hnat₁]
    _ = eIso.inv ≫ θ₂.asIso.hom.hom.app _ ≫ eIso.hom := by rw [hV']
    _ = eIso.inv ≫ eIso.hom ≫ θ₂.asIso.hom.hom.app M := by rw [← hnat₂]
    _ = θ₂.asIso.hom.hom.app M := by rw [Iso.inv_hom_id_assoc]

private theorem hopfAutToFDRepAut_comp_tannakianHopfEvalHom {k : Type u} {G : Type v}
    [Field k] [Group G] (g : G) :
    hopfAutToFDRepAut (tannakianHopfEvalHom k G g) = tannakianEvalHom k G g := by
  apply Aut.ext; ext V v
  let v' : V := v
  change ((ofFDRepModIso V).inv ≫
      ((tannakianHopfEvalHom k G g).asIso.hom.hom.app
        ((TauCeti.FiniteHopfModuleCat.ofFDRep k G).obj V)) ≫
      (ofFDRepModIso V).hom).hom v' = V.ρ g v'
  rw [ofFDRepModIso_conj_apply V, tannakianHopfEvalHom_apply_app_apply,
    FDRep.ofFDRepLinearEquiv_single_smul, LinearEquiv.apply_symm_apply]

/-- **Tannakian reconstruction for finite-dimensional `k[G]`-Hopf modules.**
For independent universes `k : Type u` and `G : Type v`, where `k` is a field and `G` is a
finite group, `tannakianHopfEvalHom k G` is bijective. -/
theorem tannakianHopfModuleAut_recovery (k : Type u) (G : Type v)
    [Field k] [Group G] [Finite G] :
    Function.Bijective (tannakianHopfEvalHom k G) := by
  have hbij := tannakianAutTensor_finiteGroup_recovery k G
  refine ⟨fun g₁ g₂ hg => hbij.1 (by rw [← hopfAutToFDRepAut_comp_tannakianHopfEvalHom,
      ← hopfAutToFDRepAut_comp_tannakianHopfEvalHom, hg]), fun θ => ?_⟩
  obtain ⟨g, hg⟩ := hbij.2 (hopfAutToFDRepAut θ)
  exact ⟨g, hopfAutToFDRepAut_injective (by rw [hopfAutToFDRepAut_comp_tannakianHopfEvalHom, hg])⟩

/-- The canonical Tannakian group isomorphism
`G ≃* Aut^⊗(TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])`. -/
noncomputable def tannakianHopfModuleAutEquiv (k : Type u) (G : Type v)
    [Field k] [Group G] [Finite G] :
    G ≃* CategoryTheory.Aut
      (CategoryTheory.LaxMonoidalFunctor.of
        (TauCeti.FiniteHopfModuleCat.forgetToModule k k[G])) :=
  MulEquiv.ofBijective (tannakianHopfEvalHom k G) (tannakianHopfModuleAut_recovery k G)

/-- Evaluation of `tannakianHopfModuleAutEquiv` agrees with `tannakianHopfEvalHom`. -/
@[simp, grind =]
theorem tannakianHopfModuleAutEquiv_apply {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] (g : G) :
    tannakianHopfModuleAutEquiv k G g = tannakianHopfEvalHom k G g := by rfl
end TannakianRecovery

/-! ## Section 4: Nontrivial Positive and Negative Witnesses -/

section NonVacuityWitnesses

/-- The partition `(2)` of `2`. -/
def partitionTwo : (2 : ℕ).Partition :=
  { parts := {2}, parts_pos := by simp, parts_sum := by simp }

/-- The partition `(1, 1)` of `2`. -/
def partitionOneOne : (2 : ℕ).Partition :=
  { parts := {1, 1}, parts_pos := by simp, parts_sum := by simp }

/-- Positive Schur–Weyl witness for `V = Fin 2 → ℚ` and `d = 2`: `(dim V)^2 = 4`, both
partitions `(2)` and `(1, 1)` survive with `parts.card ≤ 2`, and the double centralizer theorem
holds nontrivially. -/
theorem schurWeyl_witness_fin2_deg2 :
    Module.finrank ℚ (Fin 2 → ℚ) ^ 2 = 4 ∧
      (Subalgebra.centralizer ℚ (Set.range (glTensorPowerRep ℚ (Fin 2 → ℚ) 2).asAlgebraHom) =
        (permPiTensorAction ℚ (Fin 2 → ℚ) 2).asAlgebraHom.range) ∧
      Nontrivial
        (TauCeti.weylModuleOfShape ℚ 2 (YoungDiagram.ofPartition partitionTwo)).toSubmodule ∧
      Nontrivial
        (TauCeti.weylModuleOfShape ℚ 2
          (YoungDiagram.ofPartition partitionOneOne)).toSubmodule :=
  ⟨by simp, (schurWeyl_symmetricGL_doubleCentralizer ℚ (Fin 2 → ℚ) 2).1,
    nontrivial_weylModule_of_parts_card_le ℚ 2 2 (μ := partitionTwo) (by decide),
    nontrivial_weylModule_of_parts_card_le ℚ 2 2 (μ := partitionOneOne) (by decide)⟩

/-- Negative Schur–Weyl vanishing witness: for `n = 1 < 2`, the Weyl module of `(1, 1)` vanishes. -/
theorem schurWeyl_vanishing_witness_fin1_part11 :
    TauCeti.weylModuleOfShape ℚ 1 (YoungDiagram.ofPartition partitionOneOne) = ⊥ := by
  rw [TauCeti.weylModuleOfShape_eq_bot_iff, YoungDiagram.colLen_zero_ofPartition]; decide

/-- The hook partition `(2, 1)` of `3`. -/
def partitionTwoOne : (3 : ℕ).Partition :=
  { parts := {2, 1}, parts_pos := by simp, parts_sum := by simp }

/-- The row partition `(3)` of `3`. -/
def partitionThree : (3 : ℕ).Partition :=
  { parts := {3}, parts_pos := by simp, parts_sum := by simp }

private theorem prod_hookLength_partitionTwoOne :
    ∏ c ∈ (YoungDiagram.ofPartition partitionTwoOne).cells,
      (YoungDiagram.ofPartition partitionTwoOne).hookLength c = 3 := by
  let D := YoungDiagram.ofPartition partitionTwoOne
  have hsort : partitionTwoOne.parts.sort (· ≥ ·) = [2, 1] := by
    have hperm : (partitionTwoOne.parts.sort (· ≥ ·)).Perm [2, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq partitionTwoOne.parts (· ≥ ·))
    have hpair : (partitionTwoOne.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Multiset.pairwise_sort _ _
    have hlen : (partitionTwoOne.parts.sort (· ≥ ·)).length = 2 := hperm.length_eq
    match hl : partitionTwoOne.parts.sort (· ≥ ·), hperm, hpair, hlen with
    | [a, b], hp, hpw, _ =>
      have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
      have ha : a ∈ ([2, 1] : List ℕ) := hp.mem_iff.mp (by simp)
      have hb : b ∈ ([2, 1] : List ℕ) := hp.mem_iff.mp (by simp)
      have hsum : a + b = 3 := by simpa using hp.sum_eq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
  have hrow : ∀ i, D.rowLen i = ([2, 1] : List ℕ).getD i 0 := fun i => by
    rw [YoungDiagram.rowLen_ofPartition, hsort]
  have hcells : D.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases i with _ | _ | i
    · simp; omega
    · simp
    · simp
  have hrow0 : D.rowLen 0 = 2 := by rw [hrow]; rfl
  have hrow1 : D.rowLen 1 = 1 := by rw [hrow]; rfl
  have hcol0 : D.colLen 0 = 2 := by rw [YoungDiagram.colLen_zero_ofPartition]; decide
  have hcol1 : D.colLen 1 = 1 := by
    have hle : 0 < D.colLen 1 :=
      YoungDiagram.mem_iff_lt_colLen.mp (by rw [← YoungDiagram.mem_cells, hcells]; simp)
    have hlt : ¬ (1 < D.colLen 1) := fun hc =>
      (show (1, 1) ∉ D by rw [← YoungDiagram.mem_cells, hcells]; simp)
        (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  change ∏ c ∈ D.cells, D.hookLength c = 3
  rw [hcells, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hrow0, hrow1, hcol0, hcol1]; decide

/-- Nontrivial Young symmetrizer witness on `(2, 1)` and `(3)` in `S_3`: the normalized
symmetrizers are nonzero idempotents and generate simple `ℚ[S_3]`-modules of dimensions `2` and
`1` respectively. -/
theorem youngSymmetrizer_witness_S3 :
    let D21 := YoungDiagram.ofPartition partitionTwoOne
    let D3 := YoungDiagram.ofPartition partitionThree
    let t21 := (TauCeti.StandardYoungTableau.rowSuperstandard D21).toTableau
    let t3 := (TauCeti.StandardYoungTableau.rowSuperstandard D3).toTableau
    IsIdempotentElem (youngSymmetrizerNormalized ℚ t21) ∧
      youngSymmetrizerNormalized ℚ t21 ≠ 0 ∧
      IsIdempotentElem (youngSymmetrizerNormalized ℚ t3) ∧
      youngSymmetrizerNormalized ℚ t3 ≠ 0 ∧
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) partitionTwoOne) = 2 ∧
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) partitionThree) = 1 := by
  intro D21 D3 t21 t3
  refine ⟨isIdempotentElem_youngSymmetrizerNormalized ℚ t21,
    youngSymmetrizerNormalized_ne_zero ℚ t21, isIdempotentElem_youngSymmetrizerNormalized ℚ t3,
    youngSymmetrizerNormalized_ne_zero ℚ t3, ?_, ?_⟩
  · rw [TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength,
      prod_hookLength_partitionTwoOne]; decide
  · rw [TauCeti.finrank_spechtModule_eq_factorial_div_prod_hookLength,
      YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one
        (by rw [YoungDiagram.colLen_zero_ofPartition]; decide), YoungDiagram.card_ofPartition]
    decide

/-- Nontrivial non-abelian Tannakian recovery witness for `S_3` and abelian cross-universe
witness for `ULift.{1} (Multiplicative (ZMod 2))` over `ℚ`. -/
theorem tannakian_witness_S3_and_ZMod2 :
    Function.Bijective (tannakianEvalHom ℚ (Equiv.Perm (Fin 3))) ∧
      Function.Bijective (tannakianHopfEvalHom ℚ (Equiv.Perm (Fin 3))) ∧
      Function.Bijective (tannakianEvalHom ℚ (ULift.{1} (Multiplicative (ZMod 2)))) :=
  ⟨tannakianAutTensor_finiteGroup_recovery ℚ (Equiv.Perm (Fin 3)),
    tannakianHopfModuleAut_recovery ℚ (Equiv.Perm (Fin 3)),
    tannakianAutTensor_finiteGroup_recovery ℚ (ULift.{1} (Multiplicative (ZMod 2)))⟩
end NonVacuityWitnesses
end RepresentationTheory.JacquetGreenSchurWeyl
