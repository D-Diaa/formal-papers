/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Induced
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.SymmetricPower

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import PaperLib.RepresentationTheory.RepresentationRing.LambdaRing
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Permutation Plethysm Decompositions, Direct-Sum Plethysms, and Poincaré Duality

This module develops characteristic-free and modular plethysm decompositions for exterior,
symmetric, and divided powers of representations, together with self-duality of permutation modules
and Poincaré duality for exterior powers of regular representations of finite `p`-groups. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Direct-sum decompositions of exterior and symmetric powers**:
   - `PaperLib.Rep.exteriorPowerBiprodIso`:
     `⋀^d(A ⊞ B) ≅ ⨁_{a=0}^d ⋀^a(A) ⊗ ⋀^{d-a}(B)`.
   - `PaperLib.Representation.symmetricPowerProdEquiv`, `PaperLib.Rep.symmetricPowerBiprodIso`:
     `S^d(A ⊞ B) ≅ ⨁_{a=0}^d S^a(A) ⊗ S^{d-a}(B)`.

2. **Self-duality of permutation and induced-trivial representations**:
   - `PaperLib.Rep.ofMulAction_dual_iso`, `PaperLib.Rep.ind_trivial_dual_iso`:
     `k[X]^* ≅ k[X]` for any finite `G`-set `X`, and `(Ind_H^G k)^* ≅ Ind_H^G k` over any
     commutative ring `k`.

3. **Modular orbit decompositions of exterior, dual symmetric, and divided powers**:
   - `PaperLib.Rep.exteriorPower_ofMulAction_pGroup_decomp`: for a finite `p`-group `G` over a
     field `k` of characteristic `p`, `⋀^d(k[X])` decomposes into induced trivial representations
     from stabilizers of `d`-element subsets of `X`.
   - `PaperLib.Rep.exteriorPower_leftRegular_decomp`: `⋀^d(k[G])` decomposes into induced trivial
     representations from subgroups `H_j ≤ G` with `1 ≤ |H_j|` and `|H_j| ∣ d`.
   - `PaperLib.Rep.symmetricPower_dual_pi_leftRegular_decomp` and
     `PaperLib.Rep.dividedPower_pi_leftRegular_decomp`: `(S^d((k[G])^r))^*` and `D^d((k[G])^r)`
     decompose over any commutative ring `k` into induced trivial representations from subgroups
     `H_j ≤ G` with `1 ≤ |H_j| ≤ d` when `1 ≤ d`.

4. **Poincaré duality on exterior powers of regular representations of `p`-groups**:
   - `PaperLib.Rep.exteriorPower_leftRegular_dual_iso`: for a finite `p`-group `G` in
     characteristic `p` and `b ≤ |G|`, `⋀^b(k[G]) ≅ (⋀^{|G|-b}(k[G]))^*`.

## Main definitions

* `PaperLib.Representation.symmetricPowerProdEquiv`: equivariant Cauchy decomposition of
  symmetric powers of a product representation `S^d(ρ₁ × ρ₂)`.
* `PaperLib.Rep.exteriorPowerBiprodIso`, `PaperLib.Rep.symmetricPowerBiprodIso`: categorical
  biproduct decompositions of exterior and symmetric powers in `Rep k G`.

## Main results

* `PaperLib.Representation.symmetricPowerProdEquiv_symm_lof_tprod`: explicit evaluation of the
  inverse Cauchy isomorphism on pure symmetric tensors.
* `PaperLib.Rep.ofMulAction_dual_iso`, `PaperLib.Rep.ind_trivial_dual_iso`: self-duality of finite
  permutation representations and finite-group induced trivial representations.
* `PaperLib.Rep.exteriorPower_ofMulAction_pGroup_decomp`,
  `PaperLib.Rep.exteriorPower_leftRegular_decomp`,
  `PaperLib.Rep.symmetricPower_dual_pi_leftRegular_decomp`,
  `PaperLib.Rep.dividedPower_pi_leftRegular_decomp`: orbit decompositions into induced trivial
  representations.
* `PaperLib.Rep.exteriorPower_leftRegular_dual_iso`,
  `PaperLib.Rep.exteriorPower_leftRegular_dual_iso_zmod_two`,
  `PaperLib.Rep.ind_trivial_dual_iso_zmod_two`: Poincaré duality for exterior powers of regular
  representations of finite `p`-groups and characteristic-2 specializations.

## References

* D. J. Benson, *Representations and Cohomology*, Vol. I: *Basic Representation Theory of Finite
  Groups and Associative Algebras*, Cambridge Studies in Advanced Mathematics, vol. 30, Cambridge
  University Press, 1991, `doi:10.1017/cbo9780511623615`.
* I. Hughes and G. Kemper, *Symmetric powers of modular representations, Hilbert series and degree
  bounds*, Communications in Algebra 28 (2000), 2059–2088, `doi:10.1080/00927870008826944`.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics,
  vol. 149, Cambridge University Press, 2003, `doi:10.1017/cbo9780511546556`.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, vol. 129, Springer, 2004, `doi:10.1007/978-1-4612-0979-9`.

## Tags

modular representation theory, permutation representation, plethysm, exterior power, symmetric
power, divided power, Poincaré duality
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DirectSum MonoidAlgebra TensorProduct

namespace PaperLib

universe u v w w₁ w₂

/-! ### 1. Direct-Sum Decompositions for Symmetric Powers -/

namespace Representation

section SymmetricProd

variable {R : Type} {G : Type v} {M₁ : Type w₁} {M₂ : Type w₂}
  [CommRing R] [Monoid G] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

private noncomputable def symProj (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    SymmetricAlgebra R M →ₗ[R] TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n :=
  DirectSum.component R ℕ (fun i ↦ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i) n ∘ₗ
    (DirectSum.decomposeLinearEquiv
      (fun i ↦ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i)).toLinearMap

private lemma symProj_apply {M : Type*} [AddCommGroup M] [Module R M]
    (i : ℕ) (x : SymmetricAlgebra R M) :
    symProj (R := R) M i x =
      DirectSum.decompose (fun j ↦ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M j) x i := rfl

private lemma coe_symProj_of_mem {M : Type*} [AddCommGroup M] [Module R M]
    {i p : ℕ} {x : SymmetricAlgebra R M}
    (hx : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p) :
    (symProj (R := R) M i x : SymmetricAlgebra R M) = if p = i then x else 0 := by
  rw [symProj_apply]
  split_ifs with hpi
  · subst hpi; exact DirectSum.decompose_of_mem_same _ hx
  · exact DirectSum.decompose_of_mem_ne _ hx hpi

private lemma symProj_coe {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ) (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p) :
    symProj (R := R) M p x.1 = x :=
  Subtype.ext ((coe_symProj_of_mem x.2).trans (by simp))

private lemma toSymmetricAlgebra_map {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) (x : Sym[R]^n M) :
    TauCeti.SymmetricPower.toSymmetricAlgebra R N n (SymmetricPower.map f x) =
      SymmetricAlgebra.map R f (TauCeti.SymmetricPower.toSymmetricAlgebra R M n x) := by
  have h : (TauCeti.SymmetricPower.toSymmetricAlgebra R N n).comp (SymmetricPower.map f) =
      (SymmetricAlgebra.map R f).toLinearMap.comp
        (TauCeti.SymmetricPower.toSymmetricAlgebra R M n) :=
    SymmetricPower.ext fun m ↦ by
      simp only [LinearMap.comp_apply, SymmetricPower.map_tprod,
        TauCeti.SymmetricPower.toSymmetricAlgebra_tprod, AlgHom.toLinearMap_apply, map_prod,
        SymmetricAlgebra.map_apply_ι]
  exact LinearMap.congr_fun h x

private noncomputable def symMulComp {d : ℕ} (a : Fin (d + 1)) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₁ a.1 ⊗[R]
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₂ (d - a.1) →ₗ[R]
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (M₁ × M₂) d :=
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun q ↦ ⟨(SymmetricAlgebra.prodEquiv R M₁ M₂).symm (p.1 ⊗ₜ q.1), by
            rw [SymmetricAlgebra.prodEquiv_symm_tmul]
            have hp := TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
              (LinearMap.inl R M₁ M₂) p.2
            have hq := TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
              (LinearMap.inr R M₁ M₂) q.2
            have hmul := SetLike.mul_mem_graded hp hq
            rwa [show a.1 + (d - a.1) = d by omega] at hmul⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [TensorProduct.tmul_add, map_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [TensorProduct.tmul_smul, map_smul]) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
        Subtype.ext (by simp [TensorProduct.add_tmul, map_add])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦
        Subtype.ext (by simp [map_smul]) }

private lemma coe_symMulComp_tmul {d : ℕ} (a : Fin (d + 1))
    (p : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₁ a.1)
    (q : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₂ (d - a.1)) :
    (symMulComp (R := R) (M₁ := M₁) (M₂ := M₂) a (p ⊗ₜ q) : SymmetricAlgebra R (M₁ × M₂)) =
      (SymmetricAlgebra.prodEquiv R M₁ M₂).symm (p.1 ⊗ₜ q.1) := rfl

private lemma sum_coe_symMulComp_map_proj (d : ℕ)
    (y : SymmetricAlgebra R M₁ ⊗[R] SymmetricAlgebra R M₂) :
    ∑ a : Fin (d + 1), (symMulComp (R := R) (M₁ := M₁) (M₂ := M₂) a
        (TensorProduct.map (symProj (R := R) M₁ a.1) (symProj (R := R) M₂ (d - a.1)) y) :
          SymmetricAlgebra R (M₁ × M₂)) =
      symProj (R := R) (M₁ × M₂) d ((SymmetricAlgebra.prodEquiv R M₁ M₂).symm y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, hx, hy]
  | tmul p q =>
    induction p using
        DirectSum.Decomposition.inductionOn (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₁)
        with
    | zero => simp
    | add p p' hp hp' =>
      simp only [TensorProduct.add_tmul, map_add, Submodule.coe_add, Finset.sum_add_distrib,
        hp, hp']
    | @homogeneous i p =>
      induction q using
          DirectSum.Decomposition.inductionOn (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₂)
          with
      | zero => simp
      | add q q' hq hq' =>
        simp only [TensorProduct.tmul_add, map_add, Submodule.coe_add, Finset.sum_add_distrib,
          hq, hq']
      | @homogeneous j q =>
        have hpq : (SymmetricAlgebra.prodEquiv R M₁ M₂).symm (p.1 ⊗ₜ q.1) ∈
            TauCeti.SymmetricAlgebra.homogeneousSubmodule R (M₁ × M₂) (i + j) := by
          rw [SymmetricAlgebra.prodEquiv_symm_tmul]
          exact SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _ p.2)
            (TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _ q.2)
        simp only [TensorProduct.map_tmul, coe_symMulComp_tmul, coe_symProj_of_mem p.2,
          coe_symProj_of_mem q.2]
        rw [coe_symProj_of_mem hpq]
        by_cases hij : i + j = d
        · rw [ite_eq_left hij, Finset.sum_eq_single ⟨i, by omega⟩]
          · simp [show j = d - i by omega]
          · rintro a - hne
            have hia : i ≠ a.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [hia]
          · simp
        · rw [ite_eq_right hij]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases ha : i = a.1
          · have hja : j ≠ d - a.1 := by omega
            simp [hja]
          · simp [ha]

private noncomputable def symmetricPowerProdLinearEquiv (d : ℕ) :
    Sym[R]^d (M₁ × M₂) ≃ₗ[R]
      ⨁ a : Fin (d + 1), Sym[R]^a.1 M₁ ⊗[R] Sym[R]^(d - a.1) M₂ := by
  let H₁ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₁
  let H₂ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₂
  let H₁₂ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (M₁ × M₂)
  let eProd := SymmetricAlgebra.prodEquiv R M₁ M₂
  let invHom : (⨁ a : Fin (d + 1), H₁ a.1 ⊗[R] H₂ (d - a.1)) →ₗ[R] H₁₂ d :=
    DirectSum.toModule R (Fin (d + 1)) _ (fun a ↦ symMulComp (R := R) (M₁ := M₁) (M₂ := M₂) a)
  let toComp (a : Fin (d + 1)) : H₁₂ d →ₗ[R] H₁ a.1 ⊗[R] H₂ (d - a.1) :=
    TensorProduct.map (symProj (R := R) M₁ a.1) (symProj (R := R) M₂ (d - a.1)) ∘ₗ
      eProd.toLinearMap ∘ₗ (H₁₂ d).subtype
  let toHom : H₁₂ d →ₗ[R] (⨁ a : Fin (d + 1), H₁ a.1 ⊗[R] H₂ (d - a.1)) :=
    ∑ a : Fin (d + 1),
      DirectSum.lof R (Fin (d + 1)) (fun a ↦ H₁ a.1 ⊗[R] H₂ (d - a.1)) a ∘ₗ toComp a
  have hright : invHom.comp toHom = LinearMap.id := LinearMap.ext fun x ↦ by
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toHom, LinearMap.sum_apply,
      map_sum, invHom, DirectSum.toModule_lof, Submodule.coe_sum, toComp]
    simpa [eProd, eProd.symm_apply_apply, symProj_coe] using
      sum_coe_symMulComp_map_proj (R := R) (M₁ := M₁) (M₂ := M₂) d (eProd x.1)
  have hleft : toHom.comp invHom = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun a ↦ TensorProduct.ext' fun p q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invHom, DirectSum.toModule_lof, toHom,
      LinearMap.sum_apply]
    have hproj : ∀ b : Fin (d + 1),
        toComp b (symMulComp (R := R) (M₁ := M₁) (M₂ := M₂) a (p ⊗ₜ q)) =
          if h : b = a then h ▸ (p ⊗ₜ q) else 0 := fun b ↦ by
      simp only [toComp, LinearMap.comp_apply, Submodule.coe_subtype, coe_symMulComp_tmul,
        AlgEquiv.toLinearMap_apply, eProd, AlgEquiv.apply_symm_apply, TensorProduct.map_tmul]
      split_ifs with h
      · subst h
        rw [symProj_coe b.1 p, symProj_coe (d - b.1) q]
      · have hne : a.1 ≠ b.1 := fun heq ↦ h (Fin.ext heq.symm)
        have h0 : symProj (R := R) M₁ b.1 p.1 = 0 :=
          Subtype.ext (by simpa [hne] using coe_symProj_of_mem (i := b.1) p.2)
        rw [h0, TensorProduct.zero_tmul]
    rw [Finset.sum_eq_single a]
    · simp [hproj]
    · intro b _ hba; simp [hproj b, hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  let eH : H₁₂ d ≃ₗ[R] ⨁ a : Fin (d + 1), H₁ a.1 ⊗[R] H₂ (d - a.1) :=
    LinearEquiv.ofLinearMap toHom invHom hleft hright
  let eTop : Sym[R]^d (M₁ × M₂) ≃ₗ[R] H₁₂ d := TauCeti.SymmetricPower.equivHomogeneous d
  let eSum : (⨁ a : Fin (d + 1), Sym[R]^a.1 M₁ ⊗[R] Sym[R]^(d - a.1) M₂) ≃ₗ[R]
      (⨁ a : Fin (d + 1), H₁ a.1 ⊗[R] H₂ (d - a.1)) :=
    DirectSum.congrLinearEquiv fun a : Fin (d + 1) ↦ TensorProduct.congr
      (TauCeti.SymmetricPower.equivHomogeneous a.1)
      (TauCeti.SymmetricPower.equivHomogeneous (d - a.1))
  exact (eTop.trans eH).trans eSum.symm

private lemma toSymmetricAlgebra_symmetricPowerProdLinearEquiv_symm_lof (d : ℕ) (a : Fin (d + 1))
    (u' : SymmetricPower R (Fin a.1) M₁) (v' : SymmetricPower R (Fin (d - a.1)) M₂) :
    TauCeti.SymmetricPower.toSymmetricAlgebra R (M₁ × M₂) d
        ((symmetricPowerProdLinearEquiv (R := R) (M₁ := M₁) (M₂ := M₂) d).symm
          (DirectSum.lof R (Fin (d + 1))
            (fun i ↦ Sym[R]^i.1 M₁ ⊗[R] Sym[R]^(d - i.1) M₂) a (u' ⊗ₜ v'))) =
      (SymmetricAlgebra.prodEquiv R M₁ M₂).symm
        (TauCeti.SymmetricPower.toSymmetricAlgebra R M₁ a.1 u' ⊗ₜ
          TauCeti.SymmetricPower.toSymmetricAlgebra R M₂ (d - a.1) v') := by
  rw [← TauCeti.SymmetricPower.coe_equivHomogeneous_apply (R := R) (M := M₁ × M₂) d]
  simp only [symmetricPowerProdLinearEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.symm_ofLinearMap,
    LinearEquiv.coe_ofLinearMap, DirectSum.toModule_lof]
  rw [coe_symMulComp_tmul, TauCeti.SymmetricPower.coe_equivHomogeneous_apply,
    TauCeti.SymmetricPower.coe_equivHomogeneous_apply]

/-- **Symmetric power of a product representation**: for any `G`-representations `ρ₁, ρ₂` over a
commutative ring `R : Type`, `S^d(ρ₁ × ρ₂) ≃ ⨁_{a=0}^d S^a(ρ₁) ⊗ S^{d-a}(ρ₂)`. -/
noncomputable def symmetricPowerProdEquiv (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂) (d : ℕ) :
    ((ρ₁.prod ρ₂).symmetricPower d).Equiv
      (_root_.Representation.directSum fun a : Fin (d + 1) ↦
        (ρ₁.symmetricPower a.1).tprod (ρ₂.symmetricPower (d - a.1))) := by
  let eLin := symmetricPowerProdLinearEquiv (R := R) (M₁ := M₁) (M₂ := M₂) d
  exact (_root_.Representation.Equiv.mk eLin.symm fun g ↦ by
    refine DirectSum.linearMap_ext _ fun a ↦ TensorProduct.ext' fun u v ↦ ?_
    apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective d
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      _root_.Representation.directSum_apply, DirectSum.lmap_lof,
      _root_.Representation.tprod_apply, TensorProduct.map_tmul]
    rw [toSymmetricAlgebra_symmetricPowerProdLinearEquiv_symm_lof,
      _root_.Representation.symmetricPower_apply, _root_.Representation.symmetricPower_apply,
      toSymmetricAlgebra_map, toSymmetricAlgebra_map,
      _root_.Representation.symmetricPower_apply, toSymmetricAlgebra_map,
      toSymmetricAlgebra_symmetricPowerProdLinearEquiv_symm_lof]
    rw [SymmetricAlgebra.prodEquiv_symm_tmul, SymmetricAlgebra.prodEquiv_symm_tmul, map_mul]
    have h1 : SymmetricAlgebra.map R (LinearMap.inl R M₁ M₂)
          (SymmetricAlgebra.map R (ρ₁ g) (TauCeti.SymmetricPower.toSymmetricAlgebra R M₁ a.1 u)) =
        SymmetricAlgebra.map R ((ρ₁.prod ρ₂) g)
          (SymmetricAlgebra.map R (LinearMap.inl R M₁ M₂)
            (TauCeti.SymmetricPower.toSymmetricAlgebra R M₁ a.1 u)) := by
      change (SymmetricAlgebra.map R (LinearMap.inl R M₁ M₂)).comp (SymmetricAlgebra.map R (ρ₁ g)) _
        = (SymmetricAlgebra.map R ((ρ₁.prod ρ₂) g)).comp
            (SymmetricAlgebra.map R (LinearMap.inl R M₁ M₂)) _
      rw [SymmetricAlgebra.map_comp_map, SymmetricAlgebra.map_comp_map]
      congr 2; exact LinearMap.ext fun x ↦ Prod.ext rfl (map_zero (ρ₂ g)).symm
    have h2 : SymmetricAlgebra.map R (LinearMap.inr R M₁ M₂)
          (SymmetricAlgebra.map R (ρ₂ g)
            (TauCeti.SymmetricPower.toSymmetricAlgebra R M₂ (d - a.1) v)) =
        SymmetricAlgebra.map R ((ρ₁.prod ρ₂) g)
          (SymmetricAlgebra.map R (LinearMap.inr R M₁ M₂)
            (TauCeti.SymmetricPower.toSymmetricAlgebra R M₂ (d - a.1) v)) := by
      change (SymmetricAlgebra.map R (LinearMap.inr R M₁ M₂)).comp (SymmetricAlgebra.map R (ρ₂ g)) _
        = (SymmetricAlgebra.map R ((ρ₁.prod ρ₂) g)).comp
            (SymmetricAlgebra.map R (LinearMap.inr R M₁ M₂)) _
      rw [SymmetricAlgebra.map_comp_map, SymmetricAlgebra.map_comp_map]
      congr 2; exact LinearMap.ext fun y ↦ Prod.ext (map_zero (ρ₁ g)).symm rfl
    rw [h1, h2]).symm

/-- Evaluating the inverse of `PaperLib.Representation.symmetricPowerProdEquiv` on a pure
symmetric tensor in summand `a` concatenates the `M₁`- and `M₂`-factors via `inl` and `inr`. -/
@[simp]
theorem symmetricPowerProdEquiv_symm_lof_tprod (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂) (d : ℕ) (a : Fin (d + 1))
    (u : Fin a.1 → M₁) (v : Fin (d - a.1) → M₂) :
    (symmetricPowerProdEquiv ρ₁ ρ₂ d).symm
        (DirectSum.lof R (Fin (d + 1))
          (fun b ↦ Sym[R]^b.1 M₁ ⊗[R] Sym[R]^(d - b.1) M₂) a
          ((⨂ₛ[R] i, u i) ⊗ₜ (⨂ₛ[R] j, v j))) =
      ⨂ₛ[R] k : Fin d,
        Fin.append (fun i ↦ (u i, (0 : M₂))) (fun j ↦ ((0 : M₁), v j))
          (finCongr (show d = a.1 + (d - a.1) by omega) k) := by
  apply TauCeti.SymmetricPower.toSymmetricAlgebra_injective d
  change TauCeti.SymmetricPower.toSymmetricAlgebra R (M₁ × M₂) d
      ((symmetricPowerProdLinearEquiv (R := R) (M₁ := M₁) (M₂ := M₂) d).symm
        (DirectSum.lof R (Fin (d + 1))
          (fun b ↦ Sym[R]^b.1 M₁ ⊗[R] Sym[R]^(d - b.1) M₂) a
          ((⨂ₛ[R] i, u i) ⊗ₜ (⨂ₛ[R] j, v j)))) = _
  rw [toSymmetricAlgebra_symmetricPowerProdLinearEquiv_symm_lof,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod,
    TauCeti.SymmetricPower.toSymmetricAlgebra_tprod,
    SymmetricAlgebra.prodEquiv_symm_tmul, map_prod, map_prod]
  simp only [SymmetricAlgebra.map_apply_ι, LinearMap.inl_apply, LinearMap.inr_apply]
  have heq : ∏ k : Fin d,
        SymmetricAlgebra.ι R (M₁ × M₂)
          (Fin.append (fun i ↦ (u i, (0 : M₂))) (fun j ↦ ((0 : M₁), v j))
            (finCongr (show d = a.1 + (d - a.1) by omega) k)) =
      ∏ k : Fin (a.1 + (d - a.1)),
        SymmetricAlgebra.ι R (M₁ × M₂)
          (Fin.append (fun i ↦ (u i, (0 : M₂))) (fun j ↦ ((0 : M₁), v j)) k) :=
    Fintype.prod_equiv (finCongr (show d = a.1 + (d - a.1) by omega)) _ _ fun _ ↦ rfl
  rw [heq, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

end SymmetricProd

end Representation

/-! ### 2. Categorical Biproduct Plethysms and Permutation Self-Duality -/

namespace Rep

section Biproduct

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private noncomputable def directSumIsoBiproduct' {k : Type u} {G : Type v}
    [CommRing k] [Group G] {ι : Type} [Fintype ι] (B : ι → _root_.Rep.{w} k G) :
    _root_.Rep.of (_root_.Representation.directSum fun i ↦ (B i).ρ) ≅ ⨁ B := by
  classical
  let ιMap (i : ι) : B i ⟶ _root_.Rep.of (_root_.Representation.directSum fun j ↦ (B j).ρ) :=
    _root_.Rep.ofHom ⟨DirectSum.lof k ι (fun j ↦ (B j : Type w)) i,
      fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩
  let πMap (i : ι) : _root_.Rep.of (_root_.Representation.directSum fun j ↦ (B j).ρ) ⟶ B i :=
    _root_.Rep.ofHom ⟨DirectSum.component k ι (fun j ↦ (B j : Type w)) i,
      fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hsame (i : ι) : ιMap i ≫ πMap i = 𝟙 (B i) := by ext; simp [ιMap, πMap]
  have hne {i j : ι} (hij : i ≠ j) : ιMap i ≫ πMap j = 0 := by
    ext v
    change DirectSum.component k ι (fun a ↦ (B a : Type w)) j
      (DirectSum.lof k ι (fun a ↦ (B a : Type w)) i v) = 0
    rw [DirectSum.component.of, dite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  refine ⟨biproduct.lift πMap, biproduct.desc ιMap, ?_, ?_⟩
  · refine _root_.Rep.hom_ext (_root_.Representation.IntertwiningMap.ext
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ ?_))
    have hcomp : ιMap i ≫ (biproduct.lift πMap ≫ biproduct.desc ιMap) = ιMap i := by
      rw [biproduct.lift_desc, Preadditive.comp_sum]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
      · rw [← Category.assoc, hne hji.symm, zero_comp]
      · rw [← Category.assoc, hsame i, Category.id_comp]
    exact congrArg (fun f : B i ⟶ _ ↦ f.hom v) hcomp
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with hij
    · subst hij; exact hsame i
    · exact hne hij

/-- **Biproduct decomposition of exterior powers in `Rep.{u} k G`**:
`⋀^d(A ⊞ B) ≅ ⨁_{a=0}^d ⋀^a(A) ⊗ ⋀^{d-a}(B)`. -/
noncomputable def exteriorPowerBiprodIso {k : Type u} {G : Type v} [CommRing k] [Group G]
    (A B : _root_.Rep.{u} k G) (d : ℕ) :
    _root_.Rep.of ((A ⊞ B : _root_.Rep.{u} k G).ρ.exteriorPower d) ≅
      ⨁ fun a : Fin (d + 1) ↦
        _root_.Rep.of (A.ρ.exteriorPower a.1) ⊗ _root_.Rep.of (B.ρ.exteriorPower (d - a.1)) := by
  let eBip : (A ⊞ B : _root_.Rep.{u} k G).ρ.Equiv (A.ρ.prod B.ρ) :=
    _root_.Representation.equivOfIso (biprod.isoProd A B ≪≫ (_root_.Rep.prodIsoProduct A B).symm)
  exact _root_.Rep.mkIso ((eBip.exteriorPower d).trans
      (_root_.Representation.exteriorPowerProdEquiv A.ρ B.ρ d).symm) ≪≫
    directSumIsoBiproduct' (fun a : Fin (d + 1) ↦
      _root_.Rep.of (A.ρ.exteriorPower a.1) ⊗ _root_.Rep.of (B.ρ.exteriorPower (d - a.1)))

/-- **Biproduct decomposition of symmetric powers in `Rep.{0} k G`**:
`S^d(A ⊞ B) ≅ ⨁_{a=0}^d S^a(A) ⊗ S^{d-a}(B)`. -/
noncomputable def symmetricPowerBiprodIso {k : Type} {G : Type v} [CommRing k] [Group G]
    (A B : _root_.Rep.{0} k G) (d : ℕ) :
    _root_.Rep.of ((A ⊞ B : _root_.Rep.{0} k G).ρ.symmetricPower d) ≅
      ⨁ fun a : Fin (d + 1) ↦
        _root_.Rep.of (A.ρ.symmetricPower a.1) ⊗ _root_.Rep.of (B.ρ.symmetricPower (d - a.1)) := by
  let eBip : (A ⊞ B : _root_.Rep.{0} k G).ρ.Equiv (A.ρ.prod B.ρ) :=
    _root_.Representation.equivOfIso (biprod.isoProd A B ≪≫ (_root_.Rep.prodIsoProduct A B).symm)
  exact _root_.Rep.mkIso ((eBip.symmetricPower d).trans
      (Representation.symmetricPowerProdEquiv A.ρ B.ρ d)) ≪≫
    directSumIsoBiproduct' (fun a : Fin (d + 1) ↦
      _root_.Rep.of (A.ρ.symmetricPower a.1) ⊗ _root_.Rep.of (B.ρ.symmetricPower (d - a.1)))

end Biproduct

private noncomputable def equivOfActionBasis {k : Type u} {G : Type v} {Y : Type w} {V : Type*}
    [CommRing k] [Group G] [MulAction G Y] [AddCommGroup V] [Module k V]
    {ρ : _root_.Representation k G V} (b : Module.Basis Y k V)
    (hb : ∀ (g : G) (y : Y), ρ g (b y) = b (g • y)) :
    ρ.Equiv (_root_.Representation.ofMulAction k G Y) := by
  let φ := (MonoidAlgebra.basis Y k).equiv b (Equiv.refl _)
  refine .mk φ.symm fun g ↦ ?_
  refine b.ext fun y ↦ ?_
  have h1 : φ.symm (b y) = MonoidAlgebra.single y (1 : k) := by
    rw [φ.symm_apply_eq, ← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply]; rfl
  have h2 : φ.symm (b (g • y)) = MonoidAlgebra.single (g • y) (1 : k) := by
    rw [φ.symm_apply_eq, ← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply]; rfl
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [hb g y, h2, h1, _root_.Representation.ofMulAction_single]

private lemma dualBasis_action_of_mulAction {k : Type u} {G : Type v} {Y : Type w} {V : Type*}
    [CommRing k] [Group G] [MulAction G Y] [AddCommGroup V] [Module k V]
    {ρ : _root_.Representation k G V} (b : Module.Basis Y k V)
    (bDual : Module.Basis Y k (Module.Dual k V))
    (hbDual_self : ∀ y : Y, bDual y (b y) = 1)
    (hbDual_ne : ∀ {u v : Y}, u ≠ v → bDual u (b v) = 0)
    (hb : ∀ (g : G) (y : Y), ρ g (b y) = b (g • y)) :
    ∀ (g : G) (y : Y), (ρ.dual g) (bDual y) = bDual (g • y) := by
  intro g y
  refine b.ext fun z ↦ ?_
  rw [_root_.Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    hb g⁻¹ z]
  by_cases hy : y = g⁻¹ • z
  · subst hy; rw [hbDual_self, smul_inv_smul, hbDual_self]
  · have hgy : g • y ≠ z := fun h ↦ hy (eq_inv_smul_iff.mpr h)
    rw [hbDual_ne hy, hbDual_ne hgy]

private noncomputable def ofMulActionDualEquiv (k : Type u) (G : Type v) (X : Type w)
    [CommRing k] [Group G] [Finite X] [MulAction G X] :
    (_root_.Representation.ofMulAction k G X).dual.Equiv
      (_root_.Representation.ofMulAction k G X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let b := MonoidAlgebra.basis X k
  let bDual := b.dualBasis
  exact equivOfActionBasis (G := G) bDual
    (dualBasis_action_of_mulAction (G := G) b bDual
      (fun y ↦ by simp [bDual]) (fun huv ↦ by simp [bDual, huv])
      fun g x ↦ by
        have hb : b x = MonoidAlgebra.single x (1 : k) := rfl
        rw [hb, _root_.Representation.ofMulAction_single]; rfl)

/-- **Self-duality of permutation representations**: for any finite `G`-set `X`,
`(k[X])^* ≅ k[X]`. -/
theorem ofMulAction_dual_iso (k : Type u) (G : Type v) (X : Type w)
    [CommRing k] [Group G] [Finite X] [MulAction G X] :
    Nonempty ((_root_.Rep.ofMulAction k G X).dual ≅ _root_.Rep.ofMulAction k G X) :=
  ⟨_root_.Rep.mkIso (ofMulActionDualEquiv k G X)⟩

/-- **Self-duality of induced trivial representations**: for any subgroup `H ≤ G` of a finite
group `G` over a commutative ring `k`, `(Ind_H^G k)^* ≅ Ind_H^G k`. -/
theorem ind_trivial_dual_iso (k : Type u) (G : Type v) [CommRing k] [Group G] [Finite G]
    (H : Subgroup G) :
    Nonempty ((_root_.Rep.ind H.subtype (_root_.Rep.trivial k H k)).dual ≅
      _root_.Rep.ind H.subtype (_root_.Rep.trivial k H k)) := by
  let e : _root_.Rep.ind H.subtype (_root_.Rep.trivial k H k) ≅
      _root_.Rep.ofMulAction k G (G ⧸ H) :=
    TauCeti.indTrivialIso k H
  let ed : (_root_.Rep.ind H.subtype (_root_.Rep.trivial k H k)).dual ≅
      (_root_.Rep.ofMulAction k G (G ⧸ H)).dual :=
    { hom := _root_.Rep.dualMap e.inv
      inv := _root_.Rep.dualMap e.hom
      hom_inv_id := by rw [← _root_.Rep.dualMap_comp, Iso.hom_inv_id, _root_.Rep.dualMap_id]
      inv_hom_id := by rw [← _root_.Rep.dualMap_comp, Iso.inv_hom_id, _root_.Rep.dualMap_id] }
  obtain ⟨eSelf⟩ := ofMulAction_dual_iso k G (G ⧸ H)
  exact ⟨ed ≪≫ eSelf ≪≫ e.symm⟩

/-! ### 3. Orbit Decompositions of Exterior, Dual Symmetric, and Divided Powers -/

open scoped Pointwise in
private lemma mem_smul_powersetCard {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    {d : ℕ} {g : G} {S : Set.powersetCard X d} {x : X} (hx : x ∈ S.1) :
    g • x ∈ (g • S).1 := by
  rw [Set.powersetCard.coe_smul]
  exact Finset.smul_mem_smul_finset hx

private noncomputable def sigmaQuotientDirectSumIso (k : Type u) (G : Type v) [CommRing k]
    [Group G] (ι : Type) (H : ι → Subgroup G) :
    _root_.Rep.ofMulAction k G (Σ j : ι, G ⧸ H j) ≅
      _root_.Rep.of (_root_.Representation.directSum fun j : ι ↦
        (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ) := by
  classical
  let bSigma := MonoidAlgebra.basis (Σ j : ι, G ⧸ H j) k
  let bJ : ∀ j : ι, Module.Basis (G ⧸ H j) k (MonoidAlgebra k (G ⧸ H j)) :=
    fun j ↦ MonoidAlgebra.basis (G ⧸ H j) k
  let toFun : MonoidAlgebra k (Σ j : ι, G ⧸ H j) →ₗ[k]
      DirectSum ι (fun j ↦ MonoidAlgebra k (G ⧸ H j)) :=
    bSigma.constr k fun x ↦ DirectSum.lof k ι (fun j ↦ MonoidAlgebra k (G ⧸ H j)) x.1 (bJ x.1 x.2)
  let invFun : DirectSum ι (fun j ↦ MonoidAlgebra k (G ⧸ H j)) →ₗ[k]
      MonoidAlgebra k (Σ j : ι, G ⧸ H j) :=
    DirectSum.toModule k ι _ fun j ↦ (bJ j).constr k fun q ↦ bSigma ⟨j, q⟩
  have eSum : (_root_.Representation.ofMulAction k G (Σ j : ι, G ⧸ H j)).Equiv
      (_root_.Representation.directSum fun j : ι ↦
        _root_.Representation.ofMulAction k G (G ⧸ H j)) := by
    refine .mk (LinearEquiv.ofLinearMap toFun invFun ?_ ?_) fun g ↦ ?_
    · exact DirectSum.linearMap_ext _ fun j ↦ (bJ j).ext fun q ↦ by simp [toFun, invFun]
    · exact bSigma.ext fun ⟨j, q⟩ ↦ by simp [toFun, invFun]
    · refine bSigma.ext fun ⟨j, q⟩ ↦ ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.coe_ofLinearMap]
      have hbSigma : ∀ y, bSigma y = MonoidAlgebra.single y (1 : k) := fun _ ↦ rfl
      have hbJ : ∀ j' q', bJ j' q' = MonoidAlgebra.single q' (1 : k) := fun _ _ ↦ rfl
      rw [hbSigma ⟨j, q⟩, _root_.Representation.ofMulAction_single, ← hbSigma (g • ⟨j, q⟩)]
      change toFun (bSigma ⟨j, g • q⟩) =
        DirectSum.lmap (fun j' ↦ _root_.Representation.ofMulAction k G (G ⧸ H j') g)
          (toFun (bSigma ⟨j, q⟩))
      simp only [toFun, Module.Basis.constr_basis, DirectSum.lmap_lof]
      rw [hbJ j q, _root_.Representation.ofMulAction_single, hbJ j (g • q)]
  let eDirLin :
      (⨁ j : ι, ((_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)) :
          Type (max u v))) ≃ₗ[k]
        ⨁ j : ι, MonoidAlgebra k (G ⧸ H j) :=
    DirectSum.congrLinearEquiv fun j ↦ (TauCeti.indTrivialEquiv k (H j)).toLinearEquiv
  have eDirect : (_root_.Representation.directSum fun j : ι ↦
      (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ).Equiv
      (_root_.Representation.directSum fun j : ι ↦
        _root_.Representation.ofMulAction k G (G ⧸ H j)) := by
    refine .mk eDirLin fun g ↦ DirectSum.linearMap_ext _ fun j ↦ LinearMap.ext fun x ↦ ?_
    simp only [eDirLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.coe_congrLinearEquiv, _root_.Representation.directSum_apply, DirectSum.lmap_lof]
    exact congrArg (DirectSum.lof k ι (fun j ↦ MonoidAlgebra k (G ⧸ H j)) j)
      (LinearMap.congr_fun ((TauCeti.indTrivialEquiv k (H j)).isIntertwining' g) x)
  exact _root_.Rep.mkIso (eSum.trans eDirect.symm)

private theorem sigma_quotientGroup_mk_eq {G : Type v} {ι : Type w} [Group G] (H : ι → Subgroup G)
    {j' j : ι} (hj : j' = j) (g' g : G) (hg : g'⁻¹ * g ∈ H j) :
    (⟨j', QuotientGroup.mk g'⟩ : Σ k : ι, G ⧸ H k) = ⟨j, QuotientGroup.mk g⟩ := by
  subst hj
  congr 1
  exact QuotientGroup.eq.mpr hg

private theorem orbitStabilizer_decomp_exists (G : Type v) (Y : Type w) [Group G] [Finite Y]
    [MulAction G Y] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (y₀ : ι → Y)
      (e : (Σ j : ι, G ⧸ H j) ≃ Y),
      (∀ j, H j = MulAction.stabilizer G (y₀ j)) ∧
      (∀ (j : ι) (g : G), e ⟨j, QuotientGroup.mk g⟩ = g • y₀ j) ∧
      (∀ (g : G) (x : Σ j : ι, G ⧸ H j), e (g • x) = g • e x) := by
  classical
  let Ω := MulAction.orbitRel.Quotient G Y
  have : Fintype Ω := Fintype.ofFinite Ω
  let ι := Fin (Fintype.card Ω)
  let eΩ : ι ≃ Ω := (Fintype.equivFin Ω).symm
  let y₀ : ι → Y := fun j ↦ Quotient.out (eΩ j)
  let H : ι → Subgroup G := fun j ↦ MulAction.stabilizer G (y₀ j)
  have horb (y : Y) : ∃ g : G, g • y₀ (eΩ.symm ⟦y⟧) = y :=
    Quotient.exact (by simp [y₀] : (⟦y⟧ : Ω) = ⟦y₀ (eΩ.symm ⟦y⟧)⟧)
  let toFun : (Σ j : ι, G ⧸ H j) → Y := fun ⟨j, q⟩ ↦
    Quotient.liftOn' q (fun g ↦ g • y₀ j) fun g₁ g₂ h ↦ by
      rw [QuotientGroup.leftRel_apply] at h
      have hinv : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G (y₀ j) := by
        simpa [H, mul_inv_rev, inv_inv] using inv_mem h
      rw [← inv_smul_eq_iff, ← mul_smul]
      exact MulAction.mem_stabilizer_iff.mp hinv
  let invFun : Y → (Σ j : ι, G ⧸ H j) := fun y ↦
    ⟨eΩ.symm ⟦y⟧, QuotientGroup.mk (Classical.choose (horb y))⟩
  have hleft : Function.LeftInverse invFun toFun := fun ⟨j, q⟩ ↦ by
    induction q using QuotientGroup.induction_on with
    | H g =>
      set g' : G := Classical.choose (horb (g • y₀ j))
      have hg' : g' • y₀ (eΩ.symm ⟦g • y₀ j⟧) = g • y₀ j :=
        Classical.choose_spec (horb (g • y₀ j))
      have hj : eΩ.symm ⟦g • y₀ j⟧ = j := by
        rw [show (⟦g • y₀ j⟧ : Ω) = ⟦y₀ j⟧ from Quotient.sound ⟨g, rfl⟩]
        simp [y₀]
      have hg'' : g' • y₀ j = g • y₀ j := by rwa [hj] at hg'
      have hg_mem : g'⁻¹ * g ∈ H j :=
        MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, ← hg'', inv_smul_smul])
      exact sigma_quotientGroup_mk_eq H hj g' g hg_mem
  have hright : Function.RightInverse invFun toFun := fun y ↦
    Classical.choose_spec (horb y)
  refine ⟨ι, inferInstance, H, y₀, ⟨toFun, invFun, hleft, hright⟩,
    fun _ ↦ rfl, fun _ _ ↦ rfl, fun g ⟨j, q⟩ ↦ ?_⟩
  induction q using QuotientGroup.induction_on with
  | H x => exact mul_smul g x (y₀ j)

private theorem pGroup_perm_sign_eq_one {p : ℕ} (hp : p.Prime) (k : Type u) (G : Type v)
    [Field k] [CharP k p] [Group G] [Finite G] (hG : IsPGroup p G) {d : ℕ}
    (h : G) (τ : Equiv.Perm (Fin d)) (hτ : ∃ (X : Type w) (_ : MulAction G X) (f : Fin d → X),
      Function.Injective f ∧ ∀ t : Fin d, h • f t = f (τ t)) :
    ((Equiv.Perm.sign τ : ℤ) : k) = 1 := by
  obtain ⟨X, _, f, hf_inj, hact⟩ := hτ
  have hpow : ∀ (n : ℕ) (t : Fin d), (h ^ n) • f t = f ((τ ^ n) t) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => intro t; rw [pow_succ', mul_smul, ih, hact]; simp [pow_succ']
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite G
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  have hdvd : orderOf h ∣ p ^ m := by rw [← hm, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  have hτ_pow : τ ^ orderOf h = 1 := by
    ext t
    exact Fin.ext_iff.mp (hf_inj
      (by rw [← hpow (orderOf h) t, pow_orderOf_eq_one, one_smul]; rfl))
  rcases eq_or_ne p 2 with rfl | hp2
  · have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hneg : (-1 : k) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1, hneg]
  · have hord_odd : Odd (orderOf h) := Odd.of_dvd_nat (hp.odd_of_ne_two hp2).pow hdvd
    have hsign_pow : (Equiv.Perm.sign τ) ^ orderOf h = 1 := by rw [← map_pow, hτ_pow, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · simp [h1]
    · rw [h1, Odd.neg_one_pow hord_odd] at hsign_pow; exact absurd hsign_pow (by decide)

open scoped Pointwise in
/-- **Orbit decomposition of exterior powers of permutation representations of `p`-groups**:
for any finite `p`-group `G` over a field `k` of characteristic `p` and any finite `G`-set `X`,
`⋀^d(k[X])` decomposes as a direct sum of trivial representations induced from the stabilizers
of `d`-element subsets of `X`. -/
theorem exteriorPower_ofMulAction_pGroup_decomp {p : ℕ} (hp : p.Prime)
    (k : Type u) (G X : Type v) [Field k] [CharP k p] [Group G] [Finite G] (hG : IsPGroup p G)
    [Finite X] [MulAction G X] (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G),
      (∀ j, ∃ S : Set X, S.ncard = d ∧ H j = MulAction.stabilizer G S) ∧
      Nonempty (_root_.Rep.of ((_root_.Representation.ofMulAction k G X).exteriorPower d) ≅
        _root_.Rep.of (_root_.Representation.directSum fun j : ι ↦
          (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let _ : LinearOrder X :=
    LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  -- Step 1: Decompose `Set.powersetCard X d` into orbits `⨆ j, G ⧸ H j` with representatives `S₀`.
  obtain ⟨ι, hfin, H, S₀, eY, hH, heY_mk, _⟩ :=
    orbitStabilizer_decomp_exists G (Set.powersetCard X d)
  let bX := MonoidAlgebra.basis X k
  let bExt := bX.exteriorPower d
  let k₀ : ι → (Fin d ↪o X) := fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm (S₀ j)
  let v : (Σ j : ι, G ⧸ H j) → ⋀[k]^d (MonoidAlgebra k X) := fun ⟨j, q⟩ ↦
    ((_root_.Representation.ofMulAction k G X).exteriorPower d (Quotient.out q)) (bExt (S₀ j))
  -- Step 2: Reorder `g • S` against the canonical order-embedding of `g • S`.
  have hperm_of : ∀ (g : G) (S : Set.powersetCard X d),
      ∃ τ : Equiv.Perm (Fin d), ∀ t : Fin d,
        g • Set.powersetCard.ofFinEmbEquiv.symm S t =
          Set.powersetCard.ofFinEmbEquiv.symm (g • S) (τ t) := by
    intro g S
    let kS := Set.powersetCard.ofFinEmbEquiv.symm S
    let kS' := Set.powersetCard.ofFinEmbEquiv.symm (g • S)
    have himg : ∀ t : Fin d, g • kS t ∈ Set.range kS' := fun t ↦ by
      have h1 : kS t ∈ S.1 :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S (kS t)).mp ⟨t, rfl⟩
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (g • S) (g • kS t)).mpr
        (mem_smul_powersetCard h1)
    let toF : Fin d → Fin d := fun t ↦ Classical.choose (himg t)
    have htoF : ∀ t : Fin d, g • kS t = kS' (toF t) :=
      fun t ↦ (Classical.choose_spec (himg t)).symm
    have hinj : Function.Injective toF := fun t₁ t₂ heq ↦
      kS.injective ((MulAction.toPerm g).injective
        (by rw [MulAction.toPerm_apply, MulAction.toPerm_apply, htoF t₁, htoF t₂, heq]))
    exact ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩),
      htoF⟩
  -- Step 3: Show `G` acts on the orbit-transported vectors `v ⟨j, q⟩` without sign factors.
  have hv_act : ∀ (g : G) (j : ι) (q : G ⧸ H j),
      ((_root_.Representation.ofMulAction k G X).exteriorPower d g) (v ⟨j, q⟩) = v ⟨j, g • q⟩ := by
    intro g j q
    change ((_root_.Representation.ofMulAction k G X).exteriorPower d g)
        (((_root_.Representation.ofMulAction k G X).exteriorPower d (Quotient.out q))
          (bExt (S₀ j))) =
      ((_root_.Representation.ofMulAction k G X).exteriorPower d (Quotient.out (g • q)))
        (bExt (S₀ j))
    rw [← mul_apply_eq_comp, ← map_mul]
    have hq_eq : (QuotientGroup.mk (g * Quotient.out q) : G ⧸ H j) =
        QuotientGroup.mk (Quotient.out (g • q)) := by
      rw [QuotientGroup.out_eq' (g • q)]
      change g • (QuotientGroup.mk (Quotient.out q) : G ⧸ H j) = g • q
      rw [QuotientGroup.out_eq' q]
    have hh_mem : (Quotient.out (g • q))⁻¹ * (g * Quotient.out q) ∈ H j := by
      rw [← QuotientGroup.eq]; exact hq_eq.symm
    set h := (Quotient.out (g • q))⁻¹ * (g * Quotient.out q)
    have hg_mul : g * Quotient.out q = Quotient.out (g • q) * h := by simp [h]
    rw [hg_mul, map_mul, mul_apply_eq_comp]; congr 1
    have hh_act : h • S₀ j = S₀ j := by
      rw [hH j] at hh_mem; exact MulAction.mem_stabilizer_iff.mp hh_mem
    obtain ⟨τ, hτ⟩ := hperm_of h (S₀ j)
    have hτ' : ∀ t : Fin d, h • k₀ j t = k₀ j (τ t) := fun t ↦ by
      have := hτ t; rw [hh_act] at this; exact this
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      _root_.Representation.exteriorPower_apply_ιMulti]
    change (exteriorPower.ιMulti k d)
        (fun t ↦ _root_.Representation.ofMulAction k G X h (bX (k₀ j t))) =
      (exteriorPower.ιMulti k d) (fun t ↦ bX (k₀ j t))
    have hcomp : (fun t : Fin d ↦ _root_.Representation.ofMulAction k G X h (bX (k₀ j t))) =
        (fun t : Fin d ↦ bX (k₀ j t)) ∘ τ := by
      ext t; have hb : bX (k₀ j t) = MonoidAlgebra.single (k₀ j t) (1 : k) := rfl
      rw [hb, _root_.Representation.ofMulAction_single, hτ' t]; rfl
    have hsign := pGroup_perm_sign_eq_one hp k G hG h τ
      ⟨X, inferInstance, k₀ j, (k₀ j).injective, hτ'⟩
    rw [hcomp, (exteriorPower.ιMulti k d).map_perm _ τ, Units.smul_def,
      ← Int.cast_smul_eq_zsmul k, hsign, one_smul]
  -- Step 4: Rescale the standard exterior basis to `{v x}` and apply `sigmaQuotientDirectSumIso`.
  have hv_unit : ∀ x : Σ j : ι, G ⧸ H j, ∃ u : kˣ, v x = (u : k) • bExt (eY x) := by
    rintro ⟨j, q⟩
    set g := Quotient.out q
    have heY_eq : eY ⟨j, q⟩ = g • S₀ j := by
      have hq : q = QuotientGroup.mk g := (QuotientGroup.out_eq' q).symm
      rw [hq, heY_mk]
    rw [heY_eq]; obtain ⟨σ, hσ⟩ := hperm_of g (S₀ j)
    let k₁ := Set.powersetCard.ofFinEmbEquiv.symm (g • S₀ j)
    change ∃ u : kˣ, ((_root_.Representation.ofMulAction k G X).exteriorPower d g)
        (bExt (S₀ j)) = (u : k) • bExt (g • S₀ j)
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      _root_.Representation.exteriorPower_apply_ιMulti]
    change ∃ u : kˣ, (exteriorPower.ιMulti k d)
        (fun t ↦ _root_.Representation.ofMulAction k G X g (bX (k₀ j t))) =
      (u : k) • bExt (g • S₀ j)
    have hcomp : (fun t : Fin d ↦ _root_.Representation.ofMulAction k G X g (bX (k₀ j t))) =
        (fun t : Fin d ↦ bX (k₁ t)) ∘ σ := by
      ext t; have hb : bX (k₀ j t) = MonoidAlgebra.single (k₀ j t) (1 : k) := rfl
      rw [hb, _root_.Representation.ofMulAction_single, hσ t]; rfl
    rw [hcomp, (exteriorPower.ιMulti k d).map_perm _ σ]
    have hbas_eq : (exteriorPower.ιMulti k d) (fun t ↦ bX (k₁ t)) = bExt (g • S₀ j) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; rfl
    rw [hbas_eq, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
    exact ⟨Units.map (Int.castRingHom k) (Equiv.Perm.sign σ), rfl⟩
  let u : (Σ j : ι, G ⧸ H j) → kˣ := fun x ↦ Classical.choose (hv_unit x)
  have hu : ∀ x, v x = (u x : k) • bExt (eY x) := fun x ↦ Classical.choose_spec (hv_unit x)
  let bV : Module.Basis (Σ j : ι, G ⧸ H j) k (⋀[k]^d (MonoidAlgebra k X)) :=
    (bExt.reindex eY.symm).unitsSMul u
  have hbV : ∀ x, bV x = v x := fun x ↦ by
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def, ← hu x]
  have hφ_equiv := equivOfActionBasis
    (ρ := (_root_.Representation.ofMulAction k G X).exteriorPower d) bV fun g ⟨j, q⟩ ↦ by
      rw [hbV ⟨j, q⟩, hv_act g j q]; exact (hbV ⟨j, g • q⟩).symm
  have hStab : ∀ j, ∃ S : Set X, S.ncard = d ∧ H j = MulAction.stabilizer G S := by
    intro j
    refine ⟨(S₀ j).1, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, (S₀ j).2]
    · ext g
      rw [hH j, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        ← Subtype.coe_inj, Set.powersetCard.coe_smul, ← Finset.coe_inj, Finset.coe_smul_finset]
  exact ⟨ι, hfin, H, hStab,
    ⟨(_root_.Rep.mkIso hφ_equiv).trans (sigmaQuotientDirectSumIso k G ι H)⟩⟩

open scoped Pointwise in
/-- **Orbit decomposition of exterior powers of the regular representation**: for any finite
`p`-group `G` over a field `k` of characteristic `p`, `⋀^d(k[G])` decomposes as a direct sum of
induced trivial representations from subgroups `H_j ≤ G` with `1 ≤ |H_j|` and `|H_j| ∣ d`. -/
theorem exteriorPower_leftRegular_decomp {p : ℕ} (hp : p.Prime)
    (k : Type u) (G : Type v) [Field k] [CharP k p] [Group G] [Finite G] (hG : IsPGroup p G)
    (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G),
      (∀ j, 1 ≤ Nat.card (H j) ∧ Nat.card (H j) ∣ d) ∧
      Nonempty (_root_.Rep.of ((_root_.Rep.leftRegular k G).ρ.exteriorPower d) ≅
        _root_.Rep.of (_root_.Representation.directSum fun j : ι ↦
          (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ)) := by
  obtain ⟨ι, hfin, H, hStab, ⟨iso⟩⟩ :=
    exteriorPower_ofMulAction_pGroup_decomp hp k G G hG d
  refine ⟨ι, hfin, H, fun j ↦ ⟨Nat.card_pos, ?_⟩, ⟨iso⟩⟩
  obtain ⟨S, hSd, hS⟩ := hStab j
  rw [hS]
  let Stab := MulAction.stabilizer G S
  change Nat.card Stab ∣ d
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype Stab := Fintype.ofFinite Stab
  let Sfin : Finset G := (Set.toFinite S).toFinset
  have hSfin_card : Sfin.card = d := by
    rw [← Set.ncard_coe_finset Sfin]
    simpa [Sfin] using hSd
  let r : ↥Sfin → ↥Sfin → Prop := fun x y ↦ ∃ h : Stab, (h : G) * y.1 = x.1
  have hr_eqv : Equivalence r :=
    ⟨fun x ↦ ⟨1, one_mul x.1⟩, fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by simp [← hh]⟩,
      fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ * h₂, by simp [mul_assoc, hh₂, hh₁]⟩⟩
  let s : Setoid ↥Sfin := ⟨r, hr_eqv⟩
  have hfib : ∀ q : Quotient s,
      (Finset.univ.filter fun x : ↥Sfin ↦ Quotient.mk s x = q).card =
        Fintype.card Stab := by
    intro q; induction q using Quotient.inductionOn with
    | _ x₀ =>
      symm
      refine Finset.card_bij (fun (h : Stab) _ ↦ (⟨(h : G) * x₀.1, by
          have hh : (h : G) • S = S := MulAction.mem_stabilizer_iff.mp h.2
          have hx₀ : (h : G) • x₀.1 ∈ (h : G) • S :=
            Set.smul_mem_smul_set ((Set.Finite.mem_toFinset _).mp x₀.2)
          rw [hh] at hx₀
          exact (Set.Finite.mem_toFinset _).mpr hx₀⟩ : ↥Sfin))
        (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨h, rfl⟩⟩)
        (fun h₁ _ h₂ _ heq ↦ Subtype.ext (mul_right_cancel (congrArg Subtype.val heq)))
        fun y hy ↦ by
          obtain ⟨h, hh⟩ := Quotient.exact (Finset.mem_filter.mp hy).2
          exact ⟨h, Finset.mem_univ _, Subtype.ext hh⟩
  have hcard_eq := Finset.card_eq_sum_card_fiberwise
    (f := fun x : ↥Sfin ↦ Quotient.mk s x) (s := Finset.univ) (t := Finset.univ)
    fun x _ ↦ Finset.mem_univ _
  simp only [Finset.card_univ, Fintype.card_coe, hfib, Finset.sum_const,
    smul_eq_mul] at hcard_eq
  rw [hSfin_card] at hcard_eq
  rw [Nat.card_eq_fintype_card]
  exact ⟨Fintype.card (Quotient s), by rw [mul_comm, ← hcard_eq]⟩

/-- **Orbit decomposition of dual symmetric powers `(S^d((k[G])^r))^*`**: for any finite group `G`
over any commutative ring `k`, `(S^d((k[G])^r))^*` decomposes as a direct sum of trivial
representations induced from subgroups `H_j ≤ G` (with `1 ≤ |H_j| ≤ d` whenever `1 ≤ d`). -/
theorem symmetricPower_dual_pi_leftRegular_decomp (k : Type) (G : Type v) [CommRing k] [Group G]
    [Finite G] (r d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G),
      (1 ≤ d → ∀ j, 1 ≤ Nat.card (H j) ∧ Nat.card (H j) ≤ d) ∧
      Nonempty (_root_.Rep.of (((_root_.Representation.pi
          fun _ : Fin r ↦ _root_.Representation.leftRegular k G).symmetricPower d).dual) ≅
        _root_.Rep.of (_root_.Representation.directSum fun j : ι ↦
          (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- Step 1: Equip `Fin r × G` and `Sym (Fin r × G) d` with the free `G`-action.
  let instProd : MulAction G (Fin r × G) :=
    { smul := fun g x ↦ (x.1, g * x.2)
      one_smul := fun x ↦ Prod.ext rfl (one_mul x.2)
      mul_smul := fun g₁ g₂ x ↦ Prod.ext rfl (mul_assoc g₁ g₂ x.2) }
  let instSym : MulAction G (Sym (Fin r × G) d) :=
    { smul := fun g s ↦ s.map (MulAction.toPerm g)
      one_smul := fun s ↦ by
        have h1 : (MulAction.toPerm (1 : G) : Equiv.Perm (Fin r × G)) = 1 :=
          Equiv.Perm.ext fun x ↦ one_smul G x
        change s.map (MulAction.toPerm (1 : G)) = s; rw [h1]; simp
      mul_smul := fun g₁ g₂ s ↦ by
        change s.map (MulAction.toPerm (g₁ * g₂)) = (s.map (MulAction.toPerm g₂)).map
          (MulAction.toPerm g₁)
        rw [Sym.map_map]
        congr 1; funext x; exact mul_smul g₁ g₂ x }
  let bX := MonoidAlgebra.basis (Fin r × G) k
  let bSym := bX.symmetricPower d
  -- Step 2: Identify `(k[G])^r ≃ k[Fin r × G]` and match the dual symmetric basis with `Sym`.
  have hbSym_act : ∀ (g : G) (s : Sym (Fin r × G) d),
      ((_root_.Representation.ofMulAction k G (Fin r × G)).symmetricPower d g) (bSym s) =
        bSym (g • s) := by
    intro g s
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
      _root_.Representation.symmetricPower_apply_tprod]
    have hcomp : (fun t : Fin d ↦
        _root_.Representation.ofMulAction k G (Fin r × G) g (bX (f t))) =
        fun t : Fin d ↦ bX (g • f t) := by
      ext t; have hb : bX (f t) = MonoidAlgebra.single (f t) (1 : k) := rfl
      rw [hb, _root_.Representation.ofMulAction_single]; rfl
    rw [hcomp, ← SymmetricPower.tprodOfSym_ofFn, ← Module.Basis.symmetricPower_apply]
    congr 1
    change Sym.ofFn (MulAction.toPerm g ∘ f) = (Sym.ofFn f).map (MulAction.toPerm g)
    rw [Sym.map_ofFn]
  have hpi_equiv : (_root_.Representation.pi
        fun _ : Fin r ↦ _root_.Representation.leftRegular k G).Equiv
      (_root_.Representation.ofMulAction k G (Fin r × G)) := by
    let bPi : Module.Basis (Fin r × G) k (Fin r → MonoidAlgebra k G) :=
      (Pi.basis fun _ : Fin r ↦ MonoidAlgebra.basis G k).reindex (Equiv.sigmaEquivProd (Fin r) G)
    have hbas : ∀ (a : Fin r) (x : G),
        bPi (a, x) = Pi.single a (MonoidAlgebra.single x (1 : k)) := fun a x ↦ by
      simp [bPi, Pi.basis_apply]
    let ePi := (MonoidAlgebra.basis (Fin r × G) k).equiv bPi (Equiv.refl _)
    refine (_root_.Representation.Equiv.mk ePi fun g ↦ ?_).symm
    refine (MonoidAlgebra.basis (Fin r × G) k).ext fun ⟨a, x⟩ ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have h1 : ePi (MonoidAlgebra.single (a, x) (1 : k)) =
        Pi.single a (MonoidAlgebra.single x (1 : k)) := by
      rw [← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply]; exact hbas a x
    have h2 : ePi (MonoidAlgebra.single (a, g * x) (1 : k)) =
        Pi.single a (MonoidAlgebra.single (g * x) (1 : k)) := by
      rw [← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply]; exact hbas a (g * x)
    have hsingle : (MonoidAlgebra.basis (Fin r × G) k) (a, x) =
        MonoidAlgebra.single (a, x) (1 : k) := rfl
    rw [hsingle, _root_.Representation.ofMulAction_single]
    change ePi (MonoidAlgebra.single (a, g * x) (1 : k)) =
      (_root_.Representation.pi (fun _ : Fin r ↦ _root_.Representation.leftRegular k G)) g
        (ePi (MonoidAlgebra.single (a, x) (1 : k)))
    rw [h1, h2]
    funext a'
    rw [_root_.Representation.pi_apply]
    by_cases ha : a' = a
    · subst ha
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact (_root_.Representation.ofMulAction_single g x (1 : k)).symm
    · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, map_zero]
  have hsym_dual_equiv :
      (((_root_.Representation.pi
          fun _ : Fin r ↦ _root_.Representation.leftRegular k G).symmetricPower d).dual).Equiv
        (_root_.Representation.ofMulAction k G (Sym (Fin r × G) d)) := by
    have h1 := _root_.Representation.Equiv.dual
      (_root_.Representation.Equiv.symmetricPower hpi_equiv d)
    let bDual := bSym.dualBasis
    have h2 := equivOfActionBasis (G := G) bDual
      (dualBasis_action_of_mulAction (G := G) bSym bDual
        (fun s ↦ by simp [bDual]) (fun huv ↦ by simp [bDual, huv]) hbSym_act)
    exact h1.trans h2
  -- Step 3: Decompose `Sym (Fin r × G) d` into `G`-orbits and bound stabilizer sizes for `1 ≤ d`.
  obtain ⟨ι, hfin, H, s₀, eY, hH, _, heY⟩ :=
    orbitStabilizer_decomp_exists G (Sym (Fin r × G) d)
  have hbound : 1 ≤ d → ∀ j, 1 ≤ Nat.card (H j) ∧ Nat.card (H j) ≤ d := by
    intro hd j
    refine ⟨Nat.card_pos, ?_⟩
    have hpos : 0 < (s₀ j : Multiset (Fin r × G)).card :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (hd.trans_eq (s₀ j).2.symm)
    obtain ⟨p₀, hp₀⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have : Fintype (H j) := Fintype.ofFinite (H j)
    rw [Nat.card_eq_fintype_card]
    have hinj : Function.Injective (fun h : H j ↦
        (⟨(h : G) • p₀, by
          have hh : (h : G) • s₀ j = s₀ j := MulAction.mem_stabilizer_iff.mp (hH j ▸ h.2)
          have hmem : (h : G) • p₀ ∈ (h : G) • s₀ j := Sym.mem_map.mpr ⟨p₀, hp₀, rfl⟩
          rw [hh] at hmem; exact Multiset.mem_toFinset.mpr hmem⟩ :
            (s₀ j : Multiset (Fin r × G)).toFinset)) := by
      intro h₁ h₂ heq
      exact Subtype.ext (mul_right_cancel (congrArg (fun x ↦ (x.1 : Fin r × G).2) heq))
    exact (Fintype.card_le_of_injective _ hinj).trans
      (by rw [Fintype.card_coe]; exact (Multiset.toFinset_card_le _).trans_eq (s₀ j).2)
  exact ⟨ι, hfin, H, hbound, ⟨(_root_.Rep.mkIso hsym_dual_equiv).trans
    ((TauCeti.ofMulActionIsoCongr k eY.symm fun g y ↦ by
      apply eY.injective; rw [heY, eY.apply_symm_apply, eY.apply_symm_apply]).trans
      (sigmaQuotientDirectSumIso k G ι H))⟩⟩

/-- **Orbit decomposition of divided powers `D^d((k[G])^r) = S^d(((k[G])^r)^*)^*`**: for any
finite group `G` over any commutative ring `k`, `D^d((k[G])^r)` decomposes as a direct sum of
trivial representations induced from subgroups `H_j ≤ G` (with `1 ≤ |H_j| ≤ d` whenever
`1 ≤ d`). -/
theorem dividedPower_pi_leftRegular_decomp (k : Type) (G : Type v) [CommRing k] [Group G]
    [Finite G] (r d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G),
      (1 ≤ d → ∀ j, 1 ≤ Nat.card (H j) ∧ Nat.card (H j) ≤ d) ∧
      Nonempty (_root_.Rep.of (((_root_.Representation.pi
          fun _ : Fin r ↦ (_root_.Representation.leftRegular k G).dual).symmetricPower d).dual) ≅
        _root_.Rep.of (_root_.Representation.directSum fun j : ι ↦
          (_root_.Rep.ind (H j).subtype (_root_.Rep.trivial k (H j) k)).ρ)) := by
  obtain ⟨ι, hfin, H, hbound, ⟨iso⟩⟩ := symmetricPower_dual_pi_leftRegular_decomp k G r d
  have hreg_dual := ofMulActionDualEquiv k G G
  have hpi : (_root_.Representation.pi
        fun _ : Fin r ↦ (_root_.Representation.leftRegular k G).dual).Equiv
      (_root_.Representation.pi fun _ : Fin r ↦ _root_.Representation.leftRegular k G) := by
    refine .mk (LinearEquiv.piCongrRight fun _ ↦ hreg_dual.toLinearEquiv) fun g ↦ ?_
    refine LinearMap.ext fun x ↦ funext fun a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.piCongrRight_apply,
      _root_.Representation.pi_apply]
    exact LinearMap.congr_fun (hreg_dual.isIntertwining' g) (x a)
  exact ⟨ι, hfin, H, hbound, ⟨(_root_.Rep.mkIso (_root_.Representation.Equiv.dual
    (_root_.Representation.Equiv.symmetricPower hpi d))).trans iso⟩⟩

/-! ### 4. Poincaré Duality on Exterior Powers of Regular Representations -/

/-- **Poincaré duality on exterior powers of a finite `p`-group regular representation**: for a
finite `p`-group `G` over a field `k` of characteristic `p` and `b ≤ |G|`, the wedge pairing
induces an isomorphism `⋀^b(k[G]) ≅ (⋀^{|G|-b}(k[G]))^*`. -/
theorem exteriorPower_leftRegular_dual_iso {p : ℕ} (hp : p.Prime)
    (k : Type u) (G : Type v) [Field k] [CharP k p] [Group G] [Finite G] (hG : IsPGroup p G)
    {b : ℕ} (hb : b ≤ Nat.card G) :
    Nonempty (_root_.Rep.of ((_root_.Representation.leftRegular k G).exteriorPower b) ≅
      (_root_.Rep.of ((_root_.Representation.leftRegular k G).exteriorPower
        (Nat.card G - b))).dual) := by
  classical
  -- Step 1: Construct the top-degree volume form `vol` and perfect wedge pairing `pair`.
  have : Fintype G := Fintype.ofFinite G
  let n := Nat.card G
  have hcard : Fintype.card G = n := (Nat.card_eq_fintype_card (α := G)).symm
  let eG : G ≃ Fin n := (Fintype.equivFin G).trans (finCongr hcard)
  let bG : Module.Basis (Fin n) k (MonoidAlgebra k G) := (MonoidAlgebra.basis G k).reindex eG
  have hfinrank : Module.finrank k (MonoidAlgebra k G) = n := by
    rw [Module.finrank_eq_card_basis bG, Fintype.card_fin]
  have hbl : b + (n - b) = Module.finrank k (MonoidAlgebra k G) := by omega
  let bTop := bG.exteriorPower (Module.finrank k (MonoidAlgebra k G))
  have : Unique (Set.powersetCard (Fin n) (Module.finrank k (MonoidAlgebra k G))) :=
    { default := ⟨Finset.univ, by simp [hfinrank]⟩
      uniq := fun s ↦ Subtype.ext (Finset.eq_univ_of_card _ (by simp [hfinrank])) }
  let vol : ⋀[k]^(Module.finrank k (MonoidAlgebra k G)) (MonoidAlgebra k G) ≃ₗ[k] k :=
    bTop.equivFun.trans (LinearEquiv.funUnique _ k k)
  let pair := exteriorPower.wedgePairing vol hbl
  have hpair_bij : Function.Bijective pair :=
    (exteriorPower.instIsPerfPairWedgePairing (vol := vol) (hkl := hbl)).bijective_left
  -- Step 2: Show `G` acts trivially on the top exterior power in char `p`, hence fixes `vol`.
  have htop_fix : ∀ g : G,
      exteriorPower.map (Module.finrank k (MonoidAlgebra k G))
        (_root_.Representation.leftRegular k G g) bG.topVector = bG.topVector := fun g ↦ by
    rw [bG.topVector_eq_ιMulti hfinrank, exteriorPower.map_apply_ιMulti]
    let τ : Equiv.Perm (Fin n) := eG.permCongr (MulAction.toPerm g)
    have hτ : ∀ t : Fin n, g • eG.symm t = eG.symm (τ t) := fun t ↦ by
      simp [τ, Equiv.permCongr_apply, MulAction.toPerm_apply]
    let τ' : Equiv.Perm (Fin (Module.finrank k (MonoidAlgebra k G))) :=
      (finCongr hfinrank.symm).permCongr τ
    have hcomp : ((_root_.Representation.leftRegular k G g) ∘ bG ∘ finCongr hfinrank) =
        (bG ∘ finCongr hfinrank) ∘ τ' := by
      funext i
      simp only [Function.comp_apply, bG, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
      change _root_.Representation.ofMulAction k G G g
          (MonoidAlgebra.single (eG.symm (finCongr hfinrank i)) 1) =
        MonoidAlgebra.single (eG.symm (finCongr hfinrank (τ' i))) 1
      rw [_root_.Representation.ofMulAction_single, hτ]
      simp [τ', Equiv.permCongr_apply]
    have hsign := pGroup_perm_sign_eq_one hp k G hG g τ'
      ⟨G, inferInstance, fun i ↦ eG.symm (finCongr hfinrank i),
        eG.symm.injective.comp (finCongr hfinrank).injective,
        fun i ↦ by simpa [τ', Equiv.permCongr_apply] using hτ (finCongr hfinrank i)⟩
    rw [hcomp, (exteriorPower.ιMulti k _).map_perm _ τ', Units.smul_def,
      ← Int.cast_smul_eq_zsmul k, hsign, one_smul]
  have hvol_inv : ∀ (g : G) (z : ⋀[k]^(Module.finrank k (MonoidAlgebra k G)) (MonoidAlgebra k G)),
      vol (exteriorPower.map _ (_root_.Representation.leftRegular k G g) z) = vol z := fun g z ↦ by
    have hz : bTop.repr z default • bG.topVector = z := by
      simpa [bTop, Module.Basis.topVector_eq_exteriorPower] using bTop.sum_repr z
    rw [← hz, map_smul, htop_fix g]
  -- Step 3: Deduce `G`-invariance of `pair` and conclude `Rep` isomorphism.
  have hpair_inv : ∀ (g : G) (x : ⋀[k]^b (MonoidAlgebra k G))
      (y : ⋀[k]^(n - b) (MonoidAlgebra k G)),
      pair (exteriorPower.map b (_root_.Representation.leftRegular k G g) x)
        (exteriorPower.map (n - b) (_root_.Representation.leftRegular k G g) y) = pair x y :=
    fun g x y ↦ by
      let z : ⋀[k]^(Module.finrank k (MonoidAlgebra k G)) (MonoidAlgebra k G) :=
        ⟨(x : ExteriorAlgebra k (MonoidAlgebra k G)) * (y : ExteriorAlgebra k (MonoidAlgebra k G)),
          hbl ▸ SetLike.mul_mem_graded x.2 y.2⟩
      have hz_map : ((exteriorPower.map b (_root_.Representation.leftRegular k G g) x :
            ExteriorAlgebra k (MonoidAlgebra k G)) *
          (exteriorPower.map (n - b) (_root_.Representation.leftRegular k G g) y :
            ExteriorAlgebra k (MonoidAlgebra k G))) =
          (exteriorPower.map _ (_root_.Representation.leftRegular k G g) z :
            ExteriorAlgebra k (MonoidAlgebra k G)) := by
        rw [exteriorPower.coe_map, exteriorPower.coe_map, exteriorPower.coe_map, ← map_mul]
      rw [exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq vol hbl _ _ _ hz_map,
        exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq vol hbl x y z rfl, hvol_inv g z]
  refine ⟨_root_.Rep.mkIso (.mk (LinearEquiv.ofBijective pair hpair_bij) fun g ↦
    LinearMap.ext fun x ↦ LinearMap.ext fun (y : ⋀[k]^(n - b) (MonoidAlgebra k G)) ↦ ?_)⟩
  change pair (((_root_.Representation.leftRegular k G).exteriorPower b g) x) y =
    pair x (((_root_.Representation.leftRegular k G).exteriorPower (n - b) g⁻¹) y)
  rw [_root_.Representation.exteriorPower_apply, _root_.Representation.exteriorPower_apply]
  have hy : y = exteriorPower.map (n - b) (_root_.Representation.leftRegular k G g)
      (exteriorPower.map (n - b) (_root_.Representation.leftRegular k G g⁻¹) y) := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id, exteriorPower.map_id,
      LinearMap.id_apply]
  conv_lhs => rw [hy]
  exact hpair_inv g x (exteriorPower.map (n - b) (_root_.Representation.leftRegular k G g⁻¹) y)

/-! ### 5. Concrete Characteristic-2 Specializations for `C₂` over `𝔽₂` -/

/-- **Concrete Poincaré duality specialization**: for `G = Multiplicative (ZMod 2)` over `ZMod 2`,
`⋀^1(𝔽₂[C₂]) ≅ (⋀^1(𝔽₂[C₂]))^*`. -/
theorem exteriorPower_leftRegular_dual_iso_zmod_two :
    Nonempty (_root_.Rep.of ((_root_.Representation.leftRegular (ZMod 2)
        (Multiplicative (ZMod 2))).exteriorPower 1) ≅
      (_root_.Rep.of ((_root_.Representation.leftRegular (ZMod 2)
        (Multiplicative (ZMod 2))).exteriorPower 1)).dual) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hG2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by rw [hcard, pow_one])
  obtain ⟨iso⟩ := exteriorPower_leftRegular_dual_iso Nat.prime_two (ZMod 2)
    (Multiplicative (ZMod 2)) hG2 (b := 1) (by omega)
  have hsub : Nat.card (Multiplicative (ZMod 2)) - 1 = 1 := by omega
  exact ⟨iso ≪≫ eqToIso (by rw [hsub])⟩

/-- **Concrete self-duality specialization**: for `G = Multiplicative (ZMod 2)` over `ZMod 2`,
`(Ind_⊥^{C₂} 𝔽₂)^* ≅ Ind_⊥^{C₂} 𝔽₂`. -/
theorem ind_trivial_dual_iso_zmod_two :
    Nonempty ((_root_.Rep.ind (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
        (_root_.Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2))).dual ≅
      _root_.Rep.ind (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
        (_root_.Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2))) :=
  ind_trivial_dual_iso (ZMod 2) (Multiplicative (ZMod 2)) ⊥

end Rep

end PaperLib
