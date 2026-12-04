/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity
public import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpacePermutation
public import PaperLib.RepresentationTheory.HeckeAlgebra.YoungCompositionSubgroup
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpaceSpectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.RingTheory.Semisimple.IsotypicTensor

/-!
# Quantum Schur–Weyl Duality: Bimodule Decomposition and Multiplicity Spaces

Develops the multiplicity-space API for `U_q(gl_n)` acting on
`Hom_{H_q(S_r)^op}(S, V^{⊗r})`, proves simplicity and pairwise non-isomorphism of multiplicity
spaces for non-isomorphic simple `H_q(S_r)^op`-modules under standard Lean axioms, verifies the
Dipper–James–Jimbo generic Specht spectrum directly for `r = 0` and `r = 2`, proves the full
Dipper–James–Jimbo generic split-semisimple Specht classification and tensor-space spectrum for
all `n, r : ℕ` via the seminormal Wedderburn decomposition, and deduces the full quantum
Schur–Weyl bimodule decomposition of `V^{⊗r}`, entirely under standard Lean axioms.
-/

public section

namespace HeckeAlgebra

universe u

open scoped DirectSum TensorProduct
open MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra QuantumGroup.UqGl

/-! ### 1. Multiplicity spaces and their `U_q(gl_n)`-module structure -/

private lemma reverseOp_smul_eq_jimbo' {F : Type*} [CommRing F] (q : Fˣ) (n r : ℕ)
    (h : TypeAHeckeAlgebra F q r) (v : (Fin r → Fin n) →₀ F) :
    reverseOpEquiv q r h • v = jimbo (Fin n) q h v := by
  let φ₁ : TypeAHeckeAlgebra F q r →ₐ[F] Module.End F ((Fin r → Fin n) →₀ F) :=
    (Algebra.lsmul F F ((Fin r → Fin n) →₀ F)).comp (reverseOpEquiv q r).toAlgHom
  have hEq : φ₁ = jimbo (Fin n) q := TypeAHeckeAlgebra.hom_ext fun i ↦ LinearMap.ext fun v ↦ by
    change reverseOpEquiv q r (T q i) • v = jimbo (Fin n) q (T q i) v
    rw [reverseOpEquiv_def, reverseOp_T]; exact op_T_smul_tensorSpace F q n r i v
  exact LinearMap.congr_fun (AlgHom.congr_fun hEq h) v

private lemma opLinearMap_mem_centralizer_jimbo {F : Type u} [Field F] {q : Fˣ} (n r : ℕ)
    (ψ : ((Fin r → Fin n) →₀ F) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)) :
    ψ.restrictScalars F ∈ Subalgebra.centralizer F (Set.range (jimbo (Fin n) q (n := r))) := by
  rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨h, rfl⟩
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.coe_restrictScalars]
  rw [← reverseOp_smul_eq_jimbo', ← reverseOp_smul_eq_jimbo', map_smul]

/-- The multiplicity space `Hom_{H_q(S_r)^op}(S, V^{⊗r})` of an `H_q(S_r)^op`-module `S` in
`V^{⊗r}`, equipped with its commuting `U_q(gl_n)`-module structure via postcomposition with
`QuantumGroup.UqGl.stdRepTensor`. -/
@[ext]
structure MultiplicitySpace (F : Type u) [Field F] {q : Fˣ}
    (hq : (q : F) - (q : F)⁻¹ ≠ 0) (n r : ℕ) (S : Type u) [AddCommGroup S] [Module F S]
    [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S] : Type u where
  /-- The underlying `H_q(S_r)^op`-linear homomorphism `S →ₗ V^{⊗r}`. -/
  toLinearMap : S →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)

section MultiplicitySpaceAPI

variable {F : Type u} [Field F] {q : Fˣ} {hq : (q : F) - (q : F)⁻¹ ≠ 0} {n r : ℕ} {S : Type u}
  [AddCommGroup S] [Module F S] [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]
  [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]

noncomputable instance instAddCommGroupMultiplicitySpace :
    AddCommGroup (MultiplicitySpace F hq n r S) where
  zero := ⟨0⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  neg f := ⟨-f.toLinearMap⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap⟩
  nsmul k f := ⟨k • f.toLinearMap⟩
  zsmul k f := ⟨k • f.toLinearMap⟩
  add_assoc _ _ _ := MultiplicitySpace.ext (add_assoc _ _ _)
  zero_add _ := MultiplicitySpace.ext (zero_add _)
  add_zero _ := MultiplicitySpace.ext (add_zero _)
  nsmul_zero _ := MultiplicitySpace.ext (zero_nsmul _)
  nsmul_succ _ _ := MultiplicitySpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := MultiplicitySpace.ext (zero_zsmul _)
  zsmul_succ' k f := MultiplicitySpace.ext <| by
    change ((k : ℤ) + 1) • f.toLinearMap = (k : ℤ) • f.toLinearMap + f.toLinearMap
    rw [add_zsmul, one_zsmul]
  zsmul_neg' k f := MultiplicitySpace.ext <| by
    change (Int.negSucc k) • f.toLinearMap = -(((k : ℤ) + 1) • f.toLinearMap)
    rw [Int.negSucc_eq, neg_zsmul]
  sub_eq_add_neg _ _ := MultiplicitySpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := MultiplicitySpace.ext (neg_add_cancel _)
  add_comm _ _ := MultiplicitySpace.ext (add_comm _ _)

noncomputable instance instModuleFieldMultiplicitySpace :
    Module F (MultiplicitySpace F hq n r S) where
  smul c f := ⟨c • f.toLinearMap⟩
  one_smul _ := MultiplicitySpace.ext (one_smul _ _)
  mul_smul _ _ _ := MultiplicitySpace.ext (mul_smul _ _ _)
  smul_zero _ := MultiplicitySpace.ext (smul_zero _)
  smul_add _ _ _ := MultiplicitySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := MultiplicitySpace.ext (add_smul _ _ _)
  zero_smul _ := MultiplicitySpace.ext (zero_smul _ _)

@[simp] theorem MultiplicitySpace.toLinearMap_zero :
    (0 : MultiplicitySpace F hq n r S).toLinearMap = 0 := by rfl

@[simp] theorem MultiplicitySpace.toLinearMap_add (f g : MultiplicitySpace F hq n r S) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by rfl

@[simp] theorem MultiplicitySpace.toLinearMap_smul_field (c : F)
    (f : MultiplicitySpace F hq n r S) :
    (c • f).toLinearMap = c • f.toLinearMap := by rfl

noncomputable instance instModuleUqGlMultiplicitySpace :
    Module (QuantumGroup.UqGl F q n) (MultiplicitySpace F hq n r S) where
  smul x f :=
    ⟨{ toFun := fun s ↦ stdRepTensor F hq n r x (f.toLinearMap s)
       map_add' := fun s₁ s₂ ↦ by rw [map_add, map_add]
       map_smul' := fun a s ↦ by
         simp only [RingHom.id_apply]
         obtain ⟨h, rfl⟩ := (reverseOpEquiv q r).surjective a
         have hEq : (Algebra.lsmul F F ((Fin r → Fin n) →₀ F)).comp
             (reverseOpEquiv q r).toAlgHom = jimbo (Fin n) q :=
           TypeAHeckeAlgebra.hom_ext fun i ↦ LinearMap.ext fun w ↦ by
             change reverseOpEquiv q r (T q i) • w = jimbo (Fin n) q (T q i) w
             rw [reverseOpEquiv_def, reverseOp_T]; exact op_T_smul_tensorSpace F q n r i w
         have h1 : reverseOpEquiv q r h • f.toLinearMap s =
             jimbo (Fin n) q h (f.toLinearMap s) :=
           LinearMap.congr_fun (AlgHom.congr_fun hEq h) (f.toLinearMap s)
         have h2 : reverseOpEquiv q r h • stdRepTensor F hq n r x (f.toLinearMap s) =
             jimbo (Fin n) q h (stdRepTensor F hq n r x (f.toLinearMap s)) :=
           LinearMap.congr_fun (AlgHom.congr_fun hEq h)
             (stdRepTensor F hq n r x (f.toLinearMap s))
         rw [f.toLinearMap.map_smul]
         change stdRepTensor F hq n r x (reverseOpEquiv q r h • f.toLinearMap s) =
           reverseOpEquiv q r h • stdRepTensor F hq n r x (f.toLinearMap s)
         rw [h1, h2]
         exact LinearMap.congr_fun (commute_stdRepTensor_jimbo hq x h).eq (f.toLinearMap s) }⟩
  one_smul f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    change stdRepTensor F hq n r 1 (f.toLinearMap s) = f.toLinearMap s
    rw [map_one, one_apply_eq_self]
  mul_smul x y f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    change stdRepTensor F hq n r (x * y) (f.toLinearMap s) =
      stdRepTensor F hq n r x (stdRepTensor F hq n r y (f.toLinearMap s))
    rw [map_mul, mul_apply_eq_comp]
  smul_zero x := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    change stdRepTensor F hq n r x ((0 : MultiplicitySpace F hq n r S).toLinearMap s) =
      (0 : MultiplicitySpace F hq n r S).toLinearMap s
    rw [MultiplicitySpace.toLinearMap_zero, LinearMap.zero_apply, map_zero]
  smul_add x f g := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    rw [MultiplicitySpace.toLinearMap_add, LinearMap.add_apply]
    change stdRepTensor F hq n r x ((f + g).toLinearMap s) =
      stdRepTensor F hq n r x (f.toLinearMap s) + stdRepTensor F hq n r x (g.toLinearMap s)
    rw [MultiplicitySpace.toLinearMap_add, LinearMap.add_apply, map_add]
  add_smul x y f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    rw [MultiplicitySpace.toLinearMap_add, LinearMap.add_apply]
    change stdRepTensor F hq n r (x + y) (f.toLinearMap s) =
      stdRepTensor F hq n r x (f.toLinearMap s) + stdRepTensor F hq n r y (f.toLinearMap s)
    rw [map_add, LinearMap.add_apply]
  zero_smul f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    change stdRepTensor F hq n r 0 (f.toLinearMap s) =
      (0 : MultiplicitySpace F hq n r S).toLinearMap s
    rw [map_zero, LinearMap.zero_apply, MultiplicitySpace.toLinearMap_zero, LinearMap.zero_apply]

@[simp] theorem MultiplicitySpace.toLinearMap_smul_uqGl (x : QuantumGroup.UqGl F q n)
    (f : MultiplicitySpace F hq n r S) (s : S) :
    (x • f).toLinearMap s = stdRepTensor F hq n r x (f.toLinearMap s) := by rfl

instance instIsScalarTowerMultiplicitySpace :
    IsScalarTower F (QuantumGroup.UqGl F q n) (MultiplicitySpace F hq n r S) where
  smul_assoc c x f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    rw [MultiplicitySpace.toLinearMap_smul_uqGl, MultiplicitySpace.toLinearMap_smul_field,
      LinearMap.smul_apply, MultiplicitySpace.toLinearMap_smul_uqGl, map_smul,
      LinearMap.smul_apply]

/-- Canonical `F`-linear equivalence identifying `MultiplicitySpace` with the underlying
`H_q(S_r)^op`-linear hom space. -/
def MultiplicitySpace.equivLinearMap :
    MultiplicitySpace F hq n r S ≃ₗ[F]
      (S →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)) where
  toFun := MultiplicitySpace.toLinearMap
  invFun := MultiplicitySpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem MultiplicitySpace.equivLinearMap_apply (f : MultiplicitySpace F hq n r S) :
    MultiplicitySpace.equivLinearMap f = f.toLinearMap := by rfl

@[simp] theorem MultiplicitySpace.equivLinearMap_symm_apply
    (f : S →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)) :
    (MultiplicitySpace.equivLinearMap (hq := hq) (n := n)).symm f = ⟨f⟩ := by rfl

end MultiplicitySpaceAPI

/-- For a transcendental parameter `q`, every nontrivial multiplicity space of a simple
`H_q(S_r)^op`-module `S` in `V^{⊗r}` is a simple `U_q(gl_n)`-module. -/
theorem isSimpleModule_multiplicitySpace
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    (n r : ℕ) {S : Type u} [AddCommGroup S] [Module F S]
    [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]
    [IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S]
    [Nontrivial (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r S)] :
    IsSimpleModule (QuantumGroup.UqGl F q n)
      (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r S) := by
  have : IsSemisimpleRing (TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
    isSemisimpleRing_typeAHeckeAlgebra_op_of_transcendental hq r
  rw [isSimpleModule_iff]; refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right; rw [eq_top_iff]; intro g _
    obtain ⟨f, hfN, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hfl0 : f.toLinearMap ≠ 0 := fun h ↦ hf0 (MultiplicitySpace.ext h)
    have hfinj : Function.Injective f.toLinearMap :=
      (LinearMap.injective_or_eq_zero f.toLinearMap).resolve_right hfl0
    obtain ⟨K, hK⟩ := exists_isCompl (LinearMap.range f.toLinearMap)
    let eS : S ≃ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] LinearMap.range f.toLinearMap :=
      LinearEquiv.ofInjective f.toLinearMap hfinj
    let ρ : ((Fin r → Fin n) →₀ F) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] S :=
      eS.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hK)
    have hρf : ∀ s : S, ρ (f.toLinearMap s) = s := fun s ↦ by
      have hproj : Submodule.projectionOnto _ _ hK (f.toLinearMap s) = eS s :=
        Submodule.projectionOnto_apply_left hK ⟨f.toLinearMap s, ⟨s, rfl⟩⟩
      change eS.symm (Submodule.projectionOnto _ _ hK (f.toLinearMap s)) = s
      rw [hproj, eS.symm_apply_apply]
    let ψ : ((Fin r → Fin n) →₀ F) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F) :=
      g.toLinearMap.comp ρ
    have hψ_mem : ψ.restrictScalars F ∈
        (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range := by
      rw [← centralizer_jimbo_eq_range_stdRepTensor hq n r]
      exact opLinearMap_mem_centralizer_jimbo n r ψ
    obtain ⟨x, hx⟩ := hψ_mem
    change stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r x = ψ.restrictScalars F at hx
    have hxg : x • f = g := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
      rw [MultiplicitySpace.toLinearMap_smul_uqGl, hx]
      change g.toLinearMap (ρ (f.toLinearMap s)) = g.toLinearMap s
      rw [hρf]
    exact hxg ▸ N.smul_mem x hfN

/-- For a transcendental parameter `q`, non-isomorphic simple `H_q(S_r)^op`-modules yield
non-isomorphic `U_q(gl_n)`-multiplicity spaces whenever the first multiplicity space is
nontrivial. -/
theorem not_nonempty_linearEquiv_multiplicitySpace
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    (n r : ℕ) {S₁ S₂ : Type u}
    [AddCommGroup S₁] [Module F S₁] [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₁]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₁]
    [IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₁]
    [AddCommGroup S₂] [Module F S₂] [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₂]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₂]
    [IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ S₂]
    (hne : ¬ Nonempty (S₁ ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] S₂))
    [Nontrivial (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r S₁)] :
    ¬ Nonempty (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r S₁
        ≃ₗ[QuantumGroup.UqGl F q n]
      MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r S₂) := by
  rintro ⟨e⟩
  have : IsSemisimpleRing (TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
    isSemisimpleRing_typeAHeckeAlgebra_op_of_transcendental hq r
  let I₁ := isotypicComponent (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) S₁
  obtain ⟨K, hK⟩ := exists_isCompl I₁
  let p : ((Fin r → Fin n) →₀ F) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F) :=
    I₁.subtype.comp (Submodule.projectionOnto _ _ hK)
  have hp_mem : p.restrictScalars F ∈
      (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range := by
    rw [← centralizer_jimbo_eq_range_stdRepTensor hq n r]
    exact opLinearMap_mem_centralizer_jimbo n r p
  obtain ⟨x, hx⟩ := hp_mem
  change stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r x = p.restrictScalars F at hx
  obtain ⟨f, hf0⟩ := exists_ne (0 : MultiplicitySpace F
    (sub_inv_ne_zero_of_transcendental hq) n r S₁)
  have hxf : x • f = f := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    rw [MultiplicitySpace.toLinearMap_smul_uqGl, hx]
    have hmem : f.toLinearMap s ∈ I₁ := f.toLinearMap.apply_mem_isotypicComponent s
    change (Submodule.projectionOnto _ _ hK (f.toLinearMap s) : (Fin r → Fin n) →₀ F) =
      f.toLinearMap s
    rw [Submodule.projectionOnto_apply_left hK ⟨f.toLinearMap s, hmem⟩]
  have hxef : x • e f = 0 := MultiplicitySpace.ext <| LinearMap.ext fun s ↦ by
    rw [MultiplicitySpace.toLinearMap_smul_uqGl, hx, MultiplicitySpace.toLinearMap_zero,
      LinearMap.zero_apply]
    have h1 : p ((e f).toLinearMap s) ∈ I₁ :=
      (Submodule.projectionOnto _ _ hK ((e f).toLinearMap s)).2
    have h2 : p ((e f).toLinearMap s) ∈
        isotypicComponent (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) S₂ :=
      (p.comp (e f).toLinearMap).apply_mem_isotypicComponent s
    have hdisj : Disjoint I₁
        (isotypicComponent (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) S₂) :=
      TauCeti.disjoint_isotypicComponent (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F)
        S₁ S₂ hne
    have hmem : p ((e f).toLinearMap s) ∈ I₁ ⊓
        isotypicComponent (TypeAHeckeAlgebra F q r)ᵐᵒᵖ ((Fin r → Fin n) →₀ F) S₂ := ⟨h1, h2⟩
    rwa [hdisj.eq_bot] at hmem
  have hef0 : e f = 0 := by rw [← hxf, map_smul, hxef]
  exact hf0 (e.injective (by rw [hef0, map_zero]))

/-! ### 2. Partition-bounded identification -/

/-- Canonical identification of `PartitionBounded n r` with the subtype of partitions of `r`
having at most `n` parts. -/
def partitionBoundedEquivSubtype (n r : ℕ) :
    PartitionBounded n r ≃ {lam : r.Partition // lam.parts.card ≤ n} :=
  Equiv.refl _

@[simp] theorem partitionBoundedEquivSubtype_apply (n r : ℕ) (p : PartitionBounded n r) :
    partitionBoundedEquivSubtype n r p = p := by rfl

@[simp] theorem partitionBoundedEquivSubtype_symm_apply (n r : ℕ)
    (p : {lam : r.Partition // lam.parts.card ≤ n}) :
    (partitionBoundedEquivSubtype n r).symm p = p := by rfl

/-! ### 3. Direct base-case verifications (`r = 0` and `r = 2`, standard Lean axioms) -/

private lemma isSimpleModule_of_finrank_eq_one {F A M : Type*} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    (h1 : Module.finrank F M = 1) : IsSimpleModule A M := by
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (h1 ▸ zero_lt_one)
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (h1 ▸ zero_lt_one)
  rw [isSimpleModule_iff]; refine ⟨fun N ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h1 ▸ Submodule.finrank_le (N.restrictScalars F))
    with h0 | h1'
  · left; rw [Submodule.eq_bot_iff]; intro x hx
    have : Subsingleton (N.restrictScalars F) := Module.finrank_zero_iff.mp h0
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N.restrictScalars F) 0)
  · right; have htop := Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)
    rw [Submodule.eq_top_iff']; intro x; change x ∈ N.restrictScalars F; rw [htop]; trivial

private lemma isSchurSplit_of_finrank_eq_one {F A M : Type*} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    (h1 : Module.finrank F M = 1) : Module.IsSchurSplit F A M := by
  have hS : IsSimpleModule A M := isSimpleModule_of_finrank_eq_one h1
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (h1 ▸ zero_lt_one)
  rw [Module.isSchurSplit_iff_forall_exists_smul]; refine ⟨hS, fun f ↦ ?_⟩
  have := hS.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hspan : Submodule.span F ({v} : Set M) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top (x := f v))
  refine ⟨c, fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top (x := w))
  rw [LinearMap.map_smul_of_tower, ← hc, smul_comm]

/-- Direct verification (under standard Lean axioms) of the generic split-semisimple Specht
classification and tensor-space spectrum for `r = 0` and all `n : ℕ`. -/
theorem typeAHeckeAlgebra_tensorSpace_spectrum_zero
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (_hq : Transcendental ℚ (q : F)) (n : ℕ) :
    ∃ S : (0 : ℕ).Partition →
        Submodule (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ,
      (∀ lam : (0 : ℕ).Partition,
        Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ (S lam)) ∧
      (∀ lam mu : (0 : ℕ).Partition,
        Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ] S mu) → lam = mu) ∧
      (∀ M : Submodule (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ
          (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ,
        IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ M →
        ∃ lam : (0 : ℕ).Partition,
          Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ] M)) ∧
      (∀ lam : (0 : ℕ).Partition,
        Nontrivial (S lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q 0)ᵐᵒᵖ] ((Fin 0 → Fin n) →₀ F)) ↔
          lam.parts.card ≤ n) := by
  let H := (TypeAHeckeAlgebra F q 0)ᵐᵒᵖ
  have hfin : Module.finrank F H = 1 := by
    rw [(MulOpposite.opLinearEquiv F (M := TypeAHeckeAlgebra F q 0)).symm.finrank_eq,
      Module.finrank_eq_card_basis (basisTw q (permCoxeterSystem 0)), Fintype.card_perm,
      Fintype.card_fin, Nat.factorial_zero]
  have hSimpleH : IsSimpleModule H H := isSimpleModule_of_finrank_eq_one hfin
  have hSchurTop : Module.IsSchurSplit F H (⊤ : Submodule H H) :=
    isSchurSplit_of_finrank_eq_one ((Submodule.topEquiv.restrictScalars F).finrank_eq.trans hfin)
  have hparts0 : ∀ lam : (0 : ℕ).Partition, lam.parts = 0 := fun lam ↦
    Multiset.eq_zero_of_forall_notMem fun a ha ↦
      (lam.parts_pos ha).ne' (Nat.eq_zero_of_le_zero (lam.parts_sum ▸ Multiset.le_sum_of_mem ha))
  refine ⟨fun _ ↦ ⊤, fun _ ↦ hSchurTop, fun lam mu _ ↦ by ext; rw [hparts0 lam, hparts0 mu],
    fun M hM ↦ ?_, fun lam ↦ ?_⟩
  · have hMtop : M = ⊤ := (eq_bot_or_eq_top M).resolve_left fun hbot ↦
      (not_nontrivial_iff_subsingleton.mpr (by subst hbot; infer_instance))
        (IsSimpleModule.nontrivial H M)
    exact ⟨Nat.Partition.ofSums 0 0 rfl, ⟨LinearEquiv.ofEq ⊤ M hMtop.symm⟩⟩
  · simp only [hparts0 lam, Multiset.card_zero, Nat.zero_le, iff_true]
    let f : (⊤ : Submodule H H) →ₗ[H] ((Fin 0 → Fin n) →₀ F) :=
      (LinearMap.toSpanSingleton H _ (Finsupp.single Fin.elim0 1)).comp (⊤ : Submodule H H).subtype
    exact ⟨⟨f, 0, fun h ↦ by have h1 := LinearMap.congr_fun h ⟨1, trivial⟩; simp [f] at h1⟩⟩

private lemma partition_two_cases (lam : (2 : ℕ).Partition) :
    lam.parts = {2} ∨ lam.parts = {1, 1} := by
  by_cases h2 : 2 ∈ lam.parts
  · left
    have hsum : (lam.parts.erase 2).sum = 0 := by
      have := Multiset.sum_cons 2 (lam.parts.erase 2)
      rw [Multiset.cons_erase h2, lam.parts_sum] at this; omega
    have h0 : lam.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦
      (lam.parts_pos (Multiset.mem_of_mem_erase ha)).ne'
        (Nat.eq_zero_of_le_zero (hsum ▸ Multiset.le_sum_of_mem ha))
    rw [← Multiset.cons_erase h2, h0]; rfl
  · right
    have hall : ∀ a ∈ lam.parts, a = 1 := fun a ha ↦ by
      have := lam.parts_pos ha; have := lam.parts_sum ▸ Multiset.le_sum_of_mem ha
      have : a ≠ 2 := fun h ↦ h2 (h ▸ ha); omega
    have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hcard : lam.parts.card = 2 := by
      have := lam.parts_sum; rwa [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    rw [hrep, hcard]; rfl

/-- Direct verification (under standard Lean axioms) of the generic split-semisimple Specht
classification and tensor-space spectrum for `r = 2` and all `n : ℕ`. -/
theorem typeAHeckeAlgebra_tensorSpace_spectrum_two
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F)) (n : ℕ) :
    ∃ S : (2 : ℕ).Partition →
        Submodule (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ,
      (∀ lam : (2 : ℕ).Partition,
        Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ (S lam)) ∧
      (∀ lam mu : (2 : ℕ).Partition,
        Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ] S mu) → lam = mu) ∧
      (∀ M : Submodule (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ
          (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ,
        IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ M →
        ∃ lam : (2 : ℕ).Partition,
          Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ] M)) ∧
      (∀ lam : (2 : ℕ).Partition,
        Nontrivial (S lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q 2)ᵐᵒᵖ] ((Fin 2 → Fin n) →₀ F)) ↔
          lam.parts.card ≤ n) := by
  let H := TypeAHeckeAlgebra F q 2
  let d : F := (q : F) + ((q⁻¹ : Fˣ) : F)
  have hd : d ≠ 0 := fun h0 ↦ hq ⟨Polynomial.X ^ 2 + 1, fun hp ↦ by
      have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hp; simp at this, by
      have hmul := congrArg ((q : F) * ·) h0
      simp only [d, mul_add, mul_zero, Units.val_inv_eq_inv_val, mul_inv_cancel₀ q.ne_zero] at hmul
      simpa [sq] using hmul⟩
  let ep : Hᵐᵒᵖ := op (d⁻¹ • (T q 0 + algebraMap F H ((q⁻¹ : Fˣ) : F)))
  let em : Hᵐᵒᵖ := op (d⁻¹ • (algebraMap F H (q : F) - T q 0))
  have hep_add_em : ep + em = 1 := unop_injective <| by
    simp only [ep, em, unop_add, unop_op, unop_one, ← smul_add]
    rw [show (T q 0 + algebraMap F H ((q⁻¹ : Fˣ) : F)) + (algebraMap F H (q : F) - T q 0) =
        algebraMap F H d by simp only [d, map_add]; abel,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hquad := T_sub_algebraMap_mul_T_add_algebraMap_eq_zero (R := F) (q := q) (n := 2) 0
  have hT_ep : op (T q (0 : Fin (2 - 1))) * ep = (q : F) • ep := unop_injective <| by
    simp only [ep, unop_mul, unop_op, unop_smul, smul_mul_assoc]
    rw [smul_comm (q : F) d⁻¹]; congr 1
    apply sub_eq_zero.mp
    rw [Algebra.smul_def,
      (commute_of_le_two (le_refl 2) (T q 0 + algebraMap F H ((q⁻¹ : Fˣ) : F)) (T q 0)).eq,
      ← sub_mul]
    exact hquad
  have hT_em : op (T q (0 : Fin (2 - 1))) * em = (-((q⁻¹ : Fˣ) : F)) • em := unop_injective <| by
    simp only [em, unop_mul, unop_op, unop_smul, smul_mul_assoc]
    rw [smul_comm (-((q⁻¹ : Fˣ) : F)) d⁻¹]; congr 1
    have h0 : (algebraMap F H (q : F) - T q 0) * (T q 0 + algebraMap F H ((q⁻¹ : Fˣ) : F)) = 0 := by
      rw [← neg_sub (T q 0), neg_mul, hquad, neg_zero]
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def] at h0
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  have hep_em : ep * em = 0 := unop_injective <| by
    simp only [ep, em, unop_mul, unop_op, unop_zero, smul_mul_assoc, mul_smul_comm]
    rw [← neg_sub (T q 0), neg_mul, hquad, neg_zero, smul_zero, smul_zero]
  have hem_ep : em * ep = 0 := unop_injective <| by
    simp only [ep, em, unop_mul, unop_op, unop_zero, smul_mul_assoc, mul_smul_comm]
    rw [(commute_of_le_two (le_refl 2) _ _).eq, ← neg_sub (T q 0), neg_mul, hquad, neg_zero,
      smul_zero, smul_zero]
  have hep_sq : ep * ep = ep := by
    have h := congrArg (ep * ·) hep_add_em
    rwa [mul_add, mul_one, hep_em, add_zero] at h
  have hem_sq : em * em = em := by
    have h := congrArg (em * ·) hep_add_em
    rwa [mul_add, mul_one, hem_ep, zero_add] at h
  let cs := permCoxeterSystem 2
  have hT_b : T q (0 : Fin (2 - 1)) = basisTw q cs (cs.simple 0) := by rw [coe_basisTw, Tw_simple]
  have h1_b : (1 : H) = basisTw q cs 1 := by rw [coe_basisTw, Tw_one]
  have hep_ne : ep ≠ 0 := fun h0 ↦ inv_ne_zero hd <| by
    have hr := congrArg (fun x ↦ (basisTw q cs).repr (unop x) (cs.simple 0)) h0
    simp only [ep, unop_op, unop_zero, map_smul, map_add, map_zero, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, hT_b, h1_b,
      Algebra.algebraMap_eq_smul_one, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_apply] at hr
    simpa [(cs.simple_ne_one 0).symm] using hr
  have hem_ne : em ≠ 0 := fun h0 ↦ inv_ne_zero hd <| by
    have hr := congrArg (fun x ↦ (basisTw q cs).repr (unop x) (cs.simple 0)) h0
    simp only [em, unop_op, unop_zero, map_smul, map_sub, map_zero, Finsupp.smul_apply,
      Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply, hT_b, h1_b,
      Algebra.algebraMap_eq_smul_one, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_apply] at hr
    simpa [(cs.simple_ne_one 0).symm] using hr
  have hdecomp : ∀ a : Hᵐᵒᵖ, ∃ c₁ c₂ : F, a = c₁ • 1 + c₂ • op (T q (0 : Fin (2 - 1))) := fun a ↦ by
    let b := basisTw q cs
    refine ⟨b.repr (unop a) 1, b.repr (unop a) (cs.simple 0), ?_⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, cs.simple 0} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hne := cs.simple_ne_one 0
      have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
        rw [Fintype.card_perm, Fintype.card_fin]; rfl
      by_contra h; push Not at h
      have h3 : ({1, cs.simple 0, σ} : Finset (Equiv.Perm (Fin 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne.symm, h.1.symm]),
          Finset.card_insert_of_notMem (by simp [h.2.symm]), Finset.card_singleton]
      exact absurd (h3 ▸ Finset.card_le_univ _) (by omega)
    have hsum := congrArg op (b.sum_repr (unop a)).symm
    rw [op_unop, huniv, Finset.sum_pair (cs.simple_ne_one 0).symm, op_add, op_smul, op_smul,
      ← h1_b, ← hT_b] at hsum
    exact hsum
  have hmul_ep : ∀ a : Hᵐᵒᵖ, ∃ c : F, a * ep = c • ep := fun a ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := hdecomp a
    exact ⟨c₁ + c₂ * (q : F), by
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hT_ep, smul_smul, add_smul]⟩
  have hmul_em : ∀ a : Hᵐᵒᵖ, ∃ c : F, a * em = c • em := fun a ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := hdecomp a
    exact ⟨c₁ + c₂ * (-((q⁻¹ : Fˣ) : F)), by
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hT_em, smul_smul, add_smul]⟩
  let Ip : Submodule Hᵐᵒᵖ Hᵐᵒᵖ := Ideal.span {ep}; let Im : Submodule Hᵐᵒᵖ Hᵐᵒᵖ := Ideal.span {em}
  have hfin_I : ∀ (e : Hᵐᵒᵖ), e ≠ 0 → (∀ a : Hᵐᵒᵖ, ∃ c : F, a * e = c • e) →
      Module.finrank F (Ideal.span ({e} : Set Hᵐᵒᵖ)) = 1 := fun e he hmul ↦ by
    have hEq : (Ideal.span ({e} : Set Hᵐᵒᵖ)).restrictScalars F = Submodule.span F {e} :=
      le_antisymm (fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; obtain ⟨c, hc⟩ := hmul a
        rw [smul_eq_mul, hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
    change Module.finrank F ((Ideal.span ({e} : Set Hᵐᵒᵖ)).restrictScalars F) = 1
    rw [hEq, finrank_span_singleton he]
  have hfin_Ip : Module.finrank F Ip = 1 := hfin_I ep hep_ne hmul_ep
  have hfin_Im : Module.finrank F Im = 1 := hfin_I em hem_ne hmul_em
  have hSimpleIp : IsSimpleModule Hᵐᵒᵖ Ip := isSimpleModule_of_finrank_eq_one hfin_Ip
  have hSimpleIm : IsSimpleModule Hᵐᵒᵖ Im := isSimpleModule_of_finrank_eq_one hfin_Im
  have hSchurIp : Module.IsSchurSplit F Hᵐᵒᵖ Ip := isSchurSplit_of_finrank_eq_one hfin_Ip
  have hSchurIm : Module.IsSchurSplit F Hᵐᵒᵖ Im := isSchurSplit_of_finrank_eq_one hfin_Im
  have hne_Ip_Im : ¬ Nonempty (Ip ≃ₗ[Hᵐᵒᵖ] Im) := fun ⟨e⟩ ↦ by
    let ep' : Ip := ⟨ep, Ideal.subset_span rfl⟩
    have h1 : op (T q (0 : Fin (2 - 1))) • e ep' = (q : F) • e ep' := calc
      op (T q (0 : Fin (2 - 1))) • e ep' = e (op (T q (0 : Fin (2 - 1))) • ep') :=
        (e.map_smul _ _).symm
      _ = e ((q : F) • ep') := congrArg e (Subtype.ext hT_ep)
      _ = (q : F) • e ep' := (e.restrictScalars F).map_smul _ _
    have h2 : op (T q (0 : Fin (2 - 1))) • e ep' = (-((q⁻¹ : Fˣ) : F)) • e ep' := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (e ep').2; obtain ⟨c, hc⟩ := hmul_em a
      apply Subtype.ext; change op (T q 0) * (e ep').1 = (-((q⁻¹ : Fˣ) : F)) • (e ep').1
      rw [← ha, smul_eq_mul, hc, mul_smul_comm, hT_em, smul_comm]
    have hsub : d • e ep' = 0 := by
      rw [show d = (q : F) - (-((q⁻¹ : Fˣ) : F)) by simp [d], sub_smul, sub_eq_zero]
      exact h1.symm.trans h2
    exact hep_ne (congrArg Subtype.val (e.injective
      (((smul_eq_zero.mp hsub).resolve_left hd).trans (map_zero e).symm)))
  have hclassify : ∀ (N : Type u) [AddCommGroup N] [Module Hᵐᵒᵖ N] [IsSimpleModule Hᵐᵒᵖ N],
      Nonempty (Ip ≃ₗ[Hᵐᵒᵖ] N) ∨ Nonempty (Im ≃ₗ[Hᵐᵒᵖ] N) := fun N _ _ _ ↦ by
    have mkIso : ∀ (I : Submodule Hᵐᵒᵖ Hᵐᵒᵖ) [IsSimpleModule Hᵐᵒᵖ I] (e : Hᵐᵒᵖ) (he : e ∈ I)
        (v : N), e • v ≠ 0 → Nonempty (I ≃ₗ[Hᵐᵒᵖ] N) := fun I _ e he v hv ↦ by
      let φ : I →ₗ[Hᵐᵒᵖ] N := (LinearMap.toSpanSingleton Hᵐᵒᵖ N v).comp I.subtype
      have hφ0 : φ ≠ 0 := fun h ↦ hv (by simpa [φ] using LinearMap.congr_fun h ⟨e, he⟩)
      exact ⟨LinearEquiv.ofBijective φ
        ⟨(LinearMap.injective_or_eq_zero φ).resolve_right hφ0,
         (LinearMap.surjective_or_eq_zero φ).resolve_right hφ0⟩⟩
    have : Nontrivial N := IsSimpleModule.nontrivial Hᵐᵒᵖ N
    obtain ⟨v, hv⟩ := exists_ne (0 : N)
    by_cases hp : ep • v ≠ 0
    · exact Or.inl (mkIso Ip ep (Ideal.subset_span rfl) v hp)
    · exact Or.inr (mkIso Im em (Ideal.subset_span rfl) v fun h ↦
        hv (by rw [← one_smul Hᵐᵒᵖ v, ← hep_add_em, add_smul, not_not.mp hp, h, add_zero]))
  let S : (2 : ℕ).Partition → Submodule Hᵐᵒᵖ Hᵐᵒᵖ := fun lam ↦ if lam.parts.card = 1 then Ip else Im
  refine ⟨S, fun lam ↦ by
      by_cases hcard : lam.parts.card = 1
      · have hS : S lam = Ip := ite_eq_left_iff.mpr fun hc ↦ absurd hcard hc
        rw [hS]; exact hSchurIp
      · have hS : S lam = Im := ite_eq_right_iff.mpr fun hc ↦ absurd hc hcard
        rw [hS]; exact hSchurIm,
    fun lam mu h ↦ ?_, fun M hM ↦ ?_, fun lam ↦ ?_⟩
  · rcases partition_two_cases lam with hlam | hlam <;> rcases partition_two_cases mu with hmu | hmu
    · exact Nat.Partition.ext (hlam.trans hmu.symm)
    · exfalso
      have hS1 : S lam = Ip :=
        ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [hlam, Multiset.card_singleton]) hc
      have hS2 : S mu = Im :=
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [hmu, Multiset.card_pair]; decide)
      rw [hS1, hS2] at h; exact hne_Ip_Im h
    · exfalso
      have hS1 : S lam = Im :=
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [hlam, Multiset.card_pair]; decide)
      have hS2 : S mu = Ip :=
        ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [hmu, Multiset.card_singleton]) hc
      rw [hS1, hS2] at h; exact hne_Ip_Im ⟨h.some.symm⟩
    · exact Nat.Partition.ext (hlam.trans hmu.symm)
  · rcases hclassify M with he | he
    · let p : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {2} (by decide)
      have hp : p.parts.card = 1 := by
        have hparts : p.parts = {2} := by
          dsimp [p]; rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
          intro a ha; simp only [Multiset.mem_singleton] at ha; omega
        rw [hparts, Multiset.card_singleton]
      have hSp : S p = Ip := ite_eq_left_iff.mpr fun hc ↦ absurd hp hc
      refine ⟨p, ?_⟩; rw [hSp]; exact he
    · let p : (2 : ℕ).Partition := Nat.Partition.ofSums 2 {1, 1} (by decide)
      have hp : p.parts.card ≠ 1 := by
        have hparts : p.parts = {1, 1} := by
          dsimp [p]; rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
          intro a ha; simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha; omega
        rw [hparts, Multiset.card_pair]; decide
      have hSp : S p = Im := ite_eq_right_iff.mpr fun hc ↦ absurd hc hp
      refine ⟨p, ?_⟩; rw [hSp]; exact he
  · have hnt_iff : ∀ (e : Hᵐᵒᵖ), e * e = e →
        (Nontrivial ((Ideal.span ({e} : Set Hᵐᵒᵖ)) →ₗ[Hᵐᵒᵖ] ((Fin 2 → Fin n) →₀ F)) ↔
          ∃ v : (Fin 2 → Fin n) →₀ F, e • v ≠ 0) := fun e he2 ↦
      ⟨fun _ ↦ by
        obtain ⟨f, hf0⟩ := exists_ne
          (0 : Ideal.span ({e} : Set Hᵐᵒᵖ) →ₗ[Hᵐᵒᵖ] ((Fin 2 → Fin n) →₀ F))
        have hfe : f ⟨e, Ideal.subset_span rfl⟩ ≠ 0 := fun h0 ↦ hf0 <|
          LinearMap.ext fun ⟨x, hx⟩ ↦ by
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
            have hx' : (⟨a • e, hx⟩ : Ideal.span ({e} : Set Hᵐᵒᵖ)) =
                a • (⟨e, Ideal.subset_span rfl⟩ : Ideal.span ({e} : Set Hᵐᵒᵖ)) := rfl
            rw [hx', map_smul, h0, smul_zero, LinearMap.zero_apply]
        refine ⟨f ⟨e, Ideal.subset_span rfl⟩, ?_⟩
        rw [← map_smul]; convert hfe using 2; exact Subtype.ext he2,
       fun ⟨v, hv⟩ ↦ ⟨⟨(LinearMap.toSpanSingleton Hᵐᵒᵖ _ v).comp (Ideal.span _).subtype, 0,
        fun h ↦ hv (by simpa using LinearMap.congr_fun h ⟨e, Ideal.subset_span rfl⟩)⟩⟩⟩
    have hT_single : ∀ w : Fin 2 → Fin n, op (T q (0 : Fin (2 - 1))) • Finsupp.single w (1 : F) =
        KnotTheory.jimboGenerator q (0 : Fin 2) (1 : Fin 2) (Finsupp.single w 1) := fun w ↦ by
      have hs0 : BraidGroup.strand (n := 2) 0 = 0 := Fin.ext (BraidGroup.val_strand 0)
      have hs1 : BraidGroup.strandSucc (n := 2) 0 = 1 := Fin.ext (BraidGroup.val_strandSucc 0)
      rw [op_T_smul_tensorSpace, jimbo_T, hs0, hs1]
    rcases partition_two_cases lam with hlam | hlam
    · have hS : S lam = Ip :=
        ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [hlam, Multiset.card_singleton]) hc
      rw [hS, hnt_iff ep hep_sq, hlam, Multiset.card_singleton]
      refine ⟨fun ⟨v, hv⟩ ↦ by
        by_contra hn; push Not at hn; obtain rfl : n = 0 := by omega
        have : IsEmpty (Fin 2 → Fin 0) := ⟨fun w ↦ Fin.elim0 (w 0)⟩
        exact hv (Subsingleton.elim _ _), fun hn1 ↦ ?_⟩
      let w : Fin 2 → Fin n := fun _ ↦ ⟨0, by omega⟩
      refine ⟨Finsupp.single w (1 : F), ?_⟩
      have hwT : op (T q (0 : Fin (2 - 1))) • Finsupp.single w (1 : F) =
          (q : F) • Finsupp.single w 1 := by
        rw [hT_single, KnotTheory.jimboGenerator_single_one]; simp [w]
      have hepv : ep • Finsupp.single w (1 : F) = Finsupp.single w 1 := by
        change (d⁻¹ • (op (T q 0) + algebraMap F Hᵐᵒᵖ ((q⁻¹ : Fˣ) : F))) •
            Finsupp.single w (1 : F) = _
        rw [smul_assoc, add_smul, hwT, algebraMap_smul, ← add_smul, smul_smul,
          inv_mul_cancel₀ hd, one_smul]
      rw [hepv]; exact Finsupp.single_ne_zero.mpr one_ne_zero
    · have hS : S lam = Im :=
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by rw [hlam, Multiset.card_pair]; decide)
      rw [hS, hnt_iff em hem_sq, hlam, Multiset.card_pair]
      refine ⟨fun ⟨v, hv⟩ ↦ by
        by_contra hn; push Not at hn
        have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
        have hall0 : ∀ w : Fin 2 → Fin n, em • Finsupp.single w (1 : F) = 0 := fun w ↦ by
          have hwT : op (T q (0 : Fin (2 - 1))) • Finsupp.single w (1 : F) =
              (q : F) • Finsupp.single w 1 := by
            rw [hT_single, KnotTheory.jimboGenerator_single_one]
            simp [Subsingleton.elim (w 0) (w 1)]
          change (d⁻¹ • (algebraMap F Hᵐᵒᵖ (q : F) - op (T q 0))) • Finsupp.single w (1 : F) = 0
          rw [smul_assoc, sub_smul, algebraMap_smul, hwT, sub_self, smul_zero]
        suffices h0 : em • v = 0 from hv h0
        clear hv
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [smul_add, hx, hy, add_zero]
        | single w c =>
          rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, smul_comm, hall0 w, smul_zero],
        fun hn2 ↦ ?_⟩
      let w : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩]
      refine ⟨Finsupp.single w (1 : F), fun h0 ↦ ?_⟩
      have hwT : op (T q (0 : Fin (2 - 1))) • Finsupp.single w (1 : F) =
          Finsupp.single (w ∘ Equiv.swap (0 : Fin 2) 1) 1 := by
        rw [hT_single, KnotTheory.jimboGenerator_single_one]
        simp [w, show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff],
          show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp [Fin.lt_def]]
      have hemv : em • Finsupp.single w (1 : F) = d⁻¹ • ((q : F) • Finsupp.single w 1 -
          Finsupp.single (w ∘ Equiv.swap (0 : Fin 2) 1) 1) := by
        change (d⁻¹ • (algebraMap F Hᵐᵒᵖ (q : F) - op (T q 0))) • Finsupp.single w (1 : F) = _
        rw [smul_assoc, sub_smul, algebraMap_smul, hwT]
      have hwne : w ∘ Equiv.swap (0 : Fin 2) 1 ≠ w := fun h ↦ by
        have := congrFun h 0; simp [w, Fin.ext_iff] at this
      have hval := congrArg (fun f : (Fin 2 → Fin n) →₀ F ↦ f w) (hemv.symm.trans h0)
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_apply, hwne, ↓reduceIte, smul_eq_mul, mul_one, sub_zero,
        Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero] at hval
      exact hval.elim (inv_ne_zero hd) q.ne_zero

/-! ### 4. Dipper–James–Jimbo generic Specht spectrum -/

/-- Dipper–James–Jimbo generic split-semisimple Specht classification and tensor-space spectrum
for the type-A Hecke algebra, proved unconditionally under standard Lean axioms via the
seminormal Wedderburn decomposition and parabolic symmetrizer/antisymmetrizer actions.

Citation: R. Dipper and G. James (1986), "Representations of Hecke algebras of general linear
groups", Proc. London Math. Soc. (3) 52, 20-52, Theorem 7.6; R. Dipper and G. James (1989),
"The q-Schur algebra", Proc. London Math. Soc. (3) 59, 23-50, Theorem 8.8; M. Jimbo (1986),
"A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation", Lett. Math. Phys.
11(3), 247-252, Proposition 2. -/
theorem dipperJames_typeAHeckeAlgebra_tensorSpace_spectrum
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    (n r : ℕ) :
    ∃ S : r.Partition →
        Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ,
      (∀ lam : r.Partition,
        Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (S lam)) ∧
      (∀ lam mu : r.Partition,
        Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] S mu) → lam = mu) ∧
      (∀ M : Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ
          (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ,
        IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M →
        ∃ lam : r.Partition, Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] M)) ∧
      (∀ lam : r.Partition,
        Nontrivial (S lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)) ↔
          lam.parts.card ≤ n) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact typeAHeckeAlgebra_tensorSpace_spectrum_zero hq n
  · exact PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeAlgebra_tensorSpace_spectrum_pos
      hq hr n

/-! ### 5. Quantum Schur–Weyl bimodule decomposition -/

private lemma isotypicEval_injective_of_schurSplit {F A S M : Type*} [Field F] [Ring A]
    [Algebra F A] [AddCommGroup S] [Module F S] [Module A S] [IsScalarTower F A S]
    [FiniteDimensional F S] [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [FiniteDimensional F M] (hS : Module.IsSchurSplit F A S) :
    Function.Injective (TauCeti.isotypicEval F (A := A) (S := S) (M := M)) := by
  have : IsSimpleModule A S := hS.isSimpleModule
  have : FiniteDimensional F (isotypicComponent A M S) :=
    .of_injective ((isotypicComponent A M S).subtype.restrictScalars F) Subtype.val_injective
  have : FiniteDimensional F (S →ₗ[A] M) :=
    .of_injective (LinearMap.restrictScalarsₗ F A S M F)
      (fun _ _ h ↦ LinearMap.restrictScalars_injective F h)
  have hfin : Module.finrank F (S ⊗[F] (S →ₗ[A] M)) =
      Module.finrank F (isotypicComponent A M S) := by
    rw [Module.finrank_tensorProduct, mul_comm,
      ← TauCeti.finrank_isotypicComponent_mul_finrank_end (k := F),
      (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one.mp hS).2, mul_one]
  let f : S ⊗[F] (S →ₗ[A] M) →ₗ[F] isotypicComponent A M S :=
    ((TauCeti.isotypicEval F (A := A) (S := S) (M := M)).codRestrict _ fun x ↦ by
      rw [← TauCeti.range_isotypicEval F]; exact LinearMap.mem_range_self _ x).restrictScalars F
  have hsurj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    rw [← TauCeti.range_isotypicEval F] at hy; obtain ⟨x, hx⟩ := hy; exact ⟨x, Subtype.ext hx⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact fun _ _ h ↦ hinj (Subtype.ext h)

private lemma directSumIsotypicEval_injective_of_schurSplit {F A : Type*} [Field F] [Ring A]
    [Algebra F A] {κ : Type*} [DecidableEq κ] (S : κ → Type*) [∀ j, AddCommGroup (S j)]
    [∀ j, Module F (S j)] [∀ j, Module A (S j)] [∀ j, IsScalarTower F A (S j)]
    [∀ j, FiniteDimensional F (S j)] {M : Type*} [AddCommGroup M] [Module F M] [Module A M]
    [IsScalarTower F A M] [FiniteDimensional F M]
    (hSplit : ∀ j, Module.IsSchurSplit F A (S j))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) :
    Function.Injective (TauCeti.directSumIsotypicEval F A S M) := by
  have : ∀ j, IsSimpleModule A (S j) := fun j ↦ (hSplit j).isSimpleModule
  have hind : iSupIndep fun j ↦ LinearMap.range (TauCeti.isotypicEval F (A := A) (S := S j) (M :=
    M)) := by
    simpa only [TauCeti.range_isotypicEval] using TauCeti.iSupIndep_isotypicComponent A M S hS
  have heq : TauCeti.directSumIsotypicEval F A S M =
      (DFinsupp.lsum ℕ fun j ↦ (LinearMap.range (TauCeti.isotypicEval F (S := S j) (M :=
        M))).subtype) ∘ₗ
        DFinsupp.mapRange.linearMap fun _ ↦ (TauCeti.isotypicEval F).rangeRestrict := by
    ext j x; simp
  rw [heq, LinearMap.coe_comp]
  exact hind.dfinsupp_lsum_injective.comp <|
    (DFinsupp.mapRange_injective _ fun _ ↦ map_zero _).mpr fun j ↦
      (LinearMap.injective_rangeRestrict_iff _).mpr
        (isotypicEval_injective_of_schurSplit (hSplit j))

/-- **Quantum Schur–Weyl duality bimodule decomposition:** over a characteristic-zero field `F`
with `q : Fˣ` transcendental over `ℚ`, the tensor space `V^{⊗r}` decomposes as a direct sum over
partitions of `r` with at most `n` parts of tensor products `MultiplicitySpace(S_λ) ⊗_F S_λ`
of pairwise non-isomorphic simple `U_q(gl_n)`-modules and pairwise non-isomorphic Schur-split
simple `H_q(S_r)^op`-modules, equivariantly for both actions. -/
theorem quantumSchurDuality_bimodule_decomposition
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F)) (n r : ℕ) :
    ∃ (S : PartitionBounded n r →
        Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ),
      (∀ lam, IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (S lam)) ∧
      (∀ lam, Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (S lam)) ∧
      (∀ lam mu, Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] S mu) → lam = mu) ∧
      (∀ lam, IsSimpleModule (QuantumGroup.UqGl F q n)
        (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r (S lam))) ∧
      (∀ lam mu,
        Nonempty (MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r (S lam)
            ≃ₗ[QuantumGroup.UqGl F q n]
          MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r (S mu)) →
        lam = mu) ∧
      ∃ e : ((Fin r → Fin n) →₀ F) ≃ₗ[F]
          ⨁ lam : PartitionBounded n r,
            MultiplicitySpace F (sub_inv_ne_zero_of_transcendental hq) n r (S lam) ⊗[F] S lam,
        (∀ (x : QuantumGroup.UqGl F q n) (v : (Fin r → Fin n) →₀ F) (lam : PartitionBounded n r),
          e (QuantumGroup.UqGl.stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r x v) lam =
            (LinearMap.rTensor (S lam) (Algebra.lsmul F F _ x)) (e v lam)) ∧
        (∀ (h : (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ) (v : (Fin r → Fin n) →₀ F)
            (lam : PartitionBounded n r),
          e (h • v) lam = (LinearMap.lTensor _ (Algebra.lsmul F F (S lam) h)) (e v lam)) := by
  classical
  let hq' := sub_inv_ne_zero_of_transcendental hq
  let H := (TypeAHeckeAlgebra F q r)ᵐᵒᵖ
  have : IsSemisimpleRing H := isSemisimpleRing_typeAHeckeAlgebra_op_of_transcendental hq r
  have : Module.Finite F (TypeAHeckeAlgebra F q r) :=
    Module.Finite.of_basis (basisTw q (permCoxeterSystem r))
  have : Module.Finite F H :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv F (M := TypeAHeckeAlgebra F q r))
  obtain ⟨S₀, hSplit₀, hInj₀, hCover₀, hSpec₀⟩ :=
    dipperJames_typeAHeckeAlgebra_tensorSpace_spectrum hq n r
  let S : PartitionBounded n r → Submodule H H := fun p ↦ S₀ p.1
  have hSplit : ∀ lam, Module.IsSchurSplit F H (S lam) := fun lam ↦ hSplit₀ lam.1
  have hSimple : ∀ lam, IsSimpleModule H (S lam) := fun lam ↦ (hSplit lam).isSimpleModule
  have hInj : ∀ lam mu, Nonempty (S lam ≃ₗ[H] S mu) → lam = mu :=
    fun lam mu h ↦ Subtype.ext (hInj₀ lam.1 mu.1 h)
  have hNontriv : ∀ lam, Nontrivial (MultiplicitySpace F hq' n r (S lam)) := fun lam ↦
    (MultiplicitySpace.equivLinearMap (hq := hq') (n := n)).toEquiv.nontrivial_congr.mpr
      ((hSpec₀ lam.1).mpr lam.2)
  have hSimpleM : ∀ lam, IsSimpleModule (QuantumGroup.UqGl F q n)
      (MultiplicitySpace F hq' n r (S lam)) := fun lam ↦
    @isSimpleModule_multiplicitySpace F _ _ q hq n r (S lam) _ _ _ _ (hSimple lam) (hNontriv lam)
  have hInjM : ∀ lam mu, Nonempty (MultiplicitySpace F hq' n r (S lam) ≃ₗ[QuantumGroup.UqGl F q n]
      MultiplicitySpace F hq' n r (S mu)) → lam = mu := fun lam mu h ↦ by
    by_contra hne
    have hSne : ¬ Nonempty (S lam ≃ₗ[H] S mu) := fun hS ↦ hne (hInj lam mu hS)
    exact @not_nonempty_linearEquiv_multiplicitySpace F _ _ q hq n r (S lam) (S mu)
      _ _ _ _ (hSimple lam) _ _ _ _ (hSimple mu) hSne (hNontriv lam) h
  have hCoverV : ∀ m : Submodule H ((Fin r → Fin n) →₀ F), IsSimpleModule H m →
      ∃ lam : PartitionBounded n r, Nonempty (S lam ≃ₗ[H] m) := fun m hm ↦ by
    have : Nontrivial m := IsSimpleModule.nontrivial H m
    obtain ⟨v, hv⟩ := exists_ne (0 : m)
    let φ : H →ₗ[H] m := LinearMap.toSpanSingleton H m v
    have hφ0 : φ ≠ 0 := fun h ↦ hv (by simpa [φ] using LinearMap.congr_fun h 1)
    have hφ_surj : Function.Surjective φ := (LinearMap.surjective_or_eq_zero φ).resolve_right hφ0
    obtain ⟨M, hM⟩ := exists_isCompl (LinearMap.ker φ)
    let eM : M ≃ₗ[H] m := (Submodule.quotientEquivOfIsCompl (LinearMap.ker φ) M hM).symm.trans
      (φ.quotKerEquivOfSurjective hφ_surj)
    have : IsSimpleModule H M := IsSimpleModule.congr eM
    obtain ⟨lam₀, ⟨e₀⟩⟩ := hCover₀ M this
    let f : S₀ lam₀ →ₗ[H] ((Fin r → Fin n) →₀ F) :=
      m.subtype.comp (eM.toLinearMap.comp e₀.toLinearMap)
    have hf0 : f ≠ 0 := fun h ↦ by
      have : Nontrivial (S₀ lam₀) := (hSplit₀ lam₀).nontrivial
      obtain ⟨s, hs⟩ := exists_ne (0 : S₀ lam₀)
      exact hs (e₀.injective (eM.injective (Subtype.ext (by
        simpa [f] using LinearMap.congr_fun h s))))
    have hcard : lam₀.parts.card ≤ n := (hSpec₀ lam₀).mp ⟨⟨f, 0, hf0⟩⟩
    exact ⟨⟨lam₀, hcard⟩, ⟨e₀.trans eM⟩⟩
  have hFD_S : ∀ lam, FiniteDimensional F (S lam) := fun lam ↦
    .of_injective ((S lam).subtype.restrictScalars F) Subtype.val_injective
  let evalEquiv : (Π₀ lam : PartitionBounded n r, S lam ⊗[F] (S lam →ₗ[H] ((Fin r → Fin n) →₀ F)))
      ≃ₗ[H] ((Fin r → Fin n) →₀ F) :=
    LinearEquiv.ofBijective (TauCeti.directSumIsotypicEval F H (fun lam ↦ S lam) _)
      ⟨directSumIsotypicEval_injective_of_schurSplit (fun lam ↦ S lam) hSplit hInj,
       TauCeti.directSumIsotypicEval_surjective F (fun lam ↦ S lam) hCoverV⟩
  let swap (lam : PartitionBounded n r) :
      S lam ⊗[F] (S lam →ₗ[H] ((Fin r → Fin n) →₀ F)) ≃ₗ[F]
        MultiplicitySpace F hq' n r (S lam) ⊗[F] S lam :=
    (TensorProduct.congr (LinearEquiv.refl F (S lam))
      (MultiplicitySpace.equivLinearMap (hq := hq') (n := n)).symm).trans
      (TensorProduct.comm F (S lam) _)
  let e : ((Fin r → Fin n) →₀ F) ≃ₗ[F]
      ⨁ lam : PartitionBounded n r, MultiplicitySpace F hq' n r (S lam) ⊗[F] S lam :=
    (evalEquiv.symm.restrictScalars F).trans (DFinsupp.mapRange.linearEquiv swap)
  have he_eval : ∀ (μ : PartitionBounded n r) (s : S μ) (f : S μ →ₗ[H] ((Fin r → Fin n) →₀ F))
      (lam : PartitionBounded n r),
      e (f s) lam = if h : lam = μ then h ▸ (⟨f⟩ ⊗ₜ[F] s) else 0 := fun μ s f lam ↦ by
    have hfs : f s = evalEquiv (DFinsupp.single μ (s ⊗ₜ[F] f)) := by
      change f s = TauCeti.directSumIsotypicEval F H (fun lam ↦ S lam) _
        (DFinsupp.single μ (s ⊗ₜ[F] f))
      rw [TauCeti.directSumIsotypicEval_single, TauCeti.isotypicEval_tmul]
    rw [hfs]; change (DFinsupp.mapRange.linearEquiv swap (evalEquiv.symm (evalEquiv _))) lam = _
    rw [evalEquiv.symm_apply_apply, DFinsupp.mapRange.linearEquiv_apply,
      DFinsupp.mapRange_single]
    by_cases h : lam = μ
    · subst h; simp [swap]
    · rw [DFinsupp.single_eq_of_ne h, dite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
  have hlin : ∀ {W : Type u} [AddCommGroup W] [Module F W]
      (L R : ((Fin r → Fin n) →₀ F) →ₗ[F] W),
      (∀ (μ : PartitionBounded n r) (s : S μ) (f : S μ →ₗ[H] ((Fin r → Fin n) →₀ F)),
        L (f s) = R (f s)) → ∀ v, L v = R v := fun L R hfg v ↦ by
    obtain ⟨u, rfl⟩ := evalEquiv.surjective v
    induction u using DFinsupp.induction with
    | h0 => simp
    | ha μ t u hu ht ih =>
      clear hu ht
      rw [map_add, map_add, map_add, ih]; congr 1
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ ih₁ ih₂ => rw [DFinsupp.single_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul s f =>
        have hsingle : evalEquiv (DFinsupp.single μ (s ⊗ₜ[F] f)) = f s := by
          change TauCeti.directSumIsotypicEval F H (fun lam ↦ S lam) _ _ = f s
          rw [TauCeti.directSumIsotypicEval_single, TauCeti.isotypicEval_tmul]
        rw [hsingle, hfg]
  refine ⟨S, hSimple, hSplit, hInj, hSimpleM, hInjM, e, fun x v lam ↦ ?_, fun h v lam ↦ ?_⟩
  · exact hlin
      ((DirectSum.component F _ _ lam).comp (e.toLinearMap.comp (stdRepTensor F hq' n r x)))
      ((LinearMap.rTensor (S lam) (Algebra.lsmul F F _ x)).comp
        ((DirectSum.component F _ _ lam).comp e.toLinearMap))
      (fun μ s f ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← DirectSum.apply_eq_component]
        rw [← MultiplicitySpace.toLinearMap_smul_uqGl x ⟨f⟩ s, he_eval, he_eval]
        by_cases hEq : lam = μ
        · subst hEq; simp only [↓reduceDIte, LinearMap.rTensor_tmul, Algebra.lsmul_apply]
        · simp [hEq]) v
  · exact hlin
      ((DirectSum.component F _ _ lam).comp (e.toLinearMap.comp (Algebra.lsmul F F _ h)))
      ((LinearMap.lTensor _ (Algebra.lsmul F F (S lam) h)).comp
        ((DirectSum.component F _ _ lam).comp e.toLinearMap))
      (fun μ s f ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← DirectSum.apply_eq_component,
          Algebra.lsmul_apply]
        rw [← map_smul, he_eval, he_eval]
        by_cases hEq : lam = μ
        · subst hEq; simp only [↓reduceDIte, LinearMap.lTensor_tmul, Algebra.lsmul_apply]
        · simp [hEq]) v

end HeckeAlgebra
